---- MODULE BaseIndex ----
EXTENDS Integers, Sequences, FiniteSets

CONSTANTS
    MaxB,
    Parent,
    InitTip,
    InitFlushed,
    Mut,
    Mode

VARIABLES
    activeTip,
    flushedTip,
    best,
    dbBest,
    synced,
    indexed,
    dbIndexed,
    restarts,
    commitOk,
    vsQ,
    vsActiveEv,
    valBlocks,
    barrierOk,
    vsSubs,
    vsStopped,
    interrupted,
    barrierTip,
    barrierNullDeref,
    pruneLock,
    initFailed,
    fatalErr,
    genesisRewindNull

vars == <<activeTip, flushedTip, best, dbBest, synced, indexed, dbIndexed, restarts, commitOk,
          vsQ, vsActiveEv, valBlocks, barrierOk,
          vsSubs, vsStopped, interrupted, barrierTip, barrierNullDeref, pruneLock,
          initFailed, fatalErr, genesisRewindNull>>

vsVars == <<vsQ, vsActiveEv, valBlocks, barrierOk,
            vsSubs, vsStopped, interrupted, barrierTip, barrierNullDeref, initFailed, fatalErr,
            genesisRewindNull>>

BT == INSTANCE BlockTree WITH
    N <- MaxB + 1,
    Par <- [b \in 0..MaxB |-> IF b = 0 THEN 0 ELSE Parent[b]],
    W <- [b \in 0..MaxB |-> 1]

Blocks == 0..MaxB
OptBlocks == (-1)..MaxB
MaxQ == 4

VsSubsSet == {"base_index"}
VsAsyncKindSet == {"BlockConnected", "ChainStateFlushed"}
VsSyncKindSet == {"ActiveTipChange"}

NoEv == [kind |-> "none", blk |-> -1, validated |-> FALSE]
ConnEv(b, v) == [kind |-> "BlockConnected", blk |-> b, validated |-> v]
FlushEv(b, v) == [kind |-> "ChainStateFlushed", blk |-> b, validated |-> v]
IsVsEvent(e) == e.kind \in VsAsyncKindSet /\ e.blk \in Blocks /\ e.validated \in BOOLEAN

VsAsyncBusy == vsActiveEv # NoEv

VsAbsQueue == [i \in 1..Len(vsQ) |-> vsQ[i].kind]

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubsSet,
    VsAsyncKinds <- VsAsyncKindSet,
    VsSyncKinds <- VsSyncKindSet,
    VsLimitThresh <- 3,
    absSubs <- vsSubs,
    absQueue <- VsAbsQueue,
    absAsyncActive <- VsAsyncBusy,
    absSyncActive <- FALSE,
    absStopped <- vsStopped

AsyncOn == Mode \in {"vs_async", "vs_flush_before_bc", "vs_barrier",
                     "vs_backlog", "vs_empty", "vs_interrupt",
                     "vs_restart", "vs_locator", "vs_prune", "vs_dup_genesis"}

BarrierOn == Mode \in {"vs_async", "vs_barrier", "vs_backlog", "vs_empty",
                       "vs_restart", "vs_prune"}

ParentOf(b) == IF b <= 0 THEN -1 ELSE Parent[b]

Ancestors(b) == IF b = -1 THEN {} ELSE BT!AOS[b]

PruneHeight(b) == IF b = -1 THEN 0 ELSE BT!Height[b]

IsAncestor(a, b) == a \in Ancestors(b)

CanCommit(b, f) ==
    IF Mut = "no_flush_guard" THEN b # -1
    ELSE b # -1 /\ f # -1 /\ IsAncestor(b, f)

CommitDb(b, f, cur) ==
    IF CanCommit(b, f) THEN b ELSE cur

CommitIdx(b, f, idx, cur) ==
    IF CanCommit(b, f) THEN idx ELSE cur

CommitIsValid(b, f) ==
    IF CanCommit(b, f) THEN (f # -1 /\ IsAncestor(b, f)) ELSE TRUE

CurState ==
    [best |-> best,
     dbBest |-> dbBest,
     indexed |-> indexed,
     dbIndexed |-> dbIndexed,
     commitOk |-> commitOk,
     fatalErr |-> fatalErr,
     genesisRewindNull |-> genesisRewindNull]

ApplyEvent(ev, st) ==
    LET roleOk == ev.validated \/ Mut = "no_role_validated_guard"
        syncOk == synced \/ Mut = "no_sync_gate"
    IN IF st.fatalErr \/ st.genesisRewindNull THEN st
       ELSE IF ev.kind = "BlockConnected" THEN
         IF ~roleOk \/ ~syncOk THEN st
         ELSE IF st.best = -1 THEN
           IF ev.blk = 0 THEN [st EXCEPT !.best = 0, !.indexed = {0}]
           ELSE [st EXCEPT !.fatalErr = TRUE]
         ELSE IF ev.blk = 0 THEN
           IF Mut = "fix_skip_genesis_rewind" THEN st
           ELSE [st EXCEPT !.genesisRewindNull = TRUE]
         ELSE IF ~IsAncestor(ParentOf(ev.blk), st.best) /\ Mut # "no_ancestor_check" THEN st
         ELSE [st EXCEPT
                 !.best = ev.blk,
                 !.indexed = IF Mut = "no_rewind"
                             THEN st.indexed \cup {ev.blk}
                             ELSE (st.indexed \ (Ancestors(st.best) \ Ancestors(ParentOf(ev.blk)))) \cup {ev.blk}]
       ELSE IF ev.kind = "ChainStateFlushed" THEN
         IF ~roleOk \/ ~synced \/ Mut = "no_flush_commit" THEN st
         ELSE [st EXCEPT
                 !.dbBest = CommitDb(st.best, flushedTip, st.dbBest),
                 !.dbIndexed = CommitIdx(st.best, flushedTip, st.indexed, st.dbIndexed),
                 !.commitOk = (st.commitOk /\ CommitIsValid(st.best, flushedTip))]
       ELSE st

RECURSIVE ApplyQueue(_, _)
ApplyQueue(q, st) ==
    IF q = <<>> THEN st
    ELSE ApplyQueue(Tail(q), ApplyEvent(Head(q), st))

Init ==
    /\ activeTip = InitTip
    /\ flushedTip = InitFlushed
    /\ dbBest = -1
    /\ best = -1
    /\ indexed = {}
    /\ dbIndexed = {}
    /\ synced = (InitTip = -1)
    /\ restarts = 0
    /\ commitOk = TRUE
    /\ vsQ = <<>>
    /\ vsActiveEv = NoEv
    /\ valBlocks = Ancestors(InitTip)
    /\ barrierOk = TRUE
    /\ vsSubs = IF Mode = "vs_locator" THEN {} ELSE VsSubsSet
    /\ vsStopped = FALSE
    /\ interrupted = FALSE
    /\ barrierTip = -1
    /\ barrierNullDeref = FALSE
    /\ pruneLock = 0
    /\ initFailed = FALSE
    /\ fatalErr = FALSE
    /\ genesisRewindNull = FALSE

SyncToTip ==
    /\ (Mode = "vs_restart" => ~synced)
    /\ ~interrupted
    /\ ~initFailed
    /\ ~fatalErr
    /\ "base_index" \in vsSubs
    /\ activeTip # -1
    /\ IF synced THEN
         UNCHANGED <<best, indexed, dbBest, dbIndexed, commitOk, pruneLock>>
       ELSE
         LET ahead == best # -1 /\ IsAncestor(activeTip, best)
             target == IF ahead THEN best ELSE activeTip
             removed == Ancestors(best) \ Ancestors(activeTip)
             added == Ancestors(activeTip) \ Ancestors(best)
             newIdx == IF ahead THEN indexed
                       ELSE IF Mut = "no_rewind"
                            THEN indexed \cup added
                            ELSE (indexed \ removed) \cup added
         IN /\ best' = target
            /\ indexed' = newIdx
            /\ dbBest' = CommitDb(target, flushedTip, dbBest)
            /\ dbIndexed' = CommitIdx(target, flushedTip, newIdx, dbIndexed)
            /\ commitOk' = (commitOk /\ CommitIsValid(target, flushedTip))
            /\ pruneLock' = PruneHeight(target)
    /\ synced' = IF Mut = "no_synced_handoff" THEN synced ELSE TRUE
    /\ UNCHANGED <<activeTip, flushedTip, restarts, vsVars>>

BlockConnected(b) ==
    /\ ~AsyncOn
    /\ b \in Blocks
    /\ IsAncestor(b, activeTip)
    /\ synced => ((best = -1) = (b = 0))
    /\ LET st == ApplyEvent(ConnEv(b, TRUE), CurState)
       IN /\ best' = st.best
          /\ indexed' = st.indexed
          /\ pruneLock' = PruneHeight(st.best)
          /\ fatalErr' = st.fatalErr
          /\ genesisRewindNull' = st.genesisRewindNull
    /\ UNCHANGED <<activeTip, flushedTip, dbBest, dbIndexed, synced, restarts, commitOk,
                   vsQ, vsActiveEv, valBlocks, barrierOk,
                   vsSubs, vsStopped, interrupted, barrierTip, barrierNullDeref, initFailed>>

FlushChainstate ==
    /\ ~AsyncOn
    /\ flushedTip # activeTip
    /\ flushedTip' = activeTip
    /\ UNCHANGED <<activeTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk, pruneLock, vsVars>>

ChainStateFlushed ==
    /\ ~AsyncOn
    /\ IF synced THEN
         /\ dbBest' = CommitDb(best, flushedTip, dbBest)
         /\ dbIndexed' = CommitIdx(best, flushedTip, indexed, dbIndexed)
         /\ commitOk' = (commitOk /\ CommitIsValid(best, flushedTip))
       ELSE
         UNCHANGED <<dbBest, dbIndexed, commitOk>>
    /\ UNCHANGED <<activeTip, flushedTip, best, synced, indexed, restarts, pruneLock, vsVars>>

SetActiveTip(t) ==
    /\ ~AsyncOn
    /\ t \in Blocks
    /\ t # activeTip
    /\ (Mode # "linear" \/ IsAncestor(activeTip, t))
    /\ activeTip' = t
    /\ UNCHANGED <<flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk, pruneLock, vsVars>>

CrashRestart ==
    /\ Mode \notin {"vs_backlog", "vs_empty", "vs_interrupt", "vs_restart", "vs_locator", "vs_dup_genesis"}
    /\ restarts < 2
    /\ (~AsyncOn \/ ~VsAsyncBusy)
    /\ best' = dbBest
    /\ indexed' = dbIndexed
    /\ synced' = IF Mut = "wrong_init_synced" THEN FALSE ELSE (dbBest = activeTip)
    /\ pruneLock' = PruneHeight(dbBest)
    /\ restarts' = restarts + 1
    /\ vsQ' = IF AsyncOn THEN <<>> ELSE vsQ
    /\ barrierTip' = -1
    /\ UNCHANGED <<activeTip, flushedTip, dbBest, dbIndexed, commitOk, vsActiveEv,
                   valBlocks, barrierOk, vsSubs, vsStopped,
                   interrupted, barrierNullDeref, initFailed, fatalErr, genesisRewindNull>>

VsConnectValidated(b, doFlush) ==
    /\ AsyncOn
    /\ Mode # "vs_interrupt"
    /\ b \in Blocks
    /\ IF activeTip = -1
       THEN b = 0
       ELSE \/ (b > 0 /\ IsAncestor(ParentOf(b), activeTip) /\ b \notin Ancestors(activeTip))
            \/ (Mode = "vs_dup_genesis" /\ ~synced /\ activeTip = 0 /\ b = 0 /\ vsQ = <<>> /\ ~VsAsyncBusy)
    /\ (Mode # "vs_prune" \/ synced)
    /\ doFlush \in (IF Mode \in {"vs_backlog", "vs_empty", "vs_locator", "vs_dup_genesis"} THEN {FALSE} ELSE BOOLEAN)
    /\ VS!VsQueueLen(VsAbsQueue) + (IF doFlush THEN 2 ELSE 1) <= MaxQ
    /\ activeTip' = b
    /\ flushedTip' = IF doFlush THEN b ELSE flushedTip
    /\ valBlocks' = valBlocks \cup {b}
    /\ vsQ' = IF doFlush
              THEN Append(Append(vsQ, FlushEv(b, TRUE)), ConnEv(b, TRUE))
              ELSE Append(vsQ, ConnEv(b, TRUE))
    /\ barrierTip' = -1
    /\ UNCHANGED <<best, dbBest, dbIndexed, synced, indexed, restarts, commitOk, vsActiveEv,
                   barrierOk, vsSubs, vsStopped, interrupted,
                   barrierNullDeref, pruneLock, initFailed, fatalErr, genesisRewindNull>>

VsFlushOnly ==
    /\ AsyncOn
    /\ Mode \notin {"vs_backlog", "vs_empty", "vs_locator", "vs_dup_genesis"}
    /\ activeTip # -1
    /\ flushedTip # activeTip
    /\ VS!VsQueueLen(VsAbsQueue) + 1 <= MaxQ
    /\ flushedTip' = activeTip
    /\ vsQ' = Append(vsQ, FlushEv(activeTip, TRUE))
    /\ UNCHANGED <<activeTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk,
                   vsActiveEv, valBlocks, barrierOk, vsSubs, vsStopped,
                   interrupted, barrierTip, barrierNullDeref, pruneLock, initFailed, fatalErr,
                   genesisRewindNull>>

VsConnectUnvalidated(b, doFlush) ==
    /\ Mode = "vs_async"
    /\ b \in Blocks
    /\ b > 0
    /\ b \notin valBlocks
    /\ doFlush \in BOOLEAN
    /\ VS!VsQueueLen(VsAbsQueue) + (IF doFlush THEN 2 ELSE 1) <= MaxQ
    /\ vsQ' = IF doFlush
              THEN Append(Append(vsQ, FlushEv(b, FALSE)), ConnEv(b, FALSE))
              ELSE Append(vsQ, ConnEv(b, FALSE))
    /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk,
                   vsActiveEv, valBlocks, barrierOk,
                   vsSubs, vsStopped, interrupted, barrierTip, barrierNullDeref,
                   pruneLock, initFailed, fatalErr, genesisRewindNull>>

VsDispatchStart ==
    /\ AsyncOn
    /\ ~vsStopped
    /\ ~VsAsyncBusy
    /\ vsQ # <<>>
    /\ vsActiveEv' = Head(vsQ)
    /\ vsQ' = Tail(vsQ)
    /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk,
                   valBlocks, barrierOk, vsSubs, vsStopped, interrupted,
                   barrierTip, barrierNullDeref, pruneLock, initFailed, fatalErr,
                   genesisRewindNull>>

VsDispatchFinish ==
    /\ AsyncOn
    /\ VsAsyncBusy
    /\ LET st == IF "base_index" \in vsSubs THEN ApplyEvent(vsActiveEv, CurState) ELSE CurState
       IN /\ best' = st.best
          /\ dbBest' = st.dbBest
          /\ dbIndexed' = st.dbIndexed
          /\ indexed' = st.indexed
          /\ commitOk' = st.commitOk
          /\ pruneLock' = PruneHeight(st.best)
          /\ fatalErr' = st.fatalErr
          /\ genesisRewindNull' = st.genesisRewindNull
    /\ vsActiveEv' = NoEv
    /\ UNCHANGED <<activeTip, flushedTip, synced, restarts, vsQ, valBlocks, barrierOk,
                   vsSubs, vsStopped, interrupted, barrierTip, barrierNullDeref, initFailed>>

BlockUntilSynced ==
    /\ BarrierOn
    /\ synced
    /\ ~vsStopped
    /\ "base_index" \in vsSubs
    /\ IF activeTip = -1 \/ best = -1 THEN
         IF Mut = "fix_barrier_null_check" THEN
           /\ ~VsAsyncBusy
           /\ LET st == ApplyQueue(vsQ, CurState)
              IN /\ best' = st.best
                 /\ dbBest' = st.dbBest
                 /\ dbIndexed' = st.dbIndexed
                 /\ indexed' = st.indexed
                 /\ commitOk' = st.commitOk
                 /\ pruneLock' = PruneHeight(st.best)
                 /\ fatalErr' = st.fatalErr
                 /\ genesisRewindNull' = st.genesisRewindNull
                 /\ barrierOk' = (barrierOk /\ (activeTip = -1 \/ IsAncestor(activeTip, st.best)))
                 /\ barrierTip' = activeTip
           /\ vsQ' = <<>>
           /\ UNCHANGED <<activeTip, flushedTip, synced, restarts, vsActiveEv, valBlocks,
                          vsSubs, vsStopped, interrupted, barrierNullDeref, initFailed>>
           /\ VS!AbsSyncBarrier
         ELSE
           /\ barrierNullDeref' = TRUE
           /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts,
                          commitOk, vsQ, vsActiveEv, valBlocks,
                          barrierOk, vsSubs, vsStopped, interrupted, barrierTip, pruneLock,
                          initFailed, fatalErr, genesisRewindNull>>
       ELSE IF IsAncestor(activeTip, best) /\ Mut # "fix_barrier_drains_on_handoff" THEN
         /\ barrierOk' = (barrierOk /\ IsAncestor(activeTip, best))
         /\ barrierTip' = activeTip
         /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts,
                        commitOk, vsQ, vsActiveEv, valBlocks,
                        vsSubs, vsStopped, interrupted, barrierNullDeref, pruneLock,
                        initFailed, fatalErr, genesisRewindNull>>
       ELSE IF Mut = "skip_barrier" THEN
         /\ ~VsAsyncBusy
         /\ barrierOk' = (barrierOk /\ IsAncestor(activeTip, best))
         /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts,
                        commitOk, vsQ, vsActiveEv, valBlocks,
                        vsSubs, vsStopped, interrupted, barrierTip, barrierNullDeref,
                        pruneLock, initFailed, fatalErr, genesisRewindNull>>
       ELSE
         /\ ~VsAsyncBusy
         /\ LET st == ApplyQueue(vsQ, CurState)
            IN /\ best' = st.best
               /\ dbBest' = st.dbBest
               /\ dbIndexed' = st.dbIndexed
               /\ indexed' = st.indexed
               /\ commitOk' = st.commitOk
               /\ pruneLock' = PruneHeight(st.best)
               /\ fatalErr' = st.fatalErr
               /\ genesisRewindNull' = st.genesisRewindNull
               /\ barrierOk' = (barrierOk /\ IsAncestor(activeTip, st.best))
               /\ barrierTip' = IF IsAncestor(activeTip, st.best) THEN activeTip ELSE barrierTip
         /\ vsQ' = <<>>
         /\ UNCHANGED <<activeTip, flushedTip, synced, restarts, vsActiveEv, valBlocks,
                        vsSubs, vsStopped, interrupted, barrierNullDeref, initFailed>>
         /\ VS!AbsSyncBarrier

InterruptSync(b) ==
    /\ Mode = "vs_interrupt"
    /\ ~synced
    /\ ~interrupted
    /\ ~initFailed
    /\ "base_index" \in vsSubs
    /\ b \in Blocks
    /\ activeTip # -1
    /\ IsAncestor(b, activeTip)
    /\ b # activeTip
    /\ (best = -1 \/ (IsAncestor(best, b) /\ b # best))
    /\ best' = b
    /\ indexed' = Ancestors(b)
    /\ dbBest' = CommitDb(b, flushedTip, dbBest)
    /\ dbIndexed' = CommitIdx(b, flushedTip, Ancestors(b), dbIndexed)
    /\ commitOk' = (commitOk /\ CommitIsValid(b, flushedTip))
    /\ pruneLock' = PruneHeight(b)
    /\ interrupted' = TRUE
    /\ UNCHANGED <<activeTip, flushedTip, synced, restarts, vsQ, vsActiveEv,
                   valBlocks, barrierOk, vsSubs, vsStopped, barrierTip,
                   barrierNullDeref, initFailed, fatalErr, genesisRewindNull>>

StopIndex ==
    /\ Mode \in {"vs_interrupt", "vs_restart", "vs_locator"}
    /\ "base_index" \in vsSubs
    /\ ~VsAsyncBusy
    /\ (Mode # "vs_interrupt" \/ interrupted)
    /\ (Mode # "vs_locator" \/ initFailed)
    /\ interrupted' = TRUE
    /\ barrierTip' = -1
    /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk,
                   vsQ, vsActiveEv, valBlocks, barrierOk,
                   vsStopped, barrierNullDeref, pruneLock, initFailed, fatalErr,
                   genesisRewindNull>>
    /\ VS!AbsUnregister("base_index")

InitIndex ==
    /\ Mode \in {"vs_interrupt", "vs_restart"}
    /\ "base_index" \notin vsSubs
    /\ ~VsAsyncBusy
    /\ restarts < 2
    /\ best' = dbBest
    /\ indexed' = dbIndexed
    /\ synced' = (dbBest = activeTip)
    /\ pruneLock' = PruneHeight(dbBest)
    /\ interrupted' = FALSE
    /\ initFailed' = FALSE
    /\ restarts' = restarts + 1
    /\ barrierTip' = -1
    /\ UNCHANGED <<activeTip, flushedTip, dbBest, dbIndexed, commitOk, vsQ, vsActiveEv,
                   valBlocks, barrierOk, vsStopped, barrierNullDeref, fatalErr,
                   genesisRewindNull>>
    /\ VS!AbsRegister("base_index")

VsLimitQueue ==
    /\ Mode = "vs_restart"
    /\ ~vsStopped
    /\ ~VsAsyncBusy
    /\ Len(vsQ) > 3
    /\ LET st == IF "base_index" \in vsSubs THEN ApplyQueue(vsQ, CurState) ELSE CurState
       IN /\ best' = st.best
          /\ dbBest' = st.dbBest
          /\ dbIndexed' = st.dbIndexed
          /\ indexed' = st.indexed
          /\ commitOk' = st.commitOk
          /\ pruneLock' = PruneHeight(st.best)
          /\ fatalErr' = st.fatalErr
          /\ genesisRewindNull' = st.genesisRewindNull
    /\ vsQ' = <<>>
    /\ UNCHANGED <<activeTip, flushedTip, synced, restarts, vsActiveEv,
                   valBlocks, barrierOk, vsSubs, vsStopped, interrupted, barrierTip,
                   barrierNullDeref, initFailed>>
    /\ VS!AbsLimitQueue

VsStopSignals ==
    /\ Mode = "vs_restart"
    /\ ~vsStopped
    /\ ~VsAsyncBusy
    /\ vsQ = <<>>
    /\ UNCHANGED <<activeTip, flushedTip, best, dbBest, dbIndexed, synced, indexed, restarts, commitOk,
                   vsQ, vsActiveEv, valBlocks, barrierOk,
                   vsSubs, interrupted, barrierTip, barrierNullDeref, pruneLock,
                   initFailed, fatalErr, genesisRewindNull>>
    /\ VS!AbsStop

InitMissingLocator ==
    /\ Mode = "vs_locator"
    /\ vsSubs = {}
    /\ ~initFailed
    /\ ~VsAsyncBusy
    /\ initFailed' = TRUE
    /\ best' = -1
    /\ indexed' = {}
    /\ synced' = FALSE
    /\ pruneLock' = 0
    /\ UNCHANGED <<activeTip, flushedTip, dbBest, dbIndexed, restarts, commitOk, vsQ,
                   vsActiveEv, valBlocks, barrierOk, vsStopped,
                   interrupted, barrierTip, barrierNullDeref, fatalErr, genesisRewindNull>>
    /\ VS!AbsRegister("base_index")

InitEmptyForLocator ==
    /\ Mode = "vs_locator"
    /\ vsSubs = {}
    /\ ~initFailed
    /\ ~VsAsyncBusy
    /\ best' = -1
    /\ indexed' = {}
    /\ synced' = IF Mut = "no_synced_handoff" THEN synced ELSE TRUE
    /\ pruneLock' = 0
    /\ UNCHANGED <<activeTip, flushedTip, dbBest, dbIndexed, restarts, commitOk, vsQ,
                   vsActiveEv, valBlocks, barrierOk, vsStopped,
                   interrupted, barrierTip, barrierNullDeref, initFailed, fatalErr,
                   genesisRewindNull>>
    /\ VS!AbsRegister("base_index")

Next ==
    \/ SyncToTip
    \/ \E b \in Blocks : BlockConnected(b)
    \/ FlushChainstate
    \/ ChainStateFlushed
    \/ \E t \in Blocks : SetActiveTip(t)
    \/ CrashRestart
    \/ \E b \in Blocks, f \in BOOLEAN : VsConnectValidated(b, f)
    \/ VsFlushOnly
    \/ \E b \in Blocks, f \in BOOLEAN : VsConnectUnvalidated(b, f)
    \/ VsDispatchStart
    \/ VsDispatchFinish
    \/ BlockUntilSynced
    \/ \E b \in Blocks : InterruptSync(b)
    \/ StopIndex
    \/ InitIndex
    \/ VsLimitQueue
    \/ VsStopSignals
    \/ InitMissingLocator
    \/ InitEmptyForLocator

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(SyncToTip)
    /\ WF_vars(VsDispatchStart)
    /\ WF_vars(VsDispatchFinish)
    /\ WF_vars(VsFlushOnly)

TypeOK ==
    /\ activeTip \in OptBlocks
    /\ flushedTip \in OptBlocks
    /\ best \in OptBlocks
    /\ dbBest \in OptBlocks
    /\ synced \in BOOLEAN
    /\ indexed \subseteq Blocks
    /\ dbIndexed \subseteq Blocks
    /\ restarts \in 0..2
    /\ commitOk \in BOOLEAN
    /\ \A i \in 1..Len(vsQ) : IsVsEvent(vsQ[i])
    /\ (vsActiveEv = NoEv \/ IsVsEvent(vsActiveEv))
    /\ valBlocks \subseteq Blocks
    /\ barrierOk \in BOOLEAN
    /\ vsSubs \subseteq VsSubsSet
    /\ vsStopped \in BOOLEAN
    /\ interrupted \in BOOLEAN
    /\ barrierTip \in OptBlocks
    /\ barrierNullDeref \in BOOLEAN
    /\ pruneLock \in 0..MaxB
    /\ initFailed \in BOOLEAN
    /\ fatalErr \in BOOLEAN
    /\ genesisRewindNull \in BOOLEAN
    /\ VS!AbsTypeOK

IndexedMatchesBest == indexed = Ancestors(best)

DbIndexedMatchesDbBest == dbIndexed = Ancestors(dbBest)

CommitGuard == commitOk

DbNotWithoutFlush == (flushedTip = -1) => (dbBest = -1)

SyncedHasBest == synced => best # -1

VsSerialExec == VS!AbsSerialExecInv

VsQueueBounded == VS!AbsQueueBound(MaxQ)

IndexedOnlyValidated == indexed \subseteq valBlocks

DbOnlyValidated == dbBest = -1 \/ dbBest \in valBlocks

BarrierSynced == barrierOk

BarrierPreventsStaleRewind == (barrierTip # -1) => IsAncestor(barrierTip, best)

BarrierDrainsQueue == (barrierTip # -1) => (vsQ = <<>> /\ ~VsAsyncBusy)

BarrierNullSafe == ~barrierNullDeref

InterruptedNotSynced == interrupted => ~synced

ActiveIndexRegistered == (~interrupted /\ ~initFailed) => ("base_index" \in vsSubs)

MissingLocatorNotSynced == initFailed => (~synced /\ best = -1 /\ indexed = {})

FatalErrPreservesBest == fatalErr => (best = -1 /\ indexed = {})

PruneLockMatchesBest == pruneLock = PruneHeight(best)

PruneLockVisibleAtBarrier == (barrierTip # -1) => pruneLock = PruneHeight(best)

NoGenesisRewindNull == ~genesisRewindNull

WNoSynced == ~synced
WNoReorg == best \notin {3, 4}
WNoCommit == dbBest = -1
WNoRestart == restarts = 0
WNoFlushBeforeBc ==
    ~(dbBest # -1 /\ dbBest = best /\ best # flushedTip /\ IsAncestor(best, flushedTip)
      /\ ~VsAsyncBusy
      /\ (\E i \in 1..Len(vsQ) : vsQ[i] = ConnEv(flushedTip, TRUE))
      /\ ~(\E j \in 1..Len(vsQ) : vsQ[j] = FlushEv(flushedTip, TRUE)))
WNoStaleBacklogRewind == ~((barrierTip # -1) /\ ~IsAncestor(barrierTip, best))
WNoEmptyChainBarrier == ~barrierNullDeref
WNoDupGenesisRewind == ~genesisRewindNull
WNoUnreadAtSameTip == ~(barrierTip # -1 /\ barrierTip = activeTip /\ best = activeTip /\ vsQ = <<FlushEv(activeTip, TRUE)>>)
WNoUnreadBacklogAtBarrier == ~(barrierTip # -1 /\ barrierTip = activeTip /\ best = activeTip /\ vsQ # <<>>)

IndexEventuallySynced ==
    <>synced

IndexCatchesUpToTip ==
    (activeTip = MaxB) ~> (best = MaxB /\ indexed = Ancestors(MaxB) /\ pruneLock = PruneHeight(MaxB))

FlushedEventCommits ==
    (synced /\ best = MaxB /\ flushedTip = MaxB /\ (\E i \in 1..Len(vsQ) : vsQ[i] = FlushEv(MaxB, TRUE))) ~> (dbBest = MaxB)

====
