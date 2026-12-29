---- MODULE WalletChain ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, BlockTree

CONSTANTS
    MaxQueue,
    WithMempool,
    WithReload,
    WithFlush,
    AllowAsync,
    Mut

VARIABLES
    hdr,
    failed,
    chainTip,
    mp,
    mpTx1First,
    sigQ,
    flushedTip,
    walletTip,
    diskTip,
    wTxState,
    wTxBlk,
    diskTxState,
    diskTxBlk

vars == <<hdr, failed, chainTip, mp, mpTx1First, sigQ, flushedTip, walletTip, diskTip, wTxState, wTxBlk, diskTxState, diskTxBlk>>

TXS == {0, 1, 2}
STATES == {"NONE", "INACTIVE", "IN_MEMPOOL", "CONFIRMED", "CONFLICTED"}
REMOVAL_REASONS == {"EXPIRY", "CONFLICT", "REORG"}
BLOCKS == 0..(N - 1)
NON_GEN == 1..(N - 1)

VsSubs == {"wallet"}
VsAsyncKinds == {
    "TxAdded",
    "TxRemoved",
    "MpRemovedForBlk",
    "BlockConnected",
    "BlockDisconnected",
    "UpdatedBlockTip",
    "ChainStateFlushed"
}
VsSyncKinds == {"ActiveTipChange"}

SigEntries ==
    ({<<"TxAdded", t>> : t \in TXS})
    \cup ({<<"TxRemoved", t, r>> : t \in TXS, r \in REMOVAL_REASONS})
    \cup ({<<"MpRemovedForBlk", b>> : b \in NON_GEN})
    \cup ({<<"BlockConnected", b>> : b \in NON_GEN})
    \cup ({<<"BlockDisconnected", b>> : b \in NON_GEN})
    \cup ({<<"UpdatedBlockTip", b>> : b \in NON_GEN})
    \cup ({<<"ChainStateFlushed", b>> : b \in BLOCKS})

AbsQueue == [i \in 1..Len(sigQ) |-> sigQ[i][1]]

TxIn == [t \in TXS |->
    CASE t = 0 -> {"e0"}
      [] t = 1 -> {"tx0_0"}
      [] OTHER -> {"e0"}]

TxOut == [t \in TXS |->
    CASE t = 0 -> {"tx0_0"}
      [] t = 1 -> {"tx1_0"}
      [] OTHER -> {"tx2_0"}]

TxSize == [t \in TXS |-> 200]
MpDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}

TxBlock(t) == IF t = 0 THEN 1 ELSE IF t = 1 THEN 2 ELSE 3
BlockHasTx(b) == b \in {1, 2, 3}
BlockTx(b) == IF b = 1 THEN 0 ELSE IF b = 2 THEN 1 ELSE 2

TxConfirmedOn(t, tip) == TxBlock(t) \in AOS[tip]

Tx0Spent(st) == st[1] \in {"CONFIRMED", "IN_MEMPOOL", "INACTIVE"}

TrustedBal(st) ==
    LET b0 == IF st[0] = "CONFIRMED" /\ ~Tx0Spent(st) THEN 5 ELSE 0
        b1 == IF st[1] = "CONFIRMED" \/ (st[1] = "IN_MEMPOOL" /\ st[0] = "CONFIRMED") THEN 3 ELSE 0
        b2 == IF st[2] = "CONFIRMED" THEN 4 ELSE 0
    IN b0 + b1 + b2

UntrustedBal(st) ==
    LET u0 == IF st[0] = "IN_MEMPOOL" /\ ~Tx0Spent(st) THEN 5 ELSE 0
        u1 == IF st[1] = "IN_MEMPOOL" /\ st[0] # "CONFIRMED" THEN 3 ELSE 0
        u2 == IF st[2] = "IN_MEMPOOL" THEN 4 ELSE 0
    IN u0 + u1 + u2

CS == INSTANCE ChainSelect_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absHdr <- hdr,
    absData <- hdr,
    absFailed <- failed,
    absTip <- chainTip

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubs,
    VsAsyncKinds <- VsAsyncKinds,
    VsSyncKinds <- VsSyncKinds,
    VsLimitThresh <- MaxQueue,
    absSubs <- VsSubs,
    absQueue <- AbsQueue,
    absAsyncActive <- FALSE,
    absSyncActive <- FALSE,
    absStopped <- FALSE

WR == INSTANCE WalletReorg_If WITH
    N <- N,
    absTip <- walletTip,
    absTrustedBal <- TrustedBal(wTxState),
    absUntrustedBal <- UntrustedBal(wTxState),
    absTxnActive <- FALSE,
    absDurableKv <- [k \in {0, 1} |-> 0]

MP == INSTANCE Mempool_If WITH
    Txs <- TXS,
    In <- TxIn,
    Out <- TxOut,
    Truc <- {},
    Size <- TxSize,
    MaxCluster <- 10,
    MaxPool <- 10,
    MaxBytes <- 0,
    TrucMax <- 0,
    TrucChildMax <- 0,
    absMp <- mp,
    absDeps <- MpDeps(mp),
    absDelta <- [t \in TXS |-> 0],
    absMinFee <- <<0, 1>>

RECURSIVE PathDown(_, _)
PathDown(from, stop) ==
    IF from = stop THEN <<>>
    ELSE <<from>> \o PathDown(Par[from], stop)

RECURSIVE PathUp(_, _)
PathUp(from, stop) ==
    IF from = stop THEN <<>>
    ELSE PathUp(Par[from], stop) \o <<from>>

ApplyBlockConnected(w, b, curMp) ==
    IF ~BlockHasTx(b) THEN
        [w EXCEPT !.wt = b]
    ELSE
        LET ct == BlockTx(b)
            markConf2 == (ct = 0 /\ w.st[2] # "NONE" /\ Mut # "no_mark_conflicted")
            markConf0 == (ct = 2 /\ w.st[0] # "NONE" /\ Mut # "no_mark_conflicted")
            markConf1 == (ct = 2 /\ w.st[0] # "NONE" /\ w.st[1] # "NONE" /\ Mut # "no_mark_conflicted")
            diskSt == [x \in TXS |->
                IF x = ct THEN "CONFIRMED"
                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN "CONFLICTED"
                ELSE w.dst[x]]
            diskBlk == [x \in TXS |->
                IF x = ct THEN b
                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN b
                ELSE w.dblk[x]]
            ctSt == IF ct \in curMp THEN "IN_MEMPOOL" ELSE "CONFIRMED"
            ctBlk == IF ct \in curMp THEN -1 ELSE b
            newSt == [x \in TXS |->
                IF x = ct THEN ctSt
                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN "CONFLICTED"
                ELSE w.st[x]]
            newBlk == [x \in TXS |->
                IF x = ct THEN ctBlk
                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN b
                ELSE w.blk[x]]
        IN [wt |-> b, dt |-> b, st |-> newSt, blk |-> newBlk, dst |-> diskSt, dblk |-> diskBlk, ft |-> w.ft]

ApplyBlockDisconnected(w, b) ==
    IF ~BlockHasTx(b) THEN
        [w EXCEPT !.wt = Par[b], !.dt = Par[b]]
    ELSE
        LET dt == BlockTx(b)
            h == Height[b]
            unconf(x) ==
                /\ w.st[x] = "CONFLICTED"
                /\ w.blk[x] # -1
                /\ Height[w.blk[x]] >= h
                /\ Mut # "no_unconflict_disc"
                /\ ((dt = 0 /\ x = 2) \/ (dt = 2 /\ x \in {0, 1}))
            newSt == [x \in TXS |->
                IF x = dt THEN "INACTIVE"
                ELSE IF unconf(x) THEN "INACTIVE"
                ELSE w.st[x]]
            newBlk == [x \in TXS |->
                IF x = dt \/ unconf(x) THEN -1
                ELSE w.blk[x]]
            diskSt == [x \in TXS |->
                IF x = dt \/ unconf(x) THEN "INACTIVE"
                ELSE w.dst[x]]
            diskBlk == [x \in TXS |->
                IF x = dt \/ unconf(x) THEN -1
                ELSE w.dblk[x]]
        IN [wt |-> Par[b], dt |-> Par[b], st |-> newSt, blk |-> newBlk, dst |-> diskSt, dblk |-> diskBlk, ft |-> w.ft]

ApplySig(w, ev, curMp) ==
    CASE ev[1] = "TxAdded" ->
            LET t == ev[2]
                ns == IF Mut = "skip_refresh_mp" \/ t \in curMp THEN "IN_MEMPOOL" ELSE "INACTIVE"
            IN [w EXCEPT !.st[t] = ns, !.blk[t] = -1, !.dst[t] = "INACTIVE", !.dblk[t] = -1]
      [] ev[1] = "TxRemoved" ->
            LET t == ev[2]
                r == ev[3]
            IN IF r = "CONFLICT" THEN
                   [w EXCEPT !.st[t] = "INACTIVE", !.blk[t] = -1, !.dst[t] = "INACTIVE", !.dblk[t] = -1]
               ELSE IF w.st[t] = "NONE" THEN w
               ELSE IF t \in curMp THEN
                   [w EXCEPT !.st[t] = "IN_MEMPOOL", !.blk[t] = -1]
               ELSE IF w.st[t] = "IN_MEMPOOL" THEN
                   [w EXCEPT !.st[t] = "INACTIVE", !.blk[t] = -1]
               ELSE w
      [] ev[1] = "BlockConnected" ->
            ApplyBlockConnected(w, ev[2], curMp)
      [] ev[1] = "BlockDisconnected" ->
            ApplyBlockDisconnected(w, ev[2])
      [] ev[1] = "ChainStateFlushed" ->
            [w EXCEPT !.ft = ev[2]]
      [] OTHER -> w

RECURSIVE ApplySigs(_, _, _)
ApplySigs(w, q, curMp) ==
    IF q = <<>> THEN w
    ELSE ApplySigs(ApplySig(w, Head(q), curMp), Tail(q), curMp)

RECURSIVE DrainFlushOnly(_, _)
DrainFlushOnly(ft, q) ==
    IF q = <<>> THEN ft
    ELSE LET h == Head(q)
             ft1 == IF h[1] = "ChainStateFlushed" THEN h[2] ELSE ft
         IN DrainFlushOnly(ft1, Tail(q))

CurW == [wt |-> walletTip, dt |-> diskTip, st |-> wTxState, blk |-> wTxBlk, dst |-> diskTxState, dblk |-> diskTxBlk, ft |-> flushedTip]

SetW(w) ==
    /\ walletTip' = w.wt
    /\ diskTip' = w.dt
    /\ wTxState' = w.st
    /\ wTxBlk' = w.blk
    /\ diskTxState' = w.dst
    /\ diskTxBlk' = w.dblk
    /\ flushedTip' = w.ft

EmitSigs(evs, curMp) ==
    IF AllowAsync THEN
        /\ sigQ' = sigQ \o evs
        /\ UNCHANGED <<walletTip, diskTip, wTxState, wTxBlk, diskTxState, diskTxBlk, flushedTip>>
    ELSE
        /\ sigQ' = <<>>
        /\ SetW(ApplySigs(CurW, sigQ \o evs, curMp))

QueueHasRoom == ~AllowAsync \/ ~VS!VsOverLimit(AbsQueue, MaxQueue)

ConnectStepResult(b, curMp, tx1First) ==
    IF ~BlockHasTx(b) THEN
        [mp |-> curMp, sigs |-> << <<"MpRemovedForBlk", b>> >>]
    ELSE
        LET ct == BlockTx(b)
            confSigs ==
                CASE ct = 0 ->
                        IF 2 \in curMp THEN << <<"TxRemoved", 2, "CONFLICT">> >> ELSE <<>>
                  [] ct = 2 ->
                        IF 0 \in curMp /\ 1 \in curMp THEN
                            IF tx1First
                            THEN << <<"TxRemoved", 1, "CONFLICT">>, <<"TxRemoved", 0, "CONFLICT">> >>
                            ELSE << <<"TxRemoved", 0, "CONFLICT">>, <<"TxRemoved", 1, "CONFLICT">> >>
                        ELSE IF 0 \in curMp THEN
                            << <<"TxRemoved", 0, "CONFLICT">> >>
                        ELSE <<>>
                  [] OTHER -> <<>>
            nextMp ==
                CASE ct = 0 -> curMp \ {0, 2}
                  [] ct = 1 -> curMp \ {1}
                  [] OTHER  -> IF 0 \in curMp THEN curMp \ {0, 1, 2} ELSE curMp \ {2}
        IN [mp |-> nextMp, sigs |-> confSigs \o << <<"MpRemovedForBlk", b>> >>]

RECURSIVE ConnectSeq(_, _, _)
ConnectSeq(blks, curMp, tx1First) ==
    IF blks = <<>> THEN [mp |-> curMp, sigs |-> <<>>]
    ELSE LET step == ConnectStepResult(Head(blks), curMp, tx1First)
             tf1 == tx1First /\ 0 \in step.mp /\ 1 \in step.mp
             rest == ConnectSeq(Tail(blks), step.mp, tf1)
         IN [mp |-> rest.mp, sigs |-> step.sigs \o rest.sigs]

RECURSIVE BlockConnectedSigs(_)
BlockConnectedSigs(blks) ==
    IF blks = <<>> THEN <<>>
    ELSE (IF Mut = "drop_block_signal" THEN <<>> ELSE << <<"BlockConnected", Head(blks)>> >>)
         \o BlockConnectedSigs(Tail(blks))

RECURSIVE BlockDisconnectedSigs(_)
BlockDisconnectedSigs(blks) ==
    IF blks = <<>> THEN <<>>
    ELSE << <<"BlockDisconnected", Head(blks)>> >> \o BlockDisconnectedSigs(Tail(blks))

RECURSIVE ExtendSeq(_, _, _)
ExtendSeq(blks, curMp, tx1First) ==
    IF blks = <<>> THEN [mp |-> curMp, sigs |-> <<>>]
    ELSE LET b == Head(blks)
             step == ConnectStepResult(b, curMp, tx1First)
             tf1 == tx1First /\ 0 \in step.mp /\ 1 \in step.mp
             bc == IF Mut = "drop_block_signal" THEN <<>> ELSE << <<"BlockConnected", b>> >>
             ut == << <<"UpdatedBlockTip", b>> >>
             rest == ExtendSeq(Tail(blks), step.mp, tf1)
         IN [mp |-> rest.mp, sigs |-> step.sigs \o bc \o ut \o rest.sigs]

ActivateFrom(oldTip, newTip, curMp, tx1First) ==
    IF newTip = oldTip THEN
        [mp |-> curMp, sigs |-> <<>>]
    ELSE
        LET f == Fork(oldTip, newTip)
            discBlks == PathDown(oldTip, f)
            connBlks == PathUp(newTip, f)
        IN IF discBlks = <<>> THEN
               ExtendSeq(connBlks, curMp, tx1First)
           ELSE
               LET discSigs == BlockDisconnectedSigs(discBlks)
                   connRes == ConnectSeq(connBlks, curMp, tx1First)
                   reorgDrop1 == (1 \in AOS[oldTip] /\ ~(1 \in AOS[newTip]) /\ 1 \in connRes.mp)
                   reorgSigs == IF reorgDrop1 THEN << <<"TxRemoved", 1, "REORG">> >> ELSE <<>>
                   mpFinal == IF reorgDrop1 THEN connRes.mp \ {1} ELSE connRes.mp
                   bcSigs == BlockConnectedSigs(connBlks)
                   utSigs == << <<"UpdatedBlockTip", newTip>> >>
               IN [mp |-> mpFinal, sigs |-> discSigs \o connRes.sigs \o reorgSigs \o bcSigs \o utSigs]

RECURSIVE InvalDiscSeq(_, _, _)
InvalDiscSeq(blks, curMp, tx1First) ==
    IF blks = <<>> THEN [mp |-> curMp, tf |-> tx1First, sigs |-> <<>>]
    ELSE LET d == Head(blks)
             nextMp == IF BlockHasTx(d) THEN curMp \cup {BlockTx(d)} ELSE curMp
             tf1 == IF d = 1 /\ 1 \in curMp THEN TRUE ELSE (tx1First /\ 0 \in nextMp /\ 1 \in nextMp)
             dSigs == << <<"BlockDisconnected", d>> >>
                      \o (IF BlockHasTx(d) THEN << <<"TxAdded", BlockTx(d)>> >> ELSE <<>>)
             rest == InvalDiscSeq(Tail(blks), nextMp, tf1)
         IN [mp |-> rest.mp, tf |-> rest.tf, sigs |-> dSigs \o rest.sigs]

UniqueBest(h, f) ==
    LET U == CS!UsableBlocks(h, h, f)
    IN {b \in U : \A c \in U : CW[c] <= CW[b]}

BestUsable(h, f, curTip) ==
    LET cand == CS!MostWorkTargets(h, h, f, curTip)
    IN IF curTip \in cand THEN curTip
       ELSE CHOOSE b \in cand : \A c \in cand : b <= c

RECURSIVE ScanBlocks(_, _)
ScanBlocks(w, blks) ==
    IF blks = <<>> THEN w
    ELSE LET b == Head(blks)
             w1 == IF ~BlockHasTx(b) THEN w
                   ELSE LET ct == BlockTx(b)
                            markConf2 == (ct = 0 /\ w.st[2] # "NONE" /\ Mut # "no_mark_conflicted")
                            markConf0 == (ct = 2 /\ w.st[0] # "NONE" /\ Mut # "no_mark_conflicted")
                            markConf1 == (ct = 2 /\ w.st[0] # "NONE" /\ w.st[1] # "NONE" /\ Mut # "no_mark_conflicted")
                            newSt == [x \in TXS |->
                                IF x = ct THEN "CONFIRMED"
                                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN "CONFLICTED"
                                ELSE w.st[x]]
                            newBlk == [x \in TXS |->
                                IF x = ct THEN b
                                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN b
                                ELSE w.blk[x]]
                            newDst == [x \in TXS |->
                                IF x = ct THEN "CONFIRMED"
                                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN "CONFLICTED"
                                ELSE w.dst[x]]
                            newDblk == [x \in TXS |->
                                IF x = ct THEN b
                                ELSE IF (x = 2 /\ markConf2) \/ (x = 0 /\ markConf0) \/ (x = 1 /\ markConf1) THEN b
                                ELSE w.dblk[x]]
                        IN [w EXCEPT !.st = newSt, !.blk = newBlk, !.dst = newDst, !.dblk = newDblk]
         IN ScanBlocks(w1, Tail(blks))

Init ==
    /\ hdr = {0}
    /\ failed = {}
    /\ chainTip = 0
    /\ mp = {}
    /\ mpTx1First = FALSE
    /\ sigQ = <<>>
    /\ flushedTip = 0
    /\ walletTip = 0
    /\ diskTip = 0
    /\ wTxState = [t \in TXS |-> "NONE"]
    /\ wTxBlk = [t \in TXS |-> -1]
    /\ diskTxState = [t \in TXS |-> "NONE"]
    /\ diskTxBlk = [t \in TXS |-> -1]

AddMempool(t) ==
    /\ WithMempool
    /\ QueueHasRoom
    /\ t \in TXS
    /\ t \notin mp
    /\ ~TxConfirmedOn(t, chainTip)
    /\ (t = 0 => ~TxConfirmedOn(2, chainTip) /\ 2 \notin mp)
    /\ (t = 1 => TxConfirmedOn(0, chainTip) \/ 0 \in mp)
    /\ (t = 2 => ~TxConfirmedOn(0, chainTip) /\ 0 \notin mp)
    /\ mp' = mp \cup {t}
    /\ mpTx1First' = (mpTx1First /\ 0 \in mp' /\ 1 \in mp')
    /\ EmitSigs(<< <<"TxAdded", t>> >>, mp')
    /\ UNCHANGED <<hdr, failed, chainTip>>

EvictMempool(t) ==
    /\ WithMempool
    /\ QueueHasRoom
    /\ t \in mp
    /\ LET drop1 == (t = 0 /\ 1 \in mp)
           nextMp == IF drop1 THEN mp \ {0, 1} ELSE mp \ {t}
           evs == IF drop1 THEN
                      IF mpTx1First
                      THEN << <<"TxRemoved", 1, "EXPIRY">>, <<"TxRemoved", 0, "EXPIRY">> >>
                      ELSE << <<"TxRemoved", 0, "EXPIRY">>, <<"TxRemoved", 1, "EXPIRY">> >>
                  ELSE << <<"TxRemoved", t, "EXPIRY">> >>
       IN /\ mp' = nextMp
          /\ mpTx1First' = (mpTx1First /\ 0 \in nextMp /\ 1 \in nextMp)
          /\ EmitSigs(evs, nextMp)
    /\ UNCHANGED <<hdr, failed, chainTip>>

ProcessBlock(b) ==
    /\ QueueHasRoom
    /\ b \in NON_GEN
    /\ b \notin hdr
    /\ CS!HeaderAcceptable(hdr, failed, b)
    /\ LET hdr1 == hdr \cup {b}
           newTip == IF CW[b] > CW[chainTip] THEN b ELSE chainTip
           actRes == ActivateFrom(chainTip, newTip, mp, mpTx1First)
       IN /\ hdr' = hdr1
          /\ chainTip' = newTip
          /\ mp' = actRes.mp
          /\ mpTx1First' = (mpTx1First /\ 0 \in actRes.mp /\ 1 \in actRes.mp)
          /\ EmitSigs(actRes.sigs, actRes.mp)
    /\ UNCHANGED failed

InvalidateBlock(b) ==
    /\ QueueHasRoom
    /\ b \in AOS[chainTip] \ {0}
    /\ b \notin failed
    /\ LET failed1 == CS!MarkFailed(hdr, failed, b)
           discBlks == PathDown(chainTip, Par[b])
           discRes == InvalDiscSeq(discBlks, mp, mpTx1First)
           afterDiscTip == Par[b]
           ub == UniqueBest(hdr, failed1)
           newTip == BestUsable(hdr, failed1, afterDiscTip)
           actRes == ActivateFrom(afterDiscTip, newTip, discRes.mp, discRes.tf)
       IN /\ Cardinality(ub) = 1
          /\ failed' = failed1
          /\ chainTip' = newTip
          /\ mp' = actRes.mp
          /\ mpTx1First' = (discRes.tf /\ 0 \in actRes.mp /\ 1 \in actRes.mp)
          /\ EmitSigs(discRes.sigs \o actRes.sigs, actRes.mp)
    /\ UNCHANGED hdr

ReconsiderBlock(b) ==
    /\ QueueHasRoom
    /\ b \in failed
    /\ LET failed1 == failed \ {c \in failed : b \in AOS[c] \/ c \in AOS[b]}
           ub == UniqueBest(hdr, failed1)
           newTip == BestUsable(hdr, failed1, chainTip)
           actRes == ActivateFrom(chainTip, newTip, mp, mpTx1First)
       IN /\ Cardinality(ub) = 1
          /\ failed' = failed1
          /\ chainTip' = newTip
          /\ mp' = actRes.mp
          /\ mpTx1First' = (mpTx1First /\ 0 \in actRes.mp /\ 1 \in actRes.mp)
          /\ EmitSigs(actRes.sigs, actRes.mp)
    /\ UNCHANGED hdr

FlushChainState ==
    /\ WithFlush
    /\ QueueHasRoom
    /\ flushedTip # chainTip
    /\ EmitSigs(<< <<"ChainStateFlushed", chainTip>> >>, mp)
    /\ UNCHANGED <<hdr, failed, chainTip, mp, mpTx1First>>

StepSignal ==
    /\ AllowAsync
    /\ sigQ # <<>>
    /\ Mut # "stall_drain"
    /\ SetW(ApplySig(CurW, Head(sigQ), mp))
    /\ sigQ' = Tail(sigQ)
    /\ UNCHANGED <<hdr, failed, chainTip, mp, mpTx1First>>

SyncWallet ==
    /\ AllowAsync
    /\ sigQ # <<>>
    /\ Mut # "stall_drain"
    /\ SetW(ApplySigs(CurW, sigQ, mp))
    /\ sigQ' = <<>>
    /\ UNCHANGED <<hdr, failed, chainTip, mp, mpTx1First>>

BlockUntilSynced ==
    /\ AllowAsync
    /\ sigQ # <<>>
    /\ Mut # "stall_drain"
    /\ IF walletTip # chainTip \/ Mut = "block_sync_always" THEN
           /\ SetW(ApplySigs(CurW, sigQ, mp))
           /\ sigQ' = <<>>
       ELSE
           UNCHANGED <<walletTip, diskTip, wTxState, wTxBlk, diskTxState, diskTxBlk, flushedTip, sigQ>>
    /\ UNCHANGED <<hdr, failed, chainTip, mp, mpTx1First>>

ReloadWallet ==
    /\ WithReload
    /\ LET dtPre == IF Mut = "crash_no_write_best" THEN diskTip ELSE walletTip
           ft1 == IF Mut = "reload_skip_drain" THEN flushedTip ELSE DrainFlushOnly(flushedTip, sigQ)
           q1 == IF Mut = "reload_skip_drain" THEN sigQ ELSE <<>>
           loadedSt == [t \in TXS |->
               CASE diskTxState[t] = "NONE" -> "NONE"
                 [] diskTxState[t] = "INACTIVE" -> "INACTIVE"
                 [] diskTxState[t] \in {"CONFIRMED", "CONFLICTED"} ->
                      IF diskTxBlk[t] \in AOS[chainTip] THEN diskTxState[t] ELSE "INACTIVE"
                 [] OTHER -> "INACTIVE"]
           loadedBlk == [t \in TXS |->
               IF loadedSt[t] \in {"CONFIRMED", "CONFLICTED"} THEN diskTxBlk[t] ELSE -1]
           f == Fork(dtPre, chainTip)
           needScan == Height[chainTip] # Height[f] /\ Mut # "reload_skip_rescan"
           baseW == [wt |-> chainTip, dt |-> dtPre, st |-> loadedSt, blk |-> loadedBlk,
                     dst |-> diskTxState, dblk |-> diskTxBlk, ft |-> ft1]
           scannedW == IF needScan
                       THEN [ScanBlocks(baseW, PathUp(chainTip, f)) EXCEPT !.dt = chainTip]
                       ELSE baseW
           mpSt == [t \in TXS |-> IF t \in mp THEN "IN_MEMPOOL" ELSE scannedW.st[t]]
           mpBlk == [t \in TXS |-> IF t \in mp THEN -1 ELSE scannedW.blk[t]]
           mpDst == [t \in TXS |-> IF t \in mp THEN "INACTIVE" ELSE scannedW.dst[t]]
           mpDblk == [t \in TXS |-> IF t \in mp THEN -1 ELSE scannedW.dblk[t]]
           finalW == [scannedW EXCEPT !.st = mpSt, !.blk = mpBlk, !.dst = mpDst, !.dblk = mpDblk]
       IN /\ SetW(finalW)
          /\ sigQ' = q1
    /\ UNCHANGED <<hdr, failed, chainTip, mp, mpTx1First>>

Next ==
    \/ \E t \in TXS : AddMempool(t) \/ EvictMempool(t)
    \/ \E b \in NON_GEN : ProcessBlock(b) \/ InvalidateBlock(b) \/ ReconsiderBlock(b)
    \/ FlushChainState
    \/ StepSignal
    \/ SyncWallet
    \/ BlockUntilSynced
    \/ ReloadWallet

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(StepSignal)
    /\ WF_vars(SyncWallet)

TypeOK ==
    /\ hdr \subseteq BLOCKS
    /\ 0 \in hdr
    /\ failed \subseteq hdr
    /\ 0 \notin failed
    /\ chainTip \in hdr \ failed
    /\ mp \subseteq TXS
    /\ mpTx1First \in BOOLEAN
    /\ \A i \in 1..Len(sigQ) : sigQ[i] \in SigEntries
    /\ flushedTip \in BLOCKS
    /\ walletTip \in BLOCKS
    /\ diskTip \in BLOCKS
    /\ DOMAIN wTxState = TXS
    /\ \A t \in TXS : wTxState[t] \in STATES
    /\ DOMAIN wTxBlk = TXS
    /\ \A t \in TXS : wTxBlk[t] \in ({-1} \cup NON_GEN)
    /\ DOMAIN diskTxState = TXS
    /\ \A t \in TXS : diskTxState[t] \in {"NONE", "INACTIVE", "CONFIRMED", "CONFLICTED"}
    /\ DOMAIN diskTxBlk = TXS
    /\ \A t \in TXS : diskTxBlk[t] \in ({-1} \cup NON_GEN)

ComponentInvs ==
    /\ CS!AbsTypeOK
    /\ CS!AbsFailedClosed
    /\ CS!AbsTipValid
    /\ VS!AbsTypeOK
    /\ VS!AbsQueueBound(MaxQueue + 12)
    /\ WR!AbsTypeOK
    /\ WR!AbsBalanceBounds
    /\ MP!AbsTypeOK
    /\ MP!AbsNoConflicts

ChainExpectedTrustedBal(tip, curMp) ==
    LET c0 == 1 \in AOS[tip]
        c1 == 2 \in AOS[tip]
        c2 == 3 \in AOS[tip]
        b0 == IF c0 /\ ~c1 /\ 1 \notin curMp /\ wTxState[1] # "INACTIVE" THEN 5 ELSE 0
        b1 == IF c1 \/ (1 \in curMp /\ c0) THEN 3 ELSE 0
        b2 == IF c2 THEN 4 ELSE 0
    IN b0 + b1 + b2

ChainExpectedUntrustedBal(tip, curMp) ==
    LET u0 == IF 0 \in curMp /\ 1 \notin curMp /\ wTxState[1] # "INACTIVE" THEN 5 ELSE 0
        u1 == IF 1 \in curMp /\ ~(1 \in AOS[tip]) THEN 3 ELSE 0
        u2 == IF 2 \in curMp THEN 4 ELSE 0
    IN u0 + u1 + u2

WalletMatchesChainWhenSynced ==
    sigQ = <<>> =>
        /\ walletTip = chainTip
        /\ \A t \in TXS : (wTxState[t] = "CONFIRMED") <=> TxConfirmedOn(t, chainTip)
        /\ \A t \in TXS : wTxState[t] = "CONFIRMED" => wTxBlk[t] = TxBlock(t)
        /\ \A t \in TXS : (wTxState[t] = "IN_MEMPOOL") <=> (t \in mp)

NoStaleConfirmedBalanceAfterReorg ==
    /\ WR!TotalWalletBal(TrustedBal(wTxState), UntrustedBal(wTxState)) <= 9
    /\ sigQ = <<>> =>
        /\ WR!TotalWalletBal(TrustedBal(wTxState), UntrustedBal(wTxState)) <= 5
        /\ TrustedBal(wTxState) = ChainExpectedTrustedBal(chainTip, mp)
        /\ UntrustedBal(wTxState) = ChainExpectedUntrustedBal(chainTip, mp)
        /\ ~(wTxState[0] = "CONFIRMED" /\ wTxState[2] = "CONFIRMED")

ConflictedConsistentWhenSynced ==
    sigQ = <<>> =>
        /\ (wTxState[0] = "CONFIRMED" /\ wTxState[2] # "NONE") => (wTxState[2] = "CONFLICTED" /\ wTxBlk[2] = 1)
        /\ (wTxState[2] = "CONFIRMED" /\ wTxState[0] # "NONE") => (wTxState[0] = "CONFLICTED" /\ wTxBlk[0] = 3)
        /\ (wTxState[2] = "CONFIRMED" /\ wTxState[0] # "NONE" /\ wTxState[1] # "NONE") => (wTxState[1] = "CONFLICTED" /\ wTxBlk[1] = 3)
        /\ \A t \in TXS : wTxState[t] = "CONFLICTED" => wTxBlk[t] \in AOS[chainTip]
        /\ \A t \in TXS : wTxState[t] \in {"NONE", "INACTIVE", "IN_MEMPOOL"} => wTxBlk[t] = -1

ReloadPreservesConfirmedState ==
    /\ diskTip \in hdr
    /\ walletTip \in hdr
    /\ (sigQ = <<>> /\ walletTip = 0) =>
        /\ TrustedBal(wTxState) = 0
        /\ \A t \in TXS : wTxState[t] \notin {"CONFIRMED", "CONFLICTED"}

MempoolChainConsistent ==
    /\ ~(0 \in mp /\ 2 \in mp)
    /\ 1 \in mp => (0 \in mp \/ 1 \in AOS[chainTip])
    /\ \A t \in TXS : t \in mp => ~TxConfirmedOn(t, chainTip)
    /\ (1 \in AOS[chainTip]) => 2 \notin mp
    /\ (3 \in AOS[chainTip]) => (0 \notin mp /\ 1 \notin mp)

ComponentSteps ==
    /\ WR!AbsSpec
    /\ MP!AbsStepSpec

QueueEventuallyDrains ==
    (sigQ # <<>>) ~> (sigQ = <<>>)

WalletEventuallyMatchesChain ==
    (walletTip # chainTip) ~> (sigQ = <<>> /\ walletTip = chainTip)

LagEventuallyResolved ==
    (walletTip # chainTip \/ (\E t \in TXS : (t \in mp) # (wTxState[t] = "IN_MEMPOOL")))
        ~> (walletTip = chainTip /\ (\A t \in TXS : (t \in mp) <=> (wTxState[t] = "IN_MEMPOOL")))

WNoAsyncLag ==
    ~(sigQ # <<>> /\ walletTip # chainTip)

WNoReorgForkSwitch ==
    ~(chainTip = 4 /\ wTxState[0] = "CONFLICTED" /\ wTxState[2] = "CONFIRMED")

WNoEmptyBlockDiskLag ==
    ~(sigQ = <<>> /\ walletTip = 4 /\ diskTip = 3)

WNoReloadMidLag ==
    ~(sigQ = <<>> /\ walletTip = 4 /\ diskTip = 4 /\ wTxState[0] = "CONFLICTED")

WNoTransientDoubleCount ==
    ~(UntrustedBal(wTxState) > 5)

====
