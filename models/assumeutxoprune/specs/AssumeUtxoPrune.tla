---- MODULE AssumeUtxoPrune ----
EXTENDS Naturals, Integers, FiniteSets, Util

CONSTANTS
    AllowPreSnapBlk,
    MaxRestarts,
    Mut

VARIABLES
    headersReady,
    numCS,
    snapStatus,
    ibdTip,
    snapTip,
    snapHeight,
    normalCursor,
    assumedCursor,
    fileKind,
    fileFirst,
    fileLast,
    havePruned,
    lockH,
    preSnapOnDisk,
    undoCrash,
    restarted

vars == <<
    headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
    normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
    havePruned, lockH, preSnapOnDisk, undoCrash, restarted
>>

Files == 0..3
FileKinds == {"NONE", "PRUNED", "SMALL", "FULL"}
SnapStatuses == {"NONE", "UNVALIDATED", "VALIDATED"}
IbdTips == {108, 109, 110, 111, 401, 402}
SnapTips == {0, 110, 111, 401, 402}
SnapHeights == {-1, 110}
LockVals == {-1, 0, 121, 122, 400, 401}
FirstVals == {0, 109, 110, 111, 112}
LastVals == {0, 108, 109, 110, 111, 401, 402}
SnapH == 110
MinBlocksToKeep == 288
PruneLockBuffer == 10
ManualPruneReq == 113

MaxFile == Max(normalCursor, Max(0, assumedCursor))

ChainN == 6
ChainPar == [b \in 0..5 |->
    CASE b = 0 -> 0
      [] b = 5 -> 3
      [] OTHER -> b - 1]
ChainW == [b \in 0..5 |-> IF b = 5 THEN 2 ELSE 1]

BlockH(b) ==
    CASE b = 0 -> 108
      [] b = 1 -> 109
      [] b = 2 -> 110
      [] b = 3 -> 111
      [] b = 4 -> 401
      [] OTHER -> 402

TipIdOf(h) ==
    CASE h = 108 -> 0
      [] h = 109 -> 1
      [] h = 110 -> 2
      [] h = 111 -> 3
      [] h = 401 -> 4
      [] OTHER   -> 5

HasBlockData(b) ==
    \E f \in Files :
        fileKind[f] \in {"SMALL", "FULL"} /\ fileFirst[f] <= BlockH(b) /\ BlockH(b) <= fileLast[f]

AU == INSTANCE AssumeUTXO_If WITH
    SnapH <- SnapH,
    TipDomain <- IbdTips \cup SnapTips,
    absHeadersReady <- headersReady,
    absNumCS <- numCS,
    absIbdTip <- ibdTip,
    absSnapStatus <- snapStatus,
    absSnapTip <- snapTip,
    absSnapHeight <- snapHeight

ActiveTip == AU!SnapActiveTip(numCS, snapStatus, ibdTip, snapTip)

CS == INSTANCE ChainSelect_If WITH
    N <- ChainN,
    Par <- ChainPar,
    W <- ChainW,
    absHdr <- IF headersReady THEN 0..5 ELSE {0},
    absData <- {b \in 0..5 : HasBlockData(b)},
    absFailed <- {},
    absTip <- TipIdOf(ActiveTip)

BlockfileType(h) ==
    IF snapHeight = -1 THEN "NORMAL"
    ELSE IF Mut = "ibd110_normal_file" THEN
        IF h > snapHeight THEN "ASSUMED" ELSE "NORMAL"
    ELSE
        AU!SnapBlockfileType(h, snapHeight)

AddFirst(f, h) ==
    IF fileKind[f] \in {"NONE", "PRUNED"} THEN h
    ELSE Min(fileFirst[f], h)

AddLast(f, h) ==
    IF fileKind[f] \in {"NONE", "PRUNED"} THEN h
    ELSE Max(fileLast[f], h)

LastPruneHeight ==
    IF Mut = "ignore_lock_buffer" THEN
        IF lockH = -1 THEN ActiveTip ELSE Max(1, Min(ActiveTip, lockH))
    ELSE
        AU!SnapPruneLockHeight(ActiveTip, lockH, PruneLockBuffer)

PruneStart ==
    IF Mut = "prune_before_snap_unval" THEN 0
    ELSE IF Mut = "prune_stays_blocked_after_val" /\ numCS = 2 THEN SnapH + 1
    ELSE AU!SnapPruneStart(numCS, snapStatus)

MaxPruneByTip ==
    IF Mut = "ignore_min_blocks_to_keep" THEN ActiveTip
    ELSE Max(0, ActiveTip - MinBlocksToKeep)

PruneEnd ==
    Min(Min(LastPruneHeight, ManualPruneReq), MaxPruneByTip)

CanPruneFile(f) ==
    /\ f < MaxFile
    /\ fileKind[f] \in {"SMALL", "FULL"}
    /\ fileFirst[f] >= PruneStart
    /\ fileLast[f] <= PruneEnd

Init ==
    /\ headersReady = FALSE
    /\ numCS = 1
    /\ snapStatus = "NONE"
    /\ ibdTip = 108
    /\ snapTip = 0
    /\ snapHeight = -1
    /\ normalCursor = 0
    /\ assumedCursor = -1
    /\ fileKind = [f \in Files |-> IF f = 0 THEN "SMALL" ELSE "NONE"]
    /\ fileFirst = [f \in Files |-> 0]
    /\ fileLast = [f \in Files |-> IF f = 0 THEN 108 ELSE 0]
    /\ havePruned = FALSE
    /\ lockH = -1
    /\ preSnapOnDisk = FALSE
    /\ undoCrash = FALSE
    /\ restarted = 0

SyncHeaders ==
    /\ ~undoCrash
    /\ ~headersReady
    /\ headersReady' = TRUE
    /\ UNCHANGED <<numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                   havePruned, lockH, preSnapOnDisk, undoCrash, restarted>>

ReceivePreSnap110 ==
    /\ ~undoCrash
    /\ AllowPreSnapBlk
    /\ headersReady
    /\ numCS = 1
    /\ ibdTip = 108
    /\ ~preSnapOnDisk
    /\ preSnapOnDisk' = TRUE
    /\ fileLast' = [fileLast EXCEPT ![0] = 110]
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst,
                   havePruned, lockH, undoCrash, restarted>>

ActivateSnapshot ==
    /\ ~undoCrash
    /\ AU!CanActivateSnap(headersReady, numCS, ibdTip)
    /\ numCS' = 2
    /\ snapStatus' = "UNVALIDATED"
    /\ snapTip' = SnapH
    /\ snapHeight' = SnapH
    /\ UNCHANGED <<headersReady, ibdTip, normalCursor, assumedCursor,
                   fileKind, fileFirst, fileLast, havePruned, lockH,
                   preSnapOnDisk, undoCrash, restarted>>

AdvanceIBD109 ==
    /\ ~undoCrash
    /\ headersReady
    /\ ibdTip = 108
    /\ LET nf == IF fileKind[normalCursor] = "FULL" THEN MaxFile + 1 ELSE normalCursor
       IN
       IF preSnapOnDisk /\ snapHeight = SnapH /\ assumedCursor = -1 THEN
           /\ undoCrash' = TRUE
           /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                          normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                          havePruned, lockH, preSnapOnDisk, restarted>>
       ELSE IF preSnapOnDisk THEN
           /\ ibdTip' = SnapH
           /\ snapStatus' = IF numCS = 2 THEN "VALIDATED" ELSE snapStatus
           /\ normalCursor' = nf
           /\ fileKind' = [fileKind EXCEPT ![nf] = "SMALL"]
           /\ fileFirst' = [fileFirst EXCEPT ![nf] = AddFirst(nf, 109)]
           /\ fileLast' = [fileLast EXCEPT ![nf] = AddLast(nf, 109)]
           /\ preSnapOnDisk' = FALSE
           /\ UNCHANGED <<headersReady, numCS, snapTip, snapHeight, assumedCursor,
                          havePruned, lockH, undoCrash, restarted>>
       ELSE
           /\ ibdTip' = 109
           /\ normalCursor' = nf
           /\ fileKind' = [fileKind EXCEPT ![nf] = "SMALL"]
           /\ fileFirst' = [fileFirst EXCEPT ![nf] = AddFirst(nf, 109)]
           /\ fileLast' = [fileLast EXCEPT ![nf] = AddLast(nf, 109)]
           /\ UNCHANGED <<headersReady, numCS, snapStatus, snapTip, snapHeight, assumedCursor,
                          havePruned, lockH, preSnapOnDisk, undoCrash, restarted>>

AdvanceIBD110 ==
    /\ ~undoCrash
    /\ headersReady
    /\ numCS = 2
    /\ snapStatus = "UNVALIDATED"
    /\ ibdTip = 109
    /\ LET ctype == BlockfileType(110)
           nf == IF ctype = "ASSUMED" THEN
                     IF assumedCursor = -1 THEN MaxFile + 1
                     ELSE IF fileKind[assumedCursor] = "FULL" THEN MaxFile + 1
                     ELSE assumedCursor
                 ELSE
                     IF fileKind[normalCursor] = "FULL" THEN MaxFile + 1
                     ELSE normalCursor
       IN
       /\ ibdTip' = 110
       /\ snapStatus' = IF Mut = "skip_snap_validate" THEN snapStatus ELSE "VALIDATED"
       /\ normalCursor' = IF ctype = "NORMAL" THEN nf ELSE normalCursor
       /\ assumedCursor' = IF ctype = "ASSUMED" THEN nf ELSE assumedCursor
       /\ fileKind' = [fileKind EXCEPT ![nf] = "SMALL"]
       /\ fileFirst' = [fileFirst EXCEPT ![nf] = AddFirst(nf, 110)]
       /\ fileLast' = [fileLast EXCEPT ![nf] = AddLast(nf, 110)]
       /\ UNCHANGED <<headersReady, numCS, snapTip, snapHeight,
                      havePruned, lockH, preSnapOnDisk, undoCrash, restarted>>

ReceiveSnapBlk111 ==
    /\ ~undoCrash
    /\ ActiveTip = 110
    /\ LET ctype == BlockfileType(111)
           nf == IF ctype = "ASSUMED" THEN
                     IF assumedCursor = -1 THEN MaxFile + 1
                     ELSE IF fileKind[assumedCursor] \in {"SMALL", "FULL"} THEN MaxFile + 1
                     ELSE assumedCursor
                 ELSE
                     IF fileKind[normalCursor] \in {"SMALL", "FULL"} THEN MaxFile + 1
                     ELSE normalCursor
       IN
       /\ normalCursor' = IF ctype = "NORMAL" THEN nf ELSE normalCursor
       /\ assumedCursor' = IF ctype = "ASSUMED" THEN nf ELSE assumedCursor
       /\ fileKind' = [fileKind EXCEPT ![nf] = "FULL"]
       /\ fileFirst' = [fileFirst EXCEPT ![nf] = 111]
       /\ fileLast' = [fileLast EXCEPT ![nf] = 111]
       /\ snapTip' = IF numCS = 2 THEN 111 ELSE snapTip
       /\ ibdTip' = IF numCS = 1 THEN 111 ELSE ibdTip
       /\ UNCHANGED <<headersReady, numCS, snapStatus, snapHeight,
                      havePruned, lockH, preSnapOnDisk, undoCrash, restarted>>

ReceiveSnapBatch ==
    /\ ~undoCrash
    /\ ActiveTip = 111
    /\ LET ctype == BlockfileType(112)
           cur == IF ctype = "ASSUMED" THEN assumedCursor ELSE normalCursor
           nf == IF fileKind[cur] = "FULL" THEN MaxFile + 1 ELSE cur
       IN
       /\ normalCursor' = IF ctype = "NORMAL" THEN nf ELSE normalCursor
       /\ assumedCursor' = IF ctype = "ASSUMED" THEN nf ELSE assumedCursor
       /\ fileKind' = [fileKind EXCEPT ![nf] = "SMALL"]
       /\ fileFirst' = [fileFirst EXCEPT ![nf] = AddFirst(nf, 112)]
       /\ fileLast' = [fileLast EXCEPT ![nf] = 401]
       /\ snapTip' = IF numCS = 2 THEN 401 ELSE snapTip
       /\ ibdTip' = IF numCS = 1 THEN 401 ELSE ibdTip
       /\ UNCHANGED <<headersReady, numCS, snapStatus, snapHeight,
                      havePruned, lockH, preSnapOnDisk, undoCrash, restarted>>

ReorgSnap ==
    /\ ~undoCrash
    /\ ActiveTip = 401
    /\ LET ctype == BlockfileType(401)
           nf == IF ctype = "ASSUMED" THEN assumedCursor ELSE normalCursor
       IN
       /\ lockH' = IF Mut = "disconnect_no_rewind" THEN lockH
                   ELSE IF lockH > 400 THEN 400 ELSE lockH
       /\ fileLast' = [fileLast EXCEPT ![nf] = 402]
       /\ snapTip' = IF numCS = 2 THEN 402 ELSE snapTip
       /\ ibdTip' = IF numCS = 1 THEN 402 ELSE ibdTip
       /\ UNCHANGED <<headersReady, numCS, snapStatus, snapHeight,
                      normalCursor, assumedCursor, fileKind, fileFirst,
                      havePruned, preSnapOnDisk, undoCrash, restarted>>

SetLock0 ==
    /\ ~undoCrash
    /\ ActiveTip >= 401
    /\ lockH # 0
    /\ lockH' = 0
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                   havePruned, preSnapOnDisk, undoCrash, restarted>>

SetLock121 ==
    /\ ~undoCrash
    /\ ActiveTip >= 401
    /\ lockH # 121
    /\ lockH' = 121
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                   havePruned, preSnapOnDisk, undoCrash, restarted>>

SetLock122 ==
    /\ ~undoCrash
    /\ ActiveTip >= 401
    /\ lockH # 122
    /\ lockH' = 122
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                   havePruned, preSnapOnDisk, undoCrash, restarted>>

SetLock401 ==
    /\ ~undoCrash
    /\ ActiveTip = 401
    /\ lockH # 401
    /\ lockH' = 401
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                   havePruned, preSnapOnDisk, undoCrash, restarted>>

DelLock ==
    /\ ~undoCrash
    /\ lockH # -1
    /\ lockH' = -1
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, fileKind, fileFirst, fileLast,
                   havePruned, preSnapOnDisk, undoCrash, restarted>>

ManualPrune ==
    /\ ~undoCrash
    /\ ActiveTip >= 111
    /\ fileKind' = [f \in Files |-> IF CanPruneFile(f) THEN "PRUNED" ELSE fileKind[f]]
    /\ fileFirst' = [f \in Files |-> IF CanPruneFile(f) THEN 0 ELSE fileFirst[f]]
    /\ fileLast' = [f \in Files |-> IF CanPruneFile(f) THEN 0 ELSE fileLast[f]]
    /\ havePruned' = (havePruned \/ (\E f \in Files : CanPruneFile(f)))
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, assumedCursor, lockH, preSnapOnDisk, undoCrash, restarted>>

Restart ==
    /\ ~undoCrash
    /\ restarted < MaxRestarts
    /\ (numCS = 2 \/ havePruned)
    /\ restarted' = restarted + 1
    /\ lockH' = -1
    /\ LET normSet == IF Mut = "restart_skips_pruned_cursor"
                      THEN {f \in 0..MaxFile : fileKind[f] \in {"SMALL", "FULL"} /\ fileLast[f] < SnapH}
                      ELSE {f \in 0..MaxFile : fileLast[f] < SnapH}
           assuSet == {f \in 0..MaxFile : fileLast[f] >= SnapH}
           p1Norm == IF normSet # {} THEN MaxOf(normSet) ELSE 0
           p1Assu == IF assuSet # {} THEN MaxOf(assuSet) ELSE -1
       IN
       IF numCS = 1 THEN
           /\ normalCursor' = MaxFile
           /\ assumedCursor' = -1
           /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                          fileKind, fileFirst, fileLast, havePruned, preSnapOnDisk, undoCrash>>
       ELSE IF snapStatus = "UNVALIDATED" THEN
           /\ normalCursor' = p1Norm
           /\ assumedCursor' = p1Assu
           /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                          fileKind, fileFirst, fileLast, havePruned, preSnapOnDisk, undoCrash>>
       ELSE
           /\ numCS' = 1
           /\ snapStatus' = "NONE"
           /\ ibdTip' = snapTip
           /\ snapTip' = 0
           /\ snapHeight' = -1
           /\ normalCursor' = MaxFile
           /\ assumedCursor' = IF Mut = "cleanup_clears_assumed_cursor" THEN -1 ELSE p1Assu
           /\ UNCHANGED <<headersReady, fileKind, fileFirst, fileLast,
                          havePruned, preSnapOnDisk, undoCrash>>

UnprunedRestart ==
    /\ ~undoCrash
    /\ numCS = 1
    /\ havePruned
    /\ lockH = -1
    /\ normalCursor = MaxFile
    /\ assumedCursor' = -1
    /\ UNCHANGED <<headersReady, numCS, snapStatus, ibdTip, snapTip, snapHeight,
                   normalCursor, fileKind, fileFirst, fileLast, havePruned, lockH,
                   preSnapOnDisk, undoCrash, restarted>>

RestartUnpruned == Mut # "allow_unpruned_restart" /\ UnprunedRestart

RestartUnprunedOk == Mut = "allow_unpruned_restart" /\ UnprunedRestart

Next ==
    \/ SyncHeaders
    \/ ReceivePreSnap110
    \/ ActivateSnapshot
    \/ AdvanceIBD109
    \/ AdvanceIBD110
    \/ ReceiveSnapBlk111
    \/ ReceiveSnapBatch
    \/ ReorgSnap
    \/ SetLock0
    \/ SetLock121
    \/ SetLock122
    \/ SetLock401
    \/ DelLock
    \/ ManualPrune
    \/ Restart
    \/ RestartUnpruned
    \/ RestartUnprunedOk

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(AdvanceIBD109)
    /\ WF_vars(AdvanceIBD110)
    /\ WF_vars(DelLock)
    /\ SF_vars(ManualPrune)
    /\ WF_vars(Restart)

TypeOK ==
    /\ headersReady \in BOOLEAN
    /\ numCS \in {1, 2}
    /\ snapStatus \in SnapStatuses
    /\ ibdTip \in IbdTips
    /\ snapTip \in SnapTips
    /\ snapHeight \in SnapHeights
    /\ normalCursor \in Files
    /\ assumedCursor \in -1..3
    /\ fileKind \in [Files -> FileKinds]
    /\ fileFirst \in [Files -> FirstVals]
    /\ fileLast \in [Files -> LastVals]
    /\ havePruned \in BOOLEAN
    /\ lockH \in LockVals
    /\ preSnapOnDisk \in BOOLEAN
    /\ undoCrash \in BOOLEAN
    /\ restarted \in 0..MaxRestarts

ComponentInvs ==
    /\ AU!AbsTypeOK
    /\ AU!AbsSingleActive
    /\ AU!AbsBgStopsAtTarget
    /\ CS!AbsTypeOK
    /\ CS!AbsTipValid

NoPreSnapFilePrunedWhileUnval ==
    (numCS = 2 /\ snapStatus = "UNVALIDATED") => fileKind[0] # "PRUNED"

TipFileNeverPruned ==
    /\ fileKind[MaxFile] \in {"SMALL", "FULL"}
    /\ ActiveTip > SnapH => \E f \in 0..MaxFile : fileKind[f] \in {"SMALL", "FULL"} /\ fileLast[f] >= ActiveTip

BlockfileTypeIsolation ==
    (snapHeight = SnapH /\ assumedCursor # -1 /\ ~preSnapOnDisk) => normalCursor # assumedCursor

PruneRespectsMinBlocks ==
    havePruned => ActiveTip > MinBlocksToKeep

SnapHeightMatchesChainstates ==
    (snapHeight = SnapH) <=> (numCS = 2)

LockRewoundOnReorg ==
    (ActiveTip = 402) => lockH <= 400

PruneLockProtected111 ==
    (lockH = 121 /\ ActiveTip >= 401 /\ fileKind[1] = "FULL") =>
        ~(CanPruneFile(1))

NoUndoCursorCrash ==
    ~undoCrash

NoPrunedCursorHijack ==
    (snapStatus # "VALIDATED") => fileKind[normalCursor] # "PRUNED"

NoCleanupStaleAssumedCursor ==
    (numCS = 1) => assumedCursor = -1

PruneLockFloorSafe ==
    (lockH >= 0 /\ lockH <= PruneLockBuffer + 1) => (LastPruneHeight <= lockH)

BgValidationTipDataPreserved ==
    (numCS = 2 /\ snapStatus = "UNVALIDATED") => HasBlockData(TipIdOf(ibdTip))

ActiveTipDataPreserved ==
    (numCS = 1 \/ ActiveTip > SnapH) => HasBlockData(TipIdOf(ActiveTip))

PruneLockProtectsAllFiles ==
    (lockH >= PruneLockBuffer + 1 /\ ActiveTip >= 401) =>
        \A f \in Files :
            (fileKind[f] \in {"SMALL", "FULL"} /\ fileLast[f] >= lockH - PruneLockBuffer) =>
                ~CanPruneFile(f)

PostCleanupCursorCoversLiveFiles ==
    /\ normalCursor \in 0..MaxFile
    /\ (numCS = 1) =>
           \A f \in Files : fileKind[f] \in {"SMALL", "FULL"} => f <= normalCursor

PrunedFileRangeZeroed ==
    \A f \in Files : fileKind[f] = "PRUNED" => (fileFirst[f] = 0 /\ fileLast[f] = 0)

WPrunedAssumedWhileUnval ==
    ~(numCS = 2 /\ snapStatus = "UNVALIDATED" /\ fileKind[1] = "PRUNED" /\ fileKind[0] = "SMALL")

WPrunedCursorHijackReuse ==
    ~(numCS = 2 /\ snapStatus = "UNVALIDATED" /\ normalCursor = 1 /\ fileKind[1] = "SMALL" /\ fileFirst[1] = 109 /\ fileLast[1] = 109)

WValidatedPrunesNormal ==
    ~(snapStatus = "VALIDATED" /\ fileKind[0] = "PRUNED")

WLockReorgRewind ==
    ~(ActiveTip = 402 /\ lockH = 400)

WLockSelectivePrune ==
    ~(snapStatus = "VALIDATED" /\ lockH = 121 /\ fileKind[0] = "PRUNED" /\ fileKind[1] = "FULL")

WCleanupRestart ==
    ~(numCS = 1 /\ ibdTip >= 401 /\ havePruned /\ restarted >= 1)

SnapshotEventuallyValidated ==
    (numCS = 2 /\ snapStatus = "UNVALIDATED") ~> (snapStatus = "VALIDATED" \/ numCS = 1)

PreSnapEventuallyPruned ==
    (ActiveTip >= 401) ~> (fileKind[0] = "PRUNED")

SnapshotCleanupOnRestart ==
    (numCS = 2 /\ snapStatus = "VALIDATED" /\ restarted < MaxRestarts) ~> (numCS = 1)

====
