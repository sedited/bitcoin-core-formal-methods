---- MODULE AssumeUTXO ----
EXTENDS Naturals, FiniteSets, TLC, Util

CONSTANTS
    AllowCorrupt,
    MaxRestarts,
    Mut

VARIABLES
    headersReady,
    numCS,
    ibdTip,
    diskTip,
    bgHasTarget,
    bgHasTargetHash,
    snapStatus,
    snapTip,
    snapDir,
    corruptBg,
    maxValHeight,
    activateOk,
    restartOk,
    restarted,
    callOk

sv == <<
    headersReady, numCS, ibdTip, diskTip, bgHasTarget, bgHasTargetHash,
    snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
    activateOk, restartOk, restarted
>>

vars == <<sv, callOk>>

Tips == 0..5
Statuses == {"NONE", "UNVALIDATED", "VALIDATED", "INVALID"}
Dirs == {"NONE", "ACTIVE", "INVALID"}
SnapH == 2

CurrentCandidates ==
    (IF ~bgHasTarget THEN {"ibd"} ELSE {})
    \union
    (IF numCS = 2 /\ snapStatus # "INVALID" THEN {"snap"} ELSE {})

ActiveTip ==
    IF numCS = 2 /\ snapStatus # "INVALID" THEN snapTip ELSE ibdTip

ActiveIsValidated ==
    IF numCS = 2 /\ snapStatus # "INVALID"
    THEN snapStatus = "VALIDATED"
    ELSE TRUE

Init ==
    /\ headersReady = FALSE
    /\ numCS = 1
    /\ ibdTip = 0
    /\ diskTip = 0
    /\ bgHasTarget = FALSE
    /\ bgHasTargetHash = FALSE
    /\ snapStatus = "NONE"
    /\ snapTip = 0
    /\ snapDir = "NONE"
    /\ corruptBg = FALSE
    /\ maxValHeight = 0
    /\ activateOk = TRUE
    /\ restartOk = TRUE
    /\ restarted = 0
    /\ callOk = FALSE

SyncHeaders ==
    /\ ~headersReady
    /\ headersReady' = TRUE
    /\ UNCHANGED <<numCS, ibdTip, diskTip, bgHasTarget, bgHasTargetHash,
                   snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
                   activateOk, restartOk, restarted, callOk>>

ActivateSnapValid ==
    LET exactCan == (numCS = 1) /\ headersReady /\ (ibdTip < SnapH)
        condNum == IF Mut = "double_activate" THEN (numCS = 1 \/ snapStatus = "UNVALIDATED") ELSE (numCS = 1)
        condHdr == IF Mut = "allow_activate_without_header" THEN TRUE ELSE headersReady
        condWork == IF Mut = "allow_activate_past_snap" THEN TRUE ELSE (ibdTip < SnapH)
        modelCan == condNum /\ condHdr /\ condWork
    IN
    /\ callOk' = modelCan
    /\ IF modelCan THEN
           /\ numCS' = 2
           /\ bgHasTarget' = TRUE
           /\ bgHasTargetHash' = FALSE
           /\ snapStatus' = "UNVALIDATED"
           /\ snapTip' = SnapH
           /\ snapDir' = "ACTIVE"
           /\ activateOk' = (activateOk /\ exactCan)
           /\ UNCHANGED <<headersReady, ibdTip, diskTip, corruptBg, maxValHeight,
                          restartOk, restarted>>
       ELSE
           UNCHANGED sv

ActivateSnapBadBase ==
    /\ callOk' = FALSE
    /\ UNCHANGED sv

ActivateSnapBadHash ==
    LET ok == Mut = "allow_bad_snap_hash" /\ numCS = 1 /\ headersReady /\ ibdTip < SnapH IN
    /\ callOk' = ok
    /\ IF ok THEN
           /\ numCS' = 2
           /\ bgHasTarget' = TRUE
           /\ bgHasTargetHash' = FALSE
           /\ snapStatus' = "UNVALIDATED"
           /\ snapTip' = SnapH
           /\ snapDir' = "ACTIVE"
           /\ activateOk' = FALSE
           /\ UNCHANGED <<headersReady, ibdTip, diskTip, corruptBg, maxValHeight,
                          restartOk, restarted>>
       ELSE
           UNCHANGED sv

CorruptBgCoins ==
    /\ AllowCorrupt
    /\ numCS = 2
    /\ snapStatus = "UNVALIDATED"
    /\ ibdTip < SnapH
    /\ ~corruptBg
    /\ corruptBg' = TRUE
    /\ UNCHANGED <<headersReady, numCS, ibdTip, diskTip, bgHasTarget, bgHasTargetHash,
                   snapStatus, snapTip, snapDir, maxValHeight,
                   activateOk, restartOk, restarted, callOk>>

AdvanceIBD ==
    \/ (/\ numCS = 1
        /\ headersReady
        /\ ibdTip < SnapH
        /\ ibdTip' = ibdTip + 1
        /\ diskTip' = Max(diskTip, ibdTip + 1)
        /\ maxValHeight' = Max(maxValHeight, ibdTip + 1)
        /\ UNCHANGED <<headersReady, numCS, bgHasTarget, bgHasTargetHash,
                       snapStatus, snapTip, snapDir, corruptBg,
                       activateOk, restartOk, restarted, callOk>>)
    \/ (/\ numCS = 2
        /\ snapStatus = "UNVALIDATED"
        /\ bgHasTarget
        /\ ibdTip < SnapH
        /\ Mut # "stall_bg_ibd"
        /\ LET nextH == ibdTip + 1 IN
           /\ diskTip' = Max(diskTip, nextH)
           /\ IF nextH < SnapH THEN
                  /\ ibdTip' = nextH
                  /\ UNCHANGED <<headersReady, numCS, bgHasTarget, bgHasTargetHash,
                                 snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
                                 activateOk, restartOk, restarted, callOk>>
              ELSE IF Mut = "skip_snap_finalize" THEN
                  /\ ibdTip' = SnapH
                  /\ UNCHANGED <<headersReady, numCS, bgHasTarget, bgHasTargetHash,
                                 snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
                                 activateOk, restartOk, restarted, callOk>>
              ELSE IF ~corruptBg THEN
                  /\ ibdTip' = SnapH
                  /\ snapStatus' = "VALIDATED"
                  /\ bgHasTargetHash' = TRUE
                  /\ maxValHeight' = Max(maxValHeight, snapTip)
                  /\ UNCHANGED <<headersReady, numCS, bgHasTarget,
                                 snapTip, snapDir, corruptBg,
                                 activateOk, restartOk, restarted, callOk>>
              ELSE IF Mut = "promote_on_mismatch" THEN
                  /\ ibdTip' = SnapH
                  /\ snapStatus' = "VALIDATED"
                  /\ bgHasTargetHash' = TRUE
                  /\ maxValHeight' = Max(maxValHeight, snapTip)
                  /\ UNCHANGED <<headersReady, numCS, bgHasTarget,
                                 snapTip, snapDir, corruptBg,
                                 activateOk, restartOk, restarted, callOk>>
              ELSE
                  /\ ibdTip' = SnapH
                  /\ snapStatus' = "INVALID"
                  /\ bgHasTarget' = (Mut = "invalid_keeps_target")
                  /\ snapDir' = "INVALID"
                  /\ maxValHeight' = Max(maxValHeight, SnapH)
                  /\ UNCHANGED <<headersReady, numCS, bgHasTargetHash,
                                 snapTip, corruptBg,
                                 activateOk, restartOk, restarted, callOk>>)
    \/ (/\ Mut = "bg_passes_target"
        /\ numCS = 2
        /\ bgHasTarget
        /\ ibdTip = SnapH
        /\ snapStatus = "VALIDATED"
        /\ ibdTip' = SnapH + 1
        /\ diskTip' = Max(diskTip, SnapH + 1)
        /\ UNCHANGED <<headersReady, numCS, bgHasTarget, bgHasTargetHash,
                       snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
                       activateOk, restartOk, restarted, callOk>>)

AdvanceSnapA ==
    \/ (/\ numCS = 2
        /\ snapStatus \in {"UNVALIDATED", "VALIDATED"}
        /\ snapTip \in {2, 3}
        /\ snapTip' = snapTip + 1
        /\ diskTip' = Max(diskTip, snapTip + 1)
        /\ maxValHeight' = IF snapStatus = "VALIDATED" THEN Max(maxValHeight, snapTip + 1) ELSE maxValHeight
        /\ UNCHANGED <<headersReady, numCS, ibdTip, bgHasTarget, bgHasTargetHash,
                       snapStatus, snapDir, corruptBg,
                       activateOk, restartOk, restarted, callOk>>)
    \/ (/\ numCS = 1
        /\ ibdTip \in {2, 3}
        /\ LET newTip == Max(ibdTip + 1, diskTip) IN
           /\ ibdTip' = newTip
           /\ diskTip' = newTip
           /\ maxValHeight' = Max(maxValHeight, newTip)
        /\ UNCHANGED <<headersReady, numCS, bgHasTarget, bgHasTargetHash,
                       snapStatus, snapTip, snapDir, corruptBg,
                       activateOk, restartOk, restarted, callOk>>)

ReorgSnapB ==
    /\ numCS = 2
    /\ snapStatus \in {"UNVALIDATED", "VALIDATED"}
    /\ snapTip \in {3, 4}
    /\ snapTip' = 5
    /\ diskTip' = 5
    /\ maxValHeight' = IF snapStatus = "VALIDATED" THEN Max(maxValHeight, 5) ELSE maxValHeight
    /\ UNCHANGED <<headersReady, numCS, ibdTip, bgHasTarget, bgHasTargetHash,
                   snapStatus, snapDir, corruptBg,
                   activateOk, restartOk, restarted, callOk>>

Restart ==
    /\ restarted < MaxRestarts
    /\ ~(numCS = 2 /\ snapStatus = "INVALID" /\ bgHasTarget)
    /\ restarted' = restarted + 1
    /\ callOk' = TRUE
    /\ IF numCS = 1 THEN
           UNCHANGED <<headersReady, numCS, ibdTip, diskTip, bgHasTarget, bgHasTargetHash,
                       snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
                       activateOk, restartOk>>
       ELSE IF snapStatus = "UNVALIDATED" THEN
           UNCHANGED <<headersReady, numCS, ibdTip, diskTip, bgHasTarget, bgHasTargetHash,
                       snapStatus, snapTip, snapDir, corruptBg, maxValHeight,
                       activateOk, restartOk>>
       ELSE IF snapStatus = "VALIDATED" THEN
           LET newTip == IF Mut = "restart_drops_snap_work" THEN SnapH ELSE snapTip IN
           /\ numCS' = 1
           /\ ibdTip' = newTip
           /\ bgHasTarget' = FALSE
           /\ bgHasTargetHash' = FALSE
           /\ snapStatus' = "NONE"
           /\ snapTip' = 0
           /\ snapDir' = "NONE"
           /\ corruptBg' = FALSE
           /\ restartOk' = (restartOk /\ newTip = snapTip)
           /\ UNCHANGED <<headersReady, diskTip, maxValHeight, activateOk>>
       ELSE
           /\ numCS' = 1
           /\ bgHasTarget' = FALSE
           /\ bgHasTargetHash' = FALSE
           /\ snapStatus' = "NONE"
           /\ snapTip' = 0
           /\ corruptBg' = FALSE
           /\ UNCHANGED <<headersReady, ibdTip, diskTip, snapDir, maxValHeight,
                          activateOk, restartOk>>

Next ==
    \/ SyncHeaders
    \/ ActivateSnapValid
    \/ ActivateSnapBadBase
    \/ ActivateSnapBadHash
    \/ CorruptBgCoins
    \/ AdvanceIBD
    \/ AdvanceSnapA
    \/ ReorgSnapB
    \/ Restart

Spec == Init /\ [][Next]_vars

LiveSpec == Spec /\ WF_vars(AdvanceIBD)

TypeOK ==
    /\ headersReady \in BOOLEAN
    /\ numCS \in {1, 2}
    /\ ibdTip \in Tips
    /\ diskTip \in Tips
    /\ bgHasTarget \in BOOLEAN
    /\ bgHasTargetHash \in BOOLEAN
    /\ snapStatus \in Statuses
    /\ snapTip \in Tips
    /\ snapDir \in Dirs
    /\ corruptBg \in BOOLEAN
    /\ maxValHeight \in Tips
    /\ activateOk \in BOOLEAN
    /\ restartOk \in BOOLEAN
    /\ restarted \in 0..MaxRestarts
    /\ callOk \in BOOLEAN

SingleActiveChainstate ==
    Cardinality(CurrentCandidates) = 1

NoCorruptSnapshotPromotion ==
    /\ (corruptBg => snapStatus # "VALIDATED")
    /\ activateOk

RestartDeterminism ==
    restartOk

NoLostValidatedWork ==
    ActiveIsValidated => ActiveTip >= maxValHeight

MonotonicSnapshotValidation ==
    /\ (bgHasTargetHash => snapStatus = "VALIDATED")
    /\ (snapStatus = "VALIDATED" => (bgHasTargetHash /\ ibdTip >= SnapH /\ snapDir = "ACTIVE"))
    /\ (snapStatus = "INVALID" => (~bgHasTargetHash /\ ibdTip = SnapH /\ snapDir = "INVALID"))
    /\ (snapStatus = "NONE" => (numCS = 1 /\ ~bgHasTarget /\ ~bgHasTargetHash /\ snapTip = 0))

SnapStatusMonotonic ==
    [][(~Restart) =>
        /\ (snapStatus = "VALIDATED" => snapStatus' = "VALIDATED")
        /\ (snapStatus = "INVALID" => snapStatus' = "INVALID")
        /\ (snapStatus = "UNVALIDATED" => snapStatus' \in {"UNVALIDATED", "VALIDATED", "INVALID"})]_vars

BgStopsAtTarget ==
    (numCS = 2 /\ bgHasTarget) => ibdTip <= SnapH

WNoValidatedHandoff ==
    ~(numCS = 1 /\ ibdTip >= 3 /\ restarted >= 1)

WNoReorgDuringBg ==
    ~(numCS = 2 /\ snapStatus = "UNVALIDATED" /\ snapTip = 5 /\ ibdTip < SnapH)

WNoHashMismatchFallback ==
    ~(snapDir = "INVALID" /\ numCS = 1)

WNoRestartBeforeComplete ==
    ~(numCS = 2 /\ snapStatus = "UNVALIDATED" /\ restarted >= 1)

SnapValidationCompletes ==
    (snapStatus = "UNVALIDATED") ~> (snapStatus \in {"VALIDATED", "INVALID"})

ValidSnapReachesVal ==
    (snapStatus = "UNVALIDATED") ~> (snapStatus = "VALIDATED")

HeadersProgressToSnapH ==
    headersReady ~> (ibdTip >= SnapH)

====
