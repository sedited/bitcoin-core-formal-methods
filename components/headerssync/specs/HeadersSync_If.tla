---- MODULE HeadersSync_If ----
EXTENDS Naturals, Integers

CONSTANTS Wmin, MaxComm, MaxBuf

VARIABLES absPhase, absWork, absCommCount, absBufCount, absBestWork

absVars == <<absPhase, absWork, absCommCount, absBufCount, absBestWork>>

SyncPhases == {"NONE", "PRE", "RE"}

AntiDoSWorkThreshold(wmin, nearTipWork) ==
    IF nearTipWork > wmin THEN nearTipWork ELSE wmin

NeedsPreSync(isAncestor, work, wmin) ==
    ~isAncestor /\ work < wmin

CommitAtHeight(h, period, offset) ==
    (h % period) = offset

ShouldReleaseBuf(allReached, bufLen, bufCap) ==
    IF allReached THEN bufLen
    ELSE IF bufLen > bufCap THEN bufLen - bufCap
    ELSE 0

CanStartSyncPeer(alreadySync, nSync, synced) ==
    ~alreadySync /\ (nSync = 0 \/ synced)

CanTimeoutSyncPeer(isSync, armed, nSync, synced, liveOtherPref) ==
    isSync /\ armed /\ ~synced /\ nSync = 1 /\ liveOtherPref >= 1

AbsInit ==
    /\ absPhase = "NONE"
    /\ absWork = 0
    /\ absCommCount = 0
    /\ absBufCount = 0
    /\ absBestWork \in Nat

AbsTypeOK ==
    /\ absPhase \in SyncPhases
    /\ absWork \in Nat
    /\ absCommCount \in 0..MaxComm
    /\ absBufCount \in 0..MaxBuf
    /\ absBestWork \in Nat

AbsMemoryBound ==
    absPhase = "NONE" \/ (absCommCount <= MaxComm /\ absBufCount <= MaxBuf)

AbsPreBelowTarget ==
    (absPhase = "PRE") => absWork < Wmin

AbsPre ==
    /\ absPhase' = "PRE"
    /\ absWork' \in 0..(Wmin - 1)
    /\ absCommCount' \in 0..MaxComm
    /\ absBufCount' = 0
    /\ UNCHANGED absBestWork

AbsToRedl ==
    /\ absPhase' = "RE"
    /\ absWork' \in Nat
    /\ absWork' >= Wmin
    /\ absCommCount' \in 0..MaxComm
    /\ absBufCount' \in 0..MaxBuf
    /\ UNCHANGED absBestWork

AbsStepRedl ==
    /\ absPhase = "RE"
    /\ absPhase' = "RE"
    /\ absCommCount' \in 0..absCommCount
    /\ absBufCount' \in 0..MaxBuf
    /\ absBestWork' \in Nat
    /\ absBestWork' >= absBestWork
    /\ UNCHANGED absWork

AbsFinishOrStore ==
    /\ absPhase' = "NONE"
    /\ absWork' = 0
    /\ absCommCount' = 0
    /\ absBufCount' = 0
    /\ absBestWork' \in Nat
    /\ absBestWork' >= absBestWork

AbsNext ==
    \/ AbsPre
    \/ AbsToRedl
    \/ AbsStepRedl
    \/ AbsFinishOrStore

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
