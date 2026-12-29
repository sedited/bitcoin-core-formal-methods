---- MODULE HeadersSyncPeerRef ----
EXTENDS HeadersSyncPeer

AbsWork == IF inHsPhase = "NONE" THEN 0 ELSE inHsH

If == INSTANCE HeadersSync_If WITH
    Wmin <- WminH,
    MaxComm <- 0,
    MaxBuf <- 0,
    absPhase <- inHsPhase,
    absWork <- AbsWork,
    absCommCount <- 0,
    absBufCount <- 0,
    absBestWork <- bestH

RefTypeOK == If!AbsTypeOK
RefMemoryBound == If!AbsMemoryBound
RefPreBelowTarget == If!AbsPreBelowTarget
RefHelpers ==
    /\ \A i \in OutPeers :
         If!CanStartSyncPeer(outSync[i], nSync, Synced) = (~outSync[i] /\ (nSync = 0 \/ Synced))
    /\ \A i \in OutPeers :
         If!CanTimeoutSyncPeer(outSync[i], outArmed[i], nSync, Synced, LivePref - 1)
           = (outSync[i] /\ outArmed[i] /\ ~Synced /\ nSync = 1 /\ LivePref - 1 >= 1)
    /\ If!NeedsPreSync(FALSE, bestH, WminH) = (bestH < WminH)
RefSpec == If!AbsSpec

====
