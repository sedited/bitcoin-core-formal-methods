---- MODULE BlockFilterIndexRef ----
EXTENDS BlockFilterIndex

AbsIndexed == {b \in Blocks : CanLookupFilter(b)}

If == INSTANCE BlockFilterIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absChainTip <- chainTip,
    absFlushedTip <- flushedTip,
    absSynced <- synced,
    absBestBlock <- bestBlock,
    absCommittedBlock <- dbBestBlock,
    absIndexedBlocks <- AbsIndexed

RefTypeOK == If!AbsTypeOK
RefSyncedCoversChain == If!AbsSyncedCoversChain
RefCommittedHeightBounded == If!AbsCommittedHeightBounded
RefHelpers ==
    /\ initialized => (If!FilterPruneFloor(bestBlock) = pruneLock)
    /\ If!CanCommitIndex(bestBlock, flushedTip) = (bestBlock /= NoBlock /\ flushedTip /= NoBlock /\ bestBlock \in AOS[flushedTip])
    /\ (initialized /\ ~initFailed /\ synced) => If!IsActiveChainCovered(chainTip, AbsIndexed)
RefSpec == If!AbsSpec

====
