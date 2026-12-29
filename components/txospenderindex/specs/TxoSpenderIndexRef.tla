---- MODULE TxoSpenderIndexRef ----
EXTENDS TxoSpenderIndex

AbsIndexed == {b \in Blocks : EntriesOfBlock(b) /= {} /\ EntriesOfBlock(b) \subseteq spenderEntries}

If == INSTANCE TxoSpenderIndex_If WITH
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
    /\ ~If!AllowsPruning
    /\ If!CanCommitIndex(bestBlock, flushedTip) = (bestBlock /= NoBlock /\ flushedTip /= NoBlock /\ bestBlock \in AOS[flushedTip])
    /\ (initialized /\ synced) => If!IsActiveChainCovered(chainTip, AbsIndexed)
RefSpec == If!AbsSpec

====
