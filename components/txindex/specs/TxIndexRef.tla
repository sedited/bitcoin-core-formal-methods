---- MODULE TxIndexRef ----
EXTENDS TxIndex

AbsIndexed ==
    {b \in Blocks :
        blockHashToSeq[b] /= NoSeq
        \/ (hasLegacy /\ \E t \in BlockTxs[b] : legacyEntries[t] = b)}

If == INSTANCE TxIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absChainTip <- chainTip,
    absFlushedTip <- flushedTip,
    absSynced <- synced,
    absBestBlock <- bestBlock,
    absCommittedBlock <- EffectiveDbBest,
    absIndexedBlocks <- AbsIndexed

RefTypeOK == If!AbsTypeOK
RefSyncedCoversNonGenesis == If!AbsSyncedCoversNonGenesis
RefGenesisExcluded == If!AbsGenesisExcluded
RefCommittedHeightBounded == If!AbsCommittedHeightBounded
RefHelpers ==
    /\ ~If!TxIndexAllowPrune
    /\ If!CanCommitTxIndex(bestBlock, flushedTip) =
           (bestBlock /= NoBlock /\ flushedTip /= NoBlock /\ bestBlock \in AOS[flushedTip])
    /\ (initialized /\ ~corruptErr /\ synced) => If!IsActiveNonGenesisCovered(chainTip, AbsIndexed)
RefSpec == If!AbsSpec

====
