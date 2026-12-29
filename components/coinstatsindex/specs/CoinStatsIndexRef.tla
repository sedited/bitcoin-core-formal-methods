---- MODULE CoinStatsIndexRef ----
EXTENDS CoinStatsIndex

AbsIndexed == {b \in Blocks : CanLookupOne(b)}
AbsUnspendables == unspGenesis + unspBip30 + unspScripts + unspUnclaimed

If == INSTANCE CoinStatsIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    BaseHeight <- BaseHeight,
    NumCoins <- NumCoins,
    absChainTip <- chainTip,
    absFlushedTip <- flushedTip,
    absSynced <- synced,
    absBestBlock <- bestBlock,
    absCommittedBlock <- dbBestBlock,
    absIndexedBlocks <- AbsIndexed,
    absMuHash <- muhash,
    absTotalAmount <- totalAmount,
    absTotalUnspendables <- AbsUnspendables,
    absTotalSubsidy <- totalSubsidy

RefTypeOK == If!AbsTypeOK
RefSyncedCoversChain == If!AbsSyncedCoversChain
RefCommittedHeightBounded == If!AbsCommittedHeightBounded
RefConservation == If!AbsConservation
RefHelpers ==
    /\ (initialized /\ ~initFailed /\ ~revertFailed /\ synced) => (If!StatsPruneFloor(bestBlock) = pruneLock)
    /\ If!CanCommitStats(bestBlock, flushedTip) = (bestBlock /= NoBlock /\ flushedTip /= NoBlock /\ bestBlock \in AOS[flushedTip])
    /\ (initialized /\ ~initFailed /\ ~revertFailed /\ synced) => If!IsActiveChainStatsCovered(chainTip, AbsIndexed)
RefSpec == If!AbsSpec

====
