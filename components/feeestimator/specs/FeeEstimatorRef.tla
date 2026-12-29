---- MODULE FeeEstimatorRef ----
EXTENDS FeeEstimator

AbsTracked == DOMAIN mapMemPoolTxs

If == INSTANCE FeeEstimator_If WITH
    TxIds <- TxIds,
    ShortScale <- 1,
    absBestH <- nBestSeenHeight,
    absTracked <- AbsTracked,
    absAgedFail <- hadFailAvg

RefTypeOK == If!AbsTypeOK

RefHelpers ==
    /\ If!CanTrackAtHeight(nBestSeenHeight, nBestSeenHeight)
    /\ ~If!CanTrackAtHeight(nBestSeenHeight + 1, nBestSeenHeight)
    /\ If!AllowsProcessBlock(nBestSeenHeight + 1, nBestSeenHeight)
    /\ ~If!AllowsProcessBlock(nBestSeenHeight, nBestSeenHeight)
    /\ \A t \in DOMAIN mapMemPoolTxs :
         If!CountsNonBlockFail(FALSE, mapMemPoolTxs[t].height, nBestSeenHeight) =
           (nBestSeenHeight > mapMemPoolTxs[t].height /\ (nBestSeenHeight - mapMemPoolTxs[t].height) >= shortStats.scale)

RefNoAgedNonBlockRemovalFail == If!AbsNoAgedNonBlockRemovalFail

RefSpec == If!AbsSpec

====
