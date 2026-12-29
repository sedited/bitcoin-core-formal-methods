------------------------------- MODULE ChainSelectRef -------------------------------
EXTENDS MCChainSelect

If == INSTANCE ChainSelect_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absHdr <- hdr,
    absData <- data,
    absFailed <- failed,
    absTip <- tip

RefTypeOK == If!AbsTypeOK /\ data \subseteq hdr /\ failed \subseteq hdr
RefFailedClosed == LockFree => If!AbsFailedClosed
RefTipValid == LockFree => If!AbsTipValid
RefQuiesceSettled ==
    Quiet => (tip \in If!MostWorkTargets(hdr, data, failed, tip) \/ \E b \in hdr : b \notin data /\ b \in ntx)
RefHelpers ==
    /\ \A b \in hdr \ {0} : Par[b] \in hdr
    /\ (LockFree => \A b \in failed : If!MarkFailed(hdr, failed, b) = failed)
    /\ (LockFree => \A b \in If!UsableBlocks(hdr, data, failed) : Eligible(b))
    /\ (Quiet => \A b \in If!MostWorkTargets(hdr, data, failed, tip) : CW[b] <= CW[tip])

RefActionMatch ==
    /\ \A b \in Blocks : RecvHeader(b) => (If!HeaderAcceptable(hdr, failed, b) /\ If!AbsRecvHeader(b))
    /\ \A b \in Blocks : RecvBlock(b) => If!AbsRecvBlock(b)
    /\ \A b \in Blocks : RecvEarlyBad(b) => If!AbsFailBlock(b)
    /\ \A b \in Blocks : Reconsider(b) => If!AbsReconsider(b)
    /\ \A b \in Blocks : FlushStart({b}) => If!AbsPrune({b})
    /\ (~Restart => (If!AbsStep /\ If!AbsBatchStep))
    /\ (Restart => If!AbsRestartStep)

RefSpec ==
    /\ If!AbsSpec
    /\ [][RefActionMatch]_vars

RefNoRestartSpec ==
    /\ If!AbsStepSpec
    /\ If!AbsBatchStepSpec

=============================================================================
