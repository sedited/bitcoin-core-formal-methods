---- MODULE ClusterLinearizeRef ----
EXTENDS ClusterLinearize

AbsTotalFee == SetFee(used, fee)
AbsTotalSize == SetSize(used, sz)
AbsChunkCount == Len(chunks)

If == INSTANCE ClusterLinearize_If WITH
    MaxTx <- MaxTx,
    FeeDomain <- FeeDomain,
    SizeDomain <- SizeDomain,
    absUsed <- used,
    absTotalFee <- AbsTotalFee,
    absTotalSize <- AbsTotalSize,
    absChunkCount <- AbsChunkCount,
    absOptimal <- isOpt,
    absLastCmp <- lastCmp

RefTypeOK == If!AbsTypeOK
RefTotalsConsistent == If!AbsTotalsConsistent
RefHelpers ==
    /\ If!CanAddTx(used) = (Cardinality(used) < MaxTx)
    /\ (\A t \in used : If!CanRemoveTx(used, t))
    /\ If!IsDiagNonDegrading(lastCmp) = (lastCmp \in {0, 1})
RefSpec == If!AbsSpec

====
