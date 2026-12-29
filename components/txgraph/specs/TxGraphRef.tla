---- MODULE TxGraphRef ----
EXTENDS TxGraph

MainEff == EffectiveGraph(main)
StgEff == IF haveStaging THEN EffectiveGraph(stg) ELSE [txs |-> {}, anc |-> EmptyAnc]

If == INSTANCE TxGraph_If WITH
  MaxTx <- MaxTx,
  MaxClusterCount <- MaxClusterCount,
  MaxClusterSize <- MaxClusterSize,
  absMainTxs <- MainEff.txs,
  absMainAnc <- MainEff.anc,
  absHaveStaging <- haveStaging,
  absStgTxs <- StgEff.txs,
  absStgAnc <- StgEff.anc,
  absFee <- txFee,
  absSize <- txSize

RefTypeOK == If!AbsTypeOK
RefHelpers ==
  /\ If!GraphOversized(MainEff.txs, MainEff.anc, txSize) = TrueIsOversized(main, txSize)
  /\ (haveStaging => (If!GraphOversized(StgEff.txs, StgEff.anc, txSize) = TrueIsOversized(stg, txSize)))
  /\ If!GraphComponents(MainEff.txs, MainEff.anc) = Components(MainEff.txs, MainEff.anc)
RefSpec == If!AbsSpec

====
