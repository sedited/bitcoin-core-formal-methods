---- MODULE MiniMinerRef ----
EXTENDS MiniMiner

AbsDeps == {<<p, t>> \in mp \X mp : p \in parents[t]}

If == INSTANCE MiniMiner_If WITH
    Txs <- TX,
    absMp <- mp,
    absDeps <- AbsDeps,
    absFee <- fee,
    absSize <- sz,
    absReady <- ready,
    absInBlock <- inBlock,
    absRem <- rem,
    absIncOrder <- incOrder

RefTypeOK == If!AbsTypeOK
RefDisjoint == If!AbsDisjointSelected
RefTopological == If!AbsTopologicalSelected
RefOrder == If!AbsOrderTopological
RefHelpers ==
    /\ \A t \in TX : If!AbsNeedsBump(t, inBlock) = (t \in mp /\ t \notin inBlock)
    /\ (phase = "done" /\ mode = "bump" /\ Mut = "none") =>
         \A t \in rem :
            If!AbsBumpFeeForTarget(targetRate, ancSz[t], ancFee[t], sz[t], fee[t]) = CalcTxBump(t)
RefSpec == If!AbsSpec

====
