---- MODULE MempoolRef ----
EXTENDS ClusterMempool

If == INSTANCE Mempool_If WITH
  Txs <- Txs,
  In <- In,
  Out <- Out,
  Truc <- Truc,
  Size <- Size,
  MaxCluster <- MaxCluster,
  MaxPool <- MaxPool,
  MaxBytes <- MaxBytes,
  TrucMax <- TrucMax,
  TrucChildMax <- TrucChildMax,
  absMp <- mp,
  absDeps <- deps,
  absDelta <- delta,
  absMinFee <- minfee

RefTypeOK == If!AbsTypeOK
RefNoConflicts == quiet => If!AbsNoConflicts
RefDepsComplete == quiet => If!AbsDepsComplete
RefDepsSound == quiet => If!AbsDepsSound
RefTrucOK == (FeeMode /\ quiet) => If!AbsTrucOK

RefHelpers ==
  /\ quiet => ~If!MpOverLimit(mp)
  /\ quiet => \A t \in mp : If!MpConf({t}, mp \ {t}) = {}
  /\ quiet => \A t \in mp : If!MpPoolPar({t}, mp) \subseteq {p \in mp : <<p, t>> \in deps}
  /\ quiet => \A t \in mp : <<t, t>> \notin deps
  /\ quiet => \A t \in mp : gfee[t] = delta[t]
  /\ flags = {}
  /\ (FeeMode /\ quiet) => \A t \in mp : If!MpTrucSizeOk(t)

RefActionMatch ==
  /\ (((\E t \in Txs : ATMP({t}) \/ FTx(t)) \/ (\E p \in Packages : ATMP(Range(p)) \/ FPkg(p))) =>
        /\ \E r \in RemovalReasons : r \in {"CONFLICT", "REPLACED", "SIZELIMIT"} /\ If!AbsRemoveWithReason(mp \ mp', r)
        /\ (If!AbsAccept \/ UNCHANGED If!absVars))
  /\ ((\E b \in Blocks : Connect(b)) =>
        /\ \E r \in RemovalReasons : r = "BLOCK" /\ If!AbsRemoveWithReason(mp \ mp', r)
        /\ (If!AbsConnect \/ UNCHANGED If!absVars))
  /\ ((Disc \/ ReAdd \/ Update \/ RmReorg \/ Limit) =>
        /\ \E r \in RemovalReasons : r \in {"REORG", "SIZELIMIT"} /\ If!AbsRemoveWithReason(mp \ mp', r)
        /\ (If!AbsReorgStep \/ UNCHANGED If!absVars))
  /\ (Conn =>
        /\ \E r \in RemovalReasons : r = "BLOCK" /\ If!AbsRemoveWithReason(mp \ mp', r)
        /\ (If!AbsReorgStep \/ UNCHANGED If!absVars))
  /\ ((\E S \in (SUBSET mp) \ {{}} : Expire(S)) =>
        /\ \E r \in RemovalReasons : r = "EXPIRY" /\ If!AbsRemoveWithReason(mp \ mp', r)
        /\ If!AbsExpire)
  /\ ((\E t \in Txs, d \in {-1, 1} : Prioritise(t, d)) => (\E t \in Txs : If!AbsPrioritise(t)))
  /\ (DecayFee => If!AbsDecayFee)

RefSpec == If!AbsSpec /\ [][RefActionMatch]_vars

====
