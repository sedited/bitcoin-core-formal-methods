---- MODULE RpcMining ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Util

CONSTANTS Mode, Mut

ASSUME Mode \in {"template", "prio", "submit"}
ASSUME Mut \in {
  "none",
  "cb_adds_delta",
  "ignore_segwit_rule",
  "stale_tip_cache",
  "ignore_prio_selection",
  "keep_delta_on_mine",
  "proposal_mutates_tip",
  "bad_blk_advances_tip",
  "fix_no_stale_cache",
  "stall_gbt_rebuild",
  "stall_cache_age"
}

AllTxs == {"tL", "tH"}

ActiveTxs ==
  CASE Mode = "template" -> {"tL"}
    [] Mode = "prio" -> {"tL", "tH"}
    [] OTHER -> {"tH"}

TxBaseFee == [t \in AllTxs |-> IF t = "tL" THEN 200 ELSE 10000]

Subsidy == 100000
MinRelayFee == 10
MinBlockFee == 480

ChainN == 3
Blocks == 0..(ChainN - 1)
ChainPar == [b \in Blocks |-> 0]
ChainW == [b \in Blocks |-> 1]

BaseFees(S) == SumOf(S, TxBaseFee)

ModFee(t, d) == TxBaseFee[t] + d[t]

ModFees(S, d) == SumOf(S, [t \in ActiveTxs |-> ModFee(t, d)])

SelFee(t, d) ==
  IF Mut = "ignore_prio_selection" THEN TxBaseFee[t] ELSE ModFee(t, d)

ExpectedOrder(P, d) ==
  LET incL == "tL" \in P /\ SelFee("tL", d) >= MinBlockFee
      incH == "tH" \in P /\ SelFee("tH", d) >= MinBlockFee
  IN IF incL /\ incH THEN
       IF SelFee("tL", d) > SelFee("tH", d) THEN <<"tL", "tH">> ELSE <<"tH", "tL">>
     ELSE IF incL THEN <<"tL">>
     ELSE IF incH THEN <<"tH">>
     ELSE <<>>

SymDiff(A, B) == (A \ B) \cup (B \ A)

VARIABLES
  hdrs,
  blks,
  tip,
  mp,
  confirmed,
  deltas,
  cacheTip,
  cacheTxs,
  cacheCbVal,
  cacheTxDirty,
  cacheAged,
  gbtRebuilt,
  rpcKind,
  rpcRes,
  rpcRulesOk,
  rpcTipChanged,
  rpcMpDelta,
  rpcHdrDelta,
  infoSnap

vars == <<
  hdrs, blks, tip, mp, confirmed, deltas,
  cacheTip, cacheTxs, cacheCbVal, cacheTxDirty, cacheAged, gbtRebuilt,
  rpcKind, rpcRes, rpcRulesOk, rpcTipChanged, rpcMpDelta, rpcHdrDelta, infoSnap
>>

CS == INSTANCE ChainSelect_If WITH
  N <- ChainN,
  Par <- ChainPar,
  W <- ChainW,
  absHdr <- hdrs,
  absData <- blks,
  absFailed <- {},
  absTip <- tip

MN == INSTANCE Mining_If WITH
  Slots <- {"gbt"},
  FeeThresh <- 1000,
  absTip <- 1 + tip,
  absFees <- BaseFees(Range(ExpectedOrder(mp, deltas))),
  absLive <- [s \in {"gbt"} |-> TRUE],
  absPrev <- [s \in {"gbt"} |-> 1 + cacheTip],
  absTfee <- [s \in {"gbt"} |-> BaseFees(Range(cacheTxs))],
  absIntr <- [s \in {"gbt"} |-> FALSE],
  absSubd <- [s \in {"gbt"} |-> cacheTip # tip],
  absRunning <- TRUE

MakeInfo(t, P, cTxs) ==
  [blocks |-> CS!Height[t],
   bestTip |-> t,
   pooledTx |-> Cardinality(P),
   nextHeight |-> CS!Height[t] + 1,
   curBlkTx |-> Len(cTxs)]

ZeroDeltas == [t \in ActiveTxs |-> 0]

Init ==
  /\ hdrs = {0}
  /\ blks = {0}
  /\ tip = 0
  /\ mp = {}
  /\ confirmed = {}
  /\ deltas = ZeroDeltas
  /\ cacheTip = 0
  /\ cacheTxs = <<>>
  /\ cacheCbVal = Subsidy
  /\ cacheTxDirty = FALSE
  /\ cacheAged = FALSE
  /\ gbtRebuilt = FALSE
  /\ rpcKind = "none"
  /\ rpcRes = "none"
  /\ rpcRulesOk = TRUE
  /\ rpcTipChanged = FALSE
  /\ rpcMpDelta = {}
  /\ rpcHdrDelta = {}
  /\ infoSnap = MakeInfo(0, {}, <<>>)

RpcKinds == {"none", "enter_mp", "prio", "prio_bad", "tick", "gbt", "proposal", "submit_blk", "submit_hdr", "hashps"}
RpcResults == {
  "none", "ok", "duplicate", "inconclusive", "duplicate-inconclusive",
  "err_rules", "err_dummy", "err_param", "err_minrelay",
  "high-hash", "prev-blk-not-found", "bad-txnmrklroot", "bad-cb-amount", "inconclusive-not-best-prevblk"
}

DeltaRange(t) ==
  IF t = "tL" THEN {0, 5000, 20000} ELSE {-10000, 0}

SeqRangeOK(s) ==
  /\ Len(s) <= Cardinality(ActiveTxs)
  /\ Range(s) \subseteq ActiveTxs
  /\ \A i, j \in 1..Len(s) : i # j => s[i] # s[j]

TypeOK ==
  /\ hdrs \subseteq Blocks
  /\ blks \subseteq Blocks
  /\ tip \in Blocks
  /\ mp \subseteq ActiveTxs
  /\ confirmed \subseteq ActiveTxs
  /\ mp \cap confirmed = {}
  /\ DOMAIN deltas = ActiveTxs
  /\ \A t \in ActiveTxs : deltas[t] \in DeltaRange(t)
  /\ cacheTip \in Blocks
  /\ SeqRangeOK(cacheTxs)
  /\ cacheCbVal \in Nat
  /\ cacheTxDirty \in BOOLEAN
  /\ cacheAged \in BOOLEAN
  /\ gbtRebuilt \in BOOLEAN
  /\ rpcKind \in RpcKinds
  /\ rpcRes \in RpcResults
  /\ rpcRulesOk \in BOOLEAN
  /\ rpcTipChanged \in BOOLEAN
  /\ rpcMpDelta \subseteq ActiveTxs
  /\ rpcHdrDelta \subseteq Blocks
  /\ infoSnap.blocks \in 0..1
  /\ infoSnap.bestTip \in Blocks
  /\ infoSnap.pooledTx \in 0..Cardinality(ActiveTxs)
  /\ infoSnap.nextHeight \in 1..2
  /\ infoSnap.curBlkTx \in 0..Cardinality(ActiveTxs)

EnterMempool(t) ==
  /\ t \in ActiveTxs
  /\ t \notin mp
  /\ t \notin confirmed
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "enter_mp"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcHdrDelta' = {}
  /\ IF ModFee(t, deltas) < MinRelayFee THEN
       /\ mp' = mp
       /\ cacheTxDirty' = cacheTxDirty
       /\ rpcRes' = "err_minrelay"
       /\ rpcMpDelta' = {}
     ELSE
       /\ mp' = mp \cup {t}
       /\ cacheTxDirty' = TRUE
       /\ rpcRes' = "ok"
       /\ rpcMpDelta' = {t}
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

Prioritise(t, d) ==
  /\ t \in ActiveTxs
  /\ t \notin confirmed
  /\ deltas[t] + d \in DeltaRange(t)
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = [deltas EXCEPT ![t] = @ + d]
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = IF t \in mp THEN TRUE ELSE cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "prio"
  /\ rpcRes' = "ok"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = {}
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

PrioritiseBadDummy(t) ==
  /\ Mode = "template"
  /\ t \in ActiveTxs
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "prio_bad"
  /\ rpcRes' = "err_dummy"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = {}
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

AdvanceTime ==
  /\ Mode # "submit"
  /\ Mut # "stall_cache_age"
  /\ ~cacheAged
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = TRUE
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "tick"
  /\ rpcRes' = "ok"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = {}
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

GetBlockTemplate(rules) ==
  /\ rules \in {"segwit", "none"}
  /\ ~(Mut = "stall_gbt_rebuild" /\ rules = "segwit" /\ cacheTip # tip)
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ rpcKind' = "gbt"
  /\ rpcRulesOk' = (rules = "segwit")
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = {}
  /\ IF rules = "none" /\ Mut # "ignore_segwit_rule" THEN
       /\ cacheTip' = cacheTip
       /\ cacheTxs' = cacheTxs
       /\ cacheCbVal' = cacheCbVal
       /\ cacheTxDirty' = cacheTxDirty
       /\ cacheAged' = cacheAged
       /\ gbtRebuilt' = FALSE
       /\ rpcRes' = "err_rules"
     ELSE
       LET tipStale == cacheTip # tip
           shouldRebuild ==
             IF Mut = "stale_tip_cache" THEN (tipStale \/ cacheTxDirty) /\ cacheAged
             ELSE IF Mut = "fix_no_stale_cache" THEN tipStale \/ cacheTxDirty
             ELSE tipStale \/ (cacheTxDirty /\ cacheAged)
           newTxs == ExpectedOrder(mp, deltas)
           newCb == IF Mut = "cb_adds_delta" THEN Subsidy + ModFees(Range(newTxs), deltas) ELSE Subsidy + BaseFees(Range(newTxs))
       IN IF shouldRebuild THEN
            /\ cacheTip' = tip
            /\ cacheTxs' = newTxs
            /\ cacheCbVal' = newCb
            /\ cacheTxDirty' = FALSE
            /\ cacheAged' = FALSE
            /\ gbtRebuilt' = TRUE
            /\ rpcRes' = "ok"
          ELSE
            /\ cacheTip' = cacheTip
            /\ cacheTxs' = cacheTxs
            /\ cacheCbVal' = cacheCbVal
            /\ cacheTxDirty' = cacheTxDirty
            /\ cacheAged' = cacheAged
            /\ gbtRebuilt' = FALSE
            /\ rpcRes' = "ok"
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

SubmitBlockMine ==
  /\ tip = 0
  /\ LET nextBlk == 1
         canUseTmpl == MN!CanSubmitSolution(1 + cacheTip, 1 + tip, cacheTip # tip, TRUE)
         minedSeq == IF canUseTmpl THEN cacheTxs ELSE <<>>
         minedSet == Range(minedSeq)
     IN /\ hdrs' = hdrs \cup {nextBlk}
        /\ blks' = blks \cup {nextBlk}
        /\ tip' = nextBlk
        /\ mp' = mp \ minedSet
        /\ confirmed' = confirmed \cup minedSet
        /\ deltas' =
             IF Mut = "keep_delta_on_mine" THEN deltas
             ELSE [t \in ActiveTxs |-> IF t \in minedSet THEN 0 ELSE deltas[t]]
        /\ cacheTip' = cacheTip
        /\ cacheTxs' = cacheTxs
        /\ cacheCbVal' = cacheCbVal
        /\ cacheTxDirty' = IF minedSet # {} THEN TRUE ELSE cacheTxDirty
        /\ cacheAged' = cacheAged
        /\ gbtRebuilt' = FALSE
        /\ rpcKind' = "submit_blk"
        /\ rpcRes' = "ok"
        /\ rpcRulesOk' = TRUE
        /\ rpcTipChanged' = (tip' # tip)
        /\ rpcMpDelta' = SymDiff(mp, mp')
        /\ rpcHdrDelta' = SymDiff(hdrs, hdrs')
        /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

SubmitBlockDup ==
  /\ Mode = "submit"
  /\ tip \in {1, 2}
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "submit_blk"
  /\ rpcRes' = "duplicate"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = {}
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

SubmitBlockHdr ==
  /\ Mode = "submit"
  /\ IF 2 \in blks THEN
       /\ hdrs' = hdrs
       /\ blks' = blks
       /\ tip' = tip
       /\ rpcRes' = "duplicate"
     ELSE IF tip = 0 THEN
       /\ hdrs' = hdrs \cup {2}
       /\ blks' = blks \cup {2}
       /\ tip' = 2
       /\ rpcRes' = "ok"
     ELSE
       /\ hdrs' = hdrs \cup {2}
       /\ blks' = blks \cup {2}
       /\ tip' = tip
       /\ rpcRes' = "inconclusive"
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "submit_blk"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = (tip' # tip)
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = SymDiff(hdrs, hdrs')
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

SubmitBlockInvalid(kind) ==
  /\ kind \in {"bad_pow", "bad_prev", "bad_merkle", "bad_cb_amt"}
  /\ LET mutAdvance == Mut = "bad_blk_advances_tip" /\ kind = "bad_cb_amt" /\ tip = 0
         nextBlk == 1
     IN /\ hdrs' = IF mutAdvance THEN hdrs \cup {nextBlk} ELSE hdrs
        /\ blks' = IF mutAdvance THEN blks \cup {nextBlk} ELSE blks
        /\ tip' = IF mutAdvance THEN nextBlk ELSE tip
        /\ rpcRes' =
             CASE kind = "bad_pow" -> "high-hash"
               [] kind = "bad_prev" -> "prev-blk-not-found"
               [] kind = "bad_merkle" -> "bad-txnmrklroot"
               [] OTHER -> "bad-cb-amount"
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "submit_blk"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = (tip' # tip)
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = SymDiff(hdrs, hdrs')
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

SubmitHeader(kind) ==
  /\ kind \in {"hdr_blk", "bad_pow", "bad_prev"}
  /\ IF kind = "hdr_blk" THEN
       /\ hdrs' = hdrs \cup {2}
       /\ rpcRes' = "ok"
     ELSE IF kind = "bad_pow" THEN
       /\ hdrs' = hdrs
       /\ rpcRes' = "high-hash"
     ELSE
       /\ hdrs' = hdrs
       /\ rpcRes' = "prev-blk-not-found"
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "submit_hdr"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = SymDiff(hdrs, hdrs')
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

Proposal(kind) ==
  /\ kind \in {"valid_nopow", "hdr_blk", "bad_merkle", "bad_cb_amt"}
  /\ LET mutAdvance == Mut = "proposal_mutates_tip" /\ kind = "valid_nopow" /\ tip = 0
         nextBlk == 1
     IN /\ hdrs' = IF mutAdvance THEN hdrs \cup {nextBlk} ELSE hdrs
        /\ blks' = IF mutAdvance THEN blks \cup {nextBlk} ELSE blks
        /\ tip' = IF mutAdvance THEN nextBlk ELSE tip
        /\ rpcRes' =
             CASE kind = "valid_nopow" -> "ok"
               [] kind = "hdr_blk" ->
                    IF 2 \in blks /\ tip = 2 THEN "duplicate"
                    ELSE IF 2 \in hdrs THEN "duplicate-inconclusive"
                    ELSE IF tip = 0 THEN "ok"
                    ELSE "inconclusive-not-best-prevblk"
               [] kind = "bad_merkle" -> "bad-txnmrklroot"
               [] OTHER -> "bad-cb-amount"
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "proposal"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = (tip' # tip)
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = SymDiff(hdrs, hdrs')
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

QueryHashPS(kind) ==
  /\ kind \in {"ok", "bad_nblocks", "bad_height"}
  /\ hdrs' = hdrs
  /\ blks' = blks
  /\ tip' = tip
  /\ mp' = mp
  /\ confirmed' = confirmed
  /\ deltas' = deltas
  /\ cacheTip' = cacheTip
  /\ cacheTxs' = cacheTxs
  /\ cacheCbVal' = cacheCbVal
  /\ cacheTxDirty' = cacheTxDirty
  /\ cacheAged' = cacheAged
  /\ gbtRebuilt' = FALSE
  /\ rpcKind' = "hashps"
  /\ rpcRes' = IF kind = "ok" THEN "ok" ELSE "err_param"
  /\ rpcRulesOk' = TRUE
  /\ rpcTipChanged' = FALSE
  /\ rpcMpDelta' = {}
  /\ rpcHdrDelta' = {}
  /\ infoSnap' = MakeInfo(tip', mp', cacheTxs')

TemplatePrioArgs == {<<"tL", 20000>>, <<"tL", -20000>>, <<"tL", 0>>}
PrioModeArgs == {
  <<"tL", 5000>>, <<"tL", 15000>>, <<"tL", -5000>>, <<"tL", -20000>>,
  <<"tH", -10000>>, <<"tH", 10000>>
}

PrioArgs ==
  CASE Mode = "template" -> TemplatePrioArgs
    [] Mode = "prio" -> PrioModeArgs
    [] OTHER -> {}

GbtRulesArgs == IF Mode = "template" THEN {"segwit", "none"} ELSE {"segwit"}

SubmitInvalidArgs ==
  CASE Mode = "submit" -> {"bad_pow", "bad_prev", "bad_merkle", "bad_cb_amt"}
    [] Mode = "prio" -> {"bad_cb_amt"}
    [] OTHER -> {}

SubmitHeaderArgs == IF Mode = "submit" THEN {"hdr_blk", "bad_pow", "bad_prev"} ELSE {}

ProposalArgs == IF Mode = "submit" THEN {"valid_nopow", "hdr_blk", "bad_merkle", "bad_cb_amt"} ELSE {}

HashPSArgs == IF Mode = "template" THEN {"ok", "bad_nblocks", "bad_height"} ELSE {}

RefreshTemplate == GetBlockTemplate("segwit")

Next ==
  \/ \E t \in ActiveTxs : EnterMempool(t)
  \/ \E a \in PrioArgs : Prioritise(a[1], a[2])
  \/ PrioritiseBadDummy("tL")
  \/ AdvanceTime
  \/ \E r \in GbtRulesArgs : GetBlockTemplate(r)
  \/ SubmitBlockMine
  \/ SubmitBlockDup
  \/ SubmitBlockHdr
  \/ \E k \in SubmitInvalidArgs : SubmitBlockInvalid(k)
  \/ \E k \in SubmitHeaderArgs : SubmitHeader(k)
  \/ \E k \in ProposalArgs : Proposal(k)
  \/ \E k \in HashPSArgs : QueryHashPS(k)

Spec == Init /\ [][Next]_vars

LiveSpec == Spec /\ WF_vars(AdvanceTime) /\ WF_vars(RefreshTemplate)

ComponentInvs ==
  /\ CS!AbsTypeOK
  /\ CS!AbsTipValid
  /\ MN!AbsTypeOK

CoinbaseValueExcludesVirtualDelta ==
  cacheCbVal = Subsidy + BaseFees(Range(cacheTxs))

TemplateMatchesActiveTip ==
  (rpcKind = "gbt" /\ rpcRes = "ok") => cacheTip = tip

SegwitRuleEnforced ==
  (rpcKind = "gbt" /\ ~rpcRulesOk) => (rpcRes = "err_rules" /\ ~gbtRebuilt)

PriorityAffectsSelectionNotPayout ==
  /\ (rpcKind = "gbt" /\ rpcRes = "ok" /\ gbtRebuilt) =>
       /\ cacheTxs = ExpectedOrder(mp, deltas)
       /\ \A t \in Range(cacheTxs) : ModFee(t, deltas) >= MinBlockFee
       /\ ("tL" \in mp /\ ModFee("tL", deltas) >= MinBlockFee) => "tL" \in Range(cacheTxs)
       /\ ("tH" \in mp /\ ModFee("tH", deltas) >= MinBlockFee) => "tH" \in Range(cacheTxs)
       /\ ("tL" \in Range(cacheTxs) /\ "tH" \in Range(cacheTxs) /\ ModFee("tL", deltas) > ModFee("tH", deltas)) =>
            cacheTxs = <<"tL", "tH">>
  /\ cacheCbVal = Subsidy + BaseFees(Range(cacheTxs))

ConfirmedDeltaCleared ==
  \A t \in confirmed : deltas[t] = 0

SubmitInvalidPreservesChain ==
  /\ (rpcKind \in {"submit_blk", "submit_hdr", "proposal"} /\ rpcRes \notin {"ok", "inconclusive", "duplicate"}) =>
       (~rpcTipChanged /\ rpcMpDelta = {} /\ rpcHdrDelta = {})
  /\ (rpcKind = "proposal") => (~rpcTipChanged /\ rpcMpDelta = {} /\ rpcHdrDelta = {} /\ ~gbtRebuilt)
  /\ (rpcKind = "submit_hdr") => (~rpcTipChanged /\ rpcMpDelta = {} /\ ~gbtRebuilt)

CacheInvalidatedOnTipOrMempoolChange ==
  (rpcKind = "gbt" /\ rpcRes = "ok") => (cacheTip = tip /\ (~cacheTxDirty \/ ~cacheAged))

MiningInfoConsistent ==
  /\ infoSnap.blocks = CS!Height[tip]
  /\ infoSnap.bestTip = tip
  /\ infoSnap.pooledTx = Cardinality(mp)
  /\ infoSnap.nextHeight = CS!Height[tip] + 1
  /\ infoSnap.curBlkTx = Len(cacheTxs)

PrioImmediateVisibility ==
  (rpcKind = "gbt" /\ rpcRes = "ok") => cacheTxs = ExpectedOrder(mp, deltas)

TemplateEventuallyMatchesTip ==
  (cacheTip # tip) ~> (cacheTip = tip)

MempoolUpdateEventuallyReflected ==
  cacheTxDirty ~> ~cacheTxDirty

WNoPrioOrderFlip ==
  ~(rpcKind = "gbt" /\ rpcRes = "ok" /\ cacheTxs = <<"tL", "tH">>)

WNoNegPrioSuppress ==
  ~(rpcKind = "gbt" /\ rpcRes = "ok" /\ gbtRebuilt /\ "tH" \in mp /\ "tH" \notin Range(cacheTxs))

WNoPreMpPrioRescue ==
  ~(rpcKind = "gbt" /\ rpcRes = "ok" /\ gbtRebuilt /\ cacheTxs = <<"tL">> /\ deltas["tL"] = 20000)

WNoStaleSubmitInconc ==
  ~(rpcKind = "submit_blk" /\ rpcRes = "inconclusive" /\ 2 \in blks /\ tip # 2)

WNoProposalDupInconc ==
  ~(rpcKind = "proposal" /\ rpcRes = "duplicate-inconclusive")

WNoHeaderThenBlock ==
  ~(rpcKind = "submit_blk" /\ rpcRes = "ok" /\ tip = 2 /\ rpcHdrDelta = {})

====
