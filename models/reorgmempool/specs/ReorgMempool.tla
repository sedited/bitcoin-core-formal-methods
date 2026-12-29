---- MODULE ReorgMempool ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS WithMaturity, WithAsyncSignals, WithLtChild, Mut

VsSubs == {"peerman", "fee_est", "wallet"}

VsAsyncKinds == {
    "BlockDisconnected",
    "TxRemovedReorg",
    "TxRemovedConflict",
    "MempoolRemovedForBlock",
    "BlockConnected",
    "UpdatedBlockTip"
}

VsSyncKinds == {"ActiveTipChange"}

VsLimitThresh == 10

SigEntries == {
    "BlockDisconnected",
    "TxRemovedReorg",
    "TxRemovedConflict",
    "MempoolRemovedForBlock",
    "BlockConnected_blkA",
    "BlockConnected_forkEmpty",
    "BlockConnected_forkConf",
    "UpdatedBlockTip_blkA",
    "UpdatedBlockTip_forkEmpty",
    "UpdatedBlockTip_forkConf"
}

SigPhases == {
    "idle",
    "disconnected",
    "disc_reorg",
    "conflict",
    "mp_removed",
    "mp_reorg",
    "blk_connected",
    "bad_order"
}

SigKind(e) ==
    CASE e \in {"BlockConnected_blkA", "BlockConnected_forkEmpty", "BlockConnected_forkConf"} -> "BlockConnected"
      [] e \in {"UpdatedBlockTip_blkA", "UpdatedBlockTip_forkEmpty", "UpdatedBlockTip_forkConf"} -> "UpdatedBlockTip"
      [] OTHER -> e

AllTxs == {"p", "c1", "c2", "c3", "cSib", "cLt", "tCb", "tLt"}
OrphTxs == {"c1", "oConf"}
OrphPeers == {"p1"}

TxIn == [t \in AllTxs |->
    CASE t = "p"    -> {"f_p"}
      [] t = "c1"   -> {"p_c1"}
      [] t = "c2"   -> {"p_c2"}
      [] t = "c3"   -> {"p_c3"}
      [] t = "cSib" -> {"p_csib"}
      [] t = "cLt"  -> {"p_clt"}
      [] t = "tCb"  -> {"cb_in"}
      [] OTHER      -> {"lt_in"}]

TxOut == [t \in AllTxs |->
    CASE t = "p"    -> {"p_c1", "p_c2", "p_c3", "p_csib", "p_clt"}
      [] t = "c1"   -> {"c1_0"}
      [] t = "c2"   -> {"c2_0"}
      [] t = "c3"   -> {"c3_0"}
      [] t = "cSib" -> {"cSib_0"}
      [] t = "cLt"  -> {"cLt_0"}
      [] t = "tCb"  -> {"tCb_0"}
      [] OTHER      -> {"tLt_0"}]

TrucSet == {"p", "c1", "c2", "c3", "cSib", "cLt"}
TxSize == [t \in AllTxs |-> 200]
TxFee == [t \in AllTxs |->
    CASE t = "cSib" -> 100000
      [] t = "cLt"  -> 80000
      [] t = "c1"   -> 30000
      [] t = "c2"   -> 20000
      [] t = "c3"   -> 5000
      [] t = "tCb"  -> 10000
      [] t = "tLt"  -> 10000
      [] OTHER      -> 0]

ChainN == 6
ChainPar == [b \in 0..5 |->
    CASE b = 3 -> 2
      [] b = 5 -> 4
      [] OTHER -> 0]
ChainW == [b \in 0..5 |-> 1]

VARIABLES tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, preChildren, lastRes, sigQ, sigInFlight, sigPhase, updatedTipSig
vars == <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, preChildren, lastRes, sigQ, sigInFlight, sigPhase, updatedTipSig>>
sigVars == <<sigQ, sigInFlight, sigPhase, updatedTipSig>>

SigAsyncActive == sigInFlight # "none"

AbsQueue == [i \in 1..Len(sigQ) |-> SigKind(sigQ[i])]

TipId ==
    CASE tip = "base"      -> 0
      [] tip = "blkA"      -> 1
      [] tip = "forkEmpty" -> 3
      [] OTHER             -> 5

MpSet ==
    (IF pInMp THEN {"p"} ELSE {})
    \cup (IF c1InMp THEN {"c1"} ELSE {})
    \cup (IF c2InMp THEN {"c2"} ELSE {})
    \cup (IF c3InMp THEN {"c3"} ELSE {})
    \cup (IF cSibInMp THEN {"cSib"} ELSE {})
    \cup (IF cLtInMp THEN {"cLt"} ELSE {})
    \cup (IF tCbInMp THEN {"tCb"} ELSE {})
    \cup (IF tLtInMp THEN {"tLt"} ELSE {})

MpDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}

OrphMap == [t \in OrphTxs |->
    IF (t = "c1" /\ c1Orph) \/ (t = "oConf" /\ oConfOrph) THEN {"p1"} ELSE {}]

ReconMap == [t \in OrphTxs |->
    IF t = "c1" /\ c1Recons THEN {"p1"} ELSE {}]

CS == INSTANCE ChainSelect_If WITH
    N <- ChainN,
    Par <- ChainPar,
    W <- ChainW,
    absHdr <- 0..5,
    absData <- 0..5,
    absFailed <- IF blkAFailed THEN {1} ELSE {},
    absTip <- TipId

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- TrucSet,
    Size <- TxSize,
    MaxCluster <- 3,
    MaxPool <- 20,
    MaxBytes <- 0,
    TrucMax <- 10000,
    TrucChildMax <- 1000,
    absMp <- MpSet,
    absDeps <- MpDeps(MpSet),
    absDelta <- [t \in AllTxs |-> 0],
    absMinFee <- <<0, 1>>

ORPH == INSTANCE Orphanage_If WITH
    OrphPeers <- OrphPeers,
    OrphTxs <- OrphTxs,
    MaxLatScore <- 3000,
    MaxMemPerPeer <- 404000,
    absOrph <- OrphMap,
    absRecon <- ReconMap

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubs,
    VsAsyncKinds <- VsAsyncKinds,
    VsSyncKinds <- VsSyncKinds,
    VsLimitThresh <- VsLimitThresh,
    absSubs <- VsSubs,
    absQueue <- AbsQueue,
    absAsyncActive <- SigAsyncActive,
    absSyncActive <- FALSE,
    absStopped <- FALSE

TipHeight == 101 + CS!Height[TipId]

PConfirmed == tip = "blkA"
PAltConfirmed == tip = "forkConf"
PAvailable == "p" \in MpSet \/ PConfirmed

ChildTxs == {t \in MpSet : MP!MpParent("p", t)}
ChildCount == Cardinality(ChildTxs)
PCluster == IF pInMp THEN MP!MpDescOf({"p"}, MpDeps(MpSet)) ELSE {}
PClusterSz == Cardinality(PCluster)

TrimKidsDisc ==
    IF Mut = "trim_before_reorg"
    THEN ChildTxs \cap {"cSib", "cLt", "c1", "c2", "c3"}
    ELSE ChildTxs \cap {"cSib", "c1", "c2", "c3"}

CSibSurv == cSibInMp
CLtSurvEmpty == cLtInMp
C1SurvDisc ==
    c1InMp /\ (IF Mut = "trim_before_reorg"
               THEN Cardinality(ChildTxs \cap {"cSib", "cLt"}) < 2
               ELSE TRUE)
C1SurvEmpty ==
    c1InMp /\ (IF Mut = "skip_cluster_trim"
               THEN TRUE
               ELSE Cardinality(ChildTxs \cap {"cSib", "cLt"}) < 2)
C2SurvDisc ==
    c2InMp /\ (IF Mut = "skip_cluster_trim"
               THEN TRUE
               ELSE Cardinality(TrimKidsDisc \cap {"cSib", "cLt", "c1"}) < 2)
C2SurvEmpty ==
    c2InMp /\ (IF Mut = "skip_cluster_trim"
               THEN TRUE
               ELSE Cardinality(ChildTxs \cap {"cSib", "cLt", "c1"}) < 2)
C3SurvDisc ==
    c3InMp /\ (IF Mut = "skip_cluster_trim"
               THEN TRUE
               ELSE Cardinality(TrimKidsDisc \cap {"cSib", "cLt", "c1", "c2"}) < 2)
C3SurvEmpty ==
    c3InMp /\ (IF Mut = "skip_cluster_trim"
               THEN TRUE
               ELSE Cardinality(ChildTxs \cap {"cSib", "cLt", "c1", "c2"}) < 2)

ReorgRemovedOnDisc ==
    \/ (Mut = "skip_reorg_reinsert" /\ ChildCount > 0)
    \/ (Mut # "skip_reorg_reinsert" /\ ((c1InMp /\ ~C1SurvDisc) \/ (c2InMp /\ ~C2SurvDisc) \/ (c3InMp /\ ~C3SurvDisc) \/ cLtInMp))
    \/ (Mut # "skip_coinbase_maturity" /\ tCbInMp)
    \/ (Mut # "skip_locktime_reorg" /\ tLtInMp)

ReorgRemovedOnEmptyFork ==
    \/ (Mut = "skip_reorg_reinsert" /\ ChildCount > 0)
    \/ (Mut # "skip_reorg_reinsert" /\ ((c1InMp /\ ~C1SurvEmpty) \/ (c2InMp /\ ~C2SurvEmpty) \/ (c3InMp /\ ~C3SurvEmpty)))

MineBlockASigs ==
    IF Mut = "wrong_signal_order"
    THEN <<"BlockConnected_blkA", "MempoolRemovedForBlock", "UpdatedBlockTip_blkA">>
    ELSE <<"MempoolRemovedForBlock", "BlockConnected_blkA", "UpdatedBlockTip_blkA">>

DisconnectBlockASigs ==
    <<"BlockDisconnected">>
    \o (IF ReorgRemovedOnDisc THEN <<"TxRemovedReorg">> ELSE <<>>)

ReorgEmptySigs ==
    <<"BlockDisconnected", "MempoolRemovedForBlock">>
    \o (IF ReorgRemovedOnEmptyFork THEN <<"TxRemovedReorg">> ELSE <<>>)
    \o <<"BlockConnected_forkEmpty", "UpdatedBlockTip_forkEmpty">>

ReorgConfSigs ==
    IF tip = "base"
    THEN IF Mut = "wrong_signal_order" /\ pInMp
         THEN <<"MempoolRemovedForBlock", "TxRemovedConflict", "BlockConnected_forkConf", "UpdatedBlockTip_forkConf">>
         ELSE (IF pInMp /\ Mut # "skip_conflict_evict" THEN <<"TxRemovedConflict">> ELSE <<>>)
              \o <<"MempoolRemovedForBlock", "BlockConnected_forkConf", "UpdatedBlockTip_forkConf">>
    ELSE <<"BlockDisconnected", "MempoolRemovedForBlock">>
         \o (IF ChildCount > 0 /\ Mut # "skip_conflict_evict" THEN <<"TxRemovedReorg">> ELSE <<>>)
         \o <<"BlockConnected_forkConf", "UpdatedBlockTip_forkConf">>

NextSigPhase(ph, k) ==
    IF ph = "bad_order" THEN "bad_order"
    ELSE CASE k = "BlockDisconnected" ->
              IF ph \in {"idle", "disconnected", "disc_reorg"} THEN "disconnected" ELSE "bad_order"
           [] k = "TxRemovedConflict" ->
              IF ph \in {"idle", "disconnected", "disc_reorg"} THEN "conflict" ELSE "bad_order"
           [] k = "MempoolRemovedForBlock" ->
              IF ph \in {"idle", "disconnected", "disc_reorg", "conflict"} THEN "mp_removed" ELSE "bad_order"
           [] k = "TxRemovedReorg" ->
              IF ph = "disconnected" THEN "disc_reorg"
              ELSE IF ph = "mp_removed" THEN "mp_reorg"
              ELSE "bad_order"
           [] k = "BlockConnected" ->
              IF ph \in {"mp_removed", "mp_reorg"} THEN "blk_connected" ELSE "bad_order"
           [] k = "UpdatedBlockTip" ->
              IF ph = "blk_connected" THEN "idle" ELSE "bad_order"
           [] OTHER -> "bad_order"

Init ==
    /\ tip = "base"
    /\ blkAFailed = FALSE
    /\ pInMp = FALSE
    /\ c1InMp = FALSE
    /\ c2InMp = FALSE
    /\ c3InMp = FALSE
    /\ cSibInMp = FALSE
    /\ cLtInMp = FALSE
    /\ tCbInMp = FALSE
    /\ tLtInMp = FALSE
    /\ c1Orph = FALSE
    /\ c1Recons = FALSE
    /\ oConfOrph = FALSE
    /\ preChildren = {}
    /\ lastRes = "none"
    /\ sigQ = <<>>
    /\ sigInFlight = "none"
    /\ sigPhase = "idle"
    /\ updatedTipSig = "base"

SubmitC1 ==
    /\ ~c1InMp /\ ~c1Orph
    /\ IF ~PAvailable
       THEN /\ c1InMp' = FALSE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ c1Orph' = TRUE
            /\ c1Recons' = FALSE
            /\ lastRes' = "orphan"
       ELSE IF PConfirmed
       THEN /\ c1InMp' = TRUE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "mp_ok"
       ELSE IF MP!MpTrucValid(MpSet \cup {"c1"}, MpDeps(MpSet \cup {"c1"}))
       THEN /\ c1InMp' = TRUE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "mp_ok"
       ELSE IF ChildCount = 1 /\ (c2InMp \/ c3InMp)
       THEN /\ c1InMp' = TRUE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "sib_evict"
       ELSE IF ChildCount = 1 /\ (cSibInMp \/ cLtInMp)
       THEN /\ c1InMp' = FALSE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "rbf_fail"
       ELSE /\ c1InMp' = FALSE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "truc_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, oConfOrph, sigVars>>

SubmitPOr1p1c ==
    /\ ~pInMp /\ ~PConfirmed /\ ~PAltConfirmed
    /\ IF "c1" \in ORPH!OrphanTxSet(OrphMap)
       THEN /\ pInMp' = TRUE
            /\ c1InMp' = TRUE
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "pkg_ok"
       ELSE /\ pInMp' = FALSE
            /\ c1InMp' = c1InMp
            /\ c1Orph' = FALSE
            /\ c1Recons' = FALSE
            /\ lastRes' = "solo_fail"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, oConfOrph, sigVars>>

SubmitC2 ==
    /\ ~c2InMp /\ PAvailable
    /\ IF PConfirmed
       THEN /\ c2InMp' = TRUE
            /\ c3InMp' = c3InMp
            /\ lastRes' = "mp_ok"
       ELSE IF MP!MpTrucValid(MpSet \cup {"c2"}, MpDeps(MpSet \cup {"c2"}))
       THEN /\ c2InMp' = TRUE
            /\ c3InMp' = FALSE
            /\ lastRes' = "mp_ok"
       ELSE IF ChildCount = 1 /\ c3InMp
       THEN /\ c2InMp' = TRUE
            /\ c3InMp' = FALSE
            /\ lastRes' = "sib_evict"
       ELSE IF ChildCount = 1
       THEN /\ c2InMp' = FALSE
            /\ c3InMp' = c3InMp
            /\ lastRes' = "rbf_fail"
       ELSE /\ c2InMp' = FALSE
            /\ c3InMp' = c3InMp
            /\ lastRes' = "truc_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, sigVars>>

SubmitC3 ==
    /\ ~c3InMp /\ PAvailable
    /\ IF PConfirmed
       THEN /\ c3InMp' = TRUE
            /\ lastRes' = "mp_ok"
       ELSE IF MP!MpTrucValid(MpSet \cup {"c3"}, MpDeps(MpSet \cup {"c3"}))
       THEN /\ c3InMp' = TRUE
            /\ lastRes' = "mp_ok"
       ELSE IF ChildCount = 1
       THEN /\ c3InMp' = FALSE
            /\ lastRes' = "rbf_fail"
       ELSE /\ c3InMp' = FALSE
            /\ lastRes' = "truc_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, sigVars>>

SubmitCSib ==
    /\ ~cSibInMp /\ pInMp
    /\ IF MP!MpTrucValid(MpSet \cup {"cSib"}, MpDeps(MpSet \cup {"cSib"}))
       THEN /\ c1InMp' = FALSE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ cLtInMp' = FALSE
            /\ cSibInMp' = TRUE
            /\ lastRes' = "mp_ok"
       ELSE IF ChildCount = 1
       THEN /\ c1InMp' = FALSE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ cLtInMp' = FALSE
            /\ cSibInMp' = TRUE
            /\ lastRes' = "sib_evict"
       ELSE IF Mut = "allow_sib_after_reorg"
       THEN /\ c1InMp' = FALSE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ cLtInMp' = cLtInMp
            /\ cSibInMp' = TRUE
            /\ lastRes' = "sib_evict"
       ELSE /\ c1InMp' = c1InMp
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ cLtInMp' = cLtInMp
            /\ cSibInMp' = FALSE
            /\ lastRes' = "truc_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, sigVars>>

SubmitCLt ==
    /\ WithLtChild
    /\ ~cLtInMp /\ PConfirmed
    /\ IF TipHeight >= 102
       THEN /\ cLtInMp' = TRUE
            /\ lastRes' = "mp_ok"
       ELSE /\ cLtInMp' = FALSE
            /\ lastRes' = "nonfinal_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, sigVars>>

SubmitOConf ==
    /\ ~oConfOrph
    /\ oConfOrph' = TRUE
    /\ lastRes' = "orphan"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, c1Orph, c1Recons, sigVars>>

SubmitTCb ==
    /\ WithMaturity
    /\ ~tCbInMp
    /\ IF TipHeight >= 102
       THEN /\ tCbInMp' = TRUE
            /\ lastRes' = "mp_ok"
       ELSE /\ tCbInMp' = FALSE
            /\ lastRes' = "immature_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, sigVars>>

SubmitTLt ==
    /\ WithMaturity
    /\ ~tLtInMp
    /\ IF TipHeight >= 102
       THEN /\ tLtInMp' = TRUE
            /\ lastRes' = "mp_ok"
       ELSE /\ tLtInMp' = FALSE
            /\ lastRes' = "nonfinal_reject"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, c1Orph, c1Recons, oConfOrph, sigVars>>

MineBlockA ==
    /\ tip = "base"
    /\ (~WithAsyncSignals \/ ~VS!VsOverLimit(AbsQueue, VsLimitThresh))
    /\ tip' = "blkA"
    /\ blkAFailed' = FALSE
    /\ pInMp' = FALSE
    /\ IF WithAsyncSignals
       THEN /\ oConfOrph' = oConfOrph
            /\ c1Recons' = c1Recons
            /\ sigQ' = sigQ \o MineBlockASigs
       ELSE /\ oConfOrph' = IF Mut = "skip_erase_for_block" THEN oConfOrph ELSE FALSE
            /\ c1Recons' = IF c1Orph THEN TRUE ELSE FALSE
            /\ sigQ' = sigQ
    /\ lastRes' = "blkA"
    /\ preChildren' = {}
    /\ UNCHANGED <<c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, c1Orph, sigInFlight, sigPhase, updatedTipSig>>

DisconnectBlockA ==
    /\ tip = "blkA"
    /\ (~WithAsyncSignals \/ ~VS!VsOverLimit(AbsQueue, VsLimitThresh))
    /\ tip' = "base"
    /\ blkAFailed' = TRUE
    /\ preChildren' = ChildTxs
    /\ IF Mut = "skip_reorg_reinsert"
       THEN /\ pInMp' = FALSE
            /\ c1InMp' = FALSE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ cSibInMp' = FALSE
            /\ cLtInMp' = FALSE
       ELSE /\ pInMp' = TRUE
            /\ cSibInMp' = CSibSurv
            /\ cLtInMp' = FALSE
            /\ c1InMp' = C1SurvDisc
            /\ c2InMp' = C2SurvDisc
            /\ c3InMp' = C3SurvDisc
    /\ tCbInMp' = IF Mut = "skip_coinbase_maturity" THEN tCbInMp ELSE FALSE
    /\ tLtInMp' = IF Mut = "skip_locktime_reorg" THEN tLtInMp ELSE FALSE
    /\ sigQ' = IF WithAsyncSignals THEN sigQ \o DisconnectBlockASigs ELSE sigQ
    /\ lastRes' = "discA"
    /\ UNCHANGED <<c1Orph, c1Recons, oConfOrph, sigInFlight, sigPhase, updatedTipSig>>

ReorgToEmptyFork ==
    /\ tip = "blkA"
    /\ (~WithAsyncSignals \/ ~VS!VsOverLimit(AbsQueue, VsLimitThresh))
    /\ tip' = "forkEmpty"
    /\ preChildren' = ChildTxs
    /\ IF Mut = "skip_reorg_reinsert"
       THEN /\ pInMp' = FALSE
            /\ c1InMp' = FALSE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ cSibInMp' = FALSE
            /\ cLtInMp' = FALSE
       ELSE /\ pInMp' = TRUE
            /\ cSibInMp' = CSibSurv
            /\ cLtInMp' = CLtSurvEmpty
            /\ c1InMp' = C1SurvEmpty
            /\ c2InMp' = C2SurvEmpty
            /\ c3InMp' = C3SurvEmpty
    /\ sigQ' = IF WithAsyncSignals THEN sigQ \o ReorgEmptySigs ELSE sigQ
    /\ lastRes' = "reorgEmpty"
    /\ UNCHANGED <<blkAFailed, tCbInMp, tLtInMp, c1Orph, c1Recons, oConfOrph, sigInFlight, sigPhase, updatedTipSig>>

ReorgOrConnectConfFork ==
    /\ tip \in {"base", "blkA"}
    /\ (~WithAsyncSignals \/ ~VS!VsOverLimit(AbsQueue, VsLimitThresh))
    /\ tip' = "forkConf"
    /\ preChildren' = {}
    /\ IF Mut = "skip_conflict_evict"
       THEN /\ pInMp' = pInMp
            /\ c1InMp' = c1InMp
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ cSibInMp' = cSibInMp
            /\ cLtInMp' = cLtInMp
       ELSE /\ pInMp' = FALSE
            /\ c1InMp' = FALSE
            /\ c2InMp' = FALSE
            /\ c3InMp' = FALSE
            /\ cSibInMp' = FALSE
            /\ cLtInMp' = FALSE
    /\ IF WithAsyncSignals
       THEN /\ oConfOrph' = oConfOrph
            /\ sigQ' = sigQ \o ReorgConfSigs
       ELSE /\ oConfOrph' = IF Mut = "skip_erase_for_block" THEN oConfOrph ELSE FALSE
            /\ sigQ' = sigQ
    /\ lastRes' = "reorgConf"
    /\ UNCHANGED <<blkAFailed, tCbInMp, tLtInMp, c1Orph, c1Recons, sigInFlight, sigPhase, updatedTipSig>>

ReconsiderOrphan ==
    /\ "c1" \in ORPH!OrphanTxSet(OrphMap) /\ ReconMap["c1"] # {}
    /\ c1Recons' = FALSE
    /\ IF PConfirmed
       THEN /\ c1InMp' = TRUE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ c1Orph' = FALSE
            /\ lastRes' = "recons_ok"
       ELSE IF pInMp
       THEN IF MP!MpTrucValid(MpSet \cup {"c1"}, MpDeps(MpSet \cup {"c1"}))
            THEN /\ c1InMp' = TRUE
                 /\ c2InMp' = FALSE
                 /\ c3InMp' = FALSE
                 /\ c1Orph' = FALSE
                 /\ lastRes' = "recons_ok"
            ELSE IF ChildCount = 1 /\ (c2InMp \/ c3InMp)
            THEN /\ c1InMp' = TRUE
                 /\ c2InMp' = FALSE
                 /\ c3InMp' = FALSE
                 /\ c1Orph' = FALSE
                 /\ lastRes' = "recons_evict"
            ELSE IF ChildCount = 1 /\ (cSibInMp \/ cLtInMp)
            THEN /\ c1InMp' = FALSE
                 /\ c2InMp' = c2InMp
                 /\ c3InMp' = c3InMp
                 /\ c1Orph' = FALSE
                 /\ lastRes' = "recons_rbf"
            ELSE /\ c1InMp' = FALSE
                 /\ c2InMp' = c2InMp
                 /\ c3InMp' = c3InMp
                 /\ c1Orph' = FALSE
                 /\ lastRes' = "recons_truc"
       ELSE /\ c1InMp' = FALSE
            /\ c2InMp' = c2InMp
            /\ c3InMp' = c3InMp
            /\ c1Orph' = TRUE
            /\ lastRes' = "recons_miss"
    /\ preChildren' = {}
    /\ UNCHANGED <<tip, blkAFailed, pInMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp, oConfOrph, sigVars>>

DispatchSignalStart ==
    /\ WithAsyncSignals
    /\ ~SigAsyncActive
    /\ sigQ # <<>>
    /\ sigInFlight' = Head(sigQ)
    /\ sigQ' = Tail(sigQ)
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp,
                   c1Orph, c1Recons, oConfOrph, preChildren, lastRes,
                   sigPhase, updatedTipSig>>

DispatchSignalFinish ==
    /\ WithAsyncSignals
    /\ SigAsyncActive
    /\ sigPhase' = NextSigPhase(sigPhase, SigKind(sigInFlight))
    /\ oConfOrph' =
        IF sigInFlight \in {"BlockConnected_blkA", "BlockConnected_forkConf"}
        THEN (IF Mut = "skip_erase_for_block" THEN oConfOrph ELSE FALSE)
        ELSE oConfOrph
    /\ c1Recons' =
        IF sigInFlight = "BlockConnected_blkA"
        THEN (IF c1Orph THEN TRUE ELSE FALSE)
        ELSE c1Recons
    /\ updatedTipSig' =
        IF Mut = "skip_updated_tip" THEN updatedTipSig
        ELSE CASE sigInFlight = "UpdatedBlockTip_blkA" -> "blkA"
               [] sigInFlight = "UpdatedBlockTip_forkEmpty" -> "forkEmpty"
               [] sigInFlight = "UpdatedBlockTip_forkConf" -> "forkConf"
               [] OTHER -> updatedTipSig
    /\ sigInFlight' = "none"
    /\ UNCHANGED <<tip, blkAFailed, pInMp, c1InMp, c2InMp, c3InMp, cSibInMp, cLtInMp, tCbInMp, tLtInMp,
                   c1Orph, preChildren, lastRes, sigQ>>

Next ==
    \/ SubmitC1
    \/ SubmitPOr1p1c
    \/ SubmitC2
    \/ SubmitC3
    \/ SubmitCSib
    \/ SubmitCLt
    \/ SubmitOConf
    \/ SubmitTCb
    \/ SubmitTLt
    \/ MineBlockA
    \/ DisconnectBlockA
    \/ ReorgToEmptyFork
    \/ ReorgOrConnectConfFork
    \/ ReconsiderOrphan
    \/ DispatchSignalStart
    \/ DispatchSignalFinish

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(ReconsiderOrphan)
    /\ WF_vars(DispatchSignalStart)
    /\ WF_vars(DispatchSignalFinish)

TypeOK ==
    /\ tip \in {"base", "blkA", "forkEmpty", "forkConf"}
    /\ blkAFailed \in BOOLEAN
    /\ pInMp \in BOOLEAN
    /\ c1InMp \in BOOLEAN
    /\ c2InMp \in BOOLEAN
    /\ c3InMp \in BOOLEAN
    /\ cSibInMp \in BOOLEAN
    /\ cLtInMp \in BOOLEAN
    /\ tCbInMp \in BOOLEAN
    /\ tLtInMp \in BOOLEAN
    /\ c1Orph \in BOOLEAN
    /\ c1Recons \in BOOLEAN
    /\ oConfOrph \in BOOLEAN
    /\ preChildren \subseteq {"c1", "c2", "c3", "cSib", "cLt"}
    /\ lastRes \in {
        "none", "orphan", "pkg_ok", "solo_fail", "mp_ok", "sib_evict",
        "rbf_fail", "truc_reject", "immature_reject", "nonfinal_reject",
        "blkA", "discA", "reorgEmpty", "reorgConf",
        "recons_ok", "recons_evict", "recons_rbf", "recons_truc", "recons_miss"
       }
    /\ \A i \in 1..Len(sigQ) : sigQ[i] \in SigEntries
    /\ sigInFlight \in SigEntries \cup {"none"}
    /\ sigPhase \in SigPhases
    /\ updatedTipSig \in {"base", "blkA", "forkEmpty", "forkConf"}

ComponentInvs ==
    /\ CS!AbsTipValid
    /\ CS!AbsFailedClosed
    /\ MP!AbsNoConflicts
    /\ MP!AbsDepsComplete
    /\ MP!AbsDepsSound
    /\ ORPH!AbsReconSubset
    /\ ORPH!AbsOneReconPerTx
    /\ VS!AbsTypeOK

ClusterSizeBound ==
    pInMp => (PClusterSz >= 1 /\ PClusterSz <= 3)

NoConflictingConfirmAndMempool ==
    /\ (tip = "blkA" => ~pInMp)
    /\ (tip = "forkConf" => (~pInMp /\ ChildCount = 0))

ChildrenRequireP ==
    ChildCount > 0 => PAvailable

MempoolMaturityAndFinality ==
    /\ (tCbInMp => TipHeight >= 102)
    /\ (tLtInMp => TipHeight >= 102)
    /\ (cLtInMp => TipHeight >= 102)

NoMempoolCycleOrDanglingDep ==
    LET D == MpDeps(MpSet) IN
    /\ MP!AbsDepsSound
    /\ MP!AbsDepsComplete
    /\ MP!AbsNoConflicts
    /\ \A t \in MpSet : <<t, t>> \notin D
    /\ \A a, b \in MpSet : <<a, b>> \in D => <<b, a>> \notin D

ReorgPreservesValidBelowLimit ==
    (lastRes = "discA" /\ pInMp /\ PClusterSz < 3) =>
        (preChildren \ {"cLt"}) \subseteq ChildTxs

ReorgFeeratePreserved ==
    (lastRes \in {"discA", "reorgEmpty"} /\ pInMp) =>
        LET validPre == IF lastRes = "discA" THEN preChildren \ {"cLt"} ELSE preChildren IN
        \A a \in validPre \cap ChildTxs, b \in validPre \ ChildTxs : TxFee[a] >= TxFee[b]

BackToBackReorgNoStaleChild ==
    tip = "forkConf" =>
        (~pInMp /\ ChildCount = 0 /\ ~cLtInMp /\ PClusterSz = 0)

OrphanConsistency ==
    /\ ~("c1" \in MpSet /\ "c1" \in ORPH!OrphanTxSet(OrphMap))
    /\ ORPH!AbsReconSubset

ConflictOrphanEvictedByBlock ==
    (sigQ = <<>> /\ ~SigAsyncActive /\ lastRes \in {"blkA", "reorgConf"}) => ~oConfOrph

ReorgReinsertsZeroFeeP ==
    (lastRes \in {"discA", "reorgEmpty"}) => pInMp

NoSibEvictAfterTrucViolation ==
    (cSibInMp /\ lastRes = "sib_evict") => ChildCount = 1

SignalFifoOrder ==
    sigPhase # "bad_order"

SignalQueueBound ==
    VS!AbsQueueBound(VsLimitThresh + 5)

UpdatedTipMatchesOnConnect ==
    (WithAsyncSignals /\ sigQ = <<>> /\ ~SigAsyncActive /\ lastRes \in {"blkA", "reorgEmpty", "reorgConf"}) =>
        updatedTipSig = tip

InvalidateNoUpdatedTip ==
    (WithAsyncSignals /\ lastRes = "discA" /\ sigQ = <<>> /\ ~SigAsyncActive) =>
        (tip = "base" /\ updatedTipSig = "blkA")

EventualOrphanWorkSetOnDrain ==
    (WithAsyncSignals /\ sigQ = <<>> /\ ~SigAsyncActive /\ lastRes = "blkA" /\ c1Orph) =>
        c1Recons

ComponentSteps ==
    /\ CS!AbsStepSpec
    /\ MP!AbsStepSpec

WNoVsAsyncLag ==
    ~((tip \in {"blkA", "forkConf"}) /\ oConfOrph /\ (sigQ # <<>> \/ SigAsyncActive))

WNoInvalWithoutUpdatedTip ==
    ~(WithAsyncSignals /\ tip = "base" /\ updatedTipSig = "blkA" /\ sigQ = <<>> /\ ~SigAsyncActive)

WNoReorgTrucViolation ==
    ~(pInMp /\ ChildCount = 2)

WNo1p1cPkg ==
    ~(lastRes = "pkg_ok")

WNoPostReorgSibReject ==
    ~(pInMp /\ ChildCount = 2 /\ lastRes = "truc_reject")

WNoOrphanReconsSibEvict ==
    ~(lastRes = "recons_evict")

WNoOrphanReconsTrucErase ==
    ~(lastRes = "recons_truc")

WNoOrphanReconsMiss ==
    ~(lastRes = "recons_miss")

WNoMaturitySurvivesFork ==
    ~(tip = "forkEmpty" /\ tCbInMp /\ tLtInMp)

OrphanWorksetDrains ==
    c1Recons ~> ~c1Recons

BlockEvictsConflictOrphan ==
    (oConfOrph /\ (\E i \in 1..Len(sigQ) : sigQ[i] \in {"BlockConnected_blkA", "BlockConnected_forkConf"})) ~> ~oConfOrph

ReorgTipAnnounced ==
    (tip \in {"forkEmpty", "forkConf"}) ~> (sigQ = <<>> /\ ~SigAsyncActive /\ updatedTipSig = tip)

====
