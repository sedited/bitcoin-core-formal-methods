---- MODULE CmpctReorg ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS WithBad, WithVs, Mut

AllTxs == {"t1", "t1Rbf", "t2", "t3"}

TxIn == [t \in AllTxs |->
    CASE t \in {"t1", "t1Rbf"} -> {"in1"}
      [] t = "t2"              -> {"in2"}
      [] OTHER                 -> {"in3"}]

TxOut == [t \in AllTxs |->
    CASE t = "t1"    -> {"out1"}
      [] t = "t1Rbf" -> {"out1r"}
      [] t = "t2"    -> {"out2"}
      [] OTHER       -> {"out3"}]

TxSize == [t \in AllTxs |-> 200]

ChainN == 5
ChainPar == [b \in 0..4 |-> IF b = 3 THEN 2 ELSE 0]
ChainW == [b \in 0..4 |-> 1]

VARIABLES tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph, t1InExtra,
          b1Hdr, b1Data, b2Hdr, b2Data, b1Stage, b2InFl, badHdr, badState, p1Disc, lastMsg, lastRes,
          b1Failed, b1MutDrop, badMutDrop,
          vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep, vsHbPromoted
vsVars == <<vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep, vsHbPromoted>>
bcVars == <<b2Hdr, badHdr, b1Failed, b1MutDrop, badMutDrop>>
vars == <<tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph, t1InExtra,
          b1Hdr, b1Data, b2Hdr, b2Data, b1Stage, b2InFl, badHdr, badState, p1Disc, lastMsg, lastRes,
          b1Failed, b1MutDrop, badMutDrop,
          vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep, vsHbPromoted>>

T1InExtra ==
    /\ t1InExtra
    /\ Mut /= "skip_extra_add"
    /\ (Mut = "extra_cap_1" => ~f1InOrph)
    /\ (Mut = "extra_clear_on_block" => aState = "none")

T1Avail == t1InMp \/ T1InExtra
T2Avail == t2InMp
B1InFl == b1Stage /= "none"
B1PbWaiting == b1Stage \in {"need_1", "need_2", "need_12"}

MpSet ==
    (IF t1InMp THEN {"t1"} ELSE {})
    \cup (IF t1RbfInMp THEN {"t1Rbf"} ELSE {})
    \cup (IF t2InMp THEN {"t2"} ELSE {})
    \cup (IF t3InMp THEN {"t3"} ELSE {})

TipId ==
    CASE tip = "base"  -> 0
      [] tip = "blkA"  -> 1
      [] tip = "blkB1" -> 2
      [] OTHER         -> 3

HdrSet ==
    {0}
    \cup (IF aState # "none" \/ vsPending = "blkA" THEN {1} ELSE {})
    \cup (IF b1Hdr THEN {2} ELSE {})
    \cup (IF b2Hdr THEN {3} ELSE {})
    \cup (IF badHdr THEN {4} ELSE {})

DataSet ==
    {0}
    \cup (IF aState = "active" THEN {1} ELSE {})
    \cup (IF b1Data THEN {2} ELSE {})
    \cup (IF b2Data THEN {3} ELSE {})

FailedSet ==
    (IF aState = "invalid" THEN {1} ELSE {})
    \cup (IF b1Failed THEN ({2} \cup (IF b2Hdr THEN {3} ELSE {})) ELSE {})
    \cup (IF badState = "failed" THEN {4} ELSE {})

MutDropSet ==
    (IF b1MutDrop THEN {2} ELSE {})
    \cup (IF badMutDrop THEN {4} ELSE {})

PeerConn == [p \in {"p1"} |-> ~p1Disc]

HaveBlks ==
    (IF b1Data THEN {2} ELSE {})
    \cup (IF b2Data THEN {3} ELSE {})

InFlMap == [b \in {2, 3, 4} |->
    CASE b = 2 -> (IF B1InFl THEN {"p1"} ELSE {})
      [] b = 3 -> (IF b2InFl THEN {"p1"} ELSE {})
      [] OTHER -> (IF badState = "inflight" THEN {"p1"} ELSE {})]

CB == INSTANCE CmpctBlock_If WITH
    Peers <- {"p1"},
    MaxInflight <- 1,
    absHave <- b1Data,
    absInflight <- IF B1InFl THEN {"p1"} ELSE {},
    absPbPeers <- IF b1Stage \in {"need_1", "need_2", "need_12", "pb_dirty", "pb_null"} THEN {"p1"} ELSE {},
    absPunished <- IF p1Disc THEN {"p1"} ELSE {},
    absWrong <- FALSE

CS == INSTANCE ChainSelect_If WITH
    N <- ChainN,
    Par <- ChainPar,
    W <- ChainW,
    absHdr <- HdrSet,
    absData <- DataSet,
    absFailed <- FailedSet,
    absTip <- TipId

BC == INSTANCE BlockCheck_If WITH
    Blocks <- 0..(ChainN - 1),
    absHdrOk <- HdrSet,
    absMutatedDropped <- MutDropSet,
    absInvalidPoisoned <- FailedSet

MalleatedCmpctOutcome ==
    IF Mut = "mut_poison_malleated_cmpct" THEN "invalid_poison" ELSE "mutated_drop"

BD == INSTANCE BlockDownload_If WITH
    Peers <- {"p1"},
    Blocks <- {2, 3, 4},
    PerPeer <- 2,
    MaxPar <- 1,
    absHave <- HaveBlks,
    absInFl <- InFlMap,
    absConn <- PeerConn,
    absStalling <- [p \in {"p1"} |-> FALSE]

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- {},
    Size <- TxSize,
    MaxCluster <- 4,
    MaxPool <- 10,
    MaxBytes <- 0,
    TrucMax <- 10000,
    TrucChildMax <- 1000,
    absMp <- MpSet,
    absDeps <- {},
    absDelta <- [t \in AllTxs |-> 0],
    absMinFee <- <<0, 1>>

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- {"peerman"},
    VsAsyncKinds <- {"BlockConnected", "BlockDisconnected", "UpdatedBlockTip"},
    VsSyncKinds <- {"NewPoWValidBlock", "BlockChecked"},
    VsLimitThresh <- 10,
    absSubs <- {"peerman"},
    absQueue <- <<>>,
    absAsyncActive <- FALSE,
    absSyncActive <- (vsPending /= "none"),
    absStopped <- FALSE

CanNewPoW(h, tipExt) ==
    tipExt /\ (h > vsHighFastAnn \/ Mut = "vs_fast_announce_repeat")

NextHighFastAnn(h, tipExt) ==
    IF tipExt /\ h > vsHighFastAnn THEN h ELSE vsHighFastAnn

IsRepeatFastAnn(h, tipExt) ==
    tipExt /\ h <= vsHighFastAnn /\ Mut = "vs_fast_announce_repeat"

Init ==
    /\ tip = "base"
    /\ aState = "none"
    /\ t1InMp = FALSE
    /\ t1RbfInMp = FALSE
    /\ t2InMp = FALSE
    /\ t3InMp = FALSE
    /\ f1InOrph = FALSE
    /\ f2InOrph = FALSE
    /\ t1InExtra = FALSE
    /\ b1Hdr = FALSE
    /\ b1Data = FALSE
    /\ b2Hdr = FALSE
    /\ b2Data = FALSE
    /\ b1Stage = "none"
    /\ b2InFl = FALSE
    /\ badHdr = FALSE
    /\ badState = "none"
    /\ p1Disc = FALSE
    /\ lastMsg = "none"
    /\ lastRes = "none"
    /\ b1Failed = FALSE
    /\ b1MutDrop = FALSE
    /\ badMutDrop = FALSE
    /\ vsPending = "none"
    /\ vsSrc = "none"
    /\ vsHighFastAnn = 0
    /\ vsPowFired = FALSE
    /\ vsFastAnnRep = FALSE
    /\ vsHbPromoted = FALSE

SubmitT1 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "base"
    /\ ~t1InMp /\ ~t1RbfInMp /\ ~b1Data
    /\ t1InMp' = TRUE
    /\ lastMsg' = "none"
    /\ lastRes' = "mp_ok"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

SubmitT1Rbf ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "base"
    /\ LET conf == MP!MpConf({"t1Rbf"}, MpSet) IN conf = {"t1"}
    /\ ~b1Data
    /\ t1InMp' = FALSE
    /\ t1RbfInMp' = TRUE
    /\ t1InExtra' = TRUE
    /\ lastMsg' = "none"
    /\ lastRes' = "rbf_ok"
    /\ UNCHANGED <<tip, aState, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

SubmitT2 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip \in {"base", "blkA"}
    /\ ~t2InMp /\ ~b1Data
    /\ t2InMp' = TRUE
    /\ lastMsg' = "none"
    /\ lastRes' = "mp_ok"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

SubmitT3 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip \in {"base", "blkB1"}
    /\ ~t3InMp /\ ~b2Data
    /\ t3InMp' = TRUE
    /\ lastMsg' = "none"
    /\ lastRes' = "mp_ok"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

PushExtra1 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ t1InExtra
    /\ ~f1InOrph
    /\ f1InOrph' = TRUE
    /\ lastMsg' = "none"
    /\ lastRes' = "orph_ok"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f2InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

PushExtra2 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ f1InOrph
    /\ ~f2InOrph
    /\ f2InOrph' = TRUE
    /\ t1InExtra' = FALSE
    /\ lastMsg' = "none"
    /\ lastRes' = "orph_ok"
    /\ UNCHANGED <<tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

ConnectBlockA ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "base"
    /\ aState = "none"
    /\ ~b1Data
    /\ IF WithVs
       THEN /\ vsPending' = "blkA"
            /\ vsSrc' = "none"
            /\ vsPowFired' = CanNewPoW(1, TRUE)
            /\ vsHighFastAnn' = NextHighFastAnn(1, TRUE)
            /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(1, TRUE))
            /\ lastMsg' = "none"
            /\ lastRes' = "pow_accept"
            /\ UNCHANGED <<tip, aState, t1InMp, t1RbfInMp, t3InMp, vsHbPromoted>>
       ELSE /\ tip' = "blkA"
            /\ aState' = "active"
            /\ t1InMp' = FALSE
            /\ t1RbfInMp' = FALSE
            /\ t3InMp' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "blkA"
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, t2InMp, f1InOrph, f2InOrph, b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars>>

DisconnectBlockA ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "blkA"
    /\ ~B1InFl /\ ~b1Data /\ ~b2InFl /\ ~b2Data
    /\ tip' = "base"
    /\ aState' = "invalid"
    /\ t1RbfInMp' = TRUE
    /\ t3InMp' = TRUE
    /\ lastMsg' = "none"
    /\ lastRes' = "discA"
    /\ UNCHANGED <<t1InExtra, t1InMp, t2InMp, f1InOrph, f2InOrph, b1Hdr, b1Data, b2Data, b1Stage, b2InFl, badState, p1Disc, bcVars, vsVars>>

RecvHeadersB1 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "blkA"
    /\ ~b1Data /\ ~B1InFl
    /\ b1Hdr' = TRUE
    /\ IF Mut = "fix_eq_work_hdr"
       THEN /\ b1Stage' = "req_blk"
            /\ lastMsg' = "gd_blk_b1"
       ELSE /\ b1Stage' = "req_cmpct"
            /\ lastMsg' = "gd_cmpct_b1"
    /\ lastRes' = "hdr_b1"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Data, b2Data, b2InFl, badState, p1Disc, bcVars, vsVars>>

RecvCmpctB1 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ ~b1Data /\ ~b1Failed
    /\ ((tip = "base" /\ ~B1InFl) \/ (tip = "blkA" /\ b1Stage = "req_cmpct"))
    /\ IF CB!EqualWorkFallback(tip = "blkA" /\ CS!CW[TipId] = CS!CW[2], b1Stage = "req_cmpct")
       THEN /\ tip' = tip
            /\ b1Hdr' = b1Hdr
            /\ b1Data' = FALSE
            /\ b1Stage' = "req_blk"
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ lastMsg' = "gd_blk_b1"
            /\ lastRes' = "eq_fb"
            /\ UNCHANGED vsVars
       ELSE IF T1Avail /\ T2Avail
       THEN IF WithVs
            THEN /\ tip' = tip
                 /\ b1Hdr' = TRUE
                 /\ b1Data' = FALSE
                 /\ b1Stage' = "none"
                 /\ t1InMp' = t1InMp
                 /\ t1RbfInMp' = t1RbfInMp
                 /\ t2InMp' = t2InMp
                 /\ lastMsg' = "none"
                 /\ lastRes' = "pow_accept"
                 /\ vsPending' = "b1_cmpct"
                 /\ vsSrc' = "p1_cmpct"
                 /\ vsPowFired' = CanNewPoW(1, tip = "base")
                 /\ vsHighFastAnn' = NextHighFastAnn(1, tip = "base")
                 /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(1, tip = "base"))
                 /\ vsHbPromoted' = vsHbPromoted
            ELSE /\ tip' = "blkB1"
                 /\ b1Hdr' = TRUE
                 /\ b1Data' = TRUE
                 /\ b1Stage' = "none"
                 /\ t1InMp' = FALSE
                 /\ t1RbfInMp' = FALSE
                 /\ t2InMp' = FALSE
                 /\ lastMsg' = "none"
                 /\ lastRes' = "recon_0"
                 /\ UNCHANGED vsVars
       ELSE IF ~T1Avail /\ T2Avail
       THEN /\ tip' = tip
            /\ b1Hdr' = TRUE
            /\ b1Data' = FALSE
            /\ b1Stage' = "need_1"
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ lastMsg' = "gbt_1"
            /\ lastRes' = "gbt_b1"
            /\ UNCHANGED vsVars
       ELSE IF T1Avail /\ ~T2Avail
       THEN /\ tip' = tip
            /\ b1Hdr' = TRUE
            /\ b1Data' = FALSE
            /\ b1Stage' = "need_2"
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ lastMsg' = "gbt_2"
            /\ lastRes' = "gbt_b1"
            /\ UNCHANGED vsVars
       ELSE /\ tip' = tip
            /\ b1Hdr' = TRUE
            /\ b1Data' = FALSE
            /\ b1Stage' = "need_12"
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ lastMsg' = "gbt_12"
            /\ lastRes' = "gbt_b1"
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, aState, t3InMp, f1InOrph, f2InOrph, b2Data, b2InFl, badState, p1Disc, bcVars>>

RecvCmpctB1Unsol ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "blkA"
    /\ ~b1Data /\ ~B1InFl
    /\ b1Hdr' = TRUE
    /\ b1Stage' = "req_blk"
    /\ lastMsg' = "gd_blk_b1"
    /\ lastRes' = "cmpct_hdr"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Data, b2Data, b2InFl, badState, p1Disc, bcVars, vsVars>>

RecvCmpctB1Dup ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "base"
    /\ ~b1Data /\ ~B1InFl
    /\ b1Hdr' = TRUE
    /\ IF CB!InitOutcomeAction("FAILED", TRUE, TRUE, Mut /= "punish_init_failed") = "punish"
       THEN /\ b1Stage' = "none"
            /\ f1InOrph' = FALSE
            /\ f2InOrph' = FALSE
            /\ p1Disc' = TRUE
            /\ vsHbPromoted' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "init_fail"
       ELSE IF Mut = "fix_init_failed_clear"
       THEN /\ b1Stage' = "pb_null"
            /\ f1InOrph' = f1InOrph
            /\ f2InOrph' = f2InOrph
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = vsHbPromoted
            /\ lastMsg' = "gd_blk_b1"
            /\ lastRes' = "init_fail"
       ELSE /\ b1Stage' = "pb_dirty"
            /\ f1InOrph' = f1InOrph
            /\ f2InOrph' = f2InOrph
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = vsHbPromoted
            /\ lastMsg' = "gd_blk_b1"
            /\ lastRes' = "init_fail"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp,
                   b1Data, b2Data, b2InFl, badState, bcVars,
                   vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep>>

RecvCmpctB1Inv ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ tip = "base"
    /\ ~b1Data /\ ~B1InFl
    /\ b1Hdr' = TRUE
    /\ b1Stage' = "none"
    /\ f1InOrph' = IF Mut = "skip_inv_punish" THEN f1InOrph ELSE FALSE
    /\ f2InOrph' = IF Mut = "skip_inv_punish" THEN f2InOrph ELSE FALSE
    /\ p1Disc' = IF Mut = "skip_inv_punish" THEN FALSE ELSE TRUE
    /\ vsHbPromoted' = IF Mut = "skip_inv_punish" THEN vsHbPromoted ELSE FALSE
    /\ lastMsg' = "none"
    /\ lastRes' = "inv_cmpct"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp,
                   b1Data, b2Data, b2InFl, badState, bcVars,
                   vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep>>

RecvBlockTxnB1 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ ~b1Failed
    /\ (B1PbWaiting \/ b1Stage = "pb_dirty")
    /\ IF WithVs
       THEN /\ b1Data' = FALSE
            /\ b1Stage' = "none"
            /\ lastMsg' = "none"
            /\ lastRes' = "pow_accept"
            /\ vsPending' = "b1_txn"
            /\ vsSrc' = "p1_cmpct"
            /\ vsPowFired' = CanNewPoW(1, tip = "base")
            /\ vsHighFastAnn' = NextHighFastAnn(1, tip = "base")
            /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(1, tip = "base"))
            /\ UNCHANGED <<tip, t1InMp, t1RbfInMp, t2InMp, t3InMp, vsHbPromoted>>
       ELSE /\ b1Data' = TRUE
            /\ b1Stage' = "none"
            /\ lastMsg' = "none"
            /\ lastRes' = "blk_ok"
            /\ IF b2Data
               THEN /\ tip' = "blkB2"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = FALSE
               ELSE IF tip = "base"
               THEN /\ tip' = "blkB1"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = t3InMp
               ELSE /\ tip' = "blkA"
                    /\ t1InMp' = t1InMp
                    /\ t1RbfInMp' = t1RbfInMp
                    /\ t2InMp' = t2InMp
                    /\ t3InMp' = t3InMp
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, aState, f1InOrph, f2InOrph, b1Hdr, b2Data, b2InFl, badState, p1Disc, bcVars>>

RecvBlockTxnB1Mut ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ b1Stage \in {"need_1", "need_2", "need_12", "pb_dirty", "pb_null", "req_blk"}
    /\ IF b1Stage = "req_blk"
       THEN /\ b1Stage' = "req_blk"
            /\ b1Failed' = b1Failed
            /\ b1MutDrop' = b1MutDrop
            /\ b2InFl' = b2InFl
            /\ f1InOrph' = f1InOrph
            /\ f2InOrph' = f2InOrph
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = vsHbPromoted
            /\ lastMsg' = "none"
            /\ lastRes' = "unexp_txn"
       ELSE IF b1Stage = "pb_null"
       THEN /\ b1Stage' = "none"
            /\ b1Failed' = b1Failed
            /\ b1MutDrop' = b1MutDrop
            /\ b2InFl' = IF Mut = "skip_null_punish" THEN b2InFl ELSE FALSE
            /\ f1InOrph' = IF Mut = "skip_null_punish" THEN f1InOrph ELSE FALSE
            /\ f2InOrph' = IF Mut = "skip_null_punish" THEN f2InOrph ELSE FALSE
            /\ p1Disc' = IF Mut = "skip_null_punish" THEN FALSE ELSE TRUE
            /\ vsHbPromoted' = IF Mut = "skip_null_punish" THEN vsHbPromoted ELSE FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "multi_txn"
       ELSE IF BC!OutcomePoisons(MalleatedCmpctOutcome)
       THEN /\ b1Stage' = "pb_null"
            /\ b1Failed' = TRUE
            /\ b1MutDrop' = b1MutDrop
            /\ b2InFl' = b2InFl
            /\ f1InOrph' = f1InOrph
            /\ f2InOrph' = f2InOrph
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = vsHbPromoted
            /\ lastMsg' = "gd_blk_b1"
            /\ lastRes' = "fill_fail"
       ELSE IF CB!FillOutcomeAction("FAILED", TRUE, TRUE, Mut /= "punish_fill_failed") = "punish"
       THEN /\ b1Stage' = "none"
            /\ b1Failed' = b1Failed
            /\ b1MutDrop' = TRUE
            /\ b2InFl' = FALSE
            /\ f1InOrph' = FALSE
            /\ f2InOrph' = FALSE
            /\ p1Disc' = TRUE
            /\ vsHbPromoted' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "fill_fail"
       ELSE /\ b1Stage' = "pb_null"
            /\ b1Failed' = b1Failed
            /\ b1MutDrop' = TRUE
            /\ b2InFl' = b2InFl
            /\ f1InOrph' = f1InOrph
            /\ f2InOrph' = f2InOrph
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = vsHbPromoted
            /\ lastMsg' = "gd_blk_b1"
            /\ lastRes' = "fill_fail"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp,
                   b1Hdr, b1Data, b2Hdr, b2Data, badHdr, badState, badMutDrop,
                   vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep>>

RecvBlockTxnB1Inv ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ (B1PbWaiting \/ b1Stage = "pb_dirty")
    /\ b1Stage' = "none"
    /\ b2InFl' = IF Mut = "skip_inv_punish" THEN b2InFl ELSE FALSE
    /\ f1InOrph' = IF Mut = "skip_inv_punish" THEN f1InOrph ELSE FALSE
    /\ f2InOrph' = IF Mut = "skip_inv_punish" THEN f2InOrph ELSE FALSE
    /\ p1Disc' = IF Mut = "skip_inv_punish" THEN FALSE ELSE TRUE
    /\ vsHbPromoted' = IF Mut = "skip_inv_punish" THEN vsHbPromoted ELSE FALSE
    /\ lastMsg' = "none"
    /\ lastRes' = "inv_txn"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp,
                   b1Hdr, b1Data, b2Data, badState, bcVars,
                   vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep>>

RecvBlockB1 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ ~b1Failed
    /\ b1Stage \in {"req_blk", "pb_dirty", "pb_null"}
    /\ IF WithVs
       THEN /\ b1Data' = FALSE
            /\ b1Stage' = "none"
            /\ lastMsg' = "none"
            /\ lastRes' = "pow_accept"
            /\ vsPending' = "b1_full"
            /\ vsSrc' = "p1_full"
            /\ vsPowFired' = CanNewPoW(1, tip = "base")
            /\ vsHighFastAnn' = NextHighFastAnn(1, tip = "base")
            /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(1, tip = "base"))
            /\ UNCHANGED <<tip, t1InMp, t1RbfInMp, t2InMp, t3InMp, vsHbPromoted>>
       ELSE /\ b1Data' = TRUE
            /\ b1Stage' = "none"
            /\ lastMsg' = "none"
            /\ lastRes' = "blk_ok"
            /\ IF b2Data
               THEN /\ tip' = "blkB2"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = FALSE
               ELSE IF tip = "base"
               THEN /\ tip' = "blkB1"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = t3InMp
               ELSE /\ tip' = "blkA"
                    /\ t1InMp' = t1InMp
                    /\ t1RbfInMp' = t1RbfInMp
                    /\ t2InMp' = t2InMp
                    /\ t3InMp' = t3InMp
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, aState, f1InOrph, f2InOrph, b1Hdr, b2Data, b2InFl, badState, p1Disc, bcVars>>

RecvBlockB1Mut ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ b1Stage \in {"req_blk", "pb_dirty", "pb_null"}
    /\ b1Stage' = "none"
    /\ b1MutDrop' = TRUE
    /\ b2InFl' = IF Mut = "skip_blk_mut_punish" THEN b2InFl ELSE FALSE
    /\ f1InOrph' = IF Mut = "skip_blk_mut_punish" THEN f1InOrph ELSE FALSE
    /\ f2InOrph' = IF Mut = "skip_blk_mut_punish" THEN f2InOrph ELSE FALSE
    /\ p1Disc' = IF Mut = "skip_blk_mut_punish" THEN FALSE ELSE TRUE
    /\ vsHbPromoted' = IF Mut = "skip_blk_mut_punish" THEN vsHbPromoted ELSE FALSE
    /\ lastMsg' = "none"
    /\ lastRes' = "blk_mut"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp,
                   b1Hdr, b1Data, b2Hdr, b2Data, badHdr, badState, b1Failed, badMutDrop,
                   vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep>>

RecvCmpctB2 ==
    /\ ~WithBad
    /\ vsPending = "none"
    /\ b1Hdr /\ BD!CanRequestBlock(PeerConn, InFlMap, HaveBlks, "p1", 3)
    /\ b2Hdr' = TRUE
    /\ IF t3InMp
       THEN IF WithVs
            THEN /\ b2Data' = FALSE
                 /\ b2InFl' = FALSE
                 /\ lastMsg' = "none"
                 /\ lastRes' = "pow_accept"
                 /\ tip' = tip
                 /\ t1InMp' = t1InMp
                 /\ t1RbfInMp' = t1RbfInMp
                 /\ t2InMp' = t2InMp
                 /\ t3InMp' = t3InMp
                 /\ vsPending' = "b2_cmpct"
                 /\ vsSrc' = "p1_cmpct"
                 /\ vsPowFired' = CanNewPoW(2, tip = "blkB1")
                 /\ vsHighFastAnn' = NextHighFastAnn(2, tip = "blkB1")
                 /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(2, tip = "blkB1"))
                 /\ vsHbPromoted' = vsHbPromoted
            ELSE /\ b2Data' = TRUE
                 /\ b2InFl' = FALSE
                 /\ lastMsg' = "none"
                 /\ lastRes' = "recon_0"
                 /\ IF b1Data
                    THEN /\ tip' = "blkB2"
                         /\ t1InMp' = FALSE
                         /\ t1RbfInMp' = FALSE
                         /\ t2InMp' = FALSE
                         /\ t3InMp' = FALSE
                    ELSE /\ tip' = tip
                         /\ t1InMp' = t1InMp
                         /\ t1RbfInMp' = t1RbfInMp
                         /\ t2InMp' = t2InMp
                         /\ t3InMp' = t3InMp
                 /\ UNCHANGED vsVars
       ELSE /\ b2Data' = FALSE
            /\ b2InFl' = TRUE
            /\ lastMsg' = "gbt_b2_1"
            /\ lastRes' = "gbt_b2"
            /\ tip' = tip
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ t3InMp' = t3InMp
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, aState, f1InOrph, f2InOrph, b1Hdr, b1Data, b1Stage, badHdr, badState, p1Disc, b1Failed, b1MutDrop, badMutDrop>>

RecvBlockTxnB2 ==
    /\ ~WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ b2InFl
    /\ IF WithVs
       THEN /\ b2Data' = FALSE
            /\ b2InFl' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "pow_accept"
            /\ vsPending' = "b2_txn"
            /\ vsSrc' = "p1_cmpct"
            /\ vsPowFired' = CanNewPoW(2, tip = "blkB1")
            /\ vsHighFastAnn' = NextHighFastAnn(2, tip = "blkB1")
            /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(2, tip = "blkB1"))
            /\ UNCHANGED <<tip, t1InMp, t1RbfInMp, t2InMp, t3InMp, vsHbPromoted>>
       ELSE /\ b2Data' = TRUE
            /\ b2InFl' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "blk_ok"
            /\ IF b1Data
               THEN /\ tip' = "blkB2"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = FALSE
               ELSE /\ tip' = tip
                    /\ t1InMp' = t1InMp
                    /\ t1RbfInMp' = t1RbfInMp
                    /\ t2InMp' = t2InMp
                    /\ t3InMp' = t3InMp
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, aState, f1InOrph, f2InOrph, b1Hdr, b1Data, b1Stage, badState, p1Disc, bcVars>>

RecvCmpctBad ==
    /\ WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ badState = "none"
    /\ badHdr' = TRUE
    /\ IF WithVs
       THEN /\ badState' = "none"
            /\ p1Disc' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "pow_accept"
            /\ vsPending' = "bad_cmpct"
            /\ vsSrc' = "p1_cmpct"
            /\ vsPowFired' = CanNewPoW(1, tip = "base")
            /\ vsHighFastAnn' = NextHighFastAnn(1, tip = "base")
            /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(1, tip = "base"))
            /\ vsHbPromoted' = vsHbPromoted
       ELSE /\ badState' = "failed"
            /\ p1Disc' = IF Mut = "punish_cmpct_bad" THEN TRUE ELSE FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "bad_cmpct"
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Hdr, b2Data, b1Stage, b2InFl, b1Failed, b1MutDrop, badMutDrop>>

RecvCmpctBadDup ==
    /\ WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ badState = "none"
    /\ badHdr' = TRUE
    /\ badState' = "inflight"
    /\ p1Disc' = FALSE
    /\ lastMsg' = "gd_blk_bad"
    /\ lastRes' = "init_fail"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Hdr, b2Data, b1Stage, b2InFl, b1Failed, b1MutDrop, badMutDrop, vsVars>>

RecvBlockBad ==
    /\ WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ badState = "inflight"
    /\ IF WithVs
       THEN /\ badState' = "inflight"
            /\ p1Disc' = FALSE
            /\ lastMsg' = "none"
            /\ lastRes' = "pow_accept"
            /\ vsPending' = "bad_full"
            /\ vsSrc' = "p1_full"
            /\ vsPowFired' = CanNewPoW(1, tip = "base")
            /\ vsHighFastAnn' = NextHighFastAnn(1, tip = "base")
            /\ vsFastAnnRep' = (vsFastAnnRep \/ IsRepeatFastAnn(1, tip = "base"))
            /\ vsHbPromoted' = vsHbPromoted
       ELSE /\ badState' = "failed"
            /\ p1Disc' = IF Mut = "skip_blk_bad_punish" THEN FALSE ELSE TRUE
            /\ lastMsg' = "none"
            /\ lastRes' = "bad_blk"
            /\ UNCHANGED vsVars
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Data, b1Stage, b2InFl, bcVars>>

RecvBlockBadMut ==
    /\ WithBad
    /\ ~p1Disc
    /\ vsPending = "none"
    /\ badState = "inflight"
    /\ badState' = "none"
    /\ badMutDrop' = TRUE
    /\ p1Disc' = IF Mut = "skip_blk_mut_punish" THEN FALSE ELSE TRUE
    /\ vsHbPromoted' = IF Mut = "skip_blk_mut_punish" THEN vsHbPromoted ELSE FALSE
    /\ lastMsg' = "none"
    /\ lastRes' = "blk_mut"
    /\ UNCHANGED <<t1InExtra, tip, aState, t1InMp, t1RbfInMp, t2InMp, t3InMp, f1InOrph, f2InOrph,
                   b1Hdr, b1Data, b2Hdr, b2Data, b1Stage, b2InFl, badHdr, b1Failed, b1MutDrop,
                   vsPending, vsSrc, vsHighFastAnn, vsPowFired, vsFastAnnRep>>

VsFinishBlockChecked ==
    /\ WithVs
    /\ ~p1Disc
    /\ vsPending /= "none"
    /\ Mut # "vs_stall_checked"
    /\ ~(Mut = "vs_drop_bad_checked" /\ vsPending \in {"bad_cmpct", "bad_full"})
    /\ vsPending' = "none"
    /\ vsSrc' = "none"
    /\ vsPowFired' = FALSE
    /\ lastMsg' = "none"
    /\ IF vsPending = "blkA"
       THEN /\ tip' = "blkA"
            /\ aState' = "active"
            /\ t1InMp' = FALSE
            /\ t1RbfInMp' = FALSE
            /\ t2InMp' = t2InMp
            /\ t3InMp' = FALSE
            /\ b1Data' = b1Data
            /\ b2Data' = b2Data
            /\ badState' = badState
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = vsHbPromoted
            /\ lastRes' = "blkA"
       ELSE IF vsPending \in {"b1_cmpct", "b1_txn", "b1_full"}
       THEN /\ aState' = aState
            /\ b1Data' = TRUE
            /\ b2Data' = b2Data
            /\ badState' = badState
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = IF vsSrc \in {"p1_cmpct", "p1_full"} /\ ~b2InFl THEN TRUE ELSE vsHbPromoted
            /\ lastRes' = IF vsPending = "b1_cmpct" THEN "recon_0" ELSE "blk_ok"
            /\ IF b2Data
               THEN /\ tip' = "blkB2"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = FALSE
               ELSE IF tip = "base"
               THEN /\ tip' = "blkB1"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = t3InMp
               ELSE /\ tip' = "blkA"
                    /\ t1InMp' = t1InMp
                    /\ t1RbfInMp' = t1RbfInMp
                    /\ t2InMp' = t2InMp
                    /\ t3InMp' = t3InMp
       ELSE IF vsPending \in {"b2_cmpct", "b2_txn"}
       THEN /\ aState' = aState
            /\ b1Data' = b1Data
            /\ b2Data' = TRUE
            /\ badState' = badState
            /\ p1Disc' = FALSE
            /\ vsHbPromoted' = IF vsSrc = "p1_cmpct" /\ ~B1InFl THEN TRUE ELSE vsHbPromoted
            /\ lastRes' = IF vsPending = "b2_cmpct" THEN "recon_0" ELSE "blk_ok"
            /\ IF b1Data
               THEN /\ tip' = "blkB2"
                    /\ t1InMp' = FALSE
                    /\ t1RbfInMp' = FALSE
                    /\ t2InMp' = FALSE
                    /\ t3InMp' = FALSE
               ELSE /\ tip' = tip
                    /\ t1InMp' = t1InMp
                    /\ t1RbfInMp' = t1RbfInMp
                    /\ t2InMp' = t2InMp
                    /\ t3InMp' = t3InMp
       ELSE IF vsPending = "bad_cmpct"
       THEN /\ tip' = tip
            /\ aState' = aState
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ t3InMp' = t3InMp
            /\ b1Data' = b1Data
            /\ b2Data' = b2Data
            /\ badState' = "failed"
            /\ p1Disc' = IF Mut = "punish_cmpct_bad" THEN TRUE ELSE FALSE
            /\ vsHbPromoted' = IF Mut = "punish_cmpct_bad" THEN FALSE ELSE vsHbPromoted
            /\ lastRes' = "bad_cmpct"
       ELSE /\ tip' = tip
            /\ aState' = aState
            /\ t1InMp' = t1InMp
            /\ t1RbfInMp' = t1RbfInMp
            /\ t2InMp' = t2InMp
            /\ t3InMp' = t3InMp
            /\ b1Data' = b1Data
            /\ b2Data' = b2Data
            /\ badState' = "failed"
            /\ p1Disc' = IF Mut = "skip_blk_bad_punish" THEN FALSE ELSE TRUE
            /\ vsHbPromoted' = IF Mut = "skip_blk_bad_punish" THEN vsHbPromoted ELSE FALSE
            /\ lastRes' = "bad_blk"
    /\ UNCHANGED <<t1InExtra, f1InOrph, f2InOrph, b1Hdr, b1Stage, b2InFl, bcVars, vsHighFastAnn, vsFastAnnRep>>

Next ==
    \/ SubmitT1
    \/ SubmitT1Rbf
    \/ SubmitT2
    \/ SubmitT3
    \/ PushExtra1
    \/ PushExtra2
    \/ ConnectBlockA
    \/ DisconnectBlockA
    \/ RecvHeadersB1
    \/ RecvCmpctB1
    \/ RecvCmpctB1Unsol
    \/ RecvCmpctB1Dup
    \/ RecvCmpctB1Inv
    \/ RecvBlockTxnB1
    \/ RecvBlockTxnB1Mut
    \/ RecvBlockTxnB1Inv
    \/ RecvBlockB1
    \/ RecvBlockB1Mut
    \/ RecvCmpctB2
    \/ RecvBlockTxnB2
    \/ RecvCmpctBad
    \/ RecvCmpctBadDup
    \/ RecvBlockBad
    \/ RecvBlockBadMut
    \/ VsFinishBlockChecked

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(VsFinishBlockChecked)

TypeOK ==
    /\ tip \in {"base", "blkA", "blkB1", "blkB2"}
    /\ aState \in {"none", "active", "invalid"}
    /\ t1InMp \in BOOLEAN
    /\ t1RbfInMp \in BOOLEAN
    /\ t2InMp \in BOOLEAN
    /\ t3InMp \in BOOLEAN
    /\ f1InOrph \in BOOLEAN
    /\ f2InOrph \in BOOLEAN
    /\ t1InExtra \in BOOLEAN
    /\ b1Hdr \in BOOLEAN
    /\ b1Data \in BOOLEAN
    /\ b2Hdr \in BOOLEAN
    /\ b2Data \in BOOLEAN
    /\ b1Stage \in {"none", "req_cmpct", "req_blk", "need_1", "need_2", "need_12", "pb_dirty", "pb_null"}
    /\ b2InFl \in BOOLEAN
    /\ badHdr \in BOOLEAN
    /\ badState \in {"none", "inflight", "failed"}
    /\ p1Disc \in BOOLEAN
    /\ lastMsg \in {"none", "gbt_1", "gbt_2", "gbt_12", "gbt_b2_1", "gd_cmpct_b1", "gd_blk_b1", "gd_blk_bad"}
    /\ lastRes \in {
        "none", "mp_ok", "rbf_ok", "orph_ok", "blkA", "discA", "hdr_b1",
        "recon_0", "gbt_b1", "cmpct_hdr", "gbt_b2", "init_fail", "fill_fail", "eq_fb",
        "inv_cmpct", "inv_txn", "multi_txn", "unexp_txn", "blk_ok", "blk_mut",
        "bad_cmpct", "bad_blk", "pow_accept"
       }
    /\ b1Failed \in BOOLEAN
    /\ b1MutDrop \in BOOLEAN
    /\ badMutDrop \in BOOLEAN
    /\ vsPending \in {"none", "blkA", "b1_cmpct", "b1_txn", "b1_full", "b2_cmpct", "b2_txn", "bad_cmpct", "bad_full"}
    /\ vsSrc \in {"none", "p1_cmpct", "p1_full"}
    /\ vsHighFastAnn \in 0..2
    /\ vsPowFired \in BOOLEAN
    /\ vsFastAnnRep \in BOOLEAN
    /\ vsHbPromoted \in BOOLEAN

ComponentInvs ==
    /\ CB!AbsTypeOK
    /\ CB!AbsHaveClearsInflight
    /\ CS!AbsTypeOK
    /\ CS!AbsTipValid
    /\ CS!AbsFailedClosed
    /\ BD!AbsTypeOK
    /\ BD!AbsInFlightConnected
    /\ BD!AbsNoHaveInFlight
    /\ BD!AbsPerPeerLimit
    /\ MP!AbsNoConflicts
    /\ VS!AbsTypeOK
    /\ BC!AbsTypeOK
    /\ BC!AbsHeaderBeforePoison
    /\ BC!AbsHeaderBeforeMutDrop

FastAnnounceMonotonic ==
    /\ ~vsFastAnnRep
    /\ vsHighFastAnn \in 0..2

NewPowBeforeDiskWrite ==
    (vsPending /= "none" /\ vsPowFired) =>
        /\ (vsPending = "blkA" => aState = "none")
        /\ (vsPending \in {"b1_cmpct", "b1_txn", "b1_full"} => ~b1Data)
        /\ (vsPending \in {"b2_cmpct", "b2_txn"} => ~b2Data)
        /\ (vsPending \in {"bad_cmpct", "bad_full"} => badState /= "failed")

BlockSourceCleaned ==
    (vsPending = "none") => (vsSrc = "none")

HbPromotionSound ==
    vsHbPromoted => (~p1Disc /\ (b1Data \/ b2Data))

MempoolBlockDisjoint ==
    /\ ~(t1InMp /\ t1RbfInMp)
    /\ (tip = "blkA" => (~t1InMp /\ ~t1RbfInMp /\ ~t3InMp))
    /\ (tip = "blkB1" => (~t1InMp /\ ~t1RbfInMp /\ ~t2InMp))
    /\ (tip = "blkB2" => (~t1InMp /\ ~t1RbfInMp /\ ~t2InMp /\ ~t3InMp))

ReorgDominance ==
    /\ ((b1Data /\ b2Data) => tip = "blkB2")
    /\ (tip = "blkB2" => (b1Data /\ b2Data))
    /\ (tip = "blkB1" => (b1Data /\ ~b2Data))

InFlightDataDisjoint ==
    /\ CB!AbsHaveClearsInflight
    /\ (b2Data => ~b2InFl)
    /\ (b1Stage /= "none" => b1Hdr)
    /\ (b1Data => b1Hdr)
    /\ (p1Disc => (b1Stage = "none" /\ ~b2InFl /\ ~f1InOrph /\ ~f2InOrph))

FailedFallbackBenign ==
    (lastRes \in {"init_fail", "fill_fail", "eq_fb"}) => (~p1Disc /\ lastMsg \in {"gd_blk_b1", "gd_blk_bad"})

MutatedCmpctNeverPoisons ==
    /\ (MutDropSet \cap FailedSet) = {}
    /\ (2 \in MutDropSet => (2 \notin FailedSet /\ ~b1Failed))
    /\ (lastRes = "fill_fail" =>
        /\ 2 \in MutDropSet
        /\ 2 \notin FailedSet
        /\ BC!OutcomeAllowsRetry(MalleatedCmpctOutcome)
        /\ ~BC!OutcomePoisons(MalleatedCmpctOutcome)
        /\ (~p1Disc => (b1Stage = "pb_null" /\ lastMsg = "gd_blk_b1" /\ ~b1Failed /\ ENABLED RecvBlockB1)))

ExtraRingRescuesRbf ==
    (t1InExtra /\ lastRes = "gbt_b1") => lastMsg = "gbt_2"

InvalidAndDoubleFailPunished ==
    (lastRes \in {"inv_cmpct", "inv_txn", "multi_txn", "blk_mut", "bad_blk"}) => p1Disc

CompactBadExempt ==
    (lastRes = "bad_cmpct") => (~p1Disc /\ badState = "failed")

HonestCompactFlowSafe ==
    (lastRes \in {"mp_ok", "rbf_ok", "orph_ok", "hdr_b1", "recon_0", "gbt_b1", "cmpct_hdr", "gbt_b2", "blk_ok", "pow_accept"}) => ~p1Disc

FallbackNotStranded ==
    /\ (b1Stage \in {"req_blk", "pb_dirty", "pb_null"} => (~b1Data /\ ~p1Disc /\ b1Hdr /\ B1InFl))
    /\ (lastRes = "eq_fb" => (b1Stage = "req_blk" /\ lastMsg = "gd_blk_b1" /\ ~p1Disc))
    /\ (lastRes = "fill_fail" => (b1Stage = "pb_null" /\ lastMsg = "gd_blk_b1" /\ ~p1Disc))

WaitStateRequestsSent ==
    /\ (lastRes = "gbt_b1" => (b1Stage \in {"need_1", "need_2", "need_12"} /\ lastMsg \in {"gbt_1", "gbt_2", "gbt_12"}))
    /\ (lastRes = "gbt_b2" => (b2InFl /\ lastMsg = "gbt_b2_1"))
    /\ (lastRes = "hdr_b1" => (b1Hdr /\ b1Stage \in {"req_cmpct", "req_blk"} /\ lastMsg \in {"gd_cmpct_b1", "gd_blk_b1"}))
    /\ (lastRes = "cmpct_hdr" => (b1Hdr /\ b1Stage = "req_blk" /\ lastMsg = "gd_blk_b1"))

PartialStateCleanedOnAdvance ==
    /\ (tip = "blkB1" => b1Stage = "none")
    /\ (tip = "blkB2" => (b1Stage = "none" /\ ~b2InFl))
    /\ (p1Disc => badState /= "inflight")
    /\ ((~WithVs /\ lastRes = "blk_ok") => ((b1Data \/ b2Data) /\ ~p1Disc))

ComponentSteps ==
    /\ CS!AbsStepSpec
    /\ MP!AbsStepSpec
    /\ VS!AbsStepSpec
    /\ BC!AbsStepSpec

BlockCheckedEventuallyCompletes ==
    (vsPending # "none" /\ ~p1Disc) ~> (vsPending = "none")

WNoBug1DirtyPb == ~(b1Stage = "pb_dirty")
WNoBug2EqWorkWaste == ~(b1Stage = "req_blk" /\ lastRes = "eq_fb")
WNoRbfExtraRescue == ~(aState = "none" /\ t1RbfInMp /\ ~f2InOrph /\ b1Stage = "need_2")
WNoExtraRingEvict == ~(aState = "none" /\ t1RbfInMp /\ f2InOrph /\ b1Stage = "need_12")
WNoCmpctReorg == ~(tip = "blkB2" /\ aState = "active")
WNoDiscARestore == ~(tip = "blkB2" /\ aState = "invalid" /\ lastRes = "recon_0")
WNoBadCmpctExempt == ~(lastRes = "bad_cmpct" /\ ~p1Disc)
WNoBadBlkPunish == ~(lastRes = "bad_blk" /\ p1Disc)
WNoExtraAfterReorg == ~(tip = "blkB1" /\ aState = "invalid" /\ lastRes = "recon_0")
WNoCmpctUnsolHdr == ~(lastRes = "cmpct_hdr" /\ tip = "blkA" /\ b1Hdr /\ b1Stage = "req_blk")
WNoDirtyPbInv == ~(b1Stage = "pb_dirty" /\ ENABLED RecvBlockTxnB1Inv)
WNoSnapshotSurvivesRingEvict == ~(tip = "blkB1" /\ f2InOrph /\ lastRes = "blk_ok")
WNoVsNewPow == ~(vsPending \in {"b1_cmpct", "b1_txn", "b1_full"} /\ vsPowFired /\ vsHighFastAnn = 1 /\ ~b1Data /\ vsSrc /= "none")

====
