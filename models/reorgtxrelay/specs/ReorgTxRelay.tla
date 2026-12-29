---- MODULE ReorgTxRelay ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS Scenario, Mut

AllTxs == {"txA", "cA", "txB", "txSp", "cB", "txLow", "cLow"}
AllOrphs == {"cA", "cB", "cLow"}
OrphPeers == {"p1"}

ScenTxs ==
    CASE Scenario = "async_race" -> {"txA", "cA"}
      [] Scenario = "reorg_workset" -> {"txB", "cB"}
      [] OTHER -> {"txLow", "cLow"}

ScenOrphs == ScenTxs \cap AllOrphs

ScenTips ==
    CASE Scenario = "async_race" -> {"base", "b1", "b2", "f1"}
      [] Scenario = "reorg_workset" -> {"base", "s1", "s2", "fc3"}
      [] OTHER -> {"base", "e1", "blkLow", "deep11"}

VsSubs == {"peerman"}
VsAsyncKinds == {"BlockDisconnected", "BlockConnected"}
VsSyncKinds == {"ActiveTipChange"}
VsLimitThresh == 1

SigEntries == {
    "BlockDisconnected",
    "BlockConnected_b1",
    "BlockConnected_b2",
    "BlockConnected_f1",
    "BlockConnected_s1",
    "BlockConnected_s2",
    "BlockConnected_fc1",
    "BlockConnected_fc2",
    "BlockConnected_fc3",
    "BlockConnected_e1",
    "BlockConnected_blkLow"
}

SigKind(e) ==
    IF e = "BlockDisconnected" THEN "BlockDisconnected" ELSE "BlockConnected"

TxIn == [t \in AllTxs |->
    CASE t = "txA" -> {"f0"}
      [] t = "cA" -> {"txA_0"}
      [] t = "txB" -> {"f1"}
      [] t = "txSp" -> {"txB_0", "f2"}
      [] t = "cB" -> {"txB_0"}
      [] t = "txLow" -> {"f3"}
      [] OTHER -> {"txLow_0"}]

TxOut == [t \in AllTxs |->
    CASE t = "txA" -> {"txA_0"}
      [] t = "cA" -> {"cA_0"}
      [] t = "txB" -> {"txB_0", "txB_1"}
      [] t = "txSp" -> {"txSp_0"}
      [] t = "cB" -> {"cB_0"}
      [] t = "txLow" -> {"txLow_0"}
      [] OTHER -> {"cLow_0"}]

TxSize == [t \in AllTxs |-> 200]

ChainN == 12
ChainPar == [b \in 0..11 |->
    CASE b = 2 -> 1
      [] b = 5 -> 4
      [] b = 7 -> 6
      [] b = 8 -> 7
      [] b = 11 -> 10
      [] OTHER -> 0]
ChainW == [b \in 0..11 |-> IF b = 11 THEN 10 ELSE 1]

VARIABLES tip, mp, orph, workset, req, rejFilt, reconsFilt, confFilt, sigQ
vars == <<tip, mp, orph, workset, req, rejFilt, reconsFilt, confFilt, sigQ>>

TipId ==
    CASE tip = "base" -> 0
      [] tip = "b1" -> 1
      [] tip = "b2" -> 2
      [] tip = "f1" -> 3
      [] tip = "s1" -> 4
      [] tip = "s2" -> 5
      [] tip = "fc3" -> 8
      [] tip = "e1" -> 9
      [] tip = "blkLow" -> 10
      [] OTHER -> 11

MpDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}

OrphMap == [t \in AllOrphs |-> IF t \in orph THEN {"p1"} ELSE {}]
ReconMap == [t \in AllOrphs |-> IF t \in workset THEN {"p1"} ELSE {}]
ReqMap == [k \in OrphPeers \X AllTxs |-> IF k[2] \in ScenTxs THEN req[k[2]] ELSE "-"]
AbsQueue == [i \in 1..Len(sigQ) |-> SigKind(sigQ[i])]

CS == INSTANCE ChainSelect_If WITH
    N <- ChainN,
    Par <- ChainPar,
    W <- ChainW,
    absHdr <- 0..11,
    absData <- 0..11,
    absFailed <- {},
    absTip <- TipId

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- {},
    Size <- TxSize,
    MaxCluster <- 10,
    MaxPool <- 20,
    MaxBytes <- 0,
    TrucMax <- 0,
    TrucChildMax <- 0,
    absMp <- mp,
    absDeps <- MpDeps(mp),
    absDelta <- [t \in AllTxs |-> 0],
    absMinFee <- <<0, 1>>

ORPH == INSTANCE Orphanage_If WITH
    OrphPeers <- OrphPeers,
    OrphTxs <- AllOrphs,
    MaxLatScore <- 3000,
    MaxMemPerPeer <- 404000,
    absOrph <- OrphMap,
    absRecon <- ReconMap

REQ == INSTANCE TxRequest_If WITH
    ReqPeers <- OrphPeers,
    ReqHashes <- AllTxs,
    MaxPeerAnn <- 100,
    MaxPeerInFlight <- 100,
    absSt <- ReqMap

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubs,
    VsAsyncKinds <- VsAsyncKinds,
    VsSyncKinds <- VsSyncKinds,
    VsLimitThresh <- VsLimitThresh,
    absSubs <- VsSubs,
    absQueue <- AbsQueue,
    absAsyncActive <- FALSE,
    absSyncActive <- FALSE,
    absStopped <- FALSE

TipHeight == 101 + CS!Height[TipId]

ConfirmedSet ==
    CASE tip = "b2" -> {"txA"}
      [] tip = "s1" -> {"txB"}
      [] tip = "s2" -> {"txB", "txSp"}
      [] tip \in {"blkLow", "deep11"} -> {"txLow"}
      [] OTHER -> {}

ConfirmedScen == ConfirmedSet \cap ScenTxs

ParentOf(c) ==
    CASE c = "cA" -> "txA"
      [] c = "cB" -> "txB"
      [] OTHER -> "txLow"

ChildOf(p) ==
    CASE p = "txA" -> "cA"
      [] p = "txB" -> "cB"
      [] OTHER -> "cLow"

ParentUtxoAvail(c) ==
    CASE c = "cA" -> ("txA" \in mp \/ tip = "b2")
      [] c = "cB" -> ("txB" \in mp \/ tip = "s1")
      [] OTHER -> ("txLow" \in mp \/ tip \in {"blkLow", "deep11"})

BlockTxs(ev) ==
    CASE ev = "BlockConnected_b2" -> {"txA"}
      [] ev = "BlockConnected_s1" -> {"txB"}
      [] ev = "BlockConnected_blkLow" -> {"txLow"}
      [] OTHER -> {}

BlockConflictOrphs(ev) ==
    IF ev = "BlockConnected_s2" THEN {"cB"} ELSE {}

AlreadyHave(t, incRecons) ==
    \/ t \in mp
    \/ t \in ORPH!OrphanTxSet(OrphMap)
    \/ t \in confFilt
    \/ t \in rejFilt
    \/ (incRecons /\ t \in reconsFilt)

ClearOnTipRej == IF Mut = "skip_tip_clear_rej" THEN rejFilt ELSE {}
ClearOnTipRecons == IF Mut = "skip_tip_clear_rej" THEN reconsFilt ELSE {}
ClearOnTipConf == IF Mut \in {"fix_sync_clear_conf", "fix_sync_conf_filter"} THEN {} ELSE confFilt

Init ==
    /\ tip = "base"
    /\ mp = {}
    /\ orph = {}
    /\ workset = {}
    /\ req = [t \in ScenTxs |-> "-"]
    /\ rejFilt = {}
    /\ reconsFilt = {}
    /\ confFilt = {}
    /\ sigQ = <<>>

RecvInv(t) ==
    /\ t \in ScenTxs
    /\ IF AlreadyHave(t, TRUE)
       THEN UNCHANGED vars
       ELSE /\ req' = [req EXCEPT ![t] = IF @ = "-" THEN "CAND" ELSE @]
            /\ UNCHANGED <<tip, mp, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>

GetRequestsToSend ==
    /\ \E t \in ScenTxs : req[t] = "CAND"
    /\ req' = [t \in ScenTxs |->
           IF req[t] # "CAND" THEN req[t]
           ELSE IF ~AlreadyHave(t, FALSE) \/ Mut = "skip_getreq_forget" THEN "REQ"
           ELSE "-"]
    /\ UNCHANGED <<tip, mp, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>

RecvTxParent(t) ==
    /\ t \in ScenTxs \ ScenOrphs
    /\ LET req0 == [req EXCEPT ![t] = "-"]
           c == ChildOf(t)
       IN IF AlreadyHave(t, FALSE)
          THEN /\ req' = req0
               /\ UNCHANGED <<tip, mp, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>
          ELSE IF t \in reconsFilt
          THEN IF c \in orph /\ c \notin mp /\ c \notin rejFilt
               THEN /\ mp' = mp \cup {t, c}
                    /\ orph' = orph \ {c}
                    /\ workset' = workset \ {c}
                    /\ req' = [req0 EXCEPT ![c] = "-"]
                    /\ UNCHANGED <<tip, rejFilt, reconsFilt, confFilt, sigQ>>
               ELSE /\ req' = req0
                    /\ UNCHANGED <<tip, mp, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>
          ELSE IF t \in ConfirmedSet
          THEN /\ req' = req0
               /\ UNCHANGED <<tip, mp, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>
          ELSE IF t = "txA" /\ TipHeight < 102
          THEN /\ rejFilt' = rejFilt \cup {t}
               /\ req' = req0
               /\ UNCHANGED <<tip, mp, orph, workset, reconsFilt, confFilt, sigQ>>
          ELSE IF t = "txLow"
          THEN /\ reconsFilt' = reconsFilt \cup {t}
               /\ IF c \in orph /\ c \notin mp /\ c \notin rejFilt
                  THEN /\ mp' = mp \cup {t, c}
                       /\ orph' = orph \ {c}
                       /\ workset' = workset \ {c}
                       /\ req' = [req0 EXCEPT ![c] = "-"]
                  ELSE /\ req' = req0
                       /\ UNCHANGED <<mp, orph, workset>>
               /\ UNCHANGED <<tip, rejFilt, confFilt, sigQ>>
          ELSE /\ mp' = mp \cup {t}
               /\ workset' = IF c \in orph THEN workset \cup {c} ELSE workset
               /\ req' = req0
               /\ UNCHANGED <<tip, orph, rejFilt, reconsFilt, confFilt, sigQ>>

RecvTxChild(c) ==
    /\ c \in ScenOrphs
    /\ LET req0 == [req EXCEPT ![c] = "-"]
           p == ParentOf(c)
       IN IF AlreadyHave(c, FALSE)
          THEN /\ req' = req0
               /\ UNCHANGED <<tip, mp, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>
          ELSE IF ParentUtxoAvail(c)
          THEN /\ mp' = mp \cup {c}
               /\ req' = req0
               /\ UNCHANGED <<tip, orph, workset, rejFilt, reconsFilt, confFilt, sigQ>>
          ELSE IF p \in rejFilt
          THEN /\ rejFilt' = rejFilt \cup {c}
               /\ req' = req0
               /\ UNCHANGED <<tip, mp, orph, workset, reconsFilt, confFilt, sigQ>>
          ELSE /\ orph' = orph \cup {c}
               /\ req' = [req0 EXCEPT ![p] = IF ~AlreadyHave(p, FALSE) /\ req0[p] = "-" THEN "CAND" ELSE req0[p]]
               /\ UNCHANGED <<tip, mp, workset, rejFilt, reconsFilt, confFilt, sigQ>>

ProcessOrphanTx ==
    /\ workset # {}
    /\ \E c \in workset :
        IF Mut = "skip_process_orphan"
        THEN UNCHANGED vars
        ELSE IF ParentUtxoAvail(c)
             THEN /\ mp' = mp \cup {c}
                  /\ orph' = orph \ {c}
                  /\ workset' = workset \ {c}
                  /\ req' = [req EXCEPT ![c] = "-"]
                  /\ UNCHANGED <<tip, rejFilt, reconsFilt, confFilt, sigQ>>
             ELSE /\ workset' = workset \ {c}
                  /\ UNCHANGED <<tip, mp, orph, req, rejFilt, reconsFilt, confFilt, sigQ>>

VsDispatch ==
    /\ sigQ # <<>>
    /\ LET ev == VS!VsHead(sigQ)
           btxs == BlockTxs(ev)
           confs == BlockConflictOrphs(ev)
           orph1 == orph \ (btxs \cup confs)
           ws1 == workset \ (btxs \cup confs)
           kids == {c \in orph1 : \E p \in btxs : MP!MpParent(p, c)}
       IN /\ sigQ' = VS!VsDequeue(sigQ)
          /\ IF ev = "BlockDisconnected"
             THEN /\ confFilt' = IF Mut = "skip_clear_conf_on_disc" THEN confFilt ELSE {}
                  /\ UNCHANGED <<tip, mp, orph, workset, req, rejFilt, reconsFilt>>
             ELSE /\ orph' = orph1
                  /\ workset' = ws1 \cup kids
                  /\ confFilt' = confFilt \cup (IF Mut = "fix_sync_conf_filter" THEN btxs \cap ConfirmedScen ELSE btxs)
                  /\ req' = [t \in ScenTxs |->
                         IF t \in btxs /\ Mut # "skip_forget_on_block" THEN "-" ELSE req[t]]
                  /\ UNCHANGED <<tip, mp, rejFilt, reconsFilt>>

MineB1 ==
    /\ Scenario = "async_race"
    /\ tip = "base"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "b1"
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_b1")
    /\ UNCHANGED <<mp, orph, workset, req>>

MineB2 ==
    /\ Scenario = "async_race"
    /\ tip = "b1"
    /\ sigQ = <<>>
    /\ tip' = "b2"
    /\ mp' = mp \ {"txA"}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_b2")
    /\ UNCHANGED <<orph, workset, req>>

InvalidateB1 ==
    /\ Scenario = "async_race"
    /\ tip = "b2"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "base"
    /\ mp' = {}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = sigQ \o <<"BlockDisconnected", "BlockDisconnected">>
    /\ UNCHANGED <<orph, workset, req>>

MineF1 ==
    /\ Scenario = "async_race"
    /\ tip = "base"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "f1"
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_f1")
    /\ UNCHANGED <<mp, orph, workset, req>>

InvalidateF1 ==
    /\ Scenario = "async_race"
    /\ tip = "f1"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "base"
    /\ mp' = {}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockDisconnected")
    /\ UNCHANGED <<orph, workset, req>>

MineS1 ==
    /\ Scenario = "reorg_workset"
    /\ tip = "base"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "s1"
    /\ mp' = mp \ {"txB"}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_s1")
    /\ UNCHANGED <<orph, workset, req>>

MineS2 ==
    /\ Scenario = "reorg_workset"
    /\ tip = "s1"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "s2"
    /\ mp' = mp \ {"cB"}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_s2")
    /\ UNCHANGED <<orph, workset, req>>

ReorgToFc3 ==
    /\ Scenario = "reorg_workset"
    /\ tip = "s2"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "fc3"
    /\ mp' = mp \cup {"txB"}
    /\ workset' = IF Mut = "fix_reorg_workset" /\ "cB" \in orph THEN workset \cup {"cB"} ELSE workset
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = sigQ \o <<"BlockDisconnected", "BlockDisconnected", "BlockConnected_fc1", "BlockConnected_fc2", "BlockConnected_fc3">>
    /\ UNCHANGED <<orph, req>>

MineE1 ==
    /\ Scenario = "pkg_reorg"
    /\ tip = "base"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "e1"
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_e1")
    /\ UNCHANGED <<mp, orph, workset, req>>

InvalidateE1 ==
    /\ Scenario = "pkg_reorg"
    /\ tip = "e1"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "base"
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockDisconnected")
    /\ UNCHANGED <<mp, orph, workset, req>>

MineBlkLow ==
    /\ Scenario = "pkg_reorg"
    /\ tip = "base"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "blkLow"
    /\ mp' = mp \ {"txLow"}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockConnected_blkLow")
    /\ UNCHANGED <<orph, workset, req>>

InvalidateBlkLow ==
    /\ Scenario = "pkg_reorg"
    /\ tip = "blkLow"
    /\ ~VS!VsOverLimit(AbsQueue, VsLimitThresh)
    /\ tip' = "base"
    /\ mp' = mp \cup {"txLow"}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = ClearOnTipConf
    /\ sigQ' = Append(sigQ, "BlockDisconnected")
    /\ UNCHANGED <<orph, workset, req>>

MineDeep11 ==
    /\ Scenario = "pkg_reorg"
    /\ tip = "blkLow"
    /\ sigQ = <<>>
    /\ tip' = "deep11"
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ UNCHANGED <<mp, orph, workset, req, confFilt, sigQ>>

InvalidateDeep11 ==
    /\ Scenario = "pkg_reorg"
    /\ tip = "deep11"
    /\ sigQ = <<>>
    /\ tip' = "base"
    /\ mp' = IF Mut = "skip_deep_inval_drop" THEN mp \cup {"txLow"} ELSE {}
    /\ rejFilt' = ClearOnTipRej
    /\ reconsFilt' = ClearOnTipRecons
    /\ confFilt' = {}
    /\ sigQ' = <<>>
    /\ UNCHANGED <<orph, workset, req>>

Next ==
    \/ \E t \in ScenTxs : RecvInv(t)
    \/ GetRequestsToSend
    \/ \E t \in ScenTxs \ ScenOrphs : RecvTxParent(t)
    \/ \E c \in ScenOrphs : RecvTxChild(c)
    \/ ProcessOrphanTx
    \/ VsDispatch
    \/ MineB1
    \/ MineB2
    \/ InvalidateB1
    \/ MineF1
    \/ InvalidateF1
    \/ MineS1
    \/ MineS2
    \/ ReorgToFc3
    \/ MineE1
    \/ InvalidateE1
    \/ MineBlkLow
    \/ InvalidateBlkLow
    \/ MineDeep11
    \/ InvalidateDeep11

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(VsDispatch)
    /\ WF_vars(GetRequestsToSend)
    /\ WF_vars(ProcessOrphanTx)

TypeOK ==
    /\ tip \in ScenTips
    /\ mp \subseteq ScenTxs
    /\ orph \subseteq ScenOrphs
    /\ workset \subseteq ScenOrphs
    /\ req \in [ScenTxs -> {"-", "CAND", "REQ"}]
    /\ rejFilt \subseteq ScenTxs
    /\ reconsFilt \subseteq ScenTxs
    /\ confFilt \subseteq ScenTxs
    /\ \A i \in 1..Len(sigQ) : sigQ[i] \in SigEntries

ComponentInvs ==
    /\ MP!AbsNoConflicts
    /\ ORPH!AbsReconSubset
    /\ REQ!AbsTypeOK
    /\ VS!AbsTypeOK

ConfirmedNotInMempool ==
    mp \cap ConfirmedScen = {}

MempoolOrphanDisjoint ==
    mp \cap orph = {}

DrainedConfirmedCleaned ==
    sigQ = <<>> =>
        \A t \in ConfirmedScen : t \notin orph /\ ~REQ!HasActive(ReqMap, t)

SignalQueueBound ==
    VS!AbsQueueBound(VsLimitThresh + 5)

NoStaleConfirmedFilter ==
    \A t \in ScenTxs : t \in confFilt => (t \in ConfirmedScen \/ t \in mp)

OrphanAddRequestsParent ==
    [][\A c \in ScenOrphs :
        (c \notin orph /\ c \in orph' /\ ParentOf(c) \notin rejFilt) =>
            req'[ParentOf(c)] \in {"CAND", "REQ"}]_vars

NoStrandedResurrectedOrphan ==
    (sigQ = <<>> /\ "txB" \in mp /\ "cB" \in orph) => "cB" \in workset

TipChangeClearsRejects ==
    [][(tip' # tip) => (rejFilt' = {} /\ reconsFilt' = {})]_vars

NoGetDataAlreadyHave ==
    [][\A t \in ScenTxs : (req[t] = "CAND" /\ AlreadyHave(t, FALSE)) => req'[t] # "REQ"]_vars

ComponentSteps ==
    /\ CS!AbsStepSpec
    /\ MP!AbsStepSpec

SignalsDrain ==
    (sigQ # <<>>) ~> (sigQ = <<>>)

BlockDiscClearsConf ==
    \A t \in ScenTxs :
        (t \in confFilt /\ (\E i \in 1..Len(sigQ) : sigQ[i] = "BlockDisconnected")) ~> (t \notin confFilt)

ConfirmedClearedFromTxReq ==
    \A t \in ScenTxs : (t \in ConfirmedScen /\ REQ!HasActive(ReqMap, t)) ~> (~REQ!HasActive(ReqMap, t) \/ t \notin ConfirmedScen)

MempoolClearedFromTxReq ==
    \A t \in ScenTxs : (t \in mp /\ req[t] = "CAND") ~> (req[t] = "-" \/ t \notin mp)

WorksetResolves ==
    \A c \in ScenOrphs : (c \in workset) ~> (c \notin workset)

ResurrectedOrphanResolves ==
    ("txB" \in mp /\ "cB" \in orph) ~> ("cB" \notin orph \/ "txB" \notin mp)

WNoStrandedOrphanAfterDrain ==
    ~(sigQ = <<>> /\ "cA" \in orph /\ "txA" \notin mp /\ tip # "b2" /\ req["txA"] = "-")

WNoTipUnblocksTxA ==
    ~(tip = "f1" /\ "txA" \in mp /\ "cA" \in mp)

WNo1P1CAccepted ==
    ~("txLow" \in mp /\ "cLow" \in mp)

WNoDeepInvalClearsAll ==
    ~(tip = "base" /\ "txLow" \notin mp /\ "txLow" \notin confFilt /\ "cLow" \in orph /\ REQ!IsRequested(ReqMap, "p1", "txLow"))

====
