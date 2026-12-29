---- MODULE PkgRelay ----
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS Mode, Mut

IsPkgMode == Mode \in {"pkg", "pkg_vs", "pkg_vs_reorg"}
IsVsMode == Mode \in {"pkg_vs", "pkg_vs_reorg"}
VsSubsSet == {"peerman"}
VsAsyncSet == {"BlockConnected", "BlockDisconnected", "UpdatedBlockTip"}
VsSyncSet == {"ActiveTipChange", "BlockChecked", "NewPoWValidBlock"}

Peers == {"p1", "p2"}
PkgTxs == {"gp", "p", "c"}
TrucTxs == {"tp", "tc1", "tc1c", "tc2", "kill", "orph"}
PolicyTxs == {"p3", "c3", "c3sib", "c3big", "gc3", "c2onv3", "adv1", "adv2"}
TopoTxs == {"pa", "pb", "cab", "pb_dep", "cab_dep", "pa_conf", "ov1", "ov2"}
FailTxs == {"pf", "cf"}
AllTxs == PkgTxs \cup TrucTxs \cup PolicyTxs \cup TopoTxs \cup FailTxs
ReqTxs == {"pf", "conf"}
OrphTxs == CASE IsPkgMode -> {"p", "c"}
             [] Mode = "truc" -> {"orph"}
             [] Mode = "fail" -> {"cf"}
             [] Mode = "topo" -> {"cab"}
             [] OTHER -> {"c3", "adv1", "adv2"}
MpTxs == CASE IsPkgMode -> {"gp", "p", "c"}
           [] Mode = "truc" -> {"tp", "tc1", "tc1c", "tc2", "kill"}
           [] Mode = "fail" -> {"gp"}
           [] Mode = "topo" -> {"pa", "pb", "cab", "pb_dep", "cab_dep"}
           [] OTHER -> {"p3", "c3", "c3sib"}
OrphPairs == CASE IsPkgMode -> {"p", "c"} \X Peers
               [] Mode = "truc" -> {<<"orph", "p1">>}
               [] Mode = "fail" -> {"cf"} \X Peers
               [] Mode = "topo" -> {}
               [] OTHER -> {<<"c3", "p1">>, <<"adv1", "p2">>, <<"adv2", "p2">>}
ReqHashes == IF Mode = "fail" THEN ReqTxs ELSE {"p"}

TxIn == [t \in AllTxs |->
    CASE t = "gp"     -> {"f0"}
      [] t = "p"      -> {"gp0"}
      [] t = "c"      -> {"p0"}
      [] t = "tp"     -> {"f3"}
      [] t = "tc1"    -> {"tp0", "f4"}
      [] t = "tc1c"   -> {"tc1_0"}
      [] t = "tc2"    -> {"tp1"}
      [] t = "kill"   -> {"f4"}
      [] t = "orph"   -> {"tc2_0", "miss91"}
      [] t = "p3"     -> {"cb0"}
      [] t = "c3"     -> {"p3_0"}
      [] t = "c3sib"  -> {"p3_1"}
      [] t = "c3big"  -> {"p3_0"}
      [] t = "gc3"    -> {"c3_0"}
      [] t = "c2onv3"  -> {"p3_0"}
      [] t = "adv1"    -> {"fake_a"}
      [] t = "adv2"    -> {"fake_b"}
      [] t = "pa"      -> {"f1"}
      [] t = "pb"      -> {"f5"}
      [] t = "cab"     -> {"pa_0", "pb_0"}
      [] t = "pb_dep"  -> {"pa_1"}
      [] t = "cab_dep" -> {"pa_0", "pb_dep_0"}
      [] t = "pa_conf" -> {"f1"}
      [] t = "ov1"     -> {"ov1_in"}
      [] t = "pf"      -> {"f6"}
      [] t = "cf"      -> {"pf0"}
      [] OTHER         -> {"ov2_in"}]

TxOut == [t \in AllTxs |->
    CASE t = "gp"      -> {"gp0"}
      [] t = "p"       -> {"p0"}
      [] t = "c"       -> {"c0"}
      [] t = "tp"      -> {"tp0", "tp1"}
      [] t = "tc1"     -> {"tc1_0"}
      [] t = "tc1c"    -> {"tc1c_0"}
      [] t = "tc2"     -> {"tc2_0"}
      [] t = "kill"    -> {"kill_0"}
      [] t = "orph"    -> {"orph_0"}
      [] t = "p3"      -> {"p3_0", "p3_1"}
      [] t = "c3"      -> {"c3_0"}
      [] t = "c3sib"   -> {"c3sib_0"}
      [] t = "c3big"   -> {"c3big_0"}
      [] t = "gc3"     -> {"gc3_0"}
      [] t = "c2onv3"  -> {"c2_0"}
      [] t = "adv1"    -> {"adv1_0"}
      [] t = "adv2"    -> {"adv2_0"}
      [] t = "pa"      -> {"pa_0", "pa_1"}
      [] t = "pb"      -> {"pb_0"}
      [] t = "cab"     -> {"cab_0"}
      [] t = "pb_dep"  -> {"pb_dep_0"}
      [] t = "cab_dep" -> {"cab_dep_0"}
      [] t = "pa_conf" -> {"pa_conf_0"}
      [] t = "ov1"     -> {"ov1_0"}
      [] t = "pf"      -> {"pf0"}
      [] t = "cf"      -> {"cf0"}
      [] OTHER         -> {"ov2_0"}]

TrucSet == {"tp", "tc1", "tc1c", "tc2", "orph", "p3", "c3", "c3sib", "c3big", "gc3"}
TxSize == [t \in AllTxs |-> IF t = "c3big" THEN 1400 ELSE 200]
TxWeight == [t \in AllTxs |-> IF t \in {"ov1", "ov2"} THEN 206000 ELSE TxSize[t] * 4]
MaxPkgCount == 25
MaxPkgWeight == 404000

RECURSIVE SeqWeight(_, _)
SeqWeight(seq, i) ==
    IF i > Len(seq) THEN 0
    ELSE TxWeight[seq[i]] + SeqWeight(seq, i + 1)

PkgCheckCount(n, w) ==
    IF n > MaxPkgCount THEN "pkg_too_many"
    ELSE IF n > 1 /\ w > MaxPkgWeight THEN "pkg_too_large"
    ELSE "ok"

PkgCheck(seq) ==
    IF PkgCheckCount(Len(seq), SeqWeight(seq, 1)) # "ok" THEN PkgCheckCount(Len(seq), SeqWeight(seq, 1))
    ELSE IF \E i, j \in 1..Len(seq) : i # j /\ seq[i] = seq[j] THEN "pkg_dups"
    ELSE IF \E i, j \in 1..Len(seq) : i <= j /\ TxOut[seq[j]] \cap TxIn[seq[i]] # {} THEN "pkg_not_sorted"
    ELSE IF \E i, j \in 1..Len(seq) : i # j /\ TxIn[seq[i]] \cap TxIn[seq[j]] # {} THEN "pkg_conflict"
    ELSE "ok"

IsWellFormedPkg(seq) == PkgCheck(seq) = "ok"

IsChildWithParentsPkg(seq) ==
    /\ Len(seq) >= 2
    /\ \A i \in 1..(Len(seq) - 1) : TxOut[seq[i]] \cap TxIn[seq[Len(seq)]] # {}

IsChildWithParentsTreePkg(seq) ==
    /\ IsChildWithParentsPkg(seq)
    /\ \A i, j \in 1..(Len(seq) - 1) : TxOut[seq[j]] \cap TxIn[seq[i]] = {}

DirectDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}
DepsOf(P) ==
    LET d1 == DirectDeps(P)
    IN d1 \cup {<<a, c>> \in P \X P : \E b \in P : <<a, b>> \in d1 /\ <<b, c>> \in d1}

OrphOf(o, t) == {p \in Peers : <<t, p>> \in o}
OrphMap(o) == [t \in OrphTxs |-> OrphOf(o, t)]
ReconMap(r) == [t \in OrphTxs |-> IF t = "p" /\ r # "none" THEN {r} ELSE {}]
ReqMap(q) == [k \in Peers \X ReqHashes |-> IF k = <<"p1", "p">> THEN q ELSE "-"]
LowestPeer(S) == IF "p1" \in S THEN "p1" ELSE "p2"
Rank == [q \in Peers |-> IF q = "p1" THEN 0 ELSE 1]
Draw(S, w) == IF Cardinality(S) < 2 THEN <<>> ELSE <<<<Cardinality(S), Cardinality({q \in S : Rank[q] < Rank[w]})>>>>
MoreOf(q, r) == IF r = q THEN {q} ELSE {}

Obs0 == [more |-> {}, ws |-> {}, picks |-> <<>>, gd |-> {}, pkg |-> "none", erased |-> 0]
WsObs(t, S, w) == [Obs0 EXCEPT !.ws = {<<t, w>>}, !.picks = IF Mut = "unsteered_draw" THEN <<>> ELSE Draw(S, w)]

AnnStates == {"-", "Ct", "Cw", "Rt", "Rw", "Dt", "Dw"}
Fst0 == [req |-> [k \in Peers \X ReqTxs |-> "-"], rc |-> FALSE, pk |-> FALSE, have |-> FALSE]
IsCand(a) == a \in {"Ct", "Cw"}
IsReq(a) == a \in {"Rt", "Rw"}
IsLive(a) == a \in {"Ct", "Cw", "Rt", "Rw"}
TyOf(a) == IF a \in {"Ct", "Rt", "Dt"} THEN "t" ELSE "w"
Other(q) == IF q = "p1" THEN "p2" ELSE "p1"
LiveOf(R, h) == {q \in Peers : IsLive(R[<<q, h>>])}
ClearHash(R, h) == [k \in DOMAIN R |-> IF k[2] = h THEN "-" ELSE R[k]]
AnnRecv(R, q, h, ty) == IF R[<<q, h>>] = "-" THEN [R EXCEPT ![<<q, h>>] = "C" \o ty] ELSE R
AnnResp(R, q, h) ==
    IF ~IsLive(R[<<q, h>>]) THEN R
    ELSE IF LiveOf(R, h) = {q} THEN ClearHash(R, h)
    ELSE [R EXCEPT ![<<q, h>>] = "D" \o TyOf(R[<<q, h>>])]
AnnForgetW(R, h) ==
    LET W == {q \in Peers : R[<<q, h>>] # "-" /\ TyOf(R[<<q, h>>]) = "w"}
    IN IF W \cap LiveOf(R, h) # {} /\ LiveOf(R, h) \subseteq W THEN ClearHash(R, h)
    ELSE [k \in DOMAIN R |-> IF k[2] = h /\ k[1] \in W THEN "-" ELSE R[k]]
Tie(R, h) == \A q \in Peers : IsCand(R[<<q, h>>])
Requestable(R, q, h) == IsCand(R[<<q, h>>]) /\ ~IsReq(R[<<Other(q), h>>])

VARIABLES tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, lastRes, vsQueue, pendingTipSync, obs, fst

vars == <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, lastRes, vsQueue, pendingTipSync, obs, fst>>

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- TrucSet,
    Size <- TxSize,
    MaxCluster <- 64,
    MaxPool <- 20,
    MaxBytes <- 0,
    TrucMax <- 10000,
    TrucChildMax <- 1000,
    absMp <- mp,
    absDeps <- DepsOf(mp),
    absDelta <- [t \in AllTxs |-> 0],
    absMinFee <- <<0, 1>>

ORPH == INSTANCE Orphanage_If WITH
    OrphPeers <- Peers,
    OrphTxs <- OrphTxs,
    MaxLatScore <- 3000,
    MaxMemPerPeer <- 404000,
    absOrph <- OrphMap(orph),
    absRecon <- ReconMap(pRecon)

FstToAbsSt(a) ==
    CASE a \in {"Ct", "Cw"} -> "CAND"
      [] a \in {"Rt", "Rw"} -> "REQ"
      [] a \in {"Dt", "Dw"} -> "COMP"
      [] OTHER              -> "-"

TrAbsSt ==
    IF Mode = "fail"
    THEN [k \in Peers \X ReqHashes |-> FstToAbsSt(fst.req[k])]
    ELSE ReqMap(reqP)

TR == INSTANCE TxRequest_If WITH
    ReqPeers <- Peers,
    ReqHashes <- ReqHashes,
    MaxPeerAnn <- 5000,
    MaxPeerInFlight <- 100,
    absSt <- TrAbsSt

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubsSet,
    VsAsyncKinds <- VsAsyncSet,
    VsSyncKinds <- VsSyncSet,
    VsLimitThresh <- 10,
    absSubs <- VsSubsSet,
    absQueue <- vsQueue,
    absAsyncActive <- FALSE,
    absSyncActive <- pendingTipSync,
    absStopped <- FALSE

GpAvail == "gp" \in mp \/ tip = "blkA"
GpHad == IF IsVsMode THEN ("gp" \in mp \/ confFilt) ELSE ("gp" \in mp \/ tip = "blkA" \/ confFilt)
PHad == OrphOf(orph, "p") # {} \/ "p" \in mp
SamePeerC == OrphOf(orph, "p") # {} /\ OrphOf(orph, "p") \subseteq OrphOf(orph, "c")

Init ==
    /\ tip = "base"
    /\ conn = Peers
    /\ mp = {}
    /\ orph = {}
    /\ pRecon = "none"
    /\ reqP = "-"
    /\ rej = {}
    /\ recons = FALSE
    /\ confFilt = FALSE
    /\ lastRes = "none"
    /\ vsQueue = <<>>
    /\ pendingTipSync = FALSE
    /\ obs = Obs0
    /\ fst = Fst0

P1SendGP ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p1" \in conn
    /\ pRecon = "none"
    /\ (tip = "base" \/ (tip = "blkB2" /\ Mode /= "pkg_vs_reorg"))
    /\ "gp" \notin mp
    /\ mp' = mp \cup {"gp"}
    /\ IF OrphOf(orph, "p") # {} THEN
         \E w \in OrphOf(orph, "p") :
           /\ pRecon' = w
           /\ obs' = [WsObs("p", OrphOf(orph, "p"), w) EXCEPT !.more = IF Mut = "no_more_work" THEN {} ELSE MoreOf("p1", w)]
       ELSE
         /\ UNCHANGED pRecon
         /\ obs' = Obs0
    /\ lastRes' = "mp_ok"
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

P1SendP ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p1" \in conn
    /\ pRecon = "none"
    /\ "p" \notin mp
    /\ OrphOf(orph, "p") = {}
    /\ (~recons \/ <<"c", "p1">> \in orph)
    /\ IF ~GpAvail THEN
         /\ mp' = mp
         /\ orph' = orph \cup {<<"p", "p1">>} \cup (IF <<"c", "p2">> \in orph THEN {<<"p", "p2">>} ELSE {})
         /\ recons' = recons
         /\ lastRes' = "orph_added"
         /\ obs' = Obs0
       ELSE IF <<"c", "p1">> \in orph /\ Mut /= "skip_1p1c_rescue" THEN
         /\ mp' = mp \cup {"p", "c"}
         /\ orph' = {x \in orph : x[1] # "c"}
         /\ recons' = IF recons THEN TRUE ELSE (Mut /= "skip_recons_filter")
         /\ lastRes' = "pkg_ok"
         /\ obs' = [Obs0 EXCEPT !.pkg = "ok"]
       ELSE
         /\ mp' = mp
         /\ orph' = orph
         /\ recons' = IF recons THEN TRUE ELSE (Mut /= "skip_recons_filter")
         /\ lastRes' = "recons_cached"
         /\ obs' = Obs0
    /\ reqP' = IF reqP \in {"CAND", "REQ"} THEN "-" ELSE reqP
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, pRecon, rej, confFilt, vsQueue, pendingTipSync>>

P2SendP ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p2" \in conn
    /\ "p1" \notin conn
    /\ pRecon = "none"
    /\ "p" \notin mp
    /\ GpAvail
    /\ OrphOf(orph, "p") = {}
    /\ OrphOf(orph, "c") = {"p2"}
    /\ IF Mut /= "skip_1p1c_rescue" THEN
         /\ mp' = mp \cup {"p", "c"}
         /\ orph' = {x \in orph : x[1] # "c"}
         /\ recons' = IF recons THEN TRUE ELSE (Mut /= "skip_recons_filter")
         /\ lastRes' = "pkg_ok"
         /\ obs' = [Obs0 EXCEPT !.pkg = "ok"]
       ELSE
         /\ mp' = mp
         /\ orph' = orph
         /\ recons' = IF recons THEN TRUE ELSE (Mut /= "skip_recons_filter")
         /\ lastRes' = "recons_cached"
         /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, pRecon, reqP, rej, confFilt, vsQueue, pendingTipSync>>

P1SendC ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p1" \in conn
    /\ pRecon = "none"
    /\ "p" \notin mp
    /\ "c" \notin mp
    /\ OrphOf(orph, "c") = {}
    /\ orph' = orph \cup {<<"c", "p1">>}
    /\ reqP' = IF OrphOf(orph, "p") = {} /\ reqP = "-" THEN "CAND" ELSE reqP
    /\ lastRes' = "orph_added"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, pRecon, rej, recons, confFilt, vsQueue, pendingTipSync>>

PollGetDataP1 ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p1" \in conn
    /\ lastRes = "orph_added"
    /\ OrphOf(orph, "c") = {"p1"}
    /\ OrphOf(orph, "p") = {}
    /\ "p" \notin mp
    /\ reqP = "CAND"
    /\ IF recons /\ Mut = "skip_getdata_recons_parent" THEN
         /\ UNCHANGED reqP
         /\ lastRes' = "getdata_none"
         /\ obs' = Obs0
       ELSE
         /\ reqP' = "REQ"
         /\ lastRes' = "getdata_sent"
         /\ obs' = [Obs0 EXCEPT !.gd = {"p"}]
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, rej, recons, confFilt, vsQueue, pendingTipSync>>

P2InvP ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p2" \in conn
    /\ OrphOf(orph, "p") = {"p1"}
    /\ lastRes /= "ann_dropped"
    /\ IF ~GpHad \/ Mut = "fix_announcer_drop" THEN
         /\ orph' = orph \cup {<<"p", "p2">>}
         /\ lastRes' = "ann_added"
       ELSE
         /\ UNCHANGED orph
         /\ lastRes' = "ann_dropped"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

P2InvC ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p2" \in conn
    /\ ~(pRecon # "none" /\ <<"p", "p2">> \in orph)
    /\ OrphOf(orph, "c") = {"p1"}
    /\ lastRes /= "ann_dropped"
    /\ IF ~PHad \/ Mut = "fix_announcer_drop" THEN
         /\ orph' = orph \cup {<<"c", "p2">>}
         /\ lastRes' = "ann_added"
       ELSE
         /\ UNCHANGED orph
         /\ lastRes' = "ann_dropped"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

DisconnectP1 ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ "p1" \in conn
    /\ conn' = conn \ {"p1"}
    /\ orph' = IF Mut = "skip_orphan_handover"
               THEN {x \in orph : (<<"p", "p1">> \notin orph /\ x[1] = "p") \/ (<<"c", "p1">> \notin orph /\ x[1] = "c") \/ x[1] \notin {"p", "c"}}
               ELSE {x \in orph : x[2] # "p1"}
    /\ pRecon' = IF pRecon = "none" \/ OrphOf(orph', "p") = {} THEN "none"
                 ELSE IF pRecon \in OrphOf(orph', "p") THEN pRecon
                 ELSE LowestPeer(OrphOf(orph', "p"))
    /\ reqP' = "-"
    /\ lastRes' = IF (OrphOf(orph, "p") = Peers \/ OrphOf(orph, "c") = Peers) /\ Mut = "skip_orphan_handover"
                  THEN "handover_lost" ELSE "disc_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, mp, rej, recons, confFilt, vsQueue, pendingTipSync>>

ReconsiderOrphan ==
    /\ IsPkgMode
    /\ ~pendingTipSync
    /\ pRecon # "none"
    /\ OrphOf(orph, "p") # {}
    /\ pRecon' = "none"
    /\ IF ~GpAvail THEN
         /\ UNCHANGED <<mp, orph, recons>>
         /\ lastRes' = "recons_missing_parent"
       ELSE IF SamePeerC /\ Mut = "fix_orphan_1p1c_drop" THEN
         /\ mp' = mp \cup {"p", "c"}
         /\ orph' = {x \in orph : x[1] \notin {"p", "c"}}
         /\ recons' = TRUE
         /\ lastRes' = "recons_1p1c_ok"
       ELSE IF SamePeerC THEN
         /\ UNCHANGED mp
         /\ orph' = {x \in orph : x[1] # "p"}
         /\ recons' = IF recons THEN TRUE ELSE (Mut /= "skip_recons_filter")
         /\ lastRes' = "recons_1p1c_dropped"
       ELSE
         /\ UNCHANGED mp
         /\ orph' = {x \in orph : x[1] # "p"}
         /\ recons' = IF recons THEN TRUE ELSE (Mut /= "skip_recons_filter")
         /\ lastRes' = "recons_work_cached"
    /\ obs' = [Obs0 EXCEPT !.more = IF Mut = "no_more_work" THEN {} ELSE {pRecon}]
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, reqP, rej, confFilt, vsQueue, pendingTipSync>>

ConnectBlkGP ==
    /\ Mode \in {"pkg", "fail"}
    /\ tip = "base"
    /\ tip' = "blkA"
    /\ mp' = mp \ {"gp"}
    /\ confFilt' = TRUE
    /\ recons' = FALSE
    /\ IF OrphOf(orph, "p") # {} /\ pRecon = "none" THEN
         \E w \in OrphOf(orph, "p") :
           /\ pRecon' = w
           /\ obs' = WsObs("p", OrphOf(orph, "p"), w)
       ELSE
         /\ UNCHANGED pRecon
         /\ obs' = Obs0
    /\ lastRes' = "blk_ok"
    /\ fst' = [fst EXCEPT !.rc = FALSE, !.pk = FALSE, !.have = FALSE, !.req = IF Mut = "skip_block_forget" THEN fst.req ELSE ClearHash(fst.req, "conf")]
    /\ UNCHANGED <<conn, orph, reqP, rej, vsQueue, pendingTipSync>>

ReorgForkB ==
    /\ Mode \in {"pkg", "fail"}
    /\ tip = "blkA"
    /\ tip' = "blkB2"
    /\ mp' = mp \cup {"gp"}
    /\ confFilt' = IF Mut = "skip_conf_filter_reset" THEN TRUE ELSE FALSE
    /\ recons' = FALSE
    /\ lastRes' = "reorg_ok"
    /\ obs' = Obs0
    /\ fst' = [fst EXCEPT !.rc = FALSE, !.pk = FALSE, !.have = FALSE]
    /\ UNCHANGED <<conn, orph, pRecon, reqP, rej, vsQueue, pendingTipSync>>

VsConnectBlkGP ==
    /\ IsVsMode
    /\ ~pendingTipSync
    /\ tip = "base"
    /\ VS!VsQueueLen(vsQueue) < 2
    /\ tip' = "blkA"
    /\ mp' = mp \ {"gp"}
    /\ vsQueue' = VS!VsEnqueue(vsQueue, "BlockConnected")
    /\ pendingTipSync' = TRUE
    /\ lastRes' = "blk_enqueued"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<conn, orph, pRecon, reqP, rej, recons, confFilt>>

VsReorgForkB ==
    /\ IsVsMode
    /\ ~pendingTipSync
    /\ tip = "blkA"
    /\ VS!VsQueueLen(vsQueue) < 2
    /\ tip' = "blkB2"
    /\ mp' = IF Mode = "pkg_vs_reorg" THEN {} ELSE (mp \cup {"gp"})
    /\ vsQueue' = IF Mut = "vs_drop_block_disc" THEN vsQueue ELSE VS!VsEnqueue(vsQueue, "BlockDisconnected")
    /\ pendingTipSync' = TRUE
    /\ lastRes' = "reorg_enqueued"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<conn, orph, pRecon, reqP, rej, recons, confFilt>>

VsFireActiveTipChange ==
    /\ IsVsMode
    /\ pendingTipSync
    /\ "ActiveTipChange" \in VsSyncSet
    /\ pendingTipSync' = FALSE
    /\ recons' = IF Mut = "vs_sync_skips_active_tip" THEN recons ELSE FALSE
    /\ rej' = IF Mut = "vs_sync_skips_active_tip" THEN rej ELSE {}
    /\ lastRes' = "sync_tip_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, confFilt, vsQueue>>

VsDrainBlockConnected ==
    /\ IsVsMode
    /\ vsQueue # <<>>
    /\ VS!VsHead(vsQueue) = "BlockConnected"
    /\ vsQueue' = VS!VsDequeue(vsQueue)
    /\ confFilt' = TRUE
    /\ IF OrphOf(orph, "p") # {} /\ pRecon = "none" THEN
         \E w \in OrphOf(orph, "p") :
           /\ pRecon' = w
           /\ obs' = WsObs("p", OrphOf(orph, "p"), w)
       ELSE
         /\ UNCHANGED pRecon
         /\ obs' = Obs0
    /\ lastRes' = "async_conn_ok"
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, reqP, rej, recons, pendingTipSync>>

VsDrainBlockDisconnected ==
    /\ IsVsMode
    /\ vsQueue # <<>>
    /\ VS!VsHead(vsQueue) = "BlockDisconnected"
    /\ vsQueue' = VS!VsDequeue(vsQueue)
    /\ confFilt' = FALSE
    /\ lastRes' = "async_disc_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, pendingTipSync>>

VsP1InvGP ==
    /\ Mode = "pkg_vs_reorg"
    /\ ~pendingTipSync
    /\ "p1" \in conn
    /\ pRecon = "none"
    /\ tip = "blkB2"
    /\ "gp" \notin mp
    /\ IF confFilt THEN
         /\ lastRes /= "conf_filt_suppressed"
         /\ UNCHANGED <<mp, pRecon>>
         /\ lastRes' = "conf_filt_suppressed"
         /\ obs' = Obs0
       ELSE
         /\ mp' = mp \cup {"gp"}
         /\ lastRes' = "inv_gp_ok"
         /\ IF OrphOf(orph, "p") # {} THEN
              \E w \in OrphOf(orph, "p") :
                /\ pRecon' = w
                /\ obs' = [WsObs("p", OrphOf(orph, "p"), w) EXCEPT !.more = MoreOf("p1", w)]
            ELSE
              /\ UNCHANGED pRecon
              /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTP ==
    /\ Mode = "truc"
    /\ tip = "base"
    /\ "tp" \notin mp
    /\ mp' = mp \cup {"tp"}
    /\ lastRes' = "mp_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTC1 ==
    /\ Mode = "truc"
    /\ ("tp" \in mp \/ tip = "blkA")
    /\ "tc1" \notin mp
    /\ "tc2" \notin mp
    /\ "kill" \notin mp
    /\ mp' = mp \cup {"tc1"}
    /\ lastRes' = "mp_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTC1C ==
    /\ Mode = "truc"
    /\ tip = "blkA"
    /\ "tc1" \in mp
    /\ "tc1c" \notin mp
    /\ mp' = mp \cup {"tc1c"}
    /\ lastRes' = "mp_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

ConnectBlkA ==
    /\ Mode = "truc"
    /\ tip = "base"
    /\ "tc2" \notin mp
    /\ tip' = "blkA"
    /\ mp' = mp \ {"tp"}
    /\ rej' = {}
    /\ lastRes' = "blk_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<conn, orph, pRecon, reqP, recons, confFilt, vsQueue, pendingTipSync>>

ReorgToB2 ==
    /\ Mode = "truc"
    /\ tip = "blkA"
    /\ tip' = "blkB2"
    /\ mp' = mp \cup {"tp"}
    /\ rej' = {}
    /\ lastRes' = "reorg_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<conn, orph, pRecon, reqP, recons, confFilt, vsQueue, pendingTipSync>>

P1SendTC2 ==
    /\ Mode = "truc"
    /\ "tp" \in mp
    /\ "tc2" \notin mp
    /\ "tc2" \notin rej
    /\ LET sibs == {t \in mp : MP!MpParent("tp", t)}
       IN IF sibs = {} THEN
            /\ mp' = mp \cup {"tc2"}
            /\ UNCHANGED rej
            /\ lastRes' = "mp_ok"
          ELSE IF Cardinality(MP!MpDescOf(sibs, DepsOf(mp))) <= 1 /\ Mut /= "skip_truc_sibling_evict" THEN
            /\ mp' = (mp \ sibs) \cup {"tc2"}
            /\ UNCHANGED rej
            /\ lastRes' = "truc_evict"
          ELSE
            /\ UNCHANGED mp
            /\ rej' = rej \cup {"tc2"}
            /\ lastRes' = "truc_rej"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, recons, confFilt, vsQueue, pendingTipSync>>

P1SendKiller ==
    /\ Mode = "truc"
    /\ "tc1" \in mp
    /\ "kill" \notin mp
    /\ LET evict == MP!MpDescOf(MP!MpConf({"kill"}, mp), DepsOf(mp))
       IN mp' = (mp \ evict) \cup {"kill"}
    /\ lastRes' = "rbf_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

RpcAcceptTC2 ==
    /\ Mode = "truc"
    /\ "tp" \in mp
    /\ "tc1" \notin mp
    /\ "tc2" \notin mp
    /\ "tc2" \in rej
    /\ mp' = mp \cup {"tc2"}
    /\ lastRes' = "rpc_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

P1SendOrph ==
    /\ Mode = "truc"
    /\ "tc2" \in mp
    /\ OrphOf(orph, "orph") = {}
    /\ "orph" \notin rej
    /\ IF "tc2" \in rej /\ Mut /= "fix_stale_reject_parent" THEN
         /\ UNCHANGED orph
         /\ rej' = rej \cup {"orph"}
         /\ lastRes' = "rej_parents"
       ELSE
         /\ orph' = orph \cup {<<"orph", "p1">>}
         /\ UNCHANGED rej
         /\ lastRes' = "orph_added"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, pRecon, reqP, recons, confFilt, vsQueue, pendingTipSync>>

ConnectBlkB3 ==
    /\ Mode = "truc"
    /\ tip = "blkB2"
    /\ rej # {}
    /\ tip' = "blkB3"
    /\ rej' = IF Mut = "skip_tip_reject_reset" THEN rej ELSE {}
    /\ lastRes' = "blk_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<conn, mp, orph, pRecon, reqP, recons, confFilt, vsQueue, pendingTipSync>>

SubmitChildOrphan ==
    /\ Mode = "policy"
    /\ "p3" \notin mp /\ "c3" \notin mp /\ OrphOf(orph, "c3") = {}
    /\ orph' = orph \cup {<<"c3", "p1">>}
    /\ lastRes' = "orphan"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitParentSoloOr1p1c ==
    /\ Mode = "policy"
    /\ "p3" \notin mp
    /\ IF <<"c3", "p1">> \in orph /\ MP!MpTrucValid(mp \cup {"p3", "c3"}, DepsOf(mp \cup {"p3", "c3"})) THEN
         /\ mp' = mp \cup {"p3", "c3"}
         /\ orph' = {x \in orph : x[1] # "c3"}
         /\ lastRes' = "pkg_ok"
         /\ obs' = [Obs0 EXCEPT !.pkg = "ok"]
       ELSE
         /\ UNCHANGED <<mp, orph>>
         /\ lastRes' = "solo_fail"
         /\ obs' = [Obs0 EXCEPT !.pkg = IF <<"c3", "p1">> \in orph THEN "rej" ELSE "none"]
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTrucSibling ==
    /\ Mode = "policy"
    /\ "p3" \in mp /\ "c3" \in mp /\ "c3sib" \notin mp
    /\ LET sibs == {t \in mp : MP!MpParent("p3", t)}
       IN /\ Cardinality(MP!MpDescOf(sibs, DepsOf(mp))) <= 1
          /\ mp' = (mp \ sibs) \cup {"c3sib"}
    /\ lastRes' = "sib_evict"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTrucBigChildPkg ==
    /\ Mode = "policy"
    /\ "p3" \notin mp
    /\ LET cand == mp \cup {"p3", "c3big"}
       IN IF MP!MpTrucValid(cand, DepsOf(cand)) \/ Mut = "allow_bigchild" THEN
            /\ mp' = mp \cup {"p3"}
            /\ lastRes' = "pkg_ok"
          ELSE
            /\ UNCHANGED mp
            /\ lastRes' = "truc_reject"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTrucGrandchild ==
    /\ Mode = "policy"
    /\ "p3" \in mp /\ "c3" \in mp
    /\ LET cand == mp \cup {"gc3"}
       IN lastRes' = IF MP!MpTrucValid(cand, DepsOf(cand)) \/ Mut = "allow_grandchild"
                     THEN "pkg_ok" ELSE "truc_reject"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitV2ChildOnV3Pkg ==
    /\ Mode = "policy"
    /\ "p3" \notin mp
    /\ LET cand == mp \cup {"p3", "c2onv3"}
       IN IF MP!MpTrucValid(cand, DepsOf(cand)) \/ Mut = "allow_v2_on_v3" THEN
            /\ mp' = mp \cup {"p3"}
            /\ lastRes' = "pkg_ok"
          ELSE
            /\ UNCHANGED mp
            /\ lastRes' = "truc_reject"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitOver25Pkg ==
    /\ Mode = "policy"
    /\ lastRes' = IF PkgCheckCount(26, 26 * 800) = "ok" \/ Mut = "allow_26"
                  THEN "pkg_ok" ELSE PkgCheckCount(26, 26 * 800)
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

AdvAddOrphan ==
    /\ Mode = "policy"
    /\ "p2" \in conn
    /\ (<<"adv1", "p2">> \notin orph \/ <<"adv2", "p2">> \notin orph)
    /\ orph' = IF <<"adv1", "p2">> \notin orph
               THEN orph \cup {<<"adv1", "p2">>}
               ELSE orph \cup {<<"adv2", "p2">>}
    /\ lastRes' = "adv_orphan"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

AdvDisconnect ==
    /\ Mode = "policy"
    /\ "p2" \in conn
    /\ (<<"adv1", "p2">> \in orph \/ <<"adv2", "p2">> \in orph)
    /\ conn' = conn \ {"p2"}
    /\ orph' = IF Mut = "orphan_leak" THEN orph ELSE {x \in orph : x[2] # "p2"}
    /\ lastRes' = "disc"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, mp, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoSinglePkg ==
    /\ Mode = "topo"
    /\ "pa" \notin mp
    /\ LET pkg == <<"pa">>
       IN /\ IsWellFormedPkg(pkg)
          /\ mp' = mp \cup {"pa"}
          /\ lastRes' = "pkg_ok"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoTreePkg ==
    /\ Mode = "topo"
    /\ "cab" \notin mp
    /\ "cab_dep" \notin mp
    /\ LET pkg == <<"pa", "pb", "cab">>
       IN IF IsWellFormedPkg(pkg) /\ IsChildWithParentsTreePkg(pkg) THEN
            /\ mp' = mp \cup {"pa", "pb", "cab"}
            /\ lastRes' = "pkg_ok"
          ELSE
            /\ UNCHANGED mp
            /\ lastRes' = "topo_not_tree"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoNonTreePkg ==
    /\ Mode = "topo"
    /\ "cab" \notin mp
    /\ "cab_dep" \notin mp
    /\ LET pkg == <<"pa", "pb_dep", "cab_dep">>
       IN IF IsWellFormedPkg(pkg) /\ (IsChildWithParentsTreePkg(pkg) \/ (Mut = "allow_non_tree" /\ IsChildWithParentsPkg(pkg))) THEN
            /\ mp' = mp \cup {"pa", "pb_dep", "cab_dep"}
            /\ lastRes' = "pkg_ok"
          ELSE
            /\ UNCHANGED mp
            /\ lastRes' = "topo_not_tree"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoNotCwpPkg ==
    /\ Mode = "topo"
    /\ LET pkg == <<"pa", "pb">>
       IN IF IsWellFormedPkg(pkg) /\ (IsChildWithParentsTreePkg(pkg) \/ Mut = "allow_not_cwp") THEN
            /\ UNCHANGED mp
            /\ lastRes' = "pkg_ok"
          ELSE
            /\ UNCHANGED mp
            /\ lastRes' = "topo_not_cwp"
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoDupPkg ==
    /\ Mode = "topo"
    /\ LET pkg == <<"pa", "pa">>
       IN lastRes' = IF IsWellFormedPkg(pkg) THEN "pkg_ok" ELSE PkgCheck(pkg)
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoUnsortedPkg ==
    /\ Mode = "topo"
    /\ LET pkg == <<"cab", "pa", "pb">>
       IN lastRes' = IF IsWellFormedPkg(pkg) THEN "pkg_ok" ELSE PkgCheck(pkg)
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoConflictPkg ==
    /\ Mode = "topo"
    /\ LET pkg == <<"pa", "pa_conf">>
       IN lastRes' = IF IsWellFormedPkg(pkg) THEN "pkg_ok" ELSE PkgCheck(pkg)
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

SubmitTopoOverweightPkg ==
    /\ Mode = "topo"
    /\ LET pkg == <<"ov1", "ov2">>
       IN lastRes' = IF IsWellFormedPkg(pkg) THEN "pkg_ok" ELSE PkgCheck(pkg)
    /\ obs' = Obs0
    /\ UNCHANGED fst
    /\ UNCHANGED <<tip, conn, mp, orph, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

FailBase ==
    /\ Mode = "fail"
    /\ UNCHANGED <<conn, mp, pRecon, reqP, rej, recons, confFilt, vsQueue, pendingTipSync>>

P1SendCF ==
    /\ FailBase
    /\ <<"cf", "p1">> \notin orph
    /\ IF OrphOf(orph, "cf") = {} /\ tip # "blkF" THEN
         /\ orph' = orph \cup {<<"cf", "p1">>}
         /\ fst' = [fst EXCEPT !.req = AnnRecv(fst.req, "p1", "pf", "t")]
       ELSE
         /\ UNCHANGED <<orph, fst>>
    /\ lastRes' = "cf_sent"
    /\ obs' = Obs0
    /\ UNCHANGED tip

P2InvCF ==
    /\ FailBase
    /\ <<"cf", "p1">> \in orph
    /\ <<"cf", "p2">> \notin orph
    /\ orph' = orph \cup {<<"cf", "p2">>}
    /\ fst' = [fst EXCEPT !.req = AnnRecv(fst.req, "p2", "pf", "t")]
    /\ lastRes' = "inv_sent"
    /\ obs' = Obs0
    /\ UNCHANGED tip

P2InvPF ==
    /\ FailBase
    /\ fst.req[<<"p2", "pf">>] = "-"
    /\ fst' = IF fst.have THEN fst ELSE [fst EXCEPT !.req = AnnRecv(fst.req, "p2", "pf", "w")]
    /\ lastRes' = "inv_sent"
    /\ obs' = Obs0
    /\ UNCHANGED <<tip, orph>>

P2InvConf ==
    /\ FailBase
    /\ fst.req[<<"p2", "conf">>] = "-"
    /\ fst' = IF confFilt THEN fst ELSE [fst EXCEPT !.req = AnnRecv(fst.req, "p2", "conf", "w")]
    /\ lastRes' = "inv_sent"
    /\ obs' = Obs0
    /\ UNCHANGED <<tip, orph>>

P1SendPF ==
    /\ FailBase
    /\ tip # "blkF"
    /\ LET r1 == IF Mut = "skip_received_response" THEN fst.req ELSE AnnResp(fst.req, "p1", "pf")
            r2 == IF fst.rc \/ Mut = "skip_forget_type" THEN r1 ELSE AnnForgetW(r1, "pf")
            try == <<"cf", "p1">> \in orph /\ ~fst.pk
        IN /\ fst' = [fst EXCEPT !.req = r2, !.rc = TRUE, !.have = TRUE,
                                  !.pk = IF try /\ Mut # "skip_pkg_reject_cache" THEN TRUE ELSE fst.pk]
           /\ obs' = [Obs0 EXCEPT !.pkg = IF try THEN "rej" ELSE "none"]
    /\ lastRes' = "pf_sent"
    /\ UNCHANGED <<tip, orph>>

PollHad == [h \in ReqTxs |-> IF h = "pf" THEN tip = "blkF" ELSE confFilt]
PollGot(R, q) == {h \in ReqTxs : Requestable(R, q, h) /\ ~PollHad[h]}
PollNextReq(R, q) ==
    LET got == PollGot(R, q)
        gone == {h \in ReqTxs : Requestable(R, q, h) /\ PollHad[h]}
    IN [k \in DOMAIN R |->
          IF k[2] \in gone THEN "-"
          ELSE IF k[1] = q /\ k[2] \in got THEN "R" \o TyOf(R[k])
          ELSE R[k]]

PollP1 ==
    /\ FailBase
    /\ "p1" \in conn
    /\ \A h \in ReqTxs : ~Tie(fst.req, h)
    /\ fst' = [fst EXCEPT !.req = PollNextReq(fst.req, "p1")]
    /\ obs' = [Obs0 EXCEPT !.gd = PollGot(fst.req, "p1")]
    /\ lastRes' = "poll"
    /\ UNCHANGED <<tip, orph>>

PollP2 ==
    /\ FailBase
    /\ "p2" \in conn
    /\ \A h \in ReqTxs : ~Tie(fst.req, h)
    /\ fst' = [fst EXCEPT !.req = PollNextReq(fst.req, "p2")]
    /\ obs' = [Obs0 EXCEPT !.gd = PollGot(fst.req, "p2")]
    /\ lastRes' = "poll"
    /\ UNCHANGED <<tip, orph>>

ConnectBlkF ==
    /\ FailBase
    /\ tip = "base"
    /\ tip' = "blkF"
    /\ orph' = {x \in orph : x[1] # "cf"}
    /\ fst' = [fst EXCEPT !.rc = FALSE, !.pk = FALSE, !.have = TRUE, !.req = ClearHash(fst.req, "pf")]
    /\ obs' = [Obs0 EXCEPT !.erased = IF OrphOf(orph, "cf") # {} /\ Mut # "skip_block_erase" THEN 1 ELSE 0]
    /\ lastRes' = "blk_ok"

Next ==
    \/ P1SendGP
    \/ P1SendP
    \/ P2SendP
    \/ P1SendC
    \/ PollGetDataP1
    \/ P2InvP
    \/ P2InvC
    \/ DisconnectP1
    \/ ReconsiderOrphan
    \/ ConnectBlkGP
    \/ ReorgForkB
    \/ VsConnectBlkGP
    \/ VsReorgForkB
    \/ VsFireActiveTipChange
    \/ VsDrainBlockConnected
    \/ VsDrainBlockDisconnected
    \/ VsP1InvGP
    \/ SubmitTP
    \/ SubmitTC1
    \/ SubmitTC1C
    \/ ConnectBlkA
    \/ ReorgToB2
    \/ P1SendTC2
    \/ P1SendKiller
    \/ RpcAcceptTC2
    \/ P1SendOrph
    \/ ConnectBlkB3
    \/ SubmitChildOrphan
    \/ SubmitParentSoloOr1p1c
    \/ SubmitTrucSibling
    \/ SubmitTrucBigChildPkg
    \/ SubmitTrucGrandchild
    \/ SubmitV2ChildOnV3Pkg
    \/ SubmitOver25Pkg
    \/ AdvAddOrphan
    \/ AdvDisconnect
    \/ SubmitTopoSinglePkg
    \/ SubmitTopoTreePkg
    \/ SubmitTopoNonTreePkg
    \/ SubmitTopoNotCwpPkg
    \/ SubmitTopoDupPkg
    \/ SubmitTopoUnsortedPkg
    \/ SubmitTopoConflictPkg
    \/ SubmitTopoOverweightPkg
    \/ P1SendCF
    \/ P2InvCF
    \/ P2InvPF
    \/ P2InvConf
    \/ P1SendPF
    \/ PollP1
    \/ PollP2
    \/ ConnectBlkF

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(ReconsiderOrphan)
    /\ WF_vars(VsFireActiveTipChange)
    /\ WF_vars(VsDrainBlockConnected)
    /\ WF_vars(VsDrainBlockDisconnected)
    /\ WF_vars(VsP1InvGP)

TypeOK ==
    /\ tip \in {"base", "blkA", "blkB2", "blkB3", "blkF"}
    /\ conn \subseteq Peers
    /\ mp \subseteq MpTxs
    /\ orph \subseteq OrphPairs
    /\ pRecon \in {"none", "p1", "p2"}
    /\ reqP \in TR!AbsStates
    /\ rej \subseteq {"tc2", "orph"}
    /\ recons \in BOOLEAN
    /\ confFilt \in BOOLEAN
    /\ lastRes \in {"none", "mp_ok", "orph_added", "pkg_ok", "recons_cached",
                    "recons_work_cached", "getdata_sent", "getdata_none",
                    "ann_added", "ann_dropped", "disc_ok", "handover_lost",
                    "recons_1p1c_ok", "recons_1p1c_dropped", "blk_ok", "reorg_ok",
                    "blk_enqueued", "reorg_enqueued", "sync_tip_ok",
                    "async_conn_ok", "async_disc_ok", "conf_filt_suppressed",
                    "inv_gp_ok", "recons_missing_parent",
                    "truc_evict", "truc_rej", "rbf_ok", "rpc_ok", "rej_parents",
                    "orphan", "solo_fail", "sib_evict", "truc_reject",
                    "pkg_too_many", "pkg_too_large", "pkg_dups", "pkg_not_sorted", "pkg_conflict",
                    "adv_orphan", "disc", "topo_not_tree", "topo_not_cwp",
                    "cf_sent", "inv_sent", "pf_sent", "poll"}
    /\ VS!AbsTypeOK
    /\ VS!AbsQueueBound(2)
    /\ pendingTipSync \in BOOLEAN
    /\ obs.more \subseteq Peers
    /\ obs.ws \subseteq OrphTxs \X Peers
    /\ obs.gd \subseteq AllTxs \cup ReqTxs
    /\ obs.pkg \in {"none", "ok", "rej"}
    /\ obs.erased \in 0..1
    /\ fst.req \in [Peers \X ReqTxs -> AnnStates]
    /\ fst.rc \in BOOLEAN
    /\ fst.pk \in BOOLEAN
    /\ fst.have \in BOOLEAN

ComponentInvs ==
    /\ MP!AbsNoConflicts
    /\ ORPH!AbsReconSubset
    /\ VS!AbsTypeOK
    /\ VS!AbsQueueBound(2)

TxRequestInvs ==
    /\ TR!AbsOneInFlight
    /\ TR!AbsNoOnlyCompleted

MempoolOrphanDisjoint ==
    \A t \in OrphTxs : ~(t \in mp /\ t \in ORPH!OrphanTxSet(OrphMap(orph)))

WorksetRequiresOrphan ==
    ORPH!AbsReconSubset

MempoolParentForChild ==
    "c" \in mp => "p" \in mp

ReconsImpliesGpAvailable ==
    recons => GpAvail

ConfFilterMatchesBlkA ==
    confFilt => (tip = "blkA")

Direct1P1CRescues ==
    lastRes = "pkg_ok" => ("p" \in mp /\ "c" \in mp /\ OrphOf(orph, "c") = {})

SamePeerChildAlwaysRescued ==
    ~(GpAvail /\ <<"c", "p1">> \in orph /\ lastRes = "recons_cached" /\ "p1" \in conn /\ OrphOf(orph, "p") = {} /\ "p" \notin mp)

ReconsCachedSetsFilter ==
    lastRes = "recons_cached" => recons

GetDataFetchesReconsParent ==
    lastRes /= "getdata_none"

DisconnectHandsOverOrphan ==
    /\ lastRes /= "handover_lost"
    /\ (("p1" \notin conn /\ "p2" \in conn) => (<<"p", "p1">> \notin orph /\ <<"c", "p1">> \notin orph))

TrucMempoolConsistency ==
    /\ MP!AbsNoConflicts
    /\ ("tc1c" \in mp => "tc1" \in mp)
    /\ ~(tip = "base" /\ "tc1c" \in mp)

TrucSiblingEvictionClean ==
    /\ (lastRes = "truc_evict" => ("tc2" \in mp /\ "tc1" \notin mp))
    /\ ~(lastRes = "truc_rej" /\ "tc1c" \notin mp)

TipChangeClearsRejects ==
    lastRes = "blk_ok" => rej = {}

OrphanOrRejectExclusive ==
    ~(OrphOf(orph, "orph") # {} /\ "orph" \in rej)

FailBlockClearsOrphan ==
    tip = "blkF" => OrphOf(orph, "cf") = {}

FailPkgEvalCached ==
    obs.pkg = "rej" => fst.pk

NoAnnouncerDrop ==
    lastRes /= "ann_dropped"

NoStaleRejectParentPoison ==
    ~("tc2" \in mp /\ "orph" \in rej)

NoOrphan1P1CDrop ==
    lastRes /= "recons_1p1c_dropped"

PolicyTrucValid ==
    MP!AbsTrucOK

NoBothSiblings ==
    ~("c3" \in mp /\ "c3sib" \in mp)

ChildRequiresParent ==
    ("c3" \in mp \/ "c3sib" \in mp) => "p3" \in mp

AcceptedOrphanCleared ==
    "c3" \in mp => OrphOf(orph, "c3") = {}

DisconnectFreesOrphans ==
    "p2" \notin conn => (<<"adv1", "p2">> \notin orph /\ <<"adv2", "p2">> \notin orph)

WNoDirect1P1C == ~("p" \in mp /\ "c" \in mp /\ "p1" \in conn)
WNoReconsFilter1P1C == ~(recons /\ TR!IsRequested(ReqMap(reqP), "p1", "p"))
WNoMultiAnnHandover == ~("p1" \notin conn /\ "p2" \in conn /\ "p" \in mp /\ "c" \in mp)
WNoReorgConfReset == ~(tip = "blkB2" /\ "gp" \in mp /\ ~confFilt)
WNoTrucSiblingEvict == ~(lastRes = "truc_evict" /\ "tc2" \in mp /\ "tc1" \notin mp)
WNoTrucReorg3Chain == ~(tip = "blkB2" /\ "tp" \in mp /\ "tc1" \in mp /\ "tc1c" \in mp)
WNoTipClearsPoison == ~(tip = "blkB3" /\ "tc2" \in mp /\ OrphOf(orph, "orph") = {"p1"} /\ "orph" \notin rej)
WNo1p1cAccept == ~("p3" \in mp /\ "c3" \in mp)
WNoSibEvict == ~("c3sib" \in mp)

SyncTipReconsConsistent ==
    ~pendingTipSync => (recons => GpAvail)

ActiveTipSyncResetsFilters ==
    lastRes = "sync_tip_ok" => (~recons /\ rej = {})

DrainedConfFilterMatchesBlkA ==
    (VS!VsQueueLen(vsQueue) = 0 /\ ~pendingTipSync) => (confFilt => tip = "blkA")

ConfFiltSuppressOnlyWhileQueued ==
    lastRes = "conf_filt_suppressed" => (confFilt /\ VS!VsQueueLen(vsQueue) > 0)

VsQueueOrderValid ==
    (VS!VsQueueLen(vsQueue) = 2) => (vsQueue[1] = "BlockConnected" /\ vsQueue[2] = "BlockDisconnected")

WNoVsAsyncLag ==
    ~(tip = "blkB2" /\ ~pendingTipSync /\ ~recons /\ confFilt /\ lastRes = "conf_filt_suppressed")

WNoVsConnectLoopback ==
    ~(tip = "blkA" /\ ~pendingTipSync /\ confFilt /\ pRecon # "none" /\ lastRes = "async_conn_ok")

WNoVsSyncBeforeAsync ==
    ~(tip = "blkA" /\ ~pendingTipSync /\ VS!VsQueueLen(vsQueue) > 0 /\ ~confFilt /\ "p" \in mp /\ "c" \in mp)

TopoTreeOnly ==
    "pb_dep" \notin mp /\ "cab_dep" \notin mp

TopoChildRequiresBothParents ==
    "cab" \in mp => ("pa" \in mp /\ "pb" \in mp)

TopoTreeAccepted ==
    lastRes = "pkg_ok" => "pa" \in mp

WNoTopoTreeAccept ==
    ~("pa" \in mp /\ "pb" \in mp /\ "cab" \in mp)

WNoTopoNonTreeRej ==
    ~(lastRes = "topo_not_tree")

OrphanWorksetDrains ==
    (pRecon # "none") ~> (pRecon = "none")

VsSignalsDrain ==
    (VS!VsQueueLen(vsQueue) > 0 \/ pendingTipSync) ~> (VS!VsQueueLen(vsQueue) = 0 /\ ~pendingTipSync)

ReorgClearsConfFilter ==
    (tip = "blkB2") ~> (~confFilt)

ReorgGpAccepts ==
    (tip = "blkB2" /\ "p1" \in conn) ~> ("gp" \in mp \/ "p1" \notin conn)

====
