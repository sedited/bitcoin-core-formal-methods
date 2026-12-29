---------------------------- MODULE TxDownloadLink ----------------------------
EXTENDS TxDownload

CONSTANTS HFirst

VARIABLES lbl, obs

Cnt(e, p) == <<Cardinality({h \in Hashes : St(e, p, h) # "-"}),
               Cardinality({h \in Hashes : St(e, p, h) = "REQ"}),
               Cardinality({h \in Hashes : St(e, p, h) = "CAND"})>>
WsSeq(ao, w, p) == SelectSeq(ao[p], LAMBDA y : <<y, p>> \in w)
KidSeq(ao, w, x, p) == IF x \in Txs THEN ChildrenOf([aord |-> ao, workset |-> w], x, p) ELSE <<>>
ObsOf(t, m, o, ao, w, e, rj, rc, cb) == [t |-> t, mp |-> m, orph |-> {<<x, o[x]>> : x \in {y \in Txs : o[y] # {}}},
                                         ws |-> <<WsSeq(ao, w, "H"), WsSeq(ao, w, "A")>>,
                                         cnt |-> <<Cnt(e, "H"), Cnt(e, "A")>>,
                                         kids |-> <<KidSeq(ao, w, "P", "H"), KidSeq(ao, w, "P", "A"), KidSeq(ao, w, "Q", "H"), KidSeq(ao, w, "Q", "A")>>,
                                         rj |-> rj, rc |-> rc, cf |-> cb]

HVal(h) == IF HSent(h) = {} THEN <<>> ELSE Receive(State, "H", HSends(h)).val
AnnRet(p, h) ==
    IF Mut = "ann_ret_false" THEN FALSE
    ELSE (\E x \in Txs : orphans[x] # {} /\ Wtxid(x) = h) \/ AlreadyHave(h, AnnWtxid(p, h), TRUE)

RankOf == [h \in Hashes |-> IF h \in HFirst THEN [p \in Peers |-> IF p = "H" THEN 2 ELSE 1]
                            ELSE [p \in Peers |-> IF p = "H" THEN 1 ELSE 2]]

LinkInit ==
    /\ Init
    /\ rank = RankOf
    /\ lbl = <<"init">>
    /\ obs = ObsOf(now, mempool, orphans, aord, workset, ann, rejects, reconsiderable, confBloom)

StepBase ==
    \/ \E p \in Peers, h \in Hashes : Announce(p, h) /\ lbl' = <<"ann", p, h, AnnRet(p, h), AnnWtxid(p, h)>>
    \/ \E p \in Peers : GetReq(p) /\ lbl' = <<"getreq", p, {h \in Hashes : St(ann', p, h) = "REQ" /\ St(ann, p, h) # "REQ"}>>
    \/ \E h \in Hashes : HAnswer(h) /\ lbl' = <<"hans", h, HSends(h), HVal(h)>>
    \/ \E p \in Peers, h \in Hashes : NotFound(p, h) /\ lbl' = IF p = "A" THEN <<"anf", h>> ELSE <<"hnf", h>>
    \/ \E x \in Txs : ASend(x) /\ lbl' = <<"asend", x, Receive(State, "A", x).val>>
    \/ \E p \in Peers : Reconsider(p) /\ lbl' = <<"recon", p, NextWork(p), Reconsidered(p).val>>
    \/ \E p \in Peers : Disconnect(p) /\ lbl' = IF p = "A" THEN <<"disc">> ELSE <<"disc", p>>
    \/ Tick /\ lbl' = <<"tick">>
    \/ \E x \in Txs : Block(x) /\ lbl' = <<"block", x, BlockSeq(x)>>
    \/ TipChange /\ lbl' = <<"tip">>
    \/ \E xs \in LocalChoices : LocalSubmit(xs) /\ lbl' = <<"local", xs>>

Step ==
    \/ StepBase
    \/ \E h \in Hashes : BloomFPReject(h) /\ lbl' = <<"fprej", h>>
    \/ \E h \in Hashes \cup Pairs : BloomFPRecon(h) /\ lbl' = <<"fprec", h>>
    \/ \E h \in Hashes : BloomFPConf(h) /\ lbl' = <<"fpconf", h>>

StepReconFP ==
    \/ StepBase
    \/ \E h \in Hashes \cup Pairs : BloomFPRecon(h) /\ lbl' = <<"fprec", h>>

LinkNext ==
    /\ Step
    /\ obs' = ObsOf(now', mempool', orphans', aord', workset', ann', rejects', reconsiderable', confBloom')

LinkReconFPNext ==
    /\ StepReconFP
    /\ obs' = ObsOf(now', mempool', orphans', aord', workset', ann', rejects', reconsiderable', confBloom')

WLostMark == ~("A" \notin conn /\ workset = {} /\ ParentIds(Target) \subseteq IdsOf(mempool) /\ orphans[Target] # {})
WReconAccepted == ~(lbl[1] = "recon" /\ Target \in mempool)
WRejectThenAnn == ~(lbl[1] = "ann" /\ lbl[2] = "H" /\ lbl[3] = "tT" /\ "wTm" \in rejects)
WNotFoundShared == ~(lbl[1] = "anf" /\ St(ann, "H", lbl[2]) # "-")
WHDisconnected == ~(lbl = <<"disc", "H">> /\ <<"H", "wC">> \in sent /\ orphans["C"] # {} /\ St(ann, "A", "tP") # "-")
WUnsolicitedNF == ~(lbl = <<"hnf", "tP">> /\ St(ann, "A", "tP") # "-")
WOrphNoWtxidDelay == ~(lbl[1] = "getreq" /\ lbl[2] = "H" /\ "tP" \in lbl[3] /\ orphans["C"] # {} /\ <<"H", "tP">> \notin sent /\ "A" \notin conn /\ now = 2)

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, lbl, obs>>
LinkReconFPSpec == LinkInit /\ [][LinkReconFPNext]_<<vars, lbl, obs>>

=============================================================================
