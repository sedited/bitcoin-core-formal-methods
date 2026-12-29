------------------------------ MODULE TxDownload ------------------------------
EXTENDS Naturals, FiniteSets, Sequences, TLC

CONSTANTS Scenario, HWtxidRelay, PrefH, PrefA, MaxT, Interval, Slots, AdvBudget, AdvUnbounded,
          WtxidOrphanQueryOn, NoWitnessTxidRejectOn, KeepCompletedOn,
          MarkKeptOn, LateAnnouncerOn, EvictOn, EvictMovesOn, ReqExclusiveOn, ValidityOn,
          MaxBlocks, BlockMarkOn, BloomEvictOn, MaxBloomFP, HDiscOn, UnsolicitedNFOn, LocalOn, MaxPeerAnn, Mut

Peers == {"H", "A"}

Txs == CASE Scenario = "malleate" -> {"T", "Tm"}
         [] Scenario = "stripped" -> {"T", "Ts"}
         [] Scenario = "stripped_cpfp" -> {"P", "Ps", "C"}
         [] Scenario = "orphan" -> {"P", "C", "Cm"}
         [] Scenario = "cpfp" -> {"P", "C"}
         [] Scenario \in {"parents", "parents_low"} -> {"P", "Q", "C"}
         [] Scenario = "siblings" -> {"P", "C", "D"}
         [] Scenario = "twins" -> {"P", "Pm", "C", "Cm", "D"}
Txid(x) == CASE x = "T" -> "tT" [] x = "Tm" -> "tT" [] x = "Ts" -> "tT" [] x = "P" -> "tP" [] x = "Pm" -> "tP" [] x = "Ps" -> "tP" [] x = "Q" -> "tQ"
             [] x = "C" -> "tC" [] x = "Cm" -> "tC" [] x = "D" -> "tD"
Wtxid(x) == CASE x = "T" -> "wT" [] x = "Tm" -> "wTm" [] x = "Ts" -> "tT" [] x = "P" -> "wP" [] x = "Pm" -> "wPm" [] x = "Ps" -> "tP" [] x = "Q" -> "wQ"
              [] x = "C" -> "wC" [] x = "Cm" -> "wCm" [] x = "D" -> "wD"
TwoParents == Scenario \in {"parents", "parents_low"}
ParentSeq(x) == CASE x \in {"C", "Cm"} /\ TwoParents -> <<"P", "Q">>
                  [] x \in {"C", "Cm", "D"} /\ ~TwoParents -> <<"P">>
                  [] OTHER -> <<>>
ParentIds(x) == {Txid(ParentSeq(x)[i]) : i \in 1..Len(ParentSeq(x))}
Stripped(x) == x \in {"Ts", "Ps"}
Invalid(x) == x \in {"Tm", "Cm", "Pm", "Ts", "Ps"}
LowFee(x) == \/ x \in {"P", "Pm", "Ps"} /\ Scenario \in {"cpfp", "stripped_cpfp", "parents_low", "siblings", "twins"}
             \/ x = "D" /\ Scenario = "siblings"
Has(p) == CASE p = "H" -> (CASE Scenario \in {"malleate", "stripped"} -> {"T"} [] TwoParents -> {"P", "Q", "C"} [] OTHER -> {"P", "C"})
            [] p = "A" -> (CASE Scenario = "malleate" -> {"Tm"} [] Scenario = "stripped" -> {"Ts"} [] Scenario = "stripped_cpfp" -> {"Ps", "C"} [] Scenario = "orphan" -> {"C", "Cm"}
                             [] TwoParents -> {"P", "C"} [] Scenario = "siblings" -> {"P", "C", "D"}
                             [] Scenario = "twins" -> {"Pm", "C", "Cm", "D"} [] OTHER -> {"C"})
Target == CASE Scenario \in {"malleate", "stripped"} -> "T" [] OTHER -> "C"
Hashes == {Txid(x) : x \in Txs} \cup {Wtxid(x) : x \in Txs}
IsWtxid(h) == \E x \in Txs : ~Stripped(x) /\ Wtxid(x) = h
Pair(x, c) == CASE x = "P" /\ c = "C" -> "pP_C" [] x = "P" /\ c = "Cm" -> "pP_Cm" [] x = "P" /\ c = "D" -> "pP_D"
                [] x = "Pm" /\ c = "C" -> "pPm_C" [] x = "Pm" /\ c = "Cm" -> "pPm_Cm" [] x = "Pm" /\ c = "D" -> "pPm_D"
                [] x = "Ps" /\ c = "C" -> "pPs_C"
                [] OTHER -> "pQ_C"
PairSet == {q \in Txs \X Txs : Txid(q[1]) \in ParentIds(q[2])}
Pairs == {Pair(q[1], q[2]) : q \in PairSet}
Announces(p) == IF p = "H" THEN (IF HWtxidRelay THEN {Wtxid(x) : x \in Has("H")} ELSE {Txid(x) : x \in Has("H")})
                ELSE IF Scenario = "stripped_cpfp" THEN {"tP", "wC"}
                ELSE {h \in Hashes : IsWtxid(h)}
AnnWtxid(p, h) == IF p = "A" THEN TRUE ELSE IsWtxid(h)
Owed == IF ~TwoParents THEN Announces("H") ELSE IF HWtxidRelay THEN {Wtxid(Target)} ELSE {Txid(Target)}
Pref(p) == IF p = "H" THEN PrefH ELSE PrefA

VARIABLES
    now, rank,
    ann,
    conn,
    sent,
    budget,
    inflight,
    mempool,
    rejects, reconsiderable,
    orphans, aord,
    workset,
    confirmed, confBloom, nblk, ntip, hist, fp, slowH

vars == <<now, rank, ann, conn, sent, budget, inflight, mempool, rejects, reconsiderable, orphans, aord, workset,
          confirmed, confBloom, nblk, ntip, hist, fp, slowH>>
aux == <<confirmed, confBloom, nblk, ntip, hist, fp, slowH>>

Keys == Peers \X Hashes
Perms == {f \in [Peers -> 1..2] : f["H"] # f["A"]}
Ann0 == [st |-> "-", t |-> 0, pref |-> FALSE, wtxid |-> FALSE]
TMax == MaxT + Slots

AbsAnn == [k \in Keys |->
    CASE ann[k].st = "-" -> "-"
      [] ann[k].st = "CAND" -> "CAND"
      [] ann[k].st = "REQ" -> "REQ"
      [] OTHER -> "COMP"]

TR == INSTANCE TxRequest_If WITH
    ReqPeers <- Peers,
    ReqHashes <- Hashes,
    MaxPeerAnn <- MaxPeerAnn,
    MaxPeerInFlight <- 100,
    absSt <- AbsAnn

St(e, p, h) == TR!St(e, p, h)
InSt(e, h, S) == TR!InSt(e, h, S)
DelAll(e, h) == TR!DelAll(e, h, Ann0)

Complete(e, p, h) == TR!Complete(e, p, h, KeepCompletedOn, Ann0)
Forget(e, h) == TR!DelAll(e, h, Ann0)
ForgetOfType(e, h, w) ==
    IF Mut = "forget_all_types" THEN Forget(e, h)
    ELSE LET ps == {p \in Peers : St(e, p, h) # "-" /\ e[<<p, h>>].wtxid = w}
         IN IF ps = {} THEN e
            ELSE IF InSt(e, h, {"CAND", "REQ"}) \ ps = {} THEN DelAll(e, h)
            ELSE [k \in Keys |-> IF k[2] = h /\ k[1] \in ps THEN Ann0 ELSE e[k]]

ORPH == INSTANCE Orphanage_If WITH
    OrphPeers <- Peers,
    OrphTxs <- Txs,
    MaxLatScore <- 3000,
    MaxMemPerPeer <- 404000,
    absOrph <- orphans,
    absRecon <- [x \in Txs |-> {w[2] : w \in {z \in workset : z[1] = x}}]

OrphanWtxids == {Wtxid(x) : x \in ORPH!OrphanTxSet(orphans)}
OrphanTxids == {Txid(x) : x \in ORPH!OrphanTxSet(orphans)}
InMempool(h, w) == \E x \in mempool : (w /\ Wtxid(x) = h) \/ (~w /\ Txid(x) = h)

AlreadyHave(h, w, include_recon) ==
    \/ h \in OrphanWtxids
    \/ ~WtxidOrphanQueryOn /\ h \in OrphanTxids
    \/ include_recon /\ h \in reconsiderable
    \/ h \in confBloom
    \/ h \in rejects
    \/ InMempool(h, w)

NumWtxidPeers == (IF "A" \in conn THEN 1 ELSE 0) + (IF "H" \in conn /\ HWtxidRelay THEN 1 ELSE 0)
Delay(p, w) == (IF Pref(p) THEN 0 ELSE 1) + (IF ~w /\ NumWtxidPeers > 0 THEN 1 ELSE 0)

Clamp(v) == IF v > TMax THEN TMax ELSE v
Span(k) == (k \div Slots) * Interval + (k % Slots)
Due(d) ==
    LET u == Span(now) + d
        o == u % Interval
    IN Clamp(IF o < Slots THEN (u \div Interval) * Slots + o ELSE (u \div Interval + 1) * Slots)
ReqTime(p, w) == Due(Delay(p, w))
Inv(e, p, h, w) ==
    IF St(e, p, h) # "-" THEN e
    ELSE LET b == TR!AnnounceEntry([k \in Keys |-> [st |-> e[k].st, t |-> e[k].t, pref |-> e[k].pref]], p, h, ReqTime(p, w), Pref(p))[<<p, h>>]
         IN [e EXCEPT ![<<p, h>>] = [st |-> b.st, t |-> b.t, pref |-> b.pref, wtxid |-> w]]

Init ==
    /\ now = 0
    /\ rank \in [Hashes -> Perms]
    /\ ann = [k \in Keys |-> Ann0]
    /\ conn = Peers
    /\ sent = {}
    /\ budget = AdvBudget
    /\ inflight = {}
    /\ mempool = {}
    /\ rejects = {} /\ reconsiderable = {}
    /\ orphans = [x \in Txs |-> {}]
    /\ aord = [p \in Peers |-> <<>>]
    /\ workset = {}
    /\ confirmed = {} /\ confBloom = {} /\ nblk = 0 /\ ntip = 0 /\ hist = {} /\ fp = {} /\ slowH = FALSE

IdsOf(S) == {Txid(y) : y \in S}
InPool(st, x) == Txid(x) \in IdsOf(st.mempool)
SpentIds(x) == IF Mut = "first_parent" THEN ParentIds(x) \ {"tQ"} ELSE ParentIds(x)
Judge(pool, x) ==
    IF Txid(x) \in IdsOf(pool \cup confirmed) THEN "conflict"
    ELSE IF ~(SpentIds(x) \subseteq IdsOf(pool \cup confirmed)) THEN "missing"
    ELSE IF LowFee(x) THEN "recon"
    ELSE IF ValidityOn /\ Stripped(x) THEN "stripped"
    ELSE IF ValidityOn /\ Invalid(x) THEN "invalid"
    ELSE "accept"
Verdict(x) == Judge(mempool, x)

JudgeTogether(pool, x, c) ==
    IF ~(SpentIds(c) \subseteq IdsOf(pool \cup confirmed \cup {x})) THEN [ok |-> FALSE, x |-> "recon", c |-> "missing"]
    ELSE IF LowFee(c) THEN [ok |-> FALSE, x |-> "recon", c |-> "recon"]
    ELSE IF ValidityOn /\ Stripped(x) THEN [ok |-> FALSE, x |-> "stripped", c |-> "missing"]
    ELSE IF ValidityOn /\ Invalid(x) THEN [ok |-> FALSE, x |-> "invalid", c |-> "missing"]
    ELSE IF ValidityOn /\ Invalid(c) THEN [ok |-> FALSE, x |-> "recon", c |-> "invalid"]
    ELSE [ok |-> TRUE, x |-> "accept", c |-> "accept"]
JudgePair(st, x, c) ==
    LET rx == IF InPool(st, x) THEN "known" ELSE Judge(st.mempool, x)
        rc == Judge(IF rx = "accept" THEN st.mempool \cup {x} ELSE st.mempool, c)
    IN IF rx = "recon" /\ rc = "missing" THEN JudgeTogether(st.mempool, x, c)
       ELSE [ok |-> rx \in {"known", "accept"} /\ rc = "accept", x |-> rx, c |-> rc]

PeerId(p) == IF p = "H" THEN 0 ELSE 1
MinPeer(S) == CHOOSE q \in S : \A r \in S : PeerId(q) <= PeerId(r)
OAdd(st, x, p) ==
    IF p \in st.orphans[x] THEN st
    ELSE [st EXCEPT !.orphans = ORPH!AddOrphAnnouncer(@, x, p), !.aord[p] = Append(@, x)]
OEraseTx(st, x) ==
    [st EXCEPT !.orphans = ORPH!EraseOrphTx(@, x),
               !.aord = [p \in Peers |-> SelectSeq(@[p], LAMBDA y : y # x)],
               !.workset = {w \in @ : w[1] # x},
               !.pend = @ \ {x}]
Handoff(st, x, p, keep) ==
    IF <<x, p>> \notin st.workset THEN st.workset
    ELSE LET rest == st.orphans[x] \ {p} IN
         (st.workset \ {<<x, p>>}) \cup (IF keep /\ rest # {} THEN {<<x, MinPeer(rest)>>} ELSE {})
OEraseAnn(st, x, p, keep) ==
    [st EXCEPT !.workset = Handoff(st, x, p, keep),
               !.orphans = [@ EXCEPT ![x] = @ \ {p}],
               !.aord[p] = SelectSeq(@, LAMBDA y : y # x)]
RECURSIVE OErasePeerAll(_, _, _, _)
OErasePeerAll(st, xs, p, keep) ==
    IF xs = {} THEN st
    ELSE LET x == CHOOSE x \in xs : TRUE IN OErasePeerAll(OEraseAnn(st, x, p, keep), xs \ {x}, p, keep)
OErasePeer(st, p, keep) == OErasePeerAll(st, {x \in Txs : p \in st.orphans[x]}, p, keep)
RECURSIVE OEraseAll(_, _)
OEraseAll(st, xs) == IF xs = {} THEN st ELSE LET x == CHOOSE x \in xs : TRUE IN OEraseAll(OEraseTx(st, x), xs \ {x})
Marked(st, y) == (\E w \in st.workset : w[1] = y) \/ y \in st.pend
Kids(st, x) == {y \in Txs : Txid(x) \in ParentIds(y) /\ st.orphans[y] # {} /\ ~Marked(st, y)}
Val(st, e) == [st EXCEPT !.val = Append(@, e)]

AfterAccept(st, x) ==
    OEraseTx([st EXCEPT !.ann = Forget(Forget(st.ann, Txid(x)), Wtxid(x)),
                        !.mempool = st.mempool \cup {x},
                        !.pend = @ \cup Kids(st, x)], x)

AlreadyHaveSt(st, h, w, include_recon) ==
    \/ h \in {Wtxid(y) : y \in ORPH!OrphanTxSet(st.orphans)}
    \/ ~WtxidOrphanQueryOn /\ h \in {Txid(y) : y \in ORPH!OrphanTxSet(st.orphans)}
    \/ include_recon /\ h \in st.reconsiderable
    \/ h \in confBloom
    \/ h \in st.rejects
    \/ \E y \in st.mempool : (w /\ Wtxid(y) = h) \/ (~w /\ Txid(y) = h)
AlreadyHaveWtxidSt(st, h) ==
    \/ h \in {Wtxid(y) : y \in ORPH!OrphanTxSet(st.orphans)}
    \/ ~WtxidOrphanQueryOn /\ h \in {Txid(y) : y \in ORPH!OrphanTxSet(st.orphans)}
    \/ h \in confBloom
    \/ h \in st.rejects
    \/ \E y \in st.mempool : Wtxid(y) = h
InvSt(st, p, h) == Inv(st.ann, p, h, FALSE)

RECURSIVE InvAll(_, _, _)
InvAll(st, p, hs) ==
    IF hs = {} THEN st
    ELSE LET h == CHOOSE h \in hs : TRUE IN InvAll([st EXCEPT !.ann = InvSt(st, p, h)], p, hs \ {h})
MissingParents(st, x) == {h \in ParentIds(x) : ~AlreadyHaveSt(st, h, FALSE, FALSE)}
AnnCount(e, p) == Cardinality({h \in Hashes : St(e, p, h) # "-"})
ResolveCost(hs) == IF Mut = "cost_one" /\ hs # {} THEN 1 ELSE Cardinality(hs)

ResolveFrom(st, x, c) ==
    LET par == MissingParents(st, x) IN
    IF c \notin st.conn \/ c \in st.orphans[x] \/ AnnCount(st.ann, c) + ResolveCost(par) > MaxPeerAnn THEN [ok |-> FALSE, st |-> st]
    ELSE [ok |-> TRUE, st |-> OAdd(InvAll(st, c, par), x, c)]

RECURSIVE ResolveAll(_, _, _)
ResolveAll(st, x, cs) == IF cs = {} THEN st ELSE LET c == CHOOSE c \in cs : TRUE IN ResolveAll(ResolveFrom(st, x, c).st, x, cs \ {c})

ParentsRejected(st, x) ==
    \/ ParentIds(x) \cap st.rejects # {}
    \/ Cardinality((ParentIds(x) \cap st.reconsiderable) \ IdsOf(st.mempool)) > 1

Orphaned(st, x, p) ==
    IF Wtxid(x) \in st.rejects THEN st
    ELSE IF ParentsRejected(st, x) THEN
        [st EXCEPT !.rejects = @ \cup {Txid(x), Wtxid(x)}, !.ann = Forget(Forget(st.ann, Txid(x)), Wtxid(x))]
    ELSE LET cands == {p} \cup InSt(st.ann, Txid(x), {"CAND", "REQ"}) \cup InSt(st.ann, Wtxid(x), {"CAND", "REQ"})
             st2 == ResolveAll(st, x, cands)
         IN [st2 EXCEPT !.ann = Forget(Forget(st2.ann, Txid(x)), Wtxid(x))]

Rejected(st, x, v) ==
    LET st1 == IF v = "recon" THEN [st EXCEPT !.reconsiderable = @ \cup {Wtxid(x)}]
               ELSE [st EXCEPT !.rejects = @ \cup ({Wtxid(x)} \cup IF NoWitnessTxidRejectOn THEN {} ELSE {Txid(x)})]
        st2 == [st1 EXCEPT !.ann = LET a == ForgetOfType(st1.ann, Wtxid(x), TRUE) IN IF NoWitnessTxidRejectOn THEN a ELSE Forget(a, Txid(x))]
    IN OEraseTx(st2, x)

Conflicted(st, x) == OEraseTx([st EXCEPT !.ann = ForgetOfType(st.ann, Wtxid(x), TRUE)], x)

Settled(st, x, v) ==
    CASE v = "accept" -> AfterAccept(st, x)
      [] v = "conflict" -> Conflicted(st, x)
      [] v = "stripped" -> OEraseTx(st, x)
      [] v = "invalid" -> Rejected(st, x, "invalid")
      [] OTHER -> st

TryPair(st, x, c) ==
    LET j == JudgePair(st, x, c)
        s1 == Val(st, <<"pkg", x, c, IF j.ok THEN "ok" ELSE "fail", j.x, j.c>>)
        s2 == IF j.ok THEN s1 ELSE [s1 EXCEPT !.reconsiderable = @ \cup {Pair(x, c)}]
    IN Settled(Settled(s2, c, j.c), x, j.x)

ChildrenOldestFirst(st, x, p) == SelectSeq(st.aord[p], LAMBDA y : Txid(x) \in ParentIds(y))
IdleThenMarked(ks, w, p) == SelectSeq(ks, LAMBDA y : <<y, p>> \notin w) \o SelectSeq(ks, LAMBDA y : <<y, p>> \in w)
ChildrenOf(st, x, p) == IdleThenMarked(ChildrenOldestFirst(st, x, p), st.workset, p)

RECURSIVE FindPair(_, _, _, _)
FindPair(st, x, ks, i) ==
    IF i = 0 THEN st
    ELSE IF InPool(st, ks[i]) THEN FindPair(OEraseTx(st, ks[i]), x, ks, i - 1)
    ELSE IF Pair(x, ks[i]) \in st.reconsiderable \/ Txid(ks[i]) \in st.rejects THEN FindPair(st, x, ks, i - 1)
    ELSE TryPair(st, x, ks[i])
Package(st, x, p) == LET ks == ChildrenOf(st, x, p) IN FindPair(st, x, ks, Len(ks))

Validated(st, x, p, v) ==
    LET ex == IF v = "accept" THEN "0"
              ELSE IF v = "stripped" THEN (IF Mut = "extra_compact_on" THEN "1" ELSE "0")
              ELSE "1"
        st1 == Val(st, <<"tx", x, v, ex>>)
    IN CASE v = "accept" -> AfterAccept(st1, x)
         [] v = "missing" -> Orphaned(st1, x, p)
         [] v = "recon" -> Package(Rejected(st1, x, "recon"), x, p)
         [] v = "conflict" -> Conflicted(st1, x)
         [] v = "stripped" -> OEraseTx(st1, x)
         [] OTHER -> Rejected(st1, x, "invalid")

Receive(st, p, x) ==
    LET st0 == [st EXCEPT !.ann = Complete(Complete(st.ann, p, Txid(x)), p, Wtxid(x)),
                          !.inflight = @ \ {<<p, Txid(x)>>, <<p, Wtxid(x)>>}]
    IN IF AlreadyHaveWtxidSt(st0, Wtxid(x)) THEN st0
       ELSE IF Wtxid(x) \in st0.reconsiderable THEN Package(st0, x, p)
       ELSE Validated(st0, x, p, Verdict(x))

State == [ann |-> ann, inflight |-> inflight, mempool |-> mempool, rejects |-> rejects,
          reconsiderable |-> reconsiderable, orphans |-> orphans, aord |-> aord, workset |-> workset,
          pend |-> {}, val |-> <<>>, conn |-> conn]
Picks(st) == {f \in [st.pend -> Peers] : \A y \in st.pend : f[y] \in st.orphans[y]}
SetState(st) ==
    /\ ann' = st.ann /\ inflight' = st.inflight /\ mempool' = st.mempool /\ rejects' = st.rejects
    /\ reconsiderable' = st.reconsiderable /\ orphans' = st.orphans /\ aord' = st.aord
    /\ \E f \in Picks(st) : workset' = st.workset \cup {<<y, f[y]>> : y \in st.pend}

Announce(p, h) ==
    /\ p \in conn /\ h \in Announces(p)
    /\ IF p = "H" THEN <<p, h>> \notin sent ELSE (AdvUnbounded \/ budget > 0)
    /\ LET st == State
           w == AnnWtxid(p, h)
           orph == {x \in Txs : orphans[x] # {} /\ Wtxid(x) = h}
       IN IF orph # {} THEN
              LET x == CHOOSE x \in orph : TRUE
              IN IF MissingParents(st, x) = {} THEN SetState(IF LateAnnouncerOn THEN OAdd(st, x, p) ELSE st) ELSE SetState(ResolveFrom(st, x, p).st)
          ELSE IF AlreadyHave(h, w, TRUE) \/ AnnCount(ann, p) >= MaxPeerAnn THEN SetState(st)
          ELSE SetState([st EXCEPT !.ann = Inv(ann, p, h, w)])
    /\ sent' = IF p = "H" THEN sent \cup {<<p, h>>} ELSE sent
    /\ budget' = IF p = "A" /\ ~AdvUnbounded THEN budget - 1 ELSE budget
    /\ UNCHANGED <<now, rank, conn>> /\ UNCHANGED aux

RECURSIVE ExpireAll(_, _)
ExpireAll(e, ks) == IF ks = {} THEN e ELSE LET k == CHOOSE k \in ks : TRUE IN
                    ExpireAll(IF St(e, k[1], k[2]) = "REQ" /\ e[k].t <= now THEN Complete(e, k[1], k[2]) ELSE e, ks \ {k})
Requestable(e, p, h) == TR!RequestableEntry(e, rank, now, p, h, ReqExclusiveOn)
GetReq(p) ==
    /\ p \in conn
    /\ LET e == ExpireAll(ann, Keys)
           req == {h \in Hashes : Requestable(e, p, h)}
           ask == {h \in req : ~AlreadyHave(h, e[<<p, h>>].wtxid, FALSE)}
           drop == req \ ask
           e2 == [k \in Keys |-> IF k[1] = p /\ k[2] \in ask THEN [e[k] EXCEPT !.st = "REQ", !.t = Due(Interval)]
                                  ELSE IF k[2] \in drop THEN Ann0 ELSE e[k]]
       IN /\ ann' = e2
          /\ inflight' = inflight \cup {<<p, h>> : h \in ask}
          /\ slowH' = (slowH \/ \E k \in inflight : k[1] = "H" /\ St(ann, "H", k[2]) = "REQ" /\ ann[k].t <= now)
    /\ UNCHANGED <<now, rank, conn, sent, budget, mempool, rejects, reconsiderable, orphans, aord, workset, confirmed, confBloom, nblk, ntip, hist, fp>>

HSent(h) == {x \in Has("H") : Txid(x) = h \/ Wtxid(x) = h}
HSends(h) == IF HSent(h) = {} THEN "" ELSE CHOOSE x \in HSent(h) : TRUE
HAnswer(h) ==
    /\ <<"H", h>> \in inflight
    /\ IF HSent(h) = {} THEN /\ ann' = Complete(ann, "H", h) /\ inflight' = inflight \ {<<"H", h>>}
                             /\ UNCHANGED <<mempool, rejects, reconsiderable, orphans, aord, workset>>
       ELSE SetState(Receive(State, "H", HSends(h)))
    /\ UNCHANGED <<now, rank, conn, sent, budget>> /\ UNCHANGED aux

NotFound(p, h) ==
    /\ p \in conn
    /\ (p = "A" /\ <<p, h>> \in inflight) \/ (UnsolicitedNFOn /\ St(ann, p, h) \in {"CAND", "REQ"})
    /\ ann' = Complete(ann, p, h) /\ inflight' = inflight \ {<<p, h>>}
    /\ UNCHANGED <<now, rank, conn, sent, budget, mempool, rejects, reconsiderable, orphans, aord, workset, confirmed, confBloom, nblk, ntip, hist, fp, slowH>>
ASend(x) ==
    /\ "A" \in conn /\ x \in Has("A")
    /\ (\E h \in Hashes : <<"A", h>> \in inflight) \/ budget > 0
    /\ SetState(Receive(State, "A", x))
    /\ budget' = IF \E h \in Hashes : <<"A", h>> \in inflight THEN budget ELSE budget - 1
    /\ UNCHANGED <<now, rank, conn, sent>> /\ UNCHANGED aux

RECURSIVE DiscFold(_, _, _)
DiscFold(e, p, hs) == IF hs = {} THEN e ELSE LET h == CHOOSE h \in hs : TRUE IN
                      DiscFold(LET e2 == Complete(e, p, h) IN IF St(e2, p, h) # "-" THEN [e2 EXCEPT ![<<p, h>>] = Ann0] ELSE e2, p, hs \ {h})
Disconnect(p) ==
    /\ p \in conn /\ (p = "A" \/ HDiscOn)
    /\ conn' = conn \ {p}
    /\ ann' = DiscFold(ann, p, Hashes)
    /\ LET st == OErasePeer(State, p, MarkKeptOn) IN
       /\ orphans' = st.orphans /\ aord' = st.aord /\ workset' = st.workset
    /\ inflight' = {k \in inflight : k[1] # p}
    /\ UNCHANGED <<now, rank, sent, budget, mempool, rejects, reconsiderable, confirmed, confBloom, nblk, ntip, hist, fp, slowH>>

EvictA(x) ==
    /\ EvictOn /\ "A" \in orphans[x]
    /\ LET st == OEraseAnn(State, x, "A", EvictMovesOn) IN
       /\ orphans' = st.orphans /\ aord' = st.aord /\ workset' = st.workset
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, rejects, reconsiderable, confirmed, confBloom, nblk, ntip, hist, fp, slowH>>

WorkOf(p) == SelectSeq(aord[p], LAMBDA y : <<y, p>> \in workset)
NextWork(p) == Head(WorkOf(p))
Reconsidered(p) ==
    LET x == NextWork(p)
        st == Val([State EXCEPT !.workset = @ \ {<<x, p>>}], <<"tx", x, Verdict(x), "0">>)
    IN CASE Verdict(x) = "accept" -> AfterAccept(st, x)
         [] Verdict(x) = "missing" -> st
         [] Verdict(x) = "recon" -> Rejected(st, x, "recon")
         [] Verdict(x) = "conflict" -> Conflicted(st, x)
         [] Verdict(x) = "stripped" -> OEraseTx(st, x)
         [] OTHER -> Rejected(st, x, "invalid")
Reconsider(p) ==
    /\ WorkOf(p) # <<>>
    /\ SetState(Reconsidered(p))
    /\ UNCHANGED <<now, rank, conn, sent, budget>> /\ UNCHANGED aux

BlockSeq(x) == Append(SelectSeq(ParentSeq(x), LAMBDA y : y \notin confirmed), x)
BlockTxs(x) == {BlockSeq(x)[i] : i \in 1..Len(BlockSeq(x))}
Block(x) ==
    /\ nblk < MaxBlocks
    /\ x \notin confirmed /\ \A y \in BlockTxs(x) : ~Invalid(y) /\ ~\E z \in confirmed : Txid(z) = Txid(y)
    /\ LET S == BlockTxs(x)
           ids == {Txid(y) : y \in S}
           gone == {y \in Txs : Txid(y) \in ids /\ orphans[y] # {}}
           st1 == OEraseAll(State, gone)
           kids == IF BlockMarkOn THEN UNION {Kids(st1, y) : y \in S} ELSE {}
       IN /\ SetState([st1 EXCEPT !.pend = kids,
                                  !.mempool = {y \in mempool : Txid(y) \notin ids},
                                  !.ann = [k \in Keys |-> IF k[2] \in ids \cup {Wtxid(y) : y \in S} THEN Ann0 ELSE ann[k]]])
          /\ confirmed' = confirmed \cup S
          /\ confBloom' = confBloom \cup ids \cup {Wtxid(y) : y \in S}
          /\ hist' = hist \cup gone
    /\ nblk' = nblk + 1
    /\ UNCHANGED <<now, rank, conn, sent, budget, ntip, fp, slowH>>

LocalSubmit(xs) ==
    /\ LocalOn
    /\ IF Len(xs) = 1 THEN Verdict(xs[1]) = "accept" ELSE ~InPool(State, xs[1]) /\ JudgePair(State, xs[1], xs[2]).ok
    /\ SetState([State EXCEPT !.mempool = @ \cup {xs[i] : i \in 1..Len(xs)}])
    /\ UNCHANGED <<now, rank, conn, sent, budget>> /\ UNCHANGED aux
LocalChoices == {<<x>> : x \in Txs} \cup PairSet

TipChange ==
    /\ ntip < MaxBlocks
    /\ rejects' = {} /\ reconsiderable' = {}
    /\ hist' = hist \cup rejects \cup reconsiderable
    /\ ntip' = ntip + 1
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, orphans, aord, workset, confirmed, confBloom, nblk, fp, slowH>>

BloomEvictReject(h) ==
    /\ BloomEvictOn /\ h \in rejects
    /\ rejects' = rejects \ {h}
    /\ hist' = hist \cup {h}
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, reconsiderable, orphans, aord, workset, confirmed, confBloom, nblk, ntip, fp, slowH>>

BloomEvictRecon(h) ==
    /\ BloomEvictOn /\ h \in reconsiderable
    /\ reconsiderable' = reconsiderable \ {h}
    /\ hist' = hist \cup {h}
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, rejects, orphans, aord, workset, confirmed, confBloom, nblk, ntip, fp, slowH>>

BloomEvictConf(h) ==
    /\ BloomEvictOn /\ h \in confBloom
    /\ confBloom' = confBloom \ {h}
    /\ hist' = hist \cup {h}
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, rejects, reconsiderable, orphans, aord, workset, confirmed, nblk, ntip, fp, slowH>>

BloomFPReject(h) ==
    /\ Cardinality(fp) < MaxBloomFP /\ h \notin fp /\ h \notin rejects
    /\ rejects' = rejects \cup {h}
    /\ fp' = fp \cup {h}
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, reconsiderable, orphans, aord, workset, confirmed, confBloom, nblk, ntip, hist, slowH>>

BloomFPRecon(h) ==
    /\ Cardinality(fp) < MaxBloomFP /\ h \notin fp /\ h \notin reconsiderable
    /\ reconsiderable' = reconsiderable \cup {h}
    /\ fp' = fp \cup {h}
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, rejects, orphans, aord, workset, confirmed, confBloom, nblk, ntip, hist, slowH>>

BloomFPConf(h) ==
    /\ Cardinality(fp) < MaxBloomFP /\ h \notin fp /\ h \notin confBloom
    /\ confBloom' = confBloom \cup {h}
    /\ fp' = fp \cup {h}
    /\ UNCHANGED <<now, rank, ann, conn, sent, budget, inflight, mempool, rejects, reconsiderable, orphans, aord, workset, confirmed, nblk, ntip, hist, slowH>>

Tick ==
    /\ now < TMax
    /\ now' = now + 1
    /\ UNCHANGED <<rank, ann, conn, sent, budget, inflight, mempool, rejects, reconsiderable, orphans, aord, workset, confirmed, confBloom, nblk, ntip, hist, fp, slowH>>

Next ==
    \/ \E p \in Peers, h \in Hashes : Announce(p, h)
    \/ \E p \in Peers : GetReq(p)
    \/ \E h \in Hashes : HAnswer(h)
    \/ \E p \in Peers, h \in Hashes : NotFound(p, h)
    \/ \E x \in Txs : ASend(x)
    \/ \E p \in Peers : Reconsider(p)
    \/ \E x \in Txs : EvictA(x)
    \/ \E p \in Peers : Disconnect(p)
    \/ Tick
    \/ \E x \in Txs : Block(x)
    \/ TipChange
    \/ \E xs \in LocalChoices : LocalSubmit(xs)
    \/ \E h \in Hashes : BloomEvictReject(h) \/ BloomEvictConf(h) \/ BloomFPReject(h) \/ BloomFPConf(h)
    \/ \E h \in Hashes \cup Pairs : BloomEvictRecon(h) \/ BloomFPRecon(h)

Spec == Init /\ [][Next]_vars

HAnnounces == \E h \in Hashes : Announce("H", h)
HAnswers == \E h \in Hashes : HAnswer(h)
Reconsiders == \E p \in Peers : Reconsider(p)
LiveSpec ==
    /\ Spec
    /\ WF_vars(HAnnounces) /\ WF_vars(HAnswers) /\ WF_vars(Reconsiders)
    /\ WF_vars(GetReq("H")) /\ WF_vars(GetReq("A"))
    /\ WF_vars(Tick)

-----------------------------------------------------------------------------
TotalTracked == Cardinality({k \in Keys : ann[k].st # "-"})
MaxPeerTracked ==
    LET cnts == {Cardinality({h \in Hashes : ann[<<p, h>>].st # "-"}) : p \in Peers}
    IN CHOOSE m \in cnts : \A c \in cnts : c <= m

TypeOK ==
    /\ now \in 0..TMax
    /\ rank \in [Hashes -> [Peers -> 1..2]]
    /\ ann \in [Keys -> [st : {"-", "CAND", "REQ", "COMP"}, t : 0..TMax, pref : BOOLEAN, wtxid : BOOLEAN]]
    /\ conn \subseteq Peers
    /\ sent \subseteq {"H"} \X Hashes
    /\ budget \in 0..AdvBudget
    /\ inflight \subseteq Keys
    /\ mempool \subseteq Txs
    /\ rejects \subseteq Hashes
    /\ reconsiderable \subseteq Hashes \cup Pairs
    /\ orphans \in [Txs -> SUBSET Peers]
    /\ \A p \in Peers : Len(aord[p]) = Cardinality({x \in Txs : p \in orphans[x]})
                       /\ {aord[p][i] : i \in 1..Len(aord[p])} = {x \in Txs : p \in orphans[x]}
    /\ workset \subseteq Txs \X Peers
    /\ \A w \in workset : w[2] \in orphans[w[1]]
    /\ \A x \in Txs : Cardinality({w \in workset : w[1] = x}) <= 1
    /\ confirmed \subseteq Txs /\ confBloom \subseteq Hashes /\ nblk \in 0..MaxBlocks /\ ntip \in 0..MaxBlocks
    /\ hist \subseteq Txs \cup Hashes \cup Pairs
    /\ fp \subseteq Hashes \cup Pairs /\ Cardinality(fp) <= MaxBloomFP
    /\ slowH \in BOOLEAN
    /\ TotalTracked <= Cardinality(Keys)
    /\ MaxPeerTracked <= Cardinality(Hashes)
TargetIn == Target \in mempool \cup confirmed
TargetAccepted == <>(TargetIn \/ slowH)
NothingToPoll(p) == p \notin conn \/ (ExpireAll(ann, Keys) = ann /\ \A h \in Hashes : ~Requestable(ann, p, h))
Quiet ==
    /\ now = TMax
    /\ \A h \in Owed : <<"H", h>> \in sent
    /\ \A h \in Hashes : <<"H", h>> \notin inflight
    /\ workset = {}
    /\ NothingToPoll("H") /\ NothingToPoll("A")
NotStuckAny == Quiet => TargetIn
NotStuck == ~slowH => NotStuckAny
OneRequest == TR!AbsOneInFlight
NoInvalid == \A x \in mempool : ~Invalid(x)
OrphanBound == Cardinality(ORPH!OrphanTxSet(orphans)) <= Cardinality(Txs) /\ \A x \in Txs : orphans[x] \subseteq conn
InFlightBound == Cardinality(inflight) <= Cardinality(Keys) /\ \A k \in inflight : k[1] \in conn
NoDoubleAccept == mempool \cap confirmed = {} /\ \A x, y \in mempool \cup confirmed : Txid(x) = Txid(y) => x = y
PeerAnnBound == \A p \in Peers : TR!PeerAnnBounded(AnnCount(ann, p))
NoOnlyCompleted == TR!AbsNoOnlyCompleted
NoValidSuppressed ==
    fp = {} =>
        /\ \A x \in Txs : (~Invalid(x) /\ ~LowFee(x)) => Wtxid(x) \notin rejects
        /\ ~Invalid(Target) => Txid(Target) \notin rejects
ParentsAsked == [][\A x \in Txs, p \in Peers :
    p \in orphans'[x] \ orphans[x] => \A h \in ParentIds(x) : AlreadyHave(h, FALSE, FALSE)' \/ St(ann', p, h) # "-"]_vars
NoRejectedParentStored == [][\A x \in Txs :
    orphans[x] = {} /\ orphans'[x] # {} =>
        /\ ParentIds(x) \cap rejects = {}
        /\ Cardinality((ParentIds(x) \cap reconsiderable) \ IdsOf(mempool)) <= 1]_vars
NoOrphanWorkLeak ==
    /\ \A x \in mempool \cup confirmed : orphans[x] = {}
    /\ \A w \in workset : w[1] \notin mempool \cup confirmed /\ w[2] \in conn /\ w[2] \in orphans[w[1]]
    /\ \A x \in Txs : orphans[x] # {} => \A p \in Peers : St(ann, p, Wtxid(x)) \notin {"CAND", "REQ"}
NoInFlightLeak ==
    /\ \A x \in mempool, p \in Peers :
           St(ann, p, Txid(x)) = "-" /\ St(ann, p, Wtxid(x)) = "-"
    /\ \A x \in confirmed, p \in Peers :
           /\ ((Txid(x) \in confBloom /\ Txid(x) \notin fp) => St(ann, p, Txid(x)) = "-")
           /\ ((Wtxid(x) \in confBloom /\ Wtxid(x) \notin fp) => St(ann, p, Wtxid(x)) = "-")
    /\ \A p \in Peers : p \notin conn =>
           (\A h \in Hashes : St(ann, p, h) = "-") /\ (\A x \in Txs : p \notin orphans[x])
    /\ \A k \in inflight : k[1] \in conn

WTargetIn == ~TargetIn
WOrphan == \A x \in Txs : orphans[x] = {}
WSharedOrphan == \A x \in Txs : Cardinality(orphans[x]) < 2
WMarked == workset = {}
WMarkedShared == \A w \in workset : Cardinality(orphans[w[1]]) < 2
WRejected == rejects = {}
WRecon == reconsiderable = {}
WParentIn == "P" \notin mempool
WPkgStall == ~(Quiet /\ ~slowH /\ ~TargetIn /\ Pair("P", "C") \in reconsiderable)
WTwoReconParents == ~({"tP", "tQ"} \subseteq reconsiderable /\ fp = {"tP", "tQ"} /\ Wtxid(Target) \in rejects)
WDisconnected == "A" \in conn
WQuiet == ~Quiet
WExpiredH == ~\E h \in Hashes : <<"H", h>> \in inflight /\ St(ann, "H", h) = "COMP"
WRedownload == ~\E h \in hist \cap Hashes, p \in Peers : St(ann, p, h) = "REQ"
WBlockErased == hist \cap Txs = {}
WQuietOrphan == ~(Quiet /\ \E x \in Txs : orphans[x] # {})
WBloomEvictRedownload == ~\E h \in hist \cap Hashes, p \in Peers : ntip = 0 /\ St(ann, p, h) = "REQ"
WBloomFPSuppress == ~(Quiet /\ ~slowH /\ ~TargetIn /\ fp # {})
WBloomFPOrphanStall == ~(Quiet /\ ~slowH /\ ~TargetIn /\ fp # {} /\ orphans[Target] # {})

=============================================================================
