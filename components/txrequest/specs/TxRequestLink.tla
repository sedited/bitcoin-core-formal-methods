---------------------------- MODULE TxRequestLink ----------------------------
EXTENDS TxRequest, Sequences

VARIABLES ord, req, tord, dord, cand

lvars == <<vars, ord, req, tord, dord, cand>>

Keep(s, e, p) == SelectSeq(s, LAMBDA h : Has(e, p, h))
InSel(s, sel) == SelectSeq(s, LAMBDA h : h \in sel)
Live(o, e) == SelectSeq(o, LAMBDA k : e[k].st # "-")
LiveNotH(o, h) == SelectSeq(o, LAMBDA k : k[2] # h)
Without(o, x) == SelectSeq(o, LAMBDA y : y # x)
KeepD(s, e, h) == SelectSeq(s, LAMBDA p : St(e, p, h) = "D")

WS(s) == IF s \in {"D", "Q"} THEN 0 ELSE IF s = "C" THEN 1 ELSE 2
TKey(e, k) == WS(e[k].st) * (TMax + 1) + e[k].t

UpperInsK(o, k, tk, e) ==
    LET n == Len(o)
        pos == Cardinality({i \in 1..n : TKey(e, o[i]) <= tk})
    IN IF pos = n THEN Append(o, k)
       ELSE IF pos = 0 THEN <<k>> \o o
       ELSE SubSeq(o, 1, pos) \o <<k>> \o SubSeq(o, pos + 1, n)

MoveKey(o, k, e) ==
    LET n == Len(o)
        i == CHOOSE j \in 1..n : o[j] = k
        tk == TKey(e, k)
    IN IF (i = 1 \/ TKey(e, o[i - 1]) <= tk) /\ (i = n \/ tk <= TKey(e, o[i + 1]))
       THEN o
       ELSE UpperInsK(SubSeq(o, 1, i - 1) \o SubSeq(o, i + 1, n), k, tk, e)

MoveHead(o, e) ==
    LET n == Len(o)
        k == o[1]
        tk == TKey(e, k)
    IN IF n <= 1 \/ tk <= TKey(e, o[2]) THEN o ELSE UpperInsK(Tail(o), k, tk, e)

MoveLast(o, e) ==
    LET n == Len(o)
        k == o[n]
        tk == TKey(e, k)
    IN IF n <= 1 \/ TKey(e, o[n - 1]) <= tk THEN o ELSE UpperInsK(SubSeq(o, 1, n - 1), k, tk, e)

RECURSIVE DelHashPeers(_, _, _)
DelHashPeers(e, h, ps) ==
    IF ps = {} THEN e
    ELSE LET q == CHOOSE q \in ps : TRUE
         IN DelHashPeers(IF Has(e, q, h) THEN [e EXCEPT ![<<q, h>>] = None] ELSE e, h, ps \ {q})

DiscOneLink(e, p, h) ==
    IF ~Has(e, p, h) THEN e
    ELSE IF DeleteCompletedOn /\ InSt(e, h, {"D", "R", "B", "Q"}) = {p} THEN DelHashPeers(e, h, Peers)
    ELSE [ChangeAndReselect(e, p, h, "C") EXCEPT ![<<p, h>>] = None]

RECURSIVE DiscFoldLink(_, _, _)
DiscFoldLink(e, p, hs) ==
    IF hs = {} THEN e
    ELSE LET h == CHOOSE h \in hs : TRUE IN DiscFoldLink(DiscOneLink(e, p, h), p, hs \ {h})

RECURSIVE RAsc(_, _, _)
RAsc(e, h, S) == IF S = {} THEN <<>>
                 ELSE LET m == CHOOSE m \in S : \A q \in S : Prio(e, m, h) <= Prio(e, q, h)
                      IN <<m>> \o RAsc(e, h, S \ {m})

RECURSIVE AsSeq(_)
AsSeq(S) == IF S = {} THEN <<>> ELSE LET x == CHOOSE x \in S : TRUE IN <<x>> \o AsSeq(S \ {x})

CandH(e, dh, h) == dh \o RAsc(e, h, InSt(e, h, {"R"})) \o AsSeq(InSt(e, h, {"B"})) \o AsSeq(InSt(e, h, {"Q"}))

S3(e, o, d) == [e |-> e, o |-> o, d |-> d]

FwdHead(s) == /\ s.o # <<>>
              /\ s.e[Head(s.o)].st \in {"D", "Q"}
              /\ s.e[Head(s.o)].t <= now

RECURSIVE LFwdAll(_)
LFwdAll(s) ==
    IF ~FwdHead(s) THEN s
    ELSE LET k == Head(s.o)
             p == k[1]
             h == k[2]
         IN IF s.e[k].st = "D" THEN
              LET e1 == PromoteReady(s.e, p, h)
              IN LFwdAll(S3(e1, MoveHead(s.o, e1), [s.d EXCEPT ![h] = Without(@, p)]))
            ELSE IF DeleteCompletedOn /\ InSt(s.e, h, {"D", "R", "B", "Q"}) = {p} THEN
              LFwdAll(S3(DelHashPeers(s.e, h, Peers), LiveNotH(s.o, h), [s.d EXCEPT ![h] = <<>>]))
            ELSE
              LET e1 == ChangeAndReselect(s.e, p, h, "C")
              IN LFwdAll(S3(e1, MoveHead(s.o, e1), s.d))

BackLast(s) == /\ DemoteOnBackOn
               /\ s.o # <<>>
               /\ s.e[s.o[Len(s.o)]].st \in {"R", "B"}
               /\ s.e[s.o[Len(s.o)]].t > now

RECURSIVE LBackAll(_)
LBackAll(s) ==
    IF ~BackLast(s) THEN s
    ELSE LET k == s.o[Len(s.o)]
             p == k[1]
             h == k[2]
             e1 == ChangeAndReselect(s.e, p, h, "D")
         IN LBackAll(S3(e1, MoveLast(s.o, e1), [s.d EXCEPT ![h] = Append(@, p)]))

RECURSIVE LPick(_, _, _)
LPick(s, p, hs) ==
    IF hs = <<>> THEN s
    ELSE LET h == Head(hs)
             k == <<p, h>>
             e1 == [s.e EXCEPT ![k].st = "Q", ![k].t = Expiry]
         IN LPick(S3(e1, MoveKey(s.o, k, e1), s.d), p, Tail(hs))

RECURSIVE CanonPerm(_, _)
CanonPerm(ps, i) ==
    LET p == CHOOSE p \in ps : TRUE
    IN IF ps = {p} THEN (p :> i)
       ELSE (p :> i) @@ CanonPerm(ps \ {p}, i + 1)

LinkInit == Init /\ rank[CHOOSE h \in Hashes : TRUE] = CanonPerm(Peers, 1)
            /\ ord = [p \in Peers |-> <<>>] /\ req = <<>>
            /\ tord = <<>> /\ dord = [h \in Hashes |-> <<>>] /\ cand = [h \in Hashes |-> <<>>]

LInv(p, h, pref, d, w) ==
    /\ phase = "idle" /\ ~Has(ann, p, h) /\ now + d <= MaxT
    /\ LET dl == Len(dord[h])
       IN /\ ann' = [ann EXCEPT ![<<p, h>>] = [st |-> "D", t |-> now + d, pref |-> pref, wtxid |-> w]]
          /\ ord' = [ord EXCEPT ![p] = Append(@, h)]
          /\ tord' = UpperInsK(tord, <<p, h>>, now + d, ann)
          /\ dord' = [dord EXCEPT ![h] = Append(@, p)]
          /\ cand' = [cand EXCEPT ![h] = Append(dord[h], p) \o SubSeq(@, dl + 1, Len(@))]
    /\ req' = <<>>
    /\ UNCHANGED <<now, rank, phase, gp, everReq, bad>>

LDisc(p) ==
    /\ phase = "idle" /\ \E h \in Hashes : Has(ann, p, h)
    /\ LET e == DiscFoldLink(ann, p, Hashes)
       IN /\ ann' = e
          /\ everReq' = {k \in everReq : e[k].st # "-"}
          /\ ord' = [q \in Peers |-> IF q = p THEN <<>> ELSE Keep(ord[q], e, q)]
          /\ tord' = Live(tord, e)
          /\ dord' = [h \in Hashes |-> KeepD(dord[h], e, h)]
          /\ cand' = [h \in Hashes |-> CandH(e, KeepD(dord[h], e, h), h)]
    /\ req' = <<>>
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

LForget(h) ==
    /\ phase = "idle" /\ \E p \in Peers : Has(ann, p, h)
    /\ ann' = DelHashPeers(ann, h, Peers)
    /\ everReq' = {k \in everReq : k[2] # h}
    /\ ord' = [p \in Peers |-> Without(ord[p], h)]
    /\ tord' = LiveNotH(tord, h)
    /\ dord' = [dord EXCEPT ![h] = <<>>]
    /\ cand' = [cand EXCEPT ![h] = <<>>]
    /\ req' = <<>>
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

RECURSIVE ForgetTypeFoldLink(_, _, _)
ForgetTypeFoldLink(e, h, ps) ==
    IF ps = {} THEN e
    ELSE LET p == CHOOSE p \in ps : TRUE
         IN ForgetTypeFoldLink(DiscOneLink(e, p, h), h, ps \ {p})

LForgetType(h, w) ==
    /\ ForgetTypeOn /\ phase = "idle"
    /\ \E p \in Peers : Has(ann, p, h) /\ ann[<<p, h>>].wtxid = w
    /\ LET ps == {p \in Peers : Has(ann, p, h) /\ ann[<<p, h>>].wtxid = w}
           e == IF ForgetTypeOnlyOn THEN ForgetTypeFoldLink(ann, h, ps) ELSE DelHashPeers(ann, h, Peers)
       IN /\ ann' = e
          /\ everReq' = {k \in everReq : e[k].st # "-"}
          /\ ord' = [q \in Peers |-> Keep(ord[q], e, q)]
          /\ tord' = Live(tord, e)
          /\ dord' = [dord EXCEPT ![h] = KeepD(dord[h], e, h)]
          /\ cand' = [cand EXCEPT ![h] = CandH(e, KeepD(dord[h], e, h), h)]
    /\ req' = <<>>
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

LResp(p, h) ==
    /\ phase = "idle" /\ St(ann, p, h) \in {"D", "R", "B", "Q"}
    /\ IF DeleteCompletedOn /\ InSt(ann, h, {"D", "R", "B", "Q"}) = {p} THEN
         /\ ann' = DelHashPeers(ann, h, Peers)
         /\ everReq' = {k \in everReq : k[2] # h}
         /\ ord' = [q \in Peers |-> Without(ord[q], h)]
         /\ tord' = LiveNotH(tord, h)
         /\ dord' = [dord EXCEPT ![h] = <<>>]
         /\ cand' = [cand EXCEPT ![h] = <<>>]
       ELSE
         LET e1 == ChangeAndReselect(ann, p, h, "C")
             dh == IF St(ann, p, h) = "D" THEN Without(dord[h], p) ELSE dord[h]
         IN /\ ann' = e1
            /\ UNCHANGED <<everReq, ord>>
            /\ tord' = MoveKey(tord, <<p, h>>, e1)
            /\ dord' = IF St(ann, p, h) = "D" THEN [dord EXCEPT ![h] = dh] ELSE dord
            /\ cand' = [cand EXCEPT ![h] = CandH(e1, dh, h)]
    /\ req' = <<>>
    /\ UNCHANGED <<now, rank, phase, gp, bad>>

LArbReq(p, h) ==
    /\ ArbitraryReq /\ phase = "idle" /\ St(ann, p, h) \in {"D", "R"}
    /\ LET bSet == InSt(ann, h, {"B"})
           qSet == InSt(ann, h, {"Q"})
           e0 == IF bSet # {} /\ DemoteOldBestOn THEN SetSt(ann, CHOOSE b \in bSet : TRUE, h, "R")
                 ELSE IF qSet # {} /\ CompleteOldReqOn THEN SetSt(ann, CHOOSE q \in qSet : TRUE, h, "C")
                 ELSE ann
           o0 == IF (bSet = {} \/ ~DemoteOldBestOn) /\ qSet # {} /\ CompleteOldReqOn
                 THEN MoveKey(tord, <<CHOOSE q \in qSet : TRUE, h>>, e0)
                 ELSE tord
           e1 == [e0 EXCEPT ![<<p, h>>].st = "Q", ![<<p, h>>].t = Expiry]
           dh == IF St(ann, p, h) = "D" THEN Without(dord[h], p) ELSE dord[h]
       IN /\ ann' = e1
          /\ bad' = (bad \/ <<p, h>> \in everReq)
          /\ everReq' = everReq \cup {<<p, h>>}
          /\ tord' = MoveKey(o0, <<p, h>>, e1)
          /\ dord' = IF St(ann, p, h) = "D" THEN [dord EXCEPT ![h] = dh] ELSE dord
          /\ cand' = [cand EXCEPT ![h] = CandH(e1, dh, h)]
    /\ req' = <<>>
    /\ UNCHANGED <<now, rank, phase, gp, ord>>

LTick == Tick /\ req' = <<>> /\ UNCHANGED <<ord, tord, dord, cand>>

LBack == Back /\ req' = <<>> /\ UNCHANGED <<ord, tord, dord, cand>>

GetRequestable(p) ==
    /\ phase = "idle"
    /\ LET s1 == LFwdAll(S3(ann, tord, dord))
           s2 == LBackAll(s1)
           e1 == s1.e
           e2 == s2.e
           er == {x \in everReq : e1[x].st # "-"}
           sel == Sel(e2, p)
           r == InSel(Keep(ord[p], e1, p), sel)
           s3 == LPick(s2, p, r)
       IN /\ ann' = s3.e
          /\ ord' = IF e1 = ann THEN ord ELSE [q \in Peers |-> Keep(ord[q], e1, q)]
          /\ bad' = (bad \/ \E h \in sel : <<p, h>> \in er)
          /\ everReq' = er \cup {<<p, h>> : h \in sel}
          /\ req' = r
          /\ tord' = s3.o
          /\ dord' = s3.d
          /\ cand' = IF s3.e = ann /\ s3.d = dord THEN cand ELSE [h \in Hashes |-> CandH(s3.e, s3.d[h], h)]
    /\ UNCHANGED <<now, rank, phase, gp>>

Sorted(o, e) == \A i \in 1..(Len(o) - 1) : TKey(e, o[i]) <= TKey(e, o[i + 1])

LinkTypeOK ==
    /\ TypeOK
    /\ \A p \in Peers : /\ Len(ord[p]) = Cardinality({h \in Hashes : Has(ann, p, h)})
                        /\ \A h \in Hashes : Has(ann, p, h) <=> \E i \in DOMAIN ord[p] : ord[p][i] = h
    /\ Len(req) <= Cardinality(Hashes)
    /\ Len(tord) = Cardinality({k \in Keys : ann[k].st # "-"})
    /\ \A k \in Keys : ann[k].st # "-" <=> \E i \in DOMAIN tord : tord[i] = k
    /\ Sorted(tord, ann)
    /\ \A h \in Hashes : /\ Len(dord[h]) = Cardinality(InSt(ann, h, {"D"}))
                         /\ \A p \in Peers : St(ann, p, h) = "D" <=> \E i \in DOMAIN dord[h] : dord[h][i] = p
    /\ \A h \in Hashes : Len(cand[h]) = Cardinality(InSt(ann, h, {"D", "R", "B", "Q"}))

=============================================================================
