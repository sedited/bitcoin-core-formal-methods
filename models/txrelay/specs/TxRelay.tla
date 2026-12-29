------------------------------- MODULE TxRelay -------------------------------
EXTENDS Integers, FiniteSets

CONSTANTS H, A, Out, Txs, Bad, Par, Origin, Low, FF, TxidL, Fresh, NoBan, Rebro,
          Kin, Kout, G, NP, TD, Budget, AgeMax, Bound, Mut, AdvGD, BlkTxs

None == "none"
Nodes == H \cup A
Links == {l \in Nodes \X Nodes : l \in Out \/ <<l[2], l[1]>> \in Out}
HP == {l \in Links : l[1] \in H}
HL == {l \in Links : l[1] \in H /\ l[2] \in H}
Peers(n) == {m \in Nodes : <<n, m>> \in Links}
IsOut(n, m) == <<n, m>> \in Out
EffNoBan == NoBan /\ Mut # "nonoban"
Pref(n, m) == EffNoBan \/ IsOut(n, m)
Txid(n, m) == <<n, m>> \in TxidL \/ <<m, n>> \in TxidL
HasW(n) == \E m \in Peers(n) : ~Txid(n, m)
Delay(n, m) == (IF Pref(n, m) THEN 0 ELSE NP) + (IF Txid(n, m) /\ HasW(n) /\ Mut # "notxiddelay" THEN TD ELSE 0)
ODelay(n, m) == (IF Pref(n, m) THEN 0 ELSE NP) + (IF HasW(n) THEN TD ELSE 0)
Cmax == G + NP + TD
Tri == {<<l[1], l[2], t>> : l \in HP, t \in Txs}
Msg == [k : {"inv", "getdata", "tx", "notfound"}, t : Txs]
NoE == [s |-> "-", c |-> 0]
Blocked(n, m, t) == t \in Low /\ <<n, m>> \in FF /\ Mut # "nofee"

VARIABLES mp, rej, orph, heard, sent, par, q, srv, nxt, sh, rq, ch, req, adv, budget, age, first, bad, ev, unb, mrb

vars == <<mp, rej, orph, heard, sent, par, q, srv, nxt, sh, rq, ch, req, adv, budget, age, first, bad, ev, unb, mrb>>

RECURSIVE Reach(_, _, _)
Reach(S, t, k) ==
    IF k = 0 THEN S
    ELSE Reach(S \cup {m \in H : \E n \in S : <<n, m>> \in HL /\ ~Blocked(n, m, t)}, t, k - 1)
Delivered(t) == \A n \in Reach({x \in H : t \in mp[x]}, t, Cardinality(H)) : t \in mp[n] \cup mrb[n]
Known(n, m) == (IF Mut = "noaddknown" THEN {} ELSE heard[<<n, m>>]) \cup sent[<<n, m>>] \cup par[<<n, m>>]
OrphIds(n) == {o[1] : o \in orph[n]}
Have(n, t) == t \in mp[n] \cup rej[n] \cup OrphIds(n) \cup mrb[n]
CanServe(n, m, t) ==
    \/ t \in srv[<<n, m>>]
    \/ t \in mrb[n]
    \/ (Mut = "serve_unannounced" /\ t \in mp[n])
St(n, m, t) == rq[<<n, m, t>>].s

TR == INSTANCE TxRequest_If WITH
    ReqPeers <- Nodes,
    ReqHashes <- Txs,
    MaxPeerAnn <- 5000,
    MaxPeerInFlight <- 100,
    absSt <- [k \in Nodes \X Txs |-> "-"]

Forget(r, n, t) == TR!ForgetNode(r, Tri, n, t, NoE)
Complete(r, n, m, t) == TR!CompleteNode(r, Tri, Peers(n), n, m, t, NoE)
Announce(r, n, m, t, d) == TR!AnnounceNode(r, n, m, t, d)

Enq(n, t) == [l \in HP |-> IF l[1] = n /\ nxt[l] >= 0 THEN q[l] \cup {t} ELSE q[l]]
Started(t) == IF age[t] < 0 THEN [age EXCEPT ![t] = 0] ELSE age

Init ==
    /\ mp = [n \in H |-> {}]
    /\ rej = [n \in H |-> {}]
    /\ orph = [n \in H |-> {}]
    /\ heard = [l \in HP |-> {}]
    /\ sent = [l \in HP |-> {}]
    /\ par = [l \in HP |-> {}]
    /\ q = [l \in HP |-> {}]
    /\ srv = [l \in HP |-> {}]
    /\ nxt = [l \in HP |-> IF l \in Fresh THEN -1 ELSE 0]
    /\ sh = [n \in H |-> 0]
    /\ rq = [x \in Tri |-> NoE]
    /\ ch = [l \in HL |-> {}]
    /\ req = [n \in H |-> {}]
    /\ adv = {t \in Txs : Origin[t] \in A}
    /\ budget = Budget
    /\ age = [t \in Txs |-> -1]
    /\ first = [t \in Txs |-> None]
    /\ bad = {}
    /\ ev = {}
    /\ unb = [n \in H |-> {}]
    /\ mrb = [n \in H |-> {}]

Inject(n, t) ==
    /\ Origin[t] = n /\ t \notin Bad /\ ~Have(n, t)
    /\ Par[t] = None \/ Par[t] \in mp[n]
    /\ mp' = [mp EXCEPT ![n] = @ \cup {t}]
    /\ rq' = Forget(rq, n, t)
    /\ q' = Enq(n, t)
    /\ age' = Started(t)
    /\ unb' = [unb EXCEPT ![n] = @ \cup {t}]
    /\ ev' = IF \E l \in HP : l[1] = n /\ nxt[l] < 0 THEN ev \cup {"miss"} ELSE ev
    /\ UNCHANGED <<rej, orph, heard, sent, par, srv, nxt, sh, ch, req, adv, budget, first, bad, mrb>>

RecvInv(n, m, t) ==
    /\ heard' = [heard EXCEPT ![<<n, m>>] = @ \cup {t}]
    /\ IF t \in OrphIds(n) THEN
          IF Have(n, Par[t]) \/ <<t, m>> \in orph[n] \/ Mut = "noorphann" THEN UNCHANGED <<rq, orph>>
          ELSE /\ rq' = Announce(rq, n, m, Par[t], ODelay(n, m))
               /\ orph' = [orph EXCEPT ![n] = @ \cup {<<t, m>>}]
       ELSE IF Have(n, t) THEN UNCHANGED <<rq, orph>>
       ELSE /\ rq' = Announce(rq, n, m, t, Delay(n, m))
            /\ UNCHANGED orph

RecvTx(n, m, t) ==
    LET r0 == Complete(rq, n, m, t) IN
    /\ heard' = [heard EXCEPT ![<<n, m>>] = @ \cup {t}]
    /\ IF Have(n, t) THEN
          /\ rq' = r0
          /\ UNCHANGED <<mp, rej, orph, par, q, age, ev>>
       ELSE IF Par[t] # None /\ Par[t] \notin mp[n] THEN
          IF Par[t] \in rej[n] THEN
             /\ rej' = [rej EXCEPT ![n] = @ \cup {t}]
             /\ rq' = Forget(r0, n, t)
             /\ ev' = ev \cup {"reject"}
             /\ UNCHANGED <<mp, orph, par, q, age>>
          ELSE
             LET cand == IF Mut = "noorphann" THEN {m} ELSE {m} \cup {p \in Peers(n) : r0[<<n, p, t>>].s \in {"W", "Q"}}
                 new == {p \in cand : <<t, p>> \notin orph[n]}
                 r1 == [x \in Tri |-> IF x[1] = n /\ x[3] = Par[t] /\ x[2] \in new /\ r0[x].s = "-" /\ ~Have(n, Par[t])
                                      THEN [s |-> "W", c |-> ODelay(n, x[2])] ELSE r0[x]]
             IN /\ orph' = [orph EXCEPT ![n] = @ \cup {<<t, p>> : p \in new}]
                /\ rq' = Forget(r1, n, t)
                /\ par' = [par EXCEPT ![<<n, m>>] = @ \cup {Par[t]}]
                /\ ev' = ev \cup {"orphan"}
                /\ UNCHANGED <<mp, rej, q, age>>
       ELSE IF t \in Bad THEN
          /\ rej' = [rej EXCEPT ![n] = @ \cup {t}]
          /\ rq' = Forget(r0, n, t)
          /\ mp' = IF Mut = "relayinvalid" THEN [mp EXCEPT ![n] = @ \cup {t}] ELSE mp
          /\ q' = IF Mut = "relayinvalid" THEN Enq(n, t) ELSE q
          /\ ev' = ev \cup {"reject"}
          /\ UNCHANGED <<orph, par, age>>
       ELSE
          /\ mp' = [mp EXCEPT ![n] = @ \cup {t}]
          /\ rq' = Forget(r0, n, t)
          /\ orph' = [orph EXCEPT ![n] = {o \in @ : o[1] # t}]
          /\ q' = Enq(n, t)
          /\ age' = Started(t)
          /\ UNCHANGED <<rej, par, ev>>

Recv(m, n, x) ==
    /\ <<m, n>> \in HL /\ x \in ch[<<m, n>>]
    /\ LET ch1 == [ch EXCEPT ![<<m, n>>] = @ \ {x}] IN
       \/ /\ x.k = "inv"
          /\ RecvInv(n, m, x.t)
          /\ ch' = ch1
          /\ UNCHANGED <<mp, rej, sent, par, q, srv, nxt, sh, req, adv, budget, age, first, bad, ev, unb, mrb>>
       \/ /\ x.k = "tx"
          /\ RecvTx(n, m, x.t)
          /\ ch' = ch1
          /\ UNCHANGED <<sent, srv, nxt, sh, req, adv, budget, first, bad, unb, mrb>>
       \/ /\ x.k = "notfound"
          /\ rq' = Complete(rq, n, m, x.t)
          /\ ch' = ch1
          /\ ev' = ev \cup {"notfound"}
          /\ UNCHANGED <<mp, rej, orph, heard, sent, par, q, srv, nxt, sh, req, adv, budget, age, first, bad, unb, mrb>>
       \/ /\ x.k = "getdata"
          /\ LET y == [k |-> IF CanServe(n, m, x.t) THEN "tx" ELSE "notfound", t |-> x.t] IN
             /\ ch' = [ch1 EXCEPT ![<<n, m>>] = @ \cup {y}]
             /\ bad' = bad \cup (IF y \in ch[<<n, m>>] THEN {"dupmsg"} ELSE {})
                           \cup (IF y.k = "tx" /\ x.t \in mp[n] /\ x.t \notin srv[<<n, m>>] /\ x.t \notin mrb[n] THEN {"unannounced"} ELSE {})
             /\ ev' = IF y.k = "notfound" THEN ev \cup {"hnotfound"} ELSE ev
             /\ unb' = IF y.k = "tx" THEN [unb EXCEPT ![n] = @ \ {x.t}] ELSE unb
          /\ UNCHANGED <<mp, rej, orph, heard, sent, par, q, srv, nxt, sh, rq, req, adv, budget, age, first, mrb>>

Due(l) == IF EffNoBan THEN q[l] # {} \/ nxt[l] < 0 ELSE nxt[l] <= 0

Ready(r, n, m, t) == r[<<n, m, t>>] = [s |-> "W", c |-> 0]
Requestable(r, n, m, t) ==
    /\ Ready(r, n, m, t)
    /\ Mut = "noq" \/ \A p \in Peers(n) : r[<<n, p, t>>].s # "Q"
    /\ Pref(n, m) \/ ~\E p \in Peers(n) : Ready(r, n, p, t) /\ Pref(n, p)

Q0 == [s |-> "Q", c |-> 0]
ExpireAt(r, n) ==
    IF Mut = "noexpire" THEN r
    ELSE LET E == {x \in Tri : x[1] = n /\ r[x] = Q0}
             r1 == [x \in Tri |-> IF x \in E THEN [s |-> "C", c |-> 0] ELSE r[x]]
         IN [x \in Tri |-> IF x[1] = n /\ (\E e \in E : e[3] = x[3])
                                 /\ \A p \in Peers(n) : r1[<<n, p, x[3]>>].s \in {"-", "C"}
                            THEN NoE ELSE r1[x]]

SendMsgs(n, m) ==
    LET l == <<n, m>>
        tr == Due(l)
        invs == IF tr THEN {t \in q[l] \cap mp[n] : (Mut = "nofilter" \/ t \notin Known(n, m)) /\ ~Blocked(n, m, t)} ELSE {}
        fee == {t \in invs : t \in Low /\ <<n, m>> \in FF}
        r1 == ExpireAt(rq, n)
        R == {t \in Txs : Requestable(r1, n, m, t) /\ ~Have(n, t)}
        D == {t \in Txs : Requestable(r1, n, m, t) /\ Have(n, t)}
        out == {[k |-> "inv", t |-> t] : t \in invs} \cup {[k |-> "getdata", t |-> t] : t \in R}
    IN
    /\ l \in HP /\ (tr \/ R # {} \/ D # {} \/ r1 # rq)
    /\ rq' = [x \in Tri |-> IF x[1] = n /\ x[2] = m /\ x[3] \in R THEN [s |-> "Q", c |-> G]
                            ELSE IF x[1] = n /\ x[3] \in D THEN NoE
                            ELSE r1[x]]
    /\ req' = [req EXCEPT ![n] = @ \cup {<<m, t>> : t \in R}]
    /\ ev' = IF r1 # rq THEN ev \cup {"expire"} ELSE ev
    /\ sent' = [sent EXCEPT ![l] = @ \cup invs]
    /\ srv' = IF tr THEN [srv EXCEPT ![l] = mp[n]] ELSE srv
    /\ q' = IF tr THEN [q EXCEPT ![l] = {}] ELSE q
    /\ bad' = bad \cup (IF invs \cap sent[l] # {} THEN {"dupinv"} ELSE {})
                  \cup (IF invs \cap heard[l] # {} THEN {"echo"} ELSE {})
                  \cup (IF invs \cap Bad # {} THEN {"invalid"} ELSE {})
                  \cup (IF fee # {} THEN {"fee"} ELSE {})
                  \cup (IF m \in H /\ \E t \in R : <<m, t>> \in req[n] THEN {"dupreq"} ELSE {})
                  \cup (IF \E t \in R : Have(n, t) THEN {"reqhave"} ELSE {})
                  \cup (IF m \in H /\ out \cap ch[l] # {} THEN {"dupmsg"} ELSE {})
    /\ IF m \in H THEN /\ ch' = [ch EXCEPT ![l] = @ \cup out]
                       /\ UNCHANGED <<adv, first>>
       ELSE /\ adv' = adv \cup invs
            /\ first' = [t \in Txs |-> IF t \in invs /\ first[t] = None THEN n ELSE first[t]]
            /\ UNCHANGED ch
    /\ IF ~tr \/ EffNoBan THEN /\ nxt' = [nxt EXCEPT ![l] = IF tr THEN 0 ELSE @]
                            /\ UNCHANGED sh
       ELSE IF IsOut(n, m) THEN /\ \E d \in 1..Kout : nxt' = [nxt EXCEPT ![l] = d]
                                /\ UNCHANGED sh
       ELSE IF sh[n] = 0 THEN \E d \in 1..Kin : /\ sh' = [sh EXCEPT ![n] = d]
                                                /\ nxt' = [nxt EXCEPT ![l] = d]
       ELSE /\ nxt' = [nxt EXCEPT ![l] = sh[n]]
            /\ UNCHANGED sh
    /\ UNCHANGED <<mp, rej, orph, heard, par, budget, age, unb, mrb>>

Reconsider(n, c) ==
    /\ Mut # "noreconsider"
    /\ c \in OrphIds(n) /\ Par[c] \in mp[n]
    /\ orph' = [orph EXCEPT ![n] = {o \in @ : o[1] # c}]
    /\ rq' = Forget(rq, n, c)
    /\ IF c \in Bad THEN
          /\ rej' = [rej EXCEPT ![n] = @ \cup {c}]
          /\ mp' = IF Mut = "relayinvalid" THEN [mp EXCEPT ![n] = @ \cup {c}] ELSE mp
          /\ q' = IF Mut = "relayinvalid" THEN Enq(n, c) ELSE q
          /\ ev' = ev \cup {"reject"}
          /\ UNCHANGED age
       ELSE
          /\ mp' = [mp EXCEPT ![n] = @ \cup {c}]
          /\ q' = Enq(n, c)
          /\ age' = Started(c)
          /\ UNCHANGED <<rej, ev>>
    /\ UNCHANGED <<heard, sent, par, srv, nxt, sh, ch, req, adv, budget, first, bad, unb, mrb>>

Rebroadcast(n, t) ==
    /\ Rebro /\ Mut # "norebro" /\ t \in unb[n]
    /\ q' = Enq(n, t)
    /\ q' # q
    /\ UNCHANGED <<mp, rej, orph, heard, sent, par, srv, nxt, sh, rq, ch, req, adv, budget, age, first, bad, ev, unb, mrb>>

ConfirmBlock(n, t) ==
    /\ t \in BlkTxs /\ t \in mp[n] /\ mrb[n] = {}
    /\ ~\E c \in mp[n] : Par[c] = t
    /\ ~\E o \in orph[n] : Par[o[1]] = t
    /\ mp' = [mp EXCEPT ![n] = @ \ {t}]
    /\ unb' = [unb EXCEPT ![n] = @ \ {t}]
    /\ srv' = [l \in HP |-> IF l[1] = n THEN srv[l] \ {t} ELSE srv[l]]
    /\ mrb' = [mrb EXCEPT ![n] = {t}]
    /\ UNCHANGED <<rej, orph, heard, sent, par, q, nxt, sh, rq, ch, req, adv, budget, age, first, bad, ev>>

AdvKeep == UNCHANGED <<sent, srv, nxt, sh, ch, req, adv, first, bad, unb, mrb>>

AdvInv(a, n, t) ==
    /\ budget > 0 /\ <<n, a>> \in HP /\ t \in adv
    /\ budget' = budget - 1
    /\ RecvInv(n, a, t)
    /\ UNCHANGED <<mp, rej, par, q, age, ev>>
    /\ AdvKeep

AdvTx(a, n, t) ==
    /\ budget > 0 /\ <<n, a>> \in HP /\ Origin[t] \in A
    /\ budget' = budget - 1
    /\ RecvTx(n, a, t)
    /\ AdvKeep

AdvNotfound(a, n, t) ==
    /\ budget > 0 /\ <<n, a>> \in HP /\ St(n, a, t) = "Q"
    /\ budget' = budget - 1
    /\ rq' = Complete(rq, n, a, t)
    /\ ev' = ev \cup {"notfound"}
    /\ UNCHANGED <<mp, rej, orph, heard, par, q, age>>
    /\ AdvKeep

AdvGetData(a, n, t) ==
    /\ AdvGD /\ budget > 0 /\ <<n, a>> \in HP
    /\ t \in mp[n] \cup mrb[n]
    /\ budget' = budget - 1
    /\ LET serve == CanServe(n, a, t) IN
       /\ unb' = IF serve THEN [unb EXCEPT ![n] = @ \ {t}] ELSE unb
       /\ adv' = IF serve THEN adv \cup {t} ELSE adv
       /\ bad' = IF serve /\ t \in mp[n] /\ t \notin srv[<<n, a>>] /\ t \notin mrb[n]
                 THEN bad \cup {"unannounced"} ELSE bad
       /\ ev' = ev \cup {IF ~serve THEN "advnotfound"
                         ELSE IF t \in mrb[n] THEN "advblocktx"
                         ELSE "advtx"}
    /\ UNCHANGED <<mp, rej, orph, heard, sent, par, q, srv, nxt, sh, rq, ch, req, age, first, mrb>>

Urgent ==
    \/ \E l \in HL : ch[l] # {}
    \/ \E l \in HP : Due(l)
    \/ \E x \in Tri : Requestable(rq, x[1], x[2], x[3])
    \/ \E x \in Tri : Mut # "noexpire" /\ rq[x] = Q0
    \/ \E n \in H : \E c \in OrphIds(n) : Mut # "noreconsider" /\ Par[c] \in mp[n]

Dec(x) == IF x > 0 THEN x - 1 ELSE x

Tick ==
    /\ ~Urgent
    /\ nxt' = [l \in HP |-> Dec(nxt[l])]
    /\ sh' = [n \in H |-> Dec(sh[n])]
    /\ rq' = [x \in Tri |-> [rq[x] EXCEPT !.c = Dec(@)]]
    /\ age' = [t \in Txs |-> IF age[t] >= 0 /\ ~Delivered(t) /\ age[t] < AgeMax THEN age[t] + 1 ELSE age[t]]
    /\ UNCHANGED <<mp, rej, orph, heard, sent, par, q, srv, ch, req, adv, budget, first, bad, ev, unb, mrb>>

Honest ==
    \/ \E n \in H, t \in Txs : Inject(n, t) \/ ConfirmBlock(n, t)
    \/ \E l \in HL : \E x \in ch[l] : Recv(l[1], l[2], x)
    \/ \E l \in HP : SendMsgs(l[1], l[2])
    \/ \E n \in H, c \in Txs : Reconsider(n, c) \/ Rebroadcast(n, c)

Adversary ==
    \E a \in A, n \in H, t \in Txs : AdvInv(a, n, t) \/ AdvTx(a, n, t) \/ AdvNotfound(a, n, t) \/ AdvGetData(a, n, t)

Next == Honest \/ Adversary \/ Tick

Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ WF_vars(Honest) /\ WF_vars(Tick) /\ \A n \in H, t \in Txs : WF_vars(Rebroadcast(n, t))

-----------------------------------------------------------------------------
TypeOK ==
    /\ mp \in [H -> SUBSET Txs]
    /\ rej \in [H -> SUBSET Txs]
    /\ orph \in [H -> SUBSET (Txs \X Nodes)]
    /\ heard \in [HP -> SUBSET Txs]
    /\ sent \in [HP -> SUBSET Txs]
    /\ par \in [HP -> SUBSET Txs]
    /\ q \in [HP -> SUBSET Txs]
    /\ srv \in [HP -> SUBSET Txs]
    /\ nxt \in [HP -> -1..(Kin + Kout)]
    /\ sh \in [H -> 0..Kin]
    /\ rq \in [Tri -> [s : {"-", "W", "Q", "C"}, c : 0..Cmax]]
    /\ ch \in [HL -> SUBSET Msg]
    /\ req \in [H -> SUBSET (Nodes \X Txs)]
    /\ adv \subseteq Txs
    /\ budget \in 0..Budget
    /\ age \in [Txs -> -1..AgeMax]
    /\ first \in [Txs -> H \cup {None}]
    /\ bad \subseteq {"dupinv", "echo", "invalid", "fee", "dupmsg", "dupreq", "reqhave", "unannounced"}
    /\ ev \subseteq {"reject", "orphan", "notfound", "hnotfound", "expire", "miss", "advtx", "advnotfound", "advblocktx"}
    /\ unb \in [H -> SUBSET Txs]
    /\ mrb \in [H -> SUBSET Txs]

NoInvalidRelay == "invalid" \notin bad /\ \A n \in H : mp[n] \cap Bad = {}
InvOnce == "dupinv" \notin bad /\ "dupmsg" \notin bad
NoEcho == "echo" \notin bad
ReqOnce == "dupreq" \notin bad /\ "reqhave" \notin bad
NoFee == "fee" \notin bad
OneInFlight == \A n \in H, t \in Txs : Cardinality({p \in Peers(n) : St(n, p, t) = "Q"}) <= 1
Lat == LET S == {age[t] : t \in Txs} IN CHOOSE x \in S : \A y \in S : y <= x
DelayBound == Lat <= Bound
HonestServes == "hnotfound" \notin ev
NoUnannouncedServe == "unannounced" \notin bad

Delivery == \A t \in Txs \ Bad : (age[t] >= 0) ~> Delivered(t)

WNoDeliver == \A t \in Txs : age[t] >= 0 => ~Delivered(t) \/ Cardinality({n \in H : t \in mp[n]}) < Cardinality(H)
WNoOrphan == "orphan" \notin ev
WNoReject == "reject" \notin ev
WNoExpire == "expire" \notin ev
WNoNotfound == "notfound" \notin ev
WOriginNotFirst == \A t \in Txs : first[t] # Origin[t]
WOriginFirst == \A t \in Txs : first[t] \in {None, Origin[t]}
WNoMiss == "miss" \notin ev
WNoAdvTx == "advtx" \notin ev
WNoAdvNotfound == "advnotfound" \notin ev
WNoAdvBlockTx == "advblocktx" \notin ev

MaxInvQueued == Cardinality({x \in HP \X Txs : x[2] \in q[x[1]]})
MaxOrphanHeld == Cardinality({x \in H \X Txs : x[2] \in OrphIds(x[1])})
MaxOrphanEntries == Cardinality({x \in H \X Txs \X Nodes : <<x[2], x[3]>> \in orph[x[1]]})
MaxSent == Cardinality({x \in HP \X Txs : x[2] \in sent[x[1]]})
MaxHeard == Cardinality({x \in HP \X Txs : x[2] \in heard[x[1]]})
MaxInFlight == Cardinality({x \in Tri : rq[x].s = "Q"})
MaxChannelMsgs == Cardinality({x \in HL \X Msg : x[2] \in ch[x[1]]})
MaxRequested == Cardinality({x \in H \X Nodes \X Txs : <<x[2], x[3]>> \in req[x[1]]})

=============================================================================
