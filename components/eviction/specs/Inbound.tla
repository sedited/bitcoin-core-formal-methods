------------------------------ MODULE Inbound ------------------------------
EXTENDS Naturals, FiniteSets, Sequences, TLC, Util

CONSTANTS Peers, Honest, HAtt, Dom, PeerSeq, Keys, Attack, MaxIn,
          KNet, KPing, KTx, KBro, KBlk,
          NoBanOn, OutOn, NetOn, PingOn, TxOn, BroOn, BlkOn, RatioOn, NetRatioOn, PreferOn,
          TxCap, TxCapOn, TxRelayOn

VARIABLES att, order, pos, key, ph, res, e0, rin, rnet, rest, newp, gone, trig
vars == <<att, order, pos, key, ph, res, e0, rin, rnet, rest, newp, gone, trig>>

Attackers == Peers \ Honest
A(c) == att[c]
PosOf(o) == [c \in Range(o) |-> CHOOSE i \in DOMAIN o : o[i] = c]
Conn(c) == pos[c]
Fix(r, p) == [r EXCEPT !.ng = IF @ = 0 THEN PosOf(PeerSeq)[p] ELSE @,
                       !.ping = IF @ = 0 THEN Len(PeerSeq) + 1 - PosOf(PeerSeq)[p] ELSE @]

NgLess(a, b) == key[A(a).ng] < key[A(b).ng]
PingLess(a, b) == A(a).ping > A(b).ping
TxLess(a, b) ==
    IF A(a).tx # A(b).tx THEN A(a).tx < A(b).tx
    ELSE IF A(a).relay # A(b).relay THEN A(b).relay
    ELSE IF A(a).bloom # A(b).bloom THEN A(a).bloom
    ELSE Conn(a) > Conn(b)
BroLess(a, b) ==
    IF A(a).relay # A(b).relay THEN A(a).relay
    ELSE IF A(a).blk # A(b).blk THEN A(a).blk < A(b).blk
    ELSE IF A(a).rel # A(b).rel THEN A(b).rel
    ELSE Conn(a) > Conn(b)
BlkLess(a, b) ==
    IF A(a).blk # A(b).blk THEN A(a).blk < A(b).blk
    ELSE IF A(a).rel # A(b).rel THEN A(b).rel
    ELSE Conn(a) > Conn(b)
TimeLess(a, b) == Conn(a) > Conn(b)
BroPred(c) == ~A(c).relay /\ A(c).rel

LastK(C, L(_, _), k) ==
    LET m == Min(k, Cardinality(C))
        Gt(x) == Cardinality({y \in C : L(x, y)})
        Ge(x) == Cardinality({y \in C : ~L(y, x)})
        sure == {x \in C : Ge(x) <= m}
        maybe == {x \in C : Gt(x) < m} \ sure
    IN {sure \cup T : T \in {T \in SUBSET maybe : Cardinality(T) = m - Cardinality(sure)}}

TopK(C, L(_, _), k) == {x \in C : Cardinality({y \in C : L(x, y)}) < k}

Classes == <<[loc |-> FALSE, id |-> "cjdns"], [loc |-> FALSE, id |-> "i2p"],
             [loc |-> TRUE, id |-> "max"], [loc |-> FALSE, id |-> "onion"]>>
In(c, n) == IF n.loc THEN A(c).local ELSE A(c).net = n.id
NTLess(n, a, b) ==
    IF n.loc /\ A(a).local # A(b).local THEN A(b).local
    ELSE IF (A(a).net = n.id) # (A(b).net = n.id) THEN A(b).net = n.id
    ELSE Conn(a) > Conn(b)

RECURSIVE SSort(_)
SSort(s) ==
    IF s = <<>> THEN <<>>
    ELSE LET i == CHOOSE i \in DOMAIN s : \A j \in DOMAIN s :
                      /\ (j < i => s[j].count > s[i].count)
                      /\ (j > i => s[j].count >= s[i].count)
         IN <<s[i]>> \o SSort([j \in 1..(Len(s) - 1) |-> IF j < i THEN s[j] ELSE s[j + 1]])

RECURSIVE Inner(_, _, _, _, _, _, _)
Inner(C, nets, i, ppn, np, any, maxp) ==
    IF i > Len(nets) THEN [c |-> C, nets |-> nets, np |-> np, any |-> any]
    ELSE IF nets[i].count = 0 THEN Inner(C, nets, i + 1, ppn, np, any, maxp)
    ELSE LET n == nets[i]
             rem == {x \in TopK(C, LAMBDA a, b : NTLess(n, a, b), ppn) : In(x, n)}
             d == Cardinality(rem)
         IN IF d = 0 THEN Inner(C, nets, i + 1, ppn, np, any, maxp)
            ELSE IF np + d >= maxp THEN [c |-> C \ rem, nets |-> nets, np |-> np + d, any |-> TRUE]
            ELSE Inner(C \ rem, [nets EXCEPT ![i].count = @ - d], i + 1, ppn, np + d, TRUE, maxp)

RECURSIVE Outer(_, _, _, _)
Outer(C, nets, np, maxp) ==
    IF np >= maxp THEN [c |-> C, np |-> np]
    ELSE LET nn == Cardinality({i \in DOMAIN nets : nets[i].count > 0})
         IN IF nn = 0 THEN [c |-> C, np |-> np]
            ELSE LET r == Inner(C, nets, 1, Max((maxp - np) \div nn, 1), np, FALSE, maxp)
                 IN IF ~r.any THEN [c |-> r.c, np |-> r.np] ELSE Outer(r.c, r.nets, r.np, maxp)

Ratio(C) ==
    LET total == Cardinality(C) \div 2
        maxp == IF NetRatioOn THEN total \div 2 ELSE 0
        nets == SSort([i \in 1..4 |-> [loc |-> Classes[i].loc, id |-> Classes[i].id,
                                       count |-> Cardinality({c \in C : In(c, Classes[i])})]])
        r == Outer(C, nets, 0, maxp)
        keep == TopK(r.c, TimeLess, total - r.np)
    IN [rest |-> r.c \ keep, net |-> C \ r.c]

Young(S) == CHOOSE c \in S : \A d \in S : Conn(d) <= Conn(c)
Oldest(S) == CHOOSE c \in S : \A d \in S : Conn(c) <= Conn(d)
Final(C, pref) == IF pref /\ \E c \in C : A(c).pref THEN {c \in C : A(c).pref} ELSE C
Grp(F, g) == {c \in F : A(c).ng = g}
Pick(C) ==
    LET F == Final(C, PreferOn)
        G == {A(c).ng : c \in F}
        Better(g, h) == \/ Cardinality(Grp(F, g)) > Cardinality(Grp(F, h))
                        \/ /\ Cardinality(Grp(F, g)) = Cardinality(Grp(F, h))
                           /\ Conn(Young(Grp(F, g))) > Conn(Young(Grp(F, h)))
        best == CHOOSE g \in G : \A h \in G \ {g} : Better(g, h)
    IN Young(Grp(F, best))

Eligible == {c \in Range(order) : A(c).inb /\ ~A(c).noban}
TxEligible(a, t) == {c \in Eligible : A(c).relay /\ ~(t = "ver" /\ c = a)}
K(on, k) == IF on THEN k ELSE 0
Def == CHOOSE r \in Dom : TRUE

Evict ==
    /\ ph = "start"
    /\ LET C0 == {c \in Range(order) : /\ (NoBanOn => ~A(c).noban) /\ (OutOn => A(c).inb)
                                        /\ (TxRelayOn /\ trig # "conn" => A(c).relay)
                                        /\ ~(TxRelayOn /\ trig = "ver" /\ c = newp)}
       IN \E S1 \in LastK(C0, NgLess, K(NetOn, KNet)) :
          LET C1 == C0 \ S1 IN
          \E S2 \in LastK(C1, PingLess, K(PingOn, KPing)) :
          LET C2 == C1 \ S2 IN
          \E S3 \in LastK(C2, TxLess, K(TxOn, KTx)) :
          LET C3 == C2 \ S3 IN
          \E S4 \in LastK(C3, BroLess, K(BroOn, KBro)) :
          LET C4 == C3 \ {x \in S4 : BroPred(x)} IN
          \E S5 \in LastK(C4, BlkLess, K(BlkOn, KBlk)) :
          LET C5 == C4 \ S5
              R == IF RatioOn THEN Ratio(C5) ELSE [rest |-> C5, net |-> {}]
          IN /\ rin' = C5
             /\ rnet' = R.net
             /\ rest' = R.rest
             /\ res' = IF R.rest = {} THEN "none" ELSE Pick(R.rest)
             /\ ph' = "done"
    /\ UNCHANGED <<att, order, pos, key, e0, newp, gone, trig>>

Arrive(a) ==
    /\ Attack /\ ph = "idle" /\ a \in Attackers /\ a \notin Range(order)
    /\ \E r \in Dom : att' = [att EXCEPT ![a] = r]
    /\ IF Len(order) < MaxIn
       THEN /\ order' = Append(order, a)
            /\ pos' = PosOf(order')
            /\ UNCHANGED <<ph, newp, e0>>
       ELSE /\ ph' = "start" /\ newp' = a /\ e0' = Eligible
            /\ UNCHANGED <<order, pos>>
    /\ UNCHANGED <<key, res, rin, rnet, rest, gone, trig>>

TxFull(a) ==
    /\ Attack /\ TxCapOn /\ ph = "idle" /\ a \in Attackers /\ a \in Range(order)
    /\ A(a).inb /\ A(a).relay
    /\ Cardinality({c \in Range(order) : A(c).inb /\ A(c).relay}) > TxCap
    /\ \E t \in {"ver", "filt"} : /\ trig' = t
                                  /\ e0' = TxEligible(a, t)
    /\ ph' = "start" /\ newp' = a
    /\ UNCHANGED <<att, order, pos, key, res, rin, rnet, rest, gone>>

Update(a) ==
    /\ Attack /\ ph = "idle" /\ a \in Attackers /\ a \in Range(order)
    /\ \E r \in Dom : /\ r # att[a]
                      /\ r.ng = att[a].ng /\ r.net = att[a].net /\ r.local = att[a].local
                      /\ r.inb = att[a].inb /\ r.noban = att[a].noban
                      /\ r.pref = att[a].pref /\ r.rel = att[a].rel /\ (att[a].relay => r.relay)
                      /\ r.ping <= att[a].ping /\ r.tx >= att[a].tx /\ r.blk >= att[a].blk
                      /\ att' = [att EXCEPT ![a] = r]
    /\ UNCHANGED <<order, pos, key, ph, res, e0, rin, rnet, rest, newp, gone, trig>>

Leave(a) ==
    /\ Attack /\ ph = "idle" /\ a \in Attackers /\ a \in Range(order)
    /\ order' = Remove(order, a)
    /\ pos' = PosOf(order')
    /\ att' = [att EXCEPT ![a] = Def]
    /\ UNCHANGED <<key, ph, res, e0, rin, rnet, rest, newp, gone, trig>>

Apply ==
    /\ Attack /\ ph = "done"
    /\ LET out == IF trig # "conn" /\ res = "none" THEN newp ELSE res
       IN /\ order' = IF trig = "conn"
                      THEN (IF res = "none" THEN order ELSE Append(Remove(order, res), newp))
                      ELSE Remove(order, out)
          /\ att' = IF out \in Attackers THEN [att EXCEPT ![out] = Def] ELSE att
    /\ pos' = PosOf(order')
    /\ gone' = IF res \in Honest THEN gone \cup {res} ELSE gone
    /\ ph' = "idle" /\ newp' = "none" /\ res' = "none" /\ trig' = "conn"
    /\ e0' = {} /\ rin' = {} /\ rnet' = {} /\ rest' = {}
    /\ UNCHANGED key

Init ==
    /\ IF Attack
       THEN /\ att = [p \in Peers |-> IF p \in Honest THEN HAtt[p] ELSE Def]
            /\ ph = "idle"
       ELSE /\ \E f \in [Peers -> Dom] : att = [p \in Peers |-> Fix(f[p], p)]
            /\ ph = "start"
    /\ order = PeerSeq
    /\ pos = PosOf(PeerSeq)
    /\ key \in Keys
    /\ e0 = IF Attack THEN {} ELSE {c \in Peers : att[c].inb /\ ~att[c].noban}
    /\ res = "none" /\ rin = {} /\ rnet = {} /\ rest = {} /\ newp = "none" /\ gone = {}
    /\ trig = "conn"

Next == Evict \/ Apply \/ \E a \in Attackers : Arrive(a) \/ TxFull(a) \/ Update(a) \/ Leave(a)
Spec == Init /\ [][Next]_vars

Done == ph = "done" /\ res # "none"
Others(L(_, _)) == Cardinality({c \in e0 \ {res} : ~L(c, res)})
TotalR == Cardinality(rin) \div 2
MaxP == TotalR \div 2
Disadv(c) == \E i \in 1..4 : In(c, Classes[i])
Present == {i \in 1..4 : \E c \in rin : In(c, Classes[i])}

NotProtectedKind == Done => A(res).inb /\ ~A(res).noban
NetTopK == Done => Others(NgLess) >= KNet
PingTopK == Done => Others(PingLess) >= KPing
TxTopK == Done => Others(TxLess) >= KTx
BroTopK == Done /\ BroPred(res) => Others(BroLess) >= KBro
BlkTopK == Done => Others(BlkLess) >= KBlk
NoneWhenFew == ph = "done" /\ Cardinality(e0) <= KNet + KPing + KTx + KBlk => res = "none"
EvictWhenMany == ph = "done" /\ Cardinality(e0) > KNet + KPing + KTx + KBro + KBlk => res # "none"
RatioHalf == ph = "done" => Cardinality(rin \ rest) = TotalR
NetCap == ph = "done" => Cardinality(rnet) <= MaxP
NetFill == ph = "done" => Cardinality(rnet) = Min(MaxP, Cardinality({c \in rin : Disadv(c)}))
ShareFloor ==
    ph = "done" /\ Present # {} =>
        \A i \in Present : Cardinality({c \in rnet : In(c, Classes[i])})
                           >= Min(Cardinality({c \in rin : In(c, Classes[i])}), MaxP \div Cardinality(Present))
OldestSafe == Done /\ Cardinality(rin) >= 2 => res # Oldest(rin)
PreferRespected == Done /\ (\E c \in rest : A(c).pref) => A(res).pref
PickRule ==
    Done => LET F == Final(rest, TRUE)
                g == A(res).ng
            IN /\ res \in F
               /\ res = Young(Grp(F, g))
               /\ \A c \in F : Cardinality(Grp(F, A(c).ng)) <= Cardinality(Grp(F, g))

PingSafe == {h \in Honest : /\ \A r \in Dom : HAtt[h].ping < r.ping
                            /\ Cardinality({g \in Honest \ {h} : HAtt[g].ping <= HAtt[h].ping}) < KPing}
PingSafeKept == gone \cap PingSafe = {}
SomeHonest == Honest # {} => Honest \ gone # {}
AllHonestStay == gone = {}
TxOnlyRelay == Done /\ trig # "conn" => A(res).relay /\ ~(trig = "ver" /\ res = newp)
NoTxEvict == ~(ph = "done" /\ trig # "conn" /\ res \in Honest)
NoEvict == ~Done
NoRatioNet == ~(ph = "done" /\ rnet # {})
NoPrefPick == ~(Done /\ (\E c \in rest : A(c).pref) /\ (\E c \in rest : ~A(c).pref))
NoTieBreak == ~(Done /\ \E c \in Final(rest, PreferOn) : c # res /\ A(c).ng # A(res).ng
                     /\ Cardinality(Grp(Final(rest, PreferOn), A(c).ng)) = Cardinality(Grp(Final(rest, PreferOn), A(res).ng)))
TxOverCap == Cardinality({c \in Range(order) : A(c).inb /\ A(c).relay}) > TxCap
TxCapEnforceable ==
    (ph = "idle" /\ TxOverCap /\ \E a \in Attackers : a \in Range(order) /\ A(a).inb /\ A(a).relay)
        => \E a \in Attackers : ENABLED TxFull(a)

Vals(f) == {r[f] : r \in Dom} \cup {HAtt[h][f] : h \in Honest}
AttT == [ng : Vals("ng") \cup 1..Len(PeerSeq), ping : Vals("ping") \cup 1..Len(PeerSeq), tx : Vals("tx"),
         blk : Vals("blk"), relay : BOOLEAN, rel : BOOLEAN, bloom : BOOLEAN, local : BOOLEAN,
         net : {"ipv4", "onion", "i2p", "cjdns"}, noban : BOOLEAN, inb : BOOLEAN, pref : BOOLEAN]
TypeOK ==
    /\ att \in [Peers -> AttT]
    /\ order \in Seq(Peers)
    /\ pos \in [Range(order) -> 1..MaxIn]
    /\ key \in Keys
    /\ ph \in {"idle", "start", "done"}
    /\ res \in Peers \cup {"none"}
    /\ e0 \subseteq Peers
    /\ rin \subseteq Peers
    /\ rnet \subseteq Peers
    /\ rest \subseteq Peers
    /\ newp \in Peers \cup {"none"}
    /\ gone \subseteq Honest
    /\ trig \in {"conn", "ver", "filt"}
    /\ Len(order) <= MaxIn
=============================================================================
