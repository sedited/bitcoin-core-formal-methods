------------------------------ MODULE MsgFlow ------------------------------
EXTENDS Integers, Sequences, FiniteSets, Util

CONSTANTS N, Adv, RB, SB, Chunk, Room, AB, AMsgs, HS, CorePeer, RBP, SBP, Big, WB, WN, OMax, TO, Mut, TM, TT, PI, HC, K,
          FA, QW, FN, FM, FS, TS, Q, HD, SW, SN, ER, RC, ML

P == 1..N
Scripts == [none |-> <<>>, gp |-> <<"gb", "p">>, pp |-> <<"p", "p">>, gpo |-> <<"o", "gb", "p">>,
            bulk |-> <<"gbbb", "L", "L">>, gl |-> <<"gb", "L", "L", "L">>,
            s2 |-> <<"gb", "gb">>, s4 |-> <<"gb", "gb", "gb", "gb">>]
Script == Scripts[HS]
Hon == P \ Adv
Core(p) == CorePeer /\ p \in Hon

GI == [gb |-> <<"b">>, gn |-> <<"n">>, gbb |-> <<"b", "b">>, gnb |-> <<"n", "b">>, gbn |-> <<"b", "n">>,
       gnn |-> <<"n", "n">>, gnnb |-> <<"n", "n", "b">>, gbbb |-> <<"b", "b", "b">>]
IsG(m) == m \in DOMAIN GI
Items(m) == IF IsG(m) THEN GI[m] ELSE <<>>
Size(m) == IF m = "L" THEN Big ELSE 1
W(o) == CASE o = "B" -> WB [] o = "N" -> WN [] o = "S" -> SW [] OTHER -> 0
InMsgs == AMsgs \cup {Script[i] : i \in DOMAIN Script}
MaxSz == IF "L" \in InMsgs THEN Big ELSE 1
GIMax == LET S == {Len(Items(m)) : m \in InMsgs} IN CHOOSE x \in S : \A y \in S : y <= x
HasN == \E m \in InMsgs : \E i \in DOMAIN Items(m) : Items(m)[i] = "n"
HasB == \E m \in InMsgs : \E i \in DOMAIN Items(m) : Items(m)[i] = "b"

RECURSIVE SumS(_), SumW(_), Lead(_)
SumS(s) == IF s = <<>> THEN 0 ELSE Size(Head(s)) + SumS(Tail(s))
SumW(s) == IF s = <<>> THEN 0 ELSE W(Head(s)) + SumW(Tail(s))
Lead(s) == IF s # <<>> /\ Head(s) = "n" THEN 1 + Lead(Tail(s)) ELSE 0
Drop(s, k) == SubSeq(s, k + 1, Len(s))

RPause(x) == CASE Mut = "recvge" -> x >= RB [] Mut = "recvoff" -> x > RB + 1 [] OTHER -> x > RB
SPause(x) == IF Mut = "sendge" THEN x >= SB ELSE x > SB

VARIABLES wire, q, pr, gd, orp, ow, sq, kb, pq, ps, disc, sent, todo, np, aw, pss, ls, lr, pa, pn, pk, hd, pc, bw, mb, hw, hp, sp, rs, rc, tpc, sr
vars == <<wire, q, pr, gd, orp, ow, sq, kb, pq, ps, disc, sent, todo, np, aw, pss, ls, lr, pa, pn, pk, hd, pc, bw, mb, hw, hp, sp, rs, rc, tpc, sr>>

Push(L, o) ==
    LET s1 == Append(L.sq, o)
        k == Min(Len(s1), Room - Len(L.kb))
    IN IF L.sq = <<>>
       THEN [L EXCEPT !.sq = Drop(s1, k), !.kb = @ \o SubSeq(s1, 1, k), !.ps = SPause(SumW(Drop(s1, k)))]
       ELSE [L EXCEPT !.sq = s1, !.ps = @ \/ SPause(SumW(s1))]

PGD(L) ==
    LET pz == L.ps /\ Mut # "nogdpause"
        k == IF pz THEN 0 ELSE Lead(L.gd)
        r1 == Drop(L.gd, k)
        L0 == IF FN /\ k > 0 THEN Push([L EXCEPT !.gd = r1], "N") ELSE [L EXCEPT !.gd = r1]
        blk == r1 # <<>> /\ ~pz /\ ~(FN /\ L0.ps)
        L1 == [L0 EXCEPT !.gd = IF blk THEN Tail(r1) ELSE r1]
        L2 == IF blk /\ Head(r1) = "b" THEN Push(L1, "B") ELSE L1
    IN IF k > 0 /\ ~FN THEN Push(L2, "N") ELSE L2

Poll(L) ==
    LET m == Head(L.q)
        L1 == [L EXCEPT !.q = Tail(@), !.pr = RPause(SumS(Tail(L.q))), !.np = @ + 1, !.par = @ \/ m = "r"]
    IN CASE IsG(m) -> PGD([L1 EXCEPT !.gd = @ \o Items(m)])
         [] m = "p" -> Push(L1, "P")
         [] m = "o" -> [L1 EXCEPT !.orp = Min(@ + 1, OMax)]
         [] m = "q" -> [L1 EXCEPT !.pn = FALSE]
         [] OTHER -> L1

RECURSIVE PollAll(_)
PollAll(L) == IF L.q # <<>> /\ ~L.ps /\ L.gd = <<>> THEN PollAll(Poll(L)) ELSE L

PM(L) ==
    LET L1 == IF L.gd # <<>> THEN PGD(L) ELSE L
        po == L1.ow > 0
        L2 == IF po THEN [L1 EXCEPT !.ow = @ - 1] ELSE L1
    IN IF po \/ (L2.gd # <<>> /\ Mut # "gdpoll") \/ L2.ps \/ L2.q = <<>> THEN L2
       ELSE IF Mut = "allmsgs" THEN PollAll(Poll(L2)) ELSE Poll(L2)

Loc(p) == [q |-> q[p], pr |-> pr[p], gd |-> gd[p], sq |-> sq[p], kb |-> kb[p], ps |-> ps[p], orp |-> orp[p],
           ow |-> ow[p], np |-> np[p], pn |-> pn[p], par |-> FALSE]

Pollable(h) == ~disc[h] /\ q[h] # <<>> /\ ~ps[h]

PauseDue(p) == Mut # "nosendpause" /\ ps[p] /\ (IF Mut = "pausege" THEN pss[p] >= TT ELSE pss[p] > TT)
PDue(p) == PauseDue(p) \/ (FS /\ ps[p] /\ ls[p] > TS) \/ (FM /\ pr[p] /\ ps[p] /\ ls[p] > TS /\ lr[p] > TS)
Due(a) == ~disc[a] /\ (PDue(a) \/ ls[a] > TT \/ lr[a] > TT \/ (pn[a] /\ pa[a] > TT))
Dz(p) == IF p \in Adv THEN Due(p) ELSE Q /\ ~disc[p] /\ PDue(p)

NoDue == ~TM \/ \A p \in P : ~Dz(p)

CanRead(h) == ~disc[h] /\ kb[h] # <<>> /\ (Core(h) => ~(SumW(pq[h]) > RBP))
CanProc(h) == ~disc[h] /\ Core(h) /\ pq[h] # <<>> /\ ~(SumS(wire[h]) > SBP)
CanAct(h) == CanRead(h) \/ CanProc(h)
NodeIdle == \A p \in P : ~disc[p] => /\ ~(sq[p] # <<>> /\ Len(kb[p]) < Room) /\ (pr[p] \/ wire[p] = <<>>) /\ ow[p] = 0
                                    /\ (ps[p] \/ (gd[p] = <<>> /\ q[p] = <<>>))

SendReset(p) == ps'[p] /\ ((~ps[p] /\ (~FA \/ bw[p] >= QW)) \/ (Mut = "partialreset" /\ Len(kb'[p]) > Len(kb[p])))

Timers ==
    /\ sr' = [p \in P |-> SendReset(p)]
    /\ IF ~TM THEN UNCHANGED <<pss, ls, lr, hd, pc, bw, mb, hw, hp>>
       ELSE /\ pss' = [p \in P |-> IF sr'[p] THEN 0 ELSE pss[p]]
            /\ ls' = [p \in P |-> IF Len(kb'[p]) > Len(kb[p]) THEN 0 ELSE ls[p]]
            /\ lr' = [p \in P |-> IF Len(q'[p]) > Len(q[p]) THEN 0 ELSE lr[p]]
            /\ hd' = [p \in P |-> IF pr'[p] \/ ps'[p] THEN hd[p] ELSE 0]
            /\ pc' = [p \in P |-> IF ps'[p] THEN pc[p] ELSE 0]
            /\ bw' = IF FA THEN [p \in P |-> IF ps'[p] THEN 0 ELSE bw[p]] ELSE bw
            /\ mb' = IF Q THEN [p \in P |-> IF pr'[p] /\ ps'[p] /\ ~(Len(kb'[p]) < Len(kb[p]) \/ Len(pq'[p]) < Len(pq[p]))
                                           THEN mb[p] ELSE 0] ELSE mb
            /\ hw' = IF HD > 0 THEN [p \in P |-> IF Len(kb'[p]) < Len(kb[p]) THEN 0 ELSE hw[p]] ELSE hw
            /\ hp' = IF HD > 0 THEN [p \in P |-> IF Len(pq'[p]) < Len(pq[p]) THEN 0 ELSE hp[p]] ELSE hp

Init ==
    /\ wire = [p \in P |-> <<>>]
    /\ q = [p \in P |-> <<>>]
    /\ pr = [p \in P |-> FALSE]
    /\ gd = [p \in P |-> <<>>]
    /\ orp = [p \in P |-> 0]
    /\ ow = [p \in P |-> 0]
    /\ sq = [p \in P |-> <<>>]
    /\ kb = [p \in P |-> <<>>]
    /\ pq = [p \in P |-> <<>>]
    /\ ps = [p \in P |-> FALSE]
    /\ disc = [p \in P |-> FALSE]
    /\ sent = [p \in P |-> 0]
    /\ todo = P
    /\ np = [p \in P |-> 0]
    /\ aw = [p \in P |-> 0]
    /\ pss = [p \in P |-> 0]
    /\ ls = [p \in P |-> 0]
    /\ lr = [p \in P |-> 0]
    /\ pa = [p \in P |-> IF TM THEN TT + 1 ELSE 0]
    /\ pn = [p \in P |-> FALSE]
    /\ pk = [p \in P |-> FALSE]
    /\ hd = [p \in P |-> 0]
    /\ pc = [p \in P |-> 0]
    /\ bw = [p \in P |-> IF FA THEN QW ELSE 0]
    /\ mb = [p \in P |-> 0]
    /\ hw = [p \in P |-> 0]
    /\ hp = [p \in P |-> 0]
    /\ sp = [p \in P |-> 0]
    /\ rs = [p \in P |-> FALSE]
    /\ rc = [p \in P |-> 0]
    /\ tpc = [p \in P |-> 0]
    /\ sr = [p \in P |-> FALSE]

MHTurn(p) ==
    /\ p \in todo
    /\ todo' = todo \ {p}
    /\ UNCHANGED <<sp, rs, rc, tpc>>
    /\ IF disc[p] THEN UNCHANGED <<wire, q, pr, gd, orp, ow, sq, kb, pq, ps, disc, sent, np, aw, pn, pk, pa>>
       ELSE LET R == PM(Loc(p))
                k == R.np - np[p]
                o1 == IF R.par THEN [h \in P |-> IF h = p THEN 0 ELSE ow[h] + orp[h]] ELSE ow
                served == R.np > np[p] \/ R.gd # gd[p] \/ R.ow < ow[p]
            IN /\ q' = [q EXCEPT ![p] = R.q]
               /\ pr' = [pr EXCEPT ![p] = R.pr]
               /\ gd' = [gd EXCEPT ![p] = R.gd]
               /\ sq' = [sq EXCEPT ![p] = R.sq]
               /\ kb' = [kb EXCEPT ![p] = R.kb]
               /\ ps' = [ps EXCEPT ![p] = R.ps]
               /\ orp' = IF R.par THEN [h \in P |-> 0] ELSE [orp EXCEPT ![p] = R.orp]
               /\ ow' = IF R.par THEN [o1 EXCEPT ![p] = R.ow + R.orp] ELSE [ow EXCEPT ![p] = R.ow]
               /\ np' = [np EXCEPT ![p] = R.np]
               /\ pn' = [pn EXCEPT ![p] = R.pn]
               /\ aw' = [h \in P |->
                           IF h \notin Hon THEN 0
                           ELSE IF h = p THEN (IF served \/ ~Pollable(h) THEN 0 ELSE aw[h])
                           ELSE IF ~Pollable(h) THEN 0
                           ELSE IF p \in Adv THEN aw[h] + k ELSE aw[h]]
               /\ UNCHANGED <<wire, pq, disc, sent, pk, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

NewRound ==
    /\ todo = {}
    /\ todo' = {p \in P : ~disc[p]}
    /\ np' = [p \in P |-> 0]
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, sq, kb, pq, ps, disc, sent, aw, pn, pk, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

SockSend(p) ==
    /\ ~disc[p] /\ sq[p] # <<>> /\ Len(kb[p]) < Room
    /\ LET k == Min(Len(sq[p]), Room - Len(kb[p])) IN
       /\ sq' = [sq EXCEPT ![p] = Drop(@, k)]
       /\ kb' = [kb EXCEPT ![p] = @ \o SubSeq(sq[p], 1, k)]
       /\ ps' = [ps EXCEPT ![p] = SPause(SumW(Drop(sq[p], k)))]
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, pq, disc, sent, todo, np, aw, pn, pk, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

SockRecv(p, j) ==
    /\ ~disc[p] /\ ~pr[p] /\ ~(sq[p] # <<>> /\ Len(kb[p]) < Room)
    /\ j <= Len(wire[p]) /\ SumS(SubSeq(wire[p], 2, j)) < Chunk
    /\ q' = [q EXCEPT ![p] = @ \o SubSeq(wire[p], 1, j)]
    /\ wire' = [wire EXCEPT ![p] = Drop(@, j)]
    /\ pr' = [pr EXCEPT ![p] = RPause(SumS(q'[p]))]
    /\ UNCHANGED <<gd, orp, ow, sq, kb, pq, ps, disc, sent, todo, np, aw, pn, pk, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

PeerRead(p) ==
    /\ ~disc[p] /\ kb[p] # <<>>
    /\ Core(p) => ~(SumW(pq[p]) > RBP)
    /\ kb' = [kb EXCEPT ![p] = Tail(@)]
    /\ pq' = IF Core(p) THEN [pq EXCEPT ![p] = Append(@, Head(kb[p]))] ELSE pq
    /\ pk' = IF TM /\ Head(kb[p]) = "I" THEN [pk EXCEPT ![p] = TRUE] ELSE pk
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, sq, ps, disc, sent, todo, np, aw, pn, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

PeerProc(p) ==
    /\ Core(p) /\ ~disc[p] /\ pq[p] # <<>> /\ ~(SumS(wire[p]) > SBP)
    /\ pq' = [pq EXCEPT ![p] = Tail(@)]
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, sq, kb, ps, disc, sent, todo, np, aw, pn, pk, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

HonestSend(h) ==
    /\ h \in Hon /\ ~disc[h] /\ sent[h] < Len(Script)
    /\ wire' = [wire EXCEPT ![h] = Append(@, Script[sent[h] + 1])]
    /\ sent' = [sent EXCEPT ![h] = @ + 1]
    /\ UNCHANGED <<q, pr, gd, orp, ow, sq, kb, pq, ps, disc, todo, np, aw, pn, pk, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

AdvSend(a, m) ==
    /\ a \in Adv /\ ~disc[a] /\ ~rs[a]
    /\ IF ML > 0 THEN Len(wire[a]) + Len(q[a]) < AB /\ sent[a] < ML
       ELSE IF TM THEN Len(wire[a]) + Len(q[a]) < AB /\ (Q => sent[a] < AB) ELSE sent[a] < AB
    /\ m = "q" => pk[a]
    /\ wire' = [wire EXCEPT ![a] = Append(@, m)]
    /\ sent' = IF ML = 0 /\ TM /\ ~Q THEN sent ELSE [sent EXCEPT ![a] = @ + 1]
    /\ pk' = IF m = "q" THEN [pk EXCEPT ![a] = FALSE] ELSE pk
    /\ UNCHANGED <<q, pr, gd, orp, ow, sq, kb, pq, ps, disc, todo, np, aw, pn, pa, sp, rs, rc, tpc>>
    /\ NoDue /\ Timers

Kill(a) ==
    /\ disc' = [disc EXCEPT ![a] = TRUE]
    /\ wire' = [wire EXCEPT ![a] = <<>>]
    /\ q' = [q EXCEPT ![a] = <<>>]
    /\ pr' = [pr EXCEPT ![a] = FALSE]
    /\ gd' = [gd EXCEPT ![a] = <<>>]
    /\ orp' = [orp EXCEPT ![a] = 0]
    /\ ow' = [ow EXCEPT ![a] = 0]
    /\ sq' = [sq EXCEPT ![a] = <<>>]
    /\ kb' = [kb EXCEPT ![a] = <<>>]
    /\ ps' = [ps EXCEPT ![a] = FALSE]
    /\ UNCHANGED <<pq, sent, todo, np, aw, pn, pk, pa, sp, rs, rc, tpc>>
    /\ Timers

Timeout(a) ==
    /\ Mut # "notimeout" /\ ~disc[a] /\ IF TM THEN Dz(a) ELSE a \in Adv /\ TO /\ ps[a]
    /\ Kill(a)

Reconnect(a) ==
    /\ RC > 0 /\ a \in Adv /\ disc[a] /\ rc[a] < RC
    /\ disc' = [disc EXCEPT ![a] = FALSE]
    /\ rc' = [rc EXCEPT ![a] = @ + 1]
    /\ sent' = [sent EXCEPT ![a] = 0]
    /\ pss' = [pss EXCEPT ![a] = 0]
    /\ ls' = [ls EXCEPT ![a] = 0]
    /\ lr' = [lr EXCEPT ![a] = 0]
    /\ pa' = [pa EXCEPT ![a] = IF TM THEN TT + 1 ELSE 0]
    /\ pn' = [pn EXCEPT ![a] = FALSE]
    /\ pk' = [pk EXCEPT ![a] = FALSE]
    /\ hd' = [hd EXCEPT ![a] = 0]
    /\ pc' = [pc EXCEPT ![a] = 0]
    /\ bw' = [bw EXCEPT ![a] = IF FA THEN QW ELSE 0]
    /\ mb' = [mb EXCEPT ![a] = 0]
    /\ sp' = [sp EXCEPT ![a] = 0]
    /\ rs' = [rs EXCEPT ![a] = FALSE]
    /\ todo' = todo \cup {a}
    /\ sr' = [p \in P |-> FALSE]
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, sq, kb, pq, ps, np, aw, hw, hp, tpc>>

SMPush(p) ==
    /\ SN > 0 /\ ~disc[p] /\ sp[p] < SN
    /\ LET L == IF Mut = "pushdrop" /\ ps[p] THEN Loc(p) ELSE Push(Loc(p), "S") IN
       /\ sq' = [sq EXCEPT ![p] = L.sq]
       /\ kb' = [kb EXCEPT ![p] = L.kb]
       /\ ps' = [ps EXCEPT ![p] = L.ps]
    /\ sp' = [sp EXCEPT ![p] = @ + 1]
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, pq, disc, sent, todo, np, aw, pn, pk, pa, rs, rc, tpc>>
    /\ NoDue /\ Timers

ErrRead(a, j) ==
    /\ ER = "read" /\ a \in Adv /\ ~disc[a] /\ pr[a] /\ sq[a] # <<>>
    /\ j <= Len(wire[a]) /\ SumS(SubSeq(wire[a], 2, j)) < Chunk
    /\ q' = [q EXCEPT ![a] = @ \o SubSeq(wire[a], 1, j)]
    /\ wire' = [wire EXCEPT ![a] = Drop(@, j)]
    /\ pr' = [pr EXCEPT ![a] = RPause(SumS(q'[a]))]
    /\ rs' = [rs EXCEPT ![a] = TRUE]
    /\ UNCHANGED <<gd, orp, ow, sq, kb, pq, ps, disc, sent, todo, np, aw, pn, pk, pa, sp, rc, tpc>>
    /\ NoDue /\ Timers

ErrClose(a) ==
    /\ ER # "none" /\ a \in Adv /\ ~disc[a]
    /\ IF ER = "core" THEN pr[a] /\ sq[a] # <<>> ELSE rs[a] /\ wire[a] = <<>>
    /\ Kill(a)

Sat(x) == Min(x, TT + 1)
PingDue(p) == ~disc[p] /\ ~pn[p] /\ Sat(pa[p] + 1) > PI
Tk(p) == IF PingDue(p) THEN Push(Loc(p), "I") ELSE Loc(p)

Tick ==
    /\ TM /\ NoDue /\ (Q => NodeIdle) /\ \A h \in Hon : HD > 0 => (CanRead(h) => hw[h] < HD) /\ (CanProc(h) => hp[h] < HD)
    /\ sq' = [p \in P |-> Tk(p).sq]
    /\ kb' = [p \in P |-> Tk(p).kb]
    /\ ps' = [p \in P |-> Tk(p).ps]
    /\ pa' = [p \in P |-> IF PingDue(p) THEN 0 ELSE IF disc[p] THEN pa[p] ELSE Sat(pa[p] + 1)]
    /\ pn' = [p \in P |-> pn[p] \/ PingDue(p)]
    /\ pss' = [p \in P |-> IF disc[p] THEN pss[p] ELSE Sat(pss[p] + 1)]
    /\ ls' = [p \in P |-> IF disc[p] THEN ls[p] ELSE IF Len(Tk(p).kb) > Len(kb[p]) THEN 0 ELSE Sat(ls[p] + 1)]
    /\ lr' = [p \in P |-> IF disc[p] THEN lr[p] ELSE Sat(lr[p] + 1)]
    /\ hd' = [p \in P |-> IF pr[p] \/ ps[p] THEN Min(hd[p] + 1, HC) ELSE 0]
    /\ pc' = [p \in P |-> IF ps[p] THEN Min(pc[p] + 1, HC) ELSE 0]
    /\ tpc' = IF RC > 0 THEN [p \in P |-> IF ~disc[p] /\ ps[p] THEN Min(tpc[p] + 1, (RC + 1) * HC) ELSE tpc[p]] ELSE tpc
    /\ bw' = IF FA THEN [p \in P |-> IF ps[p] THEN 0 ELSE Min(bw[p] + 1, QW)] ELSE bw
    /\ mb' = IF Q THEN [p \in P |-> IF pr[p] /\ ps[p] /\ ~CanAct(p) THEN Min(mb[p] + 1, HC) ELSE 0] ELSE mb
    /\ hw' = IF HD > 0 THEN [p \in P |-> IF p \in Hon /\ CanRead(p) THEN Min(hw[p] + 1, HD) ELSE 0] ELSE hw
    /\ hp' = IF HD > 0 THEN [p \in P |-> IF p \in Hon /\ CanProc(p) THEN Min(hp[p] + 1, HD) ELSE 0] ELSE hp
    /\ sent' = IF Q /\ ML = 0 THEN [p \in P |-> IF p \in Adv THEN 0 ELSE sent[p]] ELSE sent
    /\ sp' = [p \in P |-> 0]
    /\ sr' = [p \in P |-> SendReset(p)]
    /\ UNCHANGED <<wire, q, pr, gd, orp, ow, pq, disc, todo, np, aw, pk, rs, rc>>

Next ==
    \/ NewRound
    \/ \E p \in P : \/ MHTurn(p) \/ SockSend(p) \/ PeerRead(p) \/ PeerProc(p) \/ HonestSend(p) \/ Timeout(p)
                    \/ \E j \in 1..Chunk : SockRecv(p, j) \/ ErrRead(p, j)
                    \/ SMPush(p) \/ ErrClose(p) \/ Reconnect(p)
    \/ \E a \in Adv : \E m \in AMsgs : AdvSend(a, m)
    \/ Tick

Spec == Init /\ [][Next]_vars
LiveSpec ==
    /\ Spec /\ WF_vars(NewRound)
    /\ \A p \in P : /\ WF_vars(MHTurn(p)) /\ WF_vars(SockSend(p)) /\ WF_vars(\E j \in 1..Chunk : SockRecv(p, j))
                    /\ WF_vars(Timeout(p))
    /\ \A h \in Hon : WF_vars(PeerRead(h)) /\ WF_vars(PeerProc(h)) /\ WF_vars(HonestSend(h))

TimeSpec == Spec /\ WF_vars(Tick) /\ \A a \in Adv : WF_vars(Timeout(a))
QSpec ==
    /\ Spec /\ WF_vars(Tick) /\ WF_vars(NewRound)
    /\ \A p \in P : /\ WF_vars(Timeout(p)) /\ WF_vars(MHTurn(p)) /\ WF_vars(SockSend(p))
                    /\ WF_vars(\E j \in 1..Chunk : SockRecv(p, j))
    /\ \A h \in Hon : WF_vars(PeerRead(h)) /\ WF_vars(PeerProc(h)) /\ WF_vars(HonestSend(h))

QS(p) == SumS(q[p])
SM(p) == SumW(sq[p])
SendSlack == SB + (IF HasB THEN WB ELSE 0) + (IF HasN THEN WN ELSE 0)
SendSlackS == SendSlack + SN * SW

RecvBound == \A p \in P : QS(p) <= RB + MaxSz + Chunk - 1
SendBound == \A p \in P : SM(p) <= SendSlack
SendBoundS == \A p \in P : SM(p) <= SendSlackS
RecvPauseExact == \A p \in P : pr[p] <=> QS(p) > RB
SendPauseExact == \A p \in P : ps[p] <=> SM(p) > SB
OnePerRound == \A p \in P : np[p] <= 1
HonestWaitBound == \A h \in Hon : aw[h] <= 2 * Cardinality(Adv)
GdBound == \A p \in P : Len(gd[p]) <= GIMax
BoundedHold == \A a \in Adv : hd[a] <= 2 * K
PausedCaught == \A a \in Adv : pc[a] <= K
SendSlackN == SB + MaxOf({IF HasB THEN WB ELSE 0, IF HasN THEN WN ELSE 0})
SendBoundN == \A p \in P : SM(p) <= SendSlackN
HonestKept == \A h \in Hon : ~disc[h]
MutualQuick == \A p \in P : mb[p] <= TS + 1
NoNeedless == [][\A h \in Hon : ~disc[h] /\ disc'[h] => ~CanAct(h)]_vars
WSlow == ~\E h \in Hon : hd[h] > 0
WSlowLong == ~\E h \in Hon : hd[h] > TT
DiscClearsBuffers == \A p \in P : disc[p] => (wire[p] = <<>> /\ q[p] = <<>> /\ gd[p] = <<>> /\ sq[p] = <<>> /\ kb[p] = <<>> /\ ~pr[p] /\ ~ps[p] /\ orp[p] = 0 /\ ow[p] = 0)
CorePqBound == \A p \in P : Core(p) => SumW(pq[p]) <= RBP + MaxOf({WB, WN, SW})

Done(h) == sent[h] = Len(Script) /\ wire[h] = <<>> /\ q[h] = <<>> /\ gd[h] = <<>> /\ sq[h] = <<>> /\ kb[h] = <<>>
           /\ pq[h] = <<>> /\ ow[h] = 0
PausedResolves == \A p \in P : /\ ps[p] ~> (~ps[p] \/ disc[p])
                               /\ pr[p] ~> (~pr[p] \/ disc[p])
HonestDone == <>(\A h \in Hon : Done(h))
HoldEnds == \A a \in Adv : [](hd[a] = HC => <>(disc[a] \/ hd[a] < HC))
OneMsgStep == [][\A p \in P : ~disc'[p] => Len(q[p]) - Len(q'[p]) <= 1]_vars
GdPauseBlocksPoll == [][\A p \in P : (ps[p] /\ ~disc[p] /\ ~disc'[p]) => np'[p] <= np[p]]_vars
NoPauseTimerReset == [][\A p \in P : (ps[p] /\ ps'[p] /\ ~disc'[p]) => ~sr'[p]]_vars

WRecvMax == ~\E p \in P : QS(p) = RB + MaxSz + Chunk - 1
WSendMax == ~\E p \in P : SM(p) = SendSlack
WBoth == ~\E p \in P : pr[p] /\ ps[p]
WTimeout == ~\E p \in P : disc[p]
WWait == ~\E h \in Hon : aw[h] = 2 * Cardinality(Adv)
WOrphan == ~\E h \in Hon : ow[h] > 0
WGdHeld == ~\E p \in P : gd[p] # <<>> /\ ps[p]
WTrickleCaught == ~\E a \in Adv : disc[a] /\ ls[a] <= TT /\ lr[a] <= TT /\ ~(pn[a] /\ pa[a] > TT)
WReconnectCycle == ~\E a \in Adv : tpc[a] > K
WHonestBoth == ~\E h \in Hon : pr[h] /\ ps[h] /\ Len(pq[h]) > 0
WOrphanWhilePaused == ~\E p \in P : ow[p] > 0 /\ ps[p]

Out == {"B", "N", "P", "I", "S"}
MB == IF ML > AB THEN ML ELSE AB
TypeOK ==
    /\ \A p \in P : /\ Len(wire[p]) <= MB + Len(Script) /\ \A i \in DOMAIN wire[p] : wire[p][i] \in InMsgs
                    /\ Len(q[p]) <= MB + Len(Script) /\ \A i \in DOMAIN q[p] : q[p][i] \in InMsgs
                    /\ Len(gd[p]) <= GIMax * (MB + Len(Script)) /\ \A i \in DOMAIN gd[p] : gd[p][i] \in {"b", "n"}
                    /\ Len(sq[p]) <= (GIMax + 1) * (MB + Len(Script)) + SN * (TT + 2) /\ \A i \in DOMAIN sq[p] : sq[p][i] \in Out
                    /\ Len(kb[p]) <= Room /\ \A i \in DOMAIN kb[p] : kb[p][i] \in Out
                    /\ Len(pq[p]) <= (GIMax + 1) * Len(Script) + SN * (TT + 2) /\ \A i \in DOMAIN pq[p] : pq[p][i] \in Out
    /\ pr \in [P -> BOOLEAN] /\ ps \in [P -> BOOLEAN] /\ disc \in [P -> BOOLEAN]
    /\ orp \in [P -> 0..OMax] /\ ow \in [P -> 0..N * OMax]
    /\ sent \in [P -> 0..MB + Len(Script)]
    /\ todo \subseteq P
    /\ np \in [P -> 0..MB + Len(Script)]
    /\ aw \in [P -> 0..N * (MB + Len(Script))]
    /\ pss \in [P -> 0..TT + 1] /\ ls \in [P -> 0..TT + 1] /\ lr \in [P -> 0..TT + 1] /\ pa \in [P -> 0..TT + 1]
    /\ pn \in [P -> BOOLEAN] /\ pk \in [P -> BOOLEAN] /\ hd \in [P -> 0..HC] /\ pc \in [P -> 0..HC]
    /\ bw \in [P -> 0..QW] /\ mb \in [P -> 0..HC] /\ hw \in [P -> 0..HD] /\ hp \in [P -> 0..HD]
    /\ sp \in [P -> 0..SN] /\ rs \in [P -> BOOLEAN] /\ rc \in [P -> 0..RC] /\ tpc \in [P -> 0..(RC + 1) * HC]
    /\ sr \in [P -> BOOLEAN]

MaxSendBytes == MaxOr0({SM(p) : p \in P})
MaxRecvBytes == MaxOr0({QS(p) : p \in P})
MaxRecvPaused == Cardinality({p \in P : pr[p]})

TurnActive(p) == p \in todo /\ ~disc[p]
TurnPM(p) ==
    LET L == Loc(p)
        L1 == IF L.gd # <<>> THEN PGD(L) ELSE L
        gd1 == Len(L.gd) - Len(L1.gd)
        po == L1.ow > 0
        L2 == IF po THEN [L1 EXCEPT !.ow = @ - 1] ELSE L1
        poll == ~po /\ ~(L2.gd # <<>> /\ Mut # "gdpoll") /\ ~L2.ps /\ L2.q # <<>>
        L3 == IF poll THEN (IF Mut = "allmsgs" THEN PollAll(Poll(L2)) ELSE Poll(L2)) ELSE L2
        gd2 == IF poll /\ Mut # "allmsgs"
               THEN (IF IsG(Head(L2.q)) THEN Len(L2.gd) + Len(Items(Head(L2.q))) - Len(L3.gd) ELSE 0)
               ELSE 0
        stages == B2I(gd1 > 0) + B2I(po) + B2I(poll) + B2I(gd2 > 0)
        out == (Len(L3.sq) + Len(L3.kb)) - (Len(L.sq) + Len(L.kb))
    IN [stages |-> stages, gd |-> gd1 + gd2, out |-> out, gdOrph |-> B2I(gd1 > 0 /\ po)]

MaxHonestAdvWait == MaxOr0({aw[h] : h \in Hon})
MaxSendPaused == Cardinality({p \in P : ps[p]})
MaxTotalRecvBytes == SumOf(P, [p \in P |-> QS(p)])
MaxTotalSendBytes == SumOf(P, [p \in P |-> SM(p)])
MaxTotalInFlight == SumOf(P, [p \in P |-> Len(wire[p]) + Len(q[p]) + Len(gd[p]) + ow[p] + Len(sq[p]) + Len(kb[p])])
MaxGdBacklog == MaxOr0({Len(gd[p]) : p \in P})
MaxOrphanWork == MaxOr0({ow[p] : p \in P})
MaxSMPushes == MaxOr0({sp[p] : p \in P})
MaxTurnPMStages == MaxOr0({IF TurnActive(p) THEN TurnPM(p).stages ELSE 0 : p \in P})
MaxTurnGdItems == MaxOr0({IF TurnActive(p) THEN TurnPM(p).gd ELSE 0 : p \in P})
MaxTurnOutMsgs == MaxOr0({IF TurnActive(p) THEN TurnPM(p).out ELSE 0 : p \in P})
MaxTurnGdOrphStack == MaxOr0({IF TurnActive(p) THEN TurnPM(p).gdOrph ELSE 0 : p \in P})
=============================================================================
