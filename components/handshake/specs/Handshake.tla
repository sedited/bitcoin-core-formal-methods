------------------------------ MODULE Handshake ------------------------------
EXTENDS Integers, Sequences, Util

CONSTANTS Conn, PAddr, Vers, PVer, Honest, ReconOn, Types, B, Mut

ASSUME Conn \in {"in", "out", "block"}
ASSUME PAddr \in {"routable", "local"}

E == {"L", "P"}
Other(e) == IF e = "L" THEN "P" ELSE "L"
Dir == IF Conn = "in" THEN "in" ELSE "out"
CT(e) == IF e = "L" THEN Dir ELSE IF Dir = "in" THEN "out" ELSE "in"
BlockOnly(e) == e = "L" /\ Conn = "block"
MyVer(e) == IF e = "L" THEN 70017 ELSE PVer
MINVER == 31800  CMPCTVER == 70014  WTXVER == 70016  FEATVER == 70017

NegT == {"wtxidrelay", "sendaddrv2", "sendtxrcncl", "feature"}
EarlyT == NegT \cup {"version", "verack", "sendheaders", "sendcmpct"}
AllT == EarlyT \cup {"feefilter", "ping", "pong", "version_long"}

MD(t, a, c, d) == [t |-> t, a |-> a, c |-> c, d |-> d]
M(t, a, c) == MD(t, a, c, 0)
Payloads(t) ==
    CASE t = "version" -> {M(t, v, r) : v \in Vers, r \in 0..1}
      [] t = "sendtxrcncl" -> {M(t, a, 0) : a \in 0..1}
      [] t = "sendcmpct" -> {M(t, a, c) : a \in 0..2, c \in 1..2}
      [] t \in {"feature", "feefilter"} -> {M(t, a, 0) : a \in 0..1}
      [] t = "version_long" -> {M(t, 70017, 1)}
      [] OTHER -> {M(t, 0, 0)}
Mu(e, x) == e = "L" /\ Mut = x
TxRelayOut(e) == ~BlockOnly(e) \/ Mu(e, "blockrelayflag")
YourAddr(e) == e = "P" \/ PAddr = "routable" \/ Mu(e, "youraddr")
OwnVersion(e) == MD("version", MyVer(e), IF TxRelayOut(e) THEN 1 ELSE 0, IF YourAddr(e) THEN 1 ELSE 0)
Adv == UNION {Payloads(t) : t \in Types}
Own == {OwnVersion(e) : e \in E} \cup {M("sendtxrcncl", 1, 0), M("sendcmpct", 0, 2)}
Msgs == UNION {Payloads(t) : t \in AllT} \cup Own

N0 == [vs |-> FALSE, ver |-> 0, rly |-> FALSE, conn |-> FALSE, disc |-> FALSE, wtx |-> FALSE,
       a2 |-> FALSE, rc |-> "none", hdr |-> FALSE, cmp |-> FALSE, hb |-> 0, fee |-> FALSE, app |-> FALSE]

VARIABLES n, ch, pre, vk, b, probe
vars == <<n, ch, pre, vk, b, probe>>

Live(s) == s.conn /\ ~s.disc
ProbeOf(s) ==
    [tx |-> IF ~Live(s) THEN "none" ELSE IF BlockOnly("L") THEN "reject" ELSE IF s.wtx THEN "wtxid" ELSE "txid",
     addr |-> IF ~Live(s) \/ BlockOnly("L") THEN "none" ELSE IF s.a2 THEN "addrv2" ELSE "addr"]

CV(s, e) == Min(s.ver, MyVer(e))
R(s, o) == [s |-> s, o |-> o]
Disc(s) == R([s EXCEPT !.disc = TRUE], <<>>)
Keep(s) == R(s, <<>>)

OnVersion(e, s, m) ==
    LET c == Min(m.a, MyVer(e))
        rly == m.c = 1 /\ ~BlockOnly(e)
        s1 == [s EXCEPT !.ver = m.a, !.rly = rly,
                        !.rc = IF c >= WTXVER /\ ReconOn /\ rly THEN "pre" ELSE "none"]
        o == (IF CT(e) = "in" /\ ~Mu(e, "noreply") THEN <<OwnVersion(e)>> ELSE <<>>)
             \o (IF c >= WTXVER THEN <<M("wtxidrelay", 0, 0), M("sendaddrv2", 0, 0)>> ELSE <<>>)
             \o (IF s1.rc = "pre" THEN <<M("sendtxrcncl", 1, 0)>> ELSE <<>>)
             \o <<M("verack", 0, 0)>>
    IN IF s.ver # 0 THEN Keep(s) ELSE IF m.a < MINVER THEN Disc(s) ELSE R(s1, o)

Proc(e, m) ==
    LET s == n[e] IN
    CASE m.t = "version" -> OnVersion(e, s, m)
      [] m.t = "version_long" -> IF Mu(e, "subver_over256") THEN OnVersion(e, s, M("version", m.a, m.c)) ELSE Keep(s)
      [] s.ver = 0 /\ ~Mu(e, "noverguard") -> Keep(s)
      [] m.t = "verack" ->
             IF s.conn THEN Keep(s)
             ELSE R([s EXCEPT !.conn = TRUE,
                              !.rc = IF (s.wtx /\ s.rc = "reg") \/ Mu(e, "noforget") THEN s.rc ELSE "none"],
                    IF CV(s, e) >= CMPCTVER THEN <<M("sendcmpct", 0, 2)>> ELSE <<>>)
      [] m.t = "sendheaders" -> Keep([s EXCEPT !.hdr = TRUE])
      [] m.t = "sendcmpct" ->
             IF m.a > 1 THEN Disc(s) ELSE IF m.c # 2 THEN Keep(s) ELSE Keep([s EXCEPT !.cmp = TRUE, !.hb = m.a])
      [] m.t = "wtxidrelay" ->
             IF s.conn /\ ~Mu(e, "latewtx") THEN Disc(s)
             ELSE IF CV(s, e) >= WTXVER \/ Mu(e, "wtxnover") THEN Keep([s EXCEPT !.wtx = TRUE]) ELSE Keep(s)
      [] m.t = "sendaddrv2" ->
             IF s.conn /\ ~Mu(e, "lateaddrv2") THEN Disc(s) ELSE Keep([s EXCEPT !.a2 = TRUE])
      [] m.t = "feature" ->
             IF s.conn THEN (IF Mu(e, "latefeature") THEN Keep(s) ELSE Disc(s))
             ELSE IF CV(s, e) < FEATVER \/ m.a = 0 THEN Disc(s) ELSE Keep(s)
      [] m.t = "sendtxrcncl" ->
             IF s.conn THEN Disc(s)
             ELSE IF ~ReconOn THEN Keep(s)
             ELSE IF BlockOnly(e) THEN Disc(s)
             ELSE IF s.rly /\ s.rc = "none" THEN Keep(s)
             ELSE IF ~s.rly \/ s.rc = "reg" \/ m.a < 1 THEN Disc(s)
             ELSE Keep([s EXCEPT !.rc = "reg"])
      [] ~s.conn /\ ~Mu(e, "earlyfee") -> Keep(s)
      [] m.t = "feefilter" -> Keep([s EXCEPT !.fee = s.fee \/ (m.a = 1 /\ s.rly)])
      [] m.t = "ping" -> R([s EXCEPT !.app = TRUE], <<M("pong", 0, 0)>>)
      [] OTHER -> Keep(s)

Post(e, o) ==
    /\ pre' = [pre EXCEPT ![e] = IF vk[e] THEN @ ELSE @ \cup ({o[i].t : i \in DOMAIN o} \ {"verack"})]
    /\ vk' = [vk EXCEPT ![e] = @ \/ \E i \in DOMAIN o : o[i].t = "verack" /\ "version" \in pre'[e]]

Runs(e) == (e = "L" \/ Honest) /\ ~n[e].disc

Init ==
    /\ n = [e \in E |-> N0]
    /\ ch = [e \in E |-> <<>>]
    /\ pre = [e \in E |-> {}]
    /\ vk = [e \in E |-> FALSE]
    /\ b = 0
    /\ probe = ProbeOf(N0)

SendVersion(e) ==
    /\ Runs(e) /\ CT(e) = "out" /\ ~n[e].vs
    /\ n' = [n EXCEPT ![e].vs = TRUE]
    /\ ch' = [ch EXCEPT ![Other(e)] = Append(@, OwnVersion(e))]
    /\ Post(e, <<OwnVersion(e)>>)
    /\ probe' = ProbeOf(n'["L"])
    /\ UNCHANGED b

Recv(e) ==
    /\ Runs(e) /\ (CT(e) = "out" => n[e].vs) /\ ch[e] # <<>>
    /\ LET r == Proc(e, Head(ch[e])) IN
       /\ n' = [n EXCEPT ![e] = r.s]
       /\ ch' = [ch EXCEPT ![e] = Tail(@), ![Other(e)] = @ \o r.o]
       /\ Post(e, r.o)
    /\ probe' = ProbeOf(n'["L"])
    /\ UNCHANGED b

AdvSend ==
    /\ ~Honest /\ b < B /\ ~n["L"].disc
    /\ \E m \in Adv :
       /\ ch' = [ch EXCEPT !["L"] = Append(@, m)]
       /\ Post("P", <<m>>)
    /\ b' = b + 1
    /\ UNCHANGED <<n, probe>>

Next == AdvSend \/ \E e \in E : SendVersion(e) \/ Recv(e)
Spec == Init /\ [][Next]_vars
LiveSpec == Spec /\ \A e \in E : WF_vars(SendVersion(e)) /\ WF_vars(Recv(e))

Feat(e) == <<n[e].wtx, n[e].a2, n[e].rc>>
RecvStep(e, t) == ch[e] # <<>> /\ Head(ch[e]).t = t /\ ch'[e] = Tail(ch[e])

FeaturesFrozen == [][\A e \in E : n[e].conn => Feat(e)' = Feat(e)]_vars
LateNegDisconnects == [][\A e \in E : \A t \in NegT : (n[e].conn /\ RecvStep(e, t)) => n'[e].disc]_vars
EarlyIgnored ==
    [][\A e \in E : \A t \in AllT :
        (RecvStep(e, t) /\ ((n[e].ver = 0 /\ t # "version") \/ (~n[e].conn /\ t \notin EarlyT)))
            => n'[e] = n[e] /\ ch'[Other(e)] = ch[Other(e)]]_vars

WtxidBoth == \A e \in E : n[e].wtx => "wtxidrelay" \in pre[e] \cap pre[Other(e)]
Addrv2Sent == \A e \in E : n[e].a2 => "sendaddrv2" \in pre[Other(e)]
ReconNeedsWtxid ==
    \A e \in E : n[e].conn /\ n[e].rc # "none" =>
        /\ n[e].wtx /\ n[e].rc = "reg"
        /\ "sendtxrcncl" \in pre[e] \cap pre[Other(e)]
Agree == Honest /\ n["L"].conn /\ n["P"].conn => Feat("L") = Feat("P")
HonestStays == Honest => \A e \in E : ~n[e].disc
Completes == <>(\A e \in E : n[e].conn)

WNoWtx == ~(n["L"].conn /\ n["L"].wtx)
WNoA2 == ~(n["L"].conn /\ n["L"].a2)
WNoRecon == ~(n["L"].conn /\ n["L"].rc = "reg")
WNoForget == ~(n["L"].conn /\ ReconOn /\ CV(n["L"], "L") >= WTXVER /\ n["L"].rly /\ n["L"].rc = "none")
WNoLateDisc == ~(n["L"].conn /\ n["L"].disc)
WNoEarlyCmpct == ~(~n["L"].conn /\ n["L"].cmp)
WNoApp == ~n["L"].app
WNoFee == ~n["L"].fee

NS == [vs : BOOLEAN, ver : {0} \cup Vers \cup {PVer, 70017}, rly : BOOLEAN, conn : BOOLEAN, disc : BOOLEAN,
       wtx : BOOLEAN, a2 : BOOLEAN, rc : {"none", "pre", "reg"}, hdr : BOOLEAN, cmp : BOOLEAN, hb : 0..1,
       fee : BOOLEAN, app : BOOLEAN]
TypeOK ==
    /\ n \in [E -> NS]
    /\ \A e \in E : Len(ch[e]) <= 6 + B /\ \A i \in DOMAIN ch[e] : ch[e][i] \in Msgs
    /\ pre \in [E -> SUBSET AllT]
    /\ vk \in [E -> BOOLEAN]
    /\ b \in 0..B
    /\ probe \in [tx : {"none", "reject", "txid", "wtxid"}, addr : {"none", "addr", "addrv2"}]
=============================================================================
