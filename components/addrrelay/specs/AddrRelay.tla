------------------------------ MODULE AddrRelay ------------------------------
EXTENDS Naturals, FiniteSets, Sequences, Util

CONSTANTS Nodes, Honest, Conns, From, To, Type,
          Addrs, Self,
          V2Only, StaleAddrs,
          V1Nodes, IBDNodes, InitAddrman,
          K,
          RelayMax,
          MaxAnn, MaxReann, MaxRefill, MaxAdvGet, MaxAdvAddr,
          TrackLink, TrackObs,
          MutGetaddrAll, MutNoBonus, MutNoOnce, MutAnswerOut, MutNoSetupCheck,
          MutNoCompat, MutNoCap, MutEagerRefill, MutInboundEager, MutGetaddrNoSetup, MutGetaddrEarly,
          MutNoFairFlush, MutFeelerRelay, MutSelfQueued, MutGetaddrSent, MutSelfNoCompat, MutNoRateLimit

VARIABLES chan, st, addrman, ibd, flags, cnt, advSent
vars == <<chan, st, addrman, ibd, flags, cnt, advSent>>

E == Conns \X {"o", "i"}
Oth(e) == <<e[1], IF e[2] = "o" THEN "i" ELSE "o">>
Owner(e) == IF e[2] = "o" THEN From[e[1]] ELSE To[e[1]]
Ends(n) == {e \in E : Owner(e) = n}
HonPair(e) == Owner(e) \in Honest /\ Owner(Oth(e)) \in Honest
NoRelayType(e) == e[2] = "o" /\ Type[e[1]] \in (IF MutFeelerRelay THEN {"block"} ELSE {"block", "feeler"})

Msg(t) == [t |-> t, as |-> {}, v2 |-> FALSE, must |-> {}, kind |-> "hs"]
AddrMsg(as, v2, must, kind) == [t |-> "addr", as |-> as, v2 |-> v2, must |-> must, kind |-> kind]

End0 == [ver |-> FALSE, conn |-> FALSE, disc |-> FALSE, relay |-> FALSE, known |-> {}, q |-> {}, gar |-> FALSE,
         v2 |-> FALSE, tok |-> 1, ann |-> 0, gs |-> FALSE,
         nresp |-> 0, resp |-> {}, pick |-> {}, sent |-> {}, rcvd |-> {}, kept |-> {}]

Init ==
    /\ chan = [e \in E |-> IF e[2] = "i" /\ From[e[1]] \in Honest THEN <<Msg("version")>> ELSE <<>>]
    /\ st = [e \in E |-> End0]
    /\ addrman = InitAddrman
    /\ ibd = [n \in Nodes |-> n \in IBDNodes]
    /\ flags = {}
    /\ cnt = [refill |-> 0, get |-> 0, addr |-> 0, reann |-> 0]
    /\ advSent = [e \in E |-> {}]

Compat(s, a) == s.v2 \/ a \notin V2Only \/ MutNoCompat
Cap(S) == IF Cardinality(S) <= K \/ MutNoCap THEN S ELSE CHOOSE X \in SUBSET S : Cardinality(X) = K
Push(s, A) == [s EXCEPT !.q = Cap(@ \cup {a \in A : a \notin s.known /\ Compat(s, a)})]

Deliver(e, out) == chan' = [chan EXCEPT ![e] = Tail(@), ![Oth(e)] = @ \o out]
Drop(e) == chan' = [chan EXCEPT ![e] = <<>>, ![Oth(e)] = <<>>]
DiscSt(f, e) == [f EXCEPT ![e].disc = TRUE, ![Oth(e)].disc = TRUE]
Ignore(e) == Deliver(e, <<>>) /\ UNCHANGED <<st, addrman>>

RecvVersion(e) ==
    LET s == st[e]
        o == e[2] = "o"
        setup == o /\ ~NoRelayType(e)
        ga == o /\ (setup \/ MutGetaddrAll)
        out == (IF o THEN <<>> ELSE <<Msg("version")>>)
               \o (IF Owner(e) \in V1Nodes \/ Owner(Oth(e)) \in V1Nodes THEN <<>> ELSE <<Msg("sendaddrv2")>>)
               \o (IF ga /\ MutGetaddrEarly THEN <<Msg("getaddr"), Msg("verack")>>
                   ELSE <<Msg("verack")>> \o (IF ga THEN <<Msg("getaddr")>> ELSE <<>>))
        s1 == [s EXCEPT !.ver = TRUE, !.relay = setup \/ (~o /\ MutInboundEager),
                        !.tok = IF ga /\ ~MutNoBonus THEN @ + K ELSE @,
                        !.gs = ga /\ MutGetaddrSent]
    IN /\ st' = IF o /\ Type[e[1]] = "feeler" THEN DiscSt([st EXCEPT ![e] = s1], e) ELSE [st EXCEPT ![e] = s1]
       /\ Deliver(e, out)
       /\ UNCHANGED <<addrman, flags>>

RecvGetaddr(e) ==
    LET s == st[e]
    IN IF e[2] = "o" /\ ~(MutAnswerOut /\ ~NoRelayType(e))
       THEN Ignore(e) /\ UNCHANGED flags
       ELSE IF s.gar /\ ~MutNoOnce
       THEN st' = [st EXCEPT ![e].relay = ~MutGetaddrNoSetup \/ @] /\ Deliver(e, <<>>) /\ UNCHANGED <<addrman, flags>>
       ELSE \E S \in SUBSET addrman[Owner(e)] :
              /\ Cardinality(S) <= K
              /\ LET s1 == Push([s EXCEPT !.relay = ~MutGetaddrNoSetup \/ @, !.gar = TRUE, !.q = {}, !.nresp = @ + 1], S)
                 IN st' = [st EXCEPT ![e] = [s1 EXCEPT !.resp = s1.q, !.pick = IF TrackLink THEN S ELSE {}]]
              /\ Deliver(e, <<>>)
              /\ flags' = flags \cup (IF HonPair(e) /\ s.q # {} THEN {"DroppedQueue"} ELSE {})
              /\ UNCHANGED addrman

RecvAddr(e, m) ==
    LET s == st[e]
        n == Owner(e)
        nAs == Cardinality(m.as)
    IN IF NoRelayType(e) /\ ~MutNoSetupCheck
       THEN /\ Deliver(e, <<>>)
            /\ flags' = flags \cup (IF HonPair(e) THEN {"AddrOnBlockOnly"} ELSE {})
            /\ UNCHANGED <<st, addrman>>
       ELSE \E P \in SUBSET m.as :
              /\ IF MutNoRateLimit THEN P = m.as ELSE Cardinality(P) = Min(nAs, s.tok)
              /\ LET RP == IF nAs <= RelayMax /\ ~s.gs THEN P \ StaleAddrs ELSE {}
                     Cands(a) == {t \in Ends(n) \ {e} : st[t].relay /\ ~st[t].disc /\ Compat(st[t], a)}
                     s1 == [s EXCEPT !.relay = TRUE, !.tok = IF @ >= Cardinality(P) THEN @ - Cardinality(P) ELSE 0,
                                     !.known = @ \cup P, !.rcvd = IF TrackObs THEN @ \cup m.as ELSE {}, !.gs = IF nAs < K THEN FALSE ELSE @,
                                     !.kept = IF TrackLink THEN P ELSE {}]
                     fetchDone == Type[e[1]] = "addrfetch" /\ e[2] = "o" /\ nAs > 1
                 IN \E f \in [RP -> SUBSET (Ends(n) \ {e})] :
                      /\ \A a \in RP : /\ f[a] \subseteq Cands(a)
                                       /\ Cardinality(f[a]) \in {Min(1, Cardinality(Cands(a))),
                                                                 Min(2, Cardinality(Cands(a)))}
                      /\ LET st1 == [t \in E |-> IF t = e THEN s1 ELSE Push(st[t], {a \in RP : t \in f[a]})]
                         IN IF fetchDone THEN st' = DiscSt(st1, e) /\ Drop(e) ELSE st' = st1 /\ Deliver(e, <<>>)
              /\ addrman' = [addrman EXCEPT ![n] = @ \cup P]
              /\ flags' = flags \cup (IF HonPair(e) /\ m.must \ P # {}
                                      THEN {IF m.kind = "self" THEN "SelfLimited" ELSE "RespLimited"} ELSE {})

Recv(e) ==
    /\ Owner(e) \in Honest /\ chan[e] # <<>> /\ ~st[e].disc
    /\ LET m == Head(chan[e])
           s == st[e]
       IN IF m.t = "version" THEN (IF s.ver THEN Ignore(e) /\ UNCHANGED flags ELSE RecvVersion(e))
          ELSE IF ~s.ver THEN Ignore(e) /\ UNCHANGED flags
          ELSE IF m.t = "verack" THEN st' = [st EXCEPT ![e].conn = TRUE] /\ Deliver(e, <<>>)
                                      /\ UNCHANGED <<addrman, flags>>
          ELSE IF m.t = "sendaddrv2" /\ Owner(e) \in V1Nodes THEN Ignore(e) /\ UNCHANGED flags
          ELSE IF m.t = "sendaddrv2"
               THEN /\ IF s.conn THEN st' = DiscSt(st, e) /\ Drop(e)
                                 ELSE st' = [st EXCEPT ![e].v2 = TRUE] /\ Deliver(e, <<>>)
                    /\ UNCHANGED <<addrman, flags>>
          ELSE IF ~s.conn
               THEN Ignore(e) /\ flags' = flags \cup (IF HonPair(e) THEN {"HonestIgnored"} ELSE {})
          ELSE IF m.t = "getaddr" THEN RecvGetaddr(e)
          ELSE RecvAddr(e, m)
    /\ UNCHANGED <<ibd, cnt, advSent>>

FirstAnnDue(e) == Self[Owner(e)] # "none" /\ ~ibd[Owner(e)] /\ st[e].ann = 0 /\ MaxAnn > 0
Sendable(e) == Owner(e) \in Honest /\ st[e].conn /\ st[e].relay /\ ~st[e].disc

Announce(e) ==
    /\ Sendable(e) /\ Self[Owner(e)] # "none" /\ ~ibd[Owner(e)] /\ st[e].ann < MaxAnn
    /\ (st[e].ann = 0 \/ cnt.reann < MaxReann)
    /\ LET s == st[e]
           a == Self[Owner(e)]
           ok == Compat(s, a) \/ MutSelfNoCompat
       IN IF s.ann = 0 /\ MutSelfQueued
          THEN /\ st' = [st EXCEPT ![e] = Push([s EXCEPT !.ann = 1], {a})]
               /\ UNCHANGED <<chan, flags, cnt>>
          ELSE IF s.ann = 0 /\ Owner(e) \notin IBDNodes
          THEN
               LET send == s.q \ s.known
                   sent1 == IF TrackObs /\ ok THEN s.sent \cup {a} ELSE s.sent
                   m1 == IF ok THEN <<AddrMsg({a}, s.v2, {a}, "self")>> ELSE <<>>
                   m2 == IF send # {} THEN <<AddrMsg(send, s.v2, send \cap s.resp, "flush")>> ELSE <<>>
               IN /\ st' = [st EXCEPT ![e].ann = 1, ![e].q = {}, ![e].resp = {},
                                      ![e].known = @ \cup send, ![e].sent = IF TrackObs THEN sent1 \cup send ELSE {}]
                  /\ chan' = [chan EXCEPT ![Oth(e)] = @ \o m1 \o m2]
                  /\ flags' = flags \cup (IF TrackObs /\ HonPair(e) /\ ok /\ a \in s.sent THEN {"Dup"} ELSE {})
                                    \cup (IF TrackObs /\ HonPair(e) /\ send \cap s.rcvd # {} THEN {"Echo"} ELSE {})
                                    \cup (IF TrackObs /\ HonPair(e) /\ send \cap sent1 # {} THEN {"Dup"} ELSE {})
                  /\ UNCHANGED cnt
          ELSE IF s.ann = 0
          THEN
               /\ st' = [st EXCEPT ![e].ann = 1, ![e].sent = IF TrackObs /\ ok THEN @ \cup {a} ELSE @]
               /\ chan' = IF ok THEN [chan EXCEPT ![Oth(e)] = Append(@, AddrMsg({a}, s.v2, {a}, "self"))]
                                ELSE chan
               /\ flags' = flags \cup (IF TrackObs /\ HonPair(e) /\ ok /\ a \in s.sent THEN {"Dup"} ELSE {})
               /\ UNCHANGED cnt
          ELSE /\ st' = [st EXCEPT ![e] = Push([s EXCEPT !.ann = @ + 1, !.known = {}, !.sent = {}, !.rcvd = {}], {a})]
               /\ cnt' = [cnt EXCEPT !.reann = @ + 1]
               /\ UNCHANGED <<chan, flags>>
    /\ UNCHANGED <<addrman, ibd, advSent>>

Flush(e) ==
    /\ Sendable(e) /\ st[e].q # {} /\ ~FirstAnnDue(e)
    /\ LET s == st[e]
           send == s.q \ s.known
       IN /\ st' = [st EXCEPT ![e].q = {}, ![e].resp = {}, ![e].known = @ \cup send,
                              ![e].sent = IF TrackObs THEN @ \cup send ELSE {}]
          /\ chan' = IF send = {} THEN chan
                     ELSE [chan EXCEPT ![Oth(e)] = Append(@, AddrMsg(send, s.v2, send \cap s.resp, "flush"))]
          /\ flags' = flags \cup (IF TrackObs /\ HonPair(e) /\ send \cap s.rcvd # {} THEN {"Echo"} ELSE {})
                            \cup (IF TrackObs /\ HonPair(e) /\ send \cap s.sent # {} THEN {"Dup"} ELSE {})
    /\ UNCHANGED <<addrman, ibd, cnt, advSent>>

Refill(e) ==
    /\ Owner(e) \in Honest /\ (st[e].conn \/ MutEagerRefill) /\ st[e].tok < K /\ cnt.refill < MaxRefill
    /\ st' = [st EXCEPT ![e].tok = @ + 1]
    /\ cnt' = [cnt EXCEPT !.refill = @ + 1]
    /\ UNCHANGED <<chan, addrman, ibd, flags, advSent>>

LeaveIBD(n) == ibd[n] /\ ibd' = [ibd EXCEPT ![n] = FALSE] /\ UNCHANGED <<chan, st, addrman, flags, cnt, advSent>>

AdvSend(e) ==
    /\ Owner(e) \notin Honest /\ ~st[e].disc
    /\ \/ \E t \in {"version", "verack", "sendaddrv2"} \ advSent[e] :
            /\ chan' = [chan EXCEPT ![Oth(e)] = Append(@, Msg(t))]
            /\ advSent' = [advSent EXCEPT ![e] = @ \cup {t}]
            /\ UNCHANGED cnt
       \/ /\ cnt.get < MaxAdvGet
          /\ chan' = [chan EXCEPT ![Oth(e)] = Append(@, Msg("getaddr"))]
          /\ cnt' = [cnt EXCEPT !.get = @ + 1]
          /\ UNCHANGED advSent
       \/ /\ cnt.addr < MaxAdvAddr
          /\ \E S \in SUBSET Addrs, v \in BOOLEAN :
               /\ S # {} /\ Cardinality(S) <= K /\ (v \/ S \cap V2Only = {})
               /\ chan' = [chan EXCEPT ![Oth(e)] = Append(@, AddrMsg(S, v, {}, "adv"))]
          /\ cnt' = [cnt EXCEPT !.addr = @ + 1]
          /\ UNCHANGED advSent
    /\ UNCHANGED <<st, addrman, ibd, flags>>

AdvRecv(e) ==
    /\ Owner(e) \notin Honest /\ chan[e] # <<>>
    /\ chan' = [chan EXCEPT ![e] = Tail(@)]
    /\ UNCHANGED <<st, addrman, ibd, flags, cnt, advSent>>

Next == \/ \E e \in E : Recv(e) \/ Announce(e) \/ Flush(e) \/ Refill(e) \/ AdvSend(e) \/ AdvRecv(e)
        \/ \E n \in Nodes : LeaveIBD(n)

Spec == /\ Init /\ [][Next]_vars
        /\ \A e \in E : WF_vars(Recv(e)) /\ (MutNoFairFlush \/ WF_vars(Flush(e))) /\ WF_vars(Announce(e))
        /\ \A n \in Nodes : WF_vars(LeaveIBD(n))

-----------------------------------------------------------------------------
MsgsTo(e) == {chan[e][i] : i \in DOMAIN chan[e]}
AddrTypes == {"getaddr", "addr"}

BlockOnly ==
    /\ "AddrOnBlockOnly" \notin flags
    /\ \A c \in Conns : Type[c] \in {"block", "feeler"} =>
         /\ From[c] \in Honest => /\ ~st[<<c, "o">>].relay /\ st[<<c, "o">>].q = {}
                                  /\ \A m \in MsgsTo(<<c, "i">>) : m.t \notin AddrTypes
         /\ (From[c] \in Honest /\ To[c] \in Honest) =>
                /\ ~st[<<c, "i">>].relay
                /\ \A m \in MsgsTo(<<c, "o">>) : m.t \notin AddrTypes

NoBlackHole ==
    \A c \in Conns : (From[c] \in Honest /\ To[c] \in Honest /\ ~st[<<c, "o">>].disc) =>
        /\ st[<<c, "i">>].relay => st[<<c, "o">>].relay
        /\ (st[<<c, "o">>].relay /\ ~st[<<c, "i">>].relay) => \E m \in MsgsTo(<<c, "i">>) : m.t = "getaddr"

OneAnswer == \A e \in E : st[e].nresp <= 1 /\ (e[2] = "o" => st[e].nresp = 0)

Format ==
    \A e \in E : Owner(Oth(e)) \in Honest =>
        \A m \in MsgsTo(e) : m.t = "addr" =>
            /\ m.v2 \/ m.as \cap V2Only = {}
            /\ m.v2 => (Owner(e) \in Honest => Owner(e) \notin V1Nodes)

Tokens == \A e \in E : st[e].tok <= K + 1
RateBound == \A e \in E : Owner(e) \in Honest =>
                 Cardinality(st[e].known \ st[e].sent) <= 1 + (IF e[2] = "o" THEN K ELSE 0) + MaxRefill
QueueCap == \A e \in E : Cardinality(st[e].q) <= K /\ (st[e].q # {} => st[e].relay)

NoHonestIgnored == "HonestIgnored" \notin flags
NoDroppedQueue == "DroppedQueue" \notin flags
NoRespLimited == "RespLimited" \notin flags
NoSelfLimited == "SelfLimited" \notin flags
NoEcho == "Echo" \notin flags
NoDup == "Dup" \notin flags

WNoV2Addr == \A e \in E : \A m \in MsgsTo(e) : m.t = "addr" => m.as \cap V2Only = {}
WNoBonusFull == \A e \in E : st[e].tok < K + 1
WNoQueueFull == \A e \in E : Cardinality(st[e].q) < K
WNoThirdHand == \A n, m \in Nodes : Self[m] \in addrman[n] =>
                    \E c \in Conns : {From[c], To[c]} = {n, m}
WNoAnswer == \A e \in E : st[e].resp = {}
WNoBlockUp == \A c \in Conns : Type[c] = "block" => ~(st[<<c, "o">>].conn /\ st[<<c, "i">>].conn)
WNoFetchDone == \A c \in Conns : Type[c] = "addrfetch" => ~st[<<c, "o">>].disc
WNoInboundRelay == \A c \in Conns : ~st[<<c, "i">>].relay

Quiesce == <>[](\A e \in E : (Owner(e) \in Honest /\ ~st[e].disc) => (chan[e] = <<>> /\ (Sendable(e) => st[e].q = {})))

Spread ==
    \A e \in E : (HonPair(e) /\ Type[e[1]] = "full" /\ Self[Owner(e)] # "none"
                  /\ (Self[Owner(e)] \in V2Only => (Owner(e) \notin V1Nodes /\ Owner(Oth(e)) \notin V1Nodes)))
        => <>(Self[Owner(e)] \in addrman[Owner(Oth(e))] \/ st[e].disc)

AddrStep(e) == /\ Owner(e) \in Honest /\ chan[e] # <<>> /\ ~st[e].disc /\ st[e].ver /\ st[e].conn
               /\ Head(chan[e]).t = "addr" /\ ~NoRelayType(e) /\ Len(chan'[e]) < Len(chan[e])
RelayCands(e, a) == {t \in Ends(Owner(e)) \ {e} : st[t].relay /\ ~st[t].disc /\ Compat(st[t], a)}
FreshRelayed == [][\A e \in E : (AddrStep(e) /\ Cardinality(Head(chan[e]).as) <= RelayMax) =>
                     \A a \in (st'[e].known \ st[e].known) \ StaleAddrs :
                       (RelayCands(e, a) # {} /\ \A t \in RelayCands(e, a) : a \notin st[t].known) =>
                         \E t \in RelayCands(e, a) : a \in st'[t].q \/ Cardinality(st'[t].q) = K]_vars
FirstSelfAlone == [][\A e \in E : (Owner(e) \in Honest /\ Self[Owner(e)] \notin st[e].sent
                                   /\ Self[Owner(e)] \in st'[e].sent)
                        => \E i \in (Len(chan[Oth(e)]) + 1)..Len(chan'[Oth(e)]) :
                             /\ chan'[Oth(e)][i].t = "addr"
                             /\ Self[Owner(e)] \in chan'[Oth(e)][i].as
                             /\ Cardinality(chan'[Oth(e)][i].as) <= RelayMax]_vars

MsgT == [t : {"version", "verack", "sendaddrv2", "getaddr", "addr"}, as : SUBSET Addrs, v2 : BOOLEAN,
         must : SUBSET Addrs, kind : {"hs", "self", "flush", "adv"}]
EndT == [ver : BOOLEAN, conn : BOOLEAN, disc : BOOLEAN, relay : BOOLEAN, known : SUBSET Addrs, q : SUBSET Addrs,
         gar : BOOLEAN, v2 : BOOLEAN, tok : 0..(K + K + 1), ann : 0..MaxAnn, gs : BOOLEAN, nresp : 0..(MaxAdvGet + 1),
         resp : SUBSET Addrs, pick : SUBSET Addrs, sent : SUBSET Addrs, rcvd : SUBSET Addrs, kept : SUBSET Addrs]
TypeOK ==
    /\ chan \in [E -> Seq(MsgT)]
    /\ st \in [E -> EndT]
    /\ addrman \in [Nodes -> SUBSET Addrs]
    /\ ibd \in [Nodes -> BOOLEAN]
    /\ flags \subseteq {"DroppedQueue", "AddrOnBlockOnly", "SelfLimited", "RespLimited", "HonestIgnored", "Echo", "Dup"}
    /\ cnt \in [refill : 0..MaxRefill, get : 0..MaxAdvGet, addr : 0..MaxAdvAddr, reann : 0..MaxReann]
    /\ advSent \in [E -> SUBSET {"version", "verack", "sendaddrv2"}]
    /\ \A e \in E : Len(chan[e]) <= 5 + (MaxAnn + 1) * Cardinality(Addrs) + MaxAdvGet + MaxAdvAddr
=============================================================================
