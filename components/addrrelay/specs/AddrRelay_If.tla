---- MODULE AddrRelay_If ----
EXTENDS Naturals, FiniteSets

CONSTANTS Nodes, Endpoints, Addrs, V2Only, K, InitAddrman

VARIABLES absAddrman, absRelay, absGar, absTok, absQ

absVars == <<absAddrman, absRelay, absGar, absTok, absQ>>

IsCompat(v2, a) == v2 \/ a \notin V2Only

RateAcceptCount(nAddrs, tok) == IF nAddrs < tok THEN nAddrs ELSE tok

GetaddrAllowed(isInbound, alreadyAnswered) == isInbound /\ ~alreadyAnswered

CanRelayType(isOutbound, connType) == ~(isOutbound /\ connType \in {"block", "feeler"})

AbsInit ==
    /\ absAddrman = InitAddrman
    /\ absRelay = [e \in Endpoints |-> FALSE]
    /\ absGar = [e \in Endpoints |-> FALSE]
    /\ absTok = [e \in Endpoints |-> 1]
    /\ absQ = [e \in Endpoints |-> {}]

AbsTypeOK ==
    /\ absAddrman \in [Nodes -> SUBSET Addrs]
    /\ absRelay \in [Endpoints -> BOOLEAN]
    /\ absGar \in [Endpoints -> BOOLEAN]
    /\ absTok \in [Endpoints -> 0..(K + 1)]
    /\ absQ \in [Endpoints -> SUBSET Addrs]

AbsQueueCap ==
    \A e \in Endpoints : Cardinality(absQ[e]) <= K /\ (absQ[e] # {} => absRelay[e])

AbsSetupRelay(e) ==
    /\ e \in Endpoints
    /\ absRelay' = [absRelay EXCEPT ![e] = TRUE]
    /\ absTok' \in [Endpoints -> 0..(K + 1)]
    /\ \A t \in Endpoints \ {e} : absTok'[t] = absTok[t]
    /\ absTok'[e] \in {absTok[e], K + 1}
    /\ UNCHANGED <<absAddrman, absGar, absQ>>

AbsAnswerGetaddr(e, n) ==
    /\ e \in Endpoints /\ n \in Nodes
    /\ absRelay' = [absRelay EXCEPT ![e] = TRUE]
    /\ absGar' = [absGar EXCEPT ![e] = TRUE]
    /\ absQ'[e] \subseteq absAddrman[n]
    /\ Cardinality(absQ'[e]) <= K
    /\ \A t \in Endpoints \ {e} : absQ'[t] = absQ[t]
    /\ UNCHANGED <<absAddrman, absTok>>

AbsRecvAddr(e, n) ==
    /\ e \in Endpoints /\ n \in Nodes
    /\ absRelay' = [absRelay EXCEPT ![e] = TRUE]
    /\ absTok'[e] <= absTok[e]
    /\ \A t \in Endpoints \ {e} : absTok'[t] = absTok[t]
    /\ absAddrman[n] \subseteq absAddrman'[n]
    /\ \A m \in Nodes \ {n} : absAddrman'[m] = absAddrman[m]
    /\ absQ'[e] = absQ[e]
    /\ \A t \in Endpoints \ {e} :
         /\ Cardinality(absQ'[t]) <= K
         /\ absQ'[t] # absQ[t] => absRelay[t]
    /\ UNCHANGED absGar

AbsQueueStep(e) ==
    /\ e \in Endpoints
    /\ absRelay[e]
    /\ Cardinality(absQ'[e]) <= K
    /\ \A t \in Endpoints \ {e} : absQ'[t] = absQ[t]
    /\ UNCHANGED <<absAddrman, absRelay, absGar, absTok>>

AbsRefill(e) ==
    /\ e \in Endpoints
    /\ absTok[e] < K
    /\ absTok' = [absTok EXCEPT ![e] = @ + 1]
    /\ UNCHANGED <<absAddrman, absRelay, absGar, absQ>>

AbsNext ==
    \/ \E e \in Endpoints :
         \/ AbsSetupRelay(e)
         \/ AbsQueueStep(e)
         \/ AbsRefill(e)
         \/ \E n \in Nodes : AbsAnswerGetaddr(e, n) \/ AbsRecvAddr(e, n)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
