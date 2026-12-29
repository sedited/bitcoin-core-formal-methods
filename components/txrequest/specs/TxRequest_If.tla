------------------------------- MODULE TxRequest_If -------------------------------
EXTENDS Naturals, FiniteSets

CONSTANTS ReqPeers, ReqHashes, MaxPeerAnn, MaxPeerInFlight

VARIABLE absSt

Keys == ReqPeers \X ReqHashes
AbsStates == {"-", "CAND", "REQ", "COMP"}

AbsStateOf(s) ==
    CASE s = "-" -> "-"
      [] s \in {"D", "R", "B", "W", "cand", "CAND"} -> "CAND"
      [] s \in {"Q", "req", "REQ"} -> "REQ"
      [] OTHER -> "COMP"

AbsInSt(a, h, S) == {p \in ReqPeers : a[<<p, h>>] \in S}
IsRequested(a, p, h) == a[<<p, h>>] = "REQ"
HasActive(a, h) == AbsInSt(a, h, {"CAND", "REQ"}) # {}

AbsInit == absSt = [k \in Keys |-> "-"]
AbsTypeOK == absSt \in [Keys -> AbsStates]
AbsOneInFlight == \A h \in ReqHashes : Cardinality(AbsInSt(absSt, h, {"REQ"})) <= 1
AbsNoOnlyCompleted == \A h \in ReqHashes : AbsInSt(absSt, h, {"COMP"}) # {} => HasActive(absSt, h)

AbsAnnounce(p, h) ==
    /\ absSt[<<p, h>>] = "-"
    /\ absSt' = [absSt EXCEPT ![<<p, h>>] = "CAND"]

AbsRequest(p, h) ==
    /\ absSt[<<p, h>>] \in {"CAND", "COMP"}
    /\ absSt' = [k \in Keys |->
           IF k = <<p, h>> THEN "REQ"
           ELSE IF k[2] = h /\ absSt[k] = "REQ" THEN "COMP"
           ELSE absSt[k]]

AbsPick(p, hs) ==
    /\ hs \subseteq {h \in ReqHashes : absSt[<<p, h>>] = "CAND" /\ AbsInSt(absSt, h, {"REQ"}) = {}}
    /\ absSt' = [k \in Keys |-> IF k[1] = p /\ k[2] \in hs THEN "REQ" ELSE absSt[k]]

AbsComplete(p, h) ==
    /\ absSt[<<p, h>>] \in {"CAND", "REQ"}
    /\ IF AbsInSt(absSt, h, {"CAND", "REQ"}) = {p}
       THEN absSt' = [k \in Keys |-> IF k[2] = h THEN "-" ELSE absSt[k]]
       ELSE absSt' = [absSt EXCEPT ![<<p, h>>] = "COMP"]

AbsDisconnect(p) ==
    /\ \E h \in ReqHashes : absSt[<<p, h>>] # "-"
    /\ absSt' = [k \in Keys |->
           IF k[1] = p THEN "-"
           ELSE IF AbsInSt(absSt, k[2], {"CAND", "REQ"}) \ {p} = {} THEN "-"
           ELSE absSt[k]]

AbsForget(h) ==
    /\ \E p \in ReqPeers : absSt[<<p, h>>] # "-"
    /\ absSt' = [k \in Keys |-> IF k[2] = h THEN "-" ELSE absSt[k]]

AbsForgetSubset(h, P) ==
    /\ P \subseteq ReqPeers /\ P # {}
    /\ \E p \in P : absSt[<<p, h>>] # "-"
    /\ absSt' = [k \in Keys |->
           IF k[2] = h /\ k[1] \in P THEN "-"
           ELSE IF k[2] = h /\ AbsInSt(absSt, h, {"CAND", "REQ"}) \ P = {} THEN "-"
           ELSE absSt[k]]

AbsNext ==
    \/ \E p \in ReqPeers, h \in ReqHashes : AbsAnnounce(p, h) \/ AbsRequest(p, h) \/ AbsComplete(p, h)
    \/ \E p \in ReqPeers, hs \in SUBSET ReqHashes : AbsPick(p, hs)
    \/ \E p \in ReqPeers : AbsDisconnect(p)
    \/ \E h \in ReqHashes : AbsForget(h)
    \/ \E h \in ReqHashes, P \in SUBSET ReqPeers : AbsForgetSubset(h, P)

AbsSpec == AbsInit /\ [][AbsNext]_absSt

St(e, p, h) == e[<<p, h>>].st
InSt(e, h, S) == {p \in ReqPeers : St(e, p, h) \in S}
Prio(e, rank, p, h) == IF e[<<p, h>>].pref THEN Cardinality(ReqPeers) + rank[h][p] ELSE rank[h][p]
DelAll(e, h, empty) == [k \in Keys |-> IF k[2] = h THEN empty ELSE e[k]]
Complete(e, p, h, keepComp, empty) ==
    IF St(e, p, h) \in {"-", "COMP"} THEN e
    ELSE IF InSt(e, h, {"CAND", "REQ"}) = {p} THEN DelAll(e, h, empty)
    ELSE IF keepComp THEN [e EXCEPT ![<<p, h>>].st = "COMP"]
    ELSE [e EXCEPT ![<<p, h>>] = empty]
AnnounceEntry(e, p, h, reqT, pref) ==
    IF St(e, p, h) # "-" THEN e
    ELSE [e EXCEPT ![<<p, h>>] = [st |-> "CAND", t |-> reqT, pref |-> pref]]
RequestableEntry(e, rank, now, p, h, excl) ==
    /\ St(e, p, h) = "CAND" /\ e[<<p, h>>].t <= now
    /\ (~excl \/ InSt(e, h, {"REQ"}) = {})
    /\ \A q \in InSt(e, h, {"CAND"}) : (e[<<q, h>>].t <= now /\ q # p) => Prio(e, rank, q, h) < Prio(e, rank, p, h)

HigherPrioPeer(prefSet, rank, p, q) ==
    IF (p \in prefSet) # (q \in prefSet) THEN p \in prefSet ELSE rank[p] > rank[q]
CleanPeerState(ts, noneVal, doneVal) ==
    IF \A q \in ReqPeers : ts[q] \in {noneVal, doneVal} THEN [q \in ReqPeers |-> noneVal] ELSE ts
PeerAnnBounded(cnt) == cnt <= MaxPeerAnn
GlobalAnnBounded(total) == total <= Cardinality(ReqPeers) * MaxPeerAnn
PeerInFlightBounded(cnt) == cnt <= MaxPeerInFlight

CompleteNode(r, dom, peersOf, n, m, t, empty) ==
    IF r[<<n, m, t>>].s \in {"-", "C"} THEN r
    ELSE LET r1 == [r EXCEPT ![<<n, m, t>>] = [s |-> "C", c |-> 0]]
         IN IF \A p \in peersOf : r1[<<n, p, t>>].s \in {"-", "C"}
            THEN [x \in dom |-> IF x[1] = n /\ x[3] = t THEN empty ELSE r1[x]]
            ELSE r1
ForgetNode(r, dom, n, t, empty) ==
    [x \in dom |-> IF x[1] = n /\ x[3] = t THEN empty ELSE r[x]]
AnnounceNode(r, n, m, t, d) ==
    IF r[<<n, m, t>>].s = "-" THEN [r EXCEPT ![<<n, m, t>>] = [s |-> "W", c |-> d]] ELSE r

=============================================================================
