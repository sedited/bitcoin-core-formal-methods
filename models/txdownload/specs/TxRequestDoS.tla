---- MODULE TxRequestDoS ----
EXTENDS Naturals, FiniteSets, TLC, Util

CONSTANTS Peers, Pref, RelayPerm, TxidOnly, Rank, CapAnn, CapIF, Mut

VARIABLES conn, filled, overloaded, tState, rem, expired, lastDropped
vars == <<conn, filled, overloaded, tState, rem, expired, lastDropped>>

AbsAnn == [k \in Peers \X {"t"} |->
    CASE tState[k[1]] = "none" -> "-"
      [] tState[k[1]] = "cand" -> "CAND"
      [] tState[k[1]] = "req" -> "REQ"
      [] OTHER -> "COMP"]

TR == INSTANCE TxRequest_If WITH
    ReqPeers <- Peers,
    ReqHashes <- {"t"},
    MaxPeerAnn <- CapAnn,
    MaxPeerInFlight <- CapIF,
    absSt <- AbsAnn

AnnOf(p) ==
    (IF filled[p] THEN CapAnn ELSE IF overloaded[p] THEN CapIF ELSE 0)
    + (IF tState[p] # "none" THEN 1 ELSE 0)

InFlightOf(p) ==
    (IF overloaded[p] THEN CapIF ELSE 0) + (IF tState[p] = "req" THEN 1 ELSE 0)

TotalTracked == SumOf(Peers, [p \in Peers |-> AnnOf(p)])
MaxPeerTracked == MaxOr0({AnnOf(p) : p \in Peers})

DelayOf(p) ==
    (IF p \notin Pref /\ Mut # "nononpref" THEN 2 ELSE 0)
    + (IF p \in TxidOnly /\ (\E q \in Peers : conn[q] /\ q \notin TxidOnly) /\ Mut # "notxiddelay" THEN 2 ELSE 0)
    + (IF overloaded[p] /\ p \notin RelayPerm /\ Mut # "nooverload" THEN 2 ELSE 0)

Ready(p) == conn[p] /\ tState[p] = "cand" /\ rem[p] = 0

NoInFlight == \A q \in Peers : tState[q] # "req"

HigherPrio(p, q) == TR!HigherPrioPeer(Pref, Rank, p, q)

IsBestReady(p) ==
    Ready(p) /\ \A q \in Peers \ {p} : Ready(q) => HigherPrio(p, q)

CleanIfAllDone(ts) == TR!CleanPeerState(ts, "none", "done")

Init ==
    /\ conn = [p \in Peers |-> TRUE]
    /\ filled = [p \in Peers |-> FALSE]
    /\ overloaded = [p \in Peers |-> FALSE]
    /\ tState = [p \in Peers |-> "none"]
    /\ rem = [p \in Peers |-> 0]
    /\ expired = 0
    /\ lastDropped = FALSE

FillAnn(p) ==
    /\ conn[p] /\ ~filled[p] /\ ~overloaded[p] /\ tState[p] = "none"
    /\ filled' = [filled EXCEPT ![p] = TRUE]
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, overloaded, tState, rem, expired>>

Overload(p) ==
    /\ conn[p] /\ ~filled[p] /\ ~overloaded[p] /\ tState[p] = "none"
    /\ overloaded' = [overloaded EXCEPT ![p] = TRUE]
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, filled, tState, rem, expired>>

Announce(p) ==
    /\ conn[p] /\ tState[p] = "none"
    /\ IF filled[p] /\ p \notin RelayPerm /\ Mut # "nocap"
       THEN /\ lastDropped' = TRUE
            /\ UNCHANGED <<tState, rem>>
       ELSE /\ tState' = [tState EXCEPT ![p] = "cand"]
            /\ rem' = [rem EXCEPT ![p] = DelayOf(p)]
            /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, filled, overloaded, expired>>

Request(p) ==
    /\ NoInFlight
    /\ IsBestReady(p)
    /\ tState' = [tState EXCEPT ![p] = "req"]
    /\ rem' = [rem EXCEPT ![p] = 0]
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, filled, overloaded, expired>>

NotFound(p) ==
    /\ conn[p] /\ tState[p] = "req"
    /\ tState' = CleanIfAllDone([tState EXCEPT ![p] = "done"])
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, filled, overloaded, rem, expired>>

AdvanceSmall ==
    /\ \E p \in Peers : conn[p] /\ tState[p] = "cand" /\ rem[p] > 0
    /\ rem' = [q \in Peers |-> IF rem[q] > 2 THEN rem[q] - 2 ELSE 0]
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, filled, overloaded, tState, expired>>

Expire ==
    /\ \E p \in Peers : conn[p] /\ tState[p] = "req"
    /\ LET p == CHOOSE q \in Peers : conn[q] /\ tState[q] = "req"
           nextTs == CleanIfAllDone([tState EXCEPT ![p] = "done"])
       IN /\ tState' = nextTs
          /\ rem' = [q \in Peers |-> 0]
          /\ expired' = IF expired < 2 THEN expired + 1 ELSE 2
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<conn, filled, overloaded>>

Disconnect(p) ==
    /\ conn[p]
    /\ filled[p] \/ overloaded[p] \/ tState[p] # "none"
    /\ conn' = [conn EXCEPT ![p] = FALSE]
    /\ IF Mut = "noleakfree"
       THEN UNCHANGED <<filled, overloaded, tState, rem>>
       ELSE /\ filled' = [filled EXCEPT ![p] = FALSE]
            /\ overloaded' = [overloaded EXCEPT ![p] = FALSE]
            /\ tState' = CleanIfAllDone([tState EXCEPT ![p] = "none"])
            /\ rem' = [rem EXCEPT ![p] = 0]
    /\ lastDropped' = FALSE
    /\ UNCHANGED <<expired>>

Next ==
    \/ \E p \in Peers : FillAnn(p) \/ Overload(p) \/ Announce(p) \/ Request(p) \/ NotFound(p) \/ Disconnect(p)
    \/ AdvanceSmall
    \/ Expire

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ conn \in [Peers -> BOOLEAN]
    /\ filled \in [Peers -> BOOLEAN]
    /\ overloaded \in [Peers -> BOOLEAN]
    /\ tState \in [Peers -> {"none", "cand", "req", "done"}]
    /\ rem \in [Peers -> 0..6]
    /\ expired \in 0..2
    /\ lastDropped \in BOOLEAN
    /\ TotalTracked \in Nat
    /\ MaxPeerTracked \in Nat

PerPeerAnnCap ==
    \A p \in Peers : p \notin RelayPerm => TR!PeerAnnBounded(AnnOf(p))

GlobalAnnBound ==
    SumOf(Peers \ RelayPerm, [p \in Peers \ RelayPerm |-> AnnOf(p)]) <= Cardinality(Peers \ RelayPerm) * CapAnn

DisconnectFreesAll ==
    \A p \in Peers : ~conn[p] => (AnnOf(p) = 0 /\ InFlightOf(p) = 0)

SingleInFlight == TR!AbsOneInFlight

NoOnlyCompleted == TR!AbsNoOnlyCompleted

WNoSybilDelay == expired < 2

WNoOverloadBypass == ~(\E a, h \in Peers : a \in Pref /\ h \in Pref /\ overloaded[a] /\ ~overloaded[h] /\ tState[a] = "cand" /\ tState[h] = "req")

WNoCapDrop == ~lastDropped

====
