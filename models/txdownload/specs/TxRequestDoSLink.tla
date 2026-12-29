---- MODULE TxRequestDoSLink ----
EXTENDS TxRequestDoS

VARIABLES peerAnn, peerInFlight, totalTracked
linkVars == <<vars, peerAnn, peerInFlight, totalTracked>>

ObsTotal(tot) == IF Mut = "totshort" /\ tot > 0 THEN tot - 1 ELSE tot

LinkObs ==
    /\ peerAnn' = [p \in Peers |-> (AnnOf(p))']
    /\ peerInFlight' = [p \in Peers |-> (InFlightOf(p))']
    /\ totalTracked' = ObsTotal(TotalTracked')

LinkInit ==
    /\ Init
    /\ peerAnn = [p \in Peers |-> AnnOf(p)]
    /\ peerInFlight = [p \in Peers |-> InFlightOf(p)]
    /\ totalTracked = ObsTotal(TotalTracked)

LinkFillAnn(p) == FillAnn(p) /\ LinkObs
LinkOverload(p) == Overload(p) /\ LinkObs
LinkAnnounce(p) == Announce(p) /\ LinkObs
LinkRequest(p) == Request(p) /\ LinkObs
LinkNotFound(p) == NotFound(p) /\ LinkObs
LinkDisconnect(p) == Disconnect(p) /\ LinkObs
LinkAdvanceSmall == AdvanceSmall /\ LinkObs
LinkExpire == Expire /\ LinkObs

LinkTypeOK ==
    /\ TypeOK
    /\ peerAnn \in [Peers -> Nat]
    /\ peerInFlight \in [Peers -> Nat]
    /\ totalTracked \in Nat

====
