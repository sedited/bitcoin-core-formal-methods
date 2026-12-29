---- MODULE BlockDownload_If ----
EXTENDS Naturals, FiniteSets

CONSTANTS Peers, Blocks, PerPeer, MaxPar

VARIABLES absHave, absInFl, absConn, absStalling

absVars == <<absHave, absInFl, absConn, absStalling>>

InFlightOf(flSet, b) == flSet[b] # {}

PeerInFlight(flSet, p) == {b \in Blocks : p \in flSet[b]}

CanRequestBlock(connected, flSet, haveSet, p, b) ==
    /\ connected[p]
    /\ b \notin haveSet
    /\ ~InFlightOf(flSet, b)
    /\ Cardinality(PeerInFlight(flSet, p)) < PerPeer

CanDlTimeout(connected, flSet, p) ==
    connected[p] /\ PeerInFlight(flSet, p) # {}

ClearPeerInFlight(flSet, p) ==
    [b \in Blocks |-> flSet[b] \ {p}]

InFlightConnectedOk(connected, flSet) ==
    \A b \in Blocks : \A p \in flSet[b] : connected[p]

WithinWindow(tip, b, w) ==
    b > tip /\ b <= tip + w

AbsInit ==
    /\ absHave = {}
    /\ absInFl = [b \in Blocks |-> {}]
    /\ absConn = [p \in Peers |-> TRUE]
    /\ absStalling = [p \in Peers |-> FALSE]

AbsTypeOK ==
    /\ absHave \subseteq Blocks
    /\ absInFl \in [Blocks -> SUBSET Peers]
    /\ absConn \in [Peers -> BOOLEAN]
    /\ absStalling \in [Peers -> BOOLEAN]

AbsInFlightConnected == InFlightConnectedOk(absConn, absInFl)

AbsNoHaveInFlight == \A b \in absHave : absInFl[b] = {}

AbsPerPeerLimit == \A p \in Peers : Cardinality(PeerInFlight(absInFl, p)) <= PerPeer

AbsParLimit == \A b \in Blocks : Cardinality(absInFl[b]) <= MaxPar

AbsRequest(p, B) ==
    /\ absConn[p]
    /\ B \subseteq (Blocks \ absHave)
    /\ absInFl' = [b \in Blocks |-> IF b \in B THEN absInFl[b] \cup {p} ELSE absInFl[b]]
    /\ \/ absStalling' = absStalling
       \/ \E s \in Peers : absConn[s] /\ absStalling' = [absStalling EXCEPT ![s] = TRUE]
    /\ UNCHANGED <<absHave, absConn>>

AbsFetch(p, b) ==
    /\ absConn[p]
    /\ b \in Blocks \ absHave
    /\ absInFl' = [absInFl EXCEPT ![b] = {p}]
    /\ \A x \in Peers : absStalling'[x] => absStalling[x]
    /\ absStalling' \in [Peers -> BOOLEAN]
    /\ UNCHANGED <<absHave, absConn>>

AbsGot(p, b) ==
    /\ absConn[p]
    /\ b \in Blocks
    /\ absHave' = absHave \cup {b}
    /\ absInFl' = [absInFl EXCEPT ![b] = {}]
    /\ \A x \in Peers : absStalling'[x] => absStalling[x]
    /\ absStalling' \in [Peers -> BOOLEAN]
    /\ UNCHANGED absConn

AbsCancel(p, b) ==
    /\ absConn[p]
    /\ b \in Blocks
    /\ absInFl' = [absInFl EXCEPT ![b] = absInFl[b] \ {p}]
    /\ \A x \in Peers : absStalling'[x] => absStalling[x]
    /\ absStalling' \in [Peers -> BOOLEAN]
    /\ UNCHANGED <<absHave, absConn>>

AbsDisconnect(p) ==
    /\ absConn[p]
    /\ absConn' = [absConn EXCEPT ![p] = FALSE]
    /\ absInFl' = ClearPeerInFlight(absInFl, p)
    /\ absStalling' = [absStalling EXCEPT ![p] = FALSE]
    /\ UNCHANGED absHave

AbsNext ==
    \E p \in Peers :
        \/ \E B \in SUBSET (Blocks \ absHave) : AbsRequest(p, B)
        \/ \E b \in Blocks : AbsFetch(p, b) \/ AbsGot(p, b) \/ AbsCancel(p, b)
        \/ AbsDisconnect(p)

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
