---- MODULE BlockDownloadRef ----
EXTENDS BlockDownload

AbsInFl == [b \in Blocks |-> Range(fl[b])]

If == INSTANCE BlockDownload_If WITH
    Peers <- Peers,
    Blocks <- Blocks,
    PerPeer <- PerPeer,
    MaxPar <- MaxPar,
    absHave <- have,
    absInFl <- AbsInFl,
    absConn <- conn,
    absStalling <- stalling

RefTypeOK == If!AbsTypeOK
RefInFlightConnected == If!AbsInFlightConnected
RefNoHaveInFlight == If!AbsNoHaveInFlight
RefPerPeerLimit == If!AbsPerPeerLimit
RefParLimit == If!AbsParLimit
RefHelpers ==
    /\ \A b \in Blocks : If!InFlightOf(AbsInFl, b) = InFl(b)
    /\ \A p \in Peers : If!PeerInFlight(AbsInFl, p) = Range(q[p])
    /\ \A p \in Peers : If!CanDlTimeout(conn, AbsInFl, p) = (conn[p] /\ q[p] # <<>>)
    /\ \A p \in Peers, b \in Blocks :
         If!CanRequestBlock(conn, AbsInFl, have, p, b) = (conn[p] /\ b \notin have /\ ~InFl(b) /\ Len(q[p]) < PerPeer)
    /\ \A b \in Blocks : If!WithinWindow(Tip, b, W) = (b > Tip /\ b <= Tip + W)
RefSpec == If!AbsSpec

====
