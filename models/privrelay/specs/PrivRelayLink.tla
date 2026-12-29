---- MODULE PrivRelayLink ----
EXTENDS PrivRelay

VARIABLES act, obs

linkVars == <<vars, act, obs>>

NoAct == [k |-> "Init", p |-> 0, t |-> "none", net |-> "none", prof |-> <<FALSE, FALSE, FALSE, FALSE>>]

Obs ==
    [eligNets |-> ModelEligiblePrivNets,
     torProxyClr |-> (hasTor /\ torOkOnce),
     havePending |-> HavePending,
     i2pPhase |-> I2pAbsPhase]

LinkInit ==
    /\ Init
    /\ act = NoAct
    /\ obs = Obs

Did(k, p, t, net, prof) ==
    /\ act' = [k |-> k, p |-> p, t |-> t, net |-> net, prof |-> prof]
    /\ obs' = Obs'

DoSetNetConfig(prof) ==
    SetNetConfig(prof) /\ Did("SetNetConfig", 0, "none", "none", prof)

DoAddTx(t) ==
    AddTx(t) /\ Did("AddTx", 0, t, "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoOpenPrivConn(p, net) ==
    OpenPrivConn(p, net) /\ Did("OpenPrivConn", p, "none", net, <<FALSE, FALSE, FALSE, FALSE>>)

DoOpenPrivI2pFail ==
    OpenPrivI2pFail /\ Did("OpenPrivI2pFail", 0, "none", "i2p", <<FALSE, FALSE, FALSE, FALSE>>)

DoOpenFullConn(p, net) ==
    OpenFullConn(p, net) /\ Did("OpenFullConn", p, "none", net, <<FALSE, FALSE, FALSE, FALSE>>)

DoRecvVersionOk(p) ==
    RecvVersionOk(p) /\ Did("RecvVersionOk", p, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoRecvVersionNoRelay(p) ==
    RecvVersionNoRelay(p) /\ Did("RecvVersionNoRelay", p, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoRecvVerack(p) ==
    RecvVerack(p) /\ Did("RecvVerack", p, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoRecvGetData(p) ==
    RecvGetData(p) /\ Did("RecvGetData", p, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoRecvPong(p) ==
    RecvPong(p) /\ Did("RecvPong", p, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoFinalizePeer(p) ==
    FinalizePeer(p) /\ Did("FinalizePeer", p, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoNetReceiveTx(t) ==
    NetReceiveTx(t) /\ Did("NetReceiveTx", 0, t, "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoNetReceiveConflict ==
    NetReceiveConflict /\ Did("NetReceiveConflict", 0, "conf1", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoReattemptStale ==
    ReattemptStale /\ Did("ReattemptStale", 0, "none", "none", <<FALSE, FALSE, FALSE, FALSE>>)

DoAbortTx(t) ==
    AbortTx(t) /\ Did("AbortTx", 0, t, "none", <<FALSE, FALSE, FALSE, FALSE>>)

LinkNext ==
    \/ \E prof \in NetProfiles : DoSetNetConfig(prof)
    \/ \E t \in PrivTxs : DoAddTx(t)
    \/ \E p \in Peers : DoOpenPrivConn(p, "i2p")
    \/ \E p \in Peers : DoOpenPrivConn(p, "onion")
    \/ \E p \in Peers : DoOpenPrivConn(p, "ipv4")
    \/ DoOpenPrivI2pFail
    \/ \E p \in Peers : DoOpenFullConn(p, "i2p")
    \/ \E p \in Peers : DoOpenFullConn(p, "onion")
    \/ \E p \in Peers : DoRecvVersionOk(p)
    \/ \E p \in Peers : DoRecvVersionNoRelay(p)
    \/ \E p \in Peers : DoRecvVerack(p)
    \/ \E p \in Peers : DoRecvGetData(p)
    \/ \E p \in Peers : DoRecvPong(p)
    \/ \E p \in Peers : DoFinalizePeer(p)
    \/ \E t \in PrivTxs : DoNetReceiveTx(t)
    \/ DoNetReceiveConflict
    \/ DoReattemptStale
    \/ \E t \in PrivTxs : DoAbortTx(t)

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

====
