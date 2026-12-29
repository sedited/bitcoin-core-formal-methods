---- MODULE PrivateBroadcastLink ----
EXTENDS PrivateBroadcast

VARIABLES act, obs

linkVars == <<vars, act, obs>>

NoAct == [k |-> "Init", t |-> 0, nd |-> 0, ret |-> 0]

Obs ==
    [pending |-> {t \in Txs : IsPending(t)},
     stale |-> {t \in Txs : ModelStale(t)},
     info |-> [t \in Txs |->
                  [in |-> InBroadcastInfo(t),
                   time |-> IF InBroadcastInfo(t) THEN timeAdded[t] ELSE 0,
                   rem |-> IF InBroadcastInfo(t) THEN AttemptsRemaining(t) ELSE 0,
                   peers |-> IF InBroadcastInfo(t) THEN NumPicked(t) ELSE 0,
                   conf |-> IF InBroadcastInfo(t) THEN NumConfirmed(t) ELSE 0]]]

LinkInit ==
    /\ Init
    /\ act = NoAct
    /\ obs = Obs

Did(k, t, nd, ret) ==
    /\ act' = [k |-> k, t |-> t, nd |-> nd, ret |-> ret]
    /\ obs' = Obs'

DoAddTx(t) == AddTx(t) /\ Did("AddTx", t, 0, AddResult(t))
DoPickTx == PickTx /\ Did("PickTx", 0, nextNode, 0)
DoNodeConfirm(nd) == NodeConfirm(nd) /\ Did("NodeConfirm", 0, nd, 0)
DoNodeDisconnect(nd) == NodeDisconnect(nd) /\ Did("NodeDisconnect", 0, nd, 0)
DoReceiveFromNetwork(t) == ReceiveFromNetwork(t) /\ Did("ReceiveFromNetwork", t, 0, 1)
DoMarkResolved(t) == MarkResolved(t) /\ Did("MarkResolved", t, 0, 1)
DoTryGrantRetry(t) == TryGrantRetry(t) /\ Did("TryGrantRetry", t, 0, B2I(CanGrant(t)))
DoRemoveTx(t) == RemoveTx(t) /\ Did("RemoveTx", t, 0, ModelRem(t))
DoTick == Tick /\ Did("Tick", 0, 0, 0)

LinkNext ==
    \/ \E t \in Txs : DoAddTx(t)
    \/ DoPickTx
    \/ \E nd \in Nodes : DoNodeConfirm(nd)
    \/ \E nd \in Nodes : DoNodeDisconnect(nd)
    \/ \E t \in Txs : DoReceiveFromNetwork(t)
    \/ \E t \in Txs : DoMarkResolved(t)
    \/ \E t \in Txs : DoTryGrantRetry(t)
    \/ \E t \in Txs : DoRemoveTx(t)
    \/ DoTick

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

====
