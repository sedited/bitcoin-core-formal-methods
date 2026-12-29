---- MODULE RpcMempoolLink ----
EXTENDS RpcMempool

VARIABLES act, obs

linkVars == <<vars, act, obs>>

NoAct == [k |-> "Init", tx |-> "", pkg |-> <<>>, mf |-> "none", mb |-> "none"]

Obs ==
  [mp |-> mp,
   unbroadcast |-> unbroadcast,
   bcast |-> bcastSet,
   res |-> rpcRes,
   size |-> infoSnap.size,
   bytes |-> infoSnap.bytes,
   totalFee |-> infoSnap.totalFee,
   unbroadcastCount |-> infoSnap.unbroadcastCount]

LinkInit ==
  /\ Init
  /\ act = NoAct
  /\ obs = Obs

Did(k, tx, pkg, mf, mb) ==
  /\ act' = [k |-> k, tx |-> tx, pkg |-> pkg, mf |-> mf, mb |-> mb]
  /\ obs' = Obs'

DoSendRaw(t, mf, mb) == SendRawTx(t, mf, mb) /\ Did("SendRaw", t, <<>>, mf, mb)
DoSubmitPkg(pkg, mf, mb) == SubmitPackage(pkg, mf, mb) /\ Did("SubmitPkg", "", pkg, mf, mb)
DoTestAccept(pkg, mf) == TestMempoolAccept(pkg, mf) /\ Did("TestAccept", "", pkg, mf, "none")
DoAck(t) == AckUnbroadcast(t) /\ Did("Ack", t, <<>>, "none", "none")
DoExpire(t) == ExpireTx(t) /\ Did("Expire", t, <<>>, "none", "none")

LinkNext ==
  \/ \E a \in SendArgs : DoSendRaw(a[1], a[2], a[3])
  \/ \E a \in SubmitArgs : DoSubmitPkg(a[1], a[2], a[3])
  \/ \E a \in TestArgs : DoTestAccept(a[1], a[2])
  \/ \E t \in ActiveTxs : DoAck(t)
  \/ \E t \in ActiveTxs : DoExpire(t)

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

====
