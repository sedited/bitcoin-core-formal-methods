---- MODULE RpcMiningLink ----
EXTENDS RpcMining

VARIABLES act, obs

linkVars == <<vars, act, obs>>

NoAct == [k |-> "Init", tx |-> "", delta |-> 0, arg |-> ""]

Obs ==
  [hdrs |-> hdrs,
   blks |-> blks,
   tip |-> tip,
   mp |-> mp,
   confirmed |-> confirmed,
   deltas |-> deltas,
   cacheTip |-> cacheTip,
   cacheTxs |-> cacheTxs,
   cacheCbVal |-> cacheCbVal,
   cacheTxDirty |-> cacheTxDirty,
   cacheAged |-> cacheAged,
   gbtRebuilt |-> gbtRebuilt,
   res |-> rpcRes,
   blocks |-> infoSnap.blocks,
   pooledTx |-> infoSnap.pooledTx,
   nextHeight |-> infoSnap.nextHeight,
   curBlkTx |-> infoSnap.curBlkTx]

LinkInit ==
  /\ Init
  /\ act = NoAct
  /\ obs = Obs

Did(k, tx, d, arg) ==
  /\ act' = [k |-> k, tx |-> tx, delta |-> d, arg |-> arg]
  /\ obs' = Obs'

DoEnterMempool(t) == EnterMempool(t) /\ Did("EnterMempool", t, 0, "")
DoPrioritise(t, d) == Prioritise(t, d) /\ Did("Prioritise", t, d, "")
DoPrioritiseBadDummy(t) == PrioritiseBadDummy(t) /\ Did("PrioritiseBadDummy", t, 0, "")
DoAdvanceTime == AdvanceTime /\ Did("AdvanceTime", "", 0, "")
DoGetBlockTemplate(r) == GetBlockTemplate(r) /\ Did("GetBlockTemplate", "", 0, r)
DoSubmitBlockMine == SubmitBlockMine /\ Did("SubmitBlockMine", "", 0, "")
DoSubmitBlockDup == SubmitBlockDup /\ Did("SubmitBlockDup", "", 0, "")
DoSubmitBlockHdr == SubmitBlockHdr /\ Did("SubmitBlockHdr", "", 0, "")
DoSubmitBlockInvalid(k) == SubmitBlockInvalid(k) /\ Did("SubmitBlockInvalid", "", 0, k)
DoSubmitHeader(k) == SubmitHeader(k) /\ Did("SubmitHeader", "", 0, k)
DoProposal(k) == Proposal(k) /\ Did("Proposal", "", 0, k)
DoQueryHashPS(k) == QueryHashPS(k) /\ Did("QueryHashPS", "", 0, k)

LinkNext ==
  \/ \E t \in ActiveTxs : DoEnterMempool(t)
  \/ \E a \in PrioArgs : DoPrioritise(a[1], a[2])
  \/ DoPrioritiseBadDummy("tL")
  \/ DoAdvanceTime
  \/ \E r \in GbtRulesArgs : DoGetBlockTemplate(r)
  \/ DoSubmitBlockMine
  \/ DoSubmitBlockDup
  \/ DoSubmitBlockHdr
  \/ \E k \in SubmitInvalidArgs : DoSubmitBlockInvalid(k)
  \/ \E k \in SubmitHeaderArgs : DoSubmitHeader(k)
  \/ \E k \in ProposalArgs : DoProposal(k)
  \/ \E k \in HashPSArgs : DoQueryHashPS(k)

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

====
