---- MODULE ReorgTxRelayLink ----
EXTENDS ReorgTxRelay

VARIABLE obs

LinkInit == Init /\ obs = <<"init">>

LRecvInv(t) ==
    /\ workset = {}
    /\ RecvInv(t)
    /\ obs' = <<"inv", t, IF AlreadyHave(t, TRUE) THEN "have" ELSE "new">>

LGetRequestsToSend ==
    /\ GetRequestsToSend
    /\ obs' = <<"getreq", {t \in ScenTxs : req[t] = "CAND" /\ (~AlreadyHave(t, FALSE) \/ Mut = "skip_getreq_forget")}>>

LRecvTxParent(t) ==
    /\ workset = {}
    /\ RecvTxParent(t)
    /\ obs' = <<"tx", t>>

LRecvTxChild(c) ==
    /\ workset = {}
    /\ RecvTxChild(c)
    /\ obs' = <<"tx", c>>

LProcessOrphanTx ==
    /\ ProcessOrphanTx
    /\ obs' = <<"recons">>

LVsDispatch ==
    /\ VsDispatch
    /\ obs' = <<"vs", VS!VsHead(sigQ)>>

LMineB1 == MineB1 /\ obs' = <<"mine", "b1">>
LMineB2 == MineB2 /\ obs' = <<"mine", "b2">>
LInvalidateB1 == InvalidateB1 /\ obs' = <<"inval", "b1">>
LMineF1 == MineF1 /\ obs' = <<"mine", "f1">>
LInvalidateF1 == InvalidateF1 /\ obs' = <<"inval", "f1">>
LMineS1 == MineS1 /\ obs' = <<"mine", "s1">>
LMineS2 == MineS2 /\ obs' = <<"mine", "s2">>
LReorgToFc3 == ReorgToFc3 /\ obs' = <<"reorg", "fc3">>
LMineE1 == MineE1 /\ obs' = <<"mine", "e1">>
LInvalidateE1 == InvalidateE1 /\ obs' = <<"inval", "e1">>
LMineBlkLow == MineBlkLow /\ obs' = <<"mine", "blkLow">>
LInvalidateBlkLow == InvalidateBlkLow /\ obs' = <<"inval", "blkLow">>
LMineDeep11 == MineDeep11 /\ obs' = <<"mine", "deep11">>
LInvalidateDeep11 == InvalidateDeep11 /\ obs' = <<"inval", "deep11">>

LinkNext ==
    \/ \E t \in ScenTxs : LRecvInv(t)
    \/ LGetRequestsToSend
    \/ \E t \in ScenTxs \ ScenOrphs : LRecvTxParent(t)
    \/ \E c \in ScenOrphs : LRecvTxChild(c)
    \/ LProcessOrphanTx
    \/ LVsDispatch
    \/ LMineB1
    \/ LMineB2
    \/ LInvalidateB1
    \/ LMineF1
    \/ LInvalidateF1
    \/ LMineS1
    \/ LMineS2
    \/ LReorgToFc3
    \/ LMineE1
    \/ LInvalidateE1
    \/ LMineBlkLow
    \/ LInvalidateBlkLow
    \/ LMineDeep11
    \/ LInvalidateDeep11

LinkSpec == LinkInit /\ [][LinkNext]_<<vars, obs>>

====
