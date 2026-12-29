---- MODULE MsgFlowRef ----
EXTENDS MsgFlow

AbsRecvBytes == [p \in P |-> QS(p)]
AbsSendBytes == [p \in P |-> SM(p)]

If == INSTANCE MsgFlow_If WITH
    Peers <- P,
    RecvCap <- RB,
    SendCap <- SB,
    TimeoutCap <- TT,
    absRecvBytes <- AbsRecvBytes,
    absSendBytes <- AbsSendBytes,
    absPauseRecv <- pr,
    absPauseSend <- ps,
    absPauseAge <- pss,
    absDisc <- disc

RefTypeOK == If!AbsTypeOK
RefPauseExact == If!AbsPauseExact
RefHelpers ==
    /\ \A p \in P : If!RecvPaused(QS(p), RB) = pr[p]
    /\ \A p \in P : If!SendPaused(SM(p), SB) = ps[p]
    /\ \A p \in P : If!PauseTimedOut(pss[p], TT) = (pss[p] > TT)
    /\ \A p \in P : If!RecvBoundOk(QS(p), RB, MaxSz + Chunk - 1) = (QS(p) <= RB + MaxSz + Chunk - 1)
    /\ \A p \in P : If!SendBoundOk(SM(p), SB, SendSlackS - SB) = (SM(p) <= SendSlackS)
RefSpec == If!AbsSpec

====
