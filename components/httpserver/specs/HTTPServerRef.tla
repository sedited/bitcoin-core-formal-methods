---- MODULE HTTPServerRef ----
EXTENDS HTTPServer

AbsConn ==
    [c \in C |->
        IF s[c].conn = "open" THEN "open"
        ELSE IF s[c].conn \in {"erased", "dead"} THEN "gone"
        ELSE "none"]

If == INSTANCE HTTPServer_If WITH
    Clients <- C,
    MaxConn <- MaxConn,
    QDepth <- QDepth,
    absConn <- AbsConn,
    absQLen <- Len(pool.q),
    absRunning <- pool.on,
    absInterrupted <- pool.int,
    absStopAcc <- m.stopAcc

RefTypeOK == If!AbsTypeOK
RefConnLimit == If!AbsConnLimit
RefHelpers ==
    /\ If!CanAcceptConn(OpenCount, m.stopAcc) = (~m.stopAcc /\ OpenCount < MaxConn)
    /\ If!QueueAccepts(Len(pool.q), pool.on, pool.int) = (Len(pool.q) < QDepth /\ pool.on /\ ~pool.int)
    /\ If!KeepAliveAfterReply(FALSE, TRUE, FixThrowClose) = (~FixThrowClose)
    /\ If!KeepAliveAfterReply(TRUE, FALSE, FixThrowClose) = FALSE
    /\ If!PostInterruptAccepts(pool.on, pool.int) = (pool.on /\ ~pool.int)
RefSpec == If!AbsSpec

====
