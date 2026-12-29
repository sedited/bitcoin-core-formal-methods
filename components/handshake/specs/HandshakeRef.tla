---- MODULE HandshakeRef ----
EXTENDS Handshake

AbsPhase ==
    [e \in E |->
        IF n[e].disc THEN "disc"
        ELSE IF n[e].conn THEN "conn"
        ELSE IF n[e].ver # 0 THEN "ver"
        ELSE "init"]

AbsWtx == [e \in E |-> n[e].wtx]
AbsA2 == [e \in E |-> n[e].a2]
AbsRc == [e \in E |-> n[e].rc]

If == INSTANCE Handshake_If WITH
    Endpoints <- E,
    absPhase <- AbsPhase,
    absWtx <- AbsWtx,
    absA2 <- AbsA2,
    absRc <- AbsRc

RefTypeOK == If!AbsTypeOK
RefReconValid == If!AbsReconValid
RefHelpers ==
    /\ \A e \in E : If!IsHandshaked(AbsPhase[e]) = (~n[e].disc /\ n[e].conn)
    /\ \A e \in E : If!CanAcceptNeg(AbsPhase[e]) = (~n[e].disc /\ n[e].ver # 0 /\ ~n[e].conn)
    /\ \A e \in E : If!CanAcceptPostVerack(AbsPhase[e]) = (~n[e].disc /\ n[e].conn)
    /\ \A e \in E : If!ReconSurvivesVerack(n[e].wtx, n[e].rc) = (IF n[e].wtx /\ n[e].rc = "reg" THEN "reg" ELSE "none")
RefSpec == If!AbsSpec

====
