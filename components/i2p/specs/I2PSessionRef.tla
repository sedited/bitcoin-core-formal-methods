---- MODULE I2PSessionRef ----
EXTENDS I2PSession

AbsPhase ==
    IF listening THEN "LISTENING"
    ELSE IF ctrlSock /\ ctrlAlive THEN "READY"
    ELSE IF ctrlSock THEN "DEAD_CTRL"
    ELSE "IDLE"

If == INSTANCE I2PSession_If WITH
    Transient <- Transient,
    absPhase <- AbsPhase,
    absKeySaved <- keyOnDisk,
    absLastProxyErr <- lastProxyErr

RefTypeOK == If!AbsTypeOK
RefTransientNoDisk == If!AbsTransientNoDisk
RefHelpers ==
    /\ If!IsActivePhase(AbsPhase) = (listening \/ (ctrlSock /\ ctrlAlive))
    /\ If!IsPortAllowed(0)
    /\ ~If!IsPortAllowed(8333)
    /\ If!IsPeerConnectError("CANT_REACH_PEER")
    /\ If!IsPeerConnectError("TIMEOUT")
    /\ ~If!IsPeerConnectError("I2P_ERROR")
    /\ If!NeedsSessionTeardown("INVALID_ID")
    /\ ~If!NeedsSessionTeardown("I2P_ERROR")
RefSpec == If!AbsSpec

====
