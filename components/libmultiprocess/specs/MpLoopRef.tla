---- MODULE MpLoopRef ----
EXTENDS MpLoop

AbsHasErr == err # {}

If == INSTANCE MpLoop_If WITH
    HasClientRef <- ImplOwnsClient,
    absEl <- el,
    absConn <- conn,
    absPAlive <- pAlive,
    absQAlive <- qAlive,
    absRAlive <- rAlive,
    absHasErr <- AbsHasErr

RefTypeOK == If!AbsTypeOK
RefNoError == If!AbsNoError
RefHelpers ==
    /\ If!CanServeSync(el) => ~fnsReset
    /\ If!IsLoopDead(el) => (ath # "r_sync" /\ upc # "q_sync" /\ If!AllObjectsCleaned(pAlive, qAlive, rAlive))
    /\ (stops > 0) => If!AllObjectsCleaned(pAlive, qAlive, rAlive)
RefSpec == If!AbsSpec

====
