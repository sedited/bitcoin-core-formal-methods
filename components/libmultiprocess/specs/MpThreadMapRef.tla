---- MODULE MpThreadMapRef ----
EXTENDS MpThreadMap

AbsHasErr == err # {}

If == INSTANCE MpThreadMap_If WITH
    absConn <- conn,
    absOwner <- xOwner,
    absXFreed <- xFreed,
    absHasErr <- AbsHasErr

RefTypeOK == If!AbsTypeOK
RefNoError == If!AbsNoError
RefHelpers ==
    /\ If!CanStartConnDelete(conn) => deletes = 0
    /\ ~If!CanStartConnDelete(conn) => deletes = 1
    /\ If!EntryOwnedByMap(xOwner) => (~xFreed /\ tpc = "run" /\ xDcb)
    /\ If!EntryCleaned(conn, xOwner, xFreed)
RefSpec == If!AbsSpec

====
