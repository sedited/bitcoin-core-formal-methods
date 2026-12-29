---------------------------- MODULE MpThreadMap ----------------------------
EXTENDS Naturals, Sequences, FiniteSets, Util

CONSTANTS TOn, UOn, RemoteOn, OldThreadMap, OldHandler, DtorSkipsFree

VARIABLES
    conn,
    list,
    elpc,
    elret,
    xOwner,
    xDcb,
    xConn,
    xFreed,
    pConn,
    tpc,
    tSync,
    upc,
    uSync,
    net,
    handler,
    deletes,
    err

vars == <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tpc, tSync,
          upc, uSync, net, handler, deletes, err>>

Init ==
    /\ conn = "up" /\ list = <<"st_X", "base_X", "base_P">>
    /\ elpc = "idle" /\ elret = "none"
    /\ xOwner = "map" /\ xDcb = TRUE /\ xConn = TRUE /\ xFreed = FALSE
    /\ pConn = TRUE
    /\ tpc = "run" /\ tSync = FALSE
    /\ upc = "run" /\ uSync = FALSE
    /\ net = "up" /\ handler = "idle"
    /\ deletes = 0 /\ err = {}

FlagErr(cond, name) == err \cup Flag(cond, name)

StartDelete(who) ==
    /\ deletes' = deletes + 1
    /\ IF conn = "up"
          THEN conn' = "dtor" /\ elpc' = "dtor" /\ elret' = who /\ err' = err
          ELSE conn' = conn /\ elpc' = elpc /\ elret' = elret /\ err' = err \cup {"conn_double_delete"}

-----------------------------------------------------------------------------

NetDown ==
    /\ RemoteOn /\ net = "up" /\ conn = "up" /\ elpc = "idle"
    /\ net' = "down" /\ handler' = "fired"
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tpc,
                   tSync, upc, uSync, deletes, err>>

HandlerMove ==
    /\ OldHandler /\ elpc = "idle" /\ handler = "fired" /\ conn # "gone"
    /\ handler' = "moved"
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tpc,
                   tSync, upc, uSync, net, deletes, err>>

HandlerRun ==
    /\ elpc = "idle"
    /\ handler = IF OldHandler THEN "moved" ELSE "fired"
    /\ handler' = "ran"
    /\ IF ~OldHandler /\ conn # "up"
          THEN UNCHANGED <<conn, elpc, elret, deletes, err>>
          ELSE StartDelete("handler")
    /\ UNCHANGED <<list, xOwner, xDcb, xConn, xFreed, pConn, tpc, tSync, upc, uSync, net>>

HandlerCanceled ==
    /\ OldHandler /\ conn = "gone" /\ handler = "fired"
    /\ handler' = "ran"
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tpc,
                   tSync, upc, uSync, net, deletes, err>>

DtorStep ==
    /\ elpc = "dtor" /\ list # <<>>
    /\ LET cb == Head(list) IN
       CASE cb = "st_X" ->
              IF OldThreadMap THEN
                  /\ IF xOwner = "map"
                        THEN /\ xOwner' = "EL" /\ xDcb' = FALSE
                             /\ LET l0 == Tail(list) IN
                                /\ err' = FlagErr(xFreed, "x_double_destroy") \cup (IF xFreed THEN {"x_use_after_free"} ELSE {})
                                /\ xFreed' = TRUE
                                /\ list' = IF xConn THEN Remove(l0, "base_X") ELSE l0
                        ELSE
                             /\ xOwner' = xOwner /\ xDcb' = FALSE
                             /\ err' = err \cup {"x_double_destroy"}
                             /\ xFreed' = TRUE
                             /\ list' = Tail(list)
                  /\ UNCHANGED <<xConn, pConn>>
              ELSE
                  IF xOwner = "map"
                     THEN /\ xOwner' = "EL" /\ xDcb' = FALSE
                          /\ LET l0 == Tail(list) IN
                             /\ err' = FlagErr(xFreed, "x_double_destroy")
                             /\ xFreed' = (xFreed \/ ~DtorSkipsFree)
                             /\ list' = IF xConn THEN Remove(l0, "base_X") ELSE l0
                          /\ UNCHANGED <<xConn, pConn>>
                     ELSE /\ list' = Tail(list)
                          /\ UNCHANGED <<xOwner, xDcb, xConn, xFreed, pConn, err>>
         [] cb = "base_X" ->
              /\ err' = FlagErr(xFreed, "x_use_after_free")
              /\ xConn' = FALSE
              /\ list' = Tail(list)
              /\ UNCHANGED <<xOwner, xDcb, xFreed, pConn>>
         [] cb = "base_P" ->
              /\ pConn' = FALSE
              /\ list' = Tail(list)
              /\ UNCHANGED <<xOwner, xDcb, xConn, xFreed, err>>
    /\ UNCHANGED <<conn, elpc, elret, tpc, tSync, upc, uSync, net, handler, deletes>>

DtorDone ==
    /\ elpc = "dtor" /\ list = <<>>
    /\ conn' = "gone" /\ elpc' = "idle"
    /\ IF elret = "U"
          THEN uSync' = FALSE /\ pConn' = FALSE
          ELSE UNCHANGED <<uSync, pConn>>
    /\ UNCHANGED <<list, elret, xOwner, xDcb, xConn, xFreed, tpc, tSync, upc, net, handler,
                   deletes, err>>

ServeT ==
    /\ elpc = "idle" /\ tSync
    /\ tSync' = FALSE
    /\ CASE tpc = "x_sync" ->
              /\ err' = FlagErr(xDcb /\ xConn /\ conn = "gone", "list_use_after_free")
              /\ list' = IF xDcb /\ xConn THEN Remove(list, "st_X") ELSE list
              /\ UNCHANGED <<xFreed>>
         [] tpc = "x_base" ->
              /\ err' = FlagErr(xFreed, "x_double_destroy")
              /\ list' = IF xConn THEN Remove(list, "base_X") ELSE list
              /\ xFreed' = TRUE
    /\ UNCHANGED <<conn, elpc, elret, xOwner, xDcb, xConn, pConn, tpc, upc, uSync, net,
                   handler, deletes>>

ServeU ==
    /\ elpc = "idle" /\ uSync /\ upc = "p_sync"
    /\ IF pConn
          THEN /\ list' = Remove(list, "base_P")
               /\ StartDelete("U")
               /\ UNCHANGED <<uSync, pConn>>
          ELSE /\ uSync' = FALSE
               /\ UNCHANGED <<list, conn, elpc, elret, deletes, err, pConn>>
    /\ UNCHANGED <<xOwner, xDcb, xConn, xFreed, tpc, tSync, upc, net, handler>>

-----------------------------------------------------------------------------

TExit ==
    /\ TOn /\ tpc = "run"
    /\ IF xOwner = "map"
          THEN /\ xOwner' = "T" /\ tpc' = "x_sync" /\ tSync' = TRUE
          ELSE /\ xOwner' = xOwner /\ tpc' = "done" /\ tSync' = FALSE
    /\ UNCHANGED <<conn, list, elpc, elret, xDcb, xConn, xFreed, pConn, upc, uSync, net,
                   handler, deletes, err>>

TAfterXSync ==
    /\ tpc = "x_sync" /\ ~tSync
    /\ tpc' = "x_base" /\ tSync' = TRUE
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, upc, uSync,
                   net, handler, deletes, err>>

TAfterBase ==
    /\ tpc = "x_base" /\ ~tSync
    /\ tpc' = "done"
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tSync, upc,
                   uSync, net, handler, deletes, err>>

UDestroy ==
    /\ UOn /\ upc = "run"
    /\ upc' = "p_sync" /\ uSync' = TRUE
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tpc, tSync,
                   net, handler, deletes, err>>

UAfter ==
    /\ upc = "p_sync" /\ ~uSync
    /\ upc' = "done"
    /\ UNCHANGED <<conn, list, elpc, elret, xOwner, xDcb, xConn, xFreed, pConn, tpc, tSync,
                   uSync, net, handler, deletes, err>>

-----------------------------------------------------------------------------

Done ==
    /\ elpc = "idle" /\ ~tSync /\ ~uSync
    /\ tpc \in {"run", "done"} /\ upc \in {"run", "done"}
    /\ handler \in {"idle", "ran"}

Next ==
    \/ NetDown \/ HandlerMove \/ HandlerRun \/ HandlerCanceled
    \/ DtorStep \/ DtorDone \/ ServeT \/ ServeU
    \/ TExit \/ TAfterXSync \/ TAfterBase \/ UDestroy \/ UAfter
    \/ (Done /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(HandlerMove)
    /\ WF_vars(HandlerRun)
    /\ WF_vars(HandlerCanceled)
    /\ WF_vars(DtorStep)
    /\ WF_vars(DtorDone)
    /\ WF_vars(ServeT)
    /\ WF_vars(ServeU)
    /\ WF_vars(TAfterXSync)
    /\ WF_vars(TAfterBase)
    /\ WF_vars(UAfter)

NoErrors == err = {}

XDestroyedAtEnd == (tpc = "done" /\ conn = "gone" /\ elpc = "idle" /\ ~tSync) => xFreed

W_ThreadTookEntry == ~(xOwner = "T" /\ conn = "dtor")
W_HandlerDeletes == ~(conn = "gone" /\ elret = "handler")
W_OwnerDeletesAfterRemote == ~(conn = "gone" /\ elret = "U" /\ net = "down")
W_ThreadSyncAfterConnGone == ~(tpc = "x_sync" /\ tSync /\ conn = "gone")

TypeOK ==
    /\ conn \in {"up", "dtor", "gone"}
    /\ list \in Seq({"st_X", "base_X", "base_P"})
    /\ elpc \in {"idle", "dtor"}
    /\ elret \in {"none", "handler", "U"}
    /\ xOwner \in {"map", "EL", "T"}
    /\ xDcb \in BOOLEAN
    /\ xConn \in BOOLEAN
    /\ xFreed \in BOOLEAN
    /\ pConn \in BOOLEAN
    /\ tpc \in {"run", "x_sync", "x_base", "done"}
    /\ tSync \in BOOLEAN
    /\ upc \in {"run", "p_sync", "done"}
    /\ uSync \in BOOLEAN
    /\ net \in {"up", "down"}
    /\ handler \in {"idle", "fired", "moved", "ran"}
    /\ deletes \in 0..2
    /\ err \subseteq {"conn_double_delete", "x_double_destroy", "x_use_after_free", "list_use_after_free"}
    /\ Len(list) <= 3

ThreadExitEventuallyFinishes ==
    (tpc # "run") ~> (tpc = "done")

OwnerDestroyEventuallyFinishes ==
    (upc # "run") ~> (upc = "done")

ConnDtorEventuallyFinishes ==
    (conn = "dtor") ~> (conn = "gone")

XEventuallyFreedWhenDone ==
    (tpc = "done" /\ conn = "gone") ~> xFreed

=============================================================================
