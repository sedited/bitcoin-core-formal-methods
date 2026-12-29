------------------------------ MODULE MpLoop ------------------------------
EXTENDS Naturals, FiniteSets, Util

CONSTANTS NoAsyncRef, RefAfterPop, ImplOwnsClient, EarlyQRelease, ConstructFailOn, SyncThrowOn, MutL16, MutL12

VARIABLES
    refs,
    pending,
    fnsReset,
    stops,
    el,
    conn,
    pAlive, qAlive, rAlive,
    ath,
    upc,
    err,
    qcb

vars == <<refs, pending, fnsReset, stops, el, conn, pAlive, qAlive, rAlive, ath, upc, err, qcb>>

Init ==
    /\ refs = {"E", "C", "P", "Q"} \cup (IF ImplOwnsClient THEN {"R"} ELSE {})
    /\ pending = {} /\ fnsReset = FALSE /\ stops = 0
    /\ el = "run" /\ conn = "up"
    /\ pAlive = TRUE /\ qAlive = TRUE /\ rAlive = ImplOwnsClient
    /\ ath = "none" /\ upc = "idle"
    /\ err = {}
    /\ qcb = TRUE

Release(h, pend) ==
    /\ refs' = refs \ {h}
    /\ stops' = IF refs' = {} /\ pend = {} THEN stops + 1 ELSE stops

ELServes == el = "run"
SyncDead == el \in {"exiting", "returned", "destroyed", "unwound"}

-----------------------------------------------------------------------------

ERelease ==
    /\ "E" \in refs
    /\ Release("E", pending)
    /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
    /\ UNCHANGED <<qcb, pending, fnsReset, el, conn, pAlive, qAlive, rAlive, ath, upc>>

DiscRpcReset ==
    /\ el = "run" /\ conn = "up" /\ pAlive
    /\ pAlive' = FALSE
    /\ pending' = pending \cup {"P"}
    /\ err' = err \cup Flag(fnsReset, "async_cleanup_after_reset")
    /\ ath' = IF ath = "none" THEN "waiting" ELSE ath
    /\ Release("P", pending')
    /\ el' = "disc"
    /\ UNCHANGED <<qcb, fnsReset, conn, qAlive, rAlive, upc>>

DiscFinish ==
    /\ el = "disc"
    /\ conn' = "gone" /\ el' = "run"
    /\ Release("C", pending)
    /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice") \cup Flag(qcb /\ ~qAlive, "stale_cleanup_run")
    /\ qcb' = FALSE
    /\ UNCHANGED <<pending, fnsReset, pAlive, qAlive, rAlive, ath, upc>>

AsyncTake ==
    /\ ath = "waiting" /\ pending # {} /\ ~fnsReset
    /\ pending' = {}
    /\ IF NoAsyncRef
          THEN refs' = refs /\ ath' = "running" /\ err' = err
          ELSE IF RefAfterPop
               THEN refs' = refs /\ ath' = "popped" /\ err' = err
               ELSE /\ refs' = refs \cup {"A"} /\ ath' = "running"
                    /\ err' = err \cup Flag(refs = {} /\ stops > 0, "reference_after_stop")
    /\ UNCHANGED <<qcb, fnsReset, stops, el, conn, pAlive, qAlive, rAlive, upc>>

AsyncLateRef ==
    /\ ath = "popped"
    /\ refs' = refs \cup {"A"} /\ ath' = "running"
    /\ err' = err \cup Flag(refs = {} /\ stops > 0, "reference_after_stop")
    /\ UNCHANGED <<qcb, pending, fnsReset, stops, el, conn, pAlive, qAlive, rAlive, upc>>

AsyncDropR ==
    /\ ath = "running" /\ rAlive
    /\ ath' = "r_sync"
    /\ err' = err \cup Flag(SyncDead, "sync_after_loop_exit")
    /\ UNCHANGED <<qcb, refs, pending, fnsReset, stops, el, conn, pAlive, qAlive, rAlive, upc>>

AsyncRSynced ==
    /\ ath = "r_sync" /\ ELServes
    /\ rAlive' = FALSE /\ ath' = "running"
    /\ Release("R", pending)
    /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
    /\ UNCHANGED <<qcb, pending, fnsReset, el, conn, pAlive, qAlive, upc>>

AsyncDone ==
    /\ ath = "running" /\ ~rAlive
    /\ ath' = "waiting"
    /\ IF "A" \in refs
          THEN Release("A", pending) /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
          ELSE UNCHANGED <<refs, stops, err>>
    /\ UNCHANGED <<qcb, pending, fnsReset, el, conn, pAlive, qAlive, rAlive, upc>>

AsyncExit ==
    /\ ath = "waiting" /\ fnsReset
    /\ ath' = "exited"
    /\ UNCHANGED <<qcb, refs, pending, fnsReset, stops, el, conn, pAlive, qAlive, rAlive, upc, err>>

UDropQ ==
    /\ upc = "idle" /\ qAlive
    /\ upc' = "q_sync"
    /\ IF EarlyQRelease THEN Release("Q", pending) ELSE UNCHANGED <<refs, stops>>
    /\ err' = err \cup Flag(SyncDead, "sync_after_loop_exit") \cup Flag(stops' > 1, "stop_fulfilled_twice")
    /\ UNCHANGED <<qcb, pending, fnsReset, el, conn, pAlive, qAlive, rAlive, ath>>

USynced ==
    /\ upc = "q_sync" /\ ELServes
    /\ qAlive' = FALSE /\ upc' = "done" /\ qcb' = FALSE
    /\ IF conn = "up" /\ pAlive
          THEN /\ pAlive' = FALSE
               /\ pending' = pending \cup {"P"}
               /\ ath' = IF ath = "none" THEN "waiting" ELSE ath
               /\ el' = "disc"
               /\ refs' = refs \ (IF EarlyQRelease THEN {"P"} ELSE {"Q", "P"})
               /\ stops' = IF refs' = {} /\ pending' = {} THEN stops + 1 ELSE stops
               /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
                             \cup Flag(fnsReset, "async_cleanup_after_reset")
          ELSE /\ IF EarlyQRelease THEN UNCHANGED <<refs, stops>> ELSE Release("Q", pending)
               /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
               /\ UNCHANGED <<pending, el, pAlive, ath>>
    /\ UNCHANGED <<fnsReset, conn, rAlive>>

USyncThrows ==
    /\ SyncThrowOn /\ upc = "q_sync" /\ ELServes
    /\ IF MutL12
          THEN /\ el' = "unwound"
               /\ UNCHANGED <<refs, pending, fnsReset, stops, conn, pAlive, qAlive, rAlive, ath, upc, err, qcb>>
          ELSE /\ qAlive' = FALSE /\ upc' = "done" /\ qcb' = FALSE
               /\ IF EarlyQRelease THEN UNCHANGED <<refs, stops>> ELSE Release("Q", pending)
               /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
               /\ UNCHANGED <<pending, fnsReset, el, conn, pAlive, rAlive, ath>>

AsyncRThrows ==
    /\ SyncThrowOn /\ ath = "r_sync" /\ ELServes
    /\ IF MutL12
          THEN /\ el' = "unwound"
               /\ UNCHANGED <<refs, pending, fnsReset, stops, conn, pAlive, qAlive, rAlive, ath, upc, err, qcb>>
          ELSE /\ rAlive' = FALSE /\ ath' = "running"
               /\ Release("R", pending)
               /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
               /\ UNCHANGED <<qcb, pending, fnsReset, el, conn, pAlive, qAlive, upc>>

UConstructFails ==
    /\ ConstructFailOn /\ upc = "idle" /\ qAlive /\ qcb /\ el = "run"
    /\ IF MutL16
       THEN /\ qAlive' = FALSE /\ upc' = "done"
            /\ Release("Q", pending)
            /\ err' = err \cup Flag(stops' > 1, "stop_fulfilled_twice")
            /\ UNCHANGED qcb
       ELSE /\ upc' = "q_sync"
            /\ err' = err \cup Flag(SyncDead, "sync_after_loop_exit")
            /\ UNCHANGED <<refs, stops, qAlive, qcb>>
    /\ UNCHANGED <<pending, fnsReset, el, conn, pAlive, rAlive, ath>>

LoopWakes ==
    /\ el = "run" /\ stops > 0
    /\ el' = "exiting"
    /\ UNCHANGED <<qcb, refs, pending, fnsReset, stops, conn, pAlive, qAlive, rAlive, ath, upc, err>>

LoopReturns ==
    /\ el = "exiting"
    /\ err' = err \cup Flag(pending # {}, "async_cleanup_dropped")
                  \cup Flag(ath \in {"popped", "running", "r_sync"} /\ "A" \notin refs, "loop_exit_during_cleanup")
    /\ fnsReset' = TRUE /\ pending' = {} /\ el' = "returned"
    /\ UNCHANGED <<qcb, refs, stops, conn, pAlive, qAlive, rAlive, ath, upc>>

Destroy ==
    /\ el = "returned" /\ ath \in {"none", "exited"}
    /\ el' = "destroyed"
    /\ err' = err \cup Flag(refs # {}, "loop_destroyed_with_references")
    /\ UNCHANGED <<qcb, refs, pending, fnsReset, stops, conn, pAlive, qAlive, rAlive, ath, upc>>

-----------------------------------------------------------------------------

Done == el = "destroyed"

Next ==
    \/ ERelease \/ DiscRpcReset \/ DiscFinish
    \/ AsyncTake \/ AsyncLateRef \/ AsyncDropR \/ AsyncRSynced \/ AsyncDone \/ AsyncExit
    \/ UDropQ \/ USynced \/ USyncThrows \/ AsyncRThrows \/ UConstructFails
    \/ LoopWakes \/ LoopReturns \/ Destroy
    \/ (Done /\ UNCHANGED vars)

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(DiscFinish)
    /\ WF_vars(AsyncTake)
    /\ WF_vars(AsyncLateRef)
    /\ WF_vars(AsyncDropR)
    /\ WF_vars(AsyncRSynced)
    /\ WF_vars(AsyncDone)
    /\ WF_vars(AsyncExit)
    /\ WF_vars(USynced)
    /\ WF_vars(LoopWakes)
    /\ WF_vars(LoopReturns)
    /\ WF_vars(Destroy)

NoErrors == err = {}

NoStaleCleanup == qcb => qAlive

NoStrandedSync == SyncDead => (ath # "r_sync" /\ upc # "q_sync")

LoopStopsOnce == stops <= 1

NoRunningAfterReset == fnsReset => (ath \in {"waiting", "exited", "none"} /\ pending = {})

NoDestroyedWithAsync == el = "destroyed" => (ath \in {"none", "exited"} /\ refs = {} /\ pending = {})

NoRefLossOnStop == stops > 0 => (refs = {} /\ pending = {})

W_UserDtorDuringTeardown == ~(ath \in {"running", "r_sync"} /\ el = "disc")
W_BothSyncing == ~(ath = "r_sync" /\ upc = "q_sync")
W_CleanExit == ~(el = "destroyed" /\ ath = "exited" /\ upc = "done")

TypeOK ==
    /\ refs \subseteq {"E", "C", "P", "Q", "R", "A"}
    /\ pending \subseteq {"P"}
    /\ fnsReset \in BOOLEAN
    /\ stops \in 0..6
    /\ el \in {"run", "disc", "exiting", "returned", "destroyed", "unwound"}
    /\ conn \in {"up", "gone"}
    /\ pAlive \in BOOLEAN
    /\ qAlive \in BOOLEAN
    /\ rAlive \in BOOLEAN
    /\ ath \in {"none", "waiting", "running", "popped", "r_sync", "exited"}
    /\ upc \in {"idle", "q_sync", "done"}
    /\ err \subseteq {"stop_fulfilled_twice", "async_cleanup_after_reset", "stale_cleanup_run", "reference_after_stop",
                      "sync_after_loop_exit", "async_cleanup_dropped", "loop_exit_during_cleanup",
                      "loop_destroyed_with_references"}
    /\ qcb \in BOOLEAN

SyncCallEventuallyCompletes ==
    /\ (upc = "q_sync") ~> (upc = "done")
    /\ (ath = "r_sync") ~> (ath # "r_sync")

StoppedLoopEventuallyDestroyed ==
    (stops > 0) ~> (el = "destroyed")

AsyncCleanupEventuallyDrains ==
    (pending # {}) ~> (pending = {})

=============================================================================
