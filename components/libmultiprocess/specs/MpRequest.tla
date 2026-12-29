---------------------------- MODULE MpRequest ----------------------------
EXTENDS Naturals, FiniteSets, Util

CONSTANTS N, ParamClient, DisconnectOn, EagerThen,
          FixDeadlock, MutDestroyLocks,
          NoCanceledCheck, NoClearOnCancel, NoCancelLock,
          ClientReleaseOn, NoSelfRef, DestroyReq,
          DestroyThrowOn, MutL11

ASSUME N \in 1..3

Reqs == 1..N

VARIABLES
    elpc,
    elr,
    elret,
    wpc,
    wr,
    syncReq,
    waiterFn,
    ready,
    rq,
    probe,
    monAlive,
    canceled,
    onCancel,
    cm,
    frame,
    reqCanceled,
    params,
    entry,
    inserted,
    conn,
    pclient,
    outcome,
    err,
    selfRef,
    clientRef,
    tsState,
    wExited,
    elsave

vars == <<elpc, elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
          monAlive, canceled, onCancel, cm, frame, reqCanceled, params, entry,
          inserted, conn, pclient, outcome, err,
          selfRef, clientRef, tsState, wExited, elsave>>

tsVars == <<selfRef, clientRef, tsState, wExited, elsave>>

Init ==
    /\ elpc = "idle" /\ elr = 0 /\ elret = "idle"
    /\ wpc = "idle" /\ wr = 0 /\ syncReq = "none" /\ waiterFn = 0
    /\ ready = [i \in 0..N |-> IF i = 0 THEN "fulfilled" ELSE "pending"]
    /\ rq = [r \in Reqs |-> "absent"]
    /\ probe = [r \in Reqs |-> FALSE]
    /\ monAlive = [r \in Reqs |-> FALSE]
    /\ canceled = [r \in Reqs |-> FALSE]
    /\ onCancel = [r \in Reqs |-> FALSE]
    /\ cm = [r \in Reqs |-> "none"]
    /\ frame = [r \in Reqs |-> FALSE]
    /\ reqCanceled = [r \in Reqs |-> FALSE]
    /\ params = [r \in Reqs |-> FALSE]
    /\ entry = FALSE
    /\ inserted = [r \in Reqs |-> FALSE]
    /\ conn = "up"
    /\ pclient = [r \in Reqs |-> "none"]
    /\ outcome = [r \in Reqs |-> "none"]
    /\ err = {}
    /\ selfRef = [r \in Reqs |-> "none"]
    /\ clientRef = TRUE
    /\ tsState = "alive"
    /\ wExited = FALSE
    /\ elsave = "idle"

FlagErr(cond, name) == err \cup Flag(cond, name)

ContinuationReady ==
    \E r \in Reqs : rq[r] = "queued" /\ ready[r - 1] = "fulfilled"

NoRefs == ~clientRef /\ \A r \in Reqs : selfRef[r] = "none"
TsDue == tsState = "alive" /\ NoRefs

ELFree == elpc = "idle" /\ ~(EagerThen /\ ContinuationReady) /\ ~TsDue

-----------------------------------------------------------------------------

Arrive(r) ==
    /\ ELFree /\ conn = "up" /\ rq[r] = "absent"
    /\ \A s \in Reqs : s < r => rq[s] # "absent"
    /\ clientRef /\ tsState = "alive"
    /\ selfRef' = IF NoSelfRef THEN selfRef ELSE [selfRef EXCEPT ![r] = "held"]
    /\ rq' = [rq EXCEPT ![r] = "queued"]
    /\ probe' = [probe EXCEPT ![r] = TRUE]
    /\ monAlive' = [monAlive EXCEPT ![r] = TRUE]
    /\ params' = [params EXCEPT ![r] = TRUE]
    /\ UNCHANGED <<elpc, elr, elret, wpc, wr, syncReq, waiterFn, ready,
                   canceled, onCancel, cm, frame, reqCanceled, entry, inserted,
                   conn, pclient, outcome, err,
                   clientRef, tsState, wExited, elsave>>

Dispatch(r) ==
    /\ elpc = "idle" /\ rq[r] = "queued" /\ ready[r - 1] = "fulfilled"
    /\ err' = FlagErr(waiterFn # 0, "posted_false")
    /\ waiterFn' = r
    /\ rq' = [rq EXCEPT ![r] = "posted"]
    /\ UNCHANGED <<elpc, elr, elret, wpc, wr, syncReq, ready, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params,
                   entry, inserted, conn, pclient, outcome>>
    /\ UNCHANGED tsVars

CancelProbe(r, ret) ==
    IF rq[r] = "queued" THEN
        /\ rq' = [rq EXCEPT ![r] = "dropped"]
        /\ probe' = [probe EXCEPT ![r] = FALSE]
        /\ monAlive' = [monAlive EXCEPT ![r] = FALSE]
        /\ params' = [params EXCEPT ![r] = FALSE]
        /\ outcome' = [outcome EXCEPT ![r] = "canceled"]
        /\ elpc' = ret
        /\ selfRef' = [selfRef EXCEPT ![r] = "none"]
        /\ UNCHANGED <<elr, elret, ready, canceled, onCancel, err>>
    ELSE
        /\ err' = FlagErr(~monAlive[r], "monitor_dead")
        /\ canceled' = [canceled EXCEPT ![r] = TRUE]
        /\ probe' = [probe EXCEPT ![r] = FALSE]
        /\ outcome' = [outcome EXCEPT ![r] = "canceled"]
        /\ IF onCancel[r]
              THEN elpc' = "oncancel" /\ elr' = r /\ elret' = ret /\ params' = params
              ELSE elpc' = ret /\ elr' = elr /\ elret' = elret
                   /\ params' = [params EXCEPT ![r] = FALSE]
        /\ UNCHANGED <<rq, monAlive, onCancel, ready, selfRef>>

OnCancelRun ==
    /\ elpc = "oncancel" /\ cm[elr] = "none"
    /\ err' = FlagErr(~frame[elr], "frame_dead")
    /\ reqCanceled' = [reqCanceled EXCEPT ![elr] = TRUE]
    /\ params' = [params EXCEPT ![elr] = FALSE]
    /\ elpc' = elret
    /\ UNCHANGED <<elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, entry, inserted, conn,
                   pclient, outcome>>
    /\ UNCHANGED tsVars

DisconnectStart ==
    /\ DisconnectOn /\ ELFree /\ conn = "up"
    /\ conn' = "closing" /\ elpc' = "disc_cancel"
    /\ UNCHANGED <<elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params,
                   entry, inserted, pclient, outcome, err>>
    /\ UNCHANGED tsVars

DiscCancel(r) ==
    /\ elpc = "disc_cancel" /\ probe[r] /\ ~TsDue
    /\ CancelProbe(r, "disc_cancel")
    /\ UNCHANGED <<wpc, wr, syncReq, waiterFn, cm, frame, reqCanceled, entry,
                   inserted, conn, pclient>>
    /\ UNCHANGED <<clientRef, tsState, wExited, elsave>>

DiscCleanup ==
    /\ elpc = "disc_cancel" /\ \A r \in Reqs : ~probe[r] /\ ~TsDue
    /\ entry' = FALSE
    /\ clientRef' = FALSE
    /\ pclient' = [r \in Reqs |-> IF pclient[r] = "live" THEN "disc" ELSE pclient[r]]
    /\ conn' = "gone" /\ elpc' = "idle"
    /\ UNCHANGED <<elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params,
                   inserted, outcome, err>>
    /\ UNCHANGED <<selfRef, tsState, wExited, elsave>>

ServeSync ==
    /\ ELFree /\ syncReq # "none"
    /\ syncReq' = "none"
    /\ CASE syncReq = "ready" ->
              /\ ready' = [ready EXCEPT ![wr] = "fulfilled"]
              /\ UNCHANGED <<rq, probe, monAlive, canceled, onCancel, reqCanceled,
                             params, entry, inserted, pclient, outcome, err>>
         [] syncReq = "first" ->
              IF canceled[wr] /\ ~NoCanceledCheck THEN
                  /\ reqCanceled' = [reqCanceled EXCEPT ![wr] = TRUE]
                  /\ UNCHANGED <<ready, rq, probe, monAlive, canceled, onCancel,
                                 params, entry, inserted, pclient, outcome, err>>
              ELSE
                  /\ err' = FlagErr(conn = "gone", "conn_dead")
                  /\ onCancel' = [onCancel EXCEPT ![wr] = TRUE]
                  /\ IF ~entry /\ conn # "gone"
                        THEN entry' = TRUE /\ inserted' = [inserted EXCEPT ![wr] = TRUE]
                        ELSE UNCHANGED <<entry, inserted>>
                  /\ UNCHANGED <<ready, rq, probe, monAlive, canceled, reqCanceled,
                                 params, pclient, outcome>>
         [] syncReq = "pclient_dtor" ->
              /\ err' = FlagErr(pclient[wr] = "live" /\ conn = "gone", "conn_dead")
              /\ pclient' = [pclient EXCEPT ![wr] = "none"]
              /\ UNCHANGED <<ready, rq, probe, monAlive, canceled, onCancel,
                             reqCanceled, params, entry, inserted, outcome>>
         [] syncReq = "destroy" ->
              UNCHANGED <<ready, rq, probe, monAlive, canceled, onCancel, reqCanceled,
                          params, entry, inserted, pclient, outcome, err>>
         [] syncReq = "final_clear" ->
              /\ onCancel' = IF NoClearOnCancel THEN onCancel
                             ELSE [onCancel EXCEPT ![wr] = FALSE]
              /\ IF inserted[wr]
                    THEN entry' = FALSE /\ inserted' = [inserted EXCEPT ![wr] = FALSE]
                    ELSE UNCHANGED <<entry, inserted>>
              /\ UNCHANGED <<ready, rq, probe, monAlive, canceled, reqCanceled,
                             params, pclient, outcome, err>>
         [] syncReq = "final_result" ->
              /\ monAlive' = [monAlive EXCEPT ![wr] = FALSE]
              /\ rq' = [rq EXCEPT ![wr] = "finished"]
              /\ selfRef' = IF selfRef[wr] = "held" THEN [selfRef EXCEPT ![wr] = "later"] ELSE selfRef
              /\ IF probe[wr]
                    THEN /\ outcome' = [outcome EXCEPT ![wr] = "ok"]
                         /\ probe' = [probe EXCEPT ![wr] = FALSE]
                         /\ params' = [params EXCEPT ![wr] = FALSE]
                    ELSE UNCHANGED <<outcome, probe, params>>
              /\ UNCHANGED <<ready, canceled, onCancel, reqCanceled, entry,
                             inserted, pclient, err>>
    /\ UNCHANGED <<elpc, elr, elret, wpc, wr, waiterFn, cm, frame, conn>>
    /\ UNCHANGED <<clientRef, tsState, wExited, elsave>>
    /\ syncReq = "final_result" \/ UNCHANGED selfRef

ReleaseLater(r) ==
    /\ ELFree /\ selfRef[r] = "later"
    /\ selfRef' = [selfRef EXCEPT ![r] = "none"]
    /\ UNCHANGED <<elpc, elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params, entry,
                   inserted, conn, pclient, outcome, err,
                   clientRef, tsState, wExited, elsave>>

ClientRelease ==
    /\ ClientReleaseOn /\ ELFree /\ clientRef /\ conn = "up"
    /\ clientRef' = FALSE
    /\ UNCHANGED <<elpc, elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params, entry,
                   inserted, conn, pclient, outcome, err,
                   selfRef, tsState, wExited, elsave>>

TsDestroy ==
    /\ TsDue /\ elpc \in {"idle", "disc_cancel"}
    /\ err' = FlagErr(waiterFn # 0, "assert_m_fn")
    /\ entry' = FALSE
    /\ tsState' = "joining" /\ elsave' = elpc /\ elpc' = "joining"
    /\ UNCHANGED <<elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params,
                   inserted, conn, pclient, outcome,
                   selfRef, clientRef, wExited>>

TsJoined ==
    /\ elpc = "joining" /\ wpc = "idle"
    /\ wExited' = TRUE /\ tsState' = "gone" /\ elpc' = elsave
    /\ UNCHANGED <<elr, elret, wpc, wr, syncReq, waiterFn, ready, rq, probe,
                   monAlive, canceled, onCancel, cm, frame, reqCanceled, params, entry,
                   inserted, conn, pclient, outcome, err,
                   selfRef, clientRef, elsave>>

-----------------------------------------------------------------------------

wUnch == <<elpc, elr, elret, waiterFn, ready, rq, probe, monAlive, canceled,
           onCancel, reqCanceled, params, entry, inserted, conn, outcome,
           selfRef, clientRef, tsState, wExited, elsave>>

WTake ==
    /\ wpc = "idle" /\ waiterFn # 0 /\ ~wExited
    /\ wr' = waiterFn /\ waiterFn' = 0
    /\ syncReq' = "ready" /\ wpc' = "w_ready"
    /\ UNCHANGED <<elpc, elr, elret, ready, rq, probe, monAlive, canceled,
                   onCancel, cm, frame, reqCanceled, params, entry, inserted, conn,
                   pclient, outcome, err>>
    /\ UNCHANGED tsVars

WAfter(from, to) ==
    /\ wpc = from /\ syncReq = "none"
    /\ wpc' = to
    /\ UNCHANGED <<wr, syncReq, cm, frame, pclient, err>> /\ UNCHANGED wUnch

WLock ==
    /\ wpc = "lock"
    /\ frame' = [frame EXCEPT ![wr] = TRUE]
    /\ cm' = IF NoCancelLock THEN cm ELSE [cm EXCEPT ![wr] = "W"]
    /\ syncReq' = "first" /\ wpc' = "w_first"
    /\ UNCHANGED <<wr, pclient, err>> /\ UNCHANGED wUnch

WAfterFirst ==
    /\ wpc = "w_first" /\ syncReq = "none"
    /\ wpc' = IF reqCanceled[wr] THEN "defer" ELSE "read"
    /\ UNCHANGED <<wr, syncReq, cm, frame, pclient, err>> /\ UNCHANGED wUnch

WRead ==
    /\ wpc = "read"
    /\ err' = FlagErr(~params[wr], "params_dead") \cup
              (IF ParamClient /\ conn = "gone" THEN {"conn_dead"} ELSE {})
    /\ pclient' = IF ParamClient THEN [pclient EXCEPT ![wr] = "live"] ELSE pclient
    /\ wpc' = IF DestroyReq THEN "dsync" ELSE "unlock"
    /\ UNCHANGED <<wr, syncReq, cm, frame>> /\ UNCHANGED wUnch

WDestroySync ==
    /\ wpc = "dsync"
    /\ syncReq' = "destroy"
    /\ cm' = IF MutDestroyLocks \/ NoCancelLock THEN cm ELSE [cm EXCEPT ![wr] = "none"]
    /\ wpc' = IF MutDestroyLocks THEN "w_dsync" ELSE "w_dsync_unlocked"
    /\ UNCHANGED <<wr, frame, pclient, err>> /\ UNCHANGED wUnch

WUnlock ==
    /\ wpc = "unlock"
    /\ cm' = IF NoCancelLock THEN cm ELSE [cm EXCEPT ![wr] = "none"]
    /\ wpc' = "relock"
    /\ UNCHANGED <<wr, syncReq, frame, pclient, err>> /\ UNCHANGED wUnch

WRelock ==
    /\ wpc = "relock" /\ cm[wr] = "none"
    /\ cm' = IF NoCancelLock THEN cm ELSE [cm EXCEPT ![wr] = "W"]
    /\ wpc' = "check"
    /\ UNCHANGED <<wr, syncReq, frame, pclient, err>> /\ UNCHANGED wUnch

WCheck ==
    /\ wpc = "check"
    /\ err' = FlagErr(~reqCanceled[wr] /\ ~params[wr], "params_dead")
    /\ wpc' = "pdtor"
    /\ UNCHANGED <<wr, syncReq, cm, frame, pclient>> /\ UNCHANGED wUnch

WPdtor ==
    /\ wpc = "pdtor"
    /\ IF pclient[wr] # "none"
          THEN /\ syncReq' = "pclient_dtor"
               /\ IF FixDeadlock
                     THEN cm' = [cm EXCEPT ![wr] = "none"] /\ wpc' = "w_pdtor_unlocked"
                     ELSE cm' = cm /\ wpc' = "w_pdtor"
          ELSE syncReq' = syncReq /\ cm' = cm /\ wpc' = "defer"
    /\ UNCHANGED <<wr, frame, pclient, err>> /\ UNCHANGED wUnch

WPdtorThrow ==
    /\ DestroyThrowOn /\ wpc = "pdtor" /\ pclient[wr] = "disc"
    /\ IF MutL11
       THEN /\ err' = err \cup {"terminate"} /\ wpc' = "dead"
            /\ UNCHANGED <<syncReq, cm>>
       ELSE /\ wpc' = "pdtor_caught"
            /\ UNCHANGED <<syncReq, cm, err>>
    /\ UNCHANGED <<wr, frame, pclient>> /\ UNCHANGED wUnch

WPdtorAfterCatch ==
    /\ wpc = "pdtor_caught"
    /\ syncReq' = "pclient_dtor"
    /\ IF FixDeadlock
          THEN cm' = [cm EXCEPT ![wr] = "none"] /\ wpc' = "w_pdtor_unlocked"
          ELSE cm' = cm /\ wpc' = "w_pdtor"
    /\ UNCHANGED <<wr, frame, pclient, err>> /\ UNCHANGED wUnch

WDefer ==
    /\ wpc = "defer"
    /\ cm' = [cm EXCEPT ![wr] = "none"]
    /\ syncReq' = "final_clear" /\ wpc' = "w_clear"
    /\ UNCHANGED <<wr, frame, pclient, err>> /\ UNCHANGED wUnch

WDeferUnlocked ==
    /\ wpc = "defer_unlocked"
    /\ syncReq' = "final_clear" /\ wpc' = "w_clear"
    /\ UNCHANGED <<wr, cm, frame, pclient, err>> /\ UNCHANGED wUnch

WAfterClear ==
    /\ wpc = "w_clear" /\ syncReq = "none"
    /\ frame' = [frame EXCEPT ![wr] = FALSE]
    /\ syncReq' = "final_result" /\ wpc' = "w_result"
    /\ UNCHANGED <<wr, cm, pclient, err>> /\ UNCHANGED wUnch

WAfterResult ==
    /\ wpc = "w_result" /\ syncReq = "none"
    /\ wpc' = "idle" /\ wr' = 0
    /\ UNCHANGED <<syncReq, cm, frame, pclient, err>> /\ UNCHANGED wUnch

-----------------------------------------------------------------------------

Done ==
    /\ elpc = "idle" /\ wpc = "idle" /\ syncReq = "none" /\ waiterFn = 0 /\ ~TsDue
    /\ \A r \in Reqs : selfRef[r] # "later"
    /\ \A r \in Reqs : rq[r] \in {"finished", "dropped"}
                        \/ (rq[r] = "absent" /\ (conn # "up" \/ ~clientRef))

Terminating == Done /\ UNCHANGED vars

Next ==
    \/ \E r \in Reqs : Arrive(r) \/ Dispatch(r) \/ DiscCancel(r)
    \/ DisconnectStart \/ DiscCleanup \/ OnCancelRun \/ ServeSync
    \/ \E r \in Reqs : ReleaseLater(r)
    \/ ClientRelease \/ TsDestroy \/ TsJoined
    \/ WTake \/ WLock \/ WAfterFirst \/ WRead \/ WUnlock \/ WRelock \/ WCheck
    \/ WPdtor \/ WPdtorThrow \/ WPdtorAfterCatch
    \/ WDefer \/ WDeferUnlocked \/ WAfterClear \/ WAfterResult
    \/ WAfter("w_ready", "lock") \/ WAfter("w_pdtor", "defer")
    \/ WAfter("w_pdtor_unlocked", "defer_unlocked")
    \/ WDestroySync \/ WAfter("w_dsync", "check") \/ WAfter("w_dsync_unlocked", "relock")
    \/ Terminating

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ \A r \in Reqs : WF_vars(Dispatch(r)) /\ WF_vars(DiscCancel(r)) /\ WF_vars(ReleaseLater(r))
    /\ WF_vars(OnCancelRun)
    /\ WF_vars(DiscCleanup)
    /\ WF_vars(ServeSync)
    /\ WF_vars(TsDestroy)
    /\ WF_vars(TsJoined)
    /\ WF_vars(WTake)
    /\ WF_vars(WLock)
    /\ WF_vars(WAfterFirst)
    /\ WF_vars(WRead)
    /\ WF_vars(WUnlock)
    /\ WF_vars(WRelock)
    /\ WF_vars(WCheck)
    /\ WF_vars(WPdtor)
    /\ WF_vars(WPdtorAfterCatch)
    /\ WF_vars(WDefer)
    /\ WF_vars(WDeferUnlocked)
    /\ WF_vars(WAfterClear)
    /\ WF_vars(WAfterResult)
    /\ WF_vars(WAfter("w_ready", "lock"))
    /\ WF_vars(WAfter("w_pdtor", "defer"))
    /\ WF_vars(WAfter("w_pdtor_unlocked", "defer_unlocked"))
    /\ WF_vars(WDestroySync)
    /\ WF_vars(WAfter("w_dsync", "check"))
    /\ WF_vars(WAfter("w_dsync_unlocked", "relock"))

-----------------------------------------------------------------------------

NoErrors == err = {}

UncanceledRequestsSucceed ==
    \A r \in Reqs : outcome[r] = "canceled" => conn # "up"

NoCancelSyncCycle ==
    ~(elpc = "oncancel" /\ cm[elr] = "W" /\ syncReq # "none")

NoTerminate == "terminate" \notin err

W_RequestSucceeds == ~(\E r \in Reqs : outcome[r] = "ok")
W_OnCancelRuns == ~(elpc = "oncancel")
W_CanceledWhileExecuting == ~(\E r \in Reqs : canceled[r] /\ frame[r])
W_ThreadServerJoined == ~(tsState = "gone")
W_ParamClientOutlivesConn == ~(\E r \in Reqs : pclient[r] = "disc")
W_DisconnectInDestroy == ~(DestroyReq /\ conn # "up" /\ wpc \in {"dsync", "w_dsync_unlocked", "relock", "check", "pdtor"})
W_QueuedCanceled == ~(\E r \in Reqs : rq[r] = "dropped" /\ outcome[r] = "canceled")
W_DestroyThrowCaught == ~(wpc = "pdtor_caught")

TypeOK ==
    /\ elpc \in {"idle", "oncancel", "disc_cancel", "joining"}
    /\ elr \in 0..N
    /\ elret \in {"idle", "disc_cancel"}
    /\ wpc \in {"idle", "w_ready", "lock", "w_first", "read", "dsync", "w_dsync", "w_dsync_unlocked", "unlock",
                "relock", "check", "pdtor", "pdtor_caught", "w_pdtor", "w_pdtor_unlocked", "defer", "defer_unlocked",
                "w_clear", "w_result", "dead"}
    /\ wr \in 0..N
    /\ syncReq \in {"none", "ready", "first", "pclient_dtor", "destroy", "final_clear", "final_result"}
    /\ waiterFn \in 0..N
    /\ ready \in [0..N -> {"fulfilled", "pending"}]
    /\ rq \in [Reqs -> {"absent", "queued", "posted", "dropped", "finished"}]
    /\ probe \in [Reqs -> BOOLEAN]
    /\ monAlive \in [Reqs -> BOOLEAN]
    /\ canceled \in [Reqs -> BOOLEAN]
    /\ onCancel \in [Reqs -> BOOLEAN]
    /\ cm \in [Reqs -> {"none", "W"}]
    /\ frame \in [Reqs -> BOOLEAN]
    /\ reqCanceled \in [Reqs -> BOOLEAN]
    /\ params \in [Reqs -> BOOLEAN]
    /\ entry \in BOOLEAN
    /\ inserted \in [Reqs -> BOOLEAN]
    /\ conn \in {"up", "closing", "gone"}
    /\ pclient \in [Reqs -> {"none", "live", "disc"}]
    /\ outcome \in [Reqs -> {"none", "ok", "canceled"}]
    /\ err \subseteq {"posted_false", "monitor_dead", "frame_dead", "conn_dead", "assert_m_fn", "params_dead",
                      "terminate"}
    /\ selfRef \in [Reqs -> {"none", "held", "later"}]
    /\ clientRef \in BOOLEAN
    /\ tsState \in {"alive", "joining", "gone"}
    /\ wExited \in BOOLEAN
    /\ elsave \in {"idle", "disc_cancel"}

RequestEventuallyCompletes ==
    \A r \in Reqs : (rq[r] \in {"queued", "posted"}) ~> (rq[r] \in {"finished", "dropped"})

DisconnectEventuallyCompletes ==
    (conn = "closing") ~> (conn = "gone")

WorkerReturnsIdle ==
    (wpc # "idle") ~> (wpc = "idle")

=============================================================================
