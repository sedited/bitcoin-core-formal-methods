---- MODULE ValidationSignals ----
EXTENDS Integers, Sequences, FiniteSets, Util

CONSTANTS
  Mode,
  NSubs,
  MaxEvents,
  MaxSteps,
  FixSkipUnreg,
  FixSnapIter,
  Mut

VARIABLES
  list,
  map,
  nextEid,
  callerHolds,
  destroyed,
  queue,
  nextSeq,
  servicing,
  schedStopped,
  iters,
  delivered,
  completedEvents,
  funcDone,
  syncBarriers,
  syncOk,
  deliveredAfterUnreg,
  uafDetected,
  unregDone,
  clearDone,
  flushDone,
  hookSub,
  hookKind,
  steps

vars == <<list, map, nextEid, callerHolds, destroyed, queue, nextSeq, servicing,
          schedStopped, iters, delivered, completedEvents, funcDone, syncBarriers, syncOk,
          deliveredAfterUnreg, uafDetected, unregDone, clearDone, flushDone,
          hookSub, hookKind, steps>>

Subs == 1..NSubs

SkipUnreg == FixSkipUnreg \/ Mut = "skip_unreg_check"
SnapIter == FixSnapIter

LimitThresh == IF Mode = "limit_queue" THEN 1 ELSE 10

QueueOverLimit(thresh) == Len(queue) > thresh

FindIdx(lst, eid) ==
  IF \E i \in 1..Len(lst) : lst[i].eid = eid
  THEN CHOOSE i \in 1..Len(lst) : lst[i].eid = eid
  ELSE 0

NextEidAfter(lst, idx) ==
  IF idx >= 1 /\ idx < Len(lst) THEN lst[idx + 1].eid ELSE 0

HasLiveEntry(lst, s) ==
  \E i \in 1..Len(lst) : lst[i].sub = s

ActiveExecs(its, eid) ==
  Cardinality({k \in 1..Len(its) : its[k].inCb /\ its[k].curEid = eid})

UpdateDestroyed(dest, held, lst) ==
  [s \in Subs |-> dest[s] \/ (~held[s] /\ ~HasLiveEntry(lst, s))]

DoRegister(lst, mp, neid, s, sh) ==
  IF mp[s] # 0 /\ Mut # "dup_register" THEN
    [list |-> [i \in 1..Len(lst) |->
                IF lst[i].eid = mp[s] THEN [lst[i] EXCEPT !.shared = sh] ELSE lst[i]],
     map |-> mp,
     nextEid |-> neid]
  ELSE
    [list |-> Append(lst, [eid |-> neid, sub |-> s, count |-> 1, reg |-> TRUE, shared |-> sh]),
     map |-> [mp EXCEPT ![s] = neid],
     nextEid |-> neid + 1]

DoUnregister(lst, mp, s) ==
  IF mp[s] = 0 \/ Mut = "unreg_noop" THEN
    [list |-> lst, map |-> mp]
  ELSE
    LET idx == FindIdx(lst, mp[s])
    IN IF idx = 0 THEN
         [list |-> lst, map |-> [mp EXCEPT ![s] = 0]]
       ELSE
         LET nc == lst[idx].count - 1
             lst1 == IF nc = 0 \/ Mut = "no_refcount_hold"
                     THEN RemoveAt(lst, idx)
                     ELSE [lst EXCEPT ![idx].count = nc, ![idx].reg = FALSE]
         IN [list |-> lst1, map |-> [mp EXCEPT ![s] = 0]]

RECURSIVE ClearRec(_, _, _)
ClearRec(lst, mp, i) ==
  IF i > Len(lst) THEN lst
  ELSE IF lst[i].reg THEN
    LET nc == lst[i].count - 1
    IN IF nc = 0 \/ Mut = "no_refcount_hold"
       THEN ClearRec(RemoveAt(lst, i), mp, i)
       ELSE ClearRec([lst EXCEPT ![i].count = nc, ![i].reg = FALSE], mp, i + 1)
  ELSE ClearRec(lst, mp, i + 1)

DoClear(lst, mp) ==
  IF Mut = "clear_noop" THEN
    [list |-> lst, map |-> mp]
  ELSE
    [list |-> ClearRec(lst, mp, 1), map |-> [s \in Subs |-> 0]]

QueuePopIdx(q) ==
  IF Mut = "lifo_queue" THEN Len(q) ELSE 1

RECURSIVE RunIterFull(_, _, _, _, _, _, _, _, _, _, _, _, _, _)
RunIterFull(lst, mp, neid, held, dest, del, dau, uaf, evSeq, evKind, snapEid, curEid, hSub, hKind) ==
  IF curEid = 0 THEN
    [list |-> lst, map |-> mp, nextEid |-> neid, held |-> held, dest |-> dest,
     del |-> del, dau |-> dau, uaf |-> uaf, hKind |-> hKind]
  ELSE
    LET idx == FindIdx(lst, curEid)
    IN IF idx = 0 THEN
         [list |-> lst, map |-> mp, nextEid |-> neid, held |-> held, dest |-> dest,
          del |-> del, dau |-> dau, uaf |-> uaf, hKind |-> hKind]
       ELSE
         LET e == lst[idx]
             skip == (SkipUnreg /\ ~e.reg) \/ (SnapIter /\ e.eid >= snapEid)
         IN IF skip THEN
              RunIterFull(lst, mp, neid, held, dest, del, dau, uaf,
                          evSeq, evKind, snapEid, NextEidAfter(lst, idx), hSub, hKind)
            ELSE
              LET lst1 == [lst EXCEPT ![idx].count = @ + 1]
                  s == e.sub
                  dau1 == dau \/ ~e.reg
                  uaf1 == uaf \/ dest[s]
                  del1 == [del EXCEPT ![s] = Append(@, [seq |-> evSeq, kind |-> evKind])]
                  afterHook ==
                    IF s = hSub /\ hKind = "unreg_all_twice" THEN
                      LET c1 == DoClear(lst1, mp)
                          c2 == DoClear(c1.list, c1.map)
                          held1 == [held EXCEPT ![s] = FALSE]
                          dest1 == UpdateDestroyed(dest, held1, c2.list)
                          uaf2 == uaf1 \/ dest1[s]
                      IN [list |-> c2.list, map |-> c2.map, nextEid |-> neid,
                          held |-> held1, dest |-> dest1, del |-> del1,
                          dau |-> dau1, uaf |-> uaf2, hKind |-> "none"]
                    ELSE IF s = hSub /\ hKind = "unreg_then_sync" THEN
                      LET u1 == DoUnregister(lst1, mp, s)
                          dest1 == UpdateDestroyed(dest, held, u1.list)
                          head2 == IF u1.list = <<>> THEN 0 ELSE u1.list[1].eid
                          nested == RunIterFull(u1.list, u1.map, neid, held, dest1, del1,
                                                dau1, uaf1, evSeq + 10, "ActiveTipChange",
                                                neid, head2, 0, "none")
                      IN [list |-> nested.list, map |-> nested.map, nextEid |-> nested.nextEid,
                          held |-> nested.held, dest |-> nested.dest, del |-> nested.del,
                          dau |-> nested.dau, uaf |-> nested.uaf, hKind |-> "none"]
                    ELSE IF s = hSub /\ hKind = "unreg_then_rereg" THEN
                      LET u1 == DoUnregister(lst1, mp, s)
                          r1 == DoRegister(u1.list, u1.map, neid, s, e.shared)
                      IN [list |-> r1.list, map |-> r1.map, nextEid |-> r1.nextEid,
                          held |-> held, dest |-> dest, del |-> del1,
                          dau |-> dau1, uaf |-> uaf1, hKind |-> "none"]
                    ELSE
                      [list |-> lst1, map |-> mp, nextEid |-> neid,
                       held |-> held, dest |-> dest, del |-> del1,
                       dau |-> dau1, uaf |-> uaf1, hKind |-> hKind]
                  idx2 == FindIdx(afterHook.list, curEid)
                  lstDone ==
                    IF idx2 = 0 THEN afterHook.list
                    ELSE IF afterHook.list[idx2].count - 1 = 0
                         THEN RemoveAt(afterHook.list, idx2)
                         ELSE [afterHook.list EXCEPT ![idx2].count = @ - 1]
                  nextCur ==
                    IF idx2 = 0 THEN 0
                    ELSE IF afterHook.list[idx2].count - 1 = 0
                         THEN IF idx2 <= Len(lstDone) THEN lstDone[idx2].eid ELSE 0
                         ELSE NextEidAfter(lstDone, idx2)
                  destDone == UpdateDestroyed(afterHook.dest, afterHook.held, lstDone)
              IN RunIterFull(lstDone, afterHook.map, afterHook.nextEid, afterHook.held, destDone,
                             afterHook.del, afterHook.dau, afterHook.uaf,
                             evSeq, evKind, snapEid, nextCur, hSub, afterHook.hKind)

RECURSIVE DrainQueueRec(_, _, _, _, _, _, _, _, _, _, _, _, _, _)
DrainQueueRec(q, lst, mp, neid, held, dest, del, comp, fdone, sbar, sok, dau, uaf, stopAtSeq) ==
  IF q = <<>> THEN
    [q |-> <<>>, list |-> lst, map |-> mp, nextEid |-> neid, held |-> held, dest |-> dest,
     del |-> del, comp |-> comp, fdone |-> fdone, sbar |-> sbar, sok |-> sok,
     dau |-> dau, uaf |-> uaf]
  ELSE
    LET idx == QueuePopIdx(q)
        item == q[idx]
        q1 == RemoveAt(q, idx)
    IN IF item.kind = "CustomFunc" THEN
         DrainQueueRec(q1, lst, mp, neid, held, dest, del, comp \cup {item.seq},
                       Append(fdone, item.seq), sbar, sok, dau, uaf, stopAtSeq)
       ELSE IF item.kind = "SyncBarrier" THEN
         LET ok == sok /\ (\A s \in 1..(item.seq - 1) : s \in comp \/ s = 0)
         IN IF item.seq = stopAtSeq THEN
              [q |-> q1, list |-> lst, map |-> mp, nextEid |-> neid, held |-> held, dest |-> dest,
               del |-> del, comp |-> comp \cup {item.seq}, fdone |-> fdone,
               sbar |-> Append(sbar, item.seq), sok |-> ok, dau |-> dau, uaf |-> uaf]
            ELSE
              DrainQueueRec(q1, lst, mp, neid, held, dest, del, comp \cup {item.seq},
                            fdone, Append(sbar, item.seq), ok, dau, uaf, stopAtSeq)
       ELSE
         LET head == IF lst = <<>> THEN 0 ELSE lst[1].eid
             res == RunIterFull(lst, mp, neid, held, dest, del, dau, uaf,
                                item.seq, item.kind, neid, head, 0, "none")
         IN DrainQueueRec(q1, res.list, res.map, res.nextEid, res.held, res.dest, res.del,
                          comp \cup {item.seq}, fdone, sbar, sok, res.dau, res.uaf, stopAtSeq)

IsLiveMode == Mode \in {"async_live", "shutdown_live"}

IsFineMode == Mode \in {"async_fifo", "async_quiescent", "sync_barrier", "shutdown", "limit_queue", "unreg_reent", "rereg_reent", "unreg_all_live", "immediate", "async_live", "shutdown_live"}

StepOK == IsLiveMode \/ steps < MaxSteps

NextSteps == IF IsLiveMode THEN steps ELSE steps + 1

AsyncKinds ==
  IF Mode = "link_async" THEN
    {"UpdatedBlockTip", "TxAdded", "TxRemoved", "MempoolRemovedForBlock",
     "BlockConnected", "BlockDisconnected", "ChainStateFlushed"}
  ELSE IF Mode \in {"immediate", "link_immediate"} THEN
    {"BlockConnected", "UpdatedBlockTip"}
  ELSE
    {"BlockConnected", "UpdatedBlockTip", "TxAdded", "ChainStateFlushed"}

SyncKinds ==
  IF Mode = "link_sync" THEN
    {"ActiveTipChange", "BlockChecked", "NewPoWValidBlock"}
  ELSE
    {"BlockChecked", "ActiveTipChange"}

Init ==
  /\ list = <<>>
  /\ map = [s \in Subs |-> 0]
  /\ nextEid = 1
  /\ callerHolds = [s \in Subs |-> TRUE]
  /\ destroyed = [s \in Subs |-> FALSE]
  /\ queue = <<>>
  /\ nextSeq = 1
  /\ servicing = (Mode # "link_async")
  /\ schedStopped = FALSE
  /\ iters = <<>>
  /\ delivered = [s \in Subs |-> <<>>]
  /\ completedEvents = {}
  /\ funcDone = <<>>
  /\ syncBarriers = <<>>
  /\ syncOk = TRUE
  /\ deliveredAfterUnreg = FALSE
  /\ uafDetected = FALSE
  /\ unregDone = [s \in Subs |-> FALSE]
  /\ clearDone = FALSE
  /\ flushDone = FALSE
  /\ hookSub = 0
  /\ hookKind = "none"
  /\ steps = 0

RegisterSub(s, sh) ==
  /\ StepOK
  /\ s \in Subs
  /\ ~destroyed[s]
  /\ (Mode # "async_quiescent" \/ iters = <<>>)
  /\ sh \in (IF Mode \in {"link_async", "link_sync"} THEN {TRUE, FALSE} ELSE {TRUE})
  /\ (Mode # "rereg_reent" \/ map[s] = 0)
  /\ (Mode # "link_reent" \/ map[s] = 0)
  /\ (~IsLiveMode \/ (map[s] = 0 /\ ~unregDone[s] /\ ~clearDone))
  /\ LET res == DoRegister(list, map, nextEid, s, sh)
     IN /\ list' = res.list
        /\ map' = res.map
        /\ nextEid' = res.nextEid
  /\ unregDone' = [unregDone EXCEPT ![s] = FALSE]
  /\ clearDone' = FALSE
  /\ steps' = NextSteps
  /\ UNCHANGED <<callerHolds, destroyed, queue, nextSeq, servicing, schedStopped, iters, delivered,
                 completedEvents, funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 uafDetected, flushDone, hookSub, hookKind>>

UnregisterSub(s) ==
  /\ StepOK
  /\ s \in Subs
  /\ map[s] # 0
  /\ (Mode # "async_quiescent" \/ iters = <<>>)
  /\ Mode # "unreg_all_live"
  /\ Mode # "link_reent"
  /\ LET res == DoUnregister(list, map, s)
     IN /\ list' = res.list
        /\ map' = res.map
        /\ destroyed' = UpdateDestroyed(destroyed, callerHolds, res.list)
  /\ unregDone' = [unregDone EXCEPT ![s] = TRUE]
  /\ steps' = NextSteps
  /\ UNCHANGED <<nextEid, callerHolds, queue, nextSeq, servicing, schedStopped, iters, delivered,
                 completedEvents, funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 uafDetected, clearDone, flushDone, hookSub, hookKind>>

UnregisterAll ==
  /\ StepOK
  /\ Mode # "link_reent"
  /\ (\E s \in Subs : map[s] # 0 \/ Mode = "unreg_all_live")
  /\ LET res == DoClear(list, map)
     IN /\ list' = res.list
        /\ map' = res.map
        /\ destroyed' = UpdateDestroyed(destroyed, callerHolds, res.list)
  /\ clearDone' = TRUE
  /\ steps' = NextSteps
  /\ UNCHANGED <<nextEid, callerHolds, queue, nextSeq, servicing, schedStopped, iters, delivered,
                 completedEvents, funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 uafDetected, unregDone, flushDone, hookSub, hookKind>>

DropCallerRef(s) ==
  /\ steps < MaxSteps
  /\ s \in Subs
  /\ Mode = "unreg_all_live"
  /\ callerHolds[s]
  /\ callerHolds' = [callerHolds EXCEPT ![s] = FALSE]
  /\ destroyed' = UpdateDestroyed(destroyed, [callerHolds EXCEPT ![s] = FALSE], list)
  /\ steps' = steps + 1
  /\ UNCHANGED <<list, map, nextEid, queue, nextSeq, servicing, schedStopped, iters, delivered,
                 completedEvents, funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 uafDetected, unregDone, clearDone, flushDone, hookSub, hookKind>>

EnqueueAsync(k) ==
  /\ StepOK
  /\ Mode \notin {"unreg_reent", "rereg_reent", "unreg_all_live", "link_sync", "link_reent"}
  /\ (Mode # "link_async" \/ ~servicing)
  /\ k \in AsyncKinds
  /\ nextSeq <= MaxEvents
  /\ IF Mode \in {"immediate", "link_immediate"} THEN
       LET head == IF list = <<>> THEN 0 ELSE list[1].eid
           res == RunIterFull(list, map, nextEid, callerHolds, destroyed, delivered,
                              deliveredAfterUnreg, uafDetected,
                              nextSeq, k, nextEid, head, 0, "none")
       IN /\ list' = res.list
          /\ map' = res.map
          /\ nextEid' = res.nextEid
          /\ callerHolds' = res.held
          /\ destroyed' = res.dest
          /\ delivered' = res.del
          /\ deliveredAfterUnreg' = res.dau
          /\ uafDetected' = res.uaf
          /\ completedEvents' = completedEvents \cup {nextSeq}
          /\ queue' = queue
     ELSE
       /\ queue' = Append(queue, [seq |-> nextSeq, kind |-> k])
       /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, delivered,
                      completedEvents, deliveredAfterUnreg, uafDetected>>
  /\ nextSeq' = nextSeq + 1
  /\ steps' = NextSteps
  /\ UNCHANGED <<servicing, schedStopped, iters, funcDone, syncBarriers, syncOk, unregDone, clearDone,
                 flushDone, hookSub, hookKind>>

CallCustomFunc ==
  /\ StepOK
  /\ Mode \in {"sync_barrier", "link_async", "async_live"}
  /\ (Mode # "link_async" \/ ~servicing)
  /\ nextSeq <= MaxEvents
  /\ queue' = Append(queue, [seq |-> nextSeq, kind |-> "CustomFunc"])
  /\ nextSeq' = nextSeq + 1
  /\ steps' = NextSteps
  /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, servicing, schedStopped, iters, delivered,
                 completedEvents, funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 uafDetected, unregDone, clearDone, flushDone, hookSub, hookKind>>

StartAsyncDispatch ==
  /\ StepOK
  /\ Mode \in {"async_fifo", "async_quiescent", "sync_barrier", "shutdown", "limit_queue", "async_live", "shutdown_live"}
  /\ servicing
  /\ queue # <<>>
  /\ ~(\E i \in 1..Len(iters) : ~iters[i].isSync)
  /\ ~(Mut = "dispatch_stalls_on_barrier" /\ queue[QueuePopIdx(queue)].kind = "SyncBarrier")
  /\ LET idx == QueuePopIdx(queue)
         item == queue[idx]
         q1 == RemoveAt(queue, idx)
     IN IF item.kind = "CustomFunc" THEN
          /\ queue' = q1
          /\ completedEvents' = completedEvents \cup {item.seq}
          /\ funcDone' = Append(funcDone, item.seq)
          /\ UNCHANGED <<iters, syncBarriers, syncOk>>
        ELSE IF item.kind = "SyncBarrier" THEN
          /\ queue' = q1
          /\ completedEvents' = completedEvents \cup {item.seq}
          /\ syncBarriers' = Append(syncBarriers, item.seq)
          /\ syncOk' = (syncOk /\ (\A s \in 1..(item.seq - 1) : s \in completedEvents))
          /\ UNCHANGED <<iters, funcDone>>
        ELSE
          /\ queue' = q1
          /\ IF list = <<>> THEN
               /\ completedEvents' = completedEvents \cup {item.seq}
               /\ UNCHANGED <<iters, funcDone, syncBarriers, syncOk>>
             ELSE
               /\ iters' = Append(iters, [seq |-> item.seq, kind |-> item.kind,
                                          curEid |-> list[1].eid, snapEid |-> nextEid,
                                          inCb |-> FALSE, isSync |-> FALSE])
               /\ UNCHANGED <<completedEvents, funcDone, syncBarriers, syncOk>>
  /\ steps' = NextSteps
  /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, nextSeq, servicing, schedStopped, delivered,
                 deliveredAfterUnreg, uafDetected, unregDone, clearDone,
                 flushDone, hookSub, hookKind>>

StartSyncSignal(k) ==
  /\ steps < MaxSteps
  /\ Mode \in {"unreg_reent", "rereg_reent", "unreg_all_live"}
  /\ k \in SyncKinds
  /\ nextSeq <= MaxEvents
  /\ Len(iters) < (IF Mode = "unreg_reent" THEN 2 ELSE 1)
  /\ IF Len(iters) = 0 THEN TRUE ELSE iters[Len(iters)].inCb
  /\ IF list = <<>> THEN
       /\ completedEvents' = completedEvents \cup {nextSeq}
       /\ UNCHANGED iters
     ELSE
       /\ iters' = Append(iters, [seq |-> nextSeq, kind |-> k,
                                  curEid |-> list[1].eid, snapEid |-> nextEid,
                                  inCb |-> FALSE, isSync |-> TRUE])
       /\ UNCHANGED completedEvents
  /\ nextSeq' = nextSeq + 1
  /\ steps' = steps + 1
  /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, queue, servicing, schedStopped, delivered,
                 funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 uafDetected, unregDone, clearDone, flushDone, hookSub, hookKind>>

IterStepEnter(i) ==
  /\ StepOK
  /\ IsFineMode
  /\ i \in 1..Len(iters)
  /\ i = Len(iters)
  /\ ~iters[i].inCb
  /\ LET f == iters[i]
         idx == FindIdx(list, f.curEid)
     IN IF f.curEid = 0 \/ idx = 0 THEN
          /\ iters' = RemoveAt(iters, i)
          /\ completedEvents' = completedEvents \cup {f.seq}
          /\ UNCHANGED <<list, delivered, deliveredAfterUnreg, uafDetected>>
        ELSE
          LET e == list[idx]
              skip == (SkipUnreg /\ ~e.reg) \/ (SnapIter /\ e.eid >= f.snapEid)
          IN IF skip THEN
               LET nxt == NextEidAfter(list, idx)
               IN IF nxt = 0 THEN
                    /\ iters' = RemoveAt(iters, i)
                    /\ completedEvents' = completedEvents \cup {f.seq}
                    /\ UNCHANGED <<list, delivered, deliveredAfterUnreg, uafDetected>>
                  ELSE
                    /\ iters' = [iters EXCEPT ![i].curEid = nxt]
                    /\ UNCHANGED <<list, delivered, completedEvents,
                                   deliveredAfterUnreg, uafDetected>>
             ELSE
               /\ list' = [list EXCEPT ![idx].count = @ + 1]
               /\ iters' = [iters EXCEPT ![i].inCb = TRUE]
               /\ delivered' = [delivered EXCEPT ![e.sub] = Append(@, [seq |-> f.seq, kind |-> f.kind])]
               /\ deliveredAfterUnreg' = (deliveredAfterUnreg \/ ~e.reg)
               /\ uafDetected' = (uafDetected \/ destroyed[e.sub])
               /\ UNCHANGED completedEvents
  /\ steps' = NextSteps
  /\ UNCHANGED <<map, nextEid, callerHolds, destroyed, queue, nextSeq, servicing, schedStopped,
                 funcDone, syncBarriers, syncOk, unregDone, clearDone, flushDone, hookSub, hookKind>>

IterStepExit(i) ==
  /\ StepOK
  /\ IsFineMode
  /\ i \in 1..Len(iters)
  /\ i = Len(iters)
  /\ iters[i].inCb
  /\ LET f == iters[i]
         idx == FindIdx(list, f.curEid)
         s == IF idx = 0 THEN 0 ELSE list[idx].sub
         uafNow == IF s = 0 THEN FALSE ELSE destroyed[s]
         lst1 == IF idx = 0 THEN list
                 ELSE IF list[idx].count - 1 = 0
                      THEN RemoveAt(list, idx)
                      ELSE [list EXCEPT ![idx].count = @ - 1]
         nxt == IF idx = 0 THEN 0
                ELSE IF list[idx].count - 1 = 0
                     THEN IF idx <= Len(lst1) THEN lst1[idx].eid ELSE 0
                     ELSE NextEidAfter(lst1, idx)
     IN /\ list' = lst1
        /\ destroyed' = UpdateDestroyed(destroyed, callerHolds, lst1)
        /\ uafDetected' = (uafDetected \/ uafNow)
        /\ IF nxt = 0 THEN
             /\ iters' = RemoveAt(iters, i)
             /\ completedEvents' = completedEvents \cup {f.seq}
           ELSE
             /\ iters' = [iters EXCEPT ![i].inCb = FALSE, ![i].curEid = nxt]
             /\ UNCHANGED completedEvents
  /\ steps' = NextSteps
  /\ UNCHANGED <<map, nextEid, callerHolds, queue, nextSeq, servicing, schedStopped, delivered,
                 funcDone, syncBarriers, syncOk, deliveredAfterUnreg,
                 unregDone, clearDone, flushDone, hookSub, hookKind>>

SyncQueue ==
  /\ StepOK
  /\ Mode \in {"sync_barrier", "link_async", "async_live"}
  /\ ~schedStopped
  /\ nextSeq <= MaxEvents
  /\ (Mode = "link_async" => iters = <<>>)
  /\ IF Mut = "sync_no_wait" THEN
       /\ syncBarriers' = Append(syncBarriers, nextSeq)
       /\ syncOk' = (syncOk /\ (\A s \in 1..(nextSeq - 1) : s \in completedEvents))
       /\ nextSeq' = nextSeq + 1
       /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, queue, servicing, delivered,
                      completedEvents, funcDone, deliveredAfterUnreg, uafDetected>>
     ELSE IF Mode \in {"sync_barrier", "async_live"} THEN
       /\ servicing
       /\ queue' = Append(queue, [seq |-> nextSeq, kind |-> "SyncBarrier"])
       /\ nextSeq' = nextSeq + 1
       /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, servicing, delivered,
                      completedEvents, funcDone, syncBarriers, syncOk,
                      deliveredAfterUnreg, uafDetected>>
     ELSE
       LET q0 == Append(queue, [seq |-> nextSeq, kind |-> "SyncBarrier"])
           res == DrainQueueRec(q0, list, map, nextEid, callerHolds, destroyed, delivered,
                                completedEvents, funcDone, syncBarriers, syncOk,
                                deliveredAfterUnreg, uafDetected, nextSeq)
       IN /\ queue' = res.q
          /\ list' = res.list
          /\ map' = res.map
          /\ nextEid' = res.nextEid
          /\ callerHolds' = res.held
          /\ destroyed' = res.dest
          /\ delivered' = res.del
          /\ completedEvents' = res.comp
          /\ funcDone' = res.fdone
          /\ syncBarriers' = res.sbar
          /\ syncOk' = res.sok
          /\ deliveredAfterUnreg' = res.dau
          /\ uafDetected' = res.uaf
          /\ nextSeq' = nextSeq + 1
          /\ servicing' = TRUE
  /\ steps' = NextSteps
  /\ UNCHANGED <<schedStopped, iters, unregDone, clearDone, flushDone, hookSub, hookKind>>

LimitQueue ==
  /\ steps < MaxSteps
  /\ Mode = "limit_queue"
  /\ ~schedStopped
  /\ servicing
  /\ nextSeq <= MaxEvents
  /\ QueueOverLimit(LimitThresh)
  /\ queue' = Append(queue, [seq |-> nextSeq, kind |-> "SyncBarrier"])
  /\ nextSeq' = nextSeq + 1
  /\ steps' = steps + 1
  /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, servicing, schedStopped, iters,
                 delivered, completedEvents, funcDone, syncBarriers, syncOk,
                 deliveredAfterUnreg, uafDetected, unregDone, clearDone,
                 flushDone, hookSub, hookKind>>

StopServicing ==
  /\ StepOK
  /\ Mode \in {"shutdown", "link_async", "shutdown_live"}
  /\ servicing
  /\ iters = <<>>
  /\ servicing' = FALSE
  /\ schedStopped' = TRUE
  /\ steps' = NextSteps
  /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, queue, nextSeq, iters,
                 delivered, completedEvents, funcDone, syncBarriers, syncOk,
                 deliveredAfterUnreg, uafDetected, unregDone, clearDone,
                 flushDone, hookSub, hookKind>>

FlushBackground ==
  /\ StepOK
  /\ Mode \in {"shutdown", "link_async", "shutdown_live"}
  /\ Mut # "no_flush_on_stop"
  /\ ~servicing
  /\ iters = <<>>
  /\ queue # <<>>
  /\ LET res == DrainQueueRec(queue, list, map, nextEid, callerHolds, destroyed, delivered,
                              completedEvents, funcDone, syncBarriers, syncOk,
                              deliveredAfterUnreg, uafDetected, 0)
     IN /\ queue' = res.q
        /\ list' = res.list
        /\ map' = res.map
        /\ nextEid' = res.nextEid
        /\ callerHolds' = res.held
        /\ destroyed' = res.dest
        /\ delivered' = res.del
        /\ completedEvents' = res.comp
        /\ funcDone' = res.fdone
        /\ syncBarriers' = res.sbar
        /\ syncOk' = res.sok
        /\ deliveredAfterUnreg' = res.dau
        /\ uafDetected' = res.uaf
  /\ flushDone' = TRUE
  /\ steps' = NextSteps
  /\ UNCHANGED <<servicing, schedStopped, nextSeq, iters, unregDone, clearDone, hookSub, hookKind>>

LinkFireSync(k) ==
  /\ steps < MaxSteps
  /\ Mode \in {"link_sync", "link_immediate"}
  /\ k \in SyncKinds
  /\ nextSeq <= MaxEvents
  /\ IF Mut = "sync_via_queue" THEN
       /\ queue' = Append(queue, [seq |-> nextSeq, kind |-> k])
       /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, delivered,
                      completedEvents, deliveredAfterUnreg, uafDetected>>
     ELSE
       LET head == IF list = <<>> THEN 0 ELSE list[1].eid
           res == RunIterFull(list, map, nextEid, callerHolds, destroyed, delivered,
                              deliveredAfterUnreg, uafDetected,
                              nextSeq, k, nextEid, head, 0, "none")
       IN /\ list' = res.list
          /\ map' = res.map
          /\ nextEid' = res.nextEid
          /\ callerHolds' = res.held
          /\ destroyed' = res.dest
          /\ delivered' = res.del
          /\ deliveredAfterUnreg' = res.dau
          /\ uafDetected' = res.uaf
          /\ completedEvents' = completedEvents \cup {nextSeq}
          /\ queue' = queue
  /\ nextSeq' = nextSeq + 1
  /\ steps' = steps + 1
  /\ UNCHANGED <<servicing, schedStopped, iters, funcDone, syncBarriers, syncOk, unregDone, clearDone,
                 flushDone, hookSub, hookKind>>

LinkSetHook(s, hk) ==
  /\ steps < MaxSteps
  /\ Mode = "link_reent"
  /\ s \in Subs
  /\ map[s] # 0
  /\ hookKind = "none"
  /\ hk \in {"unreg_all_twice", "unreg_then_sync", "unreg_then_rereg"}
  /\ hookSub' = s
  /\ hookKind' = hk
  /\ steps' = steps + 1
  /\ UNCHANGED <<list, map, nextEid, callerHolds, destroyed, queue, nextSeq, servicing, schedStopped,
                 iters, delivered, completedEvents, funcDone, syncBarriers, syncOk,
                 deliveredAfterUnreg, uafDetected, unregDone, clearDone, flushDone>>

LinkFireHooked ==
  /\ steps < MaxSteps
  /\ Mode = "link_reent"
  /\ hookKind # "none"
  /\ nextSeq <= MaxEvents
  /\ LET head == IF list = <<>> THEN 0 ELSE list[1].eid
         res == RunIterFull(list, map, nextEid, callerHolds, destroyed, delivered,
                            deliveredAfterUnreg, uafDetected,
                            nextSeq, "BlockChecked", nextEid, head, hookSub, hookKind)
     IN /\ list' = res.list
        /\ map' = res.map
        /\ nextEid' = res.nextEid
        /\ callerHolds' = res.held
        /\ destroyed' = res.dest
        /\ delivered' = res.del
        /\ deliveredAfterUnreg' = res.dau
        /\ uafDetected' = res.uaf
        /\ hookKind' = res.hKind
        /\ completedEvents' = completedEvents \cup {nextSeq}
  /\ nextSeq' = nextSeq + 1
  /\ steps' = steps + 1
  /\ UNCHANGED <<queue, servicing, schedStopped, iters, funcDone, syncBarriers, syncOk, unregDone,
                 clearDone, flushDone, hookSub>>

Next ==
  \/ \E s \in Subs, sh \in {TRUE, FALSE} : RegisterSub(s, sh)
  \/ \E s \in Subs : UnregisterSub(s)
  \/ UnregisterAll
  \/ \E s \in Subs : DropCallerRef(s)
  \/ \E k \in AsyncKinds : EnqueueAsync(k)
  \/ CallCustomFunc
  \/ StartAsyncDispatch
  \/ \E k \in SyncKinds : StartSyncSignal(k)
  \/ \E i \in 1..2 : IterStepEnter(i)
  \/ \E i \in 1..2 : IterStepExit(i)
  \/ SyncQueue
  \/ LimitQueue
  \/ StopServicing
  \/ FlushBackground
  \/ \E k \in SyncKinds : LinkFireSync(k)
  \/ \E s \in Subs, hk \in {"unreg_all_twice", "unreg_then_sync", "unreg_then_rereg"} : LinkSetHook(s, hk)
  \/ LinkFireHooked

Spec == Init /\ [][Next]_vars

LiveSpec ==
  /\ Spec
  /\ WF_vars(StartAsyncDispatch)
  /\ \A i \in 1..2 : WF_vars(IterStepEnter(i))
  /\ \A i \in 1..2 : WF_vars(IterStepExit(i))
  /\ WF_vars(FlushBackground)

TypeOK ==
  /\ nextEid \in 1..(MaxSteps + 4)
  /\ nextSeq \in 1..(MaxEvents + 2)
  /\ servicing \in BOOLEAN
  /\ schedStopped \in BOOLEAN
  /\ syncOk \in BOOLEAN
  /\ deliveredAfterUnreg \in BOOLEAN
  /\ uafDetected \in BOOLEAN
  /\ clearDone \in BOOLEAN
  /\ flushDone \in BOOLEAN
  /\ steps \in 0..MaxSteps

RefCountInv ==
  \A i \in 1..Len(list) :
    /\ list[i].count >= 1
    /\ list[i].count = (IF list[i].reg THEN 1 ELSE 0) + ActiveExecs(iters, list[i].eid)

MapListConsistentInv ==
  /\ \A s \in Subs :
       IF map[s] = 0 THEN ~\E i \in 1..Len(list) : list[i].sub = s /\ list[i].reg
       ELSE /\ \E i \in 1..Len(list) : list[i].eid = map[s] /\ list[i].sub = s /\ list[i].reg
            /\ Cardinality({i \in 1..Len(list) : list[i].sub = s /\ list[i].reg}) = 1

SharedLifetimeInv ==
  /\ ~uafDetected
  /\ \A i \in 1..Len(iters) :
       iters[i].inCb => FindIdx(list, iters[i].curEid) # 0

AsyncFIFOInv ==
  \A s \in Subs :
    \A i \in 1..Len(delivered[s]) :
      \A j \in (i + 1)..Len(delivered[s]) :
        delivered[s][i].seq < delivered[s][j].seq

SyncBarrierInv == syncOk

UnregEffectiveInv ==
  \A s \in Subs : unregDone[s] => map[s] = 0

ClearEffectiveInv ==
  clearDone => \A s \in Subs : map[s] = 0

ImmediateQueueEmptyInv ==
  (Mode = "immediate") => queue = <<>>

NoDeliveryAfterUnregInv == ~deliveredAfterUnreg

NoDuplicateDeliveryInv ==
  \A s \in Subs :
    \A i \in 1..Len(delivered[s]) :
      \A j \in (i + 1)..Len(delivered[s]) :
        delivered[s][i].seq # delivered[s][j].seq

WNoAsyncDelivered == \A s \in Subs : Len(delivered[s]) < 2
WNoSyncBarrier == syncBarriers = <<>>
WNoCustomFunc == funcDone = <<>>
WNoFlushDone == ~(Mode = "shutdown" /\ flushDone /\ queue = <<>> /\ completedEvents # {})
WNoSharedDestroyed == \A s \in Subs : ~destroyed[s]

ActiveSubscribers ==
  Cardinality({s \in Subs : map[s] # 0})

CallbacksPendingDepth == Len(queue)

AsyncInFlight ==
  IF \E i \in 1..Len(iters) : ~iters[i].isSync THEN 1 ELSE 0

AsyncPendingPlusActive == Len(queue) + AsyncInFlight

QueuedAsyncSignals ==
  Cardinality({i \in 1..Len(queue) : queue[i].kind \notin {"CustomFunc", "SyncBarrier"}})

PendingSubscriberFanout ==
  (QueuedAsyncSignals + AsyncInFlight) * ActiveSubscribers

HasSyncBarrierQueued ==
  \E i \in 1..Len(queue) : queue[i].kind = "SyncBarrier"

LastSyncBarrierIdx ==
  IF HasSyncBarrierQueued THEN
    CHOOSE i \in 1..Len(queue) :
      queue[i].kind = "SyncBarrier" /\
      (\A j \in 1..Len(queue) : queue[j].kind = "SyncBarrier" => j <= i)
  ELSE 0

VsSyncBarrierWaitItems ==
  IF HasSyncBarrierQueued THEN
    Cardinality({j \in 1..(LastSyncBarrierIdx - 1) : queue[j].kind # "SyncBarrier"}) + AsyncInFlight
  ELSE 0

VsSyncBarrierWaitWhileActive ==
  IF HasSyncBarrierQueued /\ AsyncInFlight = 1 THEN
    Cardinality({j \in 1..(LastSyncBarrierIdx - 1) : queue[j].kind # "SyncBarrier"}) + 1
  ELSE 0

VsSyncBarrierSubscriberFanout ==
  IF HasSyncBarrierQueued THEN
    (Cardinality({j \in 1..(LastSyncBarrierIdx - 1) : queue[j].kind \notin {"CustomFunc", "SyncBarrier"}}) + AsyncInFlight) * ActiveSubscribers
  ELSE 0

AsyncQueueEventuallyDrains ==
  (queue # <<>>) ~> (queue = <<>>)

SyncBarrierEventuallyCompletes ==
  (\E i \in 1..Len(queue) : queue[i].kind = "SyncBarrier") ~>
    (~(\E i \in 1..Len(queue) : queue[i].kind = "SyncBarrier") /\ Len(syncBarriers) > 0)

ActiveIterEventuallyFinishes ==
  (iters # <<>>) ~> (iters = <<>>)

ShutdownFlushEventuallyCompletes ==
  (~servicing /\ queue # <<>>) ~> (queue = <<>> /\ flushDone)

====
