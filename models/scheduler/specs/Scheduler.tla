---- MODULE Scheduler ----
EXTENDS Integers, Sequences, FiniteSets, Util

CONSTANTS
  Mode,
  NW,
  MaxTasks,
  MaxSteps,
  FixPrematureExec,
  FixFlushNoResched,
  Mut

VARIABLES
  taskQ,
  workers,
  stopReq,
  stopWhenEmpty,
  started,
  nextTid,
  execLog,
  prematureExec,
  orderViolated,
  runnerQ,
  runnerRunning,
  runnerExecLog,
  nextCid,
  flushed,
  flushIncomplete,
  staleAfterFlush,
  droppedOnStop,
  workerCrashed,
  steps

vars == <<taskQ, workers, stopReq, stopWhenEmpty, started, nextTid, execLog,
          prematureExec, orderViolated, runnerQ, runnerRunning,
          runnerExecLog, nextCid, flushed, flushIncomplete, staleAfterFlush,
          droppedOnStop, workerCrashed, steps>>

Workers == 1..NW

PQItem == [tid |-> 0, rem |-> 0, kind |-> "pq", period |-> 0]

InitWorker == [pc |-> "off", waitRem |-> 0, curTid |-> 0, curKind |-> "none",
               curPeriod |-> 0, curAct |-> "ok"]

IdleWorker == [pc |-> "idle", waitRem |-> 0, curTid |-> 0, curKind |-> "none",
               curPeriod |-> 0, curAct |-> "ok"]

NThreads == Cardinality({w \in Workers : workers[w].pc \notin {"off", "done"}})

RunnerActive == Cardinality({w \in Workers : workers[w].pc = "running" /\ workers[w].curKind = "pq"})

ShouldStop == stopReq \/ (stopWhenEmpty /\ taskQ = <<>>)

InsertSorted(q, item) ==
  LET gt == {i \in 1..Len(q) : q[i].rem > item.rem}
  IN IF gt = {} THEN Append(q, item)
     ELSE LET p == CHOOSE m \in gt : \A j \in gt : m <= j
          IN SubSeq(q, 1, p - 1) \o <<item>> \o SubSeq(q, p, Len(q))

ShiftQueue(q, d) ==
  [i \in 1..Len(q) |->
    [q[i] EXCEPT !.rem = IF Mut = "mock_forward_add" THEN @ + d ELSE @ - d]]

PopIndex(q) ==
  IF Mut = "wrong_deadline_order" THEN Len(q) ELSE 1

HasDue(q) == \E i \in 1..Len(q) : q[i].rem <= 0

AllDue(q) == \A i \in 1..Len(q) : q[i].rem <= 0

HasPQ(q) == \E i \in 1..Len(q) : q[i].kind = "pq"

RunnerPopIdx(q) ==
  IF Mut = "lifo_runner" THEN Len(q) ELSE 1

RECURSIVE FlushRec(_, _, _, _, _)
FlushRec(rq, tq, log, ncid, added) ==
  IF rq = <<>> THEN
    [rq |-> <<>>, tq |-> tq, log |-> log, ncid |-> ncid, running |-> FALSE, added |-> added, threw |-> FALSE]
  ELSE
    LET idx == RunnerPopIdx(rq)
        cb == rq[idx]
        rq1 == RemoveAt(rq, idx)
        log1 == Append(log, cb.cid)
    IN IF cb.act = "throw" THEN
         IF Mut = "no_raii_unlock" THEN
           [rq |-> rq1, tq |-> tq, log |-> log1, ncid |-> ncid, running |-> TRUE, added |-> added, threw |-> TRUE]
         ELSE
           LET push == rq1 # <<>> /\ ~FixFlushNoResched /\ Mut # "flush_no_sched_push" /\ Mut # "no_resched_after_cb"
               tq1 == IF push THEN InsertSorted(tq, PQItem) ELSE tq
           IN [rq |-> rq1, tq |-> tq1, log |-> log1, ncid |-> ncid, running |-> FALSE,
               added |-> added + (IF push THEN 1 ELSE 0), threw |-> TRUE]
       ELSE
         LET rq2 == IF cb.act = "reent" THEN Append(rq1, [cid |-> ncid, act |-> "ok"]) ELSE rq1
             ncid2 == IF cb.act = "reent" THEN ncid + 1 ELSE ncid
             push == rq2 # <<>> /\ ~FixFlushNoResched /\ Mut # "flush_no_sched_push" /\ Mut # "no_resched_after_cb"
             tq1 == IF push THEN InsertSorted(tq, PQItem) ELSE tq
             added1 == added + (IF push THEN 1 ELSE 0)
         IN IF Mut = "flush_skips_last" THEN
              [rq |-> rq2, tq |-> tq1, log |-> log1, ncid |-> ncid2, running |-> FALSE, added |-> added1, threw |-> FALSE]
            ELSE
              FlushRec(rq2, tq1, log1, ncid2, added1)

RECURSIVE RunDueRec(_, _, _)
RunDueRec(tq, log, n) ==
  IF tq = <<>> \/ ~HasDue(tq) \/ n = 0 THEN
    [tq |-> tq, log |-> log]
  ELSE
    LET idx == PopIndex(tq)
        item == tq[idx]
        tq1 == RemoveAt(tq, idx)
        log1 == Append(log, item.tid)
        tq2 == IF item.kind = "repeat" /\ Mut # "no_repeat_resched"
               THEN InsertSorted(tq1, [tid |-> item.tid, rem |-> item.period, kind |-> "repeat", period |-> item.period])
               ELSE tq1
    IN RunDueRec(tq2, log1, n - 1)

RECURSIVE DrainRunnerRec(_, _, _, _)
DrainRunnerRec(rq, log, ncid, running) ==
  IF rq = <<>> \/ running THEN
    [rq |-> rq, log |-> log, ncid |-> ncid, running |-> running]
  ELSE
    LET idx == RunnerPopIdx(rq)
        cb == rq[idx]
        rq1 == RemoveAt(rq, idx)
        log1 == Append(log, cb.cid)
    IN IF cb.act = "throw" THEN
         [rq |-> rq1, log |-> log1, ncid |-> ncid, running |-> (Mut = "no_raii_unlock")]
       ELSE
         LET rq2 == IF cb.act = "reent" THEN Append(rq1, [cid |-> ncid, act |-> "ok"]) ELSE rq1
             ncid2 == IF cb.act = "reent" THEN ncid + 1 ELSE ncid
         IN IF Mut = "no_resched_after_cb" THEN
              [rq |-> rq2, log |-> log1, ncid |-> ncid2, running |-> FALSE]
            ELSE
              DrainRunnerRec(rq2, log1, ncid2, FALSE)

IsSchedMode == Mode \in {"sched_single", "sched_mt", "sched_every", "sched_stop_both"}
IsRunnerMode == Mode \in {"runner_single", "runner_mt", "runner_flush", "runner_reent"}
IsLinkSched == Mode \in {"link_sched", "link_every"}
IsLinkRunner == Mode \in {"link_runner", "link_runner_flush", "link_runner_throw"}

NeedsStepCap == IsSchedMode \/ IsLinkSched
StepOK == ~NeedsStepCap \/ steps < MaxSteps
NextSteps == IF NeedsStepCap THEN steps + 1 ELSE steps

AutoStartWorkers == Mode \in {"sched_single", "sched_mt", "sched_every", "sched_stop_both",
                              "runner_single", "runner_mt", "runner_reent"}

Init ==
  /\ taskQ = <<>>
  /\ workers = [w \in Workers |-> IF AutoStartWorkers THEN IdleWorker ELSE InitWorker]
  /\ stopReq = FALSE
  /\ stopWhenEmpty = FALSE
  /\ started = AutoStartWorkers
  /\ nextTid = 1
  /\ execLog = <<>>
  /\ prematureExec = FALSE
  /\ orderViolated = FALSE
  /\ runnerQ = <<>>
  /\ runnerRunning = FALSE
  /\ runnerExecLog = <<>>
  /\ nextCid = 1
  /\ flushed = FALSE
  /\ flushIncomplete = FALSE
  /\ staleAfterFlush = FALSE
  /\ droppedOnStop = FALSE
  /\ workerCrashed = FALSE
  /\ steps = 0

ScheduleOnce(d) ==
  /\ steps < MaxSteps
  /\ (IsSchedMode \/ IsLinkSched)
  /\ Mode # "sched_every"
  /\ Mode # "link_every"
  /\ ~(IsSchedMode /\ stopWhenEmpty /\ started /\ NThreads = 0)
  /\ ~(IsLinkSched /\ (stopReq \/ stopWhenEmpty))
  /\ nextTid <= MaxTasks
  /\ d \in (IF IsLinkSched THEN 0..2 ELSE 1..3)
  /\ LET tq1 == InsertSorted(taskQ, [tid |-> nextTid, rem |-> d, kind |-> "once", period |-> 0])
         res == IF IsLinkSched /\ started THEN RunDueRec(tq1, execLog, Len(tq1))
                ELSE [tq |-> tq1, log |-> execLog]
     IN /\ taskQ' = res.tq
        /\ execLog' = res.log
  /\ nextTid' = nextTid + 1
  /\ workers' =
       IF \E w \in Workers : workers[w].pc = "wait_until" THEN
         LET w0 == CHOOSE w \in Workers : workers[w].pc = "wait_until"
         IN [workers EXCEPT ![w0].pc = "idle"]
       ELSE workers
  /\ steps' = steps + 1
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

ScheduleEvery(d) ==
  /\ steps < MaxSteps
  /\ Mode \in {"sched_every", "link_every"}
  /\ ~(IsLinkSched /\ (stopReq \/ stopWhenEmpty))
  /\ nextTid <= MaxTasks
  /\ d \in 1..2
  /\ taskQ' = InsertSorted(taskQ, [tid |-> nextTid, rem |-> d, kind |-> "repeat", period |-> d])
  /\ nextTid' = nextTid + 1
  /\ workers' =
       IF \E w \in Workers : workers[w].pc = "wait_until" THEN
         LET w0 == CHOOSE w \in Workers : workers[w].pc = "wait_until"
         IN [workers EXCEPT ![w0].pc = "idle"]
       ELSE workers
  /\ steps' = steps + 1
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

MockForward(delta) ==
  /\ steps < MaxSteps
  /\ (IsSchedMode \/ IsLinkSched)
  /\ ~(IsLinkSched /\ (stopReq \/ stopWhenEmpty))
  /\ delta \in 1..2
  /\ taskQ # <<>>
  /\ LET tq1 == ShiftQueue(taskQ, delta)
         res == IF IsLinkSched /\ started THEN RunDueRec(tq1, execLog, Len(tq1))
                ELSE [tq |-> tq1, log |-> execLog]
     IN /\ taskQ' = res.tq
        /\ execLog' = res.log
  /\ workers' =
       IF \E w \in Workers : workers[w].pc = "wait_until" THEN
         LET w0 == CHOOSE w \in Workers : workers[w].pc = "wait_until"
         IN [workers EXCEPT ![w0].pc = "idle"]
       ELSE workers
  /\ steps' = steps + 1
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, nextTid, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

AdvanceTime ==
  /\ steps < MaxSteps
  /\ IsSchedMode
  /\ \E i \in 1..Len(taskQ) : taskQ[i].rem > 0
  /\ taskQ' = [i \in 1..Len(taskQ) |-> [taskQ[i] EXCEPT !.rem = @ - 1]]
  /\ workers' = [w \in Workers |->
       IF workers[w].pc = "wait_until"
       THEN [workers[w] EXCEPT !.waitRem = @ - 1]
       ELSE workers[w]]
  /\ steps' = steps + 1
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

WorkerStart(w) ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ workers[w].pc = "off"
  /\ ~stopReq
  /\ workers' = [workers EXCEPT ![w].pc = "idle"]
  /\ started' = TRUE
  /\ steps' = NextSteps
  /\ UNCHANGED <<taskQ, stopReq, stopWhenEmpty, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

WorkerWaitUntil(w) ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ workers[w].pc = "idle"
  /\ ~ShouldStop
  /\ taskQ # <<>>
  /\ workers' = [workers EXCEPT ![w].pc = "wait_until", ![w].waitRem = Head(taskQ).rem]
  /\ steps' = NextSteps
  /\ UNCHANGED <<taskQ, stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

WorkerTimeout(w) ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ workers[w].pc = "wait_until"
  /\ workers[w].waitRem <= 0
  /\ workers' = [workers EXCEPT ![w].pc = "timed_out"]
  /\ steps' = NextSteps
  /\ UNCHANGED <<taskQ, stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

WorkerPop(w) ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ workers[w].pc = "timed_out"
  /\ IF ShouldStop \/ taskQ = <<>> THEN
       /\ workers' = [workers EXCEPT ![w].pc = "idle"]
       /\ UNCHANGED <<taskQ, execLog, prematureExec, orderViolated,
                      runnerQ, runnerRunning, runnerExecLog>>
     ELSE IF FixPrematureExec /\ Head(taskQ).rem > 0 THEN
       /\ workers' = [workers EXCEPT ![w].pc = "idle"]
       /\ UNCHANGED <<taskQ, execLog, prematureExec, orderViolated,
                      runnerQ, runnerRunning, runnerExecLog>>
     ELSE
       LET idx == PopIndex(taskQ)
           item == taskQ[idx]
           tq1 == RemoveAt(taskQ, idx)
           early == item.rem > 0
           badOrd == \E j \in 1..Len(taskQ) : taskQ[j].rem < item.rem
       IN IF item.kind = "pq" THEN
            IF (runnerRunning /\ Mut # "no_running_guard") \/ runnerQ = <<>> THEN
              /\ taskQ' = tq1
              /\ workers' = [workers EXCEPT ![w].pc = "idle"]
              /\ UNCHANGED <<execLog, prematureExec, orderViolated,
                             runnerQ, runnerRunning, runnerExecLog>>
            ELSE
              LET cidx == RunnerPopIdx(runnerQ)
                  cb == runnerQ[cidx]
              IN /\ taskQ' = tq1
                 /\ runnerQ' = RemoveAt(runnerQ, cidx)
                 /\ runnerRunning' = TRUE
                 /\ runnerExecLog' = Append(runnerExecLog, cb.cid)
                 /\ workers' = [workers EXCEPT ![w].pc = "running", ![w].curTid = 0,
                                ![w].curKind = "pq", ![w].curPeriod = 0,
                                ![w].curAct = cb.act]
                 /\ UNCHANGED <<execLog, prematureExec, orderViolated>>
          ELSE
            /\ taskQ' = tq1
            /\ execLog' = Append(execLog, item.tid)
            /\ prematureExec' = (prematureExec \/ early)
            /\ orderViolated' = (orderViolated \/ badOrd)
            /\ workers' = [workers EXCEPT ![w].pc = "running", ![w].curTid = item.tid,
                           ![w].curKind = item.kind, ![w].curPeriod = item.period,
                           ![w].curAct = "ok"]
            /\ UNCHANGED <<runnerQ, runnerRunning, runnerExecLog>>
  /\ steps' = NextSteps
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, nextTid, nextCid, flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

WorkerFinish(w) ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ workers[w].pc = "running"
  /\ LET k == workers[w].curKind
         act == workers[w].curAct
     IN IF k = "pq" THEN
          LET rq1 == IF act = "reent" THEN Append(runnerQ, [cid |-> nextCid, act |-> "ok"]) ELSE runnerQ
              ncid1 == IF act = "reent" THEN nextCid + 1 ELSE nextCid
              stuck == (act = "throw" /\ Mut = "no_raii_unlock")
              newRunning == IF stuck THEN TRUE ELSE (RunnerActive > 1)
              push == ~newRunning /\ rq1 # <<>> /\ Mut # "no_resched_after_cb"
          IN /\ runnerQ' = rq1
             /\ nextCid' = ncid1
             /\ runnerRunning' = newRunning
             /\ taskQ' = IF push THEN InsertSorted(taskQ, PQItem) ELSE taskQ
             /\ workerCrashed' = (workerCrashed \/ act = "throw")
             /\ workers' = [workers EXCEPT ![w].pc = IF act = "throw" THEN "done" ELSE "idle",
                            ![w].curTid = 0, ![w].curKind = "none", ![w].curPeriod = 0,
                            ![w].curAct = "ok"]
        ELSE
          /\ taskQ' = IF k = "repeat" /\ Mut # "no_repeat_resched"
                      THEN InsertSorted(taskQ, [tid |-> workers[w].curTid, rem |-> workers[w].curPeriod,
                                                kind |-> "repeat", period |-> workers[w].curPeriod])
                      ELSE taskQ
          /\ workers' = [workers EXCEPT ![w].pc = "idle", ![w].curTid = 0,
                         ![w].curKind = "none", ![w].curPeriod = 0, ![w].curAct = "ok"]
          /\ UNCHANGED <<runnerQ, runnerRunning, nextCid, workerCrashed>>
  /\ steps' = NextSteps
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerExecLog, flushed, flushIncomplete, staleAfterFlush, droppedOnStop>>

WorkerExit(w) ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ workers[w].pc \in {"idle", "wait_until", "timed_out"}
  /\ ShouldStop
  /\ workers' = [workers EXCEPT ![w].pc = "done"]
  /\ steps' = NextSteps
  /\ UNCHANGED <<taskQ, stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

RequestStop ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ ~stopReq
  /\ (Mode = "sched_stop_both" \/ ~stopWhenEmpty)
  /\ stopReq' = TRUE
  /\ LET nextQ == IF Mut = "stop_clears_queue" THEN <<>> ELSE taskQ
     IN /\ taskQ' = nextQ
        /\ droppedOnStop' = (droppedOnStop \/ Len(nextQ) < Len(taskQ))
  /\ steps' = NextSteps
  /\ UNCHANGED <<workers, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, workerCrashed>>

RequestStopWhenDrained ==
  /\ StepOK
  /\ (IsSchedMode \/ IsRunnerMode)
  /\ Mode # "sched_every"
  /\ ~stopWhenEmpty
  /\ (Mode = "sched_stop_both" \/ ~stopReq)
  /\ stopWhenEmpty' = TRUE
  /\ steps' = NextSteps
  /\ UNCHANGED <<taskQ, workers, stopReq, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

RunnerInsert(act) ==
  /\ (IsRunnerMode \/ IsLinkRunner)
  /\ ~(IsRunnerMode /\ Mode # "runner_flush" /\ stopWhenEmpty /\ started /\ NThreads = 0)
  /\ ~(IsLinkRunner /\ stopWhenEmpty)
  /\ nextCid <= MaxTasks
  /\ act \in (IF Mode \in {"runner_reent", "link_runner_throw"} THEN {"ok", "reent", "throw"}
              ELSE IF Mode = "link_runner" THEN {"ok", "reent"}
              ELSE {"ok"})
  /\ runnerQ' = Append(runnerQ, [cid |-> nextCid, act |-> act])
  /\ nextCid' = nextCid + 1
  /\ taskQ' = IF ~runnerRunning THEN InsertSorted(taskQ, PQItem) ELSE taskQ
  /\ workers' =
       IF ~runnerRunning /\ (\E w \in Workers : workers[w].pc = "wait_until") THEN
         LET w0 == CHOOSE w \in Workers : workers[w].pc = "wait_until"
         IN [workers EXCEPT ![w0].pc = "idle"]
       ELSE workers
  /\ UNCHANGED <<stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 runnerRunning, runnerExecLog, flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed, steps>>

RunnerFlush ==
  /\ Mode \in {"runner_flush", "link_runner_flush", "link_runner_throw"}
  /\ NThreads = 0
  /\ ~runnerRunning
  /\ runnerQ # <<>>
  /\ LET res == FlushRec(runnerQ, taskQ, runnerExecLog, nextCid, 0)
     IN /\ runnerQ' = res.rq
        /\ taskQ' = res.tq
        /\ runnerExecLog' = res.log
        /\ nextCid' = res.ncid
        /\ runnerRunning' = res.running
        /\ flushed' = TRUE
        /\ flushIncomplete' = (flushIncomplete \/ (~res.threw /\ res.rq # <<>>))
        /\ staleAfterFlush' = (staleAfterFlush \/ res.added > 0)
  /\ UNCHANGED <<workers, stopReq, stopWhenEmpty, started, nextTid, execLog, prematureExec, orderViolated,
                 droppedOnStop, workerCrashed, steps>>

LinkStartService ==
  /\ steps < MaxSteps
  /\ IsLinkSched
  /\ ~started
  /\ ~stopReq
  /\ ~stopWhenEmpty
  /\ LET res == RunDueRec(taskQ, execLog, Len(taskQ))
     IN /\ taskQ' = res.tq
        /\ execLog' = res.log
  /\ started' = TRUE
  /\ steps' = steps + 1
  /\ UNCHANGED <<workers, stopReq, stopWhenEmpty, nextTid, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

LinkStop ==
  /\ StepOK
  /\ (IsLinkSched \/ IsLinkRunner)
  /\ ~stopReq
  /\ ~stopWhenEmpty
  /\ stopReq' = TRUE
  /\ started' = TRUE
  /\ LET nextQ == IF Mut = "stop_clears_queue" THEN <<>> ELSE taskQ
     IN /\ taskQ' = nextQ
        /\ droppedOnStop' = (droppedOnStop \/ Len(nextQ) < Len(taskQ))
  /\ steps' = NextSteps
  /\ UNCHANGED <<workers, stopWhenEmpty, nextTid, execLog, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, workerCrashed>>

LinkStopWhenDrained ==
  /\ steps < MaxSteps
  /\ Mode = "link_sched"
  /\ ~stopReq
  /\ ~stopWhenEmpty
  /\ AllDue(taskQ)
  /\ LET res == RunDueRec(taskQ, execLog, Len(taskQ))
     IN /\ taskQ' = res.tq
        /\ execLog' = res.log
  /\ stopWhenEmpty' = TRUE
  /\ started' = TRUE
  /\ steps' = steps + 1
  /\ UNCHANGED <<workers, stopReq, nextTid, prematureExec, orderViolated,
                 runnerQ, runnerRunning, runnerExecLog, nextCid,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed>>

LinkDrainRunner ==
  /\ Mode = "link_runner"
  /\ ~stopReq
  /\ ~stopWhenEmpty
  /\ runnerQ # <<>>
  /\ LET res == DrainRunnerRec(runnerQ, runnerExecLog, nextCid, runnerRunning)
     IN /\ runnerQ' = res.rq
        /\ runnerExecLog' = res.log
        /\ nextCid' = res.ncid
        /\ runnerRunning' = res.running
  /\ taskQ' = <<>>
  /\ stopWhenEmpty' = TRUE
  /\ started' = TRUE
  /\ UNCHANGED <<workers, stopReq, nextTid, execLog, prematureExec, orderViolated,
                 flushed, flushIncomplete, staleAfterFlush, droppedOnStop, workerCrashed, steps>>

Next ==
  \/ \E d \in 0..3 : ScheduleOnce(d)
  \/ \E d \in 1..2 : ScheduleEvery(d)
  \/ \E delta \in 1..2 : MockForward(delta)
  \/ AdvanceTime
  \/ \E w \in Workers : WorkerStart(w)
  \/ \E w \in Workers : WorkerWaitUntil(w)
  \/ \E w \in Workers : WorkerTimeout(w)
  \/ \E w \in Workers : WorkerPop(w)
  \/ \E w \in Workers : WorkerFinish(w)
  \/ \E w \in Workers : WorkerExit(w)
  \/ RequestStop
  \/ RequestStopWhenDrained
  \/ \E act \in {"ok", "reent", "throw"} : RunnerInsert(act)
  \/ RunnerFlush
  \/ LinkStartService
  \/ LinkStop
  \/ LinkStopWhenDrained
  \/ LinkDrainRunner

Spec == Init /\ [][Next]_vars

LiveSpec ==
  /\ Spec
  /\ \A w \in Workers :
       /\ WF_vars(WorkerWaitUntil(w))
       /\ WF_vars(WorkerTimeout(w))
       /\ WF_vars(WorkerPop(w))
       /\ WF_vars(WorkerFinish(w))
       /\ WF_vars(WorkerExit(w))
  /\ WF_vars(RunnerFlush)

TypeOK ==
  /\ stopReq \in BOOLEAN
  /\ stopWhenEmpty \in BOOLEAN
  /\ started \in BOOLEAN
  /\ nextTid \in 1..(MaxTasks + 1)
  /\ prematureExec \in BOOLEAN
  /\ orderViolated \in BOOLEAN
  /\ runnerRunning \in BOOLEAN
  /\ nextCid \in 1..(2 * MaxTasks + 2)
  /\ flushed \in BOOLEAN
  /\ flushIncomplete \in BOOLEAN
  /\ staleAfterFlush \in BOOLEAN
  /\ droppedOnStop \in BOOLEAN
  /\ workerCrashed \in BOOLEAN
  /\ steps \in 0..MaxSteps

NoPrematureExecInv == ~prematureExec

DeadlineOrderInv == ~orderViolated

NoDroppedOnStopInv == ~droppedOnStop

RunnerMutualExclusionInv == RunnerActive <= 1

RunnerProgressAfterThrowInv == (RunnerActive = 0) => ~runnerRunning

RunnerFIFOInv ==
  \A i \in 1..Len(runnerExecLog) :
    \A j \in (i + 1)..Len(runnerExecLog) :
      runnerExecLog[i] < runnerExecLog[j]

RunnerNoLostWakeupInv ==
  (IsRunnerMode /\ runnerQ # <<>> /\ ~runnerRunning /\ ~stopReq /\ ~flushed) =>
    HasPQ(taskQ)

DrainCompleteInv ==
  (stopWhenEmpty /\ ~stopReq /\ ~workerCrashed /\ started /\ NThreads = 0) =>
    (taskQ = <<>> /\ (IsRunnerMode => runnerQ = <<>>))

DestructorSafeInv ==
  (stopWhenEmpty /\ ~workerCrashed /\ started /\ NThreads = 0) => taskQ = <<>>

NoStaleAfterFlushInv == ~staleAfterFlush

FlushEmptiesRunnerInv == ~flushIncomplete

WNoExec == execLog = <<>>
WNoRunnerExec == Len(runnerExecLog) < 2
WNoFlush == ~flushed
WNoRepeatTwice == Len(execLog) < 2
WNoDrained == ~(stopWhenEmpty /\ started /\ NThreads = 0 /\ Len(execLog) >= 1)
WNoRunnerDrained == ~(stopWhenEmpty /\ started /\ NThreads = 0 /\ Len(runnerExecLog) >= 2)
WNoReentExec == Len(runnerExecLog) < 3

RunnerQueueDepth == Len(runnerQ)

RunnerPendingPlusActive == Len(runnerQ) + (IF runnerRunning THEN 1 ELSE 0)

SyncBarrierWaitItems ==
  IF ~stopReq /\ ~workerCrashed THEN RunnerPendingPlusActive ELSE 0

RunnerPendingWhileActive ==
  IF runnerRunning THEN Len(runnerQ) + 1 ELSE 0

RunnerEventuallyDrains ==
  (runnerQ # <<>>) ~> (runnerQ = <<>> \/ stopReq \/ workerCrashed)

RunnerGracefulDrain ==
  (stopWhenEmpty /\ ~stopReq) ~> (NThreads = 0 /\ (workerCrashed \/ (taskQ = <<>> /\ runnerQ = <<>>)))

WorkersEventuallyExitOnStop ==
  stopReq ~> (NThreads = 0)

RunnerRecoversAfterThrow ==
  runnerRunning ~> ~runnerRunning

====
