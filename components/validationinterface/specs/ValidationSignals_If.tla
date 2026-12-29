---- MODULE ValidationSignals_If ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS
  VsSubs,
  VsAsyncKinds,
  VsSyncKinds,
  VsLimitThresh

VARIABLES
  absSubs,
  absQueue,
  absAsyncActive,
  absSyncActive,
  absStopped

absVars == <<absSubs, absQueue, absAsyncActive, absSyncActive, absStopped>>

VsQueueLen(q) == Len(q)

VsOverLimit(q, thresh) == Len(q) > thresh

VsEnqueue(q, k) == Append(q, k)

VsDequeue(q) == IF q = <<>> THEN <<>> ELSE Tail(q)

VsHead(q) == Head(q)

AbsInit ==
  /\ absSubs = {}
  /\ absQueue = <<>>
  /\ absAsyncActive = FALSE
  /\ absSyncActive = FALSE
  /\ absStopped = FALSE

AbsTypeOK ==
  /\ absSubs \subseteq VsSubs
  /\ \A i \in 1..Len(absQueue) : absQueue[i] \in VsAsyncKinds
  /\ absAsyncActive \in BOOLEAN
  /\ absSyncActive \in BOOLEAN
  /\ absStopped \in BOOLEAN

AbsSerialExecInv ==
  /\ absAsyncActive \in BOOLEAN
  /\ (absStopped => ~absAsyncActive)

AbsQueueBound(k) == Len(absQueue) <= k

AbsRegister(s) ==
  /\ s \in VsSubs
  /\ absSubs' = absSubs \cup {s}
  /\ UNCHANGED <<absQueue, absAsyncActive, absSyncActive, absStopped>>

AbsUnregister(s) ==
  /\ s \in VsSubs
  /\ absSubs' = absSubs \ {s}
  /\ UNCHANGED <<absQueue, absAsyncActive, absSyncActive, absStopped>>

AbsClear ==
  /\ absSubs' = {}
  /\ UNCHANGED <<absQueue, absAsyncActive, absSyncActive, absStopped>>

AbsEnqueueAsync(k) ==
  /\ k \in VsAsyncKinds
  /\ absQueue' = Append(absQueue, k)
  /\ UNCHANGED <<absSubs, absAsyncActive, absSyncActive, absStopped>>

AbsDispatchAsyncStart ==
  /\ ~absStopped
  /\ ~absAsyncActive
  /\ absQueue # <<>>
  /\ absQueue' = Tail(absQueue)
  /\ absAsyncActive' = TRUE
  /\ UNCHANGED <<absSubs, absSyncActive, absStopped>>

AbsDispatchAsyncFinish ==
  /\ absAsyncActive
  /\ absAsyncActive' = FALSE
  /\ UNCHANGED <<absSubs, absQueue, absSyncActive, absStopped>>

AbsDispatchAsync ==
  /\ ~absStopped
  /\ ~absAsyncActive
  /\ absQueue # <<>>
  /\ absQueue' = Tail(absQueue)
  /\ UNCHANGED <<absSubs, absAsyncActive, absSyncActive, absStopped>>

AbsFireSync(k) ==
  /\ k \in VsSyncKinds
  /\ UNCHANGED absVars

AbsFireSyncStart(k) ==
  /\ k \in VsSyncKinds
  /\ absSyncActive' = TRUE
  /\ UNCHANGED <<absSubs, absQueue, absAsyncActive, absStopped>>

AbsFireSyncFinish ==
  /\ absSyncActive
  /\ absSyncActive' = FALSE
  /\ UNCHANGED <<absSubs, absQueue, absAsyncActive, absStopped>>

AbsSyncBarrier ==
  /\ ~absStopped
  /\ ~absAsyncActive
  /\ absQueue' = <<>>
  /\ UNCHANGED <<absSubs, absAsyncActive, absSyncActive, absStopped>>

AbsLimitQueue ==
  /\ ~absStopped
  /\ ~absAsyncActive
  /\ IF Len(absQueue) > VsLimitThresh
     THEN absQueue' = <<>>
     ELSE absQueue' = absQueue
  /\ UNCHANGED <<absSubs, absAsyncActive, absSyncActive, absStopped>>

AbsStop ==
  /\ ~absStopped
  /\ ~absAsyncActive
  /\ absStopped' = TRUE
  /\ UNCHANGED <<absSubs, absQueue, absAsyncActive, absSyncActive>>

AbsFlushBackground ==
  /\ absStopped
  /\ ~absAsyncActive
  /\ absQueue' = <<>>
  /\ UNCHANGED <<absSubs, absAsyncActive, absSyncActive, absStopped>>

AbsNext ==
  \/ \E s \in VsSubs : AbsRegister(s) \/ AbsUnregister(s)
  \/ AbsClear
  \/ \E k \in VsAsyncKinds : AbsEnqueueAsync(k)
  \/ AbsDispatchAsyncStart
  \/ AbsDispatchAsyncFinish
  \/ AbsDispatchAsync
  \/ \E k \in VsSyncKinds : AbsFireSync(k) \/ AbsFireSyncStart(k)
  \/ AbsFireSyncFinish
  \/ AbsSyncBarrier
  \/ AbsLimitQueue
  \/ AbsStop
  \/ AbsFlushBackground

AbsStep == AbsNext \/ UNCHANGED absVars

AbsStepSpec == [][AbsStep]_absVars

AbsSpec == AbsInit /\ AbsStepSpec

====
