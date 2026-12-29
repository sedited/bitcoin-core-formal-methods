---- MODULE ValidationSignalsRef ----
EXTENDS ValidationSignals

AsyncOnlyQ(q) == SelectSeq(q, LAMBDA item : item.kind \in AsyncKinds)
AbsSubs == {s \in Subs : map[s] # 0}
AbsQueue == [i \in 1..Len(AsyncOnlyQ(queue)) |-> AsyncOnlyQ(queue)[i].kind]
AbsAsyncActive == \E i \in 1..Len(iters) : ~iters[i].isSync
AbsSyncActive == \E i \in 1..Len(iters) : iters[i].isSync
AbsStopped == schedStopped

If == INSTANCE ValidationSignals_If WITH
  VsSubs <- Subs,
  VsAsyncKinds <- AsyncKinds,
  VsSyncKinds <- SyncKinds,
  VsLimitThresh <- LimitThresh,
  absSubs <- AbsSubs,
  absQueue <- AbsQueue,
  absAsyncActive <- AbsAsyncActive,
  absSyncActive <- AbsSyncActive,
  absStopped <- AbsStopped

RefTypeOK == If!AbsTypeOK
RefSerialExec == If!AbsSerialExecInv
RefQueueBound == If!AbsQueueBound(MaxEvents)
RefHelpers ==
  /\ If!VsQueueLen(AbsQueue) = Len(AbsQueue)
  /\ (If!VsOverLimit(AbsQueue, LimitThresh) <=> Len(AbsQueue) > LimitThresh)
  /\ \A k \in AsyncKinds :
       /\ Len(If!VsEnqueue(AbsQueue, k)) = Len(AbsQueue) + 1
       /\ If!VsHead(If!VsEnqueue(AbsQueue, k)) = IF AbsQueue = <<>> THEN k ELSE AbsQueue[1]
       /\ Len(If!VsDequeue(If!VsEnqueue(AbsQueue, k))) = Len(AbsQueue)
RefSpec == If!AbsSpec

====
