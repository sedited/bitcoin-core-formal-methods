-------------------------- MODULE ConnectPipeReach --------------------------
EXTENDS ConnectPipe

R_ChainOfTwo == ~(tipB = "B2")
R_Reorged == ~(tipB = "B3" /\ "B2" \notin invalid)
R_PrefetchUsedOnValid == ~(pc = "stop1" /\ succ /\ tail > 0 /\ tail = Len(inp))
R_PrefetchDegradedOnValid == ~(pc = "stop1" /\ succ /\ tail < Len(inp))
R_Bip30ConsumedQueue == ~(pc = "bip30" /\ tail > 0)
R_FetchRacedMain == ~(pc = "in" /\ \E n \in DOMAIN rdy : ~rdy[n] /\ n = tail + 1)
R_WorkerCaughtFailure == ~(\E w \in Workers : wloc[w] /\ ws[w] = "loop" /\ wn[w] > 0)
R_StaleLocalAcrossBlocks == ~(pc = "idle" /\ \E w \in Workers : wloc[w])
R_SkippedWork == ~(\E w \in Workers : ws[w] = "exec" /\ ~wdo[w])
R_ExcUnwoundWithChecks == ~(exc /\ pc = "ret" /\ ms # "off")
R_ExcBackToIdle == ~(exc /\ pc = "idle")
R_DisconnectedAfterFlush == ~(pc = "disc" /\ dPh = "fin" /\ \A o \in OP : tip[o] = Absent \/ ~tip[o].d)
R_MasterWaited == ~(ms = "woken" /\ todo = 0)
ConnectPhase == {"tx", "in", "scr", "notify", "upd", "end", "cmpl"}
R_StaleIntoValidBlock == ~(pc \in ConnectPhase /\ SpecRun(cur, pre, inj).ok /\ \E w \in Workers : wloc[w])
R_StaleSkipBatch == ~(\E w \in Workers : ws[w] = "exec" /\ ~wdo[w] /\ wloc[w])
R_StaleNextBlockSkip == ~(pc \in ConnectPhase /\ SpecRun(cur, pre, inj).ok /\ \E w \in Workers : ws[w] = "exec" /\ wdo[w] /\ wloc[w])
R_StopWaitsForClaim == ~(pc = "stop2" /\ ~succ /\ \E t \in Tasks : tasks[t] = "claim")
R_AbandonedQueue == ~(pc = "stop1" /\ ~succ /\ inp # <<>> /\ tail < Len(inp) /\ head < Len(inp))
R_TxidGapFallback == ~(cur = "B1" /\ pc = "in" /\ i = 3 /\ j = 2 /\ Len(inp) = 2 /\ tail = 2 /\ ~InOv("d1"))

=============================================================================
