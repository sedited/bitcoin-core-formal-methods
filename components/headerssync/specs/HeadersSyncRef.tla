---- MODULE HeadersSyncRef ----
EXTENDS HeadersSync

AbsPhase ==
    CASE sync.st = "none" -> "NONE"
      [] sync.st = "pre" -> "PRE"
      [] OTHER -> "RE"

AbsWork == IF sync.st = "none" THEN 0 ELSE sync.work
AbsCommCount == IF sync.st = "none" THEN 0 ELSE Len(sync.comm)
AbsBufCount == IF sync.st = "redl" THEN Len(sync.buf) ELSE 0
AbsBestWork == CumWork(Best(stored))

If == INSTANCE HeadersSync_If WITH
    Wmin <- AntiDoSWork,
    MaxComm <- Cmax,
    MaxBuf <- B,
    absPhase <- AbsPhase,
    absWork <- AbsWork,
    absCommCount <- AbsCommCount,
    absBufCount <- AbsBufCount,
    absBestWork <- AbsBestWork

RefTypeOK == If!AbsTypeOK
RefMemoryBound == If!AbsMemoryBound
RefPreBelowTarget == If!AbsPreBelowTarget
RefHelpers ==
    /\ If!AntiDoSWorkThreshold(Wmin, NearTipWork) = AntiDoSWork
    /\ (sync.st = "redl" => If!ShouldReleaseBuf(sync.all, Len(sync.buf), B) = NRel(sync))
    /\ (sync.st # "none" => If!CommitAtHeight(sync.h, P, sync.off) = (sync.h % P = sync.off))
RefSpec == If!AbsSpec

====
