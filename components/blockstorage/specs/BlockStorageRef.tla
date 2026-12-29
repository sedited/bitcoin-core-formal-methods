---- MODULE BlockStorageRef ----
EXTENDS BlockStorage

If == INSTANCE BlockStorage_If WITH
    N <- N,
    KeepDepth <- KeepDepth,
    PruneLockBuf <- PruneLockBuf,
    absHaveData <- haveData,
    absHaveUndo <- haveUndo,
    absHavePruned <- havePruned,
    absTipH <- tipH,
    absPruneLock <- pruneLock

RefTypeOK == If!AbsTypeOK
RefUndoSubsetData == If!AbsUndoSubsetData
RefHelpers ==
    /\ If!PruneWindowFloor(tipH) = Max(0, tipH - KeepDepth)
    /\ If!PruneLockFloor(tipH, pruneLock) = PruneLockCap(tipH, pruneLock)
RefSpec == If!AbsSpec

====
