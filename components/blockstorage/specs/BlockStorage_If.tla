---- MODULE BlockStorage_If ----
EXTENDS Integers, FiniteSets, Util

CONSTANTS N, KeepDepth, PruneLockBuf

VARIABLES
    absHaveData,
    absHaveUndo,
    absHavePruned,
    absTipH,
    absPruneLock

absVars == <<absHaveData, absHaveUndo, absHavePruned, absTipH, absPruneLock>>

Blocks == 0..(N - 1)

PruneWindowFloor(tH) == Max(0, tH - KeepDepth)

PruneLockFloor(tH, pl) ==
    IF pl = -1 THEN tH ELSE Max(1, Min(tH, pl - PruneLockBuf - 1))

AbsInit ==
    /\ absHaveData = {0}
    /\ absHaveUndo = {}
    /\ absHavePruned = FALSE
    /\ absTipH = 0
    /\ absPruneLock = -1

AbsTypeOK ==
    /\ absHaveData \subseteq Blocks
    /\ absHaveUndo \subseteq Blocks
    /\ absHavePruned \in BOOLEAN
    /\ absTipH >= 0
    /\ absPruneLock >= -1

AbsUndoSubsetData ==
    /\ ~(0 \in absHaveUndo)
    /\ absHaveUndo \subseteq absHaveData

AbsReceive ==
    /\ \E b \in Blocks \ absHaveData :
        /\ absHaveData' = absHaveData \cup {b}
        /\ absHaveUndo' \subseteq absHaveData' \ {0}
        /\ absHaveUndo \subseteq absHaveUndo'
        /\ absTipH' >= absTipH
        /\ UNCHANGED <<absHavePruned, absPruneLock>>

AbsAdvanceTip ==
    /\ absTipH' > absTipH
    /\ UNCHANGED <<absHaveData, absHaveUndo, absHavePruned, absPruneLock>>

AbsChangeLock ==
    /\ absPruneLock' >= -1
    /\ UNCHANGED <<absHaveData, absHaveUndo, absHavePruned, absTipH>>

AbsPrune ==
    /\ absHaveData' \subseteq absHaveData
    /\ absHaveUndo' \subseteq (absHaveUndo \cap absHaveData')
    /\ absHavePruned' = (absHavePruned \/ absHaveData' # absHaveData)
    /\ UNCHANGED <<absTipH, absPruneLock>>

AbsReload ==
    /\ absPruneLock' = -1
    /\ UNCHANGED <<absHaveData, absHaveUndo, absHavePruned, absTipH>>

AbsNext ==
    \/ AbsReceive
    \/ AbsAdvanceTip
    \/ AbsChangeLock
    \/ AbsPrune
    \/ AbsReload

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
