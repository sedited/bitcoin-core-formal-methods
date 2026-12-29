---- MODULE FeeEstimator_If ----
EXTENDS Integers, Naturals

CONSTANTS TxIds, ShortScale

VARIABLES absBestH, absTracked, absAgedFail

absVars == <<absBestH, absTracked, absAgedFail>>

CanTrackAtHeight(txH, bestH) == txH = bestH

IsAgedRemoval(entryH, bestH) == bestH > entryH /\ (bestH - entryH) >= ShortScale

CountsNonBlockFail(inBlock, entryH, bestH) == ~inBlock /\ IsAgedRemoval(entryH, bestH)

AllowsProcessBlock(h, bestH) == h > bestH

AbsInit ==
    /\ absBestH = 0
    /\ absTracked = {}
    /\ absAgedFail = FALSE

AbsTypeOK ==
    /\ absBestH \in Nat
    /\ absTracked \subseteq TxIds
    /\ absAgedFail \in BOOLEAN

AbsNoAgedNonBlockRemovalFail == ~absAgedFail

AbsProcessTx(t) ==
    /\ t \in TxIds
    /\ t \notin absTracked
    /\ absTracked' = absTracked \cup {t}
    /\ UNCHANGED <<absBestH, absAgedFail>>

AbsRemoveTx(t) ==
    /\ t \in absTracked
    /\ absTracked' = absTracked \ {t}
    /\ absAgedFail' \in {absAgedFail, TRUE}
    /\ UNCHANGED absBestH

AbsProcessBlock ==
    /\ AllowsProcessBlock(absBestH', absBestH)
    /\ absTracked' \subseteq absTracked
    /\ UNCHANGED absAgedFail

AbsFlushUnconfirmed ==
    /\ absTracked /= {}
    /\ absTracked' = {}
    /\ absAgedFail' \in {absAgedFail, TRUE}
    /\ UNCHANGED absBestH

AbsReload ==
    /\ absBestH' >= 0
    /\ absTracked' = {}
    /\ UNCHANGED absAgedFail

AbsNext ==
    \/ (\E t \in TxIds : AbsProcessTx(t) \/ AbsRemoveTx(t))
    \/ AbsProcessBlock
    \/ AbsFlushUnconfirmed
    \/ AbsReload

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
