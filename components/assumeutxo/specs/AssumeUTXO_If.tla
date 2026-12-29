---- MODULE AssumeUTXO_If ----
EXTENDS Naturals, Integers, FiniteSets, Util

CONSTANTS SnapH, TipDomain

VARIABLES
    absHeadersReady,
    absNumCS,
    absIbdTip,
    absSnapStatus,
    absSnapTip,
    absSnapHeight

absVars == <<absHeadersReady, absNumCS, absIbdTip, absSnapStatus, absSnapTip, absSnapHeight>>

SnapStatuses == {"NONE", "UNVALIDATED", "VALIDATED", "INVALID"}

CanActivateSnap(hdrReady, ncs, ibd) ==
    hdrReady /\ ncs = 1 /\ ibd < SnapH

SnapActiveTip(ncs, status, ibd, snap) ==
    IF ncs = 2 /\ status # "INVALID" THEN snap ELSE ibd

SnapBlockfileType(h, sHeight) ==
    IF sHeight = -1 THEN "NORMAL"
    ELSE IF h >= sHeight THEN "ASSUMED"
    ELSE "NORMAL"

SnapPruneStart(ncs, status) ==
    IF ncs = 2 /\ status = "UNVALIDATED" THEN SnapH + 1 ELSE 0

SnapPruneLockHeight(activeTip, lockH, buf) ==
    IF lockH = -1 THEN activeTip
    ELSE Max(1, Min(activeTip, lockH - buf - 1))

AbsInit ==
    /\ absHeadersReady = FALSE
    /\ absNumCS = 1
    /\ absIbdTip \in TipDomain
    /\ absIbdTip < SnapH
    /\ absSnapStatus = "NONE"
    /\ absSnapTip = 0
    /\ absSnapHeight = -1

AbsTypeOK ==
    /\ absHeadersReady \in BOOLEAN
    /\ absNumCS \in {1, 2}
    /\ absIbdTip \in TipDomain
    /\ absSnapStatus \in SnapStatuses
    /\ absSnapTip \in TipDomain \cup {0}
    /\ absSnapHeight \in {-1, SnapH}

AbsSingleActive ==
    /\ (absNumCS = 1 => absSnapStatus = "NONE")
    /\ (absNumCS = 2 => absSnapStatus \in {"UNVALIDATED", "VALIDATED", "INVALID"})

AbsBgStopsAtTarget ==
    (absNumCS = 2 /\ absSnapStatus \in {"UNVALIDATED", "VALIDATED"}) => absIbdTip <= SnapH

AbsSyncHeaders ==
    /\ ~absHeadersReady
    /\ absHeadersReady' = TRUE
    /\ UNCHANGED <<absNumCS, absIbdTip, absSnapStatus, absSnapTip, absSnapHeight>>

AbsActivateSnap ==
    /\ CanActivateSnap(absHeadersReady, absNumCS, absIbdTip)
    /\ absNumCS' = 2
    /\ absSnapStatus' = "UNVALIDATED"
    /\ absSnapTip' = SnapH
    /\ absSnapHeight' = SnapH
    /\ UNCHANGED <<absHeadersReady, absIbdTip>>

AbsAdvanceIBD ==
    /\ absHeadersReady
    /\ absIbdTip' \in TipDomain
    /\ absIbdTip' > absIbdTip
    /\ IF absNumCS = 1 THEN
           UNCHANGED <<absHeadersReady, absNumCS, absSnapStatus, absSnapTip, absSnapHeight>>
       ELSE
           /\ absSnapStatus = "UNVALIDATED"
           /\ absIbdTip' <= SnapH
           /\ IF absIbdTip' < SnapH THEN
                  UNCHANGED <<absHeadersReady, absNumCS, absSnapStatus, absSnapTip, absSnapHeight>>
              ELSE
                  /\ absSnapStatus' \in {"VALIDATED", "INVALID"}
                  /\ UNCHANGED <<absHeadersReady, absNumCS, absSnapTip, absSnapHeight>>

AbsAdvanceTip ==
    /\ IF absNumCS = 2 THEN
           /\ absSnapStatus \in {"UNVALIDATED", "VALIDATED"}
           /\ absSnapTip' \in TipDomain
           /\ absSnapTip' > absSnapTip
           /\ UNCHANGED <<absHeadersReady, absNumCS, absIbdTip, absSnapStatus, absSnapHeight>>
       ELSE
           /\ absIbdTip' \in TipDomain
           /\ absIbdTip' > absIbdTip
           /\ UNCHANGED <<absHeadersReady, absNumCS, absSnapStatus, absSnapTip, absSnapHeight>>

AbsRestart ==
    /\ IF absNumCS = 1 \/ absSnapStatus = "UNVALIDATED" THEN
           UNCHANGED absVars
       ELSE IF absSnapStatus = "VALIDATED" THEN
           /\ absNumCS' = 1
           /\ absIbdTip' = absSnapTip
           /\ absSnapStatus' = "NONE"
           /\ absSnapTip' = 0
           /\ absSnapHeight' = -1
           /\ UNCHANGED absHeadersReady
       ELSE
           /\ absNumCS' = 1
           /\ absSnapStatus' = "NONE"
           /\ absSnapTip' = 0
           /\ absSnapHeight' = -1
           /\ UNCHANGED <<absHeadersReady, absIbdTip>>

AbsNext ==
    \/ AbsSyncHeaders
    \/ AbsActivateSnap
    \/ AbsAdvanceIBD
    \/ AbsAdvanceTip
    \/ AbsRestart

AbsSpec == AbsInit /\ [][AbsNext]_absVars

====
