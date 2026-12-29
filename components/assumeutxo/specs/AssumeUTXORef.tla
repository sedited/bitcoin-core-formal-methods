---- MODULE AssumeUTXORef ----
EXTENDS AssumeUTXO

AbsSnapHeight == IF numCS = 2 THEN SnapH ELSE -1

If == INSTANCE AssumeUTXO_If WITH
    SnapH <- SnapH,
    TipDomain <- Tips,
    absHeadersReady <- headersReady,
    absNumCS <- numCS,
    absIbdTip <- ibdTip,
    absSnapStatus <- snapStatus,
    absSnapTip <- snapTip,
    absSnapHeight <- AbsSnapHeight

RefTypeOK == If!AbsTypeOK
RefSingleActive == If!AbsSingleActive
RefBgStopsAtTarget == If!AbsBgStopsAtTarget
RefHelpers ==
    /\ If!SnapActiveTip(numCS, snapStatus, ibdTip, snapTip) = ActiveTip
    /\ If!CanActivateSnap(headersReady, numCS, ibdTip) = (headersReady /\ numCS = 1 /\ ibdTip < SnapH)
    /\ If!SnapBlockfileType(SnapH, AbsSnapHeight) = (IF numCS = 2 THEN "ASSUMED" ELSE "NORMAL")
    /\ If!SnapPruneStart(numCS, snapStatus) = (IF numCS = 2 /\ snapStatus = "UNVALIDATED" THEN SnapH + 1 ELSE 0)
    /\ If!SnapPruneLockHeight(ActiveTip, -1, 10) = ActiveTip
RefSpec == If!AbsSpec

====
