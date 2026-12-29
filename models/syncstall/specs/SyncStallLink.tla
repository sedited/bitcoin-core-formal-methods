---- MODULE SyncStallLink ----
EXTENDS SyncStall

VARIABLES lastGh, lastGh2

linkVars == <<vars, lastGh, lastGh2>>

GhStart ==
    CASE bestHdr = "B0" -> "prev"
      [] bestHdr = "H2" -> "B0"
      [] bestHdr = "H5" -> "H4"
      [] OTHER         -> "other"

LinkInit ==
    /\ Init
    /\ lastGh = "none"
    /\ lastGh2 = "none"

NoGh ==
    /\ lastGh' = "none"
    /\ lastGh2' = "none"

DoP1HdrI1 == P1HdrI1 /\ NoGh
DoP1HdrI1I2 == P1HdrI1I2 /\ NoGh
DoP2HdrI1I2 == P2HdrI1I2 /\ NoGh
DoSendP1 == SendP1 /\ NoGh
DoSendP2 == SendP2 /\ NoGh
DoP1BlkI1 == P1BlkI1 /\ NoGh
DoP2BlkI1 == P2BlkI1 /\ NoGh
DoP2BlkI2 == P2BlkI2 /\ NoGh
DoP1HdrG1 == P1HdrG1 /\ NoGh
DoConnectG1 == ConnectG1 /\ NoGh
DoTickStale == TickStale /\ NoGh
DoDlTimeout == DlTimeout /\ NoGh
DoVsPeerStall == VsPeerStall /\ NoGh

DoStartSyncP1 ==
    /\ StartSyncP1
    /\ lastGh' = GhStart
    /\ lastGh2' = "none"

DoTrySyncP2 ==
    /\ TrySyncP2
    /\ lastGh' = "none"
    /\ lastGh2' = IF p2SyncStarted' THEN GhStart ELSE "none"

DoP1Presync1 ==
    /\ P1Presync1
    /\ lastGh' = "H3"
    /\ lastGh2' = "none"

DoP1Presync2 ==
    /\ P1Presync2
    /\ lastGh' = "B0"
    /\ lastGh2' = "none"

DoP1Redown1 ==
    /\ P1Redown1
    /\ lastGh' = "H3"
    /\ lastGh2' = "none"

DoP1Redown2 ==
    /\ P1Redown2
    /\ lastGh' = "H5"
    /\ lastGh2' = "none"

DoP1LowWorkShort == P1LowWorkShort /\ NoGh

DoP1RogueReply ==
    /\ P1RogueReply
    /\ lastGh' = "H2"
    /\ lastGh2' = "none"

DoTick20m ==
    /\ Tick20m
    /\ lastGh' = IF p1Probed' /\ ~p1Probed THEN (IF tip = "G1" THEN "B0" ELSE "prev") ELSE "none"
    /\ lastGh2' = IF p2Probed' /\ ~p2Probed THEN "prev" ELSE "none"

DoTick2m ==
    /\ Tick2m
    /\ lastGh' = "none"
    /\ lastGh2' = IF p2SyncStarted' /\ ~p2SyncStarted THEN GhStart ELSE "none"

DoTickHsyncTimeout ==
    /\ TickHsyncTimeout
    /\ lastGh' = "none"
    /\ lastGh2' = IF p2SyncStarted' /\ ~p2SyncStarted THEN GhStart ELSE "none"

DoVsDispatchStart == VsDispatchStart /\ NoGh
DoVsDispatchFinish == VsDispatchFinish /\ NoGh

LinkNext ==
    \/ DoP1HdrI1
    \/ DoP1HdrI1I2
    \/ DoP2HdrI1I2
    \/ DoSendP1
    \/ DoSendP2
    \/ DoP1BlkI1
    \/ DoP2BlkI1
    \/ DoP2BlkI2
    \/ DoP1HdrG1
    \/ DoConnectG1
    \/ DoTickStale
    \/ DoDlTimeout
    \/ DoVsPeerStall
    \/ DoStartSyncP1
    \/ DoTrySyncP2
    \/ DoP1Presync1
    \/ DoP1Presync2
    \/ DoP1Redown1
    \/ DoP1Redown2
    \/ DoP1LowWorkShort
    \/ DoP1RogueReply
    \/ DoTick20m
    \/ DoTick2m
    \/ DoTickHsyncTimeout
    \/ DoVsDispatchStart
    \/ DoVsDispatchFinish

LinkSpec == LinkInit /\ [][LinkNext]_linkVars

LinkTypeOK ==
    /\ TypeOK
    /\ lastGh \in {"none", "prev", "B0", "H2", "H3", "H5"}
    /\ lastGh2 \in {"none", "prev", "B0", "H4", "other"}

====
