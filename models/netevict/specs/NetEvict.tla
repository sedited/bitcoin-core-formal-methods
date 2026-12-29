---- MODULE NetEvict ----
EXTENDS Naturals, Sequences, FiniteSets, TLC, Util

CONSTANTS
    Slot4Perm,
    EnableIn,
    OutMode,
    EnableTxCap,
    BanMode,
    Mut

VARIABLES
    inState,
    inPref,
    inOrder,
    in3TxRelay,
    banned,
    disc,
    outState,
    outKind,
    reconnKind,
    outGrant,
    amTable,
    amAttempts,
    lastDropSlot,
    lastEvictSlot,
    lastAmRefresh

vars == <<
    inState, inPref, inOrder, in3TxRelay, banned, disc,
    outState, outKind, reconnKind, outGrant, amTable, amAttempts,
    lastDropSlot, lastEvictSlot, lastAmRefresh
>>

InSlots == 1..4
BanIps == 1..3
MaxIn == 3
InStates == {"OFF", "LIVE", "ZOMBIE"}
OutStates == {"OFF", "V2_WAIT", "V2_SENT", "V1_OPEN", "CONNECTED", "ZOMBIE_RAW", "ZOMBIE_V2SENT", "ZOMBIE_CONN"}
OutKinds == {"NONE", "FULL", "BLOCK", "MANUAL"}
Grants == {"NONE", "OUTBOUND", "MANUAL"}
AmTables == {"NEW", "TRIED"}

EnableOut == OutMode # "NONE"

SlotHasNoBan(s) ==
    CASE s = 1 -> FALSE
      [] s = 2 -> Mut = "download_implies_noban"
      [] s = 3 -> TRUE
      [] s = 4 -> (Slot4Perm = "NOBAN" \/ (Slot4Perm = "ONION" /\ Mut = "onion_gets_whitelist"))

IsBannedSlot(s) ==
    IF s \in BanIps THEN banned[s] ELSE FALSE

IsDiscouragedSlot(s) == disc[s]

LiveInCount == Cardinality({s \in InSlots : inState[s] = "LIVE"})

InCountForAccept ==
    IF Mut = "skip_disconnecting_inbound" THEN LiveInCount ELSE Len(inOrder)

OrderPos(s) == CHOOSE i \in 1..Len(inOrder) : inOrder[i] = s

EffPreferEvict(s) ==
    IF Mut = "live_discouraged_evict" THEN (inPref[s] \/ IsDiscouragedSlot(s)) ELSE inPref[s]

InbLiveMap == [s \in InSlots |-> inState[s] = "LIVE"]
InbNoBanMap == [s \in InSlots |-> SlotHasNoBan(s)]
InbPrefMap == [s \in InSlots |-> EffPreferEvict(s)]
InbPosMap == [s \in InSlots |-> IF \E i \in 1..Len(inOrder) : inOrder[i] = s THEN OrderPos(s) ELSE 0]

InbPeerIds == {"s1", "s2", "s3", "s4"}
InbSlotId(s) ==
    CASE s = 1 -> "s1"
      [] s = 2 -> "s2"
      [] s = 3 -> "s3"
      [] OTHER -> "s4"

Inb == INSTANCE Inbound_If WITH
    Peers <- InbPeerIds,
    MaxIn <- MaxIn,
    absPhase <- IF lastEvictSlot # 0 THEN "done" ELSE "idle",
    absEligible <- {InbSlotId(s) : s \in {k \in InSlots : (inState[k] = "LIVE" \/ k = lastEvictSlot) /\ ~SlotHasNoBan(k)}},
    absRemaining <- IF lastEvictSlot # 0 THEN {InbSlotId(lastEvictSlot)} ELSE {},
    absVictim <- IF lastEvictSlot # 0 THEN InbSlotId(lastEvictSlot) ELSE "none",
    absCount <- LiveInCount

BM == INSTANCE BanMan_If WITH
    Addrs <- InSlots,
    Subnets <- BanIps,
    absBanned <- {i \in BanIps : banned[i]},
    absDiscouraged <- {s \in InSlots : disc[s]}

OutPhase(st) ==
    CASE st = "CONNECTED" -> "conn"
      [] st \in {"V2_WAIT", "V2_SENT", "V1_OPEN"} -> "ver"
      [] st \in {"ZOMBIE_RAW", "ZOMBIE_V2SENT", "ZOMBIE_CONN"} -> "disc"
      [] OTHER -> "init"

HS == INSTANCE Handshake_If WITH
    Endpoints <- {"OUT"},
    absPhase <- [e \in {"OUT"} |-> OutPhase(outState)],
    absWtx <- [e \in {"OUT"} |-> FALSE],
    absA2 <- [e \in {"OUT"} |-> FALSE],
    absRc <- [e \in {"OUT"} |-> "none"]

OutSt(st) ==
    CASE st = "OFF" -> "new"
      [] st \in {"V2_WAIT", "V2_SENT", "V1_OPEN", "CONNECTED"} -> "conn"
      [] OTHER -> "marked"

SelectVictim ==
    LET cand == Inb!EligibleCandidates(InSlots, InbLiveMap, InbNoBanMap)
    IN IF cand = {} THEN 0
       ELSE IF Cardinality(cand) = 1 THEN CHOOSE s \in cand : TRUE
       ELSE LET rem == cand \ {Inb!OldestByPos(cand, InbPosMap)}
                pool == Inb!PreferEvictPool(rem, InbPrefMap, TRUE)
            IN Inb!YoungestByPos(pool, InbPosMap)

RemoveZombies(seq) ==
    SelectSeq(seq, LAMBDA s : inState[s] # "ZOMBIE")

Init ==
    /\ inState = [s \in InSlots |-> "OFF"]
    /\ inPref = [s \in InSlots |-> FALSE]
    /\ inOrder = <<>>
    /\ in3TxRelay = FALSE
    /\ banned = [i \in BanIps |-> FALSE]
    /\ disc = [s \in InSlots |-> FALSE]
    /\ outState = "OFF"
    /\ outKind = "NONE"
    /\ reconnKind = "NONE"
    /\ outGrant = "NONE"
    /\ amTable = "NEW"
    /\ amAttempts = 0
    /\ lastDropSlot = 0
    /\ lastEvictSlot = 0
    /\ lastAmRefresh = FALSE

AcceptSlot(s) ==
    /\ EnableIn
    /\ inState[s] = "OFF"
    /\ lastAmRefresh' = FALSE
    /\ IF ~SlotHasNoBan(s) /\ IsBannedSlot(s) THEN
           /\ lastDropSlot' = s
           /\ lastEvictSlot' = 0
           /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                          outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE IF ~SlotHasNoBan(s) /\ InCountForAccept + 1 >= MaxIn /\ IsDiscouragedSlot(s) THEN
           /\ lastDropSlot' = s
           /\ lastEvictSlot' = 0
           /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                          outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE IF InCountForAccept >= MaxIn THEN
           LET v == SelectVictim
           IN IF v = 0 THEN
                  /\ lastDropSlot' = s
                  /\ lastEvictSlot' = 0
                  /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                                 outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
              ELSE
                  /\ inState' = [inState EXCEPT ![v] = "ZOMBIE", ![s] = "LIVE"]
                  /\ inPref' = [inPref EXCEPT ![s] = IsDiscouragedSlot(s)]
                  /\ inOrder' = Append(inOrder, s)
                  /\ lastDropSlot' = 0
                  /\ lastEvictSlot' = v
                  /\ UNCHANGED <<in3TxRelay, banned, disc,
                                 outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE
           /\ inState' = [inState EXCEPT ![s] = "LIVE"]
           /\ inPref' = [inPref EXCEPT ![s] = IsDiscouragedSlot(s)]
           /\ inOrder' = Append(inOrder, s)
           /\ lastDropSlot' = 0
           /\ lastEvictSlot' = 0
           /\ UNCHANGED <<in3TxRelay, banned, disc,
                          outState, outKind, reconnKind, outGrant, amTable, amAttempts>>

AcceptIn1 == /\ EnableIn /\ inState[1] = "OFF" /\ AcceptSlot(1)
AcceptIn2 == /\ EnableIn /\ inState[2] = "OFF" /\ AcceptSlot(2)
AcceptIn3 == /\ EnableIn /\ inState[3] = "OFF" /\ AcceptSlot(3)
AcceptIn4 == /\ EnableIn /\ inState[4] = "OFF" /\ AcceptSlot(4)

MisbehaveSlot(s) ==
    /\ EnableIn
    /\ inState[s] = "LIVE"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ IF SlotHasNoBan(s) THEN
           UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                       outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE IF s = 4 /\ Slot4Perm = "ONION" THEN
           /\ inState' = [inState EXCEPT ![s] = "ZOMBIE"]
           /\ UNCHANGED <<inPref, inOrder, in3TxRelay, banned, disc,
                          outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE
           /\ inState' = [inState EXCEPT ![s] = "ZOMBIE"]
           /\ disc' = [disc EXCEPT ![s] = TRUE]
           /\ UNCHANGED <<inPref, inOrder, in3TxRelay, banned,
                          outState, outKind, reconnKind, outGrant, amTable, amAttempts>>

MisbehaveIn1 == /\ EnableIn /\ inState[1] = "LIVE" /\ MisbehaveSlot(1)
MisbehaveIn2 == /\ EnableIn /\ inState[2] = "LIVE" /\ MisbehaveSlot(2)
MisbehaveIn3 == /\ EnableIn /\ inState[3] = "LIVE" /\ MisbehaveSlot(3)
MisbehaveIn4 == /\ EnableIn /\ Slot4Perm = "ONION" /\ inState[4] = "LIVE" /\ MisbehaveSlot(4)

In3SendVersionTxRelay ==
    /\ EnableIn
    /\ EnableTxCap
    /\ inState[3] = "LIVE"
    /\ ~in3TxRelay
    /\ in3TxRelay' = TRUE
    /\ inState' = IF Mut = "noban_exempt_tx_relay_cap" THEN inState ELSE [inState EXCEPT ![3] = "ZOMBIE"]
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inPref, inOrder, banned, disc,
                   outState, outKind, reconnKind, outGrant, amTable, amAttempts>>

SetBan1 ==
    /\ BanMode \in {"IP1", "ALL"}
    /\ ~banned[1]
    /\ banned' = [banned EXCEPT ![1] = TRUE]
    /\ inState' = IF inState[1] = "LIVE" THEN [inState EXCEPT ![1] = "ZOMBIE"] ELSE inState
    /\ outState' =
           CASE outState = "V2_WAIT" -> "ZOMBIE_RAW"
             [] outState = "V1_OPEN" -> "ZOMBIE_RAW"
             [] outState = "V2_SENT" -> "ZOMBIE_V2SENT"
             [] outState = "CONNECTED" -> "ZOMBIE_CONN"
             [] OTHER -> outState
    /\ reconnKind' = IF Mut = "no_reconn_when_banned" THEN "NONE" ELSE reconnKind
    /\ outGrant' = IF Mut = "no_reconn_when_banned" /\ outState = "OFF" THEN "NONE" ELSE outGrant
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inPref, inOrder, in3TxRelay, disc,
                   outKind, amTable, amAttempts>>

Ban2 ==
    /\ EnableIn
    /\ BanMode = "ALL"
    /\ ~banned[2]
    /\ banned' = [banned EXCEPT ![2] = TRUE]
    /\ inState' = IF inState[2] = "LIVE" THEN [inState EXCEPT ![2] = "ZOMBIE"] ELSE inState
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inPref, inOrder, in3TxRelay, disc,
                   outState, outKind, reconnKind, outGrant, amTable, amAttempts>>

Ban3 ==
    /\ EnableIn
    /\ BanMode = "ALL"
    /\ ~banned[3]
    /\ banned' = [banned EXCEPT ![3] = TRUE]
    /\ inState' = IF inState[3] = "LIVE" THEN [inState EXCEPT ![3] = "ZOMBIE"] ELSE inState
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inPref, inOrder, in3TxRelay, disc,
                   outState, outKind, reconnKind, outGrant, amTable, amAttempts>>

ClearBanned ==
    /\ \E i \in BanIps : banned[i]
    /\ banned' = [i \in BanIps |-> FALSE]
    /\ disc' = [s \in InSlots |-> BM!ClearKeepsDisc(disc[s], Mut = "clear_clears_disc")]
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay,
                   outState, outKind, reconnKind, outGrant, amTable, amAttempts>>

OpenOutFullV2 ==
    /\ OutMode \in {"FULL", "ALL"}
    /\ outState = "OFF"
    /\ reconnKind = "NONE"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ IF BM!IsBlocked(banned[1], disc[1]) \/ inState[1] # "OFF" THEN
           UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                       outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE
           /\ outState' = "V2_WAIT"
           /\ outKind' = "FULL"
           /\ outGrant' = "OUTBOUND"
           /\ amAttempts' = IF amAttempts = 0 THEN 1 ELSE amAttempts
           /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                          reconnKind, amTable>>

OpenOutBlockV1 ==
    /\ OutMode \in {"BLOCK", "ALL"}
    /\ outState = "OFF"
    /\ reconnKind = "NONE"
    /\ ~BM!IsBlocked(banned[1], disc[1])
    /\ inState[1] = "OFF"
    /\ outState' = "V1_OPEN"
    /\ outKind' = "BLOCK"
    /\ outGrant' = "OUTBOUND"
    /\ amAttempts' = IF amAttempts = 0 THEN 1 ELSE amAttempts
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                   reconnKind, amTable>>

OpenOutManualV2 ==
    /\ OutMode \in {"MANUAL", "ALL"}
    /\ outState = "OFF"
    /\ reconnKind = "NONE"
    /\ outState' = "V2_WAIT"
    /\ outKind' = "MANUAL"
    /\ outGrant' = "MANUAL"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                   reconnKind, amTable, amAttempts>>

SendV2Handshake ==
    /\ EnableOut
    /\ outState = "V2_WAIT"
    /\ outState' = "V2_SENT"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                   outKind, reconnKind, outGrant, amTable, amAttempts>>

RemoteEofOut ==
    /\ EnableOut
    /\ HS!CanAcceptNeg(OutPhase(outState))
    /\ outState' = IF outState = "V2_SENT" THEN "ZOMBIE_V2SENT" ELSE "ZOMBIE_RAW"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                   outKind, reconnKind, outGrant, amTable, amAttempts>>

OutHandshake ==
    /\ EnableOut
    /\ outState = "V1_OPEN"
    /\ outState' = "CONNECTED"
    /\ amTable' = "TRIED"
    /\ amAttempts' = 0
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                   outKind, reconnKind, outGrant>>

MisbehaveOut ==
    /\ EnableOut
    /\ HS!IsHandshaked(OutPhase(outState))
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ IF outKind = "MANUAL" THEN
           UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                       outState, outKind, reconnKind, outGrant, amTable, amAttempts>>
       ELSE
           /\ outState' = "ZOMBIE_CONN"
           /\ disc' = [disc EXCEPT ![1] = TRUE]
           /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned,
                          outKind, reconnKind, outGrant, amTable, amAttempts>>

CleanDiscOut ==
    /\ EnableOut
    /\ HS!IsHandshaked(OutPhase(outState))
    /\ outState' = "ZOMBIE_CONN"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                   outKind, reconnKind, outGrant, amTable, amAttempts>>

DisconnectNodes ==
    /\ Mut # "stall_reap"
    /\ ((\E s \in InSlots : inState[s] = "ZOMBIE")
        \/ OutSt(outState) = "marked")
    /\ inState' = [s \in InSlots |-> IF inState[s] = "ZOMBIE" THEN "OFF" ELSE inState[s]]
    /\ inPref' = [s \in InSlots |-> IF inState[s] = "ZOMBIE" THEN FALSE ELSE inPref[s]]
    /\ inOrder' = RemoveZombies(inOrder)
    /\ in3TxRelay' = IF inState[3] = "ZOMBIE" THEN FALSE ELSE in3TxRelay
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ IF outState = "ZOMBIE_V2SENT" THEN
           LET q == IF Mut = "no_reconn_when_banned" THEN ~banned[1] ELSE TRUE
           IN /\ outState' = "OFF"
              /\ outKind' = "NONE"
              /\ reconnKind' = IF q THEN outKind ELSE reconnKind
              /\ outGrant' = IF q THEN outGrant ELSE "NONE"
              /\ lastAmRefresh' = FALSE
       ELSE IF outState = "ZOMBIE_CONN" THEN
           LET doConn ==
                   IF Mut = "skip_connected_on_discouraged" THEN
                       (outKind \in {"FULL", "MANUAL"} /\ ~disc[1])
                   ELSE IF Mut = "block_relay_calls_connected" THEN
                       outKind \in {"FULL", "MANUAL", "BLOCK"}
                   ELSE
                       outKind \in {"FULL", "MANUAL"}
           IN /\ outState' = "OFF"
              /\ outKind' = "NONE"
              /\ reconnKind' = reconnKind
              /\ outGrant' = "NONE"
              /\ lastAmRefresh' = doConn
       ELSE IF outState = "ZOMBIE_RAW" THEN
           /\ outState' = "OFF"
           /\ outKind' = "NONE"
           /\ reconnKind' = reconnKind
           /\ outGrant' = "NONE"
           /\ lastAmRefresh' = FALSE
       ELSE
           /\ UNCHANGED <<outState, outKind, reconnKind, outGrant>>
           /\ lastAmRefresh' = FALSE
    /\ UNCHANGED <<banned, disc, amTable, amAttempts>>

PerformReconnections ==
    /\ EnableOut
    /\ Mut # "stall_reconn"
    /\ reconnKind # "NONE"
    /\ reconnKind' = "NONE"
    /\ lastDropSlot' = 0
    /\ lastEvictSlot' = 0
    /\ lastAmRefresh' = FALSE
    /\ LET canOpen ==
               IF reconnKind = "MANUAL" THEN outState = "OFF"
               ELSE (~BM!IsBlocked(banned[1], disc[1]) /\ inState[1] = "OFF" /\ outState = "OFF")
       IN IF canOpen THEN
              /\ outState' = "V1_OPEN"
              /\ outKind' = reconnKind
              /\ amAttempts' = IF Mut = "v2_fallback_counts_attempt"
                               THEN Min(amAttempts + 1, 2)
                               ELSE amAttempts
              /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                             outGrant, amTable>>
          ELSE
              /\ outGrant' = "NONE"
              /\ UNCHANGED <<inState, inPref, inOrder, in3TxRelay, banned, disc,
                             outState, outKind, amTable, amAttempts>>

Next ==
    \/ AcceptIn1
    \/ AcceptIn2
    \/ AcceptIn3
    \/ AcceptIn4
    \/ MisbehaveIn1
    \/ MisbehaveIn2
    \/ MisbehaveIn3
    \/ MisbehaveIn4
    \/ In3SendVersionTxRelay
    \/ SetBan1
    \/ Ban2
    \/ Ban3
    \/ ClearBanned
    \/ OpenOutFullV2
    \/ OpenOutBlockV1
    \/ OpenOutManualV2
    \/ SendV2Handshake
    \/ RemoteEofOut
    \/ OutHandshake
    \/ MisbehaveOut
    \/ CleanDiscOut
    \/ DisconnectNodes
    \/ PerformReconnections

Spec == Init /\ [][Next]_vars

LiveSpec ==
    Spec
    /\ WF_vars(DisconnectNodes)
    /\ WF_vars(PerformReconnections)

TypeOK ==
    /\ inState \in [InSlots -> InStates]
    /\ inPref \in [InSlots -> BOOLEAN]
    /\ Len(inOrder) <= 4
    /\ \A i \in 1..Len(inOrder) : inOrder[i] \in InSlots
    /\ \A i, j \in 1..Len(inOrder) : i # j => inOrder[i] # inOrder[j]
    /\ \A s \in InSlots : (inState[s] # "OFF") <=> (\E i \in 1..Len(inOrder) : inOrder[i] = s)
    /\ in3TxRelay \in BOOLEAN
    /\ banned \in [BanIps -> BOOLEAN]
    /\ disc \in [InSlots -> BOOLEAN]
    /\ outState \in OutStates
    /\ outKind \in OutKinds
    /\ reconnKind \in OutKinds
    /\ outGrant \in Grants
    /\ amTable \in AmTables
    /\ amAttempts \in 0..2
    /\ lastDropSlot \in 0..4
    /\ lastEvictSlot \in 0..4
    /\ lastAmRefresh \in BOOLEAN

ComponentInvs ==
    /\ Inb!AbsTypeOK
    /\ Inb!AbsVictimEligible
    /\ BM!AbsTypeOK

LiveInboundBounded ==
    LiveInCount <= MaxIn

NoBanNeverEvicted ==
    lastEvictSlot # 0 => ~SlotHasNoBan(lastEvictSlot)

NoBanNeverDiscouraged ==
    ~disc[3]

DownloadNotNoBan ==
    ~(inState[2] = "LIVE" /\ banned[2])

OnionNeverDiscouraged ==
    Slot4Perm = "ONION" => ~disc[4]

OnionNoAddressWhitelist ==
    (Slot4Perm = "ONION" /\ inState[4] = "LIVE") => ~SlotHasNoBan(4)

GrantConservation ==
    /\ (outState = "OFF" /\ reconnKind = "NONE") <=> (outGrant = "NONE")
    /\ (outKind = "MANUAL" \/ reconnKind = "MANUAL") => outGrant = "MANUAL"
    /\ (outKind \in {"FULL", "BLOCK"} \/ reconnKind \in {"FULL", "BLOCK"}) => outGrant = "OUTBOUND"

NoV2FallbackDoubleAttempt ==
    amAttempts <= 1

NoAddrManRefreshOnBlockRelay ==
    (OutMode = "BLOCK") => ~lastAmRefresh

ClearPreservesDiscouraged ==
    \A s \in InSlots : (inPref[s] => disc[s])

NoPhantomFullDrop ==
    lastDropSlot # 0 =>
        \/ (~SlotHasNoBan(lastDropSlot) /\ IsBannedSlot(lastDropSlot))
        \/ (~SlotHasNoBan(lastDropSlot) /\ IsDiscouragedSlot(lastDropSlot) /\ LiveInCount + 1 >= MaxIn)
        \/ LiveInCount >= MaxIn

NoDoubleEvictOnZombie ==
    lastEvictSlot # 0 => LiveInCount = MaxIn

EvictDiscouragedSiblingFirst ==
    (lastEvictSlot # 0 /\ ~IsDiscouragedSlot(lastEvictSlot)) =>
        ~(\E s \in InSlots :
            /\ inState[s] = "LIVE"
            /\ ~SlotHasNoBan(s)
            /\ IsDiscouragedSlot(s)
            /\ \E old \in InSlots :
                /\ inState[old] = "LIVE"
                /\ ~SlotHasNoBan(old)
                /\ OrderPos(old) < OrderPos(s))

NoAddrManRefreshOnDiscouraged ==
    lastAmRefresh => ~disc[1]

NoReconnQueuedForBanned ==
    banned[1] => reconnKind = "NONE"

NoBannedOutboundOpen ==
    (outKind # "MANUAL" /\ OutSt(outState) = "conn") => ~banned[1]

NoBanNeverDisconnected ==
    inState[3] # "ZOMBIE"

WReachedDiscouragedEvict ==
    ~(lastEvictSlot = 1 /\ disc[1])

WReachedStaleSiblingSpared ==
    ~(lastEvictSlot = 2 /\ inState[1] = "LIVE" /\ disc[1])

WReachedV2FallbackHandshake ==
    ~(outState = "CONNECTED" /\ amTable = "TRIED" /\ amAttempts = 0)

WReachedBlockRelayNoRefresh ==
    ~(outState = "OFF" /\ amTable = "TRIED" /\ ~lastAmRefresh /\ ~disc[1])

WReachedManualBannedOpen ==
    ~(outKind = "MANUAL" /\ OutSt(outState) = "conn" /\ banned[1])

WReachedOnionMisbehave ==
    ~(Slot4Perm = "ONION" /\ inState[4] = "ZOMBIE" /\ ~disc[4])

ZombiesReaped ==
    (\E s \in InSlots : inState[s] = "ZOMBIE") ~> (\A s \in InSlots : inState[s] # "ZOMBIE")

OutZombiesReaped ==
    (OutSt(outState) = "marked") ~> (OutSt(outState) # "marked")

ReconnDrains ==
    (reconnKind # "NONE") ~> (reconnKind = "NONE")

====
