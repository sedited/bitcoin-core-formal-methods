---- MODULE AddrManConn ----
EXTENDS Naturals, Sequences, FiniteSets, TLC

CONSTANTS
    EnableRelay,
    EnableRelayPush,
    EnableFeeler,
    EnableAnchor,
    EnableFetchAdd,
    FetchByName,
    NameLookup,
    NameProxy,
    Mut

VARIABLES
    bannedA1,
    discA1,
    netActive,
    cacheState,
    in1Relay,
    in2Relay,
    in3Relay,
    in1RateLtd,
    in3RateState,
    in1SentA3,
    a3InAddrman,
    in2A3State,
    in3A1Relay,
    triedOwner,
    a2Svc,
    a1TryState,
    a1GoodFresh,
    collAge,
    inA1Conn,
    alreadyConnA1,
    blkState,
    blkAddrRelay,
    curAnchorsHasA1,
    savedAnchorA1,
    fetchQueued,
    fetchState,
    addNodeMode,
    addNodeContained,
    lastWiredBy,
    lastFault

vars == <<
    bannedA1, discA1, netActive, cacheState,
    in1Relay, in2Relay, in3Relay, in1RateLtd, in3RateState,
    in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
    triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
    inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
    curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
    addNodeMode, addNodeContained,
    lastWiredBy, lastFault
>>

CacheStates == {"EMPTY", "HAS_A1", "NO_A1"}
In1States == {"IDLE", "QUEUED_A1", "QUEUED_EMPTY", "DONE"}
SimpleRelayStates == {"IDLE", "DONE"}
In3RateStates == {"NONE", "OK", "LIMITED"}
In2A3States == {"NONE", "QUEUED", "SENT"}
In3A1States == {"IDLE", "BLOCKED", "ACCEPTED"}
Owners == {"A1", "A2"}
SvcStates == {"FULL", "NONE"}
TryStates == {"UNTESTED", "ATTEMPTED_LT60", "ATTEMPTED_GT60"}
CollAges == {"NONE", "LT60", "GT60", "GT40M"}
InA1States == {"OFF", "UNAUTH_IN", "ZOMBIE_IN"}
BlkStates == {"OFF", "UNHANDSHAKED", "HANDSHAKED", "ZOMBIE_UNH", "ZOMBIE_CONN"}
FetchStates == {"OFF", "LIVE", "ZOMBIE"}
AddNodeModes == {"NONE", "CANON", "NONCANON"}
WiredByStates == {"NONE", "IN1", "IN2", "IN3"}
FaultStates == {"NONE", "PROBE_NO_ATTEMPT", "OUTFULL_ZERO_SVC", "CLEAR_LOST_DISC", "RELAY_DROPPED_ADD", "RELAYED_BANNED_ADDR"}

BM == INSTANCE BanMan_If WITH
    Addrs <- {"A1"},
    Subnets <- {"A1"},
    absBanned <- IF bannedA1 THEN {"A1"} ELSE {},
    absDiscouraged <- IF discA1 THEN {"A1"} ELSE {}

A1BlockedBan == BM!IsBlocked(bannedA1, discA1)

AM == INSTANCE AddrMan_If WITH
    Addrs <- {"A1", "A2", "A3"},
    MaxColl <- 1,
    Retries <- 3,
    absNew <- (IF triedOwner = "A1" THEN {"A2"} ELSE {"A1"}) \cup (IF a3InAddrman THEN {"A3"} ELSE {}),
    absTried <- {triedOwner},
    absCollisions <- IF collAge = "NONE" THEN {} ELSE {"A2"},
    absDeadColl <- 0

RelayEps == {"IN1", "IN2", "IN3", "BLK"}

RelayEnMap ==
    [e \in RelayEps |->
        CASE e = "IN1" -> (in1Relay # "IDLE" \/ in1RateLtd \/ in1SentA3)
          [] e = "IN2" -> (in2Relay # "IDLE")
          [] e = "IN3" -> (in3Relay # "IDLE" \/ in3RateState # "NONE" \/ in3A1Relay # "IDLE")
          [] OTHER -> blkAddrRelay]

RelayGarMap ==
    [e \in RelayEps |->
        CASE e = "IN1" -> (in1Relay # "IDLE")
          [] e = "IN2" -> (in2Relay # "IDLE")
          [] e = "IN3" -> (in3Relay # "IDLE")
          [] OTHER -> FALSE]

RelayTokMap ==
    [e \in RelayEps |->
        CASE e = "IN1" -> (IF in1RateLtd \/ in1SentA3 THEN 0 ELSE 1)
          [] OTHER -> 1]

RelayQMap ==
    [e \in RelayEps |->
        CASE e = "IN1" -> (IF in1Relay = "QUEUED_A1" THEN {"A1"} ELSE {})
          [] e = "IN2" -> (IF in2A3State = "QUEUED" THEN {"A3"} ELSE {})
          [] OTHER -> {}]

AR == INSTANCE AddrRelay_If WITH
    Nodes <- {"N"},
    Endpoints <- RelayEps,
    Addrs <- {"A1", "A2", "A3"},
    V2Only <- {},
    K <- 1000,
    InitAddrman <- [n \in {"N"} |-> {"A1", "A2"}],
    absAddrman <- [n \in {"N"} |-> {"A1", "A2"} \cup (IF a3InAddrman THEN {"A3"} ELSE {})],
    absRelay <- RelayEnMap,
    absGar <- RelayGarMap,
    absTok <- RelayTokMap,
    absQ <- RelayQMap

OutPeers == {"BLK", "FCH"}
OutProtMap == [p \in OutPeers |-> FALSE]

BlkOutSt(blk) ==
    CASE blk = "OFF" -> "new"
      [] blk \in {"UNHANDSHAKED", "HANDSHAKED"} -> "conn"
      [] OTHER -> "marked"

FchOutSt(fch) ==
    CASE fch = "OFF" -> "new"
      [] fch = "LIVE" -> "conn"
      [] OTHER -> "marked"

OutStMapOf(blk, fch) ==
    [p \in OutPeers |-> IF p = "BLK" THEN BlkOutSt(blk) ELSE FchOutSt(fch)]

OutStMap == OutStMapOf(blkState, fetchState)

OutCauseMap ==
    [p \in OutPeers |-> IF OutStMap[p] = "marked" THEN "other" ELSE "none"]

OB == INSTANCE Outbound_If WITH
    Peers <- OutPeers,
    MaxFull <- 0,
    MaxBlock <- 2,
    MaxProtect <- 0,
    absSt <- OutStMap,
    absProt <- OutProtMap,
    absNProt <- 0,
    absTryNew <- FALSE,
    absCause <- OutCauseMap

EffAlreadyConn(inA1, blk, fch) ==
    IF Mut = "already_conn_outbound_only"
    THEN LET liveOut == OB!EvictableSet(OutStMapOf(blk, fch), OutProtMap)
         IN liveOut # {}
    ELSE (inA1 # "OFF" \/ blk # "OFF" \/ fch # "OFF")

BlkPhase(blk) ==
    IF blk = "HANDSHAKED" THEN "conn"
    ELSE IF blk = "UNHANDSHAKED" THEN "ver"
    ELSE IF blk \in {"ZOMBIE_UNH", "ZOMBIE_CONN"} THEN "disc"
    ELSE "init"

HS == INSTANCE Handshake_If WITH
    Endpoints <- {"BLK"},
    absPhase <- [e \in {"BLK"} |-> BlkPhase(blkState)],
    absWtx <- [e \in {"BLK"} |-> FALSE],
    absA2 <- [e \in {"BLK"} |-> FALSE],
    absRc <- [e \in {"BLK"} |-> "none"]

EffCurAnchor(blk, ban, dsc) ==
    IF Mut = "anchors_only_healthy"
    THEN (HS!IsHandshaked(BlkPhase(blk)) /\ ~BM!IsBlocked(ban, dsc))
    ELSE IF Mut = "anchors_only_handshaked"
    THEN (blk \in {"HANDSHAKED", "ZOMBIE_CONN"})
    ELSE IF Mut = "anchors_filter_ban_zombie"
    THEN (BlkOutSt(blk) = "conn" /\ ~BM!IsBlocked(ban, dsc))
    ELSE (blk # "OFF")

EffSavedAnchorOnBan(saved, ban, dsc) ==
    IF Mut \in {"anchors_only_healthy", "anchors_filter_ban_zombie"} /\ BM!IsBlocked(ban, dsc)
    THEN FALSE
    ELSE saved

Init ==
    /\ bannedA1 = FALSE
    /\ discA1 = FALSE
    /\ netActive = TRUE
    /\ cacheState = "EMPTY"
    /\ in1Relay = "IDLE"
    /\ in2Relay = "IDLE"
    /\ in3Relay = "IDLE"
    /\ in1RateLtd = FALSE
    /\ in3RateState = "NONE"
    /\ in1SentA3 = FALSE
    /\ a3InAddrman = FALSE
    /\ in2A3State = "NONE"
    /\ in3A1Relay = "IDLE"
    /\ triedOwner = "A1"
    /\ a2Svc = "FULL"
    /\ a1TryState = "UNTESTED"
    /\ a1GoodFresh = FALSE
    /\ collAge = "NONE"
    /\ inA1Conn = "OFF"
    /\ alreadyConnA1 = FALSE
    /\ blkState = "OFF"
    /\ blkAddrRelay = FALSE
    /\ curAnchorsHasA1 = FALSE
    /\ savedAnchorA1 = FALSE
    /\ fetchQueued = FALSE
    /\ fetchState = "OFF"
    /\ addNodeMode = "NONE"
    /\ addNodeContained = FALSE
    /\ lastWiredBy = "NONE"
    /\ lastFault = "NONE"

SetBanA1 ==
    /\ ~bannedA1
    /\ LET nIn == IF inA1Conn = "UNAUTH_IN" THEN "ZOMBIE_IN" ELSE inA1Conn
           nBlk == CASE blkState = "UNHANDSHAKED" -> "ZOMBIE_UNH"
                     [] blkState = "HANDSHAKED" -> "ZOMBIE_CONN"
                     [] OTHER -> blkState
           nFch == IF fetchState = "LIVE" THEN "ZOMBIE" ELSE fetchState
       IN /\ bannedA1' = TRUE
          /\ inA1Conn' = nIn
          /\ blkState' = nBlk
          /\ fetchState' = nFch
          /\ alreadyConnA1' = EffAlreadyConn(nIn, nBlk, nFch)
          /\ curAnchorsHasA1' = EffCurAnchor(nBlk, TRUE, discA1)
          /\ savedAnchorA1' = EffSavedAnchorOnBan(savedAnchorA1, TRUE, discA1)
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = "NONE"
          /\ UNCHANGED <<discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh,
                         collAge, blkAddrRelay, fetchQueued, addNodeMode, addNodeContained>>

DiscourageA1 ==
    /\ ~discA1
    /\ discA1' = TRUE
    /\ curAnchorsHasA1' = EffCurAnchor(blkState, bannedA1, TRUE)
    /\ savedAnchorA1' = EffSavedAnchorOnBan(savedAnchorA1, bannedA1, TRUE)
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh,
                   collAge, inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   fetchQueued, fetchState, addNodeMode, addNodeContained>>

ClearBanned ==
    /\ bannedA1
    /\ LET nDisc == BM!ClearKeepsDisc(discA1, Mut = "clear_clears_disc")
       IN /\ bannedA1' = FALSE
          /\ discA1' = nDisc
          /\ curAnchorsHasA1' = EffCurAnchor(blkState, FALSE, nDisc)
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = IF discA1 /\ ~nDisc THEN "CLEAR_LOST_DISC" ELSE "NONE"
          /\ UNCHANGED <<netActive, cacheState, in1Relay, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh,
                         collAge, inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         savedAnchorA1, fetchQueued, fetchState, addNodeMode, addNodeContained>>

In1GetAddr ==
    /\ EnableRelay
    /\ AR!GetaddrAllowed(TRUE, in1Relay # "IDLE")
    /\ LET newCache ==
               IF cacheState = "EMPTY"
               THEN IF A1BlockedBan THEN "NO_A1" ELSE "HAS_A1"
               ELSE cacheState
           served ==
               IF newCache = "HAS_A1"
               THEN IF Mut \in {"filter_cache_banman", "filter_relay_banman"}
                    THEN ~A1BlockedBan
                    ELSE TRUE
               ELSE FALSE
       IN /\ cacheState' = newCache
          /\ in1Relay' = IF served THEN "QUEUED_A1" ELSE "QUEUED_EMPTY"
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, in2Relay, in3Relay, in1RateLtd, in3RateState,
                         in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                         inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                         addNodeMode, addNodeContained>>

FlushIn1Addr ==
    /\ EnableRelay
    /\ Mut # "stall_flush_in1"
    /\ in1Relay \in {"QUEUED_A1", "QUEUED_EMPTY"}
    /\ LET wired ==
               IF in1Relay = "QUEUED_A1"
               THEN IF Mut \in {"filter_queued_banman", "filter_relay_banman"}
                    THEN ~A1BlockedBan
                    ELSE TRUE
               ELSE FALSE
       IN /\ in1Relay' = "DONE"
          /\ lastWiredBy' = IF wired THEN "IN1" ELSE "NONE"
          /\ lastFault' = "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh,
                         collAge, inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                         addNodeMode, addNodeContained>>

In2GetAddrAndFlush ==
    /\ (EnableRelay \/ EnableRelayPush)
    /\ AR!GetaddrAllowed(TRUE, in2Relay # "IDLE")
    /\ LET newCache ==
               IF cacheState = "EMPTY"
               THEN IF A1BlockedBan THEN "NO_A1" ELSE "HAS_A1"
               ELSE cacheState
           served ==
               IF newCache = "HAS_A1"
               THEN IF Mut \in {"filter_cache_banman", "filter_relay_banman"}
                    THEN ~A1BlockedBan
                    ELSE TRUE
               ELSE FALSE
       IN /\ cacheState' = newCache
          /\ in2Relay' = "DONE"
          /\ lastWiredBy' = IF served THEN "IN2" ELSE "NONE"
          /\ lastFault' = "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, in1Relay, in3Relay, in1RateLtd, in3RateState,
                         in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                         inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                         addNodeMode, addNodeContained>>

In3GetAddrAndFlush ==
    /\ EnableRelay
    /\ AR!GetaddrAllowed(TRUE, in3Relay # "IDLE")
    /\ in3Relay' = "DONE"
    /\ lastWiredBy' = IF ~A1BlockedBan /\ in3A1Relay = "IDLE" THEN "IN3" ELSE "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh,
                   collAge, inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

In1AddrFlood ==
    /\ EnableRelay
    /\ ~in1RateLtd
    /\ in1RateLtd' = (AR!RateAcceptCount(300, RelayTokMap["IN1"]) < 300)
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

In3AddrFlood ==
    /\ EnableRelay
    /\ in3RateState = "NONE"
    /\ in3RateState' = IF Mut = "addr_perm_still_ratelimited" THEN "LIMITED" ELSE "OK"
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

In1SendFreshA3 ==
    /\ EnableRelayPush
    /\ ~in1SentA3
    /\ LET accepted == AR!RateAcceptCount(1, RelayTokMap["IN1"]) = 1
           addOk == accepted /\ Mut # "relay_skips_addrman_add"
           queueIn2 == accepted /\ AR!IsCompat(TRUE, "A3") /\
                       (IF Mut = "relay_ignores_in2_setup" THEN TRUE ELSE RelayEnMap["IN2"])
       IN /\ in1SentA3' = TRUE
          /\ a3InAddrman' = (a3InAddrman \/ addOk)
          /\ in2A3State' = IF queueIn2 THEN "QUEUED" ELSE in2A3State
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = IF accepted /\ ~addOk THEN "RELAY_DROPPED_ADD" ELSE "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, triedOwner, a2Svc, a1TryState, a1GoodFresh,
                         collAge, inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                         addNodeMode, addNodeContained, in3A1Relay>>

FlushIn2A3 ==
    /\ EnableRelayPush
    /\ Mut # "stall_flush_in2"
    /\ in2A3State = "QUEUED"
    /\ in2A3State' = "SENT"
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh,
                   collAge, inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

In3SendFreshA1 ==
    /\ EnableRelayPush
    /\ in3A1Relay = "IDLE"
    /\ LET accepted == IF Mut = "process_addrs_ignores_banman" THEN TRUE ELSE ~A1BlockedBan
           nIn1 == IF accepted /\ in1Relay = "QUEUED_EMPTY" THEN "QUEUED_A1" ELSE in1Relay
       IN /\ in3A1Relay' = IF accepted THEN "ACCEPTED" ELSE "BLOCKED"
          /\ in1Relay' = nIn1
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = IF accepted /\ A1BlockedBan THEN "RELAYED_BANNED_ADDR" ELSE "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                         inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                         addNodeMode, addNodeContained>>

FeelerA2Full ==
    /\ EnableFeeler
    /\ netActive
    /\ inA1Conn # "ZOMBIE_IN"
    /\ OutStMap["BLK"] # "marked"
    /\ OutStMap["FCH"] # "marked"
    /\ triedOwner = "A1"
    /\ collAge = "NONE"
    /\ a2Svc' = "FULL"
    /\ collAge' = "LT60"
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a1TryState, a1GoodFresh,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

FeelerA2None ==
    /\ EnableFeeler
    /\ netActive
    /\ inA1Conn # "ZOMBIE_IN"
    /\ OutStMap["BLK"] # "marked"
    /\ OutStMap["FCH"] # "marked"
    /\ triedOwner = "A1"
    /\ collAge = "NONE"
    /\ a2Svc' = "NONE"
    /\ collAge' = IF Mut = "feeler_check_services" THEN "NONE" ELSE "LT60"
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a1TryState, a1GoodFresh,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

OutFullA2None ==
    /\ EnableFeeler
    /\ netActive
    /\ inA1Conn # "ZOMBIE_IN"
    /\ OutStMap["BLK"] # "marked"
    /\ OutStMap["FCH"] # "marked"
    /\ triedOwner = "A1"
    /\ collAge = "NONE"
    /\ a2Svc = "FULL"
    /\ a2Svc' = "NONE"
    /\ collAge' = IF Mut = "outfull_skip_svc_check" THEN "LT60" ELSE "NONE"
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = IF Mut = "outfull_skip_svc_check" THEN "OUTFULL_ZERO_SVC" ELSE "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a1TryState, a1GoodFresh,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

FeelerProbeA1Fail ==
    /\ EnableFeeler
    /\ netActive
    /\ triedOwner = "A1"
    /\ collAge # "NONE"
    /\ a1TryState = "UNTESTED"
    /\ LET connBlocked == alreadyConnA1
           banBlocked == A1BlockedBan
           doesAttempt ==
               IF connBlocked THEN FALSE
               ELSE IF banBlocked THEN (Mut = "attempt_on_banned_feeler")
               ELSE TRUE
       IN /\ a1TryState' = IF doesAttempt THEN "ATTEMPTED_LT60" ELSE "UNTESTED"
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = IF ~connBlocked /\ ~doesAttempt THEN "PROBE_NO_ATTEMPT" ELSE "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1GoodFresh, collAge,
                         inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                         curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                         addNodeMode, addNodeContained>>

Tick61s ==
    /\ EnableFeeler
    /\ collAge = "LT60"
    /\ collAge' = "GT60"
    /\ a1TryState' = IF a1TryState = "ATTEMPTED_LT60" THEN "ATTEMPTED_GT60" ELSE a1TryState
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1GoodFresh,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

Tick40m ==
    /\ EnableFeeler
    /\ collAge = "GT60"
    /\ collAge' = "GT40M"
    /\ a1TryState' = IF a1TryState = "ATTEMPTED_LT60" THEN "ATTEMPTED_GT60" ELSE a1TryState
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1GoodFresh,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

ResolveCollisions ==
    /\ EnableFeeler
    /\ collAge # "NONE"
    /\ LET dec == AM!CollisionDecision(
                      a1GoodFresh,
                      a1TryState \in {"ATTEMPTED_LT60", "ATTEMPTED_GT60"},
                      a1TryState = "ATTEMPTED_GT60",
                      collAge = "GT40M")
       IN IF dec = "keep" THEN
              /\ collAge' = "NONE"
              /\ UNCHANGED triedOwner
          ELSE IF dec = "replace" THEN
              /\ triedOwner' = "A2"
              /\ collAge' = "NONE"
          ELSE
              UNCHANGED <<triedOwner, collAge>>
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   a2Svc, a1TryState, a1GoodFresh,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

AcceptUnauthInA1 ==
    /\ EnableFeeler
    /\ inA1Conn = "OFF"
    /\ ~bannedA1
    /\ inA1Conn' = "UNAUTH_IN"
    /\ alreadyConnA1' = EffAlreadyConn("UNAUTH_IN", blkState, fetchState)
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   blkState, blkAddrRelay, curAnchorsHasA1, savedAnchorA1,
                   fetchQueued, fetchState, addNodeMode, addNodeContained>>

OpenBlockA1 ==
    /\ EnableAnchor
    /\ netActive
    /\ triedOwner = "A1"
    /\ blkState = "OFF"
    /\ ~A1BlockedBan
    /\ inA1Conn = "OFF"
    /\ fetchState = "OFF"
    /\ blkState' = "UNHANDSHAKED"
    /\ blkAddrRelay' = FALSE
    /\ a1TryState' = "ATTEMPTED_LT60"
    /\ alreadyConnA1' = EffAlreadyConn(inA1Conn, "UNHANDSHAKED", fetchState)
    /\ curAnchorsHasA1' = EffCurAnchor("UNHANDSHAKED", bannedA1, discA1)
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1GoodFresh, collAge,
                   inA1Conn, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

HandshakeBlockA1 ==
    /\ EnableAnchor
    /\ HS!CanAcceptNeg(BlkPhase(blkState))
    /\ blkState' = "HANDSHAKED"
    /\ blkAddrRelay' = (AR!CanRelayType(TRUE, "block") \/ Mut = "block_allows_addr_relay")
    /\ a1TryState' = "ATTEMPTED_LT60"
    /\ a1GoodFresh' = TRUE
    /\ alreadyConnA1' = EffAlreadyConn(inA1Conn, "HANDSHAKED", fetchState)
    /\ curAnchorsHasA1' = EffCurAnchor("HANDSHAKED", bannedA1, discA1)
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, collAge,
                   inA1Conn, savedAnchorA1, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

MisbehaveBlockA1 ==
    /\ EnableAnchor
    /\ HS!IsHandshaked(BlkPhase(blkState))
    /\ discA1' = TRUE
    /\ blkState' = "ZOMBIE_CONN"
    /\ alreadyConnA1' = EffAlreadyConn(inA1Conn, "ZOMBIE_CONN", fetchState)
    /\ curAnchorsHasA1' = EffCurAnchor("ZOMBIE_CONN", bannedA1, TRUE)
    /\ savedAnchorA1' = EffSavedAnchorOnBan(savedAnchorA1, bannedA1, TRUE)
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, blkAddrRelay, fetchQueued, fetchState,
                   addNodeMode, addNodeContained>>

SetNetInactive ==
    /\ (EnableAnchor \/ EnableFetchAdd)
    /\ ~EnableRelay /\ ~EnableRelayPush
    /\ netActive
    /\ netActive' = FALSE
    /\ savedAnchorA1' = IF curAnchorsHasA1 THEN TRUE ELSE savedAnchorA1
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay, curAnchorsHasA1,
                   fetchQueued, fetchState, addNodeMode, addNodeContained>>

SetNetActive ==
    /\ (EnableAnchor \/ EnableFetchAdd)
    /\ ~EnableRelay /\ ~EnableRelayPush
    /\ ~netActive
    /\ netActive' = TRUE
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay, curAnchorsHasA1,
                   savedAnchorA1, fetchQueued, fetchState, addNodeMode, addNodeContained>>

ReapNodes ==
    /\ Mut # "stall_reap"
    /\ LET liveOut == OB!EvictableSet(OutStMap, OutProtMap)
       IN (inA1Conn = "ZOMBIE_IN"
           \/ OutStMap["BLK"] = "marked"
           \/ OutStMap["FCH"] = "marked"
           \/ (~netActive /\ (inA1Conn = "UNAUTH_IN" \/ liveOut # {})))
    /\ LET nIn == IF inA1Conn = "ZOMBIE_IN" \/ (~netActive /\ inA1Conn = "UNAUTH_IN") THEN "OFF" ELSE inA1Conn
           nBlk == IF OutStMap["BLK"] = "marked" \/ (~netActive /\ OutStMap["BLK"] = "conn") THEN "OFF" ELSE blkState
           nFch == IF OutStMap["FCH"] = "marked" \/ (~netActive /\ OutStMap["FCH"] = "conn") THEN "OFF" ELSE fetchState
       IN /\ inA1Conn' = nIn
          /\ blkState' = nBlk
          /\ blkAddrRelay' = IF nBlk = "OFF" THEN FALSE ELSE blkAddrRelay
          /\ fetchState' = nFch
          /\ alreadyConnA1' = EffAlreadyConn(nIn, nBlk, nFch)
          /\ curAnchorsHasA1' = EffCurAnchor(nBlk, bannedA1, discA1)
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                         savedAnchorA1, fetchQueued, addNodeMode, addNodeContained>>

QueueAddrFetchA1 ==
    /\ EnableFetchAdd
    /\ ~fetchQueued
    /\ fetchState = "OFF"
    /\ fetchQueued' = TRUE
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchState, addNodeMode, addNodeContained>>

RunProcessAddrFetch ==
    /\ EnableFetchAdd
    /\ Mut # "stall_addrfetch"
    /\ fetchQueued
    /\ LET canOpen ==
               /\ netActive
               /\ blkState = "OFF"
               /\ fetchState = "OFF"
               /\ (~FetchByName \/ (NameLookup /\ (~NameProxy \/ Mut = "fetch_ignores_name_proxy")))
               /\ IF Mut = "addrfetch_check_banman" THEN ~A1BlockedBan ELSE TRUE
           nFch == IF canOpen THEN "LIVE" ELSE fetchState
       IN /\ fetchQueued' = FALSE
          /\ fetchState' = nFch
          /\ a1TryState' = IF canOpen THEN "ATTEMPTED_LT60" ELSE a1TryState
          /\ alreadyConnA1' = EffAlreadyConn(inA1Conn, blkState, nFch)
          /\ lastWiredBy' = "NONE"
          /\ lastFault' = "NONE"
          /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                         in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                         triedOwner, a2Svc, a1GoodFresh, collAge,
                         inA1Conn, blkState, blkAddrRelay, curAnchorsHasA1, savedAnchorA1,
                         addNodeMode, addNodeContained>>

AddNodeNonCanon ==
    /\ EnableFetchAdd
    /\ addNodeMode = "NONE"
    /\ addNodeMode' = "NONCANON"
    /\ addNodeContained' = (Mut = "normalize_added_nodes")
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState>>

AddNodeCanon ==
    /\ EnableFetchAdd
    /\ addNodeMode \in {"NONE", "NONCANON"}
    /\ addNodeMode' = IF addNodeMode = "NONE" THEN "CANON" ELSE "NONCANON"
    /\ addNodeContained' = IF addNodeMode = "NONE" THEN TRUE ELSE (Mut = "normalize_added_nodes")
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState>>

RemoveAddNodeCanon ==
    /\ EnableFetchAdd
    /\ addNodeMode \in {"CANON", "NONCANON"}
    /\ IF addNodeMode = "CANON" \/ Mut = "normalize_added_nodes" THEN
           /\ addNodeMode' = "NONE"
           /\ addNodeContained' = FALSE
       ELSE
           UNCHANGED <<addNodeMode, addNodeContained>>
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState>>

RemoveAddNodeNonCanon ==
    /\ EnableFetchAdd
    /\ addNodeMode = "NONCANON"
    /\ addNodeMode' = "NONE"
    /\ addNodeContained' = FALSE
    /\ lastWiredBy' = "NONE"
    /\ lastFault' = "NONE"
    /\ UNCHANGED <<bannedA1, discA1, netActive, cacheState, in1Relay, in2Relay, in3Relay,
                   in1RateLtd, in3RateState, in1SentA3, a3InAddrman, in2A3State, in3A1Relay,
                   triedOwner, a2Svc, a1TryState, a1GoodFresh, collAge,
                   inA1Conn, alreadyConnA1, blkState, blkAddrRelay,
                   curAnchorsHasA1, savedAnchorA1, fetchQueued, fetchState>>

Next ==
    \/ SetBanA1
    \/ DiscourageA1
    \/ ClearBanned
    \/ In1GetAddr
    \/ FlushIn1Addr
    \/ In2GetAddrAndFlush
    \/ In3GetAddrAndFlush
    \/ In1AddrFlood
    \/ In3AddrFlood
    \/ In1SendFreshA3
    \/ FlushIn2A3
    \/ In3SendFreshA1
    \/ FeelerA2Full
    \/ FeelerA2None
    \/ OutFullA2None
    \/ FeelerProbeA1Fail
    \/ Tick61s
    \/ Tick40m
    \/ ResolveCollisions
    \/ AcceptUnauthInA1
    \/ OpenBlockA1
    \/ HandshakeBlockA1
    \/ MisbehaveBlockA1
    \/ SetNetInactive
    \/ SetNetActive
    \/ ReapNodes
    \/ QueueAddrFetchA1
    \/ RunProcessAddrFetch
    \/ AddNodeNonCanon
    \/ AddNodeCanon
    \/ RemoveAddNodeCanon
    \/ RemoveAddNodeNonCanon

Spec == Init /\ [][Next]_vars

LiveSpec ==
    Spec
    /\ WF_vars(ReapNodes)
    /\ WF_vars(RunProcessAddrFetch)
    /\ WF_vars(FlushIn1Addr)
    /\ WF_vars(FlushIn2A3)

TypeOK ==
    /\ bannedA1 \in BOOLEAN
    /\ discA1 \in BOOLEAN
    /\ netActive \in BOOLEAN
    /\ cacheState \in CacheStates
    /\ in1Relay \in In1States
    /\ in2Relay \in SimpleRelayStates
    /\ in3Relay \in SimpleRelayStates
    /\ in1RateLtd \in BOOLEAN
    /\ in3RateState \in In3RateStates
    /\ in1SentA3 \in BOOLEAN
    /\ a3InAddrman \in BOOLEAN
    /\ in2A3State \in In2A3States
    /\ in3A1Relay \in In3A1States
    /\ triedOwner \in Owners
    /\ a2Svc \in SvcStates
    /\ a1TryState \in TryStates
    /\ a1GoodFresh \in BOOLEAN
    /\ collAge \in CollAges
    /\ inA1Conn \in InA1States
    /\ alreadyConnA1 \in BOOLEAN
    /\ blkState \in BlkStates
    /\ blkAddrRelay \in BOOLEAN
    /\ curAnchorsHasA1 \in BOOLEAN
    /\ savedAnchorA1 \in BOOLEAN
    /\ fetchQueued \in BOOLEAN
    /\ fetchState \in FetchStates
    /\ addNodeMode \in AddNodeModes
    /\ addNodeContained \in BOOLEAN
    /\ lastWiredBy \in WiredByStates
    /\ lastFault \in FaultStates

ComponentInvs ==
    /\ AM!AbsCollisionBounds
    /\ AR!AbsQueueCap

OutFullRejectsZeroService ==
    lastFault # "OUTFULL_ZERO_SVC"

BlockRelayNoAddrRelay ==
    blkAddrRelay => AR!CanRelayType(TRUE, "block")

ClearPreservesDiscouraged ==
    lastFault # "CLEAR_LOST_DISC"

RelayAddsToAddrman ==
    lastFault # "RELAY_DROPPED_ADD"

ProcessAddrsFiltersBanned ==
    lastFault # "RELAYED_BANNED_ADDR"

AddrPermNeverServedBanned ==
    (lastWiredBy = "IN3") => ~A1BlockedBan

AddrPermNeverRateLimited ==
    in3RateState # "LIMITED"

NoBannedServedFromCache ==
    (lastWiredBy = "IN2") => ~A1BlockedBan

NoQueuedBannedFlushed ==
    (lastWiredBy = "IN1") => ~A1BlockedBan

NoUnhandshakedAnchor ==
    curAnchorsHasA1 => (blkState \in {"HANDSHAKED", "ZOMBIE_CONN"})

NoBannedOrZombieAnchor ==
    (curAnchorsHasA1 \/ savedAnchorA1) => (~A1BlockedBan /\ OutStMap["BLK"] # "marked")

NoZeroServicePromoted ==
    (a2Svc = "NONE") => (collAge = "NONE" /\ triedOwner # "A2")

BannedFeelerRecordsAttempt ==
    lastFault # "PROBE_NO_ATTEMPT"

NoUnauthInboundAlreadyConn ==
    (inA1Conn \in {"UNAUTH_IN", "ZOMBIE_IN"} /\ blkState = "OFF" /\ fetchState = "OFF") => ~alreadyConnA1

NoBannedAddrFetchOpen ==
    (fetchState = "LIVE") => ~bannedA1

AddedNodeAlwaysContained ==
    (addNodeMode # "NONE") => addNodeContained

WReachedZeroSvcInTried ==
    ~(triedOwner = "A2" /\ a2Svc = "NONE")

WReached40mFallback ==
    ~(triedOwner = "A2" /\ a2Svc = "FULL" /\ a1TryState = "UNTESTED" /\ bannedA1)

WReachedAnchorSavedBanned ==
    ~(savedAnchorA1 /\ discA1 /\ blkState = "OFF")

WReachedAddrFetchBanned ==
    ~(fetchState = "LIVE" /\ bannedA1)

WReachedCachedBannedServed ==
    ~(lastWiredBy = "IN2" /\ bannedA1)

WReachedA3RelayedToIn2 ==
    ~(a3InAddrman /\ in2A3State = "SENT")

WReachedA1BlockedInProcessAddrs ==
    ~(in3A1Relay = "BLOCKED")

HasZombie ==
    inA1Conn = "ZOMBIE_IN" \/ OutStMap["BLK"] = "marked" \/ OutStMap["FCH"] = "marked"

ZombiesReaped ==
    HasZombie ~> ~HasZombie

AddrFetchDrains ==
    fetchQueued ~> ~fetchQueued

In1RelayFlushes ==
    (in1Relay \in {"QUEUED_A1", "QUEUED_EMPTY"}) ~> (in1Relay = "DONE")

In2A3Flushes ==
    (in2A3State = "QUEUED") ~> (in2A3State = "SENT")

====
