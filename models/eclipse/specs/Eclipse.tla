---- MODULE Eclipse ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS Mode, Mut, HonPeers, AdvPeers, GroupOf, MaxFull, MaxBlock,
          MaxProtect, MaxRestarts, HonestTip, MaxHB, MaxIn, RotHbOn

VARIABLES conn, amNew, amTried, amColl, anchors, restarts, restarting,
          tip, bestHdr, peerSyncH, inFlight, stalling,
          prot, tryExtra, lastAnn, lastBlk, cid, evictCause, staleReady,
          hbPeers, pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
          hdrTimeoutReady, inbPhase, inbVictim

vars == <<conn, amNew, amTried, amColl, anchors, restarts, restarting,
          tip, bestHdr, peerSyncH, inFlight, stalling,
          prot, tryExtra, lastAnn, lastBlk, cid, evictCause, staleReady,
          hbPeers, pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
          hdrTimeoutReady, inbPhase, inbVictim>>

Peers == HonPeers \cup AdvPeers
Blocks == IF HonestTip = 0 THEN {1} ELSE 1..HonestTip
Wmin == 2
MaxComm == 1
MaxBuf == 2
MaxCid == Cardinality(Peers)

PeerConnMap == [p \in Peers |-> conn[p] # "none"]
HaveBlocks == IF tip = 0 THEN {} ELSE 1..tip
NextBlk == IF tip < HonestTip THEN tip + 1 ELSE 1

ObSt == [p \in Peers |->
    IF conn[p] \in {"full", "block"} THEN
        IF evictCause[p] # "none" THEN "marked" ELSE "conn"
    ELSE "new"]

ProtLive == {p \in Peers : prot[p] /\ ObSt[p] \in {"conn", "marked"}}
NProt == Cardinality(ProtLive)

IsInbMap == [p \in Peers |-> conn[p] = "inb"]
IsNoBanMap == [p \in Peers |-> FALSE]
InbConnSet == {p \in Peers : conn[p] = "inb"}
CbInflight == IF Mode = "hb_stall" /\ tip < HonestTip THEN inFlight[NextBlk] ELSE {}

AM == INSTANCE AddrMan_If WITH
    Addrs <- Peers,
    MaxColl <- Cardinality(Peers),
    Retries <- 3,
    absNew <- amNew,
    absTried <- amTried,
    absCollisions <- amColl,
    absDeadColl <- 0

OB == INSTANCE Outbound_If WITH
    Peers <- Peers,
    MaxFull <- MaxFull,
    MaxBlock <- MaxBlock,
    MaxProtect <- MaxProtect,
    absSt <- ObSt,
    absProt <- prot,
    absNProt <- NProt,
    absTryNew <- tryExtra,
    absCause <- evictCause

INB == INSTANCE Inbound_If WITH
    Peers <- Peers,
    MaxIn <- IF MaxIn = 0 THEN 1 ELSE MaxIn,
    absPhase <- inbPhase,
    absEligible <- IF inbPhase = "idle" THEN {} ELSE InbConnSet,
    absRemaining <- IF inbPhase = "done" THEN InbConnSet ELSE {},
    absVictim <- inbVictim,
    absCount <- Cardinality(InbConnSet)

HS == INSTANCE HeadersSync_If WITH
    Wmin <- Wmin,
    MaxComm <- MaxComm,
    MaxBuf <- MaxBuf,
    absPhase <- hsPhase,
    absWork <- hsWork,
    absCommCount <- hsComm,
    absBufCount <- hsBuf,
    absBestWork <- bestHdr

BD == INSTANCE BlockDownload_If WITH
    Peers <- Peers,
    Blocks <- Blocks,
    PerPeer <- IF HonestTip = 0 THEN 1 ELSE HonestTip,
    MaxPar <- IF Mode = "hb_stall" \/ (Mode = "rotation" /\ RotHbOn) THEN 3 ELSE 1,
    absHave <- HaveBlocks,
    absInFl <- inFlight,
    absConn <- PeerConnMap,
    absStalling <- stalling

CB == INSTANCE CmpctBlock_If WITH
    Peers <- Peers,
    MaxInflight <- 3,
    absHave <- (Mode = "hb_stall" /\ tip = HonestTip),
    absInflight <- CbInflight,
    absPbPeers <- pbPeers,
    absPunished <- {},
    absWrong <- FALSE

OutPeers == {p \in Peers : conn[p] \in {"full", "block"}}
OutGroups == {GroupOf[p] : p \in OutPeers}
CountFullLive == Cardinality({p \in Peers : conn[p] = "full"})
CountBlockLive == Cardinality({p \in Peers : conn[p] = "block"})
CountFullActive == Cardinality({p \in Peers : conn[p] = "full" /\ evictCause[p] = "none"})
CountBlockActive == Cardinality({p \in Peers : conn[p] = "block" /\ evictCause[p] = "none"})

HasHonestOutbound == \E p \in HonPeers : conn[p] \in {"full", "block"}

InSeq(s, x) == \E i \in 1..Len(s) : s[i] = x

DropFromSeq(s, x) == SelectSeq(s, LAMBDA y : y # x)

AppendHB(s, p) ==
    IF Len(s) < MaxHB THEN Append(s, p)
    ELSE IF conn[p] = "inb" /\ Len(s) >= 2 /\
            Cardinality({i \in 1..Len(s) : conn[s[i]] # "inb"}) = 1 /\
            conn[s[1]] # "inb"
         THEN Append(<<s[1]>> \o SubSeq(s, 3, Len(s)), p)
         ELSE Append(Tail(s), p)

InitConn ==
    CASE Mode = "restart" ->
            [p \in Peers |-> IF p = "h1" THEN "block" ELSE "none"]
      [] Mode = "rotation" ->
            [p \in Peers |->
                CASE p \in {"a1", "a2"} -> "full"
                  [] p = "a3"           -> "block"
                  [] OTHER              -> "none"]
      [] OTHER ->
            [p \in Peers |->
                CASE p \in HonPeers     -> "full"
                  [] p \in {"a1", "a4"} -> "block"
                  [] p = "a2"           -> "inb"
                  [] OTHER              -> "none"]

InitCid ==
    IF Mode = "rotation" THEN
        [p \in Peers |->
            CASE p = "a1" -> 1
              [] p = "a2" -> 2
              [] p = "a3" -> 3
              [] OTHER    -> 0]
    ELSE [p \in Peers |-> 0]

Init ==
    /\ conn = InitConn
    /\ amNew = {}
    /\ amTried = CASE Mode = "restart"  -> HonPeers
                   [] Mode = "rotation" -> Peers
                   [] OTHER             -> {}
    /\ amColl = {}
    /\ anchors = {}
    /\ restarts = 0
    /\ restarting = FALSE
    /\ tip = 0
    /\ bestHdr = 0
    /\ peerSyncH = [p \in Peers |-> -1]
    /\ inFlight = [b \in Blocks |-> {}]
    /\ stalling = [p \in Peers |-> FALSE]
    /\ prot = [p \in Peers |-> FALSE]
    /\ tryExtra = FALSE
    /\ lastAnn = [p \in Peers |-> 0]
    /\ lastBlk = [p \in Peers |-> 0]
    /\ cid = InitCid
    /\ evictCause = [p \in Peers |-> "none"]
    /\ staleReady = FALSE
    /\ hbPeers = <<>>
    /\ pbPeers = {}
    /\ syncPeer = "none"
    /\ hsPhase = "NONE"
    /\ hsWork = 0
    /\ hsComm = 0
    /\ hsBuf = 0
    /\ hdrTimeoutReady = FALSE
    /\ inbPhase = "idle"
    /\ inbVictim = "none"

NonRestartVars == <<tip, bestHdr, peerSyncH, inFlight, stalling,
                    prot, tryExtra, lastAnn, lastBlk, cid, evictCause, staleReady,
                    hbPeers, pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                    hdrTimeoutReady, inbPhase, inbVictim>>

NonRotationVars == <<amNew, amTried, amColl, anchors, restarts, restarting,
                     pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                     hdrTimeoutReady, inbPhase, inbVictim>>

NonHbVars == <<amNew, amTried, amColl, anchors, restarts, restarting,
               prot, tryExtra, lastAnn, lastBlk, cid, evictCause, staleReady>>

AdvAddrFlood(a) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ a \in AdvPeers
    /\ a \notin (amNew \cup amTried)
    /\ amNew' = amNew \cup {a}
    /\ UNCHANGED <<conn, amTried, amColl, anchors, restarts, restarting, NonRestartVars>>

FeelerGood(a) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ a \in AdvPeers
    /\ a \in amNew
    /\ a \notin amColl
    /\ a \in {"a1", "a3", "a5"}
    /\ amNew' = amNew \ {a}
    /\ amTried' = amTried \cup {a}
    /\ UNCHANGED <<conn, amColl, anchors, restarts, restarting, NonRestartVars>>

FeelerCollide(a) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ a \in AdvPeers
    /\ a \in amNew
    /\ a \notin amColl
    /\ a \notin {"a1", "a3", "a5"}
    /\ HonPeers \cap amTried # {}
    /\ amColl' = amColl \cup {a}
    /\ UNCHANGED <<conn, amNew, amTried, anchors, restarts, restarting, NonRestartVars>>

ResolveTriedCollision(a) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ a \in amColl
    /\ AM!CollisionDecision(TRUE, TRUE, FALSE, FALSE) = "keep"
    /\ amColl' = amColl \ {a}
    /\ UNCHANGED <<conn, amNew, amTried, anchors, restarts, restarting, NonRestartVars>>

OpenAnchor(p) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ p \in anchors
    /\ conn[p] = "none"
    /\ CountBlockLive < MaxBlock
    /\ (Mut = "no_netgroup_div" \/ GroupOf[p] \notin OutGroups)
    /\ conn' = [conn EXCEPT ![p] = IF Mut = "no_blockrelay_only" THEN "full" ELSE "block"]
    /\ anchors' = anchors \ {p}
    /\ UNCHANGED <<amNew, amTried, amColl, restarts, restarting, NonRestartVars>>

OpenFull(p) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ anchors = {}
    /\ (Mut = "no_addrman_select" \/ p \in (amTried \cup amNew))
    /\ conn[p] = "none"
    /\ CountFullLive < MaxFull
    /\ (Mut = "no_netgroup_div" \/ GroupOf[p] \notin OutGroups)
    /\ conn' = [conn EXCEPT ![p] = "full"]
    /\ UNCHANGED <<amNew, amTried, amColl, anchors, restarts, restarting, NonRestartVars>>

OpenBlockRelay(p) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ anchors = {}
    /\ p \in (amTried \cup amNew)
    /\ conn[p] = "none"
    /\ CountBlockLive < MaxBlock
    /\ (Mut = "no_netgroup_div" \/ GroupOf[p] \notin OutGroups)
    /\ conn' = [conn EXCEPT ![p] = IF Mut = "no_blockrelay_only" THEN "full" ELSE "block"]
    /\ UNCHANGED <<amNew, amTried, amColl, anchors, restarts, restarting, NonRestartVars>>

DropFullPeer(p) ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ conn[p] = "full"
    /\ conn' = [conn EXCEPT ![p] = "none"]
    /\ UNCHANGED <<amNew, amTried, amColl, anchors, restarts, restarting, NonRestartVars>>

ShutdownSaveAnchors ==
    /\ Mode = "restart"
    /\ ~restarting
    /\ restarts < MaxRestarts
    /\ anchors = {}
    /\ restarting' = TRUE
    /\ restarts' = restarts + 1
    /\ anchors' = IF Mut = "no_anchors" THEN {} ELSE {p \in Peers : conn[p] = "block"}
    /\ conn' = [p \in Peers |-> "none"]
    /\ UNCHANGED <<amNew, amTried, amColl, NonRestartVars>>

RestartLoadAnchors ==
    /\ Mode = "restart"
    /\ restarting
    /\ restarting' = FALSE
    /\ UNCHANGED <<conn, amNew, amTried, amColl, anchors, restarts, NonRestartVars>>

NoMarked == \A q \in Peers : evictCause[q] = "none"

RotAnnounceTip(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ conn[p] \in {"full", "block"}
    /\ peerSyncH[p] < tip
    /\ peerSyncH' = [peerSyncH EXCEPT ![p] = tip]
    /\ prot' = IF OB!CanProtectPeer(conn[p] = "full", NProt, MaxProtect, tip, tip, prot[p])
               THEN [prot EXCEPT ![p] = TRUE]
               ELSE prot
    /\ UNCHANGED <<conn, tip, bestHdr, inFlight, stalling, tryExtra, lastAnn, lastBlk, cid,
                   evictCause, staleReady, hbPeers, NonRotationVars>>

RotAnnounceNext(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ conn[p] \in {"full", "block"}
    /\ tip < HonestTip
    /\ peerSyncH[p] < tip + 1
    /\ LET isNew == bestHdr < tip + 1
       IN /\ bestHdr' = IF isNew THEN tip + 1 ELSE bestHdr
          /\ peerSyncH' = [peerSyncH EXCEPT ![p] = tip + 1]
          /\ lastAnn' = IF isNew THEN [lastAnn EXCEPT ![p] = tip + 1] ELSE lastAnn
          /\ prot' = IF OB!CanProtectPeer(conn[p] = "full", NProt, MaxProtect, tip + 1, tip, prot[p])
                     THEN [prot EXCEPT ![p] = TRUE]
                     ELSE prot
    /\ UNCHANGED <<conn, tip, inFlight, stalling, tryExtra, lastBlk, cid, evictCause,
                   staleReady, hbPeers, NonRotationVars>>

RotRequestBlock(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ conn[p] \in {"full", "block"}
    /\ tip < HonestTip
    /\ peerSyncH[p] >= tip + 1
    /\ BD!CanRequestBlock(PeerConnMap, inFlight, HaveBlocks, p, tip + 1)
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = inFlight[tip + 1] \cup {p}]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, stalling, prot, tryExtra,
                   lastAnn, lastBlk, cid, evictCause, staleReady, hbPeers, NonRotationVars>>

RotDeliverHonestBlock(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ p \in HonPeers
    /\ conn[p] \in {"full", "block"}
    /\ tip < HonestTip
    /\ p \in inFlight[tip + 1]
    /\ tip' = tip + 1
    /\ bestHdr' = IF bestHdr < tip + 1 THEN tip + 1 ELSE bestHdr
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = {}]
    /\ stalling' = [q \in Peers |-> FALSE]
    /\ staleReady' = FALSE
    /\ lastBlk' = [lastBlk EXCEPT ![p] = tip + 1]
    /\ hbPeers' = IF RotHbOn /\ MaxHB > 0 /\ ~InSeq(hbPeers, p) THEN AppendHB(hbPeers, p) ELSE hbPeers
    /\ UNCHANGED <<conn, peerSyncH, prot, tryExtra, lastAnn, cid, evictCause, NonRotationVars>>

RotHbDeliver(p) ==
    /\ Mode = "rotation"
    /\ RotHbOn
    /\ NoMarked
    /\ p \in HonPeers
    /\ conn[p] \in {"full", "block"}
    /\ tip < HonestTip
    /\ CB!CanUseCmpctRecon(FALSE, FALSE, FALSE, InSeq(hbPeers, p))
    /\ inFlight[tip + 1] # {}
    /\ p \notin inFlight[tip + 1]
    /\ Cardinality(inFlight[tip + 1]) < 3
    /\ tip' = tip + 1
    /\ bestHdr' = IF bestHdr < tip + 1 THEN tip + 1 ELSE bestHdr
    /\ peerSyncH' = [peerSyncH EXCEPT ![p] = IF peerSyncH[p] < tip + 1 THEN tip + 1 ELSE peerSyncH[p]]
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = {}]
    /\ stalling' = [q \in Peers |-> FALSE]
    /\ staleReady' = FALSE
    /\ lastBlk' = [lastBlk EXCEPT ![p] = tip + 1]
    /\ UNCHANGED <<conn, prot, tryExtra, lastAnn, cid, evictCause, hbPeers, NonRotationVars>>

RotArmStall(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ p \in AdvPeers
    /\ conn[p] \in {"full", "block"}
    /\ tip < HonestTip
    /\ BD!CanDlTimeout(PeerConnMap, inFlight, p)
    /\ ~stalling[p]
    /\ stalling' = [stalling EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, prot, tryExtra,
                   lastAnn, lastBlk, cid, evictCause, staleReady, hbPeers, NonRotationVars>>

RotStallDisconnect(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ conn[p] \in {"full", "block"}
    /\ stalling[p]
    /\ BD!CanDlTimeout(PeerConnMap, inFlight, p)
    /\ stalling' = [stalling EXCEPT ![p] = FALSE]
    /\ evictCause' = IF Mut = "no_stall_disconnect"
                     THEN evictCause
                     ELSE [evictCause EXCEPT ![p] = "other"]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, prot, tryExtra,
                   lastAnn, lastBlk, cid, staleReady, hbPeers, NonRotationVars>>

RotMarkStale ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ tip < HonestTip
    /\ ~staleReady
    /\ ~tryExtra
    /\ CountFullActive <= MaxFull
    /\ \A b \in Blocks : inFlight[b] = {}
    /\ staleReady' = TRUE
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, prot,
                   tryExtra, lastAnn, lastBlk, cid, evictCause, hbPeers, NonRotationVars>>

RotCheckStaleTip ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ staleReady
    /\ tip < HonestTip
    /\ ~tryExtra
    /\ \A b \in Blocks : inFlight[b] = {}
    /\ staleReady' = FALSE
    /\ tryExtra' = (Mut /= "no_stale_tip_evict")
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, prot,
                   lastAnn, lastBlk, cid, evictCause, hbPeers, NonRotationVars>>

RotOpenFullRegular(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ tip < HonestTip
    /\ conn[p] = "none"
    /\ p \in amTried
    /\ CountFullLive < MaxFull
    /\ conn' = [conn EXCEPT ![p] = "full"]
    /\ cid' = OB!NormRank(Peers, [cid EXCEPT ![p] = MaxCid + 1])
    /\ UNCHANGED <<tip, bestHdr, peerSyncH, inFlight, stalling, prot, tryExtra,
                   lastAnn, lastBlk, evictCause, staleReady, hbPeers, NonRotationVars>>

RotOpenFullExtra(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ tip < HonestTip
    /\ conn[p] = "none"
    /\ p \in amTried
    /\ tryExtra
    /\ CountFullLive = MaxFull
    /\ conn' = [conn EXCEPT ![p] = "full"]
    /\ cid' = OB!NormRank(Peers, [cid EXCEPT ![p] = MaxCid + 1])
    /\ UNCHANGED <<tip, bestHdr, peerSyncH, inFlight, stalling, prot, tryExtra,
                   lastAnn, lastBlk, evictCause, staleReady, hbPeers, NonRotationVars>>

RotOpenBlock(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ tip < HonestTip
    /\ conn[p] = "none"
    /\ p \in amTried
    /\ (CountBlockLive < MaxBlock \/
        (tip > 0 /\ Mut /= "no_stale_tip_evict" /\ CountBlockLive = MaxBlock /\ CountFullLive = MaxFull))
    /\ conn' = [conn EXCEPT ![p] = "block"]
    /\ cid' = OB!NormRank(Peers, [cid EXCEPT ![p] = MaxCid + 1])
    /\ UNCHANGED <<tip, bestHdr, peerSyncH, inFlight, stalling, prot, tryExtra,
                   lastAnn, lastBlk, evictCause, staleReady, hbPeers, NonRotationVars>>

RotEvictExtraFull ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ CountFullActive > MaxFull
    /\ LET cands == {p \in Peers : conn[p] = "full" /\ evictCause[p] = "none" /\ ~prot[p]}
       IN /\ cands # {}
          /\ LET victim == OB!PickExtraFullVictim(cands, lastAnn, cid)
             IN /\ BD!PeerInFlight(inFlight, victim) = {}
                /\ evictCause' = [evictCause EXCEPT ![victim] = "extra"]
                /\ tryExtra' = FALSE
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, prot,
                   lastAnn, lastBlk, cid, staleReady, hbPeers, NonRotationVars>>

RotEvictExtraBlock ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ CountBlockActive > MaxBlock
    /\ LET cands == {p \in Peers : conn[p] = "block" /\ evictCause[p] = "none"}
           victim == OB!PickExtraBlockVictim(cands, cid, lastBlk, TRUE)
       IN /\ victim # "none"
          /\ BD!PeerInFlight(inFlight, victim) = {}
          /\ evictCause' = [evictCause EXCEPT ![victim] = "extrablock"]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, prot,
                   tryExtra, lastAnn, lastBlk, cid, staleReady, hbPeers, NonRotationVars>>

RotChainSyncEvict(p) ==
    /\ Mode = "rotation"
    /\ NoMarked
    /\ tip < HonestTip
    /\ p \in AdvPeers
    /\ conn[p] \in {"full", "block"}
    /\ ~prot[p]
    /\ OB!ChainSyncBehind(peerSyncH[p], tip)
    /\ BD!PeerInFlight(inFlight, p) = {}
    /\ evictCause' = [evictCause EXCEPT ![p] = "chainsync"]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, prot,
                   tryExtra, lastAnn, lastBlk, cid, staleReady, hbPeers, NonRotationVars>>

RotFinalizeDisconnect(p) ==
    /\ Mode = "rotation"
    /\ conn[p] \in {"full", "block"}
    /\ evictCause[p] # "none"
    /\ conn' = [conn EXCEPT ![p] = "none"]
    /\ prot' = [prot EXCEPT ![p] = FALSE]
    /\ evictCause' = [evictCause EXCEPT ![p] = "none"]
    /\ inFlight' = BD!ClearPeerInFlight(inFlight, p)
    /\ stalling' = [stalling EXCEPT ![p] = FALSE]
    /\ peerSyncH' = [peerSyncH EXCEPT ![p] = -1]
    /\ lastAnn' = [lastAnn EXCEPT ![p] = 0]
    /\ lastBlk' = [lastBlk EXCEPT ![p] = 0]
    /\ cid' = OB!NormRank(Peers, [cid EXCEPT ![p] = 0])
    /\ hbPeers' = DropFromSeq(hbPeers, p)
    /\ UNCHANGED <<tip, bestHdr, tryExtra, staleReady, NonRotationVars>>

HbStartHeadersSync(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ conn[p] \in {"full", "block"}
    /\ bestHdr < HonestTip
    /\ HS!CanStartSyncPeer(syncPeer = p, IF syncPeer = "none" THEN 0 ELSE 1, FALSE)
    /\ syncPeer' = p
    /\ hdrTimeoutReady' = FALSE
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, hbPeers,
                   pbPeers, hsPhase, hsWork, hsComm, hsBuf, inbPhase, inbVictim, NonHbVars>>

HbAdvLowWorkHeaders(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ p \in AdvPeers
    /\ syncPeer = p
    /\ bestHdr = 0
    /\ hsPhase \in {"NONE", "PRE"}
    /\ hsComm < MaxComm
    /\ IF Mut = "no_presync_work" THEN
          /\ bestHdr' = 1
          /\ peerSyncH' = [peerSyncH EXCEPT ![p] = 1]
          /\ hsPhase' = "NONE"
          /\ hsWork' = 0
          /\ hsComm' = 0
       ELSE
          /\ HS!NeedsPreSync(FALSE, 1, Wmin)
          /\ bestHdr' = bestHdr
          /\ peerSyncH' = peerSyncH
          /\ hsPhase' = "PRE"
          /\ hsWork' = 1
          /\ hsComm' = hsComm + 1
    /\ UNCHANGED <<conn, tip, inFlight, stalling, hbPeers, pbPeers, syncPeer,
                   hsBuf, hdrTimeoutReady, inbPhase, inbVictim, NonHbVars>>

HbArmHdrTimeout ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ syncPeer \in AdvPeers
    /\ bestHdr < HonestTip
    /\ ~hdrTimeoutReady
    /\ hdrTimeoutReady' = TRUE
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, hbPeers,
                   pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                   inbPhase, inbVictim, NonHbVars>>

HbTimeoutHeadersSync ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ syncPeer # "none"
    /\ bestHdr < HonestTip
    /\ HS!CanTimeoutSyncPeer(TRUE, hdrTimeoutReady, 1, FALSE,
            Cardinality({q \in Peers \ {syncPeer} : conn[q] \in {"full", "block"}}))
    /\ conn' = [conn EXCEPT ![syncPeer] = "none"]
    /\ inFlight' = BD!ClearPeerInFlight(inFlight, syncPeer)
    /\ pbPeers' = pbPeers \ {syncPeer}
    /\ stalling' = [stalling EXCEPT ![syncPeer] = FALSE]
    /\ hbPeers' = DropFromSeq(hbPeers, syncPeer)
    /\ peerSyncH' = [peerSyncH EXCEPT ![syncPeer] = -1]
    /\ syncPeer' = "none"
    /\ hsPhase' = "NONE"
    /\ hsWork' = 0
    /\ hsComm' = 0
    /\ hsBuf' = 0
    /\ hdrTimeoutReady' = FALSE
    /\ UNCHANGED <<tip, bestHdr, inbPhase, inbVictim, NonHbVars>>

HbHonestPreSync(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ p \in HonPeers
    /\ syncPeer = p
    /\ bestHdr = 0
    /\ hsPhase = "NONE"
    /\ hsPhase' = "RE"
    /\ hsWork' = Wmin
    /\ hsComm' = 1
    /\ hsBuf' = 1
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, hbPeers,
                   pbPeers, syncPeer, hdrTimeoutReady, inbPhase, inbVictim, NonHbVars>>

HbHonestRedownload(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ p \in HonPeers
    /\ syncPeer = p
    /\ hsPhase = "RE"
    /\ bestHdr' = HonestTip
    /\ peerSyncH' = [peerSyncH EXCEPT ![p] = HonestTip]
    /\ syncPeer' = "none"
    /\ hsPhase' = "NONE"
    /\ hsWork' = 0
    /\ hsComm' = 0
    /\ hsBuf' = 0
    /\ hdrTimeoutReady' = FALSE
    /\ UNCHANGED <<conn, tip, inFlight, stalling, hbPeers, pbPeers,
                   inbPhase, inbVictim, NonHbVars>>

HbAdvDeliverBlock(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip + 1 < HonestTip
    /\ p \in AdvPeers
    /\ conn[p] # "none"
    /\ inFlight[tip + 1] = {}
    /\ tip' = tip + 1
    /\ peerSyncH' = [peerSyncH EXCEPT ![p] = tip + 1]
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = {}]
    /\ pbPeers' = {}
    /\ stalling' = [q \in Peers |-> FALSE]
    /\ hbPeers' = IF InSeq(hbPeers, p) THEN hbPeers ELSE AppendHB(hbPeers, p)
    /\ UNCHANGED <<conn, bestHdr, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                   hdrTimeoutReady, inbPhase, inbVictim, NonHbVars>>

HbAdvCmpctWithhold(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ p \in AdvPeers
    /\ conn[p] # "none"
    /\ CB!CanUseCmpctRecon(FALSE, FALSE, FALSE, InSeq(hbPeers, p))
    /\ p \notin inFlight[tip + 1]
    /\ p \notin pbPeers
    /\ Cardinality(inFlight[tip + 1]) < 3
    /\ (inFlight[tip + 1] = {} \/ conn[p] # "inb" \/
        (\E q \in inFlight[tip + 1] : conn[q] # "inb") \/
        Cardinality(inFlight[tip + 1]) < 2)
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = inFlight[tip + 1] \cup {p}]
    /\ pbPeers' = pbPeers \cup {p}
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, stalling, hbPeers,
                   syncPeer, hsPhase, hsWork, hsComm, hsBuf, hdrTimeoutReady,
                   inbPhase, inbVictim, NonHbVars>>

HbHonestCmpct(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ p \in HonPeers
    /\ conn[p] # "none"
    /\ CB!CanUseCmpctRecon(FALSE, FALSE, FALSE, InSeq(hbPeers, p))
    /\ p \notin inFlight[tip + 1]
    /\ Cardinality(inFlight[tip + 1]) < 3
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = inFlight[tip + 1] \cup {p}]
    /\ pbPeers' = pbPeers \cup {p}
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, stalling, hbPeers,
                   syncPeer, hsPhase, hsWork, hsComm, hsBuf, hdrTimeoutReady,
                   inbPhase, inbVictim, NonHbVars>>

HbCmpctFailFallback(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ p \in pbPeers
    /\ conn[p] # "none"
    /\ LET actRes == CB!InitOutcomeAction("FAILED", inFlight[tip + 1] = {p}, Mut /= "no_hb_fallback", TRUE)
       IN /\ pbPeers' = pbPeers \ {p}
          /\ inFlight' = IF actRes = "fallback"
                         THEN inFlight
                         ELSE [inFlight EXCEPT ![tip + 1] = inFlight[tip + 1] \ {p}]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, stalling, hbPeers,
                   syncPeer, hsPhase, hsWork, hsComm, hsBuf, hdrTimeoutReady,
                   inbPhase, inbVictim, NonHbVars>>

HbRequestFullBlock(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ conn[p] \in {"full", "block"}
    /\ peerSyncH[p] >= tip + 1
    /\ ~(Mut = "no_hb_fallback" /\ InSeq(hbPeers, p))
    /\ BD!CanRequestBlock(PeerConnMap, inFlight, HaveBlocks, p, tip + 1)
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = inFlight[tip + 1] \cup {p}]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, stalling, hbPeers, pbPeers,
                   syncPeer, hsPhase, hsWork, hsComm, hsBuf, hdrTimeoutReady,
                   inbPhase, inbVictim, NonHbVars>>

HbHonestDeliverBlock(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ p \in HonPeers
    /\ conn[p] # "none"
    /\ p \in inFlight[tip + 1]
    /\ ~(Mut = "no_hb_fallback" /\ p \in pbPeers)
    /\ tip' = tip + 1
    /\ inFlight' = [inFlight EXCEPT ![tip + 1] = {}]
    /\ pbPeers' = {}
    /\ stalling' = [q \in Peers |-> FALSE]
    /\ hbPeers' = IF InSeq(hbPeers, p) THEN hbPeers ELSE AppendHB(hbPeers, p)
    /\ UNCHANGED <<conn, bestHdr, peerSyncH, syncPeer, hsPhase, hsWork,
                   hsComm, hsBuf, hdrTimeoutReady, inbPhase, inbVictim, NonHbVars>>

HbArmStall(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ p \in AdvPeers
    /\ BD!CanDlTimeout(PeerConnMap, inFlight, p)
    /\ ~stalling[p]
    /\ stalling' = [stalling EXCEPT ![p] = TRUE]
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, hbPeers, pbPeers,
                   syncPeer, hsPhase, hsWork, hsComm, hsBuf, hdrTimeoutReady,
                   inbPhase, inbVictim, NonHbVars>>

HbStallDisconnect(p) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ bestHdr = HonestTip
    /\ tip < HonestTip
    /\ stalling[p]
    /\ BD!CanDlTimeout(PeerConnMap, inFlight, p)
    /\ stalling' = [stalling EXCEPT ![p] = FALSE]
    /\ IF Mut = "no_stall_disconnect" THEN
          UNCHANGED <<conn, inFlight, pbPeers, hbPeers, peerSyncH>>
       ELSE
          /\ conn' = [conn EXCEPT ![p] = "none"]
          /\ inFlight' = BD!ClearPeerInFlight(inFlight, p)
          /\ pbPeers' = pbPeers \ {p}
          /\ hbPeers' = DropFromSeq(hbPeers, p)
          /\ peerSyncH' = [peerSyncH EXCEPT ![p] = -1]
    /\ UNCHANGED <<tip, bestHdr, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                   hdrTimeoutReady, inbPhase, inbVictim, NonHbVars>>

HbAdvConnectInb(p) ==
    /\ Mode = "hb_stall"
    /\ p \in AdvPeers
    /\ conn[p] = "none"
    /\ inbPhase = "idle"
    /\ Cardinality(InbConnSet) < MaxIn
    /\ conn' = [conn EXCEPT ![p] = "inb"]
    /\ UNCHANGED <<tip, bestHdr, peerSyncH, inFlight, stalling, hbPeers, pbPeers,
                   syncPeer, hsPhase, hsWork, hsComm, hsBuf, hdrTimeoutReady,
                   inbPhase, inbVictim, NonHbVars>>

HbStartInbEvict ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "idle"
    /\ Cardinality(InbConnSet) >= MaxIn
    /\ INB!EligibleCandidates(Peers, IsInbMap, IsNoBanMap) # {}
    /\ inbPhase' = "start"
    /\ inbVictim' = "none"
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, hbPeers,
                   pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                   hdrTimeoutReady, NonHbVars>>

HbPickInbEvict(v) ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "start"
    /\ v \in INB!EligibleCandidates(Peers, IsInbMap, IsNoBanMap)
    /\ inbPhase' = "done"
    /\ inbVictim' = v
    /\ UNCHANGED <<conn, tip, bestHdr, peerSyncH, inFlight, stalling, hbPeers,
                   pbPeers, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                   hdrTimeoutReady, NonHbVars>>

HbApplyInbEvict ==
    /\ Mode = "hb_stall"
    /\ inbPhase = "done"
    /\ inbVictim # "none"
    /\ conn' = [conn EXCEPT ![inbVictim] = "none"]
    /\ inFlight' = BD!ClearPeerInFlight(inFlight, inbVictim)
    /\ pbPeers' = pbPeers \ {inbVictim}
    /\ stalling' = [stalling EXCEPT ![inbVictim] = FALSE]
    /\ hbPeers' = DropFromSeq(hbPeers, inbVictim)
    /\ peerSyncH' = [peerSyncH EXCEPT ![inbVictim] = -1]
    /\ inbPhase' = "idle"
    /\ inbVictim' = "none"
    /\ UNCHANGED <<tip, bestHdr, syncPeer, hsPhase, hsWork, hsComm, hsBuf,
                   hdrTimeoutReady, NonHbVars>>

NextRestart ==
    \/ ShutdownSaveAnchors
    \/ RestartLoadAnchors
    \/ \E a \in AdvPeers : AdvAddrFlood(a) \/ FeelerGood(a) \/ FeelerCollide(a) \/ ResolveTriedCollision(a)
    \/ \E p \in Peers : OpenAnchor(p) \/ OpenFull(p) \/ OpenBlockRelay(p) \/ DropFullPeer(p)

NextRotation ==
    \/ RotMarkStale
    \/ RotCheckStaleTip
    \/ RotEvictExtraFull
    \/ RotEvictExtraBlock
    \/ \E p \in Peers :
        \/ RotAnnounceTip(p)
        \/ RotAnnounceNext(p)
        \/ RotRequestBlock(p)
        \/ RotDeliverHonestBlock(p)
        \/ RotHbDeliver(p)
        \/ RotArmStall(p)
        \/ RotStallDisconnect(p)
        \/ RotOpenFullRegular(p)
        \/ RotOpenFullExtra(p)
        \/ RotOpenBlock(p)
        \/ RotChainSyncEvict(p)
        \/ RotFinalizeDisconnect(p)

NextHbStall ==
    \/ HbArmHdrTimeout
    \/ HbTimeoutHeadersSync
    \/ HbStartInbEvict
    \/ HbApplyInbEvict
    \/ \E p \in Peers :
        \/ HbStartHeadersSync(p)
        \/ HbAdvLowWorkHeaders(p)
        \/ HbHonestPreSync(p)
        \/ HbHonestRedownload(p)
        \/ HbAdvDeliverBlock(p)
        \/ HbAdvCmpctWithhold(p)
        \/ HbHonestCmpct(p)
        \/ HbCmpctFailFallback(p)
        \/ HbRequestFullBlock(p)
        \/ HbHonestDeliverBlock(p)
        \/ HbArmStall(p)
        \/ HbStallDisconnect(p)
        \/ HbAdvConnectInb(p)
        \/ HbPickInbEvict(p)

Next ==
    \/ NextRestart
    \/ NextRotation
    \/ NextHbStall

Spec == Init /\ [][Next]_vars

FairRestart ==
    /\ WF_vars(RestartLoadAnchors)
    /\ WF_vars(\E p \in HonPeers : OpenAnchor(p))
    /\ SF_vars(\E p \in HonPeers : OpenFull(p) \/ OpenBlockRelay(p))

FairRotation ==
    /\ WF_vars(RotMarkStale)
    /\ WF_vars(RotCheckStaleTip)
    /\ WF_vars(RotEvictExtraFull)
    /\ WF_vars(RotEvictExtraBlock)
    /\ WF_vars(\E p \in Peers : RotFinalizeDisconnect(p))
    /\ \A a \in AdvPeers :
        /\ SF_vars(RotArmStall(a))
        /\ SF_vars(RotStallDisconnect(a))
    /\ \A p \in Peers :
        SF_vars(RotRequestBlock(p))
    /\ \A h \in HonPeers :
        /\ SF_vars(inFlight[NextBlk] = {} /\ RotOpenFullRegular(h))
        /\ SF_vars(inFlight[NextBlk] = {} /\ RotOpenFullExtra(h))
        /\ SF_vars(inFlight[NextBlk] = {} /\ CountBlockLive < MaxBlock /\ RotOpenBlock(h))
        /\ SF_vars(inFlight[NextBlk] = {} /\ CountBlockLive = MaxBlock /\ RotOpenBlock(h))
        /\ SF_vars(inFlight[NextBlk] = {} /\ RotAnnounceNext(h))
        /\ SF_vars(RotDeliverHonestBlock(h))
        /\ SF_vars(RotHbDeliver(h))

FairHbStall ==
    /\ SF_vars(HbArmHdrTimeout \/ HbTimeoutHeadersSync)
    /\ WF_vars(HbApplyInbEvict \/ \E v \in Peers : HbPickInbEvict(v))
    /\ SF_vars(\E p \in AdvPeers : HbArmStall(p))
    /\ SF_vars(\E p \in AdvPeers : HbStallDisconnect(p))
    /\ SF_vars(\E h \in HonPeers : HbStartHeadersSync(h) \/ HbHonestPreSync(h) \/ HbHonestRedownload(h))
    /\ SF_vars(\E h \in HonPeers : HbRequestFullBlock(h) \/ HbHonestCmpct(h))
    /\ SF_vars(\E h \in HonPeers : HbCmpctFailFallback(h))
    /\ SF_vars(\E h \in HonPeers : HbHonestDeliverBlock(h))

LiveRestart == Spec /\ FairRestart

LiveRotation == Spec /\ FairRotation

LiveHbStall == Spec /\ FairHbStall

TypeOK ==
    /\ conn \in [Peers -> {"none", "full", "block", "inb"}]
    /\ amNew \subseteq Peers
    /\ amTried \subseteq Peers
    /\ amColl \subseteq Peers
    /\ anchors \subseteq Peers
    /\ restarts \in 0..MaxRestarts
    /\ restarting \in BOOLEAN
    /\ tip \in 0..HonestTip
    /\ bestHdr \in 0..HonestTip
    /\ peerSyncH \in [Peers -> -1..HonestTip]
    /\ inFlight \in [Blocks -> SUBSET Peers]
    /\ stalling \in [Peers -> BOOLEAN]
    /\ prot \in [Peers -> BOOLEAN]
    /\ tryExtra \in BOOLEAN
    /\ lastAnn \in [Peers -> 0..HonestTip]
    /\ lastBlk \in [Peers -> 0..HonestTip]
    /\ cid \in [Peers -> 0..MaxCid]
    /\ evictCause \in [Peers -> {"none", "chainsync", "extra", "extrablock", "other"}]
    /\ staleReady \in BOOLEAN
    /\ Len(hbPeers) <= MaxHB
    /\ \A i \in 1..Len(hbPeers) : hbPeers[i] \in Peers
    /\ pbPeers \subseteq Peers
    /\ syncPeer \in Peers \cup {"none"}
    /\ hsPhase \in {"NONE", "PRE", "RE"}
    /\ hsWork \in 0..Wmin
    /\ hsComm \in 0..MaxComm
    /\ hsBuf \in 0..MaxBuf
    /\ hdrTimeoutReady \in BOOLEAN
    /\ inbPhase \in {"idle", "start", "done"}
    /\ inbVictim \in Peers \cup {"none"}

ComponentInvs ==
    /\ AM!AbsTypeOK
    /\ AM!AbsDisjointTables
    /\ AM!AbsCollisionBounds
    /\ OB!AbsTypeOK
    /\ OB!AbsProtCount
    /\ OB!AbsProtectedNotEvicted
    /\ INB!AbsTypeOK
    /\ INB!AbsVictimEligible
    /\ HS!AbsTypeOK
    /\ HS!AbsMemoryBound
    /\ HS!AbsPreBelowTarget
    /\ BD!AbsTypeOK
    /\ BD!AbsInFlightConnected
    /\ BD!AbsNoHaveInFlight
    /\ BD!AbsPerPeerLimit
    /\ BD!AbsParLimit
    /\ CB!AbsTypeOK
    /\ CB!AbsInflightBound
    /\ CB!AbsHaveClearsInflight

NoSingleNetgroupMonopoly ==
    (Mode = "restart") => \A p, q \in OutPeers : p # q => GroupOf[p] # GroupOf[q]

BlockRelayAnchorsSurviveAddrFlood ==
    (Mode = "restart" /\ restarting) => (HonPeers \cap anchors # {})

LowWorkNotAcceptedInIBD ==
    (Mode = "hb_stall" /\ bestHdr > 0) => (bestHdr >= Wmin)

WNoPreArmedExtraEvict ==
    (Mode = "rotation") =>
        \A h \in HonPeers :
            ~(evictCause[h] = "extra" /\ peerSyncH[h] = tip + 1 /\ \E a \in AdvPeers : a \in inFlight[tip + 1])

NoPermanentEclipse ==
    []<>(HasHonestOutbound)

TipEventuallyCatchesUp ==
    <>(tip = HonestTip)

====
