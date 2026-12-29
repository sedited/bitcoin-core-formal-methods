---- MODULE SyncStall ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS Mode, P1Role, Mut, WithVs, DirectFetch, HsyncTimeoutFirst

VARIABLES tip, bestHdr, i1Stat, i2Stat, g1Stat,
          p1SyncH, p2SyncH, p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req,
          p1SyncStarted, p2SyncStarted, p1Prot, p2Prot, p1Probed, p2Probed,
          p1Disc, p2Disc, p1Discouraged, p2Discouraged,
          tryExtraOut, clk, lastEvt,
          vsQueue, vsActiveKind, vsBlkChecked,
          vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed

vsVars == <<vsQueue, vsActiveKind, vsBlkChecked,
            vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

vars == <<tip, bestHdr, i1Stat, i2Stat, g1Stat,
          p1SyncH, p2SyncH, p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req,
          p1SyncStarted, p2SyncStarted, p1Prot, p2Prot, p1Probed, p2Probed,
          p1Disc, p2Disc, p1Discouraged, p2Discouraged,
          tryExtraOut, clk, lastEvt,
          vsQueue, vsActiveKind, vsBlkChecked,
          vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

PeerConn == [p \in {"p1", "p2"} |-> IF p = "p1" THEN ~p1Disc ELSE ~p2Disc]

InFlSet ==
    [b \in {1, 2} |->
        (IF (b = 1 /\ p1InFl \in {"h1", "h12"}) \/ (b = 2 /\ p1InFl \in {"h2", "h12"}) THEN {"p1"} ELSE {})
        \cup (IF (b = 1 /\ p2InFl \in {"h1", "h12"}) \/ (b = 2 /\ p2InFl \in {"h2", "h12"}) THEN {"p2"} ELSE {})]

HsyncPhase ==
    CASE p1Hsync \in {"presync", "regressed"} -> "PRE"
      [] p1Hsync = "redownload"               -> "RE"
      [] OTHER                                -> "NONE"

HsyncWork ==
    CASE p1Hsync \in {"presync", "regressed"} -> 2
      [] p1Hsync = "redownload"               -> 4
      [] OTHER                                -> 0

BestHdrWork ==
    CASE bestHdr = "B0"           -> 0
      [] bestHdr \in {"I1", "G1"} -> 1
      [] bestHdr \in {"I2", "H2"} -> 2
      [] OTHER                    -> 5

ObSt == [p \in {"p1", "p2"} |->
    IF p = "p1" THEN (IF p1Disc /\ lastEvt = "evict_disc" THEN "marked" ELSE IF p1Disc THEN "gone" ELSE "conn")
    ELSE (IF p2Disc THEN "gone" ELSE "conn")]

ObProt == [p \in {"p1", "p2"} |-> IF p = "p1" THEN p1Prot ELSE p2Prot]

NProt == (IF p1Prot /\ ~p1Disc THEN 1 ELSE 0) + (IF p2Prot /\ ~p2Disc THEN 1 ELSE 0)

MaxProt == 4

TipWork == IF tip = "G1" THEN 1 ELSE 0

ObCause == [p \in {"p1", "p2"} |->
    IF p = "p1" /\ p1Disc /\ lastEvt = "evict_disc" THEN "chainsync"
    ELSE IF (p = "p1" /\ p1Disc) \/ (p = "p2" /\ p2Disc) THEN "other"
    ELSE "none"]

BD == INSTANCE BlockDownload_If WITH
    Peers <- {"p1", "p2"},
    Blocks <- {1, 2},
    PerPeer <- 2,
    MaxPar <- 1,
    absHave <- IF g1Stat = "data" THEN {1} ELSE {},
    absInFl <- InFlSet,
    absConn <- PeerConn,
    absStalling <- [p \in {"p1", "p2"} |-> FALSE]

HS == INSTANCE HeadersSync_If WITH
    Wmin <- 4,
    MaxComm <- 2,
    MaxBuf <- 2,
    absPhase <- HsyncPhase,
    absWork <- HsyncWork,
    absCommCount <- IF p1Hsync \in {"presync", "regressed"} THEN 1 ELSE 0,
    absBufCount <- IF p1Hsync = "redownload" THEN p1RedownBuf ELSE 0,
    absBestWork <- BestHdrWork

OB == INSTANCE Outbound_If WITH
    Peers <- {"p1", "p2"},
    MaxFull <- 1,
    MaxBlock <- 1,
    MaxProtect <- MaxProt,
    absSt <- ObSt,
    absProt <- ObProt,
    absNProt <- NProt,
    absTryNew <- tryExtraOut,
    absCause <- ObCause

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- {"peerman"},
    VsAsyncKinds <- {"BlockConnected", "UpdatedBlockTip"},
    VsSyncKinds <- {"BlockChecked"},
    VsLimitThresh <- 10,
    absSubs <- {"peerman"},
    absQueue <- vsQueue,
    absAsyncActive <- (vsActiveKind /= "none"),
    absSyncActive <- FALSE,
    absStopped <- FALSE

HasVsKind(k) ==
    \E i \in 1..Len(vsQueue) : vsQueue[i] = k

CountVsKind(k) ==
    Cardinality({i \in 1..Len(vsQueue) : vsQueue[i] = k})

DecayStallTimeout(t) ==
    CASE t = 8 -> 6
      [] t = 6 -> 5
      [] t = 5 -> 4
      [] t = 4 -> 3
      [] OTHER -> 2

P1Behind ==
    IF Mode = "invfork" THEN
        \/ OB!ChainSyncBehind(p1SyncH, 0)
        \/ (Mut = "fix_evict_invalid" /\ p1SyncH = 2 /\ i2Stat = "invalid")
        \/ (Mut = "fix_evict_invalid" /\ p1SyncH = 1 /\ i1Stat = "invalid" /\ g1Stat = "none")
    ELSE
        /\ OB!ChainSyncBehind(p1SyncH, 0)
        /\ ~(Mut = "fix_evict_presync" /\ p1Hsync /= "none")

Init ==
    /\ tip = "B0"
    /\ bestHdr = "B0"
    /\ i1Stat = "none"
    /\ i2Stat = "none"
    /\ g1Stat = "none"
    /\ p1SyncH = -1
    /\ p2SyncH = -1
    /\ p1InFl = "none"
    /\ p2InFl = "none"
    /\ p1Hsync = "none"
    /\ p1RedownBuf = 0
    /\ p1G1Req = FALSE
    /\ p1SyncStarted = (Mode = "invfork")
    /\ p2SyncStarted = (Mode = "invfork")
    /\ p1Prot = FALSE
    /\ p2Prot = FALSE
    /\ p2Probed = FALSE
    /\ p1Probed = FALSE
    /\ p1Disc = FALSE
    /\ p2Disc = FALSE
    /\ p1Discouraged = FALSE
    /\ p2Discouraged = FALSE
    /\ tryExtraOut = FALSE
    /\ clk = 0
    /\ lastEvt = "none"
    /\ vsQueue = <<>>
    /\ vsActiveKind = "none"
    /\ vsBlkChecked = FALSE
    /\ vsStallTimeout = 2
    /\ vsTipAnnounced = "B0"
    /\ vsTimeoutDecayed = FALSE

P1HdrI1 ==
    /\ Mode = "invfork"
    /\ ~p1Disc
    /\ clk = 0
    /\ i1Stat = "none"
    /\ p1SyncH = -1
    /\ i1Stat' = "hdr"
    /\ bestHdr' = "I1"
    /\ p1SyncH' = 1
    /\ p1InFl' = IF DirectFetch /\ Mut /= "no_direct_fetch" THEN "h1" ELSE p1InFl
    /\ p1Prot' = (p1Prot \/ OB!CanProtectPeer(P1Role /= "block", NProt, MaxProt, 1, TipWork, p1Prot))
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, i2Stat, g1Stat, p2SyncH, p2InFl, p1Hsync, p1RedownBuf, p1G1Req,
                   p1SyncStarted, p2SyncStarted, p1Probed, p1Disc, p2Disc,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

P1HdrI1I2 ==
    /\ Mode = "invfork"
    /\ ~p1Disc
    /\ clk = 0
    /\ i1Stat = "none"
    /\ i2Stat = "none"
    /\ p1SyncH = -1
    /\ i1Stat' = "hdr"
    /\ i2Stat' = "hdr"
    /\ bestHdr' = "I2"
    /\ p1SyncH' = 2
    /\ p1InFl' = IF DirectFetch /\ Mut /= "no_direct_fetch" THEN "h12" ELSE p1InFl
    /\ p1Prot' = (p1Prot \/ OB!CanProtectPeer(P1Role /= "block", NProt, MaxProt, 2, TipWork, p1Prot))
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, g1Stat, p2SyncH, p2InFl, p1Hsync, p1RedownBuf, p1G1Req,
                   p1SyncStarted, p2SyncStarted, p1Probed, p1Disc, p2Disc,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

P2HdrI1I2 ==
    /\ Mode = "invfork"
    /\ ~p2Disc
    /\ clk = 0
    /\ i1Stat = "hdr"
    /\ i2Stat = "none"
    /\ p2SyncH = -1
    /\ i2Stat' = "hdr"
    /\ bestHdr' = "I2"
    /\ p2SyncH' = 2
    /\ p2InFl' = IF DirectFetch /\ Mut /= "no_direct_fetch" THEN (IF BD!InFlightOf(InFlSet, 1) THEN "h2" ELSE "h12") ELSE p2InFl
    /\ p2Prot' = (p2Prot \/ OB!CanProtectPeer(TRUE, NProt, MaxProt, 2, TipWork, p2Prot))
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, tip, i1Stat, g1Stat, p1SyncH, p1InFl, p1Hsync, p1RedownBuf, p1G1Req,
                   p1SyncStarted, p2SyncStarted, p1Prot, p1Probed, p1Disc, p2Disc,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

SendP1 ==
    /\ Mode = "invfork"
    /\ ~p1Disc
    /\ clk = 0
    /\ BD!PeerInFlight(InFlSet, "p1") = {}
    /\ \/ (i1Stat = "hdr" /\ p1SyncH \in {1, 2})
       \/ (i1Stat = "invalid" /\ g1Stat = "hdr" /\ p1SyncH \in {1, 2})
    /\ p1InFl' =
        IF i1Stat = "hdr" THEN
            IF p1SyncH = 1 THEN "h1"
            ELSE IF BD!InFlightOf(InFlSet, 2) THEN "h1"
            ELSE "h12"
        ELSE
            IF p1SyncH = 1 THEN "h1"
            ELSE "none"
    /\ p1G1Req' = (p1G1Req \/ (i1Stat = "invalid" /\ g1Stat = "hdr" /\ p1SyncH = 1))
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p2InFl, p1Hsync, p1RedownBuf, p1SyncStarted, p2SyncStarted, p1Prot,
                   p1Probed, p1Disc, p2Disc, p1Discouraged, p2Discouraged,
                   tryExtraOut, clk, vsVars>>

SendP2 ==
    /\ Mode = "invfork"
    /\ ~p2Disc
    /\ clk = 0
    /\ i1Stat = "hdr"
    /\ i2Stat = "hdr"
    /\ p2SyncH = 2
    /\ BD!PeerInFlight(InFlSet, "p1") = {1}
    /\ BD!PeerInFlight(InFlSet, "p2") = {}
    /\ p2InFl' = "h2"
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted, p1Prot,
                   p1Probed, p1Disc, p2Disc, p1Discouraged, p2Discouraged,
                   tryExtraOut, clk, vsVars>>

P1BlkI1 ==
    /\ Mode = "invfork"
    /\ ~p1Disc
    /\ clk = 0
    /\ i1Stat = "hdr"
    /\ p1InFl \in {"h1", "h12"}
    /\ LET fired == ~WithVs \/ Mut /= "vs_skip_block_checked"
           punish ==
            /\ fired
            /\ Mut /= "skip_i1_punish"
            /\ (P1Role /= "noban" \/ Mut = "noban_discouraged")
       IN
       /\ i1Stat' = "invalid"
       /\ i2Stat' = IF i2Stat = "hdr" THEN (IF Mut = "no_descendant_fail" THEN "hdr" ELSE "invalid") ELSE i2Stat
       /\ bestHdr' = IF g1Stat \in {"hdr", "data"} THEN "G1" ELSE "B0"
       /\ p1InFl' = IF ~punish /\ p1InFl = "h12" /\ Mut /= "fix_purge_invalid_inflight" THEN "h2" ELSE "none"
       /\ p2InFl' = IF Mut = "fix_purge_invalid_inflight" /\ i2Stat = "hdr" THEN "none" ELSE p2InFl
       /\ p1Disc' = punish
       /\ p1Discouraged' = punish
       /\ p1SyncStarted' = IF punish THEN FALSE ELSE p1SyncStarted
       /\ p1SyncH' = IF punish THEN -1 ELSE p1SyncH
       /\ p1Prot' = IF punish THEN FALSE ELSE IF Mut = "fix_protect_invalid" THEN FALSE ELSE p1Prot
       /\ p1Probed' = IF punish THEN FALSE ELSE p1Probed
       /\ p1G1Req' = IF punish THEN FALSE ELSE p1G1Req
       /\ lastEvt' = "bad_blk_i1"
       /\ vsBlkChecked' = IF WithVs THEN fired ELSE vsBlkChecked
       /\ UNCHANGED <<p2Probed, p2Prot, tip, g1Stat, p2SyncH, p1Hsync, p1RedownBuf, p2SyncStarted,
                      p2Disc, p2Discouraged, tryExtraOut, clk,
                      vsQueue, vsActiveKind, vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

P2BlkI1 ==
    /\ Mode = "invfork"
    /\ ~p2Disc
    /\ clk = 0
    /\ i1Stat = "hdr"
    /\ (p1InFl = "none" \/ DirectFetch)
    /\ p2InFl = "none"
    /\ LET fired == ~WithVs \/ Mut /= "vs_skip_block_checked"
           punish == fired /\ Mut /= "skip_i1_punish"
       IN
       /\ i1Stat' = "invalid"
       /\ i2Stat' = IF i2Stat = "hdr" THEN (IF Mut = "no_descendant_fail" THEN "hdr" ELSE "invalid") ELSE i2Stat
       /\ bestHdr' = IF g1Stat \in {"hdr", "data"} THEN "G1" ELSE "B0"
       /\ p1Prot' = IF Mut = "fix_protect_invalid" /\ p1SyncH \in {1, 2} THEN FALSE ELSE p1Prot
       /\ p2Disc' = punish
       /\ p2Discouraged' = punish
       /\ p2SyncStarted' = IF punish THEN FALSE ELSE p2SyncStarted
       /\ p2SyncH' = IF punish THEN -1 ELSE p2SyncH
       /\ p2Prot' = IF punish THEN FALSE ELSE p2Prot
       /\ lastEvt' = "bad_blk_i1"
       /\ vsBlkChecked' = IF WithVs THEN fired ELSE vsBlkChecked
       /\ UNCHANGED <<p2Probed, tip, g1Stat, p1SyncH, p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req,
                      p1SyncStarted, p1Probed, p1Disc, p1Discouraged,
                      tryExtraOut, clk,
                      vsQueue, vsActiveKind, vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

P2BlkI2 ==
    /\ Mode = "invfork"
    /\ ~p2Disc
    /\ clk = 0
    /\ i2Stat = "invalid"
    /\ p2InFl = "h2"
    /\ p2InFl' = "none"
    /\ p2Disc' = TRUE
    /\ p2Discouraged' = TRUE
    /\ p2SyncStarted' = FALSE
    /\ p2SyncH' = -1
    /\ p2Prot' = FALSE
    /\ lastEvt' = "cached_invalid_i2"
    /\ vsBlkChecked' = IF WithVs THEN TRUE ELSE vsBlkChecked
    /\ UNCHANGED <<p2Probed, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p1InFl,
                   p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p1Prot, p1Probed, p1Disc,
                   p1Discouraged, tryExtraOut, clk,
                   vsQueue, vsActiveKind, vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

P1HdrG1 ==
    /\ Mode = "invfork"
    /\ ~p1Disc
    /\ clk = 0
    /\ i1Stat = "invalid"
    /\ g1Stat = "none"
    /\ LET df == DirectFetch /\ Mut /= "no_direct_fetch"
           newSyncH ==
            IF p1SyncH = 2 THEN (IF Mut = "fix_avail_invalid" THEN 1 ELSE 2)
            ELSE 1
       IN
       /\ g1Stat' = "hdr"
       /\ bestHdr' = "G1"
       /\ p1SyncH' = newSyncH
       /\ p1InFl' = IF df THEN (IF p1InFl = "h2" THEN "h12" ELSE IF p1InFl = "none" THEN "h1" ELSE p1InFl) ELSE p1InFl
       /\ p1G1Req' = (p1G1Req \/ df)
       /\ p1Prot' = IF OB!CanProtectPeer(P1Role /= "block", NProt, MaxProt, 1, TipWork, p1Prot) /\ ~(Mut = "fix_protect_invalid" /\ newSyncH = 2 /\ i2Stat = "invalid") THEN TRUE ELSE p1Prot
       /\ lastEvt' = "none"
       /\ UNCHANGED <<p2Probed, p2Prot, tip, i1Stat, i2Stat, p2SyncH, p2InFl, p1Hsync, p1RedownBuf,
                      p1SyncStarted, p2SyncStarted, p1Probed, p1Disc, p2Disc,
                      p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

ConnectG1 ==
    /\ Mode = "invfork"
    /\ clk = 0
    /\ tip = "B0"
    /\ i1Stat = "invalid"
    /\ g1Stat \in {"none", "hdr"}
    /\ p1InFl = "none"
    /\ p2InFl = "none"
    /\ tip' = "G1"
    /\ g1Stat' = "data"
    /\ bestHdr' = "G1"
    /\ p1G1Req' = FALSE
    /\ lastEvt' = "none"
    /\ vsBlkChecked' = IF WithVs THEN TRUE ELSE vsBlkChecked
    /\ vsQueue' =
        IF WithVs THEN
            LET q1 == VS!VsEnqueue(vsQueue, "BlockConnected")
            IN IF HasVsKind("UpdatedBlockTip") THEN q1 ELSE VS!VsEnqueue(q1, "UpdatedBlockTip")
        ELSE vsQueue
    /\ UNCHANGED <<p2Probed, p2Prot, i1Stat, i2Stat, p1SyncH, p2SyncH, p1InFl, p2InFl, p1Hsync, p1RedownBuf,
                   p1SyncStarted, p2SyncStarted, p1Prot, p1Probed, p1Disc, p2Disc,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk,
                   vsActiveKind, vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

TickStale ==
    /\ Mode = "invfork"
    /\ clk < 3
    /\ i1Stat = "invalid"
    /\ ~tryExtraOut
    /\ p1InFl = "none"
    /\ p2InFl = "none"
    /\ clk' = 3
    /\ tryExtraOut' = TRUE
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted,
                   p1Prot, p1Probed, p1Disc, p2Disc, p1Discouraged, p2Discouraged, vsVars>>

DlTimeout ==
    /\ Mode = "invfork"
    /\ Mut /= "no_dl_timeout"
    /\ clk = 0
    /\ \/ BD!CanDlTimeout(PeerConn, InFlSet, "p1")
       \/ BD!CanDlTimeout(PeerConn, InFlSet, "p2")
    /\ LET out1 == BD!CanDlTimeout(PeerConn, InFlSet, "p1")
           out2 == BD!CanDlTimeout(PeerConn, InFlSet, "p2")
           fetch1 == ~out1 /\ out2 /\ ~p1Disc /\ p1InFl = "none" /\ g1Stat = "hdr" /\ p1SyncH = 1
           fetch2 == out1 /\ ~out2 /\ ~p2Disc /\ p2SyncH = 2 /\ i1Stat = "hdr"
       IN
       /\ p1InFl' = IF out1 THEN "none" ELSE IF fetch1 THEN "h1" ELSE p1InFl
       /\ p1Disc' = (p1Disc \/ out1)
       /\ p1SyncStarted' = IF out1 THEN FALSE ELSE p1SyncStarted
       /\ p1SyncH' = IF out1 THEN -1 ELSE p1SyncH
       /\ p1Prot' = IF out1 THEN FALSE ELSE p1Prot
       /\ p1Probed' = IF out1 THEN FALSE ELSE p1Probed
       /\ p1G1Req' = IF out1 THEN FALSE ELSE IF fetch1 THEN TRUE ELSE p1G1Req
       /\ p2InFl' = IF out2 THEN "none" ELSE IF fetch2 THEN "h12" ELSE p2InFl
       /\ p2Disc' = (p2Disc \/ out2)
       /\ p2SyncStarted' = IF out2 THEN FALSE ELSE p2SyncStarted
       /\ p2SyncH' = IF out2 THEN -1 ELSE p2SyncH
       /\ p2Prot' = IF out2 THEN FALSE ELSE p2Prot
       /\ p2Probed' = IF out2 THEN FALSE ELSE p2Probed
    /\ lastEvt' = "none"
    /\ UNCHANGED <<tip, bestHdr, i1Stat, i2Stat, g1Stat, p1Hsync, p1RedownBuf,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

VsPeerStall ==
    /\ WithVs
    /\ Mode = "invfork"
    /\ clk = 0
    /\ BD!CanDlTimeout(PeerConn, InFlSet, "p1")
    /\ p1InFl' = "none"
    /\ p1Disc' = TRUE
    /\ p1SyncStarted' = FALSE
    /\ p1SyncH' = -1
    /\ p1Prot' = FALSE
    /\ p1Probed' = FALSE
    /\ p1G1Req' = FALSE
    /\ lastEvt' = "none"
    /\ vsStallTimeout' = IF 2 * vsStallTimeout > 8 THEN 8 ELSE 2 * vsStallTimeout
    /\ UNCHANGED <<p2Prot, p2Probed, tip, bestHdr, i1Stat, i2Stat, g1Stat, p2SyncH, p2InFl, p1Hsync, p1RedownBuf,
                   p2SyncStarted, p2Disc, p1Discouraged, p2Discouraged, tryExtraOut, clk,
                   vsQueue, vsActiveKind, vsBlkChecked, vsTipAnnounced, vsTimeoutDecayed>>

StartSyncP1 ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ HS!CanStartSyncPeer(p1SyncStarted, (IF p1SyncStarted THEN 1 ELSE 0) + (IF p2SyncStarted THEN 1 ELSE 0), FALSE)
    /\ clk = 0
    /\ p1SyncStarted' = TRUE
    /\ lastEvt' = "sync_p1"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req, p2SyncStarted, p1Prot, p1Probed,
                   p1Disc, p2Disc, p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

TrySyncP2 ==
    /\ Mode = "hsync"
    /\ ~p2Disc
    /\ ~p2SyncStarted
    /\ (p1SyncStarted \/ p1Disc)
    /\ clk = 0
    /\ p2SyncStarted' = HS!CanStartSyncPeer(p2SyncStarted, IF p1SyncStarted THEN 1 ELSE 0, FALSE)
    /\ lastEvt' = IF ~p1SyncStarted THEN "sync_p2" ELSE "sync_p2_blocked"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p1Prot, p1Probed,
                   p1Disc, p2Disc, p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

P1Presync1 ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ P1Role /= "noban"
    /\ p1SyncStarted
    /\ p1Hsync = "none"
    /\ bestHdr = "B0"
    /\ clk = 0
    /\ IF Mut = "presync_accepts_early" THEN
          /\ p1Hsync' = "none"
          /\ bestHdr' = "H2"
          /\ p1SyncH' = 2
       ELSE
          /\ p1Hsync' = "presync"
          /\ bestHdr' = "B0"
          /\ p1SyncH' = -1
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, i1Stat, i2Stat, g1Stat, p2SyncH, p1InFl, p2InFl,
                   p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted, p1Prot, p1Probed, p1Disc, p2Disc,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

P1Presync2 ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ p1Hsync = "presync"
    /\ clk \in {0, 1}
    /\ p1Hsync' = "redownload"
    /\ p1RedownBuf' = 0
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1G1Req, p1SyncStarted, p2SyncStarted, p1Prot, p1Probed,
                   p1Disc, p2Disc, p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

P1Redown1 ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ p1Hsync = "redownload"
    /\ p1RedownBuf = 0
    /\ clk = 0
    /\ p1RedownBuf' = 1
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1Hsync, p1G1Req, p1SyncStarted, p2SyncStarted,
                   p1Prot, p1Probed, p1Disc, p2Disc, p1Discouraged, p2Discouraged,
                   tryExtraOut, clk, vsVars>>

P1Redown2 ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ p1Hsync = "redownload"
    /\ p1RedownBuf = 1
    /\ clk = 0
    /\ p1Hsync' = "none"
    /\ p1RedownBuf' = 0
    /\ bestHdr' = "H5"
    /\ p1SyncH' = 4
    /\ p1Prot' = (p1Prot \/ OB!CanProtectPeer(P1Role /= "block", NProt, MaxProt, 4, TipWork, p1Prot))
    /\ lastEvt' = "hsync_done"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, i1Stat, i2Stat, g1Stat, p2SyncH, p1InFl, p2InFl,
                   p1G1Req, p1SyncStarted, p2SyncStarted, p1Probed, p1Disc, p2Disc,
                   p1Discouraged, p2Discouraged, tryExtraOut, clk, vsVars>>

P1LowWorkShort ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ p1SyncStarted
    /\ p1Hsync \in {"none", "presync"}
    /\ bestHdr = "B0"
    /\ clk = 0
    /\ IF P1Role = "noban" THEN
          /\ bestHdr' = "H2"
          /\ p1SyncH' = -1
          /\ p1Hsync' = "none"
          /\ p1Disc' = TRUE
          /\ p1SyncStarted' = FALSE
          /\ lastEvt' = "low_work_disc"
       ELSE
          /\ bestHdr' = "B0"
          /\ p1SyncH' = -1
          /\ p1Hsync' = "none"
          /\ p1Disc' = (Mut = "fix_lowwork_disconnect")
          /\ p1SyncStarted' = IF Mut = "fix_lowwork_disconnect" THEN FALSE ELSE p1SyncStarted
          /\ lastEvt' = IF p1Hsync = "presync" THEN "presync_aborted" ELSE "low_work_ignored"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, i1Stat, i2Stat, g1Stat, p2SyncH, p1InFl, p2InFl,
                   p1RedownBuf, p1G1Req, p2SyncStarted, p1Prot, p1Probed, p2Disc, p1Discouraged,
                   p2Discouraged, tryExtraOut, clk, vsVars>>

P1RogueReply ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ p1Hsync = "presync"
    /\ p1Probed
    /\ clk = 1
    /\ p1Hsync' = "regressed"
    /\ lastEvt' = "rogue_abort"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted, p1Prot,
                   p1Probed, p1Disc, p2Disc, p1Discouraged, p2Discouraged,
                   tryExtraOut, clk, vsVars>>

P2Behind == OB!ChainSyncBehind(p2SyncH, TipWork)

P2Evictable == "p2" \in OB!EvictableSet(ObSt, ObProt) /\ p2SyncStarted /\ P2Behind

Tick20m ==
    /\ ~(Mode = "hsync" /\ HsyncTimeoutFirst)
    /\ ~p1Disc
    /\ p1SyncStarted
    /\ ~p1Probed
    /\ clk = 0
    /\ p1InFl = "none"
    /\ p2InFl = "none"
    /\ ~(i1Stat = "hdr" /\ p1SyncH \in {1, 2})
    /\ ~(i1Stat = "hdr" /\ p2SyncH = 2 /\ ~p2Disc)
    /\ ~(g1Stat = "hdr" /\ p1SyncH = 1)
    /\ p1SyncH /= 4
    /\ LET willProbe == ("p1" \in OB!EvictableSet(ObSt, ObProt)) /\ P1Behind /\ Mut \notin {"lagging_not_evicted", "no_evict_or_hsync_timeout"}
           willProbe2 == P2Evictable /\ ~p2Probed
       IN
       /\ clk' = 1
       /\ p1Probed' = willProbe
       /\ p2Probed' = (p2Probed \/ willProbe2)
       /\ lastEvt' = IF willProbe THEN "evict_probe" ELSE "none"
       /\ UNCHANGED <<p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                      p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted,
                      p1Prot, p1Disc, p2Disc, p1Discouraged, p2Discouraged, tryExtraOut, vsVars>>

Tick2m ==
    /\ ~p1Disc
    /\ clk = 1
    /\ p1InFl = "none"
    /\ p2InFl = "none"
    /\ LET willDisc == p1Probed /\ ("p1" \in OB!EvictableSet(ObSt, ObProt)) /\ P1Behind /\ Mut \notin {"lagging_not_evicted", "no_evict_or_hsync_timeout"}
           willDisc2 == p2Probed /\ P2Evictable
           start2 == ~p2Disc /\ ~willDisc2 /\ HS!CanStartSyncPeer(p2SyncStarted, IF p1SyncStarted /\ ~willDisc THEN 1 ELSE 0, FALSE)
       IN
       /\ clk' = 2
       /\ p1Disc' = willDisc
       /\ p1SyncStarted' = IF willDisc THEN FALSE ELSE p1SyncStarted
       /\ p1Hsync' = IF willDisc THEN "none" ELSE p1Hsync
       /\ p1RedownBuf' = IF willDisc THEN 0 ELSE p1RedownBuf
       /\ p1G1Req' = IF willDisc THEN FALSE ELSE p1G1Req
       /\ p1Probed' = IF willDisc THEN FALSE ELSE p1Probed
       /\ p1SyncH' = IF willDisc THEN -1 ELSE p1SyncH
       /\ p2Disc' = (p2Disc \/ willDisc2)
       /\ p2SyncStarted' = IF willDisc2 THEN FALSE ELSE IF start2 THEN TRUE ELSE p2SyncStarted
       /\ p2Probed' = IF willDisc2 THEN FALSE ELSE p2Probed
       /\ p2SyncH' = IF willDisc2 THEN -1 ELSE p2SyncH
       /\ lastEvt' = IF willDisc THEN "evict_disc" ELSE "none"
       /\ UNCHANGED <<p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat,
                      p1InFl, p2InFl, p1Prot,
                      p1Discouraged, p2Discouraged, tryExtraOut, vsVars>>

TickHsyncTimeout ==
    /\ Mode = "hsync"
    /\ ~p1Disc
    /\ p1SyncStarted
    /\ ~p2Disc
    /\ ~p2SyncStarted
    /\ (IF HsyncTimeoutFirst THEN clk = 0 ELSE clk = 2)
    /\ LET willTimeout == Mut \notin {"no_hsync_timeout", "no_evict_or_hsync_timeout"}
           isNoban == P1Role = "noban"
       IN
       /\ clk' = 3
       /\ p1Disc' = (willTimeout /\ ~isNoban)
       /\ p1SyncStarted' = IF willTimeout THEN FALSE ELSE p1SyncStarted
       /\ p1Hsync' = IF willTimeout /\ ~isNoban THEN "none" ELSE p1Hsync
       /\ p1RedownBuf' = IF willTimeout /\ ~isNoban THEN 0 ELSE p1RedownBuf
       /\ p1Prot' = IF willTimeout /\ ~isNoban THEN FALSE ELSE p1Prot
       /\ p1Probed' = IF willTimeout /\ ~isNoban THEN FALSE ELSE p1Probed
       /\ p1SyncH' = IF willTimeout /\ ~isNoban THEN -1 ELSE p1SyncH
       /\ p2SyncStarted' = willTimeout
       /\ lastEvt' = IF ~willTimeout THEN "none" ELSE IF isNoban THEN "hsync_timeout_noban" ELSE "hsync_timeout_disc"
       /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat,
                      p2SyncH, p1InFl, p2InFl, p1G1Req, p2Disc, p1Discouraged, p2Discouraged,
                      tryExtraOut, vsVars>>

VsDispatchStart ==
    /\ WithVs
    /\ vsActiveKind = "none"
    /\ VS!VsQueueLen(vsQueue) > 0
    /\ vsActiveKind' = VS!VsHead(vsQueue)
    /\ vsQueue' = VS!VsDequeue(vsQueue)
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted,
                   p1Prot, p1Probed, p1Disc, p2Disc, p1Discouraged,
                   p2Discouraged, tryExtraOut, clk,
                   vsBlkChecked, vsStallTimeout, vsTipAnnounced, vsTimeoutDecayed>>

VsDispatchFinish ==
    /\ WithVs
    /\ vsActiveKind /= "none"
    /\ vsActiveKind' = "none"
    /\ vsStallTimeout' =
        IF vsActiveKind = "BlockConnected"
        THEN DecayStallTimeout(vsStallTimeout)
        ELSE vsStallTimeout
    /\ vsTimeoutDecayed' =
        IF vsActiveKind = "BlockConnected" /\ vsStallTimeout > 2
        THEN TRUE
        ELSE vsTimeoutDecayed
    /\ vsTipAnnounced' =
        IF vsActiveKind = "UpdatedBlockTip"
        THEN tip
        ELSE vsTipAnnounced
    /\ lastEvt' = "none"
    /\ UNCHANGED <<p2Probed, p2Prot, tip, bestHdr, i1Stat, i2Stat, g1Stat, p1SyncH, p2SyncH,
                   p1InFl, p2InFl, p1Hsync, p1RedownBuf, p1G1Req, p1SyncStarted, p2SyncStarted,
                   p1Prot, p1Probed, p1Disc, p2Disc, p1Discouraged,
                   p2Discouraged, tryExtraOut, clk,
                   vsQueue, vsBlkChecked>>

Next ==
    \/ P1HdrI1
    \/ P1HdrI1I2
    \/ P2HdrI1I2
    \/ SendP1
    \/ SendP2
    \/ P1BlkI1
    \/ P2BlkI1
    \/ P2BlkI2
    \/ P1HdrG1
    \/ ConnectG1
    \/ TickStale
    \/ DlTimeout
    \/ VsPeerStall
    \/ StartSyncP1
    \/ TrySyncP2
    \/ P1Presync1
    \/ P1Presync2
    \/ P1Redown1
    \/ P1Redown2
    \/ P1LowWorkShort
    \/ P1RogueReply
    \/ Tick20m
    \/ Tick2m
    \/ TickHsyncTimeout
    \/ VsDispatchStart
    \/ VsDispatchFinish

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(StartSyncP1)
    /\ WF_vars(TrySyncP2)
    /\ WF_vars(DlTimeout)
    /\ WF_vars(TickStale)
    /\ WF_vars(Tick20m)
    /\ WF_vars(Tick2m)
    /\ WF_vars(TickHsyncTimeout)
    /\ WF_vars(VsDispatchStart)
    /\ WF_vars(VsDispatchFinish)

TypeOK ==
    /\ tip \in {"B0", "G1"}
    /\ bestHdr \in {"B0", "I1", "I2", "G1", "H2", "H5"}
    /\ i1Stat \in {"none", "hdr", "invalid"}
    /\ i2Stat \in {"none", "hdr", "invalid"}
    /\ g1Stat \in {"none", "hdr", "data"}
    /\ p1SyncH \in {-1, 1, 2, 4}
    /\ p2SyncH \in {-1, 2}
    /\ p1InFl \in {"none", "h1", "h2", "h12"}
    /\ p2InFl \in {"none", "h1", "h2", "h12"}
    /\ p1Hsync \in {"none", "presync", "regressed", "redownload"}
    /\ p1RedownBuf \in {0, 1}
    /\ p1G1Req \in BOOLEAN
    /\ p1SyncStarted \in BOOLEAN
    /\ p2SyncStarted \in BOOLEAN
    /\ p1Prot \in BOOLEAN
    /\ p2Prot \in BOOLEAN
    /\ p2Probed \in BOOLEAN
    /\ p1Probed \in BOOLEAN
    /\ p1Disc \in BOOLEAN
    /\ p2Disc \in BOOLEAN
    /\ p1Discouraged \in BOOLEAN
    /\ p2Discouraged \in BOOLEAN
    /\ tryExtraOut \in BOOLEAN
    /\ clk \in 0..3
    /\ lastEvt \in {"none", "sync_p1", "sync_p2", "sync_p2_blocked",
                    "low_work_ignored", "presync_aborted", "rogue_abort",
                    "low_work_disc", "hsync_done", "evict_probe", "evict_disc",
                    "hsync_timeout_disc", "hsync_timeout_noban",
                    "bad_blk_i1", "cached_invalid_i2"}
    /\ \A i \in 1..Len(vsQueue) : vsQueue[i] \in {"BlockConnected", "UpdatedBlockTip"}
    /\ Len(vsQueue) <= 2
    /\ vsActiveKind \in {"none", "BlockConnected", "UpdatedBlockTip"}
    /\ vsBlkChecked \in BOOLEAN
    /\ vsStallTimeout \in {2, 3, 4, 5, 6, 8}
    /\ vsTipAnnounced \in {"B0", "G1"}
    /\ vsTimeoutDecayed \in BOOLEAN

ComponentInvs ==
    /\ BD!AbsTypeOK
    /\ BD!AbsInFlightConnected
    /\ BD!AbsNoHaveInFlight
    /\ BD!AbsParLimit
    /\ HS!AbsTypeOK
    /\ OB!AbsTypeOK
    /\ OB!AbsProtectedNotEvicted
    /\ VS!AbsTypeOK

VsBlockCheckedFired ==
    (WithVs /\ lastEvt \in {"bad_blk_i1", "cached_invalid_i2"}) => vsBlkChecked

VsTimeoutDecayDecoupled ==
    /\ (HasVsKind("BlockConnected") \/ vsActiveKind = "BlockConnected") => (~vsTimeoutDecayed /\ vsTipAnnounced = "B0")
    /\ vsTimeoutDecayed => (tip = "G1" /\ ~HasVsKind("BlockConnected") /\ vsActiveKind /= "BlockConnected")
    /\ vsStallTimeout >= 2 /\ vsStallTimeout <= 8

VsUpdatedTipCoalesced ==
    /\ CountVsKind("UpdatedBlockTip") + (IF vsActiveKind = "UpdatedBlockTip" THEN 1 ELSE 0) <= 1
    /\ (vsTipAnnounced = "G1") => (tip = "G1" /\ ~HasVsKind("BlockConnected") /\ vsActiveKind /= "BlockConnected")

DescendantInvalidated ==
    (i1Stat = "invalid" /\ i2Stat /= "none") => (i2Stat = "invalid")

BestHeaderNeverInvalid ==
    /\ (i1Stat = "invalid") => (bestHdr /= "I1")
    /\ (i2Stat = "invalid") => (bestHdr /= "I2")

NoBanNeverDiscouraged ==
    (P1Role = "noban") => ~p1Discouraged

BadI1SenderPunished ==
    (lastEvt = "bad_blk_i1") =>
        (p2Disc \/ p1Disc \/ P1Role = "noban")

LowWorkPresyncNoBlockIndex ==
    (Mode = "hsync" /\ P1Role /= "noban" /\ p1Hsync = "none" /\ bestHdr /= "B0") => (bestHdr = "H5")

LaggingUnprotectedPeerEvicted ==
    (clk = 2 /\ ~p1Prot /\ p1SyncH = -1 /\ p1Hsync = "none" /\ p1SyncStarted) => p1Disc

BlockRelayNeverProtected ==
    (P1Role = "block") => ~p1Prot

DisconnectedPeerClean ==
    /\ BD!InFlightConnectedOk(PeerConn, InFlSet)
    /\ p1Disc => (~p1SyncStarted /\ p1Hsync = "none" /\ ~p1Prot /\ ~p1Probed)
    /\ p2Disc => (~p2SyncStarted /\ ~p2Prot /\ ~p2Probed)

ValidAnnouncedBlockDownloadable ==
    ~(Mode = "invfork" /\ ~p1Disc /\ i1Stat = "invalid" /\ g1Stat = "hdr" /\ p1SyncH = 2 /\ ~p1G1Req)

InvalidChainPeerEvicted ==
    (Mode = "invfork" /\ P1Role = "block" /\ clk = 2 /\ p1SyncH = 2 /\ i2Stat = "invalid" /\ tip = "G1") => p1Disc

ProtectedPeerHasValidChain ==
    (Mode = "invfork" /\ p1Prot) => ~(p1SyncH = 2 /\ i2Stat = "invalid")

ActiveHeadersSyncNotEvicted ==
    (Mode = "hsync" /\ p1Hsync /= "none") => ~p1Probed

NoInvalidBlockInFlight ==
    (i2Stat = "invalid") => (p2InFl = "none")

StaleTipNotSuppressed ==
    (Mode = "invfork" /\ clk = 3 /\ i1Stat = "invalid" /\ p1InFl = "none") => tryExtraOut

LowWorkPeerDisconnectedInIBD ==
    (lastEvt \in {"low_work_ignored", "presync_aborted"}) => (p1Disc /\ ~p1SyncStarted)

WNoBug1PoisonedAvail == ~(Mode = "invfork" /\ ~p1Disc /\ i1Stat = "invalid" /\ g1Stat = "hdr" /\ p1SyncH = 2 /\ ~p1G1Req)
WNoBug2aInvalidEvictBypass == ~(Mode = "invfork" /\ P1Role = "block" /\ clk = 2 /\ i2Stat = "invalid" /\ tip = "G1" /\ ~p1Disc)
WNoInvalidProtectKept == ~(Mode = "invfork" /\ P1Role = "full" /\ p1Prot /\ i2Stat = "invalid" /\ tip = "G1")
WNoBug3PresyncEvict == ~(Mode = "hsync" /\ p1Hsync = "regressed" /\ p1Probed)
WNoBug3RedownProbe == ~(Mode = "hsync" /\ p1Hsync = "redownload" /\ p1Probed)
WNoCachedInvalidPunish == ~(Mode = "invfork" /\ lastEvt = "cached_invalid_i2" /\ p2Discouraged)
WNoLowWorkStarvesP2 == ~(Mode = "hsync" /\ lastEvt = "sync_p2_blocked" /\ ~p2SyncStarted /\ ~p1Disc /\ p1Hsync = "none")
WNoHsyncComplete == ~(Mode = "hsync" /\ lastEvt = "hsync_done" /\ bestHdr = "H5" /\ p1SyncH = 4)
WNoNoBanLowWorkDisc == ~(Mode = "hsync" /\ P1Role = "noban" /\ lastEvt = "sync_p2" /\ p2SyncStarted /\ p1Disc /\ ~p1Discouraged)
WNoVsTimeoutDecay == ~(vsTimeoutDecayed /\ vsStallTimeout = 3 /\ tip = "G1")

HsyncEventuallyProgresses ==
    <>(bestHdr = "H5" \/ (p1Disc /\ p2SyncStarted))

InFlightEventuallyClears ==
    (p1InFl /= "none" \/ p2InFl /= "none") ~> (p1InFl = "none" /\ p2InFl = "none")

StaleTipTriggersExtra ==
    (i1Stat = "invalid" /\ tip = "B0") ~> (tip = "G1" \/ tryExtraOut)

VsQueueDrains ==
    (Len(vsQueue) > 0 \/ vsActiveKind /= "none") ~> (Len(vsQueue) = 0 /\ vsActiveKind = "none")

TipEventuallyAnnounced ==
    (tip = "G1") ~> (vsTipAnnounced = "G1")
====
