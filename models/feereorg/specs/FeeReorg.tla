---- MODULE FeeReorg ----
EXTENDS Naturals, Integers, Sequences, FiniteSets

CONSTANTS Mode, Mut

AllTxs == {"M", "A", "C", "Z", "H", "R1", "R2", "tp", "tc1", "tc2"}
TrucSet == {"tp", "tc1", "tc2"}

TxIn == [t \in AllTxs |->
    CASE t = "M"            -> {"in_m"}
      [] t = "A"            -> {"in_a"}
      [] t = "C"            -> {"out_a"}
      [] t = "Z"            -> {"in_z"}
      [] t = "H"            -> {"in_h"}
      [] t \in {"R1", "R2"} -> {"in_r"}
      [] t = "tp"           -> {"in_tp"}
      [] t = "tc1"          -> {"out_tp1"}
      [] OTHER              -> {"out_tp2"}]

TxOut == [t \in AllTxs |->
    CASE t = "A"   -> {"out_a"}
      [] t = "tp"  -> {"out_tp1", "out_tp2"}
      [] t = "M"   -> {"out_m"}
      [] t = "C"   -> {"out_c"}
      [] t = "Z"   -> {"out_z"}
      [] t = "H"   -> {"out_h"}
      [] t = "R1"  -> {"out_r1"}
      [] t = "R2"  -> {"out_r2"}
      [] t = "tc1" -> {"out_tc1"}
      [] OTHER     -> {"out_tc2"}]

TxSize == [t \in AllTxs |-> 200]

ChainN == 10
ChainPar == [b \in 0..9 |->
    CASE b = 3 -> 2
      [] b = 5 -> 4
      [] b = 7 -> 6
      [] b = 9 -> 8
      [] OTHER -> 0]
ChainW == [b \in 0..9 |-> 1]

VARIABLES tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
          txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
          mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
          txZPrio, txZInMp, txZTracked, zeroFeerateRec,
          txHInMp, txHTracked, txHDeprio, txHFail,
          txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
          tpInMp, tc1InMp, tc2InMp, pkgAnyTracked, lastRes,
          vsQueue, vsIbd, vsIbdBlocks, vsDeliveredSeq,
          vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
          vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
          vsRpcSawPending

vsVars == <<vsQueue, vsIbd, vsIbdBlocks, vsDeliveredSeq,
            vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
            vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
            vsRpcSawPending>>

legacyUnusedInVs == <<txMFail, txAInMp, txATracked, txAConf, mpPersistOk,
                      txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                      txHInMp, txHTracked, txHDeprio, txHFail,
                      tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>

vars == <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
          txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
          mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
          txZPrio, txZInMp, txZTracked, zeroFeerateRec,
          txHInMp, txHTracked, txHDeprio, txHFail,
          txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
          tpInMp, tc1InMp, tc2InMp, pkgAnyTracked, lastRes,
          vsQueue, vsIbd, vsIbdBlocks, vsDeliveredSeq,
          vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
          vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
          vsRpcSawPending>>

VsSubSet == {"fee_est"}

VsAsyncKindSet == {
    "TxAdded_M",
    "TxAdded_C",
    "TxAdded_R1",
    "TxAdded_R2",
    "TxRemoved_REPLACED_R1",
    "TxRemoved_CONFLICT_C",
    "TxRemoved_REORG_R2",
    "MempoolRemovedForBlock_1",
    "MempoolRemovedForBlock_2",
    "BlockConnected_1",
    "BlockConnected_2",
    "SyncBarrier"
}

VsSyncKindSet == {"ActiveTipChange"}

VsLimitThreshVal == 10

HasKindInQ(q, k) == \E i \in 1..Len(q) : q[i] = k

MpSet ==
    (IF txMInMp THEN {"M"} ELSE {})
    \cup (IF txAInMp THEN {"A"} ELSE {})
    \cup (IF txCInMp THEN {"C"} ELSE {})
    \cup (IF txZInMp THEN {"Z"} ELSE {})
    \cup (IF txHInMp THEN {"H"} ELSE {})
    \cup (IF txR1InMp THEN {"R1"} ELSE {})
    \cup (IF txR2InMp THEN {"R2"} ELSE {})
    \cup (IF tpInMp THEN {"tp"} ELSE {})
    \cup (IF tc1InMp THEN {"tc1"} ELSE {})
    \cup (IF tc2InMp THEN {"tc2"} ELSE {})

MpDeps(P) == {<<a, b>> \in P \X P : TxOut[a] \cap TxIn[b] # {}}

DeltaMap == [t \in AllTxs |->
    CASE t = "Z" -> (IF txZPrio THEN 1000 ELSE 0)
      [] t = "H" -> (IF txHDeprio THEN -1000 ELSE 0)
      [] OTHER   -> 0]

HeavyTxKWU == 373
SmallTxKWU == 1
AltTxKWU == 2
MempoolHealthWindowBlocks == 6
MinRepresentativeWindowKWU == 4000

MinedStats(h, rem, wt) == [h |-> h, rem |-> rem, wt |-> wt]

InitWindow == [i \in 1..5 |-> MinedStats(i - 5, 2 * HeavyTxKWU, 2 * HeavyTxKWU)]

RECURSIVE KeepBelow(_, _)
KeepBelow(win, h) ==
    IF win = <<>> \/ Head(win).h >= h THEN <<>>
    ELSE <<Head(win)>> \o KeepBelow(Tail(win), h)

AddMinedBlockStats(win, st) ==
    LET kept == KeepBelow(win, st.h)
        cont == IF kept /= <<>> /\ kept[Len(kept)].h + 1 /= st.h THEN <<>> ELSE kept
        capped == IF Len(cont) = MempoolHealthWindowBlocks THEN Tail(cont) ELSE cont
    IN Append(capped, st)

RECURSIVE SumWin(_, _)
SumWin(win, f) ==
    IF win = <<>> THEN 0
    ELSE (IF f = "wt" THEN Head(win).wt ELSE Head(win).rem) + SumWin(Tail(win), f)

MempoolHealth(win) ==
    IF Len(win) < MempoolHealthWindowBlocks THEN "insuff"
    ELSE IF SumWin(win, "wt") < MinRepresentativeWindowKWU THEN "healthy"
    ELSE IF 4 * SumWin(win, "rem") >= 3 * SumWin(win, "wt") THEN "healthy"
    ELSE "low_cov"

VsExpectedEstH ==
    IF tip = "pol2" /\ 2 \notin vsIbdBlocks THEN 2
    ELSE IF tip \in {"pol1", "pol2"} /\ 1 \notin vsIbdBlocks THEN 1
    ELSE 0

VsPendingEstCbs(q) ==
    Cardinality({i \in 1..Len(q) : q[i] \notin {"BlockConnected_1", "BlockConnected_2", "SyncBarrier"}})

VsEnqueuedSeq == vsDeliveredSeq + VsPendingEstCbs(vsQueue)

PolicyBlockKWU ==
    SmallTxKWU * Cardinality({t \in {"Z", "H", "R1", "R2", "tp", "tc1", "tc2"} : t \in MpSet})

TipId ==
    CASE tip = "base"     -> 0
      [] tip = "base_inv" -> 0
      [] tip = "blkA1"    -> 1
      [] tip = "blkB1"    -> 2
      [] tip = "blkB2"    -> 3
      [] tip = "blkC2"    -> 5
      [] tip = "blkE2"    -> 7
      [] tip = "pol1"     -> 8
      [] OTHER            -> 9

FE == INSTANCE FeeEstimator_If WITH
    TxIds <- {"M", "A", "C", "Z", "H", "R1", "R2"},
    ShortScale <- 1,
    absBestH <- estBestH,
    absTracked <- (IF txMTracked THEN {"M"} ELSE {})
        \cup (IF txATracked THEN {"A"} ELSE {})
        \cup (IF txCTracked THEN {"C"} ELSE {})
        \cup (IF txZTracked THEN {"Z"} ELSE {})
        \cup (IF txHTracked THEN {"H"} ELSE {})
        \cup (IF txR1Tracked THEN {"R1"} ELSE {})
        \cup (IF txR2Tracked THEN {"R2"} ELSE {}),
    absAgedFail <- (txMFail \/ txCFail \/ txHFail \/ txR1Fail)

MP == INSTANCE Mempool_If WITH
    Txs <- AllTxs,
    In <- TxIn,
    Out <- TxOut,
    Truc <- TrucSet,
    Size <- TxSize,
    MaxCluster <- 4,
    MaxPool <- 20,
    MaxBytes <- 0,
    TrucMax <- 10000,
    TrucChildMax <- 1000,
    absMp <- MpSet,
    absDeps <- MpDeps(MpSet),
    absDelta <- DeltaMap,
    absMinFee <- <<0, 1>>

CS == INSTANCE ChainSelect_If WITH
    N <- ChainN,
    Par <- ChainPar,
    W <- ChainW,
    absHdr <- 0..9,
    absData <- 0..9,
    absFailed <- IF tip \in {"base_inv", "blkB1"} THEN {1} ELSE {},
    absTip <- TipId

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubSet,
    VsAsyncKinds <- VsAsyncKindSet,
    VsSyncKinds <- VsSyncKindSet,
    VsLimitThresh <- VsLimitThreshVal,
    absSubs <- VsSubSet,
    absQueue <- vsQueue,
    absAsyncActive <- FALSE,
    absSyncActive <- FALSE,
    absStopped <- FALSE

Init ==
    /\ tip = "base"
    /\ estBestH = 0
    /\ txMInMp = FALSE
    /\ txMTracked = FALSE
    /\ txMConf = FALSE
    /\ txMFail = FALSE
    /\ txAInMp = FALSE
    /\ txATracked = FALSE
    /\ txAConf = FALSE
    /\ txCInMp = FALSE
    /\ txCTracked = FALSE
    /\ txCFail = FALSE
    /\ mpWinTipH = 0
    /\ mpWinMatch = TRUE
    /\ mpHealth = "insuff"
    /\ mpWin = InitWindow
    /\ mpPersistOk = "none"
    /\ txZPrio = FALSE
    /\ txZInMp = FALSE
    /\ txZTracked = FALSE
    /\ zeroFeerateRec = FALSE
    /\ txHInMp = FALSE
    /\ txHTracked = FALSE
    /\ txHDeprio = FALSE
    /\ txHFail = FALSE
    /\ txR1InMp = FALSE
    /\ txR1Tracked = FALSE
    /\ txR1Fail = FALSE
    /\ txR2InMp = FALSE
    /\ txR2Tracked = FALSE
    /\ tpInMp = FALSE
    /\ tc1InMp = FALSE
    /\ tc2InMp = FALSE
    /\ pkgAnyTracked = FALSE
    /\ lastRes = "none"
    /\ vsQueue = <<>>
    /\ vsIbd = FALSE
    /\ vsIbdBlocks = {}
    /\ vsDeliveredSeq = 0
    /\ vsConflictDone = FALSE
    /\ vsMrbDelivered = {}
    /\ vsBlkConnDelivered = {}
    /\ vsOrderViolated = FALSE
    /\ vsRpcState = "idle"
    /\ vsRpcTargetSeq = 0
    /\ vsRpcTargetH = 0
    /\ vsRpcSawPending = FALSE

SubmitTxM ==
    /\ Mode = "reorg"
    /\ tip \in {"base", "base_inv"}
    /\ ~txMInMp
    /\ ~txMConf
    /\ txMInMp' = TRUE
    /\ txMTracked' = IF FE!CanTrackAtHeight(0, estBestH) THEN TRUE
                     ELSE (Mut = "skip_height_mismatch_ignore")
    /\ lastRes' = "txm_ok"
    /\ UNCHANGED <<tip, estBestH, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTxA ==
    /\ Mode = "reorg"
    /\ tip = "base"
    /\ ~txAInMp
    /\ ~txAConf
    /\ txAInMp' = TRUE
    /\ txATracked' = TRUE
    /\ lastRes' = "ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

MineBlkA1 ==
    /\ Mode = "reorg"
    /\ tip = "base"
    /\ FE!AllowsProcessBlock(1, estBestH)
    /\ tip' = "blkA1"
    /\ estBestH' = 1
    /\ txAInMp' = FALSE
    /\ txATracked' = FALSE
    /\ txAConf' = txAInMp
    /\ LET w == IF txAInMp THEN 3 * HeavyTxKWU ELSE 0
       IN mpWin' = AddMinedBlockStats(mpWin, MinedStats(1, w, w))
    /\ mpWinTipH' = 1
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ mpPersistOk' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<txMInMp, txMTracked, txMConf, txMFail,
                   txCInMp, txCTracked, txCFail,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTxC ==
    /\ Mode = "reorg"
    /\ tip = "blkA1"
    /\ txAConf
    /\ ~txCInMp
    /\ txCInMp' = TRUE
    /\ txCTracked' = TRUE
    /\ lastRes' = "ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

InvalidateBlkA1 ==
    /\ Mode = "reorg"
    /\ tip = "blkA1"
    /\ tip' = "base_inv"
    /\ txAInMp' = txAConf
    /\ txATracked' = FALSE
    /\ txAConf' = FALSE
    /\ mpWinTipH' = IF Mut = "fix_disconn_stale_window" THEN 0 ELSE mpWinTipH
    /\ mpWinMatch' = IF Mut = "fix_disconn_stale_window" THEN TRUE ELSE FALSE
    /\ mpWin' = IF Mut = "fix_disconn_stale_window" THEN KeepBelow(mpWin, 1) ELSE mpWin
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ mpPersistOk' = "none"
    /\ lastRes' = "inv_ok"
    /\ UNCHANGED <<estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txCInMp, txCTracked, txCFail,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

MineBlkB1AfterInv ==
    /\ Mode = "reorg"
    /\ tip = "base_inv"
    /\ tip' = "blkB1"
    /\ txMInMp' = FALSE
    /\ txMConf' = txMInMp
    /\ txMTracked' = IF txMInMp /\ txMTracked /\ Mut /= "fix_reorg_ghost_unconf" THEN TRUE
                     ELSE FALSE
    /\ txAInMp' = FALSE
    /\ txATracked' = FALSE
    /\ txAConf' = txAInMp
    /\ LET w == (IF txMInMp THEN SmallTxKWU ELSE 0) + (IF txAInMp THEN 3 * HeavyTxKWU ELSE 0)
       IN mpWin' = AddMinedBlockStats(mpWin, MinedStats(1, w, w))
    /\ mpWinTipH' = 1
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ mpPersistOk' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<estBestH, txMFail, txCInMp, txCTracked, txCFail,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

ReorgToB1B2 ==
    /\ Mode = "reorg"
    /\ tip = "blkA1"
    /\ tip' = "blkB2"
    /\ estBestH' = 2
    /\ txMInMp' = FALSE
    /\ txMConf' = txMInMp
    /\ txMTracked' = IF txMInMp /\ txMTracked /\ Mut /= "fix_reorg_ghost_unconf" THEN TRUE
                     ELSE FALSE
    /\ LET m == IF txMInMp THEN SmallTxKWU ELSE 0
           a == IF txAConf THEN 3 * HeavyTxKWU ELSE 0
           aRem == IF Mut = "fix_reorg_mempool_cov" THEN a ELSE 0
       IN mpWin' = AddMinedBlockStats(AddMinedBlockStats(mpWin, MinedStats(1, m + aRem, m + a)), MinedStats(2, 0, 0))
    /\ mpWinTipH' = 2
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ mpPersistOk' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<txMFail, txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

ReorgToC1C2 ==
    /\ Mode = "reorg"
    /\ tip = "blkA1"
    /\ txAConf
    /\ tip' = "blkC2"
    /\ estBestH' = 2
    /\ txMInMp' = FALSE
    /\ txMConf' = txMInMp
    /\ txMTracked' = IF txMInMp /\ txMTracked /\ Mut /= "fix_reorg_ghost_unconf" THEN TRUE
                     ELSE FALSE
    /\ txAInMp' = FALSE
    /\ txATracked' = FALSE
    /\ txAConf' = FALSE
    /\ txCInMp' = FALSE
    /\ txCTracked' = FALSE
    /\ txCFail' = IF txCInMp /\ txCTracked /\ FE!CountsNonBlockFail(FALSE, 1, 2) /\ Mut /= "fix_reorg_fail_avg" THEN TRUE
                  ELSE txCFail
    /\ LET m == IF txMInMp THEN SmallTxKWU ELSE 0
       IN mpWin' = AddMinedBlockStats(AddMinedBlockStats(mpWin, MinedStats(1, m, AltTxKWU + m)), MinedStats(2, 0, 0))
    /\ mpWinTipH' = 2
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ mpPersistOk' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<txMFail,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

ReorgToEmptyE1E2 ==
    /\ Mode = "reorg"
    /\ tip = "blkA1"
    /\ txAConf
    /\ tip' = "blkE2"
    /\ estBestH' = 2
    /\ txAInMp' = TRUE
    /\ txATracked' = (Mut = "skip_reorg_bypass_untrack")
    /\ txAConf' = FALSE
    /\ mpWin' = AddMinedBlockStats(AddMinedBlockStats(mpWin, MinedStats(1, 0, 0)), MinedStats(2, 0, 0))
    /\ mpWinTipH' = 2
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ mpPersistOk' = "none"
    /\ lastRes' = "ok"
    /\ UNCHANGED <<txMInMp, txMTracked, txMConf, txMFail,
                   txCInMp, txCTracked, txCFail,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

FlushUnconf ==
    /\ Mode = "reorg"
    /\ tip \in {"blkB1", "blkB2", "blkC2", "blkE2"}
    /\ (txMTracked \/ txCTracked)
    /\ txMTracked' = FALSE
    /\ txATracked' = FALSE
    /\ txCTracked' = FALSE
    /\ txMFail' = IF txMTracked /\ FE!CountsNonBlockFail(FALSE, 0, estBestH) THEN TRUE ELSE txMFail
    /\ txCFail' = IF txCTracked /\ FE!CountsNonBlockFail(FALSE, 1, estBestH) THEN TRUE ELSE txCFail
    /\ lastRes' = "flushed"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMConf,
                   txAInMp, txAConf, txCInMp,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

CheckMpPersist ==
    /\ Mode = "reorg"
    /\ tip \in {"base_inv", "blkA1", "blkB1", "blkB2", "blkC2", "blkE2"}
    /\ mpPersistOk = "none"
    /\ mpPersistOk' = IF mpWinMatch THEN "ok" ELSE "fail"
    /\ lastRes' = IF mpWinMatch THEN "ok" ELSE "rej"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

PrioritiseTxZ ==
    /\ Mode = "policy"
    /\ tip = "base"
    /\ ~txZPrio
    /\ ~txZInMp
    /\ txZPrio' = TRUE
    /\ lastRes' = "ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTxZ ==
    /\ Mode = "policy"
    /\ tip = "base"
    /\ ~txZInMp
    /\ IF txZPrio \/ Mut = "skip_prio_floor_check" THEN
         /\ txZInMp' = TRUE
         /\ txZTracked' = (Mut /= "fix_prio_zero_fee_track")
         /\ lastRes' = "ok"
       ELSE
         /\ txZInMp' = FALSE
         /\ txZTracked' = FALSE
         /\ lastRes' = "z_rej"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTxH ==
    /\ Mode = "policy"
    /\ tip = "base"
    /\ ~txHInMp
    /\ ~txHDeprio
    /\ txHInMp' = TRUE
    /\ txHTracked' = TRUE
    /\ lastRes' = "ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

DeprioritiseTxH ==
    /\ Mode = "policy"
    /\ txHInMp
    /\ ~txHDeprio
    /\ txHDeprio' = TRUE
    /\ txHTracked' = IF Mut = "fix_deprio_trim_fail_avg" THEN FALSE ELSE txHTracked
    /\ lastRes' = "ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

TrimMempool ==
    /\ Mode = "policy"
    /\ txHInMp
    /\ txHDeprio
    /\ txHInMp' = FALSE
    /\ txHTracked' = FALSE
    /\ txHFail' = IF txHTracked /\ FE!CountsNonBlockFail(FALSE, 0, estBestH) THEN TRUE ELSE txHFail
    /\ lastRes' = "trim_ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHDeprio,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTxR1 ==
    /\ Mode = "policy"
    /\ tip = "base"
    /\ ~txR1InMp
    /\ ~txR2InMp
    /\ ~txR1Fail
    /\ txR1InMp' = TRUE
    /\ txR1Tracked' = TRUE
    /\ lastRes' = "ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTxR2 ==
    /\ Mode = "policy"
    /\ LET conf == MP!MpConf({"R2"}, MpSet) IN conf = {"R1"}
    /\ txR1InMp' = FALSE
    /\ txR1Tracked' = IF Mut = "skip_rbf_untrack" THEN txR1Tracked ELSE FALSE
    /\ txR1Fail' = IF txR1Tracked /\ FE!CountsNonBlockFail(FALSE, 0, estBestH) /\ Mut /= "skip_rbf_fail_avg" /\ Mut /= "skip_rbf_untrack"
                   THEN TRUE ELSE txR1Fail
    /\ txR2InMp' = TRUE
    /\ txR2Tracked' = TRUE
    /\ lastRes' = "rbf_ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

SubmitTruc1P1C ==
    /\ Mode = "policy"
    /\ tip = "base"
    /\ ~tpInMp
    /\ ~tc1InMp
    /\ ~tc2InMp
    /\ tpInMp' = TRUE
    /\ tc1InMp' = TRUE
    /\ pkgAnyTracked' = (Mut = "skip_pkg_untrack")
    /\ lastRes' = "pkg_ok"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tc2InMp>>
    /\ UNCHANGED vsVars

SubmitTrucSib ==
    /\ Mode = "policy"
    /\ tpInMp
    /\ tc1InMp
    /\ ~tc2InMp
    /\ ~MP!MpTrucValid(MpSet \cup {"tc2"}, MpDeps(MpSet \cup {"tc2"}))
    /\ IF Mut = "skip_truc_sib_evict" THEN
         /\ tc1InMp' = tc1InMp
         /\ tc2InMp' = FALSE
         /\ lastRes' = "sib_rej"
       ELSE
         /\ tc1InMp' = FALSE
         /\ tc2InMp' = TRUE
         /\ lastRes' = "sib_evict"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin, mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

MineEmptyPolicyBlk ==
    /\ Mode = "policy"
    /\ tip = "base"
    /\ tip' = "pol1"
    /\ estBestH' = 1
    /\ mpWin' = AddMinedBlockStats(mpWin, MinedStats(1, 0, 0))
    /\ mpWinTipH' = 1
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ lastRes' = "ok"
    /\ UNCHANGED <<txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpPersistOk,
                   txZPrio, txZInMp, txZTracked, zeroFeerateRec,
                   txHInMp, txHTracked, txHDeprio, txHFail,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   tpInMp, tc1InMp, tc2InMp, pkgAnyTracked>>
    /\ UNCHANGED vsVars

MinePolicyBlk ==
    /\ Mode = "policy"
    /\ tip \in {"base", "pol1"}
    /\ (txZInMp \/ txHInMp \/ txR1InMp \/ txR2InMp \/ tpInMp)
    /\ tip' = IF tip = "base" THEN "pol1" ELSE "pol2"
    /\ estBestH' = estBestH + 1
    /\ mpWin' = AddMinedBlockStats(mpWin, MinedStats(estBestH + 1, PolicyBlockKWU, PolicyBlockKWU))
    /\ mpWinTipH' = mpWinTipH + 1
    /\ mpWinMatch' = TRUE
    /\ mpHealth' = MempoolHealth(mpWin')
    /\ txZPrio' = IF txZInMp THEN FALSE ELSE txZPrio
    /\ txZInMp' = FALSE
    /\ txZTracked' = FALSE
    /\ zeroFeerateRec' = IF txZInMp /\ txZTracked THEN TRUE ELSE zeroFeerateRec
    /\ txHDeprio' = IF txHInMp THEN FALSE ELSE txHDeprio
    /\ txHInMp' = FALSE
    /\ txHTracked' = FALSE
    /\ txR1InMp' = FALSE
    /\ txR1Tracked' = FALSE
    /\ txR2InMp' = FALSE
    /\ txR2Tracked' = FALSE
    /\ tpInMp' = FALSE
    /\ tc1InMp' = FALSE
    /\ tc2InMp' = FALSE
    /\ pkgAnyTracked' = FALSE
    /\ lastRes' = "ok"
    /\ UNCHANGED <<txMInMp, txMTracked, txMConf, txMFail,
                   txAInMp, txATracked, txAConf, txCInMp, txCTracked, txCFail,
                   mpPersistOk, txHFail, txR1Fail>>
    /\ UNCHANGED vsVars

VsEnterIbd ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "base"
    /\ ~vsIbd
    /\ vsQueue = <<>>
    /\ ~txMInMp /\ ~txCInMp /\ ~txR1InMp /\ ~txR2InMp
    /\ vsIbd' = TRUE
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsQueue, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsExitIbd ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ vsIbd
    /\ tip = "pol1"
    /\ vsIbd' = FALSE
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsQueue, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsSubmitTxM ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "base"
    /\ ~vsIbd
    /\ ~txMInMp
    /\ ~txMConf
    /\ VS!VsQueueLen(vsQueue) < VsLimitThreshVal
    /\ txMInMp' = TRUE
    /\ vsQueue' = VS!VsEnqueue(vsQueue, "TxAdded_M")
    /\ UNCHANGED <<tip, estBestH, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsSubmitTxC ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "base"
    /\ ~txCInMp
    /\ ~vsConflictDone
    /\ VS!VsQueueLen(vsQueue) < VsLimitThreshVal
    /\ txCInMp' = TRUE
    /\ vsQueue' = VS!VsEnqueue(vsQueue, "TxAdded_C")
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsSubmitTxR1 ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "base"
    /\ ~txR1InMp
    /\ ~txR2InMp
    /\ ~txR1Fail
    /\ VS!VsQueueLen(vsQueue) < VsLimitThreshVal
    /\ txR1InMp' = TRUE
    /\ vsQueue' = VS!VsEnqueue(vsQueue, "TxAdded_R1")
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsRbfReplaceR1WithR2 ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "base"
    /\ LET conf == MP!MpConf({"R2"}, MpSet) IN conf = {"R1"}
    /\ VS!VsQueueLen(vsQueue) + 2 <= VsLimitThreshVal
    /\ txR1InMp' = FALSE
    /\ txR2InMp' = TRUE
    /\ vsQueue' = vsQueue \o <<"TxRemoved_REPLACED_R1", "TxAdded_R2">>
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1Tracked, txR1Fail, txR2Tracked,
                   lastRes, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsConnectBlock1 ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "base"
    /\ LET addQ == (IF txCInMp THEN <<"TxRemoved_CONFLICT_C">> ELSE <<>>)
                   \o (IF ~vsIbd THEN <<"MempoolRemovedForBlock_1">> ELSE <<>>)
                   \o <<"BlockConnected_1">>
       IN /\ VS!VsQueueLen(vsQueue) + Len(addQ) <= VsLimitThreshVal
          /\ vsQueue' = vsQueue \o addQ
    /\ tip' = "pol1"
    /\ txMInMp' = FALSE
    /\ txMConf' = txMInMp
    /\ txCInMp' = FALSE
    /\ vsIbdBlocks' = IF vsIbd THEN vsIbdBlocks \cup {1} ELSE vsIbdBlocks
    /\ UNCHANGED <<estBestH, txMTracked, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsIbd, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsReorgRemoveR2 ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "pol1"
    /\ txR2InMp
    /\ VS!VsQueueLen(vsQueue) < VsLimitThreshVal
    /\ txR2InMp' = FALSE
    /\ vsQueue' = VS!VsEnqueue(vsQueue, "TxRemoved_REORG_R2")
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2Tracked,
                   lastRes, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsConnectBlock2 ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ tip = "pol1"
    /\ LET addQ == (IF ~vsIbd THEN <<"MempoolRemovedForBlock_2">> ELSE <<>>)
                   \o <<"BlockConnected_2">>
       IN /\ VS!VsQueueLen(vsQueue) + Len(addQ) <= VsLimitThreshVal
          /\ vsQueue' = vsQueue \o addQ
    /\ tip' = "pol2"
    /\ vsIbdBlocks' = IF vsIbd THEN vsIbdBlocks \cup {2} ELSE vsIbdBlocks
    /\ UNCHANGED <<estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsIbd, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcState, vsRpcTargetSeq, vsRpcTargetH,
                   vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsDispatch ==
    /\ Mode \in {"vs_async", "vs_rpc"}
    /\ Mut # "vs_stall_dispatch"
    /\ vsQueue # <<>>
    /\ LET cb == IF Mut = "vs_lifo_order" THEN vsQueue[Len(vsQueue)] ELSE VS!VsHead(vsQueue)
           remQ == IF Mut = "vs_lifo_order"
                   THEN (IF Len(vsQueue) <= 1 THEN <<>> ELSE SubSeq(vsQueue, 1, Len(vsQueue) - 1))
                   ELSE VS!VsDequeue(vsQueue)
       IN /\ vsQueue' = remQ
          /\ estBestH' =
               IF cb = "MempoolRemovedForBlock_1" /\ FE!AllowsProcessBlock(1, estBestH) THEN 1
               ELSE IF cb = "MempoolRemovedForBlock_2" /\ FE!AllowsProcessBlock(2, estBestH) THEN 2
               ELSE estBestH
          /\ txMTracked' =
               IF cb = "TxAdded_M" THEN (IF FE!CanTrackAtHeight(0, estBestH) /\ ~vsIbd THEN TRUE ELSE txMTracked)
               ELSE IF cb = "MempoolRemovedForBlock_1" /\ FE!AllowsProcessBlock(1, estBestH) /\ txMConf THEN FALSE
               ELSE txMTracked
          /\ txCTracked' =
               IF cb = "TxAdded_C" THEN (IF FE!CanTrackAtHeight(0, estBestH) /\ ~vsIbd THEN TRUE ELSE txCTracked)
               ELSE IF cb = "TxRemoved_CONFLICT_C" THEN FALSE
               ELSE txCTracked
          /\ txCFail' =
               IF cb = "TxRemoved_CONFLICT_C" /\ txCTracked /\ FE!CountsNonBlockFail(FALSE, 0, estBestH) THEN TRUE
               ELSE txCFail
          /\ txR1Tracked' =
               IF cb = "TxAdded_R1" THEN (IF FE!CanTrackAtHeight(0, estBestH) /\ ~vsIbd THEN TRUE ELSE txR1Tracked)
               ELSE IF cb = "TxRemoved_REPLACED_R1" THEN FALSE
               ELSE txR1Tracked
          /\ txR1Fail' =
               IF cb = "TxRemoved_REPLACED_R1" /\ txR1Tracked /\ FE!CountsNonBlockFail(FALSE, 0, estBestH) THEN TRUE
               ELSE txR1Fail
          /\ txR2Tracked' =
               IF cb = "TxAdded_R2" THEN (IF FE!CanTrackAtHeight(0, estBestH) /\ ~vsIbd THEN TRUE ELSE txR2Tracked)
               ELSE IF cb = "TxRemoved_REORG_R2" THEN FALSE
               ELSE txR2Tracked
          /\ mpWinTipH' =
               IF cb = "MempoolRemovedForBlock_1" THEN 1
               ELSE IF cb = "MempoolRemovedForBlock_2" THEN 2
               ELSE mpWinTipH
          /\ mpWinMatch' =
               IF cb \in {"MempoolRemovedForBlock_1", "MempoolRemovedForBlock_2"} THEN TRUE ELSE mpWinMatch
          /\ mpHealth' =
               IF cb \in {"MempoolRemovedForBlock_1", "MempoolRemovedForBlock_2"} THEN "healthy" ELSE mpHealth
          /\ vsConflictDone' = IF cb = "TxRemoved_CONFLICT_C" THEN TRUE ELSE vsConflictDone
          /\ vsMrbDelivered' =
               IF cb = "MempoolRemovedForBlock_1" THEN vsMrbDelivered \cup {1}
               ELSE IF cb = "MempoolRemovedForBlock_2" THEN vsMrbDelivered \cup {2}
               ELSE vsMrbDelivered
          /\ vsBlkConnDelivered' =
               IF cb = "BlockConnected_1" THEN vsBlkConnDelivered \cup {1}
               ELSE IF cb = "BlockConnected_2" THEN vsBlkConnDelivered \cup {2}
               ELSE vsBlkConnDelivered
          /\ vsDeliveredSeq' =
               IF cb \in {"BlockConnected_1", "BlockConnected_2", "SyncBarrier"} THEN vsDeliveredSeq
               ELSE vsDeliveredSeq + 1
          /\ vsRpcState' = IF cb = "SyncBarrier" /\ Mut # "vs_drop_barrier" THEN "synced" ELSE vsRpcState
          /\ vsOrderViolated' = (
               vsOrderViolated
               \/ (cb = "TxAdded_C" /\ vsConflictDone)
               \/ (cb = "TxRemoved_REPLACED_R1" /\ HasKindInQ(remQ, "TxAdded_R1"))
               \/ (cb = "TxRemoved_CONFLICT_C" /\ ((1 \in vsMrbDelivered) \/ (1 \in vsBlkConnDelivered) \/ HasKindInQ(remQ, "TxAdded_C")))
               \/ (cb = "TxRemoved_REORG_R2" /\ HasKindInQ(remQ, "TxAdded_R2"))
               \/ (cb = "MempoolRemovedForBlock_1" /\ ((1 \in vsBlkConnDelivered) \/ HasKindInQ(remQ, "TxRemoved_CONFLICT_C")))
               \/ (cb = "MempoolRemovedForBlock_2" /\ ((2 \in vsBlkConnDelivered) \/ HasKindInQ(remQ, "MempoolRemovedForBlock_1") \/ HasKindInQ(remQ, "BlockConnected_1")))
               \/ (cb = "BlockConnected_1" /\ (HasKindInQ(remQ, "TxRemoved_CONFLICT_C") \/ HasKindInQ(remQ, "MempoolRemovedForBlock_1")))
               \/ (cb = "BlockConnected_2" /\ (HasKindInQ(remQ, "MempoolRemovedForBlock_2") \/ HasKindInQ(remQ, "BlockConnected_1")))
             )
    /\ UNCHANGED <<tip, txMInMp, txMConf, txCInMp, txR1InMp, txR2InMp, lastRes, mpWin,
                   vsIbd, vsIbdBlocks,
                   vsRpcTargetSeq, vsRpcTargetH, vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

VsRpcStartEstimate ==
    /\ Mode = "vs_rpc"
    /\ vsRpcState = "idle"
    /\ (Mut = "vs_skip_barrier" \/ VS!VsQueueLen(vsQueue) < VsLimitThreshVal)
    /\ vsRpcTargetSeq' = VsEnqueuedSeq
    /\ vsRpcTargetH' = VsExpectedEstH
    /\ vsRpcSawPending' = (VsPendingEstCbs(vsQueue) > 0)
    /\ IF Mut = "vs_skip_barrier" THEN
         /\ vsRpcState' = "synced"
         /\ vsQueue' = vsQueue
       ELSE
         /\ vsRpcState' = "waiting"
         /\ vsQueue' = VS!VsEnqueue(vsQueue, "SyncBarrier")
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   lastRes, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated>>
    /\ UNCHANGED legacyUnusedInVs

VsRpcReadEstimate ==
    /\ Mode = "vs_rpc"
    /\ vsRpcState = "synced"
    /\ LET isFresh == (vsDeliveredSeq >= vsRpcTargetSeq)
                      /\ (estBestH >= vsRpcTargetH)
                      /\ (mpWinTipH >= vsRpcTargetH)
       IN /\ vsRpcState' = IF isFresh THEN "done_fresh" ELSE "done_stale"
          /\ lastRes' = IF isFresh THEN "ok" ELSE "rej"
    /\ UNCHANGED <<tip, estBestH, txMInMp, txMTracked, txMConf,
                   txCInMp, txCTracked, txCFail,
                   mpWinTipH, mpWinMatch, mpHealth, mpWin,
                   txR1InMp, txR1Tracked, txR1Fail, txR2InMp, txR2Tracked,
                   vsQueue, vsIbd, vsIbdBlocks, vsDeliveredSeq,
                   vsConflictDone, vsMrbDelivered, vsBlkConnDelivered,
                   vsOrderViolated, vsRpcTargetSeq, vsRpcTargetH, vsRpcSawPending>>
    /\ UNCHANGED legacyUnusedInVs

Next ==
    \/ SubmitTxM
    \/ SubmitTxA
    \/ MineBlkA1
    \/ SubmitTxC
    \/ InvalidateBlkA1
    \/ MineBlkB1AfterInv
    \/ ReorgToB1B2
    \/ ReorgToC1C2
    \/ ReorgToEmptyE1E2
    \/ FlushUnconf
    \/ CheckMpPersist
    \/ PrioritiseTxZ
    \/ SubmitTxZ
    \/ SubmitTxH
    \/ DeprioritiseTxH
    \/ TrimMempool
    \/ SubmitTxR1
    \/ SubmitTxR2
    \/ SubmitTruc1P1C
    \/ SubmitTrucSib
    \/ MineEmptyPolicyBlk
    \/ MinePolicyBlk
    \/ VsEnterIbd
    \/ VsExitIbd
    \/ VsSubmitTxM
    \/ VsSubmitTxC
    \/ VsSubmitTxR1
    \/ VsRbfReplaceR1WithR2
    \/ VsConnectBlock1
    \/ VsReorgRemoveR2
    \/ VsConnectBlock2
    \/ VsDispatch
    \/ VsRpcStartEstimate
    \/ VsRpcReadEstimate

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(VsDispatch)
    /\ WF_vars(VsRpcReadEstimate)

TypeOK ==
    /\ tip \in {"base", "blkA1", "base_inv", "blkB1", "blkB2", "blkC2", "blkE2", "pol1", "pol2"}
    /\ estBestH \in 0..2
    /\ txMInMp \in BOOLEAN
    /\ txMTracked \in BOOLEAN
    /\ txMConf \in BOOLEAN
    /\ txMFail \in BOOLEAN
    /\ txAInMp \in BOOLEAN
    /\ txATracked \in BOOLEAN
    /\ txAConf \in BOOLEAN
    /\ txCInMp \in BOOLEAN
    /\ txCTracked \in BOOLEAN
    /\ txCFail \in BOOLEAN
    /\ mpWinTipH \in 0..2
    /\ mpWinMatch \in BOOLEAN
    /\ mpHealth \in {"insuff", "healthy", "low_cov"}
    /\ mpPersistOk \in {"none", "ok", "fail"}
    /\ txZPrio \in BOOLEAN
    /\ txZInMp \in BOOLEAN
    /\ txZTracked \in BOOLEAN
    /\ zeroFeerateRec \in BOOLEAN
    /\ txHInMp \in BOOLEAN
    /\ txHTracked \in BOOLEAN
    /\ txHDeprio \in BOOLEAN
    /\ txHFail \in BOOLEAN
    /\ txR1InMp \in BOOLEAN
    /\ txR1Tracked \in BOOLEAN
    /\ txR1Fail \in BOOLEAN
    /\ txR2InMp \in BOOLEAN
    /\ txR2Tracked \in BOOLEAN
    /\ tpInMp \in BOOLEAN
    /\ tc1InMp \in BOOLEAN
    /\ tc2InMp \in BOOLEAN
    /\ pkgAnyTracked \in BOOLEAN
    /\ lastRes \in {"none", "ok", "txm_ok", "inv_ok", "rej", "z_rej", "sib_rej", "rbf_ok", "sib_evict", "pkg_ok", "trim_ok", "flushed"}
    /\ Len(vsQueue) <= VsLimitThreshVal
    /\ \A i \in 1..Len(vsQueue) : vsQueue[i] \in VsAsyncKindSet
    /\ vsIbd \in BOOLEAN
    /\ vsIbdBlocks \subseteq {1, 2}
    /\ vsDeliveredSeq \in 0..16
    /\ vsConflictDone \in BOOLEAN
    /\ vsMrbDelivered \subseteq {1, 2}
    /\ vsBlkConnDelivered \subseteq {1, 2}
    /\ vsOrderViolated \in BOOLEAN
    /\ vsRpcState \in {"idle", "waiting", "synced", "done_fresh", "done_stale"}
    /\ vsRpcTargetSeq \in 0..16
    /\ vsRpcTargetH \in 0..2
    /\ vsRpcSawPending \in BOOLEAN

ComponentInvs ==
    /\ FE!AbsTypeOK
    /\ MP!AbsNoConflicts
    /\ MP!AbsTrucOK
    /\ VS!AbsTypeOK
    /\ VS!AbsQueueBound(VsLimitThreshVal)
    /\ (Mode \in {"reorg", "policy"} => CS!Height[TipId] <= estBestH)

ReorgBypassNeverTracked ==
    (tip \in {"base_inv", "blkE2"} /\ txAInMp) => ~txATracked

HeightMismatchTxMUnseen ==
    (tip = "base_inv" /\ lastRes = "txm_ok") => ~txMTracked

ConfAndMempoolDisjoint ==
    /\ ~(txMConf /\ txMInMp)
    /\ ~(txAConf /\ txAInMp)

ReorgChildRequiresParent ==
    txCInMp => (txAConf \/ txAInMp)

NoGhostTrackedAfterConfirm ==
    /\ ~(txMConf /\ txMTracked)
    /\ (txMTracked => txMInMp)
    /\ ~(txMConf /\ txMFail)

ReorgPreservesMempoolHealth ==
    (tip = "blkB2" /\ txAConf) => (mpHealth = "healthy")

MinedWindowMatchesTip ==
    /\ mpWinMatch
    /\ mpPersistOk /= "fail"
    /\ (tip = "base_inv" => mpWinTipH = 0)

NoReorgRemovalFailAvg ==
    (tip = "blkC2") => ~txCFail

PrioFloorEnforced ==
    txZInMp => txZPrio

RbfReplacesAndUntracks ==
    /\ ~(txR1InMp /\ txR2InMp)
    /\ (txR1Tracked => txR1InMp)
    /\ (txR2InMp => txR2Tracked)

RbfAgedRecordsFail ==
    (txR2InMp /\ estBestH >= 1 /\ lastRes = "rbf_ok") => txR1Fail

PkgNeverTracked ==
    ~pkgAnyTracked

TrucSibExclusivity ==
    /\ ~(tc1InMp /\ tc2InMp)
    /\ ((tc1InMp \/ tc2InMp) => tpInMp)
    /\ lastRes /= "sib_rej"

NoZeroFeerateTrackedOrRecorded ==
    /\ ~txZTracked
    /\ ~zeroFeerateRec

NoDeprioTrimFailAvg ==
    ~txHFail

WNoReorgGhostLeak == ~(txMConf /\ txMTracked)
WNoConfirmedFlushFail == ~(txMConf /\ txMFail /\ lastRes = "flushed")
WNoReorgLowCoverage == ~(tip = "blkB2" /\ mpHealth = "low_cov")
WNoDisconnPersistFail == ~(tip = "base_inv" /\ mpPersistOk = "fail")
WNoReorgFailAvg == ~(tip = "blkC2" /\ txCFail)
WNoReorgBypassResurrect == ~(tip = "blkE2" /\ txAInMp /\ ~txATracked)
WNoPrioZeroFeerateRec == ~zeroFeerateRec
WNoDeprioTrimFail == ~txHFail
WNoRbfAgedFail == ~(txR2InMp /\ txR1Fail)
WNoTrucSibEvict == ~(tpInMp /\ tc2InMp /\ ~pkgAnyTracked)

VsFifoBlockOrder ==
    ~vsOrderViolated

VsIbdSkipsMempoolRemoved ==
    /\ (\A h \in vsIbdBlocks : h \notin vsMrbDelivered)
    /\ (1 \in vsIbdBlocks => ~HasKindInQ(vsQueue, "MempoolRemovedForBlock_1"))
    /\ (2 \in vsIbdBlocks => ~HasKindInQ(vsQueue, "MempoolRemovedForBlock_2"))

VsNoGhostTrackedWhenDrained ==
    (vsQueue = <<>>) =>
        /\ (txMTracked => txMInMp)
        /\ (txCTracked => txCInMp)
        /\ (txR1Tracked => txR1InMp)
        /\ (txR2Tracked => txR2InMp)

VsNoConflictAfterBlockFail ==
    ~txCFail

VsRpcBarrierFresh ==
    vsRpcState /= "done_stale"

WNoVsBarrierDrains ==
    ~(vsRpcState = "done_fresh" /\ vsRpcSawPending /\ estBestH >= 1)

WindowHeightsStrictlyConsecutive ==
    /\ Len(mpWin) <= MempoolHealthWindowBlocks
    /\ \A i \in 1..Len(mpWin) : mpWin[i].rem <= mpWin[i].wt /\ mpWin[i].rem >= 0
    /\ \A i \in 1..(Len(mpWin) - 1) : mpWin[i + 1].h = mpWin[i].h + 1
    /\ (mpWin # <<>> => mpWinTipH = mpWin[Len(mpWin)].h)

PersistRoundTripConsistent ==
    /\ (mpPersistOk = "ok" => mpWinMatch)
    /\ (mpPersistOk = "fail" => ~mpWinMatch)

PolicyTipMatchesEstimatorHeight ==
    (Mode = "policy" /\ tip \in {"base", "pol1", "pol2"}) =>
        /\ mpWinTipH = estBestH
        /\ mpWinMatch
        /\ mpHealth /= "low_cov"

RbfAndEvictionTrackConsistency ==
    /\ (txR1Fail => (~txR1InMp /\ ~txR1Tracked))
    /\ (txHFail => (~txHInMp /\ ~txHTracked))
    /\ (txHTracked => txHInMp)
    /\ (txZTracked => txZInMp)
    /\ (txR1Tracked => txR1InMp)
    /\ (txR2Tracked => txR2InMp)

VsQueueEventuallyDrains ==
    (vsQueue # <<>>) ~> (vsQueue = <<>>)

VsRpcEventuallyFresh ==
    (vsRpcState = "waiting") ~> (vsRpcState = "done_fresh")
====
