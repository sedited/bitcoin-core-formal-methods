---- MODULE IndexPrune ----
EXTENDS Naturals, Integers, Sequences, FiniteSets, Util

CONSTANTS
    PruneMode,
    BaseHeight,
    InitBfiCkpt,
    AllowReorg,
    AllowRestart,
    Mut

VARIABLES
    started,
    haveData,
    haveUndo,
    activeTip,
    flushedTip,
    filePruned,
    havePruned,
    readErr,
    vsSubs,
    vsQ,
    bfiEnabled,
    bfiInitFailed,
    bfiSynced,
    bfiBest,
    bfiDbBest,
    bfiIndexed,
    bfiAtCkpt,
    bfiDbAtCkpt,
    bfiLock,
    csiEnabled,
    csiSynced,
    csiBest,
    csiDbBest,
    csiIndexed,
    csiUtxos,
    csiAmount,
    csiUnspendables,
    csiSubsidy,
    csiLock,
    txiEnabled,
    txiRejected,
    txiSynced,
    txiBest,
    txiDbBest,
    txiIndexed,
    tsiEnabled,
    tsiRejected,
    tsiSynced,
    tsiBest,
    tsiDbBest,
    tsiIndexed,
    tsiSpender1

vars == <<
    started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned, readErr,
    vsSubs, vsQ,
    bfiEnabled, bfiInitFailed, bfiSynced, bfiBest, bfiDbBest, bfiIndexed, bfiAtCkpt, bfiDbAtCkpt, bfiLock,
    csiEnabled, csiSynced, csiBest, csiDbBest, csiIndexed, csiUtxos, csiAmount, csiUnspendables, csiSubsidy, csiLock,
    txiEnabled, txiRejected, txiSynced, txiBest, txiDbBest, txiIndexed,
    tsiEnabled, tsiRejected, tsiSynced, tsiBest, tsiDbBest, tsiIndexed, tsiSpender1
>>

bfiVars == <<bfiEnabled, bfiInitFailed, bfiSynced, bfiBest, bfiDbBest, bfiIndexed, bfiAtCkpt, bfiDbAtCkpt, bfiLock>>
csiVars == <<csiEnabled, csiSynced, csiBest, csiDbBest, csiIndexed, csiUtxos, csiAmount, csiUnspendables, csiSubsidy, csiLock>>
txiVars == <<txiEnabled, txiRejected, txiSynced, txiBest, txiDbBest, txiIndexed>>
tsiVars == <<tsiEnabled, tsiRejected, tsiSynced, tsiBest, tsiDbBest, tsiIndexed, tsiSpender1>>
chainVars == <<started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned, readErr>>
vsVars == <<vsSubs, vsQ>>

N == 5
Blocks == 0..(N - 1)
OptBlocks == (-1)..(N - 1)
Files == {0, 1}
FileLast == [f \in Files |-> IF f = 0 THEN 2 ELSE 13]
KeepDepth == 288
PruneLockBuf == 10
ManualPruneReq == 20
CkptHeight == 23
NumCoins == 6
Coins == 0..(NumCoins - 1)
MaxQ == 3

Par == [b \in Blocks |->
    CASE b = 0 -> 0
      [] b = 1 -> 0
      [] b = 2 -> 1
      [] b = 3 -> 1
      [] OTHER -> 3]

W == [b \in Blocks |-> 1]

BT == INSTANCE BlockTree WITH N <- N, Par <- Par, W <- W

VsSubsSet == {"bfi", "csi", "txi", "tsi"}
VsAsyncKindSet == {"BlockConnected", "ChainStateFlushed"}
VsSyncKindSet == {"ActiveTipChange"}

ConnEv(b) == [kind |-> "BlockConnected", blk |-> b]
FlushEv(b) == [kind |-> "ChainStateFlushed", blk |-> b]
IsVsEvent(e) == e.kind \in VsAsyncKindSet /\ e.blk \in Blocks
VsAbsQueue == [i \in 1..Len(vsQ) |-> vsQ[i].kind]

RealTipH == BaseHeight + BT!Height[activeTip]

BFI == INSTANCE BlockFilterIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absChainTip <- activeTip,
    absFlushedTip <- flushedTip,
    absSynced <- bfiSynced,
    absBestBlock <- bfiBest,
    absCommittedBlock <- bfiDbBest,
    absIndexedBlocks <- bfiIndexed

CSI == INSTANCE CoinStatsIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    BaseHeight <- BaseHeight,
    NumCoins <- NumCoins,
    absChainTip <- activeTip,
    absFlushedTip <- flushedTip,
    absSynced <- csiSynced,
    absBestBlock <- csiBest,
    absCommittedBlock <- csiDbBest,
    absIndexedBlocks <- csiIndexed,
    absMuHash <- csiUtxos,
    absTotalAmount <- csiAmount,
    absTotalUnspendables <- csiUnspendables,
    absTotalSubsidy <- csiSubsidy

TXI == INSTANCE TxIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absChainTip <- activeTip,
    absFlushedTip <- flushedTip,
    absSynced <- txiSynced,
    absBestBlock <- txiBest,
    absCommittedBlock <- txiDbBest,
    absIndexedBlocks <- txiIndexed

TSI == INSTANCE TxoSpenderIndex_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absChainTip <- activeTip,
    absFlushedTip <- flushedTip,
    absSynced <- tsiSynced,
    absBestBlock <- tsiBest,
    absCommittedBlock <- tsiDbBest,
    absIndexedBlocks <- tsiIndexed

VS == INSTANCE ValidationSignals_If WITH
    VsSubs <- VsSubsSet,
    VsAsyncKinds <- VsAsyncKindSet,
    VsSyncKinds <- VsSyncKindSet,
    VsLimitThresh <- MaxQ,
    absSubs <- vsSubs,
    absQueue <- VsAbsQueue,
    absAsyncActive <- FALSE,
    absSyncActive <- FALSE,
    absStopped <- FALSE

CS == INSTANCE ChainSelect_If WITH
    N <- N,
    Par <- Par,
    W <- W,
    absHdr <- haveData,
    absData <- haveData,
    absFailed <- {},
    absTip <- activeTip

FixCommittedLock == Mut \in {"fix_committed_prune_lock", "fix_lock_and_backlog"}
FixStaleBacklog == Mut \in {"fix_stale_backlog", "fix_lock_and_backlog"}

CalcBfiLock(en, best, dbBest, ckpt, dbCkpt) ==
    LET blk == IF FixCommittedLock THEN dbBest ELSE best
        atC == IF FixCommittedLock THEN dbCkpt ELSE ckpt
    IN IF ~en THEN -1
       ELSE IF blk # BT!NoBlock THEN BaseHeight + BFI!FilterPruneFloor(blk)
       ELSE IF atC THEN CkptHeight
       ELSE 0

CalcCsiLock(en, best, dbBest) ==
    LET blk == IF FixCommittedLock THEN dbBest ELSE best
    IN IF ~en THEN -1
       ELSE IF blk # BT!NoBlock THEN CSI!StatsPruneFloor(blk)
       ELSE 0

ActiveLocks ==
    (IF bfiEnabled THEN {bfiLock} ELSE {}) \cup
    (IF csiEnabled THEN {csiLock} ELSE {})

MinLock ==
    IF ActiveLocks = {} THEN -1
    ELSE CHOOSE x \in ActiveLocks : \A y \in ActiveLocks : x <= y

EffectivePruneLock ==
    IF ActiveLocks = {} THEN -1
    ELSE IF Mut = "max_prune_lock" THEN MaxOf(ActiveLocks)
    ELSE MinLock

BS == INSTANCE BlockStorage_If WITH
    N <- N,
    KeepDepth <- KeepDepth,
    PruneLockBuf <- PruneLockBuf,
    absHaveData <- haveData,
    absHaveUndo <- haveUndo,
    absHavePruned <- havePruned,
    absTipH <- RealTipH,
    absPruneLock <- EffectivePruneLock

LockFloor ==
    IF EffectivePruneLock = -1 THEN RealTipH
    ELSE IF Mut = "no_lock_buffer" THEN Min(RealTipH, EffectivePruneLock)
    ELSE BS!PruneLockFloor(RealTipH, EffectivePruneLock)

KeepFloor ==
    IF Mut = "no_keep_depth" THEN RealTipH
    ELSE BS!PruneWindowFloor(RealTipH)

PruneEnd == Min(Min(LockFloor, ManualPruneReq), KeepFloor)

CanPruneFile(f) ==
    PruneMode /\ ~filePruned[f] /\ FileLast[f] <= PruneEnd

StepSubsidy == IF BaseHeight >= 300 THEN 25 ELSE 100
BaseUnspend == 100
BaseAmount == IF BaseHeight >= 300 THEN 22425 ELSE 10000

ExpectedUtxos(b) ==
    CASE b = BT!NoBlock -> {}
      [] b = 0 -> {0, 1}
      [] b = 1 -> {1, 2}
      [] b = 2 -> {2, 3}
      [] b = 3 -> {2, 4}
      [] OTHER -> {2, 4, 5}

ExpectedAmount(b) ==
    IF b = BT!NoBlock THEN 0 ELSE BaseAmount + BT!Height[b] * StepSubsidy

ExpectedUnspendables(b) ==
    IF b = BT!NoBlock THEN 0 ELSE BaseUnspend

ExpectedSubsidy(b) ==
    ExpectedAmount(b) + ExpectedUnspendables(b)

ExpectedSpender1(b) ==
    CASE b = 2 -> 2
      [] b = 3 -> 3
      [] b = 4 -> 3
      [] OTHER -> BT!NoBlock

CanCommitWith(best, flushed, ok) ==
    IF Mut = "no_flush_guard" THEN best # BT!NoBlock ELSE ok

BfiNeedsFile(f) ==
    bfiEnabled /\ ~bfiInitFailed /\ bfiBest = BT!NoBlock /\ ~bfiAtCkpt /\ f \in Files

CsiNeedsFile(f) ==
    csiEnabled /\ csiBest = BT!NoBlock /\ f \in Files

BfiSyncReadable ==
    /\ ~(BfiNeedsFile(0) /\ filePruned[0])
    /\ ~(BfiNeedsFile(1) /\ filePruned[1])
    /\ \A a \in BT!AOS[activeTip] : a \in haveData /\ (a = 0 \/ a \in haveUndo)

CsiSyncReadable ==
    /\ ~(CsiNeedsFile(0) /\ filePruned[0])
    /\ ~(CsiNeedsFile(1) /\ filePruned[1])
    /\ \A a \in BT!AOS[activeTip] : a \in haveData /\ (a = 0 \/ a \in haveUndo)
    /\ (csiBest # BT!NoBlock =>
            \A r \in (BT!AOS[csiBest] \ BT!AOS[activeTip]) : r \in haveData /\ (r = 0 \/ r \in haveUndo))

TxiSyncReadable ==
    \A a \in BT!AOS[activeTip] : a \in haveData

TsiSyncReadable ==
    /\ \A a \in BT!AOS[activeTip] : a \in haveData
    /\ (tsiBest # BT!NoBlock =>
            \A r \in (BT!AOS[tsiBest] \ BT!AOS[activeTip]) : r \in haveData)

ConnectSeq(curTip, newTip) ==
    IF newTip = curTip THEN <<>>
    ELSE IF Par[newTip] = curTip THEN <<newTip>>
    ELSE <<Par[newTip], newTip>>

ConnEvsFor(seq) == [i \in 1..Len(seq) |-> ConnEv(seq[i])]

Init ==
    /\ started = FALSE
    /\ haveData = {0}
    /\ haveUndo = {}
    /\ activeTip = 0
    /\ flushedTip = 0
    /\ filePruned = [f \in Files |-> FALSE]
    /\ havePruned = FALSE
    /\ readErr = FALSE
    /\ vsSubs = {}
    /\ vsQ = <<>>
    /\ bfiEnabled = FALSE
    /\ bfiInitFailed = FALSE
    /\ bfiSynced = FALSE
    /\ bfiBest = BT!NoBlock
    /\ bfiDbBest = BT!NoBlock
    /\ bfiIndexed = {}
    /\ bfiAtCkpt = InitBfiCkpt
    /\ bfiDbAtCkpt = InitBfiCkpt
    /\ bfiLock = -1
    /\ csiEnabled = FALSE
    /\ csiSynced = FALSE
    /\ csiBest = BT!NoBlock
    /\ csiDbBest = BT!NoBlock
    /\ csiIndexed = {}
    /\ csiUtxos = {}
    /\ csiAmount = 0
    /\ csiUnspendables = 0
    /\ csiSubsidy = 0
    /\ csiLock = -1
    /\ txiEnabled = FALSE
    /\ txiRejected = FALSE
    /\ txiSynced = FALSE
    /\ txiBest = BT!NoBlock
    /\ txiDbBest = BT!NoBlock
    /\ txiIndexed = {}
    /\ tsiEnabled = FALSE
    /\ tsiRejected = FALSE
    /\ tsiSynced = FALSE
    /\ tsiBest = BT!NoBlock
    /\ tsiDbBest = BT!NoBlock
    /\ tsiIndexed = {}
    /\ tsiSpender1 = BT!NoBlock

StartupInit ==
    /\ ~started
    /\ LET allowTxi == (~PruneMode \/ TXI!TxIndexAllowPrune \/ Mut = "allow_txindex_in_prune")
           allowTsi == (~PruneMode \/ TSI!AllowsPruning)
       IN /\ started' = TRUE
          /\ bfiEnabled' = TRUE
          /\ bfiLock' = CalcBfiLock(TRUE, BT!NoBlock, BT!NoBlock, InitBfiCkpt, InitBfiCkpt)
          /\ csiEnabled' = TRUE
          /\ csiLock' = CalcCsiLock(TRUE, BT!NoBlock, BT!NoBlock)
          /\ txiEnabled' = allowTxi
          /\ txiRejected' = ~allowTxi
          /\ tsiEnabled' = allowTsi
          /\ tsiRejected' = ~allowTsi
          /\ vsSubs' = {"bfi", "csi"}
                       \cup (IF allowTxi THEN {"txi"} ELSE {})
                       \cup (IF allowTsi THEN {"tsi"} ELSE {})
    /\ UNCHANGED <<haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned, readErr, vsQ,
                   bfiInitFailed, bfiSynced, bfiBest, bfiDbBest, bfiIndexed, bfiAtCkpt, bfiDbAtCkpt,
                   csiSynced, csiBest, csiDbBest, csiIndexed, csiUtxos, csiAmount, csiUnspendables, csiSubsidy,
                   txiSynced, txiBest, txiDbBest, txiIndexed,
                   tsiSynced, tsiBest, tsiDbBest, tsiIndexed, tsiSpender1>>

SyncBFI ==
    /\ started
    /\ ~readErr
    /\ bfiEnabled
    /\ ~bfiInitFailed
    /\ ~bfiSynced
    /\ IF ~BfiSyncReadable THEN
           /\ readErr' = TRUE
           /\ UNCHANGED <<started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned,
                          vsVars, bfiVars, csiVars, txiVars, tsiVars>>
       ELSE
           LET canCom == CanCommitWith(activeTip, flushedTip, BFI!CanCommitIndex(activeTip, flushedTip))
               newDb == IF canCom THEN activeTip ELSE bfiDbBest
               newDbCkpt == IF canCom THEN FALSE ELSE bfiDbAtCkpt
           IN /\ bfiBest' = activeTip
              /\ bfiIndexed' = bfiIndexed \cup BT!AOS[activeTip]
              /\ bfiDbBest' = newDb
              /\ bfiAtCkpt' = FALSE
              /\ bfiDbAtCkpt' = newDbCkpt
              /\ bfiLock' = CalcBfiLock(TRUE, activeTip, newDb, FALSE, newDbCkpt)
              /\ bfiSynced' = IF Mut = "stall_bfi_sync" THEN FALSE ELSE TRUE
              /\ UNCHANGED <<chainVars, vsVars, bfiEnabled, bfiInitFailed, csiVars, txiVars, tsiVars>>

SyncCSI ==
    /\ started
    /\ ~readErr
    /\ csiEnabled
    /\ ~csiSynced
    /\ IF ~CsiSyncReadable THEN
           /\ readErr' = TRUE
           /\ UNCHANGED <<started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned,
                          vsVars, bfiVars, csiVars, txiVars, tsiVars>>
       ELSE
           LET canCom == CanCommitWith(activeTip, flushedTip, CSI!CanCommitStats(activeTip, flushedTip))
               newDb == IF canCom THEN activeTip ELSE csiDbBest
           IN /\ csiBest' = activeTip
              /\ csiIndexed' = csiIndexed \cup BT!AOS[activeTip]
              /\ csiDbBest' = newDb
              /\ csiUtxos' = ExpectedUtxos(activeTip)
              /\ csiAmount' = ExpectedAmount(activeTip)
              /\ csiUnspendables' = ExpectedUnspendables(activeTip)
              /\ csiSubsidy' = ExpectedSubsidy(activeTip)
              /\ csiLock' = CalcCsiLock(TRUE, activeTip, newDb)
              /\ csiSynced' = TRUE
              /\ UNCHANGED <<chainVars, vsVars, bfiVars, csiEnabled, txiVars, tsiVars>>

SyncTXI ==
    /\ started
    /\ ~readErr
    /\ txiEnabled
    /\ ~txiSynced
    /\ IF ~TxiSyncReadable THEN
           /\ readErr' = TRUE
           /\ UNCHANGED <<started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned,
                          vsVars, bfiVars, csiVars, txiVars, tsiVars>>
       ELSE
           LET canCom == CanCommitWith(activeTip, flushedTip, TXI!CanCommitTxIndex(activeTip, flushedTip))
           IN /\ txiBest' = activeTip
              /\ txiIndexed' = txiIndexed \cup (BT!AOS[activeTip] \ {0})
              /\ txiDbBest' = IF canCom THEN activeTip ELSE txiDbBest
              /\ txiSynced' = TRUE
              /\ UNCHANGED <<chainVars, vsVars, bfiVars, csiVars, txiEnabled, txiRejected, tsiVars>>

SyncTSI ==
    /\ started
    /\ ~readErr
    /\ tsiEnabled
    /\ ~tsiSynced
    /\ IF ~TsiSyncReadable THEN
           /\ readErr' = TRUE
           /\ UNCHANGED <<started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned,
                          vsVars, bfiVars, csiVars, txiVars, tsiVars>>
       ELSE
           LET canCom == CanCommitWith(activeTip, flushedTip, TSI!CanCommitIndex(activeTip, flushedTip))
           IN /\ tsiBest' = activeTip
              /\ tsiIndexed' = BT!AOS[activeTip] \ {0}
              /\ tsiDbBest' = IF canCom THEN activeTip ELSE tsiDbBest
              /\ tsiSpender1' = ExpectedSpender1(activeTip)
              /\ tsiSynced' = TRUE
              /\ UNCHANGED <<chainVars, vsVars, bfiVars, csiVars, txiVars, tsiEnabled, tsiRejected>>

ConnectBlock(b) ==
    /\ started
    /\ ~readErr
    /\ b \in (IF AllowReorg THEN 1..(N - 1) ELSE {1})
    /\ b \notin haveData
    /\ CS!HeaderAcceptable(haveData, {}, b)
    /\ LET nextData == haveData \cup {b}
           targets == CS!MostWorkTargets(nextData, nextData, {}, activeTip)
           newTip == CHOOSE t \in targets : TRUE
           cseq == ConnectSeq(activeTip, newTip)
           evs == ConnEvsFor(cseq)
           isReorg == newTip # activeTip /\ activeTip \notin BT!AOS[newTip]
           forkH == BaseHeight + BT!Height[BT!Fork(activeTip, newTip)]
       IN /\ VS!VsQueueLen(VsAbsQueue) + Len(evs) <= MaxQ
          /\ haveData' = nextData
          /\ haveUndo' = haveUndo \cup Range(cseq)
          /\ activeTip' = newTip
          /\ vsQ' = vsQ \o evs
          /\ bfiLock' = IF isReorg /\ bfiLock > forkH THEN forkH ELSE bfiLock
          /\ csiLock' = IF isReorg /\ csiLock > forkH THEN forkH ELSE csiLock
    /\ UNCHANGED <<started, flushedTip, filePruned, havePruned, readErr, vsSubs,
                   bfiEnabled, bfiInitFailed, bfiSynced, bfiBest, bfiDbBest, bfiIndexed, bfiAtCkpt, bfiDbAtCkpt,
                   csiEnabled, csiSynced, csiBest, csiDbBest, csiIndexed, csiUtxos, csiAmount, csiUnspendables, csiSubsidy,
                   txiVars, tsiVars>>

FlushChainstate ==
    /\ started
    /\ ~readErr
    /\ flushedTip # activeTip
    /\ VS!VsQueueLen(VsAbsQueue) + 1 <= MaxQ
    /\ flushedTip' = activeTip
    /\ vsQ' = Append(vsQ, FlushEv(activeTip))
    /\ UNCHANGED <<started, haveData, haveUndo, activeTip, filePruned, havePruned, readErr, vsSubs,
                   bfiVars, csiVars, txiVars, tsiVars>>

SkipBlockConnected(best, b) ==
    \/ best = BT!NoBlock
    \/ Par[b] \notin BT!AOS[best]
    \/ (FixStaleBacklog /\ b \in BT!AOS[best])

ApplyBlockConnectedBFI(b) ==
    IF ~bfiEnabled \/ bfiInitFailed \/ ~bfiSynced \/ "bfi" \notin vsSubs \/ Mut = "stall_vs_dispatch" THEN
        [best |-> bfiBest, indexed |-> bfiIndexed, err |-> FALSE, upd |-> FALSE]
    ELSE IF SkipBlockConnected(bfiBest, b) THEN
        [best |-> bfiBest, indexed |-> bfiIndexed, err |-> FALSE, upd |-> FALSE]
    ELSE IF b \notin haveData \/ (b > 0 /\ b \notin haveUndo) THEN
        [best |-> bfiBest, indexed |-> bfiIndexed, err |-> TRUE, upd |-> FALSE]
    ELSE
        [best |-> b, indexed |-> bfiIndexed \cup BT!AOS[b], err |-> FALSE, upd |-> TRUE]

ApplyBlockConnectedCSI(b) ==
    IF ~csiEnabled \/ ~csiSynced \/ "csi" \notin vsSubs \/ Mut = "stall_vs_dispatch" THEN
        [best |-> csiBest, indexed |-> csiIndexed, utxos |-> csiUtxos,
         amount |-> csiAmount, unspend |-> csiUnspendables, subsidy |-> csiSubsidy, err |-> FALSE, upd |-> FALSE]
    ELSE IF SkipBlockConnected(csiBest, b) THEN
        [best |-> csiBest, indexed |-> csiIndexed, utxos |-> csiUtxos,
         amount |-> csiAmount, unspend |-> csiUnspendables, subsidy |-> csiSubsidy, err |-> FALSE, upd |-> FALSE]
    ELSE LET rew == BT!AOS[csiBest] \ BT!AOS[Par[b]]
             badRead == (b \notin haveData \/ (b > 0 /\ b \notin haveUndo))
                        \/ (\E r \in rew : r \notin haveData \/ (r > 0 /\ r \notin haveUndo))
             skipRew == (Mut = "no_rewind_on_reorg" /\ rew # {})
         IN IF badRead THEN
                [best |-> csiBest, indexed |-> csiIndexed, utxos |-> csiUtxos,
                 amount |-> csiAmount, unspend |-> csiUnspendables, subsidy |-> csiSubsidy, err |-> TRUE, upd |-> FALSE]
            ELSE IF skipRew THEN
                [best |-> b, indexed |-> csiIndexed \cup {b}, utxos |-> csiUtxos \cup {4},
                 amount |-> csiAmount + StepSubsidy, unspend |-> csiUnspendables,
                 subsidy |-> csiSubsidy + StepSubsidy, err |-> FALSE, upd |-> TRUE]
            ELSE
                [best |-> b, indexed |-> csiIndexed \cup BT!AOS[b], utxos |-> ExpectedUtxos(b),
                 amount |-> ExpectedAmount(b), unspend |-> ExpectedUnspendables(b),
                 subsidy |-> ExpectedSubsidy(b), err |-> FALSE, upd |-> TRUE]

ApplyBlockConnectedTXI(b) ==
    IF ~txiEnabled \/ ~txiSynced \/ "txi" \notin vsSubs \/ Mut = "stall_vs_dispatch" THEN
        [best |-> txiBest, indexed |-> txiIndexed, err |-> FALSE]
    ELSE IF SkipBlockConnected(txiBest, b) THEN
        [best |-> txiBest, indexed |-> txiIndexed, err |-> FALSE]
    ELSE IF b \notin haveData THEN
        [best |-> txiBest, indexed |-> txiIndexed, err |-> TRUE]
    ELSE
        [best |-> b, indexed |-> txiIndexed \cup (BT!AOS[b] \ {0}), err |-> FALSE]

ApplyBlockConnectedTSI(b) ==
    IF ~tsiEnabled \/ ~tsiSynced \/ "tsi" \notin vsSubs \/ Mut = "stall_vs_dispatch" THEN
        [best |-> tsiBest, indexed |-> tsiIndexed, sp1 |-> tsiSpender1, err |-> FALSE]
    ELSE IF SkipBlockConnected(tsiBest, b) THEN
        [best |-> tsiBest, indexed |-> tsiIndexed, sp1 |-> tsiSpender1, err |-> FALSE]
    ELSE LET rew == BT!AOS[tsiBest] \ BT!AOS[Par[b]]
             badRead == (b \notin haveData) \/ (\E r \in rew : r \notin haveData)
             skipRew == (Mut = "no_rewind_on_reorg" /\ rew # {})
         IN IF badRead THEN
                [best |-> tsiBest, indexed |-> tsiIndexed, sp1 |-> tsiSpender1, err |-> TRUE]
            ELSE IF skipRew THEN
                [best |-> b, indexed |-> tsiIndexed \cup {b}, sp1 |-> tsiSpender1, err |-> FALSE]
            ELSE
                [best |-> b, indexed |-> BT!AOS[b] \ {0}, sp1 |-> ExpectedSpender1(b), err |-> FALSE]

VsDispatch ==
    /\ started
    /\ ~readErr
    /\ vsQ # <<>>
    /\ LET ev == Head(vsQ)
       IN /\ vsQ' = Tail(vsQ)
          /\ IF ev.kind = "BlockConnected" THEN
                 LET rb == ApplyBlockConnectedBFI(ev.blk)
                     rc == ApplyBlockConnectedCSI(ev.blk)
                     rt == ApplyBlockConnectedTXI(ev.blk)
                     rs == ApplyBlockConnectedTSI(ev.blk)
                 IN /\ readErr' = (rb.err \/ rc.err \/ rt.err \/ rs.err)
                    /\ bfiBest' = rb.best
                    /\ bfiIndexed' = rb.indexed
                    /\ bfiLock' = IF rb.upd THEN CalcBfiLock(bfiEnabled, rb.best, bfiDbBest, bfiAtCkpt, bfiDbAtCkpt) ELSE bfiLock
                    /\ csiBest' = rc.best
                    /\ csiIndexed' = rc.indexed
                    /\ csiUtxos' = rc.utxos
                    /\ csiAmount' = rc.amount
                    /\ csiUnspendables' = rc.unspend
                    /\ csiSubsidy' = rc.subsidy
                    /\ csiLock' = IF rc.upd THEN CalcCsiLock(csiEnabled, rc.best, csiDbBest) ELSE csiLock
                    /\ txiBest' = rt.best
                    /\ txiIndexed' = rt.indexed
                    /\ tsiBest' = rs.best
                    /\ tsiIndexed' = rs.indexed
                    /\ tsiSpender1' = rs.sp1
                    /\ UNCHANGED <<started, haveData, haveUndo, activeTip, flushedTip, filePruned, havePruned, vsSubs,
                                   bfiEnabled, bfiInitFailed, bfiSynced, bfiDbBest, bfiAtCkpt, bfiDbAtCkpt,
                                   csiEnabled, csiSynced, csiDbBest,
                                   txiEnabled, txiRejected, txiSynced, txiDbBest,
                                   tsiEnabled, tsiRejected, tsiSynced, tsiDbBest>>
             ELSE
                 LET bfiCom == bfiEnabled /\ ~bfiInitFailed /\ bfiSynced /\ "bfi" \in vsSubs
                               /\ CanCommitWith(bfiBest, flushedTip, BFI!CanCommitIndex(bfiBest, flushedTip))
                     csiCom == csiEnabled /\ csiSynced /\ "csi" \in vsSubs
                               /\ CanCommitWith(csiBest, flushedTip, CSI!CanCommitStats(csiBest, flushedTip))
                     txiCom == txiEnabled /\ txiSynced /\ "txi" \in vsSubs
                               /\ CanCommitWith(txiBest, flushedTip, TXI!CanCommitTxIndex(txiBest, flushedTip))
                     tsiCom == tsiEnabled /\ tsiSynced /\ "tsi" \in vsSubs
                               /\ CanCommitWith(tsiBest, flushedTip, TSI!CanCommitIndex(tsiBest, flushedTip))
                     newBfiDb == IF bfiCom THEN bfiBest ELSE bfiDbBest
                     newBfiDbCkpt == IF bfiCom THEN FALSE ELSE bfiDbAtCkpt
                     newCsiDb == IF csiCom THEN csiBest ELSE csiDbBest
                 IN /\ bfiDbBest' = newBfiDb
                    /\ bfiDbAtCkpt' = newBfiDbCkpt
                    /\ bfiLock' = IF FixCommittedLock /\ bfiCom THEN CalcBfiLock(bfiEnabled, bfiBest, newBfiDb, bfiAtCkpt, newBfiDbCkpt) ELSE bfiLock
                    /\ csiDbBest' = newCsiDb
                    /\ csiLock' = IF FixCommittedLock /\ csiCom THEN CalcCsiLock(csiEnabled, csiBest, newCsiDb) ELSE csiLock
                    /\ txiDbBest' = IF txiCom THEN txiBest ELSE txiDbBest
                    /\ tsiDbBest' = IF tsiCom THEN tsiBest ELSE tsiDbBest
                    /\ UNCHANGED <<chainVars, vsSubs,
                                   bfiEnabled, bfiInitFailed, bfiSynced, bfiBest, bfiIndexed, bfiAtCkpt,
                                   csiEnabled, csiSynced, csiBest, csiIndexed, csiUtxos, csiAmount, csiUnspendables, csiSubsidy,
                                   txiEnabled, txiRejected, txiSynced, txiBest, txiIndexed,
                                   tsiEnabled, tsiRejected, tsiSynced, tsiBest, tsiIndexed, tsiSpender1>>

ManualPrune ==
    /\ started
    /\ ~readErr
    /\ PruneMode
    /\ LET toPrune == {f \in Files : CanPruneFile(f)}
       IN /\ toPrune # {}
          /\ VS!VsQueueLen(VsAbsQueue) + 1 <= MaxQ
          /\ filePruned' = [f \in Files |-> filePruned[f] \/ f \in toPrune]
          /\ havePruned' = TRUE
          /\ flushedTip' = activeTip
          /\ vsQ' = Append(vsQ, FlushEv(activeTip))
    /\ UNCHANGED <<started, haveData, haveUndo, activeTip, readErr, vsSubs,
                   bfiVars, csiVars, txiVars, tsiVars>>

RestartChangesState ==
    \/ vsQ # <<>>
    \/ flushedTip # activeTip
    \/ (bfiEnabled /\ ~bfiInitFailed /\ (bfiBest # bfiDbBest \/ bfiSynced # (bfiDbBest = activeTip) \/ bfiAtCkpt # bfiDbAtCkpt))
    \/ (csiEnabled /\ (csiBest # csiDbBest \/ csiSynced # (csiDbBest = activeTip)))
    \/ (txiEnabled /\ (txiBest # txiDbBest \/ txiSynced # (txiDbBest = activeTip)))
    \/ (tsiEnabled /\ (tsiBest # tsiDbBest \/ tsiSynced # (tsiDbBest = activeTip)))

Restart ==
    /\ started
    /\ ~readErr
    /\ AllowRestart
    /\ RestartChangesState
    /\ LET bfiFail == bfiEnabled /\ (bfiInitFailed \/ (bfiDbBest = 2 /\ 3 \in bfiIndexed))
       IN /\ flushedTip' = activeTip
          /\ vsQ' = <<>>
          /\ bfiInitFailed' = bfiFail
          /\ bfiBest' = IF bfiEnabled THEN bfiDbBest ELSE BT!NoBlock
          /\ bfiAtCkpt' = IF bfiEnabled THEN bfiDbAtCkpt ELSE InitBfiCkpt
          /\ bfiLock' = CalcBfiLock(bfiEnabled, bfiDbBest, bfiDbBest, bfiDbAtCkpt, bfiDbAtCkpt)
          /\ bfiSynced' = (bfiEnabled /\ ~bfiFail /\ bfiDbBest = activeTip)
          /\ csiBest' = IF csiEnabled THEN csiDbBest ELSE BT!NoBlock
          /\ csiLock' = CalcCsiLock(csiEnabled, csiDbBest, csiDbBest)
          /\ csiSynced' = (csiEnabled /\ csiDbBest = activeTip)
          /\ csiUtxos' = IF csiEnabled THEN ExpectedUtxos(csiDbBest) ELSE {}
          /\ csiAmount' = IF csiEnabled THEN ExpectedAmount(csiDbBest) ELSE 0
          /\ csiUnspendables' = IF csiEnabled THEN ExpectedUnspendables(csiDbBest) ELSE 0
          /\ csiSubsidy' = IF csiEnabled THEN ExpectedSubsidy(csiDbBest) ELSE 0
          /\ txiBest' = IF txiEnabled THEN txiDbBest ELSE BT!NoBlock
          /\ txiSynced' = (txiEnabled /\ txiDbBest = activeTip)
          /\ tsiBest' = IF tsiEnabled THEN tsiDbBest ELSE BT!NoBlock
          /\ tsiSynced' = (tsiEnabled /\ tsiDbBest = activeTip)
          /\ tsiSpender1' = IF tsiEnabled THEN ExpectedSpender1(tsiDbBest) ELSE BT!NoBlock
          /\ vsSubs' = (IF bfiEnabled /\ ~bfiFail THEN {"bfi"} ELSE {})
                       \cup (IF csiEnabled THEN {"csi"} ELSE {})
                       \cup (IF txiEnabled THEN {"txi"} ELSE {})
                       \cup (IF tsiEnabled THEN {"tsi"} ELSE {})
    /\ UNCHANGED <<started, haveData, haveUndo, activeTip, filePruned, havePruned, readErr,
                   bfiEnabled, bfiDbBest, bfiIndexed, bfiDbAtCkpt,
                   csiEnabled, csiDbBest, csiIndexed,
                   txiEnabled, txiRejected, txiDbBest, txiIndexed,
                   tsiEnabled, tsiRejected, tsiDbBest, tsiIndexed>>

Next ==
    \/ StartupInit
    \/ SyncBFI
    \/ SyncCSI
    \/ SyncTXI
    \/ SyncTSI
    \/ \E b \in 1..(N - 1) : ConnectBlock(b)
    \/ FlushChainstate
    \/ VsDispatch
    \/ ManualPrune
    \/ Restart

Spec == Init /\ [][Next]_vars

LiveSpec ==
    /\ Spec
    /\ WF_vars(StartupInit)
    /\ WF_vars(SyncBFI)
    /\ WF_vars(SyncCSI)
    /\ WF_vars(SyncTXI)
    /\ WF_vars(SyncTSI)
    /\ WF_vars(VsDispatch)
    /\ WF_vars(ManualPrune)

TypeOK ==
    /\ started \in BOOLEAN
    /\ haveData \subseteq Blocks
    /\ haveUndo \subseteq (Blocks \ {0})
    /\ activeTip \in Blocks
    /\ flushedTip \in Blocks
    /\ filePruned \in [Files -> BOOLEAN]
    /\ havePruned \in BOOLEAN
    /\ readErr \in BOOLEAN
    /\ vsSubs \subseteq VsSubsSet
    /\ \A i \in 1..Len(vsQ) : IsVsEvent(vsQ[i])
    /\ bfiEnabled \in BOOLEAN
    /\ bfiInitFailed \in BOOLEAN
    /\ bfiSynced \in BOOLEAN
    /\ bfiBest \in OptBlocks
    /\ bfiDbBest \in OptBlocks
    /\ bfiIndexed \subseteq Blocks
    /\ bfiAtCkpt \in BOOLEAN
    /\ bfiDbAtCkpt \in BOOLEAN
    /\ bfiLock \in -1..(BaseHeight + 3)
    /\ csiEnabled \in BOOLEAN
    /\ csiSynced \in BOOLEAN
    /\ csiBest \in OptBlocks
    /\ csiDbBest \in OptBlocks
    /\ csiIndexed \subseteq Blocks
    /\ csiUtxos \subseteq Coins
    /\ csiAmount \in Nat
    /\ csiUnspendables \in Nat
    /\ csiSubsidy \in Nat
    /\ csiLock \in -1..(BaseHeight + 3)
    /\ txiEnabled \in BOOLEAN
    /\ txiRejected \in BOOLEAN
    /\ txiSynced \in BOOLEAN
    /\ txiBest \in OptBlocks
    /\ txiDbBest \in OptBlocks
    /\ txiIndexed \subseteq Blocks
    /\ tsiEnabled \in BOOLEAN
    /\ tsiRejected \in BOOLEAN
    /\ tsiSynced \in BOOLEAN
    /\ tsiBest \in OptBlocks
    /\ tsiDbBest \in OptBlocks
    /\ tsiIndexed \subseteq Blocks
    /\ tsiSpender1 \in OptBlocks

ComponentInvs ==
    /\ BS!AbsTypeOK
    /\ BS!AbsUndoSubsetData
    /\ BFI!AbsTypeOK
    /\ BFI!AbsCommittedHeightBounded
    /\ (vsQ = <<>> => BFI!AbsSyncedCoversChain)
    /\ CSI!AbsTypeOK
    /\ CSI!AbsCommittedHeightBounded
    /\ CSI!AbsConservation
    /\ (vsQ = <<>> => CSI!AbsSyncedCoversChain)
    /\ TXI!AbsTypeOK
    /\ TXI!AbsGenesisExcluded
    /\ TXI!AbsCommittedHeightBounded
    /\ (vsQ = <<>> => TXI!AbsSyncedCoversNonGenesis)
    /\ TSI!AbsTypeOK
    /\ TSI!AbsCommittedHeightBounded
    /\ (vsQ = <<>> => TSI!AbsSyncedCoversChain)
    /\ VS!AbsTypeOK
    /\ VS!AbsQueueBound(MaxQ)
    /\ CS!AbsTypeOK
    /\ CS!AbsTipValid

PruneRespectsAllIndexLocks ==
    \A f \in Files :
        filePruned[f] =>
            /\ PruneMode
            /\ (bfiEnabled => FileLast[f] <= BS!PruneLockFloor(RealTipH, bfiLock))
            /\ (csiEnabled => FileLast[f] <= BS!PruneLockFloor(RealTipH, csiLock))

PruneRespectsKeepDepth ==
    \A f \in Files :
        filePruned[f] => FileLast[f] <= BS!PruneWindowFloor(RealTipH)

PruneCompatibleOnlyInPruneMode ==
    PruneMode =>
        /\ ~txiEnabled
        /\ ~tsiEnabled
        /\ (started => (txiRejected /\ tsiRejected))

IndexReadsNeverPruned ==
    /\ ~readErr
    /\ (filePruned[0] => (~BfiNeedsFile(0) /\ ~CsiNeedsFile(0)))
    /\ (filePruned[1] => (~BfiNeedsFile(1) /\ ~CsiNeedsFile(1)))

ActiveChainCoveredWhenSynced ==
    vsQ = <<>> =>
        /\ (bfiSynced => (bfiBest = activeTip /\ BFI!IsActiveChainCovered(activeTip, bfiIndexed)))
        /\ (csiSynced => (csiBest = activeTip /\ CSI!IsActiveChainStatsCovered(activeTip, csiIndexed)))
        /\ (txiSynced => (txiBest = activeTip /\ TXI!IsActiveNonGenesisCovered(activeTip, txiIndexed)))
        /\ (tsiSynced => (tsiBest = activeTip /\ TSI!IsActiveChainCovered(activeTip, tsiIndexed)))

CommittedWithinFlushedChain ==
    /\ (bfiDbBest # BT!NoBlock => BT!Height[bfiDbBest] <= BT!Height[flushedTip])
    /\ (csiDbBest # BT!NoBlock => BT!Height[csiDbBest] <= BT!Height[flushedTip])
    /\ (txiDbBest # BT!NoBlock => BT!Height[txiDbBest] <= BT!Height[flushedTip])
    /\ (tsiDbBest # BT!NoBlock => BT!Height[tsiDbBest] <= BT!Height[flushedTip])
    /\ (vsQ = <<>> /\ bfiDbBest # BT!NoBlock /\ bfiDbBest = bfiBest /\ bfiBest = activeTip => bfiDbBest \in BT!AOS[flushedTip])
    /\ (vsQ = <<>> /\ csiDbBest # BT!NoBlock /\ csiDbBest = csiBest /\ csiBest = activeTip => csiDbBest \in BT!AOS[flushedTip])

CoinStatsMatchesActiveBest ==
    csiEnabled =>
        /\ csiUtxos = ExpectedUtxos(csiBest)
        /\ csiAmount = ExpectedAmount(csiBest)
        /\ csiUnspendables = ExpectedUnspendables(csiBest)
        /\ csiSubsidy = ExpectedSubsidy(csiBest)

SpenderMatchesActiveBest ==
    (tsiEnabled /\ tsiSynced /\ vsQ = <<>>) =>
        tsiSpender1 = ExpectedSpender1(activeTip)

VsSerialAndBounded ==
    /\ VS!AbsSerialExecInv
    /\ VS!AbsQueueBound(MaxQ)

AllEnabledSynced ==
    /\ started
    /\ (bfiEnabled /\ ~bfiInitFailed => bfiSynced)
    /\ (csiEnabled => csiSynced)
    /\ (txiEnabled => txiSynced)
    /\ (tsiEnabled => tsiSynced)

AllEnabledAtTip ==
    /\ AllEnabledSynced
    /\ (bfiEnabled /\ ~bfiInitFailed => bfiBest = activeTip)
    /\ (csiEnabled => csiBest = activeTip)
    /\ (txiEnabled => txiBest = activeTip)
    /\ (tsiEnabled => tsiBest = activeTip)

AllEnabledEventuallySynced ==
    <>AllEnabledSynced

IndexesCatchUpToTip ==
    (activeTip = 4) ~> (AllEnabledAtTip /\ vsQ = <<>>)

PrunableFilesEventuallyPruned ==
    (PruneMode /\ activeTip \in {1, 2, 3, 4}) ~> (filePruned[0] /\ filePruned[1])

WNoBothFilesPruned ==
    ~(filePruned[0] /\ filePruned[1])

WNoBufferProtectedFile1 ==
    ~(PruneMode /\ InitBfiCkpt /\ bfiAtCkpt /\ activeTip = 1 /\ filePruned[0] /\ ~filePruned[1] /\ csiSynced)

WNoReorgAllFourSynced ==
    ~(~PruneMode /\ activeTip = 4 /\ vsQ = <<>> /\ bfiSynced /\ csiSynced /\ txiSynced /\ tsiSynced /\ tsiSpender1 = 3)

WNoRestartRecovery ==
    ~(activeTip = 4 /\ csiBest = 2 /\ csiDbBest = 2 /\ ~csiSynced /\ vsQ = <<>>)

====
