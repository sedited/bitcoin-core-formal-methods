---- MODULE BlockStorage ----
EXTENDS Integers, Sequences, FiniteSets, Util, BlockTree

CONSTANTS
    KeepDepth,
    PruneLockBuf,
    TailExtras,
    LockHeights,
    PruneReqHeights,
    MaxReloads,
    Mut

VARIABLES
    haveData,
    haveUndo,
    everHadData,
    blkFile,
    fileBlocks,
    hFirst,
    hLast,
    pruned,
    blkOnDisk,
    revOnDisk,
    curFile,
    tipH,
    tailAdded,
    havePruned,
    pruneLock,
    reloads,
    lastPrunedMaxH,
    lastPruneLimit,
    lastOp,
    isPruned,
    availAll

vars == <<haveData, haveUndo, everHadData, blkFile, fileBlocks, hFirst, hLast,
          pruned, blkOnDisk, revOnDisk, curFile, tipH, tailAdded, havePruned,
          pruneLock, reloads, lastPrunedMaxH, lastPruneLimit, lastOp,
          isPruned, availAll>>

Blocks == 0..(N - 1)
Files == {0, 1}
EmptyOp == [kind |-> "init", arg |-> 0]

MaxFileCap(f) == IF f = 0 THEN 3 ELSE 2

RECURSIVE ContigTip(_, _)
ContigTip(h, hd) ==
    IF h + 1 < N /\ (\E b \in hd : Height[b] = h + 1) THEN
        ContigTip(h + 1, hd)
    ELSE h

PruneLockCap(tH, pl) ==
    IF pl = -1 THEN tH
    ELSE Max(1, Min(tH, pl - PruneLockBuf - 1))

EffectivePruneEnd(tH, pl, reqH) ==
    LET lCap == IF Mut = "ignore_prune_lock" THEN tH ELSE PruneLockCap(tH, pl)
        rCap == Min(lCap, reqH)
        kCap == IF Mut = "ignore_keep_depth" THEN tH ELSE Max(0, tH - KeepDepth)
    IN Min(rCap, kCap)

CanPruneFile(f, pEnd) ==
    /\ f < curFile
    /\ ~pruned[f]
    /\ fileBlocks[f] > 0
    /\ (IF Mut = "prune_ignore_hlast" THEN hFirst[f] <= pEnd ELSE hLast[f] <= pEnd)

PrunedSet(hp, hd, ev) == {b \in Blocks : hp /\ b \notin hd /\ b \in ev}

AvailAll(hd) == AOS[N - 1] \subseteq hd

ObsNext ==
    /\ isPruned' = PrunedSet(havePruned', haveData', everHadData')
    /\ availAll' = AvailAll(haveData')

Init ==
    /\ isPruned = {}
    /\ availAll = AvailAll({0})
    /\ haveData = {0}
    /\ haveUndo = {}
    /\ everHadData = {0}
    /\ blkFile = [b \in Blocks |-> IF b = 0 THEN 0 ELSE -1]
    /\ fileBlocks = [f \in Files |-> IF f = 0 THEN 1 ELSE 0]
    /\ hFirst = [f \in Files |-> 0]
    /\ hLast = [f \in Files |-> 0]
    /\ pruned = [f \in Files |-> FALSE]
    /\ blkOnDisk = [f \in Files |-> IF f = 0 THEN TRUE ELSE FALSE]
    /\ revOnDisk = [f \in Files |-> FALSE]
    /\ curFile = 0
    /\ tipH = 0
    /\ tailAdded = FALSE
    /\ havePruned = FALSE
    /\ pruneLock = -1
    /\ reloads = 0
    /\ lastPrunedMaxH = -1
    /\ lastPruneLimit = -1
    /\ lastOp = EmptyOp

ReceiveBlock ==
    /\ ~tailAdded
    /\ \E b \in Blocks \ haveData :
        LET dstFile == IF fileBlocks[curFile] >= MaxFileCap(curFile) THEN curFile + 1 ELSE curFile
            oldCnt == fileBlocks[dstFile]
            nHaveData == haveData \cup {b}
            nBlkFile == [blkFile EXCEPT ![b] = dstFile]
            nTipH == ContigTip(tipH, nHaveData)
            newlyConn == {k \in nHaveData : Height[k] > tipH /\ Height[k] <= nTipH}
            nHaveUndo == haveUndo \cup newlyConn
            nRevFiles == {nBlkFile[k] : k \in newlyConn}
        IN /\ dstFile \in Files
           /\ haveData' = nHaveData
           /\ haveUndo' = nHaveUndo
           /\ everHadData' = everHadData \cup {b}
           /\ blkFile' = nBlkFile
           /\ fileBlocks' = [fileBlocks EXCEPT ![dstFile] = oldCnt + 1]
           /\ hFirst' = [hFirst EXCEPT ![dstFile] = IF oldCnt = 0 THEN Height[b] ELSE Min(hFirst[dstFile], Height[b])]
           /\ hLast' = [hLast EXCEPT ![dstFile] = IF oldCnt = 0 THEN Height[b] ELSE Max(hLast[dstFile], Height[b])]
           /\ blkOnDisk' = [blkOnDisk EXCEPT ![dstFile] = TRUE]
           /\ revOnDisk' = [f \in Files |-> revOnDisk[f] \/ (f \in nRevFiles)]
           /\ curFile' = dstFile
           /\ tipH' = nTipH
           /\ lastOp' = [kind |-> "recv_blk", arg |-> b]
           /\ UNCHANGED <<pruned, tailAdded, havePruned, pruneLock, reloads, lastPrunedMaxH, lastPruneLimit>>

AdvanceTail ==
    /\ ~tailAdded
    /\ tipH = N - 1
    /\ \E ex \in TailExtras :
        /\ tipH' = KeepDepth + ex
        /\ curFile' = 2
        /\ tailAdded' = TRUE
        /\ lastOp' = [kind |-> "advance_tail", arg |-> ex]
        /\ UNCHANGED <<haveData, haveUndo, everHadData, blkFile, fileBlocks, hFirst, hLast,
                       pruned, blkOnDisk, revOnDisk, havePruned, pruneLock, reloads,
                       lastPrunedMaxH, lastPruneLimit>>

SetPruneLock ==
    /\ pruneLock = -1
    /\ \E lh \in LockHeights :
        /\ pruneLock' = lh
        /\ lastOp' = [kind |-> "set_lock", arg |-> lh]
        /\ UNCHANGED <<haveData, haveUndo, everHadData, blkFile, fileBlocks, hFirst, hLast,
                       pruned, blkOnDisk, revOnDisk, curFile, tipH, tailAdded, havePruned,
                       reloads, lastPrunedMaxH, lastPruneLimit>>

ClearPruneLock ==
    /\ pruneLock # -1
    /\ pruneLock' = -1
    /\ lastOp' = [kind |-> "clear_lock", arg |-> 0]
    /\ UNCHANGED <<haveData, haveUndo, everHadData, blkFile, fileBlocks, hFirst, hLast,
                   pruned, blkOnDisk, revOnDisk, curFile, tipH, tailAdded, havePruned,
                   reloads, lastPrunedMaxH, lastPruneLimit>>

PruneManual ==
    /\ tailAdded
    /\ \E reqH \in PruneReqHeights :
        LET pEnd == EffectivePruneEnd(tipH, pruneLock, reqH)
            trueLimit == Min(Min(PruneLockCap(tipH, pruneLock), reqH), Max(0, tipH - KeepDepth))
            toPrune == {f \in Files : CanPruneFile(f, pEnd)}
            prunedBlks == {b \in Blocks : b \in haveData /\ blkFile[b] \in toPrune}
            maxPrunedH == IF toPrune = {} THEN -1 ELSE MaxOf({hLast[f] : f \in toPrune})
        IN /\ haveData' = IF Mut = "prune_keeps_have_data" THEN haveData ELSE haveData \ prunedBlks
           /\ haveUndo' = IF Mut = "prune_keeps_have_undo" THEN haveUndo ELSE haveUndo \ prunedBlks
           /\ blkFile' = [b \in Blocks |-> IF b \in prunedBlks THEN 0 ELSE blkFile[b]]
           /\ fileBlocks' = [f \in Files |-> IF f \in toPrune THEN 0 ELSE fileBlocks[f]]
           /\ hFirst' = [f \in Files |-> IF f \in toPrune THEN 0 ELSE hFirst[f]]
           /\ hLast' = [f \in Files |-> IF f \in toPrune THEN 0 ELSE hLast[f]]
           /\ pruned' = [f \in Files |-> pruned[f] \/ (f \in toPrune)]
           /\ blkOnDisk' = [f \in Files |-> IF f \in toPrune THEN FALSE ELSE blkOnDisk[f]]
           /\ revOnDisk' = [f \in Files |-> IF f \in toPrune THEN FALSE ELSE revOnDisk[f]]
           /\ havePruned' = IF Mut = "prune_no_flag" THEN havePruned ELSE (havePruned \/ toPrune # {})
           /\ lastPrunedMaxH' = maxPrunedH
           /\ lastPruneLimit' = trueLimit
           /\ lastOp' = [kind |-> "prune", arg |-> reqH]
           /\ UNCHANGED <<everHadData, curFile, tipH, tailAdded, pruneLock, reloads>>

FlushAndReload ==
    /\ reloads < MaxReloads
    /\ havePruned' = IF Mut = "reload_loses_pruned_flag" THEN FALSE ELSE havePruned
    /\ pruneLock' = -1
    /\ reloads' = reloads + 1
    /\ lastPrunedMaxH' = -1
    /\ lastPruneLimit' = -1
    /\ lastOp' = [kind |-> "reload", arg |-> 0]
    /\ UNCHANGED <<haveData, haveUndo, everHadData, blkFile, fileBlocks, hFirst, hLast,
                   pruned, blkOnDisk, revOnDisk, curFile, tipH, tailAdded>>

Next ==
    /\ \/ ReceiveBlock
       \/ AdvanceTail
       \/ SetPruneLock
       \/ ClearPruneLock
       \/ PruneManual
       \/ FlushAndReload
    /\ ObsNext

Spec == Init /\ [][Next]_vars

TypeOK ==
    /\ haveData \subseteq Blocks
    /\ haveUndo \subseteq Blocks
    /\ everHadData \subseteq Blocks
    /\ DOMAIN blkFile = Blocks
    /\ \A b \in Blocks : blkFile[b] \in {-1, 0, 1}
    /\ DOMAIN fileBlocks = Files
    /\ \A f \in Files : fileBlocks[f] \in 0..MaxFileCap(f)
    /\ DOMAIN hFirst = Files
    /\ DOMAIN hLast = Files
    /\ DOMAIN pruned = Files
    /\ \A f \in Files : pruned[f] \in BOOLEAN
    /\ DOMAIN blkOnDisk = Files
    /\ \A f \in Files : blkOnDisk[f] \in BOOLEAN
    /\ DOMAIN revOnDisk = Files
    /\ \A f \in Files : revOnDisk[f] \in BOOLEAN
    /\ curFile \in {0, 1, 2}
    /\ tipH >= 0
    /\ tailAdded \in BOOLEAN
    /\ havePruned \in BOOLEAN
    /\ pruneLock \in ({-1} \cup LockHeights)
    /\ reloads \in 0..MaxReloads
    /\ lastPrunedMaxH \in ({-1} \cup Blocks)
    /\ lastPruneLimit >= -1
    /\ isPruned \subseteq Blocks
    /\ availAll \in BOOLEAN

UndoImpliesData ==
    /\ ~(0 \in haveUndo)
    /\ \A b \in Blocks : b \in haveUndo => b \in haveData

PrunedFileBlocksCleared ==
    \A f \in Files :
        pruned[f] =>
            /\ fileBlocks[f] = 0
            /\ ~blkOnDisk[f]
            /\ ~revOnDisk[f]
            /\ \A b \in haveData : blkFile[b] # f

DataMatchesFiles ==
    \A b \in haveData :
        /\ blkFile[b] \in Files
        /\ ~pruned[blkFile[b]]
        /\ blkOnDisk[blkFile[b]]

PruneFloorAndLockRespected ==
    /\ \A b \in everHadData : Height[b] > tipH - KeepDepth => b \in haveData
    /\ lastPrunedMaxH # -1 => lastPrunedMaxH <= lastPruneLimit

HavePrunedConsistent ==
    /\ (\E f \in Files : pruned[f]) => havePruned
    /\ (\E b \in everHadData : ~(b \in haveData)) => havePruned
    /\ \A b \in isPruned : (~(b \in haveUndo) /\ blkFile[b] = 0 /\ (\E f \in Files : pruned[f]))

WNoPrunedFile ==
    ~(\E f \in Files : pruned[f])

WNoPrunedAfterReload ==
    ~(havePruned /\ reloads > 0)

WNoOutOfOrderBlockProtected ==
    ~(tailAdded /\ lastPruneLimit # -1 /\ ~pruned[0] /\ hLast[0] > lastPruneLimit)

MaxBlockFiles == Cardinality({f \in Files : blkOnDisk[f]})
MaxUnprunedBlocks == Cardinality(haveData)
MaxUndoBlocks == Cardinality(haveUndo)

====
