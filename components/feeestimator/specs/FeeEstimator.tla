---- MODULE FeeEstimator ----
EXTENDS FeeEstimatorCore

CONSTANTS
  Mode,
  MaxSteps,
  FixUnderflow,
  FixHeightJump,
  FixConsFallback,
  FixFailReason,
  Mut

VARIABLES
  nBestSeenHeight,
  firstRecordedHeight,
  historicalFirst,
  historicalBest,
  mapMemPoolTxs,
  shortStats,
  medStats,
  longStats,
  trackedTxs,
  untrackedTxs,
  disk,
  lastQuery,
  staleIgnored,
  hadFailAvg,
  hadReload,
  evictedOldUnzeroed,
  decayCheckFailed,
  writeSpanBad,
  lastAct,
  steps

vars == <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
          mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs,
          disk, lastQuery, staleIgnored, hadFailAvg, hadReload,
          evictedOldUnzeroed, decayCheckFailed, writeSpanBad, lastAct, steps>>

DefaultBuckets == <<100, 200, 500, INF_FEERATE>>
NB == 4
OLDEST_HIST == 6048
FEES_FILE_VERSION == 309900

EmptyShort == MakeStats(NB, 3, 1, 1, 2)
EmptyMed == MakeStats(NB, 3, 2, 1, 2)
EmptyLong == MakeStats(NB, 3, 4, 1, 2)

ConsEconShort == [EmptyShort EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 10 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 10 * 100 * FP ELSE IF b = 3 THEN 2 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b = 1 THEN 9 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0]]]

ConsEconMed == [EmptyMed EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 10 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 10 * 100 * FP ELSE IF b = 3 THEN 2 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b = 1 THEN 9 * FP ELSE IF b = 3 THEN 1 * FP ELSE 0]]]

ConsEconLong == [EmptyLong EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 10 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 10 * 100 * FP ELSE IF b = 3 THEN 2 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b = 1 THEN 9 * FP ELSE IF b = 3 THEN 1 * FP ELSE 0]]]

MonotoneShort == [EmptyShort EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 2 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 2 * 100 * FP ELSE IF b = 3 THEN 2 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b = 1 THEN 2 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0]]]

MonotoneMed == [EmptyMed EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 2 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 2 * 100 * FP ELSE IF b = 3 THEN 2 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b = 3 /\ p = 3 THEN 2 * FP ELSE 0]]]

CombineShort == [EmptyShort EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b \in {1, 2, 3} THEN 32 ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 32 * 100 ELSE IF b = 2 THEN 32 * 200 ELSE IF b = 3 THEN 32 * 500 ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b \in {2, 3} THEN 32 ELSE IF b = 1 THEN 0 ELSE 0]]]

ReasonsMed == [EmptyMed EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 4 * FP ELSE IF b = 2 THEN 4 * FP ELSE IF b = 3 THEN 4 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 4 * 100 * FP ELSE IF b = 2 THEN 4 * 200 * FP ELSE IF b = 3 THEN 4 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |->
    IF b = 3 THEN 4 * FP
    ELSE IF b = 2 THEN (IF p >= 2 THEN 4 * FP ELSE 3 * FP)
    ELSE IF b = 1 THEN (IF p >= 3 THEN 4 * FP ELSE 2 * FP)
    ELSE 0]]]

ReasonsShort == [EmptyShort EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 1 THEN 4 * FP ELSE IF b = 2 THEN 4 * FP ELSE IF b = 3 THEN 4 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 1 THEN 4 * 100 * FP ELSE IF b = 2 THEN 4 * 200 * FP ELSE IF b = 3 THEN 4 * 500 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |->
    IF b = 3 THEN 4 * FP
    ELSE IF b = 2 THEN (IF p >= 3 THEN 4 * FP ELSE 3 * FP)
    ELSE IF b = 1 THEN (IF p >= 3 THEN 4 * FP ELSE 2 * FP)
    ELSE 0]]]

ReasonsLong == [EmptyLong EXCEPT
  !.txCtAvg = [b \in 1..NB |-> IF b = 3 THEN 4 * FP ELSE IF b = 4 THEN 4 * FP ELSE 0],
  !.feerateAvg = [b \in 1..NB |-> IF b = 3 THEN 4 * 500 * FP ELSE IF b = 4 THEN 4 * 1000 * FP ELSE 0],
  !.confAvg = [p \in 1..3 |-> [b \in 1..NB |-> IF b = 4 THEN 4 * FP ELSE IF b = 3 THEN 2 * FP ELSE 0]]]

EmptyQuery == [
  valid |-> FALSE,
  target |-> 0,
  maxU |-> 0,
  econFee |-> 0,
  consFee |-> 0,
  econReason |-> "NONE",
  consReason |-> "NONE",
  econRet |-> 0,
  consRet |-> 0,
  rawShort |-> 0,
  rawMed |-> 0,
  rawLong |-> 0,
  depFee |-> 0,
  rShortPassMem |-> 0,
  rShortFailMem |-> 0,
  rMedPassMem |-> 0,
  rMedFailMem |-> 0,
  rLongPassMem |-> 0,
  rLongFailMem |-> 0,
  smartPassStart |-> -1,
  smartPassEnd |-> -1,
  smartFailStart |-> -1,
  smartFailEnd |-> -1,
  smartT2 |-> 0,
  smartT3 |-> 0,
  maxTarget |-> 0,
  frEcon |-> [ok |-> FALSE, num |-> 0, den |-> 0, tgt |-> 0],
  frCons |-> [ok |-> FALSE, num |-> 0, den |-> 0, tgt |-> 0]
]

NoAct == [op |-> "init", tid |-> 0, h |-> 0, fee |-> 0, why |-> "ok", txs |-> {}, ret |-> FALSE]

TrackLastAct == Mode \in {"link_lifecycle", "link_persist", "link_fail_decay", "link_underflow", "link_jump"}

SetAct(a) == IF TrackLastAct THEN a ELSE NoAct

InvalidReasons == {"bypass", "package", "notcurrent", "parents"}

TxFlags(why) == [bypassed |-> why = "bypass",
                 inPackage |-> why = "package",
                 current |-> why /= "notcurrent",
                 noParents |-> why /= "parents"]

ValidForFeeEstimation(f) == ~f.bypassed /\ ~f.inPackage /\ f.current /\ f.noParents

FeeRateResult(r) ==
  IF r.fee = 0 THEN [ok |-> FALSE, num |-> 0, den |-> 0, tgt |-> r.returnedTarget]
  ELSE [ok |-> TRUE, num |-> r.fee, den |-> 1000, tgt |-> r.returnedTarget]

TxIds ==
  IF Mode \in {"link_lifecycle", "link_persist", "persist_reload"} THEN 1..2
  ELSE IF Mode \in {"link_underflow", "link_jump"} THEN 1..2
  ELSE 1..3

Init ==
  /\ mapMemPoolTxs = [x \in {} |-> [height |-> 0, bucket |-> 1, feerate |-> 100]]
  /\ trackedTxs = 0
  /\ untrackedTxs = 0
  /\ disk = [present |-> FALSE, version |-> 0, bestSeen |-> 0, histFirst |-> 0, histBest |-> 0,
             short |-> EmptyShort, med |-> EmptyMed, long |-> EmptyLong]
  /\ lastQuery = EmptyQuery
  /\ staleIgnored = FALSE
  /\ hadFailAvg = FALSE
  /\ hadReload = FALSE
  /\ evictedOldUnzeroed = FALSE
  /\ decayCheckFailed = FALSE
  /\ writeSpanBad = FALSE
  /\ lastAct = NoAct
  /\ steps = 0
  /\ IF Mode \in {"cons_vs_econ", "link_cons_econ"} THEN
       /\ nBestSeenHeight = 10
       /\ firstRecordedHeight = 0
       /\ historicalFirst = 1
       /\ historicalBest = 10
       /\ shortStats = ConsEconShort
       /\ medStats = ConsEconMed
       /\ longStats = ConsEconLong
     ELSE IF Mode \in {"monotone", "link_monotone"} THEN
       /\ nBestSeenHeight = 10
       /\ firstRecordedHeight = 0
       /\ historicalFirst = 1
       /\ historicalBest = 10
       /\ shortStats = MonotoneShort
       /\ medStats = MonotoneMed
       /\ longStats = EmptyLong
     ELSE IF Mode \in {"bucket_combine", "link_combine"} THEN
       /\ nBestSeenHeight = 10
       /\ firstRecordedHeight = 0
       /\ historicalFirst = 1
       /\ historicalBest = 10
       /\ shortStats = CombineShort
       /\ medStats = EmptyMed
       /\ longStats = EmptyLong
     ELSE IF Mode = "fail_reason" THEN
       /\ nBestSeenHeight = 10
       /\ firstRecordedHeight = 0
       /\ historicalFirst = 1
       /\ historicalBest = 10
       /\ shortStats = EmptyShort
       /\ medStats = EmptyMed
       /\ longStats = EmptyLong
     ELSE IF Mode \in {"reasons_all", "link_reasons", "persist_reload"} THEN
       /\ nBestSeenHeight = 10
       /\ firstRecordedHeight = 0
       /\ historicalFirst = 1
       /\ historicalBest = 10
       /\ shortStats = ReasonsShort
       /\ medStats = ReasonsMed
       /\ longStats = ReasonsLong
     ELSE
       /\ nBestSeenHeight = 0
       /\ firstRecordedHeight = 0
       /\ historicalFirst = 0
       /\ historicalBest = 0
       /\ shortStats = EmptyShort
       /\ medStats = EmptyMed
       /\ longStats = EmptyLong

DoAddTx(txid, txH, fee, valid) ==
  IF txid \in DOMAIN mapMemPoolTxs THEN
    UNCHANGED <<mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs>>
  ELSE IF txH /= nBestSeenHeight /\ Mut /= "allow_mismatched_tx_height" THEN
    UNCHANGED <<mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs>>
  ELSE IF ~valid THEN
    /\ untrackedTxs' = untrackedTxs + 1
    /\ UNCHANGED <<mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs>>
  ELSE
    LET b == BucketIndex(DefaultBuckets, fee)
    IN /\ trackedTxs' = trackedTxs + 1
       /\ mapMemPoolTxs' = [x \in (DOMAIN mapMemPoolTxs) \cup {txid} |->
            IF x = txid THEN [height |-> txH, bucket |-> b, feerate |-> fee]
            ELSE mapMemPoolTxs[x]]
       /\ shortStats' = NewTxStats(shortStats, txH, b)
       /\ medStats' = NewTxStats(medStats, txH, b)
       /\ longStats' = NewTxStats(longStats, txH, b)
       /\ UNCHANGED untrackedTxs

RemoveKey(m, k) == [x \in (DOMAIN m) \ {k} |-> m[x]]

ProcessTransaction(txid, txH, fee, why) ==
  /\ steps < MaxSteps
  /\ DoAddTx(txid, txH, fee, ValidForFeeEstimation(TxFlags(why)))
  /\ lastAct' = SetAct([op |-> "tx", tid |-> txid, h |-> txH, fee |-> fee, why |-> why, txs |-> {}, ret |-> FALSE])
  /\ steps' = steps + 1
  /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                 disk, lastQuery, staleIgnored, hadFailAvg,
                 hadReload, evictedOldUnzeroed,
                 decayCheckFailed, writeSpanBad>>

RemoveTx(txid) ==
  /\ steps < MaxSteps
  /\ txid \in DOMAIN mapMemPoolTxs
  /\ LET info == mapMemPoolTxs[txid]
         s1 == RemoveTxStats(shortStats, info.height, nBestSeenHeight, info.bucket, FALSE, Mut)
         m1 == RemoveTxStats(medStats, info.height, nBestSeenHeight, info.bucket, FALSE, Mut)
         l1 == RemoveTxStats(longStats, info.height, nBestSeenHeight, info.bucket, FALSE, Mut)
         anyFail == (\E p \in 1..s1.maxPeriods : s1.failAvg[p][info.bucket] > shortStats.failAvg[p][info.bucket])
         oldEnough == nBestSeenHeight > info.height /\ (nBestSeenHeight - info.height) >= shortStats.scale
     IN /\ shortStats' = s1
        /\ medStats' = m1
        /\ longStats' = l1
        /\ mapMemPoolTxs' = RemoveKey(mapMemPoolTxs, txid)
        /\ hadFailAvg' = (hadFailAvg \/ anyFail)
        /\ evictedOldUnzeroed' = (evictedOldUnzeroed \/ (oldEnough /\ ~anyFail))
        /\ lastAct' = SetAct([NoAct EXCEPT !.op = "remove", !.tid = txid, !.ret = TRUE])
        /\ steps' = steps + 1
        /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                       trackedTxs, untrackedTxs, disk, lastQuery, staleIgnored,
                       hadReload, decayCheckFailed, writeSpanBad>>

RemoveUntracked(txid) ==
  /\ steps < MaxSteps
  /\ txid \notin DOMAIN mapMemPoolTxs
  /\ lastAct' = SetAct([NoAct EXCEPT !.op = "remove", !.tid = txid, !.ret = FALSE])
  /\ steps' = steps + 1
  /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                 mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs,
                 disk, lastQuery, staleIgnored, hadFailAvg,
                 hadReload, evictedOldUnzeroed,
                 decayCheckFailed, writeSpanBad>>

RECURSIVE ProcessBlockTxsRec(_, _, _, _, _, _, _, _)
ProcessBlockTxsRec(txSet, h, mp, sSt, mSt, lSt, cnt, mut) ==
  IF txSet = {} THEN
    [mp |-> mp, s |-> sSt, m |-> mSt, l |-> lSt, cnt |-> cnt]
  ELSE
    LET tid == CHOOSE x \in txSet : \A y \in txSet : x <= y
        rest == txSet \ {tid}
    IN IF tid \notin DOMAIN mp THEN
         ProcessBlockTxsRec(rest, h, mp, sSt, mSt, lSt, cnt, mut)
       ELSE
         LET info == mp[tid]
             s1 == RemoveTxStats(sSt, info.height, h, info.bucket, TRUE, mut)
             m1 == RemoveTxStats(mSt, info.height, h, info.bucket, TRUE, mut)
             l1 == RemoveTxStats(lSt, info.height, h, info.bucket, TRUE, mut)
             mp1 == RemoveKey(mp, tid)
             btc == h - info.height
         IN IF btc <= 0 THEN
              ProcessBlockTxsRec(rest, h, mp1, s1, m1, l1, cnt, mut)
            ELSE
              LET s2 == RecordStats(s1, btc, info.bucket, info.feerate, mut)
                  m2 == RecordStats(m1, btc, info.bucket, info.feerate, mut)
                  l2 == RecordStats(l1, btc, info.bucket, info.feerate, mut)
              IN ProcessBlockTxsRec(rest, h, mp1, s2, m2, l2, cnt + 1, mut)

ProcessBlock(h, confSet) ==
  /\ steps < MaxSteps
  /\ lastAct' = SetAct([NoAct EXCEPT !.op = "block", !.h = h, !.txs = confSet])
  /\ IF h <= nBestSeenHeight /\ Mut /= "allow_stale_block" THEN
       /\ staleIgnored' = TRUE
       /\ steps' = steps + 1
       /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                      mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs,
                      disk, lastQuery, hadFailAvg, hadReload,
                      evictedOldUnzeroed, decayCheckFailed, writeSpanBad>>
     ELSE
       LET oldBest == nBestSeenHeight
           sClr == ClearRangeStats(shortStats, oldBest, h, FixHeightJump, Mut)
           mClr == ClearRangeStats(medStats, oldBest, h, FixHeightJump, Mut)
           lClr == ClearRangeStats(longStats, oldBest, h, FixHeightJump, Mut)
           sDec == UpdateMovingAveragesStats(sClr, Mut)
           mDec == UpdateMovingAveragesStats(mClr, Mut)
           lDec == UpdateMovingAveragesStats(lClr, Mut)
           prevSum == SumRangeRec(shortStats.txCtAvg, 1, NB, 0)
           decSum == SumRangeRec(sDec.txCtAvg, 1, NB, 0)
           decBad == (prevSum > 0 /\ decSum >= prevSum)
           res == ProcessBlockTxsRec(confSet, h, mapMemPoolTxs, sDec, mDec, lDec, 0, Mut)
       IN /\ nBestSeenHeight' = h
          /\ shortStats' = res.s
          /\ medStats' = res.m
          /\ longStats' = res.l
          /\ mapMemPoolTxs' = res.mp
          /\ firstRecordedHeight' = IF firstRecordedHeight = 0 /\ res.cnt > 0 THEN h ELSE firstRecordedHeight
          /\ trackedTxs' = 0
          /\ untrackedTxs' = 0
          /\ decayCheckFailed' = (decayCheckFailed \/ decBad)
          /\ steps' = steps + 1
          /\ UNCHANGED <<historicalFirst, historicalBest, disk, lastQuery,
                         staleIgnored, hadFailAvg, hadReload,
                         evictedOldUnzeroed, writeSpanBad>>

RECURSIVE FlushUnconfRec(_, _, _, _, _, _)
FlushUnconfRec(mp, bestH, sSt, mSt, lSt, mut) ==
  IF DOMAIN mp = {} THEN
    [mp |-> mp, s |-> sSt, m |-> mSt, l |-> lSt]
  ELSE
    LET tid == CHOOSE x \in DOMAIN mp : \A y \in DOMAIN mp : x <= y
        info == mp[tid]
        s1 == RemoveTxStats(sSt, info.height, bestH, info.bucket, FALSE, mut)
        m1 == RemoveTxStats(mSt, info.height, bestH, info.bucket, FALSE, mut)
        l1 == RemoveTxStats(lSt, info.height, bestH, info.bucket, FALSE, mut)
    IN FlushUnconfRec(RemoveKey(mp, tid), bestH, s1, m1, l1, mut)

FlushUnconfirmed ==
  /\ steps < MaxSteps
  /\ LET res == FlushUnconfRec(mapMemPoolTxs, nBestSeenHeight, shortStats, medStats, longStats, Mut)
         anyFail == (\E p \in 1..res.s.maxPeriods, b \in 1..NB : res.s.failAvg[p][b] > shortStats.failAvg[p][b])
     IN /\ mapMemPoolTxs' = res.mp
        /\ shortStats' = res.s
        /\ medStats' = res.m
        /\ longStats' = res.l
        /\ hadFailAvg' = (hadFailAvg \/ anyFail)
        /\ lastAct' = SetAct([NoAct EXCEPT !.op = "flush"])
        /\ steps' = steps + 1
        /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                       trackedTxs, untrackedTxs, disk, lastQuery, staleIgnored,
                       hadReload, evictedOldUnzeroed,
                       decayCheckFailed, writeSpanBad>>

DoWriteDisk(sSt, mSt, lSt) ==
  LET bSpan == BlockSpanOp(firstRecordedHeight, nBestSeenHeight)
      hSpan == HistoricalBlockSpanOp(historicalFirst, historicalBest, nBestSeenHeight, OLDEST_HIST)
      useCur == IF Mut = "wrong_span_write" THEN bSpan >= hSpan ELSE bSpan > (hSpan \div 2)
      wFirst == IF useCur THEN firstRecordedHeight ELSE historicalFirst
      wBest == IF useCur THEN nBestSeenHeight ELSE historicalBest
  IN [present |-> TRUE,
      version |-> FEES_FILE_VERSION,
      bestSeen |-> nBestSeenHeight,
      histFirst |-> wFirst,
      histBest |-> wBest,
      short |-> [sSt EXCEPT !.unconfTxs = ZeroUnconf(GetMaxConfirms(sSt), NB), !.oldUnconfTxs = ZeroVec(NB)],
      med |-> [mSt EXCEPT !.unconfTxs = ZeroUnconf(GetMaxConfirms(mSt), NB), !.oldUnconfTxs = ZeroVec(NB)],
      long |-> [lSt EXCEPT !.unconfTxs = ZeroUnconf(GetMaxConfirms(lSt), NB), !.oldUnconfTxs = ZeroVec(NB)]]

ExpectedWriteFirst ==
  LET bSpan == BlockSpanOp(firstRecordedHeight, nBestSeenHeight)
      hSpan == HistoricalBlockSpanOp(historicalFirst, historicalBest, nBestSeenHeight, OLDEST_HIST)
  IN IF bSpan > (hSpan \div 2) THEN firstRecordedHeight ELSE historicalFirst

WriteDisk ==
  /\ steps < MaxSteps
  /\ LET d == DoWriteDisk(shortStats, medStats, longStats)
     IN /\ disk' = d
        /\ writeSpanBad' = (writeSpanBad \/ d.histFirst /= ExpectedWriteFirst)
  /\ lastAct' = SetAct([NoAct EXCEPT !.op = "write"])
  /\ steps' = steps + 1
  /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                 mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs,
                 lastQuery, staleIgnored, hadFailAvg, hadReload,
                 evictedOldUnzeroed, decayCheckFailed>>

FlushAll ==
  /\ steps < MaxSteps
  /\ LET res == FlushUnconfRec(mapMemPoolTxs, nBestSeenHeight, shortStats, medStats, longStats, Mut)
         anyFail == (\E p \in 1..res.s.maxPeriods, b \in 1..NB : res.s.failAvg[p][b] > shortStats.failAvg[p][b])
         d == DoWriteDisk(res.s, res.m, res.l)
     IN /\ mapMemPoolTxs' = res.mp
        /\ shortStats' = res.s
        /\ medStats' = res.m
        /\ longStats' = res.l
        /\ disk' = d
        /\ hadFailAvg' = (hadFailAvg \/ anyFail)
        /\ writeSpanBad' = (writeSpanBad \/ d.histFirst /= ExpectedWriteFirst)
        /\ lastAct' = SetAct([NoAct EXCEPT !.op = "flushall"])
        /\ steps' = steps + 1
        /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                       trackedTxs, untrackedTxs, lastQuery, staleIgnored,
                       hadReload, evictedOldUnzeroed,
                       decayCheckFailed>>

ReloadFresh ==
  /\ steps < MaxSteps
  /\ disk.present
  /\ nBestSeenHeight' = disk.bestSeen
  /\ firstRecordedHeight' = 0
  /\ historicalFirst' = disk.histFirst
  /\ historicalBest' = disk.histBest
  /\ mapMemPoolTxs' = [x \in {} |-> [height |-> 0, bucket |-> 1, feerate |-> 100]]
  /\ shortStats' = disk.short
  /\ medStats' = disk.med
  /\ longStats' = disk.long
  /\ trackedTxs' = 0
  /\ untrackedTxs' = 0
  /\ hadReload' = TRUE
  /\ lastAct' = SetAct([NoAct EXCEPT !.op = "reload"])
  /\ steps' = steps + 1
  /\ UNCHANGED <<disk, lastQuery, staleIgnored, hadFailAvg,
                 evictedOldUnzeroed, decayCheckFailed, writeSpanBad>>

QueryEstimates(tgt) ==
  /\ steps < MaxSteps
  /\ LET econ == EstimateSmartFee(shortStats, medStats, longStats, DefaultBuckets, tgt, FALSE,
                                  firstRecordedHeight, historicalFirst, historicalBest,
                                  nBestSeenHeight, OLDEST_HIST,
                                  FixUnderflow, FixConsFallback, FixFailReason, Mut)
         cons == EstimateSmartFee(shortStats, medStats, longStats, DefaultBuckets, tgt, TRUE,
                                  firstRecordedHeight, historicalFirst, historicalBest,
                                  nBestSeenHeight, OLDEST_HIST,
                                  FixUnderflow, FixConsFallback, FixFailReason, Mut)
         rShort == EstimateRawFee(shortStats, medStats, longStats, DefaultBuckets, tgt, 17, 20, "short",
                                  nBestSeenHeight, FixUnderflow, Mut)
         rMed == EstimateRawFee(shortStats, medStats, longStats, DefaultBuckets, tgt, 17, 20, "medium",
                                nBestSeenHeight, FixUnderflow, Mut)
         rLong == EstimateRawFee(shortStats, medStats, longStats, DefaultBuckets, tgt, 17, 20, "long",
                                 nBestSeenHeight, FixUnderflow, Mut)
         dep == EstimateFeeDeprecated(shortStats, medStats, longStats, DefaultBuckets, tgt,
                                      nBestSeenHeight, FixUnderflow, Mut)
         t2Cons == EstimateSmartFee(shortStats, medStats, longStats, DefaultBuckets, 2, TRUE,
                                    firstRecordedHeight, historicalFirst, historicalBest,
                                    nBestSeenHeight, OLDEST_HIST,
                                    FixUnderflow, FixConsFallback, FixFailReason, Mut)
         t3Cons == EstimateSmartFee(shortStats, medStats, longStats, DefaultBuckets, 3, TRUE,
                                    firstRecordedHeight, historicalFirst, historicalBest,
                                    nBestSeenHeight, OLDEST_HIST,
                                    FixUnderflow, FixConsFallback, FixFailReason, Mut)
         maxU == MaxUsableEstimateOp(GetMaxConfirms(longStats), firstRecordedHeight,
                                     historicalFirst, historicalBest, nBestSeenHeight, OLDEST_HIST)
     IN /\ lastQuery' = [
             valid |-> TRUE,
             target |-> tgt,
             maxU |-> maxU,
             econFee |-> econ.fee,
             consFee |-> cons.fee,
             econReason |-> econ.reason,
             consReason |-> cons.reason,
             econRet |-> econ.returnedTarget,
             consRet |-> cons.returnedTarget,
             rawShort |-> rShort.fee,
             rawMed |-> rMed.fee,
             rawLong |-> rLong.fee,
             depFee |-> dep,
             rShortPassMem |-> rShort.est.pass.inMempool,
             rShortFailMem |-> rShort.est.fail.inMempool,
             rMedPassMem |-> rMed.est.pass.inMempool,
             rMedFailMem |-> rMed.est.fail.inMempool,
             rLongPassMem |-> rLong.est.pass.inMempool,
             rLongFailMem |-> rLong.est.fail.inMempool,
             smartPassStart |-> econ.est.pass.start,
             smartPassEnd |-> econ.est.pass.end,
             smartFailStart |-> econ.est.fail.start,
             smartFailEnd |-> econ.est.fail.end,
             smartT2 |-> t2Cons.fee,
             smartT3 |-> t3Cons.fee,
             maxTarget |-> GetMaxConfirms(longStats),
             frEcon |-> FeeRateResult(econ),
             frCons |-> FeeRateResult(cons)]
        /\ lastAct' = SetAct([NoAct EXCEPT !.op = "query", !.h = tgt])
        /\ steps' = steps + 1
        /\ UNCHANGED <<nBestSeenHeight, firstRecordedHeight, historicalFirst, historicalBest,
                       mapMemPoolTxs, shortStats, medStats, longStats, trackedTxs, untrackedTxs,
                       disk, staleIgnored, hadFailAvg, hadReload,
                       evictedOldUnzeroed, decayCheckFailed, writeSpanBad>>

ActProcessTx ==
  \/ (Mode = "lifecycle" /\
       (\/ \E tid \in TxIds, fee \in {100, 500} : ProcessTransaction(tid, nBestSeenHeight, fee, "ok")
        \/ ProcessTransaction(1, nBestSeenHeight, 100, "notcurrent")
        \/ ProcessTransaction(1, nBestSeenHeight + 1, 100, "ok")))
  \/ (Mode = "underflow" /\
       \E tid \in TxIds : ProcessTransaction(tid, nBestSeenHeight, 100, "ok"))
  \/ (Mode = "height_jump" /\
       ProcessTransaction(1, nBestSeenHeight, 100, "ok"))
  \/ (Mode = "link_lifecycle" /\
       (\/ \E tid \in {1, 2}, fee \in {100, 500} :
             tid \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(tid, nBestSeenHeight, fee, "ok")
        \/ \E tid \in DOMAIN mapMemPoolTxs :
             ProcessTransaction(tid, mapMemPoolTxs[tid].height, mapMemPoolTxs[tid].feerate, "ok")
        \/ \E why \in InvalidReasons :
             1 \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(1, nBestSeenHeight, 100, why)
        \/ (2 \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(2, nBestSeenHeight + 1, 100, "ok"))))
  \/ (Mode = "link_persist" /\
       \E tid \in {1, 2} : tid \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(tid, nBestSeenHeight, 500, "ok"))
  \/ (Mode = "link_underflow" /\
       \E tid \in {1, 2} : tid \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(tid, nBestSeenHeight, 100, "ok"))
  \/ (Mode = "link_jump" /\
       1 \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(1, nBestSeenHeight, 100, "ok"))
  \/ (Mode = "persist_reload" /\
       \E tid \in {1, 2}, fee \in {100, 500} :
         tid \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(tid, nBestSeenHeight, fee, "ok"))
  \/ (Mode = "link_fail_decay" /\
       \E tid \in {1, 2} : tid \notin DOMAIN mapMemPoolTxs /\ ProcessTransaction(tid, nBestSeenHeight, 500, "ok"))

ActRemoveTx ==
  \/ (Mode \in {"lifecycle", "height_jump", "persist_reload", "link_fail_decay"} /\
       \E tid \in DOMAIN mapMemPoolTxs : RemoveTx(tid))
  \/ (Mode = "link_lifecycle" /\ \E tid \in {1, 2} : RemoveTx(tid) \/ RemoveUntracked(tid))
  \/ (Mode = "link_jump" /\ 1 \in DOMAIN mapMemPoolTxs /\ RemoveTx(1))

ActProcessBlock ==
  \/ (Mode = "lifecycle" /\
       (\/ \E cs \in SUBSET (DOMAIN mapMemPoolTxs) : ProcessBlock(nBestSeenHeight + 1, cs)
        \/ (nBestSeenHeight > 0 /\ ProcessBlock(nBestSeenHeight - 1, {}))))
  \/ (Mode \in {"underflow", "persist_reload", "link_underflow", "link_persist", "link_fail_decay"} /\
       \E cs \in SUBSET (DOMAIN mapMemPoolTxs) : ProcessBlock(nBestSeenHeight + 1, cs))
  \/ (Mode = "height_jump" /\
       \E delta \in {1, 2, 4}, cs \in SUBSET (DOMAIN mapMemPoolTxs) :
         ProcessBlock(nBestSeenHeight + delta, cs))
  \/ (Mode = "link_lifecycle" /\
       (\/ \E cs \in SUBSET {1, 2} : ProcessBlock(nBestSeenHeight + 1, cs)
        \/ \E h \in {nBestSeenHeight - 1, nBestSeenHeight} :
             nBestSeenHeight >= 1 /\ ProcessBlock(h, DOMAIN mapMemPoolTxs)))
  \/ (Mode = "link_jump" /\
       \E delta \in {1, 4} : ProcessBlock(nBestSeenHeight + delta, {}))

ActFlushUnconfirmed ==
  Mode \in {"lifecycle", "height_jump", "persist_reload", "link_persist"} /\ DOMAIN mapMemPoolTxs /= {} /\ FlushUnconfirmed

ActWriteDisk ==
  \/ (Mode \in {"lifecycle", "persist_reload"} /\ WriteDisk)
  \/ (Mode = "link_persist" /\ nBestSeenHeight >= 1 /\ ~disk.present /\ WriteDisk)

ActFlushAll ==
  Mode = "link_persist" /\ nBestSeenHeight >= 1 /\ ~disk.present /\ FlushAll

ActReloadFresh ==
  \/ (Mode \in {"lifecycle", "persist_reload"} /\ disk.present /\ ReloadFresh)
  \/ (Mode = "link_persist" /\ disk.present /\ ~hadReload /\ ReloadFresh)

ActQueryEstimates ==
  \/ (Mode = "lifecycle" /\ \E tgt \in {0, 1, 2, 3, 4} : QueryEstimates(tgt))
  \/ (Mode = "persist_reload" /\ \E tgt \in {0, 1, 2, 4, 13} : QueryEstimates(tgt))
  \/ (Mode = "underflow" /\ \E tgt \in {1, 2, 3, 4} : QueryEstimates(tgt))
  \/ (Mode = "height_jump" /\ \E tgt \in {1, 2} : QueryEstimates(tgt))
  \/ (Mode \in {"cons_vs_econ", "monotone", "fail_reason", "bucket_combine", "reasons_all",
                "link_cons_econ", "link_monotone", "link_combine", "link_reasons"} /\
       \E tgt \in {0, 1, 2, 3, 4, 6, 13} : QueryEstimates(tgt))
  \/ (Mode \in {"link_lifecycle", "link_underflow"} /\ \E tgt \in {1, 2, 4} : QueryEstimates(tgt))
  \/ (Mode = "link_persist" /\ hadReload /\ QueryEstimates(2))
  \/ (Mode = "link_jump" /\ nBestSeenHeight >= 4 /\ QueryEstimates(1))
  \/ (Mode = "link_fail_decay" /\ steps = MaxSteps - 1 /\ QueryEstimates(1))

Next ==
  \/ ActProcessTx
  \/ ActRemoveTx
  \/ ActProcessBlock
  \/ ActFlushUnconfirmed
  \/ ActWriteDisk
  \/ ActFlushAll
  \/ ActReloadFresh
  \/ ActQueryEstimates

Spec == Init /\ [][Next]_vars

TypeOK ==
  /\ nBestSeenHeight >= 0
  /\ firstRecordedHeight >= 0
  /\ historicalFirst >= 0
  /\ historicalBest >= 0
  /\ trackedTxs >= 0
  /\ untrackedTxs >= 0
  /\ steps >= 0 /\ steps <= MaxSteps

StatsNonNegative(st) ==
  /\ \A b \in 1..NB : st.txCtAvg[b] >= 0 /\ st.feerateAvg[b] >= 0 /\ st.oldUnconfTxs[b] >= 0
  /\ \A p \in 1..st.maxPeriods, b \in 1..NB : st.confAvg[p][b] >= 0 /\ st.failAvg[p][b] >= 0
  /\ \A s \in 0..(GetMaxConfirms(st) - 1), b \in 1..NB : st.unconfTxs[s][b] >= 0

UnconfNonNegativeInv ==
  /\ StatsNonNegative(shortStats)
  /\ StatsNonNegative(medStats)
  /\ StatsNonNegative(longStats)

TrackedCountInBucket(b) ==
  Cardinality({tid \in DOMAIN mapMemPoolTxs : mapMemPoolTxs[tid].bucket = b})

UnconfConservationInv ==
  \A b \in 1..NB :
    /\ TotalUnconfInBucket(shortStats, b) = TrackedCountInBucket(b)
    /\ TotalUnconfInBucket(medStats, b) = TrackedCountInBucket(b)
    /\ TotalUnconfInBucket(longStats, b) = TrackedCountInBucket(b)

StatsConfMonotone(st) ==
  \A b \in 1..NB :
    /\ \A p \in 1..(st.maxPeriods - 1) : st.confAvg[p][b] <= st.confAvg[p + 1][b]
    /\ st.confAvg[st.maxPeriods][b] <= st.txCtAvg[b]

ConfMonotonePeriodsInv ==
  /\ StatsConfMonotone(shortStats)
  /\ StatsConfMonotone(medStats)
  /\ StatsConfMonotone(longStats)

StatsFailMonotone(st) ==
  \A b \in 1..NB :
    \A p \in 1..(st.maxPeriods - 1) : st.failAvg[p][b] >= st.failAvg[p + 1][b]

FailMonotonePeriodsInv ==
  /\ StatsFailMonotone(shortStats)
  /\ StatsFailMonotone(medStats)
  /\ StatsFailMonotone(longStats)

HeightSpanInv ==
  /\ (firstRecordedHeight = 0 \/ firstRecordedHeight <= nBestSeenHeight)
  /\ historicalFirst <= historicalBest
  /\ historicalBest <= nBestSeenHeight

MaxUsableBoundInv ==
  LET m == MaxUsableEstimateOp(GetMaxConfirms(longStats), firstRecordedHeight,
                               historicalFirst, historicalBest, nBestSeenHeight, OLDEST_HIST)
  IN /\ m >= 0
     /\ m <= GetMaxConfirms(longStats)

EstimateRangeInv ==
  lastQuery.valid =>
    /\ lastQuery.econFee >= 0 /\ lastQuery.econFee <= 1000
    /\ lastQuery.consFee >= 0 /\ lastQuery.consFee <= 1000
    /\ lastQuery.rawShort >= 0 /\ lastQuery.rawShort <= 1000
    /\ lastQuery.rawMed >= 0 /\ lastQuery.rawMed <= 1000
    /\ lastQuery.rawLong >= 0 /\ lastQuery.rawLong <= 1000
    /\ lastQuery.depFee >= 0 /\ lastQuery.depFee <= 1000

TargetClampInv ==
  lastQuery.valid =>
    LET maxU == lastQuery.maxU
    IN /\ (lastQuery.target <= 0 \/ lastQuery.target > GetMaxConfirms(longStats)) =>
            (lastQuery.econFee = 0 /\ lastQuery.consFee = 0 /\ lastQuery.econRet = lastQuery.target)
       /\ (lastQuery.target = 1 /\ maxU >= 2) => (lastQuery.econRet = 2 /\ lastQuery.consRet = 2)
       /\ (lastQuery.target >= 1 /\ lastQuery.target <= GetMaxConfirms(longStats) /\ maxU <= 1) =>
            (lastQuery.econFee = 0 /\ lastQuery.consFee = 0)

DeprecatedFeeTarget1Inv ==
  (lastQuery.valid /\ lastQuery.target <= 1) => lastQuery.depFee = 0

TrueExtraInBucket(b, confT) ==
  Cardinality({tid \in DOMAIN mapMemPoolTxs :
    mapMemPoolTxs[tid].bucket = b /\ nBestSeenHeight - mapMemPoolTxs[tid].height >= confT})

NoUnderflowExtraInv ==
  \A b \in 1..NB :
    /\ \A t \in 1..GetMaxConfirms(shortStats) :
         ExtraForBucket(shortStats, t, b, nBestSeenHeight, FixUnderflow) = TrueExtraInBucket(b, t)
    /\ \A t \in 1..GetMaxConfirms(medStats) :
         ExtraForBucket(medStats, t, b, nBestSeenHeight, FixUnderflow) = TrueExtraInBucket(b, t)
    /\ \A t \in 1..GetMaxConfirms(longStats) :
         ExtraForBucket(longStats, t, b, nBestSeenHeight, FixUnderflow) = TrueExtraInBucket(b, t)

ConservativeGeEconomicalInv ==
  (lastQuery.valid /\ lastQuery.econFee > 0) => lastQuery.consFee >= lastQuery.econFee

TargetMonotoneInv ==
  (lastQuery.valid /\ lastQuery.smartT2 > 0 /\ lastQuery.smartT3 > 0) =>
    lastQuery.smartT3 <= lastQuery.smartT2

FailReasonNoneInv ==
  lastQuery.valid =>
    /\ (lastQuery.econFee = 0 => lastQuery.econReason = "NONE")
    /\ (lastQuery.consFee = 0 => lastQuery.consReason = "NONE")

DecayAppliedInv == ~decayCheckFailed

FailAvgTrackedInv == ~evictedOldUnzeroed

NoAgedNonBlockRemovalFailInv ==
  /\ ~hadFailAvg
  /\ historicalFirst = 0 =>
       \A p \in 1..shortStats.maxPeriods, b \in 1..NB : shortStats.failAvg[p][b] = 0

NoFailWithoutEvictionInv ==
  (~hadFailAvg /\ historicalFirst = 0) =>
    (\A p \in 1..shortStats.maxPeriods, b \in 1..NB : shortStats.failAvg[p][b] = 0)

WriteSpanRuleInv == ~writeSpanBad

ConsUsesLongHorizonInv ==
  (Mode = "reasons_all" /\ lastQuery.valid /\ lastQuery.target = 2) =>
    lastQuery.consFee = 1000

HasReason(r) ==
  lastQuery.valid /\
    ((lastQuery.econFee > 0 /\ lastQuery.econReason = r) \/
     (lastQuery.consFee > 0 /\ lastQuery.consReason = r))

WNoHalfReason == ~HasReason("HALF_ESTIMATE")
WNoFullReason == ~HasReason("FULL_ESTIMATE")
WNoDoubleReason == ~HasReason("DOUBLE_ESTIMATE")
WNoConsReason == ~HasReason("CONSERVATIVE")
WNoOldUnconf == \A b \in 1..NB : shortStats.oldUnconfTxs[b] = 0
WNoFailAvg == ~hadFailAvg
WNoReload == ~hadReload
WNoStaleIgnored == ~staleIgnored
WNoBucketCombine ==
  ~(lastQuery.valid /\ lastQuery.smartPassStart >= 0 /\ lastQuery.smartPassEnd > lastQuery.smartPassStart /\
    \E i \in 1..(NB - 1) : lastQuery.smartPassStart < DefaultBuckets[i] /\ DefaultBuckets[i] < lastQuery.smartPassEnd)

====
