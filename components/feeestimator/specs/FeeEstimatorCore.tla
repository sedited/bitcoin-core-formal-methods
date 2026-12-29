---- MODULE FeeEstimatorCore ----
EXTENDS Integers, Sequences, FiniteSets, Util

FP == 64

INF_FEERATE == 1000000

Mod2_32(m) == ((65536 % m) * (65536 % m)) % m

UnderflowSlot(h, confct, bins, fixUnderflow) ==
  IF confct <= h THEN (h - confct) % bins
  ELSE IF fixUnderflow THEN -1
  ELSE (Mod2_32(bins) + bins - ((confct - h) % bins)) % bins

ZeroVec(nb) == [b \in 1..nb |-> 0]

ZeroMat(rows, nb) == [r \in 1..rows |-> ZeroVec(nb)]

ZeroUnconf(bins, nb) == [s \in 0..(bins - 1) |-> ZeroVec(nb)]

MakeStats(nb, maxPeriods, scale, decayNum, decayDen) == [
  nb |-> nb,
  maxPeriods |-> maxPeriods,
  scale |-> scale,
  decayNum |-> decayNum,
  decayDen |-> decayDen,
  txCtAvg |-> ZeroVec(nb),
  feerateAvg |-> ZeroVec(nb),
  confAvg |-> ZeroMat(maxPeriods, nb),
  failAvg |-> ZeroMat(maxPeriods, nb),
  unconfTxs |-> ZeroUnconf(maxPeriods * scale, nb),
  oldUnconfTxs |-> ZeroVec(nb)
]

GetMaxConfirms(st) == st.maxPeriods * st.scale

BucketIndex(buckets, val) ==
  LET ge == {i \in 1..Len(buckets) : buckets[i] >= val}
  IN IF ge = {} THEN -1
     ELSE CHOOSE i \in ge : \A j \in ge : i <= j

ClearCurrentStats(st, h) ==
  LET bins == GetMaxConfirms(st)
      slot == h % bins
  IN [st EXCEPT
        !.oldUnconfTxs = [b \in 1..st.nb |-> st.oldUnconfTxs[b] + st.unconfTxs[slot][b]],
        !.unconfTxs[slot] = ZeroVec(st.nb)]

RECURSIVE ClearRangeRec(_, _, _, _)
ClearRangeRec(st, h, hTo, rem) ==
  IF h > hTo \/ rem = 0 THEN st
  ELSE ClearRangeRec(ClearCurrentStats(st, h), h + 1, hTo, rem - 1)

ClearRangeStats(st, oldBest, newBest, fixJump, mut) ==
  IF mut = "skip_clear_current" THEN st
  ELSE IF fixJump THEN ClearRangeRec(st, oldBest + 1, newBest, GetMaxConfirms(st))
  ELSE ClearCurrentStats(st, newBest)

NewTxStats(st, h, b) ==
  LET slot == h % GetMaxConfirms(st)
  IN [st EXCEPT !.unconfTxs[slot][b] = @ + 1]

RemoveTxStats(st, entryH, bestH, b, inBlock, mut) ==
  LET bins == GetMaxConfirms(st)
      blocksAgo == IF bestH = 0 THEN 0 ELSE bestH - entryH
  IN IF blocksAgo < 0 THEN st
     ELSE
       LET st1 ==
             IF blocksAgo >= bins THEN
               IF st.oldUnconfTxs[b] > 0 THEN
                 [st EXCEPT !.oldUnconfTxs[b] = @ - 1]
               ELSE st
             ELSE
               LET slot == entryH % bins
               IN IF st.unconfTxs[slot][b] > 0 THEN
                    [st EXCEPT !.unconfTxs[slot][b] = @ - 1]
                  ELSE st
           doFail ==
             IF mut = "skip_fail_avg" THEN FALSE
             ELSE IF mut = "record_inblock_fail" THEN blocksAgo >= st.scale
             ELSE (~inBlock) /\ (blocksAgo >= st.scale)
           periodsAgo == blocksAgo \div st.scale
       IN IF doFail THEN
            [st1 EXCEPT !.failAvg = [p \in 1..st1.maxPeriods |->
              IF p <= periodsAgo THEN [st1.failAvg[p] EXCEPT ![b] = @ + FP]
              ELSE st1.failAvg[p]]]
          ELSE st1

PeriodCeil(n, scale) == (n + scale - 1) \div scale

RecordStats(st, blocksToConfirm, b, feerate, mut) ==
  IF blocksToConfirm < 1 THEN st
  ELSE
    LET pConf == IF mut = "wrong_period_floor"
                 THEN Max(1, blocksToConfirm \div st.scale)
                 ELSE PeriodCeil(blocksToConfirm, st.scale)
    IN [st EXCEPT
          !.confAvg = [p \in 1..st.maxPeriods |->
            IF p >= pConf THEN [st.confAvg[p] EXCEPT ![b] = @ + FP]
            ELSE st.confAvg[p]],
          !.txCtAvg[b] = @ + FP,
          !.feerateAvg[b] = @ + feerate * FP]

DecayVal(v, num, den) == (v * num) \div den

UpdateMovingAveragesStats(st, mut) ==
  IF mut = "skip_decay" THEN st
  ELSE [st EXCEPT
    !.confAvg = [p \in 1..st.maxPeriods |->
      [b \in 1..st.nb |-> DecayVal(st.confAvg[p][b], st.decayNum, st.decayDen)]],
    !.failAvg = [p \in 1..st.maxPeriods |->
      [b \in 1..st.nb |-> DecayVal(st.failAvg[p][b], st.decayNum, st.decayDen)]],
    !.feerateAvg = [b \in 1..st.nb |-> DecayVal(st.feerateAvg[b], st.decayNum, st.decayDen)],
    !.txCtAvg = [b \in 1..st.nb |-> DecayVal(st.txCtAvg[b], st.decayNum, st.decayDen)]]

RECURSIVE SumUnconfSlotsRec(_, _, _, _)
SumUnconfSlotsRec(st, b, slot, acc) ==
  IF slot < 0 THEN acc + st.oldUnconfTxs[b]
  ELSE SumUnconfSlotsRec(st, b, slot - 1, acc + st.unconfTxs[slot][b])

TotalUnconfInBucket(st, b) ==
  SumUnconfSlotsRec(st, b, GetMaxConfirms(st) - 1, 0)

RECURSIVE ExtraLoop(_, _, _, _, _, _, _)
ExtraLoop(st, b, blockHeight, fixUnderflow, confct, maxC, acc) ==
  IF confct >= maxC THEN acc + st.oldUnconfTxs[b]
  ELSE
    LET slot == UnderflowSlot(blockHeight, confct, maxC, fixUnderflow)
        add == IF slot = -1 THEN 0 ELSE st.unconfTxs[slot][b]
    IN ExtraLoop(st, b, blockHeight, fixUnderflow, confct + 1, maxC, acc + add)

ExtraForBucket(st, confTarget, b, blockHeight, fixUnderflow) ==
  ExtraLoop(st, b, blockHeight, fixUnderflow, confTarget, GetMaxConfirms(st), 0)

EmptyBucket == [
  start |-> -1,
  end |-> -1,
  inMempool |-> 0
]

NoEst == [
  found |-> FALSE,
  num |-> 0,
  den |-> 1,
  rounded |-> -1,
  pass |-> EmptyBucket,
  fail |-> EmptyBucket,
  scale |-> 0
]

RatGt(a, b) ==
  IF ~a.found THEN FALSE
  ELSE IF ~b.found THEN TRUE
  ELSE a.num * b.den > b.num * a.den

RatLt(a, b) ==
  IF ~a.found THEN b.found
  ELSE IF ~b.found THEN FALSE
  ELSE a.num * b.den < b.num * a.den

RoundHalfUp(num, den) ==
  (2 * num + den) \div (2 * den)

RECURSIVE SumRangeRec(_, _, _, _)
SumRangeRec(vec, lo, hi, acc) ==
  IF lo > hi THEN acc
  ELSE SumRangeRec(vec, lo + 1, hi, acc + vec[lo])

RECURSIVE MedianBucketRec(_, _, _, _, _)
MedianBucketRec(st, j, hi, rem2, defRes) ==
  IF j > hi THEN defRes
  ELSE IF 2 * st.txCtAvg[j] < rem2 THEN
         MedianBucketRec(st, j + 1, hi, rem2 - 2 * st.txCtAvg[j], defRes)
       ELSE
         [found |-> TRUE, num |-> st.feerateAvg[j], den |-> st.txCtAvg[j]]

BucketStart(buckets, idx) == IF idx > 1 THEN buckets[idx - 1] ELSE 0

RECURSIVE EstScanRec(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)
EstScanRec(st, buckets, confTarget, pTarget, suffNum, suffDen, succNum, succDen,
           blockHeight, fixUnderflow, b, curNear, curFar, bestNear, bestFar,
           nConf, partialNum, totalNum, failNum, extraNum,
           foundAns, newRange, passing, passB, failB) ==
  IF b < 1 THEN
    LET minB == Min(bestNear, bestFar)
        maxB == Max(bestNear, bestFar)
        txSum == SumRangeRec(st.txCtAvg, minB, maxB, 0)
        med == IF foundAns /\ txSum /= 0
               THEN MedianBucketRec(st, minB, maxB, txSum, [found |-> FALSE, num |-> 0, den |-> 1])
               ELSE [found |-> FALSE, num |-> 0, den |-> 1]
        passB1 == IF foundAns /\ txSum /= 0
                  THEN [passB EXCEPT !.start = BucketStart(buckets, minB), !.end = buckets[maxB]]
                  ELSE passB
        failB1 == IF passing /\ ~newRange
                  THEN LET fMin == Min(curNear, curFar)
                           fMax == Max(curNear, curFar)
                       IN [start |-> BucketStart(buckets, fMin),
                           end |-> buckets[fMax],
                           inMempool |-> extraNum]
                  ELSE failB
    IN [found |-> med.found,
        num |-> med.num,
        den |-> med.den,
        rounded |-> IF med.found THEN RoundHalfUp(med.num, med.den) ELSE -1,
        pass |-> passB1,
        fail |-> failB1,
        scale |-> st.scale]
  ELSE
    LET cNear == IF newRange THEN b ELSE curNear
        cFar == b
        nConf1 == nConf + st.confAvg[pTarget][b]
        pNum1 == partialNum + st.txCtAvg[b]
        tNum1 == totalNum + st.txCtAvg[b]
        fNum1 == failNum + st.failAvg[pTarget][b]
        eNum1 == extraNum + ExtraForBucket(st, confTarget, b, blockHeight, fixUnderflow)
        insufficient == pNum1 * suffDen * (st.decayDen - st.decayNum) < FP * suffNum * st.decayDen
    IN IF insufficient THEN
         EstScanRec(st, buckets, confTarget, pTarget, suffNum, suffDen, succNum, succDen,
                    blockHeight, fixUnderflow, b - 1, cNear, cFar, bestNear, bestFar,
                    nConf1, pNum1, tNum1, fNum1, eNum1,
                    foundAns, FALSE, passing, passB, failB)
       ELSE
         LET denom == tNum1 + fNum1 + eNum1 * FP
             failedPct == nConf1 * succDen < denom * succNum
         IN IF failedPct THEN
              LET failB1 == IF passing
                            THEN LET fMin == Min(cNear, cFar)
                                     fMax == Max(cNear, cFar)
                                 IN [start |-> BucketStart(buckets, fMin),
                                     end |-> buckets[fMax],
                                     inMempool |-> eNum1]
                            ELSE failB
              IN EstScanRec(st, buckets, confTarget, pTarget, suffNum, suffDen, succNum, succDen,
                            blockHeight, fixUnderflow, b - 1, cNear, cFar, bestNear, bestFar,
                            nConf1, 0, tNum1, fNum1, eNum1,
                            foundAns, FALSE, FALSE, passB, failB1)
            ELSE
              LET passB1 == [start |-> -1, end |-> -1, inMempool |-> eNum1]
              IN EstScanRec(st, buckets, confTarget, pTarget, suffNum, suffDen, succNum, succDen,
                            blockHeight, fixUnderflow, b - 1, cNear, cFar, cNear, cFar,
                            0, 0, 0, 0, 0,
                            TRUE, TRUE, TRUE, passB1, EmptyBucket)

EstimateMedianVal(st, buckets, confTarget, suffNum, suffDen, succNum, succDen,
                  blockHeight, fixUnderflow, mut) ==
  LET pTarget == IF mut = "wrong_period_floor"
                 THEN Max(1, confTarget \div st.scale)
                 ELSE PeriodCeil(confTarget, st.scale)
      maxB == st.nb
  IN EstScanRec(st, buckets, confTarget, pTarget, suffNum, suffDen, succNum, succDen,
                blockHeight, fixUnderflow, maxB, maxB, maxB, maxB, maxB,
                0, 0, 0, 0, 0,
                FALSE, TRUE, TRUE, EmptyBucket, EmptyBucket)

BlockSpanOp(firstRec, bestSeen) ==
  IF firstRec = 0 THEN 0 ELSE bestSeen - firstRec

HistoricalBlockSpanOp(histFirst, histBest, bestSeen, oldestHistory) ==
  IF histFirst = 0 THEN 0
  ELSE IF bestSeen - histBest > oldestHistory THEN 0
  ELSE histBest - histFirst

MaxUsableEstimateOp(longMax, firstRec, histFirst, histBest, bestSeen, oldestHistory) ==
  Min(longMax, Max(BlockSpanOp(firstRec, bestSeen),
                   HistoricalBlockSpanOp(histFirst, histBest, bestSeen, oldestHistory)) \div 2)

EstimateCombinedFee(shortSt, medSt, longSt, buckets, confTarget, succNum, succDen,
                    checkShorter, bestSeen, fixUnderflow, fixConsFallback, mut) ==
  IF confTarget < 1 \/ confTarget > GetMaxConfirms(longSt) THEN NoEst
  ELSE
    LET sMax == GetMaxConfirms(shortSt)
        mMax == GetMaxConfirms(medSt)
        base == IF confTarget <= sMax THEN
                  EstimateMedianVal(shortSt, buckets, confTarget, 1, 2, succNum, succDen, bestSeen, fixUnderflow, mut)
                ELSE IF confTarget <= mMax THEN
                  EstimateMedianVal(medSt, buckets, confTarget, 1, 10, succNum, succDen, bestSeen, fixUnderflow, mut)
                ELSE
                  EstimateMedianVal(longSt, buckets, confTarget, 1, 10, succNum, succDen, bestSeen, fixUnderflow, mut)
        doShorter == checkShorter /\ mut /= "skip_shorter_horizon"
    IN IF ~doShorter THEN base
       ELSE
         LET e1 == IF confTarget > mMax THEN
                     LET medE == EstimateMedianVal(medSt, buckets, mMax, 1, 10, succNum, succDen, bestSeen, fixUnderflow, mut)
                         useMed == medE.found /\ medE.num > 0 /\
                                   (IF fixConsFallback THEN base.found /\ RatLt(medE, base)
                                    ELSE (~base.found) \/ RatLt(medE, base))
                     IN IF useMed THEN medE ELSE base
                   ELSE base
             e2 == IF confTarget > sMax THEN
                     LET shE == EstimateMedianVal(shortSt, buckets, sMax, 1, 2, succNum, succDen, bestSeen, fixUnderflow, mut)
                         useSh == shE.found /\ shE.num > 0 /\
                                  (IF fixConsFallback THEN e1.found /\ RatLt(shE, e1)
                                   ELSE (~e1.found) \/ RatLt(shE, e1))
                     IN IF useSh THEN shE ELSE e1
                   ELSE e1
         IN e2

EstimateConservativeFee(shortSt, medSt, longSt, buckets, doubleTarget, bestSeen, fixUnderflow, mut) ==
  LET e1 == IF doubleTarget <= GetMaxConfirms(shortSt) THEN
              EstimateMedianVal(medSt, buckets, doubleTarget, 1, 10, 19, 20, bestSeen, fixUnderflow, mut)
            ELSE NoEst
      e2 == IF doubleTarget <= GetMaxConfirms(medSt) THEN
              LET lE == EstimateMedianVal(longSt, buckets, doubleTarget, 1, 10, 19, 20, bestSeen, fixUnderflow, mut)
              IN IF RatGt(lE, e1) THEN lE ELSE e1
            ELSE e1
  IN e2

EstimateSmartFee(shortSt, medSt, longSt, buckets, reqTarget, conservative,
                 firstRec, histFirst, histBest, bestSeen, oldestHistory,
                 fixUnderflow, fixConsFallback, fixFailReason, mut) ==
  LET longMax == GetMaxConfirms(longSt)
  IN IF reqTarget <= 0 \/ reqTarget > longMax THEN
       [fee |-> 0, desiredTarget |-> reqTarget, returnedTarget |-> reqTarget,
        reason |-> "NONE", est |-> NoEst]
     ELSE
       LET t1 == IF reqTarget = 1 /\ mut /= "skip_target_clamp" THEN 2 ELSE reqTarget
           maxU == MaxUsableEstimateOp(longMax, firstRec, histFirst, histBest, bestSeen, oldestHistory)
           t2 == IF mut /= "skip_target_clamp" /\ t1 > maxU THEN maxU ELSE t1
       IN IF t2 <= 1 THEN
            [fee |-> 0, desiredTarget |-> reqTarget, returnedTarget |-> t2,
             reason |-> "NONE", est |-> NoEst]
          ELSE
            LET halfE == EstimateCombinedFee(shortSt, medSt, longSt, buckets, t2 \div 2, 3, 5, TRUE,
                                             bestSeen, fixUnderflow, fixConsFallback, mut)
                r0 == IF fixFailReason /\ ~halfE.found THEN "NONE" ELSE "HALF_ESTIMATE"
                actE == EstimateCombinedFee(shortSt, medSt, longSt, buckets, t2, 17, 20, TRUE,
                                            bestSeen, fixUnderflow, fixConsFallback, mut)
                m1 == IF RatGt(actE, halfE) THEN actE ELSE halfE
                r1 == IF RatGt(actE, halfE) THEN "FULL_ESTIMATE" ELSE r0
                dblE == EstimateCombinedFee(shortSt, medSt, longSt, buckets, 2 * t2, 19, 20, ~conservative,
                                            bestSeen, fixUnderflow, fixConsFallback, mut)
                m2 == IF RatGt(dblE, m1) THEN dblE ELSE m1
                r2 == IF RatGt(dblE, m1) THEN "DOUBLE_ESTIMATE" ELSE r1
                doCons == (conservative \/ ~m2.found) /\ mut /= "skip_conservative_check"
                consE == IF doCons
                         THEN EstimateConservativeFee(shortSt, medSt, longSt, buckets, 2 * t2, bestSeen, fixUnderflow, mut)
                         ELSE NoEst
                m3 == IF doCons /\ RatGt(consE, m2) THEN consE ELSE m2
                r3 == IF doCons /\ RatGt(consE, m2) THEN "CONSERVATIVE" ELSE r2
                finalFee == IF m3.found THEN m3.rounded ELSE 0
            IN [fee |-> finalFee,
                desiredTarget |-> reqTarget,
                returnedTarget |-> t2,
                reason |-> r3,
                est |-> m3]

EstimateRawFee(shortSt, medSt, longSt, buckets, confTarget, succNum, succDen, horizon,
               bestSeen, fixUnderflow, mut) ==
  LET st == IF horizon = "short" THEN shortSt ELSE IF horizon = "medium" THEN medSt ELSE longSt
      suffNum == 1
      suffDen == IF horizon = "short" THEN 2 ELSE 10
  IN IF confTarget <= 0 \/ confTarget > GetMaxConfirms(st) \/ succNum > succDen THEN
       [fee |-> 0, est |-> NoEst]
     ELSE
       LET r == EstimateMedianVal(st, buckets, confTarget, suffNum, suffDen, succNum, succDen,
                                  bestSeen, fixUnderflow, mut)
       IN [fee |-> IF r.found THEN r.rounded ELSE 0, est |-> r]

EstimateFeeDeprecated(shortSt, medSt, longSt, buckets, confTarget, bestSeen, fixUnderflow, mut) ==
  IF confTarget <= 1 /\ mut /= "allow_dep_target1" THEN 0
  ELSE EstimateRawFee(shortSt, medSt, longSt, buckets, confTarget, 19, 20, "medium",
                      bestSeen, fixUnderflow, mut).fee

RoundFeeOp(feeSet, currentMinFee, randMod3, mut) ==
  LET idx == BucketIndex(feeSet, currentMinFee)
  IN IF idx = -1 THEN feeSet[Len(feeSet)]
     ELSE IF idx > 1 /\ randMod3 /= 0 /\ mut /= "rounder_no_step_down"
          THEN feeSet[idx - 1]
          ELSE feeSet[idx]

====
