---- MODULE CoinSelectionCore ----
EXTENDS Integers, Sequences, FiniteSets

WITNESS_SCALE_FACTOR == 4
CHANGE_LOWER == 50000
CHANGE_UPPER == 1000000
MAX_MONEY_MODEL == 100000000
INT_MAX_MODEL == 10000000
TOTAL_TRIES_MODEL == 100000

Min2(a, b) == IF a <= b THEN a ELSE b
Max2(a, b) == IF a >= b THEN a ELSE b

GetFee(rate, vbytes) ==
  IF vbytes < 0 THEN 0
  ELSE IF rate = 0 \/ vbytes = 0 THEN 0
  ELSE (rate * vbytes + 999) \div 1000

CoinFee(c, effRate) == GetFee(effRate, c.ibytes) + c.bump
CoinLtFee(c, ltRate) == GetFee(ltRate, c.ibytes)
CoinWeight(c) == IF c.ibytes > 0 THEN c.ibytes * WITNESS_SCALE_FACTOR ELSE 0

RECURSIVE BuildGroupLoop(_, _, _, _, _, _, _, _, _, _, _, _, _, _)
BuildGroupLoop(cs, i, effRate, ltRate, sffo, val, fee, ltFee, effVal, bump, weight, fromMe, depth, anc) ==
  IF i > Len(cs) THEN
    [val |-> val, fee |-> fee, ltFee |-> ltFee, effVal |-> effVal, bump |-> bump,
     weight |-> weight, fromMe |-> fromMe, depth |-> depth, anc |-> anc]
  ELSE
    LET c == cs[i]
        cf == CoinFee(c, effRate)
        cl == CoinLtFee(c, ltRate)
        ce == c.val - cf
        cw == CoinWeight(c)
    IN BuildGroupLoop(cs, i + 1, effRate, ltRate, sffo,
         val + c.val, fee + cf, ltFee + cl, effVal + ce, bump + c.bump,
         weight + cw, fromMe /\ c.fromMe, Min2(depth, c.depth), anc + c.anc)

RECURSIVE MaxClustLoop(_, _, _)
MaxClustLoop(cs, i, acc) ==
  IF i > Len(cs) THEN acc
  ELSE MaxClustLoop(cs, i + 1, Max2(acc, cs[i].clust))

BuildGroup(cs, effRate, ltRate, sffo) ==
  LET g == BuildGroupLoop(cs, 1, effRate, ltRate, sffo, 0, 0, 0, 0, 0, 0, TRUE, 999, 0)
      mc == MaxClustLoop(cs, 1, 0)
      sa == IF sffo THEN g.val ELSE g.effVal
  IN [val |-> g.val, fee |-> g.fee, ltFee |-> g.ltFee, effVal |-> g.effVal,
      bump |-> g.bump, weight |-> g.weight, fromMe |-> g.fromMe, depth |-> g.depth,
      anc |-> g.anc, maxClust |-> mc, sffo |-> sffo, selAmt |-> sa,
      waste |-> g.fee - g.ltFee, nInputs |-> Len(cs),
      ids |-> [j \in 1..Len(cs) |-> cs[j].id]]

EligibleForSpending(g, filt) ==
  /\ g.depth >= (IF g.fromMe THEN filt.confMine ELSE filt.confTheirs)
  /\ g.anc <= filt.maxAnc
  /\ g.maxClust <= filt.maxClust

BuildPool(rawGroups, effRate, ltRate, sffo) ==
  [i \in 1..Len(rawGroups) |-> BuildGroup(rawGroups[i], effRate, ltRate, sffo)]

RECURSIVE FilterPositiveLoop(_, _, _)
FilterPositiveLoop(pool, i, acc) ==
  IF i > Len(pool) THEN acc
  ELSE IF pool[i].selAmt > 0 THEN FilterPositiveLoop(pool, i + 1, Append(acc, pool[i]))
  ELSE FilterPositiveLoop(pool, i + 1, acc)

FilterPositive(pool, mut) ==
  IF mut = "no_filter_positive" THEN pool
  ELSE FilterPositiveLoop(pool, 1, <<>>)

BnBLess(a, b) ==
  IF a.selAmt = b.selAmt THEN a.waste < b.waste
  ELSE a.selAmt > b.selAmt

CGLess(a, b) ==
  IF a.selAmt = b.selAmt THEN a.weight < b.weight
  ELSE a.selAmt > b.selAmt

RECURSIVE InsertSorted(_, _, _, _)
InsertSorted(sorted, elem, mode, i) ==
  IF i > Len(sorted) THEN Append(sorted, elem)
  ELSE
    LET before == IF mode = "bnb" THEN BnBLess(elem, sorted[i]) ELSE CGLess(elem, sorted[i])
    IN IF before THEN SubSeq(sorted, 1, i - 1) \o <<elem>> \o SubSeq(sorted, i, Len(sorted))
       ELSE InsertSorted(sorted, elem, mode, i + 1)

RECURSIVE SortPoolLoop(_, _, _, _)
SortPoolLoop(pool, i, mode, acc) ==
  IF i > Len(pool) THEN acc
  ELSE SortPoolLoop(pool, i + 1, mode, InsertSorted(acc, pool[i], mode, 1))

SortPool(pool, mode) == SortPoolLoop(pool, 1, mode, <<>>)

RECURSIVE SumSelAmtLoop(_, _, _)
SumSelAmtLoop(pool, i, acc) ==
  IF i > Len(pool) THEN acc
  ELSE SumSelAmtLoop(pool, i + 1, acc + pool[i].selAmt)

SumSelAmt(pool) == SumSelAmtLoop(pool, 1, 0)

RECURSIVE LookaheadLoop(_, _, _, _)
LookaheadLoop(pool, i, avail, acc) ==
  IF i < 1 THEN acc
  ELSE LookaheadLoop(pool, i - 1, avail + pool[i].selAmt, <<avail>> \o acc)

ComputeLookahead(pool) == LookaheadLoop(pool, Len(pool), 0, <<>>)

RECURSIVE MinTailWeightLoop(_, _, _, _)
MinTailWeightLoop(pool, i, minW, acc) ==
  IF i < 1 THEN acc
  ELSE MinTailWeightLoop(pool, i - 1, Min2(minW, pool[i].weight), <<minW>> \o acc)

ComputeMinTailWeight(pool) == MinTailWeightLoop(pool, Len(pool), INT_MAX_MODEL, <<>>)

RECURSIVE SumIdxField(_, _, _, _)
SumIdxField(pool, idxs, i, field) ==
  IF i > Len(idxs) THEN 0
  ELSE
    LET g == pool[idxs[i]]
        v == IF field = "selAmt" THEN g.selAmt
             ELSE IF field = "val" THEN g.val
             ELSE IF field = "effVal" THEN g.effVal
             ELSE IF field = "weight" THEN g.weight
             ELSE IF field = "fee" THEN g.fee
             ELSE IF field = "ltFee" THEN g.ltFee
             ELSE IF field = "waste" THEN g.waste
             ELSE IF field = "nInputs" THEN g.nInputs
             ELSE g.bump
    IN v + SumIdxField(pool, idxs, i + 1, field)

RECURSIVE BnBSkipClones(_, _, _)
BnBSkipClones(pool, nextUtxo, mut) ==
  LET prev == pool[nextUtxo - 1]
      curr == pool[nextUtxo]
      isClone == IF mut \in {"bnb_fix_clone_skip", "bnb_fix_all"}
                 THEN prev.selAmt = curr.selAmt /\ prev.weight <= curr.weight
                 ELSE prev.selAmt = curr.selAmt
  IN IF isClone THEN
       IF nextUtxo >= Len(pool) THEN [shift |-> TRUE, nextUtxo |-> nextUtxo]
       ELSE BnBSkipClones(pool, nextUtxo + 1, mut)
     ELSE [shift |-> FALSE, nextUtxo |-> nextUtxo]

RECURSIVE BnBShiftLoop(_, _, _, _, _, _, _)
BnBShiftLoop(pool, currSel, currAmt, currW, currWaste, mut, nextUtxo) ==
  IF Len(currSel) = 0 THEN
    [done |-> TRUE, currSel |-> <<>>, currAmt |-> 0, currW |-> 0, currWaste |-> 0, nextUtxo |-> nextUtxo]
  ELSE
    LET lastIdx == currSel[Len(currSel)]
        u == pool[lastIdx]
        nSel == SubSeq(currSel, 1, Len(currSel) - 1)
        nAmt == currAmt - u.selAmt
        nW == currW - u.weight
        nWaste == currWaste - u.waste
        candNext == lastIdx + 1
        sk == BnBSkipClones(pool, candNext, mut)
    IN IF sk.shift THEN BnBShiftLoop(pool, nSel, nAmt, nW, nWaste, mut, sk.nextUtxo)
       ELSE [done |-> FALSE, currSel |-> nSel, currAmt |-> nAmt, currW |-> nW, currWaste |-> nWaste, nextUtxo |-> sk.nextUtxo]

RECURSIVE BnBLoop(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)
BnBLoop(pool, lookahead, target, coc, maxW, isHigh, mut, currSel, bestSel, currAmt, currW, currWaste, bestWaste, maxWExc, nextUtxo, tries) ==
  LET u == pool[nextUtxo]
      cSel == Append(currSel, nextUtxo)
      cAmt == currAmt + u.selAmt
      cW == currW + u.weight
      cWaste == currWaste + u.waste
      nNext == nextUtxo + 1
      nTries == tries + 1
      lastIdx == nextUtxo
      overshot == IF mut = "bnb_window_strict" THEN cAmt >= target + coc ELSE cAmt > target + coc
      weightBad == IF mut = "bnb_skip_weight_check" THEN FALSE ELSE cW > maxW
      condCut1 == cAmt + lookahead[lastIdx] < target
      condW == (~condCut1) /\ weightBad
      condOver == (~condCut1) /\ (~condW) /\ overshot
      condHighPrune == (~condCut1) /\ (~condW) /\ (~condOver) /\ isHigh /\ (cWaste > bestWaste)
      condSol == (~condCut1) /\ (~condW) /\ (~condOver) /\ (~condHighPrune) /\ (cAmt >= target)
      solWaste == cWaste + (cAmt - target)
      betterSol == IF mut = "bnb_wrong_waste_tiebreak" THEN solWaste < bestWaste ELSE solWaste <= bestWaste
      nBestSel == IF condSol /\ betterSol THEN cSel ELSE bestSel
      nBestWaste == IF condSol /\ betterSol THEN solWaste ELSE bestWaste
      nMaxWExc == maxWExc \/ condW
      shouldShiftSol == IF mut \in {"bnb_fix_early_shift", "bnb_fix_all"} THEN isHigh ELSE TRUE
      evalCut == condCut1
      evalShift == condW \/ condOver \/ condHighPrune \/ (condSol /\ shouldShiftSol)
  IN IF nTries >= TOTAL_TRIES_MODEL THEN
       [ok |-> Len(nBestSel) > 0, errMaxW |-> (Len(nBestSel) = 0 /\ nMaxWExc),
        sel |-> nBestSel, waste |-> nBestWaste, tries |-> nTries, completed |-> FALSE, pool |-> pool]
     ELSE
       LET doCut == evalCut \/ (nNext > Len(pool))
       IN IF doCut THEN
            LET cutSel == SubSeq(cSel, 1, Len(cSel) - 1)
                cutAmt == cAmt - u.selAmt
                cutW == cW - u.weight
                cutWaste == cWaste - u.waste
                sh == BnBShiftLoop(pool, cutSel, cutAmt, cutW, cutWaste, mut, nNext)
            IN IF sh.done THEN
                 [ok |-> Len(nBestSel) > 0, errMaxW |-> (Len(nBestSel) = 0 /\ nMaxWExc),
                  sel |-> nBestSel, waste |-> nBestWaste, tries |-> nTries, completed |-> TRUE, pool |-> pool]
               ELSE
                 BnBLoop(pool, lookahead, target, coc, maxW, isHigh, mut,
                         sh.currSel, nBestSel, sh.currAmt, sh.currW, sh.currWaste,
                         nBestWaste, nMaxWExc, sh.nextUtxo, nTries)
          ELSE IF evalShift THEN
            LET sh == BnBShiftLoop(pool, cSel, cAmt, cW, cWaste, mut, nNext)
            IN IF sh.done THEN
                 [ok |-> Len(nBestSel) > 0, errMaxW |-> (Len(nBestSel) = 0 /\ nMaxWExc),
                  sel |-> nBestSel, waste |-> nBestWaste, tries |-> nTries, completed |-> TRUE, pool |-> pool]
               ELSE
                 BnBLoop(pool, lookahead, target, coc, maxW, isHigh, mut,
                         sh.currSel, nBestSel, sh.currAmt, sh.currW, sh.currWaste,
                         nBestWaste, nMaxWExc, sh.nextUtxo, nTries)
          ELSE
            BnBLoop(pool, lookahead, target, coc, maxW, isHigh, mut,
                    cSel, nBestSel, cAmt, cW, cWaste,
                    nBestWaste, nMaxWExc, nNext, nTries)

SelectCoinsBnB(rawPool, target, coc, maxW, mut) ==
  LET pool == SortPool(rawPool, "bnb")
      totalAvail == SumSelAmt(pool)
  IN IF Len(pool) = 0 \/ totalAvail < target THEN
       [ok |-> FALSE, errMaxW |-> FALSE, sel |-> <<>>, waste |-> 0, tries |-> 0, completed |-> TRUE, pool |-> pool]
     ELSE
       LET lookahead == ComputeLookahead(pool)
           isHigh == IF mut = "bnb_always_high_fee_prune" THEN TRUE
                     ELSE IF mut \in {"bnb_fix_high_fee_check", "bnb_fix_all"} THEN \A i \in 1..Len(pool) : pool[i].fee >= pool[i].ltFee
                     ELSE pool[1].fee > pool[1].ltFee
       IN BnBLoop(pool, lookahead, target, coc, maxW, isHigh, mut,
                  <<>>, <<>>, 0, 0, 0, MAX_MONEY_MODEL, FALSE, 1, 0)

RECURSIVE CGSkipClones(_, _)
CGSkipClones(pool, nextUtxo) ==
  IF pool[nextUtxo - 1].selAmt = pool[nextUtxo].selAmt THEN
    IF nextUtxo >= Len(pool) THEN [shift |-> TRUE, nextUtxo |-> nextUtxo]
    ELSE CGSkipClones(pool, nextUtxo + 1)
  ELSE [shift |-> FALSE, nextUtxo |-> nextUtxo]

RECURSIVE CGShiftLoop(_, _, _, _, _)
CGShiftLoop(pool, currSel, currAmt, currW, nextUtxo) ==
  IF Len(currSel) = 0 THEN
    [done |-> TRUE, currSel |-> <<>>, currAmt |-> 0, currW |-> 0, nextUtxo |-> nextUtxo]
  ELSE
    LET lastIdx == currSel[Len(currSel)]
        u == pool[lastIdx]
        nSel == SubSeq(currSel, 1, Len(currSel) - 1)
        nAmt == currAmt - u.selAmt
        nW == currW - u.weight
        candNext == lastIdx + 1
        sk == CGSkipClones(pool, candNext)
    IN IF sk.shift THEN CGShiftLoop(pool, nSel, nAmt, nW, sk.nextUtxo)
       ELSE [done |-> FALSE, currSel |-> nSel, currAmt |-> nAmt, currW |-> nW, nextUtxo |-> sk.nextUtxo]

RECURSIVE CGLoop(_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _)
CGLoop(pool, lookahead, minTailW, totalTarget, maxW, mut, currSel, bestSel, currAmt, bestAmt, currW, bestW, maxWExc, nextUtxo, tries, hasBest) ==
  LET u == pool[nextUtxo]
      cSel == Append(currSel, nextUtxo)
      cAmt == currAmt + u.selAmt
      cW == currW + u.weight
      nNext == nextUtxo + 1
      nTries == tries + 1
      tail == nextUtxo
      condLook == cAmt + lookahead[tail] < totalTarget
      condW == (~condLook) /\ (IF mut = "cg_skip_weight_check" THEN FALSE ELSE cW > bestW)
      condSol == (~condLook) /\ (~condW) /\ (cAmt >= totalTarget)
      condBound ==
        IF (~condLook) /\ (~condW) /\ (~condSol) /\ hasBest THEN
          LET needCnt == (totalTarget - cAmt + u.selAmt - 1) \div u.selAmt
              lbWeight == cW + minTailW[tail] * needCnt
          IN IF mut = "cg_wrong_tail_bound" THEN lbWeight >= bestW ELSE lbWeight > bestW
        ELSE FALSE
      betterSol == IF mut = "cg_no_amount_tiebreak"
                   THEN cW < bestW
                   ELSE (cW < bestW \/ (cW = bestW /\ cAmt < bestAmt))
      nBestSel == IF condSol /\ betterSol THEN cSel ELSE bestSel
      nBestW == IF condSol /\ betterSol THEN cW ELSE bestW
      nBestAmt == IF condSol /\ betterSol THEN cAmt ELSE bestAmt
      nHasBest == hasBest \/ (condSol /\ betterSol)
      nMaxWExc == maxWExc \/ (condW /\ cW > maxW)
      canCutW == IF mut = "cg_wrong_cut_cond" THEN TRUE ELSE u.weight <= minTailW[tail]
      evalCut == condLook \/ (condW /\ canCutW) \/ (condBound /\ canCutW)
      evalShift == condSol \/ (condW /\ ~canCutW) \/ (condBound /\ ~canCutW)
  IN IF nTries >= TOTAL_TRIES_MODEL THEN
       [ok |-> nHasBest, errMaxW |-> ((~nHasBest) /\ nMaxWExc),
        sel |-> nBestSel, bestW |-> nBestW, bestAmt |-> nBestAmt,
        tries |-> nTries, completed |-> FALSE, pool |-> pool]
     ELSE
       LET doCut == evalCut \/ (nNext > Len(pool))
       IN IF doCut THEN
            LET cutSel == SubSeq(cSel, 1, Len(cSel) - 1)
                cutAmt == cAmt - u.selAmt
                cutW == cW - u.weight
                sh == CGShiftLoop(pool, cutSel, cutAmt, cutW, nNext)
            IN IF sh.done THEN
                 [ok |-> nHasBest, errMaxW |-> ((~nHasBest) /\ nMaxWExc),
                  sel |-> nBestSel, bestW |-> nBestW, bestAmt |-> nBestAmt,
                  tries |-> nTries, completed |-> TRUE, pool |-> pool]
               ELSE
                 CGLoop(pool, lookahead, minTailW, totalTarget, maxW, mut,
                        sh.currSel, nBestSel, sh.currAmt, nBestAmt, sh.currW, nBestW,
                        nMaxWExc, sh.nextUtxo, nTries, nHasBest)
          ELSE IF evalShift THEN
            LET sh == CGShiftLoop(pool, cSel, cAmt, cW, nNext)
            IN IF sh.done THEN
                 [ok |-> nHasBest, errMaxW |-> ((~nHasBest) /\ nMaxWExc),
                  sel |-> nBestSel, bestW |-> nBestW, bestAmt |-> nBestAmt,
                  tries |-> nTries, completed |-> TRUE, pool |-> pool]
               ELSE
                 CGLoop(pool, lookahead, minTailW, totalTarget, maxW, mut,
                        sh.currSel, nBestSel, sh.currAmt, nBestAmt, sh.currW, nBestW,
                        nMaxWExc, sh.nextUtxo, nTries, nHasBest)
          ELSE
            CGLoop(pool, lookahead, minTailW, totalTarget, maxW, mut,
                   cSel, nBestSel, cAmt, nBestAmt, cW, nBestW,
                   nMaxWExc, nNext, nTries, nHasBest)

CoinGrinder(rawPool, target, changeTarget, maxW, mut) ==
  LET pool == SortPool(rawPool, "cg")
      totalAvail == SumSelAmt(pool)
      totalTarget == target + (IF mut = "cg_no_change_target" THEN 0 ELSE changeTarget)
  IN IF Len(pool) = 0 \/ totalAvail < totalTarget THEN
       [ok |-> FALSE, errMaxW |-> FALSE, sel |-> <<>>, bestW |-> 0, bestAmt |-> 0,
        tries |-> 0, completed |-> TRUE, pool |-> pool]
     ELSE
       LET lookahead == ComputeLookahead(pool)
           minTailW == ComputeMinTailWeight(pool)
           initBestW == IF mut = "cg_skip_weight_check" THEN INT_MAX_MODEL ELSE maxW
       IN CGLoop(pool, lookahead, minTailW, totalTarget, maxW, mut,
                 <<>>, <<>>, 0, MAX_MONEY_MODEL, 0, initBestW, FALSE, 1, 0, FALSE)

SRDPickEvict(pool, heap, mut) ==
  CHOOSE idx \in heap :
    \A other \in heap :
      IF mut = "srd_evict_max" THEN
        pool[idx].selAmt > pool[other].selAmt \/
        (pool[idx].selAmt = pool[other].selAmt /\
         (pool[idx].weight > pool[other].weight \/ (pool[idx].weight = pool[other].weight /\ idx <= other)))
      ELSE IF mut = "srd_tie_min_weight" THEN
        pool[idx].selAmt < pool[other].selAmt \/
        (pool[idx].selAmt = pool[other].selAmt /\
         (pool[idx].weight < pool[other].weight \/ (pool[idx].weight = pool[other].weight /\ idx <= other)))
      ELSE
        pool[idx].selAmt < pool[other].selAmt \/
        (pool[idx].selAmt = pool[other].selAmt /\
         (pool[idx].weight > pool[other].weight \/ (pool[idx].weight = pool[other].weight /\ idx <= other)))

RECURSIVE SRDEvictLoop(_, _, _, _, _, _)
SRDEvictLoop(pool, heap, selAmt, curW, maxW, mut) ==
  IF heap = {} \/ curW <= maxW THEN [heap |-> heap, selAmt |-> selAmt, curW |-> curW]
  ELSE
    LET ev == SRDPickEvict(pool, heap, mut)
    IN SRDEvictLoop(pool, heap \ {ev}, selAmt - pool[ev].selAmt, curW - pool[ev].weight, maxW, mut)

RECURSIVE SRDLoop(_, _, _, _, _, _, _, _, _, _)
SRDLoop(pool, perm, step, srdTarget, maxW, mut, heap, selAmt, curW, maxWExc) ==
  IF step > Len(perm) THEN
    [ok |-> FALSE, errMaxW |-> maxWExc, selSet |-> {}, selAmt |-> 0, weight |-> 0]
  ELSE
    LET idx == perm[step]
        g == pool[idx]
        h1 == heap \cup {idx}
        a1 == selAmt + g.selAmt
        w1 == curW + g.weight
        needEvict == (mut /= "srd_no_weight_evict") /\ (w1 > maxW)
        ev == IF needEvict THEN SRDEvictLoop(pool, h1, a1, w1, maxW, mut)
              ELSE [heap |-> h1, selAmt |-> a1, curW |-> w1]
        mExc == maxWExc \/ needEvict
    IN IF ev.selAmt >= srdTarget THEN
         [ok |-> TRUE, errMaxW |-> FALSE, selSet |-> ev.heap, selAmt |-> ev.selAmt, weight |-> ev.curW]
       ELSE
         SRDLoop(pool, perm, step + 1, srdTarget, maxW, mut, ev.heap, ev.selAmt, ev.curW, mExc)

SelectCoinsSRD(pool, perm, target, changeFee, maxW, mut) ==
  LET srdTarget == target
                   + (IF mut = "srd_no_change_lower" THEN 0 ELSE CHANGE_LOWER)
                   + (IF mut = "srd_no_change_fee" THEN 0 ELSE changeFee)
  IN SRDLoop(pool, perm, 1, srdTarget, maxW, mut, {}, 0, 0, FALSE)

RECURSIVE SumSetField(_, _, _)
SumSetField(pool, S, field) ==
  IF S = {} THEN 0
  ELSE
    LET i == CHOOSE x \in S : TRUE
        g == pool[i]
        v == IF field = "selAmt" THEN g.selAmt
             ELSE IF field = "val" THEN g.val
             ELSE IF field = "effVal" THEN g.effVal
             ELSE IF field = "weight" THEN g.weight
             ELSE IF field = "fee" THEN g.fee
             ELSE IF field = "ltFee" THEN g.ltFee
             ELSE IF field = "waste" THEN g.waste
             ELSE IF field = "nInputs" THEN g.nInputs
             ELSE g.bump
    IN v + SumSetField(pool, S \ {i}, field)

KnapsackApproxOutcomes(appPool, totalLower, approxTarget, maxW, mut) ==
  LET idxs == 1..Len(appPool)
      feasible == {S \in SUBSET idxs :
                    S /= {} /\
                    SumSetField(appPool, S, "selAmt") >= approxTarget /\
                    (mut = "ks_no_weight_filter" \/ SumSetField(appPool, S, "weight") <= maxW) /\
                    SumSetField(appPool, S, "selAmt") < totalLower}
      allRec == [selSet |-> idxs, bestAmt |-> totalLower, bestW |-> SumSetField(appPool, idxs, "weight")]
  IN {allRec} \cup {[selSet |-> S, bestAmt |-> SumSetField(appPool, S, "selAmt"),
                     bestW |-> SumSetField(appPool, S, "weight")] : S \in feasible}

KSFail(errMaxW) ==
  [ok |-> FALSE, errMaxW |-> errMaxW, selAmt |-> 0, selVal |-> 0,
   selEff |-> 0, sumFee |-> 0, sumLtFee |-> 0, sumBump |-> 0, nInputs |-> 0, weight |-> 0]

KSPickSet(pool, S) ==
  [ok |-> TRUE, errMaxW |-> FALSE,
   selAmt |-> SumSetField(pool, S, "selAmt"), selVal |-> SumSetField(pool, S, "val"),
   selEff |-> SumSetField(pool, S, "effVal"), sumFee |-> SumSetField(pool, S, "fee"),
   sumLtFee |-> SumSetField(pool, S, "ltFee"), sumBump |-> SumSetField(pool, S, "bump"),
   nInputs |-> SumSetField(pool, S, "nInputs"), weight |-> SumSetField(pool, S, "weight")]

KnapsackFinalize(pool, cl, appPool, r2, target, changeTarget, maxW, mut) ==
  LET useLL == cl.hasLL /\
               ((r2.bestAmt /= target /\ r2.bestAmt < target + changeTarget) \/
                pool[cl.llIdx].selAmt <= r2.bestAmt)
  IN IF useLL THEN KSPickSet(pool, {cl.llIdx})
     ELSE IF (mut /= "ks_no_weight_filter") /\ (r2.bestW > maxW) THEN
       IF ~cl.hasLL THEN KSFail(TRUE)
       ELSE KSPickSet(pool, {cl.llIdx})
     ELSE KSPickSet(appPool, r2.selSet)

RECURSIVE KSClassify(_, _, _, _, _, _, _, _, _, _)
KSClassify(pool, i, target, changeTarget, maxW, mut, app, totalLower, hasLL, llIdx) ==
  IF i > Len(pool) THEN
    [exact |-> 0, app |-> app, totalLower |-> totalLower, hasLL |-> hasLL, llIdx |-> llIdx, maxWExc |-> FALSE]
  ELSE
    LET g == pool[i]
    IN IF (mut /= "ks_no_weight_filter") /\ (g.weight > maxW) THEN
         LET r == KSClassify(pool, i + 1, target, changeTarget, maxW, mut, app, totalLower, hasLL, llIdx)
         IN [r EXCEPT !.maxWExc = TRUE]
       ELSE IF g.selAmt = target THEN
         [exact |-> i, app |-> app, totalLower |-> totalLower, hasLL |-> hasLL, llIdx |-> llIdx, maxWExc |-> FALSE]
       ELSE IF g.selAmt < target + changeTarget THEN
         KSClassify(pool, i + 1, target, changeTarget, maxW, mut, Append(app, i), totalLower + g.selAmt, hasLL, llIdx)
       ELSE IF (~hasLL) \/ (g.selAmt < pool[llIdx].selAmt) THEN
         KSClassify(pool, i + 1, target, changeTarget, maxW, mut, app, totalLower, TRUE, i)
       ELSE
         KSClassify(pool, i + 1, target, changeTarget, maxW, mut, app, totalLower, hasLL, llIdx)

KnapsackSolverOutcomes(rawPool, perm, target, changeTarget, maxW, mut) ==
  LET pool == IF mut = "ks_ignore_shuffle" THEN rawPool ELSE [i \in 1..Len(perm) |-> rawPool[perm[i]]]
      cl == KSClassify(pool, 1, target, changeTarget, maxW, mut, <<>>, 0, FALSE, 0)
  IN IF cl.exact > 0 THEN {KSPickSet(pool, {cl.exact})}
     ELSE
       LET appSet == {cl.app[k] : k \in 1..Len(cl.app)}
           appWeight == SumSetField(pool, appSet, "weight")
       IN IF cl.totalLower = target /\ (mut = "ks_no_weight_filter" \/ appWeight <= maxW) THEN
            {KSPickSet(pool, appSet)}
          ELSE IF cl.totalLower < target THEN
            IF ~cl.hasLL THEN {KSFail(cl.maxWExc)}
            ELSE {KSPickSet(pool, {cl.llIdx})}
          ELSE
            LET appPool == SortPool([k \in 1..Len(cl.app) |-> pool[cl.app[k]]], "bnb")
                r1Set == KnapsackApproxOutcomes(appPool, cl.totalLower, target, maxW, mut)
                r2Set == UNION {
                           IF r1.bestAmt /= target /\ cl.totalLower >= target + changeTarget
                           THEN KnapsackApproxOutcomes(appPool, cl.totalLower, target + changeTarget, maxW, mut)
                           ELSE {r1} : r1 \in r1Set
                         }
            IN {KnapsackFinalize(pool, cl, appPool, r2, target, changeTarget, maxW, mut) : r2 \in r2Set}

RECURSIVE SelAddInputsWeightLoop(_, _, _)
SelAddInputsWeightLoop(cs, i, mut) ==
  IF i > Len(cs) THEN 0
  ELSE (IF mut = "add_inputs_unclamped" THEN cs[i].ibytes ELSE Max2(cs[i].ibytes, 0)) * WITNESS_SCALE_FACTOR
       + SelAddInputsWeightLoop(cs, i + 1, mut)

RECURSIVE SelAddInputsWeightGroups(_, _, _)
SelAddInputsWeightGroups(rawGroups, i, mut) ==
  IF i > Len(rawGroups) THEN 0
  ELSE SelAddInputsWeightLoop(rawGroups[i], 1, mut) + SelAddInputsWeightGroups(rawGroups, i + 1, mut)

SelAddInputsWeight(rawGroups, mut) == SelAddInputsWeightGroups(rawGroups, 1, mut)

SelGetChange(selVal, selEff, target, useEff, discount, minViableChange, changeFee, mut) ==
  LET chgFee == IF mut = "change_no_fee" THEN 0 ELSE changeFee
      raw == IF useEff THEN (selEff + discount) - target - chgFee
             ELSE selVal - target
      tooSmall == IF mut = "change_strict_min" THEN raw <= minViableChange ELSE raw < minViableChange
  IN IF tooSmall THEN 0 ELSE raw

SelRecalculateWaste(selVal, selEff, sumFee, sumLtFee, target, useEff, discount, minViableChange, changeCost, changeFee, mut) ==
  LET disc == IF mut = "waste_no_discount" THEN 0 ELSE discount
      base == (sumFee - sumLtFee) - disc
      chg == SelGetChange(selVal, selEff, target, useEff, discount, minViableChange, changeFee, mut)
      addChange == IF mut = "waste_always_excess" THEN FALSE
                   ELSE IF mut = "waste_always_change_cost" THEN TRUE
                   ELSE chg > 0
      selAmt == IF useEff THEN selEff + discount ELSE selVal
  IN IF addChange THEN base + changeCost ELSE base + (selAmt - target)

SelLess(w1, n1, w2, n2, mut) ==
  IF mut = "ord_fewer_inputs" THEN (w1 < w2 \/ (w1 = w2 /\ n1 < n2))
  ELSE (w1 < w2 \/ (w1 = w2 /\ n1 > n2))

SelClear(r) ==
  [r EXCEPT !.val = 0, !.effVal = 0, !.fee = 0, !.ltFee = 0, !.weight = 0, !.nInputs = 0]

SelMerge(a, b) ==
  [target |-> a.target + b.target,
   algo |-> IF a.algo = "manual" THEN b.algo ELSE a.algo,
   useEff |-> a.useEff \/ b.useEff,
   val |-> a.val + b.val,
   effVal |-> a.effVal + b.effVal,
   fee |-> a.fee + b.fee,
   ltFee |-> a.ltFee + b.ltFee,
   weight |-> a.weight + b.weight,
   nInputs |-> a.nInputs + b.nInputs]

GenerateChangeTargetRange(payment, chgFee) ==
  IF payment <= CHANGE_LOWER \div 2 THEN
    [lo |-> chgFee + CHANGE_LOWER, hi |-> chgFee + CHANGE_LOWER]
  ELSE
    [lo |-> chgFee + CHANGE_LOWER, hi |-> chgFee + Min2(payment * 2, CHANGE_UPPER) - 1]

TypesCount(otypes) == Cardinality({otypes[i] : i \in 1..Len(otypes)})

BnBFeasibleSubsets(pool, target, coc, maxW) ==
  {S \in SUBSET (1..Len(pool)) :
    S /= {} /\
    SumSetField(pool, S, "selAmt") >= target /\
    SumSetField(pool, S, "selAmt") <= target + coc /\
    SumSetField(pool, S, "weight") <= maxW}

BnBSubsetWaste(pool, S, target) ==
  SumSetField(pool, S, "waste") + (SumSetField(pool, S, "selAmt") - target)

CGFeasibleSubsets(pool, totalTarget, maxW) ==
  {S \in SUBSET (1..Len(pool)) :
    S /= {} /\
    SumSetField(pool, S, "selAmt") >= totalTarget /\
    SumSetField(pool, S, "weight") <= maxW}

====
