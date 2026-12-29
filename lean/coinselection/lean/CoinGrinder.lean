import Types

namespace CoinSelection

def buildMinTailAux (pool : Array OutputGroup) : Nat → Int → Array Int → Array Int
  | 0, _, arr => arr
  | i + 1, minW, arr =>
    let arr' := arr.set! i minW
    let minW' := min minW pool[i]!.weight
    buildMinTailAux pool i minW' arr'

def computeMinTailWeight (pool : Array OutputGroup) : Array Int :=
  buildMinTailAux pool pool.size INT_MAX (Array.replicate pool.size INT_MAX)

structure CGState where
  currSelection : List Nat
  bestSelection : List Nat
  currAmount : Int
  bestSelectionAmount : Int
  currWeight : Int
  bestSelectionWeight : Int
  maxTxWeightExceeded : Bool
  nextUtxo : Nat
  currTry : Nat
  isDone : Bool
  algoCompleted : Bool
  deriving Repr, DecidableEq, Inhabited

def shiftLoopCG (pool : Array OutputGroup) (sel : List Nat) (amt wt : Int) :
    Option (List Nat × Int × Int × Nat) :=
  match sel with
  | [] => none
  | idx :: rest =>
    let u := pool[idx]!
    let amt' := amt - u.selectionAmount
    let wt' := wt - u.weight
    match skipClones pool (idx + 1) with
    | some nextUtxo => some (rest, amt', wt', nextUtxo)
    | none => shiftLoopCG pool rest amt' wt'

def cgEval (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int) (st : CGState) :
    Bool × Bool × Bool × List Nat × Int × Int :=
  let idx := st.nextUtxo
  let u := pool[idx]!
  let currAmount := st.currAmount + u.selectionAmount
  let currWeight := st.currWeight + u.weight
  let currSelection := idx :: st.currSelection
  if currAmount + lookahead[idx]! < totalTarget then
    (true, false, st.maxTxWeightExceeded, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)
  else if currWeight > st.bestSelectionWeight then
    let mwe := st.maxTxWeightExceeded || (currWeight > maxSelectionWeight)
    if u.weight ≤ minTail[idx]! then
      (true, false, mwe, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)
    else
      (false, true, mwe, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)
  else if currAmount ≥ totalTarget then
    if currWeight < st.bestSelectionWeight ||
        (currWeight == st.bestSelectionWeight && currAmount < st.bestSelectionAmount) then
      (false, true, st.maxTxWeightExceeded, currSelection, currWeight, currAmount)
    else
      (false, true, st.maxTxWeightExceeded, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)
  else if !st.bestSelection.isEmpty &&
      currWeight + minTail[idx]! * Int.tdiv (totalTarget - currAmount + u.selectionAmount - 1) u.selectionAmount > st.bestSelectionWeight then
    if u.weight ≤ minTail[idx]! then
      (true, false, st.maxTxWeightExceeded, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)
    else
      (false, true, st.maxTxWeightExceeded, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)
  else
    (false, false, st.maxTxWeightExceeded, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount)

def cgStep (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) (st : CGState) : CGState :=
  if st.isDone then
    st
  else
    let idx := st.nextUtxo
    let u := pool[idx]!
    let currAmount := st.currAmount + u.selectionAmount
    let currWeight := st.currWeight + u.weight
    let currSelection := idx :: st.currSelection
    let nextUtxo := idx + 1
    let currTry := st.currTry + 1
    let (shouldCut0, shouldShift0, maxWtExc, bestSel, bestWt, bestAmt) :=
      cgEval pool lookahead minTail totalTarget maxSelectionWeight st
    if currTry ≥ totalTries then
      { currSelection := currSelection
        bestSelection := bestSel
        currAmount := currAmount
        bestSelectionAmount := bestAmt
        currWeight := currWeight
        bestSelectionWeight := bestWt
        maxTxWeightExceeded := maxWtExc
        nextUtxo := nextUtxo
        currTry := currTry
        isDone := true
        algoCompleted := false }
    else
      let shouldCut := shouldCut0 || (nextUtxo == pool.size)
      if shouldCut then
        match shiftLoopCG pool st.currSelection st.currAmount st.currWeight with
        | none =>
          { currSelection := []
            bestSelection := bestSel
            currAmount := 0
            bestSelectionAmount := bestAmt
            currWeight := 0
            bestSelectionWeight := bestWt
            maxTxWeightExceeded := maxWtExc
            nextUtxo := nextUtxo
            currTry := currTry
            isDone := true
            algoCompleted := true }
        | some (sel', amt', wt', next') =>
          { currSelection := sel'
            bestSelection := bestSel
            currAmount := amt'
            bestSelectionAmount := bestAmt
            currWeight := wt'
            bestSelectionWeight := bestWt
            maxTxWeightExceeded := maxWtExc
            nextUtxo := next'
            currTry := currTry
            isDone := false
            algoCompleted := false }
      else if shouldShift0 then
        match shiftLoopCG pool currSelection currAmount currWeight with
        | none =>
          { currSelection := []
            bestSelection := bestSel
            currAmount := 0
            bestSelectionAmount := bestAmt
            currWeight := 0
            bestSelectionWeight := bestWt
            maxTxWeightExceeded := maxWtExc
            nextUtxo := nextUtxo
            currTry := currTry
            isDone := true
            algoCompleted := true }
        | some (sel', amt', wt', next') =>
          { currSelection := sel'
            bestSelection := bestSel
            currAmount := amt'
            bestSelectionAmount := bestAmt
            currWeight := wt'
            bestSelectionWeight := bestWt
            maxTxWeightExceeded := maxWtExc
            nextUtxo := next'
            currTry := currTry
            isDone := false
            algoCompleted := false }
      else
        { currSelection := currSelection
          bestSelection := bestSel
          currAmount := currAmount
          bestSelectionAmount := bestAmt
          currWeight := currWeight
          bestSelectionWeight := bestWt
          maxTxWeightExceeded := maxWtExc
          nextUtxo := nextUtxo
          currTry := currTry
          isDone := false
          algoCompleted := false }

def cgLoop (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) : Nat → CGState → CGState
  | 0, st => st
  | fuel + 1, st =>
    if st.isDone then
      st
    else
      cgLoop pool lookahead minTail totalTarget maxSelectionWeight totalTries
        fuel (cgStep pool lookahead minTail totalTarget maxSelectionWeight totalTries st)

def cgInitState (maxSelectionWeight : Int) : CGState :=
  { currSelection := []
    bestSelection := []
    currAmount := 0
    bestSelectionAmount := MAX_MONEY
    currWeight := 0
    bestSelectionWeight := maxSelectionWeight
    maxTxWeightExceeded := false
    nextUtxo := 0
    currTry := 0
    isDone := false
    algoCompleted := true }

def coinGrinderSorted (pool : Array OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : SelectionResult :=
  let (lookahead, totalAvailable) := computeLookahead pool
  let minTail := computeMinTailWeight pool
  let totalTarget := selectionTarget + changeTarget
  if totalAvailable < totalTarget || pool.size == 0 then
    { status := .errInsufficient
      selectedIndices := []
      selectedValue := 0
      selectedEffectiveValue := 0
      selectedAmount := 0
      selectedWeight := 0
      inputWaste := 0
      totalWaste := 0
      target := selectionTarget
      useEffective := true
      bumpFeeDiscount := 0
      algoCompleted := true
      selectionsEvaluated := 0 }
  else
    let finalSt := cgLoop pool lookahead minTail totalTarget maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)
    if finalSt.bestSelection.isEmpty then
      { status := if finalSt.maxTxWeightExceeded then .errMaxWeight else .errInsufficient
        selectedIndices := []
        selectedValue := 0
        selectedEffectiveValue := 0
        selectedAmount := 0
        selectedWeight := 0
        inputWaste := 0
        totalWaste := 0
        target := selectionTarget
        useEffective := true
        bumpFeeDiscount := 0
        algoCompleted := finalSt.algoCompleted
        selectionsEvaluated := finalSt.currTry }
    else
      let indices := finalSt.bestSelection.reverse
      let lastIdx := finalSt.bestSelection.head!
      { status := .ok
        selectedIndices := indices
        selectedInputCount := sumInputCount pool indices
        selectedValue := sumValue pool indices
        selectedEffectiveValue := sumEffectiveValue pool indices
        selectedAmount := sumAmount pool indices
        selectedWeight := sumWeight pool indices
        inputWaste := sumWaste pool indices
        totalWaste := 0
        target := selectionTarget
        useEffective := !(pool[lastIdx]!.subtractFeeOutputs)
        bumpFeeDiscount := 0
        algoCompleted := finalSt.algoCompleted
        selectionsEvaluated := finalSt.currTry }

def coinGrinder (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : SelectionResult :=
  let sortedPool := (sortBy cgCmp utxoPool).toArray
  coinGrinderSorted sortedPool selectionTarget changeTarget maxSelectionWeight totalTries

def coinGrinderWith (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : SelectionResult :=
  coinGrinderSorted (srt cgCmp utxoPool).toArray selectionTarget changeTarget maxSelectionWeight totalTries

def shiftLoopCGPops (pool : Array OutputGroup) : List Nat → Nat
  | [] => 0
  | idx :: rest =>
    match skipClones pool (idx + 1) with
    | some _ => 1
    | none => 1 + shiftLoopCGPops pool rest

def shiftLoopCGCloneSteps (pool : Array OutputGroup) : List Nat → Nat
  | [] => 0
  | idx :: rest =>
    match skipClones pool (idx + 1) with
    | some _ => skipClonesSteps pool (idx + 1)
    | none => skipClonesSteps pool (idx + 1) + shiftLoopCGCloneSteps pool rest

def cgStepPops (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) (st : CGState) : Nat :=
  if st.isDone then
    0
  else
    let currTry := st.currTry + 1
    let (shouldCut0, shouldShift0, _, _, _, _) :=
      cgEval pool lookahead minTail totalTarget maxSelectionWeight st
    if currTry ≥ totalTries then
      0
    else
      let shouldCut := shouldCut0 || (st.nextUtxo + 1 == pool.size)
      if shouldCut then
        1 + shiftLoopCGPops pool st.currSelection
      else if shouldShift0 then
        shiftLoopCGPops pool (st.nextUtxo :: st.currSelection)
      else
        0

def cgStepCloneSteps (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) (st : CGState) : Nat :=
  if st.isDone then
    0
  else
    let currTry := st.currTry + 1
    let (shouldCut0, shouldShift0, _, _, _, _) :=
      cgEval pool lookahead minTail totalTarget maxSelectionWeight st
    if currTry ≥ totalTries then
      0
    else
      let shouldCut := shouldCut0 || (st.nextUtxo + 1 == pool.size)
      if shouldCut then
        shiftLoopCGCloneSteps pool st.currSelection
      else if shouldShift0 then
        shiftLoopCGCloneSteps pool (st.nextUtxo :: st.currSelection)
      else
        0

def cgStepWork (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) (st : CGState) : Nat :=
  if st.isDone then
    0
  else
    1 + cgStepPops pool lookahead minTail totalTarget maxSelectionWeight totalTries st +
      cgStepCloneSteps pool lookahead minTail totalTarget maxSelectionWeight totalTries st

def cgLoopPops (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) : Nat → CGState → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.isDone then
      0
    else
      cgStepPops pool lookahead minTail totalTarget maxSelectionWeight totalTries st +
      cgLoopPops pool lookahead minTail totalTarget maxSelectionWeight totalTries fuel
        (cgStep pool lookahead minTail totalTarget maxSelectionWeight totalTries st)

def cgLoopCloneSteps (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) : Nat → CGState → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.isDone then
      0
    else
      cgStepCloneSteps pool lookahead minTail totalTarget maxSelectionWeight totalTries st +
      cgLoopCloneSteps pool lookahead minTail totalTarget maxSelectionWeight totalTries fuel
        (cgStep pool lookahead minTail totalTarget maxSelectionWeight totalTries st)

def cgLoopWork (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxSelectionWeight : Int)
    (totalTries : Nat) : Nat → CGState → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.isDone then
      0
    else
      cgStepWork pool lookahead minTail totalTarget maxSelectionWeight totalTries st +
      cgLoopWork pool lookahead minTail totalTarget maxSelectionWeight totalTries fuel
        (cgStep pool lookahead minTail totalTarget maxSelectionWeight totalTries st)

def coinGrinderWork (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : Nat :=
  let pool := (sortBy cgCmp utxoPool).toArray
  let (lookahead, totalAvailable) := computeLookahead pool
  let minTail := computeMinTailWeight pool
  let totalTarget := selectionTarget + changeTarget
  if totalAvailable < totalTarget || pool.size == 0 then
    0
  else
    cgLoopWork pool lookahead minTail totalTarget maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)

def coinGrinderPops (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : Nat :=
  let pool := (sortBy cgCmp utxoPool).toArray
  let (lookahead, totalAvailable) := computeLookahead pool
  let minTail := computeMinTailWeight pool
  let totalTarget := selectionTarget + changeTarget
  if totalAvailable < totalTarget || pool.size == 0 then
    0
  else
    cgLoopPops pool lookahead minTail totalTarget maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)

end CoinSelection
