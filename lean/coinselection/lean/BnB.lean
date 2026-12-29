import Types

namespace CoinSelection

structure BnBState where
  currSelection : List Nat
  bestSelection : List Nat
  currAmount : Int
  currSelectionWaste : Int
  bestWaste : Int
  currWeight : Int
  maxTxWeightExceeded : Bool
  nextUtxo : Nat
  currTry : Nat
  isDone : Bool
  algoCompleted : Bool
  deriving Repr, DecidableEq, Inhabited

def shiftLoopBnB (pool : Array OutputGroup) (sel : List Nat) (amt wt wst : Int) :
    Option (List Nat × Int × Int × Int × Nat) :=
  match sel with
  | [] => none
  | idx :: rest =>
    let u := pool[idx]!
    let amt' := amt - u.selectionAmount
    let wt' := wt - u.weight
    let wst' := wst - u.waste
    match skipClones pool (idx + 1) with
    | some nextUtxo => some (rest, amt', wt', wst', nextUtxo)
    | none => shiftLoopBnB pool rest amt' wt' wst'

def bnbEval (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (isFeerateHigh : Bool) (st : BnBState) :
    Bool × Bool × Bool × List Nat × Int :=
  let idx := st.nextUtxo
  let u := pool[idx]!
  let currAmount := st.currAmount + u.selectionAmount
  let currWeight := st.currWeight + u.weight
  let currSelectionWaste := st.currSelectionWaste + u.waste
  let currSelection := idx :: st.currSelection
  if currAmount + lookahead[idx]! < selectionTarget then
    (true, false, st.maxTxWeightExceeded, st.bestSelection, st.bestWaste)
  else if currWeight > maxSelectionWeight then
    (false, true, true, st.bestSelection, st.bestWaste)
  else if currAmount > selectionTarget + costOfChange then
    (false, true, st.maxTxWeightExceeded, st.bestSelection, st.bestWaste)
  else if isFeerateHigh && currSelectionWaste > st.bestWaste then
    (false, true, st.maxTxWeightExceeded, st.bestSelection, st.bestWaste)
  else if currAmount ≥ selectionTarget then
    let currExcess := currAmount - selectionTarget
    let currWaste := currSelectionWaste + currExcess
    if currWaste ≤ st.bestWaste then
      (false, true, st.maxTxWeightExceeded, currSelection, currWaste)
    else
      (false, true, st.maxTxWeightExceeded, st.bestSelection, st.bestWaste)
  else
    (false, false, st.maxTxWeightExceeded, st.bestSelection, st.bestWaste)

def bnbStep (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) (st : BnBState) : BnBState :=
  if st.isDone then
    st
  else
    let idx := st.nextUtxo
    let u := pool[idx]!
    let currAmount := st.currAmount + u.selectionAmount
    let currWeight := st.currWeight + u.weight
    let currSelectionWaste := st.currSelectionWaste + u.waste
    let currSelection := idx :: st.currSelection
    let nextUtxo := idx + 1
    let currTry := st.currTry + 1
    let (shouldCut0, shouldShift0, maxWtExc, bestSel, bestWaste) :=
      bnbEval pool lookahead selectionTarget costOfChange maxSelectionWeight isFeerateHigh st
    if currTry ≥ totalTries then
      { currSelection := currSelection
        bestSelection := bestSel
        currAmount := currAmount
        currSelectionWaste := currSelectionWaste
        bestWaste := bestWaste
        currWeight := currWeight
        maxTxWeightExceeded := maxWtExc
        nextUtxo := nextUtxo
        currTry := currTry
        isDone := true
        algoCompleted := false }
    else
      let shouldCut := shouldCut0 || (nextUtxo == pool.size)
      if shouldCut then
        match shiftLoopBnB pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste with
        | none =>
          { currSelection := []
            bestSelection := bestSel
            currAmount := 0
            currSelectionWaste := 0
            bestWaste := bestWaste
            currWeight := 0
            maxTxWeightExceeded := maxWtExc
            nextUtxo := nextUtxo
            currTry := currTry
            isDone := true
            algoCompleted := true }
        | some (sel', amt', wt', wst', next') =>
          { currSelection := sel'
            bestSelection := bestSel
            currAmount := amt'
            currSelectionWaste := wst'
            bestWaste := bestWaste
            currWeight := wt'
            maxTxWeightExceeded := maxWtExc
            nextUtxo := next'
            currTry := currTry
            isDone := false
            algoCompleted := false }
      else if shouldShift0 then
        match shiftLoopBnB pool currSelection currAmount currWeight currSelectionWaste with
        | none =>
          { currSelection := []
            bestSelection := bestSel
            currAmount := 0
            currSelectionWaste := 0
            bestWaste := bestWaste
            currWeight := 0
            maxTxWeightExceeded := maxWtExc
            nextUtxo := nextUtxo
            currTry := currTry
            isDone := true
            algoCompleted := true }
        | some (sel', amt', wt', wst', next') =>
          { currSelection := sel'
            bestSelection := bestSel
            currAmount := amt'
            currSelectionWaste := wst'
            bestWaste := bestWaste
            currWeight := wt'
            maxTxWeightExceeded := maxWtExc
            nextUtxo := next'
            currTry := currTry
            isDone := false
            algoCompleted := false }
      else
        { currSelection := currSelection
          bestSelection := bestSel
          currAmount := currAmount
          currSelectionWaste := currSelectionWaste
          bestWaste := bestWaste
          currWeight := currWeight
          maxTxWeightExceeded := maxWtExc
          nextUtxo := nextUtxo
          currTry := currTry
          isDone := false
          algoCompleted := false }

def bnbLoop (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) : Nat → BnBState → BnBState
  | 0, st => st
  | fuel + 1, st =>
    if st.isDone then
      st
    else
      bnbLoop pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh
        fuel (bnbStep pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st)

def bnbInitState : BnBState :=
  { currSelection := []
    bestSelection := []
    currAmount := 0
    currSelectionWaste := 0
    bestWaste := MAX_MONEY
    currWeight := 0
    maxTxWeightExceeded := false
    nextUtxo := 0
    currTry := 0
    isDone := false
    algoCompleted := true }

def selectCoinsBnBSorted (pool : Array OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : SelectionResult :=
  let (lookahead, totalAvailable) := computeLookahead pool
  if totalAvailable < selectionTarget || pool.size == 0 then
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
    let isFeerateHigh := pool[0]!.fee > pool[0]!.longTermFee
    let finalSt := bnbLoop pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh totalTries bnbInitState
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
        totalWaste := finalSt.bestWaste
        target := selectionTarget
        useEffective := !(pool[lastIdx]!.subtractFeeOutputs)
        bumpFeeDiscount := 0
        algoCompleted := finalSt.algoCompleted
        selectionsEvaluated := finalSt.currTry }

def selectCoinsBnB (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : SelectionResult :=
  let sortedPool := (sortBy bnbCmp utxoPool).toArray
  selectCoinsBnBSorted sortedPool selectionTarget costOfChange maxSelectionWeight totalTries

def selectCoinsBnBWith (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : SelectionResult :=
  selectCoinsBnBSorted (srt bnbCmp utxoPool).toArray selectionTarget costOfChange maxSelectionWeight totalTries

def shiftLoopBnBPops (pool : Array OutputGroup) : List Nat → Nat
  | [] => 0
  | idx :: rest =>
    match skipClones pool (idx + 1) with
    | some _ => 1
    | none => 1 + shiftLoopBnBPops pool rest

def shiftLoopBnBCloneSteps (pool : Array OutputGroup) : List Nat → Nat
  | [] => 0
  | idx :: rest =>
    match skipClones pool (idx + 1) with
    | some _ => skipClonesSteps pool (idx + 1)
    | none => skipClonesSteps pool (idx + 1) + shiftLoopBnBCloneSteps pool rest

def bnbStepPops (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) (st : BnBState) : Nat :=
  if st.isDone then
    0
  else
    let currTry := st.currTry + 1
    let (shouldCut0, shouldShift0, _, _, _) :=
      bnbEval pool lookahead selectionTarget costOfChange maxSelectionWeight isFeerateHigh st
    if currTry ≥ totalTries then
      0
    else
      let shouldCut := shouldCut0 || (st.nextUtxo + 1 == pool.size)
      if shouldCut then
        1 + shiftLoopBnBPops pool st.currSelection
      else if shouldShift0 then
        shiftLoopBnBPops pool (st.nextUtxo :: st.currSelection)
      else
        0

def bnbStepCloneSteps (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) (st : BnBState) : Nat :=
  if st.isDone then
    0
  else
    let currTry := st.currTry + 1
    let (shouldCut0, shouldShift0, _, _, _) :=
      bnbEval pool lookahead selectionTarget costOfChange maxSelectionWeight isFeerateHigh st
    if currTry ≥ totalTries then
      0
    else
      let shouldCut := shouldCut0 || (st.nextUtxo + 1 == pool.size)
      if shouldCut then
        shiftLoopBnBCloneSteps pool st.currSelection
      else if shouldShift0 then
        shiftLoopBnBCloneSteps pool (st.nextUtxo :: st.currSelection)
      else
        0

def bnbStepWork (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) (st : BnBState) : Nat :=
  if st.isDone then
    0
  else
    1 + bnbStepPops pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st +
      bnbStepCloneSteps pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st

def bnbLoopPops (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) : Nat → BnBState → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.isDone then
      0
    else
      bnbStepPops pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st +
      bnbLoopPops pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh fuel
        (bnbStep pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st)

def bnbLoopCloneSteps (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) : Nat → BnBState → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.isDone then
      0
    else
      bnbStepCloneSteps pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st +
      bnbLoopCloneSteps pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh fuel
        (bnbStep pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st)

def bnbLoopWork (pool : Array OutputGroup) (lookahead : Array Int)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat) (isFeerateHigh : Bool) : Nat → BnBState → Nat
  | 0, _ => 0
  | fuel + 1, st =>
    if st.isDone then
      0
    else
      bnbStepWork pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st +
      bnbLoopWork pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh fuel
        (bnbStep pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh st)

def selectCoinsBnBWork (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : Nat :=
  let pool := (sortBy bnbCmp utxoPool).toArray
  let (lookahead, totalAvailable) := computeLookahead pool
  if totalAvailable < selectionTarget || pool.size == 0 then
    0
  else
    let isFeerateHigh := pool[0]!.fee > pool[0]!.longTermFee
    bnbLoopWork pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh totalTries bnbInitState

def selectCoinsBnBPops (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) : Nat :=
  let pool := (sortBy bnbCmp utxoPool).toArray
  let (lookahead, totalAvailable) := computeLookahead pool
  if totalAvailable < selectionTarget || pool.size == 0 then
    0
  else
    let isFeerateHigh := pool[0]!.fee > pool[0]!.longTermFee
    bnbLoopPops pool lookahead selectionTarget costOfChange maxSelectionWeight totalTries isFeerateHigh totalTries bnbInitState

end CoinSelection
