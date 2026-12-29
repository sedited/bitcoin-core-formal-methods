import Types

namespace CoinSelection

def KNAPSACK_ITERATIONS : Nat := 1000

structure ApproxState where
  vfBest : Array Bool
  nBest : Int
  repsRun : Nat
  deriving Repr, DecidableEq, Inhabited

structure PassState where
  vfIncluded : Array Bool
  nTotal : Int
  selectedWeight : Int
  fReachedTarget : Bool
  vfBest : Array Bool
  nBest : Int
  deriving Repr, DecidableEq, Inhabited

def approxPassLoop (groups : Array OutputGroup) (nTargetValue maxSelectionWeight : Int)
    (randBit : Nat → Bool) (isFirstPass : Bool) : Nat → PassState → PassState
  | 0, st => st
  | rem + 1, st =>
    let i := groups.size - (rem + 1)
    let takeIt := if isFirstPass then randBit i else !(st.vfIncluded.getD i false)
    if takeIt then
      let g := groups[i]!
      let nTotal1 := st.nTotal + g.selectionAmount
      let wt1 := st.selectedWeight + g.weight
      let inc1 := st.vfIncluded.set! i true
      if nTotal1 ≥ nTargetValue && wt1 ≤ maxSelectionWeight then
        let (bestV, bestN) :=
          if nTotal1 < st.nBest then
            (inc1, nTotal1)
          else
            (st.vfBest, st.nBest)
        let inc2 := inc1.set! i false
        approxPassLoop groups nTargetValue maxSelectionWeight randBit isFirstPass rem
          { vfIncluded := inc2
            nTotal := st.nTotal
            selectedWeight := st.selectedWeight
            fReachedTarget := true
            vfBest := bestV
            nBest := bestN }
      else
        approxPassLoop groups nTargetValue maxSelectionWeight randBit isFirstPass rem
          { vfIncluded := inc1
            nTotal := nTotal1
            selectedWeight := wt1
            fReachedTarget := st.fReachedTarget
            vfBest := st.vfBest
            nBest := st.nBest }
    else
      approxPassLoop groups nTargetValue maxSelectionWeight randBit isFirstPass rem st

def approxOneRep (groups : Array OutputGroup) (nTargetValue maxSelectionWeight : Int)
    (randBit : Nat → Bool) (vfBest : Array Bool) (nBest : Int) : Array Bool × Int :=
  let initPass : PassState :=
    { vfIncluded := Array.replicate groups.size false
      nTotal := 0
      selectedWeight := 0
      fReachedTarget := false
      vfBest := vfBest
      nBest := nBest }
  let afterPass0 := approxPassLoop groups nTargetValue maxSelectionWeight randBit true groups.size initPass
  if afterPass0.fReachedTarget then
    (afterPass0.vfBest, afterPass0.nBest)
  else
    let afterPass1 := approxPassLoop groups nTargetValue maxSelectionWeight randBit false groups.size afterPass0
    (afterPass1.vfBest, afterPass1.nBest)

def approxLoop (groups : Array OutputGroup) (nTargetValue maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool) : Nat → ApproxState → ApproxState
  | 0, st => st
  | rem + 1, st =>
    if st.nBest == nTargetValue then
      st
    else
      let (vfBest', nBest') := approxOneRep groups nTargetValue maxSelectionWeight (randOracle st.repsRun) st.vfBest st.nBest
      approxLoop groups nTargetValue maxSelectionWeight randOracle rem
        { vfBest := vfBest'
          nBest := nBest'
          repsRun := st.repsRun + 1 }

def approximateBestSubset (groups : Array OutputGroup) (nTotalLower nTargetValue maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool) (iterations : Nat := KNAPSACK_ITERATIONS) : ApproxState :=
  let initSt : ApproxState :=
    { vfBest := Array.replicate groups.size true
      nBest := nTotalLower
      repsRun := 0 }
  approxLoop groups nTargetValue maxSelectionWeight randOracle iterations initSt

def detRandOracle (seed : UInt64) (rep idx : Nat) : Bool :=
  let x := seed ^^^ (UInt64.ofNat rep * 0x9e3779b97f4a7c15) ^^^ (UInt64.ofNat idx * 0xbf58476d1ce4e5b9)
  let y := (x ^^^ (x >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (y ^^^ (y >>> 27)) * 0x94d049bb133111eb
  ((z ^^^ (z >>> 31)) &&& 1) == 1

def selectedFromMask (groups : Array OutputGroup) (mask : Array Bool) : List Nat :=
  let rec go : Nat → List Nat → List Nat
    | 0, acc => acc
    | i + 1, acc =>
      if mask.getD i false then
        go i (i :: acc)
      else
        go i acc
  go groups.size []

def makeSingleResult (g : OutputGroup) (nTargetValue : Int) (reps : Nat) : SelectionResult :=
  { status := .ok
    selectedIndices := [0]
    selectedInputCount := g.inputCount
    selectedValue := g.value
    selectedEffectiveValue := g.effectiveValue
    selectedAmount := g.selectionAmount
    selectedWeight := g.weight
    inputWaste := g.waste
    totalWaste := 0
    target := nTargetValue
    useEffective := !g.subtractFeeOutputs
    bumpFeeDiscount := 0
    algoCompleted := true
    selectionsEvaluated := reps }

def makeListResult (groups : Array OutputGroup) (indices : List Nat) (nTargetValue : Int) (reps : Nat) : SelectionResult :=
  let useEff := match indices.getLast? with
    | some idx => !(groups[idx]!.subtractFeeOutputs)
    | none => true
  { status := .ok
    selectedIndices := indices
    selectedInputCount := sumInputCount groups indices
    selectedValue := sumValue groups indices
    selectedEffectiveValue := sumEffectiveValue groups indices
    selectedAmount := sumAmount groups indices
    selectedWeight := sumWeight groups indices
    inputWaste := sumWaste groups indices
    totalWaste := 0
    target := nTargetValue
    useEffective := useEff
    bumpFeeDiscount := 0
    algoCompleted := true
    selectionsEvaluated := reps }

def makeErrorResult (st : SelectionStatus) (nTargetValue : Int) (reps : Nat) : SelectionResult :=
  { status := st
    selectedIndices := []
    selectedValue := 0
    selectedEffectiveValue := 0
    selectedAmount := 0
    selectedWeight := 0
    inputWaste := 0
    totalWaste := 0
    target := nTargetValue
    useEffective := true
    bumpFeeDiscount := 0
    algoCompleted := true
    selectionsEvaluated := reps }

structure KnapsackPartition where
  exactMatch : Option OutputGroup
  applicable : List OutputGroup
  nTotalLower : Int
  lowestLarger : Option OutputGroup
  maxWeightExceeded : Bool
  deriving Repr, DecidableEq, Inhabited

def partitionGroups (nTargetValue changeTarget maxSelectionWeight : Int) :
    List OutputGroup → KnapsackPartition → KnapsackPartition
  | [], acc => { acc with applicable := acc.applicable.reverse }
  | g :: gs, acc =>
    if acc.exactMatch.isSome then
      acc
    else if g.weight > maxSelectionWeight then
      partitionGroups nTargetValue changeTarget maxSelectionWeight gs
        { acc with maxWeightExceeded := true }
    else if g.selectionAmount == nTargetValue then
      { acc with exactMatch := some g }
    else if g.selectionAmount < nTargetValue + changeTarget then
      partitionGroups nTargetValue changeTarget maxSelectionWeight gs
        { acc with
          applicable := g :: acc.applicable
          nTotalLower := acc.nTotalLower + g.selectionAmount }
    else
      let ll' := match acc.lowestLarger with
        | none => some g
        | some cur => if g.selectionAmount < cur.selectionAmount then some g else some cur
      partitionGroups nTargetValue changeTarget maxSelectionWeight gs
        { acc with lowestLarger := ll' }

def knapsackSolverWith (srt : GroupSorter) (groups : List OutputGroup)
    (nTargetValue changeTarget maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool := detRandOracle 1)
    (iterations : Nat := KNAPSACK_ITERATIONS) : SelectionResult :=
  let initP : KnapsackPartition :=
    { exactMatch := none
      applicable := []
      nTotalLower := 0
      lowestLarger := none
      maxWeightExceeded := false }
  let part := partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP
  match part.exactMatch with
  | some g => makeSingleResult g nTargetValue 0
  | none =>
    let appArr := part.applicable.toArray
    let allIdx := List.range appArr.size
    let totalAppWeight := sumWeight appArr allIdx
    if part.nTotalLower == nTargetValue && totalAppWeight ≤ maxSelectionWeight then
      makeListResult appArr allIdx nTargetValue 0
    else
      let maxWtExc := part.maxWeightExceeded || (part.nTotalLower == nTargetValue && totalAppWeight > maxSelectionWeight)
      if part.nTotalLower < nTargetValue then
        match part.lowestLarger with
        | none =>
          makeErrorResult (if maxWtExc then .errMaxWeight else .errInsufficient) nTargetValue 0
        | some ll =>
          makeSingleResult ll nTargetValue 0
      else
        let sortedArr := (srt bnbCmp part.applicable).toArray
        let st1 := approximateBestSubset sortedArr part.nTotalLower nTargetValue maxSelectionWeight randOracle iterations
        let (stFinal, totalReps) :=
          if st1.nBest != nTargetValue && part.nTotalLower ≥ nTargetValue + changeTarget then
            let st2 := approximateBestSubset sortedArr part.nTotalLower (nTargetValue + changeTarget) maxSelectionWeight
              (fun rep idx => randOracle (st1.repsRun + rep) idx) iterations
            (st2, st1.repsRun + st2.repsRun)
          else
            (st1, st1.repsRun)
        match part.lowestLarger with
        | some ll =>
          if (stFinal.nBest != nTargetValue && stFinal.nBest < nTargetValue + changeTarget) ||
              ll.selectionAmount ≤ stFinal.nBest then
            makeSingleResult ll nTargetValue totalReps
          else
            let chosen := selectedFromMask sortedArr stFinal.vfBest
            let chosenWt := sumWeight sortedArr chosen
            if chosenWt > maxSelectionWeight then
              makeSingleResult ll nTargetValue totalReps
            else
              makeListResult sortedArr chosen nTargetValue totalReps
        | none =>
          let chosen := selectedFromMask sortedArr stFinal.vfBest
          let chosenWt := sumWeight sortedArr chosen
          if chosenWt > maxSelectionWeight then
            makeErrorResult .errMaxWeight nTargetValue totalReps
          else
            makeListResult sortedArr chosen nTargetValue totalReps

def knapsackSolver (groups : List OutputGroup) (nTargetValue changeTarget maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool := detRandOracle 1)
    (iterations : Nat := KNAPSACK_ITERATIONS) : SelectionResult :=
  knapsackSolverWith insSorter groups nTargetValue changeTarget maxSelectionWeight randOracle iterations

end CoinSelection
