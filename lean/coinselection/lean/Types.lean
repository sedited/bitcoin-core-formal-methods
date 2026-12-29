import Common.StdSort

namespace CoinSelection

def COIN : Int := 100000000

def MAX_MONEY : Int := 21000000 * COIN

def TOTAL_TRIES : Nat := 100000

def CHANGE_LOWER : Int := 50000

def CHANGE_UPPER : Int := 1000000

def INT_MAX : Int := 2147483647

structure OutputGroup where
  value : Int
  effectiveValue : Int
  fee : Int
  longTermFee : Int
  weight : Int
  subtractFeeOutputs : Bool
  inputCount : Nat := 1
  deriving Repr, DecidableEq, Inhabited

def OutputGroup.selectionAmount (g : OutputGroup) : Int :=
  if g.subtractFeeOutputs then g.value else g.effectiveValue

def OutputGroup.waste (g : OutputGroup) : Int :=
  g.fee - g.longTermFee

def bnbCmp (a b : OutputGroup) : Bool :=
  if a.selectionAmount == b.selectionAmount then
    a.waste < b.waste
  else
    a.selectionAmount > b.selectionAmount

def cgCmp (a b : OutputGroup) : Bool :=
  if a.selectionAmount == b.selectionAmount then
    a.weight < b.weight
  else
    a.selectionAmount > b.selectionAmount

def insertBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy lt x (sortBy lt xs)

abbrev GroupSorter := (OutputGroup → OutputGroup → Bool) → List OutputGroup → List OutputGroup

def insSorter : GroupSorter := fun cmp xs => sortBy cmp xs

def sortedAdj (cmp : OutputGroup → OutputGroup → Bool) : List OutputGroup → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !cmp b a && sortedAdj cmp (b :: rest)

def stdSorter : GroupSorter := fun cmp xs =>
  let s := StdSort.sort cmp xs
  if s.isPerm xs && sortedAdj cmp s then s else sortBy cmp xs

inductive SelectionStatus where
  | ok
  | errInsufficient
  | errMaxWeight
  deriving Repr, DecidableEq, Inhabited

structure SelectionResult where
  status : SelectionStatus
  selectedIndices : List Nat
  selectedInputCount : Nat := 0
  selectedValue : Int
  selectedEffectiveValue : Int
  selectedAmount : Int
  selectedWeight : Int
  inputWaste : Int
  totalWaste : Int
  target : Int
  useEffective : Bool
  bumpFeeDiscount : Int
  algoCompleted : Bool
  selectionsEvaluated : Nat
  deriving Repr, DecidableEq, Inhabited

def SelectionResult.effectiveWithDiscount (r : SelectionResult) : Int :=
  r.selectedEffectiveValue + r.bumpFeeDiscount

def SelectionResult.getChange (r : SelectionResult) (minViableChange changeFee : Int) : Int :=
  let change :=
    if r.useEffective then
      r.effectiveWithDiscount - r.target - changeFee
    else
      r.selectedValue - r.target
  if change < minViableChange then 0 else change

def SelectionResult.recalculateWaste (r : SelectionResult) (minViableChange changeCost changeFee : Int) : Int :=
  let baseWaste := r.inputWaste - r.bumpFeeDiscount
  if r.getChange minViableChange changeFee != 0 then
    baseWaste + changeCost
  else
    let selEff := if r.useEffective then r.effectiveWithDiscount else r.selectedValue
    baseWaste + (selEff - r.target)

def SelectionResult.betterThan (a b : SelectionResult) (wasteA wasteB : Int) : Bool :=
  wasteA < wasteB || (wasteA == wasteB && a.selectedInputCount > b.selectedInputCount)

def generateChangeTarget (paymentValue changeFee randVal : Int) : Int :=
  if paymentValue ≤ CHANGE_LOWER / 2 then
    changeFee + CHANGE_LOWER
  else
    let upperBound := min (paymentValue * 2) CHANGE_UPPER
    let span := upperBound - CHANGE_LOWER
    changeFee + (if span > 0 then randVal % span else 0) + CHANGE_LOWER

def sumAmount (pool : Array OutputGroup) : List Nat → Int
  | [] => 0
  | i :: is => pool[i]!.selectionAmount + sumAmount pool is

def sumWeight (pool : Array OutputGroup) : List Nat → Int
  | [] => 0
  | i :: is => pool[i]!.weight + sumWeight pool is

def sumWaste (pool : Array OutputGroup) : List Nat → Int
  | [] => 0
  | i :: is => pool[i]!.waste + sumWaste pool is

def sumValue (pool : Array OutputGroup) : List Nat → Int
  | [] => 0
  | i :: is => pool[i]!.value + sumValue pool is

def sumEffectiveValue (pool : Array OutputGroup) : List Nat → Int
  | [] => 0
  | i :: is => pool[i]!.effectiveValue + sumEffectiveValue pool is

def sumInputCount (pool : Array OutputGroup) : List Nat → Nat
  | [] => 0
  | i :: is => pool[i]!.inputCount + sumInputCount pool is

def listLexLt : List Nat → List Nat → Prop
  | [], _ :: _ => True
  | _ :: _, [] => False
  | [], [] => False
  | a :: as, b :: bs => a < b ∨ (a = b ∧ listLexLt as bs)

def strictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b ∧ strictlyInc (b :: rest)

def allLt (n : Nat) : List Nat → Prop
  | [] => True
  | a :: rest => a < n ∧ allLt n rest

def isValidSubset (n : Nat) (L : List Nat) : Prop :=
  L ≠ [] ∧ strictlyInc L ∧ allLt n L

def buildLookaheadAux (pool : Array OutputGroup) : Nat → Int → Array Int → Array Int × Int
  | 0, acc, arr => (arr, acc)
  | i + 1, acc, arr =>
    let arr' := arr.set! i acc
    let acc' := acc + pool[i]!.selectionAmount
    buildLookaheadAux pool i acc' arr'

def computeLookahead (pool : Array OutputGroup) : Array Int × Int :=
  buildLookaheadAux pool pool.size 0 (Array.replicate pool.size 0)

def skipClones (pool : Array OutputGroup) (nextUtxo : Nat) : Option Nat :=
  if h : nextUtxo < pool.size then
    if pool[nextUtxo - 1]!.selectionAmount == pool[nextUtxo].selectionAmount then
      if nextUtxo + 1 ≥ pool.size then
        none
      else
        skipClones pool (nextUtxo + 1)
    else
      some nextUtxo
  else
    none
termination_by pool.size - nextUtxo

def skipClonesSteps (pool : Array OutputGroup) (nextUtxo : Nat) : Nat :=
  if h : nextUtxo < pool.size then
    if pool[nextUtxo - 1]!.selectionAmount == pool[nextUtxo].selectionAmount then
      if nextUtxo + 1 ≥ pool.size then
        1
      else
        1 + skipClonesSteps pool (nextUtxo + 1)
    else
      1
  else
    0
termination_by pool.size - nextUtxo

end CoinSelection
