import Types
import BnB
import CoinGrinder
import Knapsack
import Common.Wire

open Wire
open CoinSelection

namespace Ffi

def readGroup (r : Rd) : OutputGroup × Rd :=
  let (val, r) := r.i64
  let (eff, r) := r.i64
  let (fee, r) := r.i64
  let (ltFee, r) := r.i64
  let (wt, r) := r.i32
  let (sffo, r) := r.u8
  let (inCnt, r) := r.u32
  ({ value := val
     effectiveValue := eff
     fee := fee
     longTermFee := ltFee
     weight := wt
     subtractFeeOutputs := sffo != 0
     inputCount := inCnt.toNat }, r)

def readPool (r : Rd) : List OutputGroup × Rd := Id.run do
  let (n, r0) := r.u32
  let mut rCur := r0
  let mut acc : Array OutputGroup := #[]
  for _ in [0:n.toNat] do
    let (g, rNext) := readGroup rCur
    acc := acc.push g
    rCur := rNext
  return (acc.toList, rCur)

def statusToU8 : SelectionStatus → UInt8
  | .ok => 0
  | .errInsufficient => 1
  | .errMaxWeight => 2

def writeResult (res : SelectionResult) : Wr :=
  let w := Wr.mk ByteArray.empty
  let w := w.u8 (statusToU8 res.status)
  let w := w.i64 res.selectedAmount
  let w := w.i64 res.selectedValue
  let w := w.i64 res.selectedEffectiveValue
  let w := w.i32 res.selectedWeight
  let w := w.u32 (UInt32.ofNat res.selectedInputCount)
  let w := w.i64 res.inputWaste
  let w := w.i64 res.totalWaste
  let w := w.bool res.algoCompleted
  w.u64 (UInt64.ofNat res.selectionsEvaluated)

def observable (res : SelectionResult) : SelectionStatus × Int × Int × Int × Int × Nat × Int × Bool × Nat :=
  (res.status, res.selectedAmount, res.selectedValue, res.selectedEffectiveValue, res.selectedWeight,
    res.selectedInputCount, res.totalWaste, res.algoCompleted, res.selectionsEvaluated)

def hasWeightTie (pool : List OutputGroup) : Bool :=
  pool.any (fun a => pool.any (fun b =>
    a.selectionAmount == b.selectionAmount && a.waste == b.waste && a.weight != b.weight))

def tieFlags (pool : List OutputGroup) (res alt : SelectionResult) : UInt8 :=
  (if observable res != observable alt then 1 else 0) + (if hasWeightTie pool then 2 else 0)

def doBnB (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (target, r) := r.i64
  let (coc, r) := r.i64
  let (maxW, r) := r.i32
  let (pool, _) := readPool r
  let res := selectCoinsBnBWith stdSorter pool target coc maxW
  (writeResult res).u8 (tieFlags pool res (selectCoinsBnBWith insSorter pool target coc maxW))

def doCoinGrinder (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (target, r) := r.i64
  let (chgTarget, r) := r.i64
  let (maxW, r) := r.i32
  let (pool, _) := readPool r
  let res := coinGrinderWith stdSorter pool target chgTarget maxW
  (writeResult res).u8 (tieFlags pool res (coinGrinderWith insSorter pool target chgTarget maxW))

def doWaste (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (target, r) := r.i64
  let (minViableChange, r) := r.i64
  let (changeCost, r) := r.i64
  let (changeFee, r) := r.i64
  let (bumpDiscount, r) := r.i64
  let (useEffU, r) := r.u8
  let (wasteB, r) := r.i64
  let (countB, r) := r.u32
  let (pool, _) := readPool r
  let arr := pool.toArray
  let idxs := List.range arr.size
  let resA : SelectionResult :=
    { status := .ok
      selectedIndices := idxs
      selectedInputCount := sumInputCount arr idxs
      selectedValue := sumValue arr idxs
      selectedEffectiveValue := sumEffectiveValue arr idxs
      selectedAmount := sumAmount arr idxs
      selectedWeight := sumWeight arr idxs
      inputWaste := sumWaste arr idxs
      totalWaste := 0
      target := target
      useEffective := useEffU != 0
      bumpFeeDiscount := bumpDiscount
      algoCompleted := true
      selectionsEvaluated := 0 }
  let resB : SelectionResult :=
    { resA with selectedIndices := List.range countB.toNat, selectedInputCount := countB.toNat }
  let chg := resA.getChange minViableChange changeFee
  let wst := resA.recalculateWaste minViableChange changeCost changeFee
  let better := resA.betterThan resB wst wasteB
  let w := Wr.mk ByteArray.empty
  let w := w.i64 chg
  let w := w.i64 wst
  let w := w.u32 (UInt32.ofNat resA.selectedInputCount)
  w.bool better

def bitStreamOracle (bits : ByteArray) (stride : Nat) (rep idx : Nat) : Bool :=
  let pos := rep * stride + idx
  let byteIdx := pos / 8
  if byteIdx < bits.size then
    (((bits.get! byteIdx).toNat >>> (pos % 8)) &&& 1) == 1
  else
    false

def doKnapsack (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (target, r) := r.i64
  let (chgTarget, r) := r.i64
  let (maxW, r) := r.i32
  let (pool, r) := readPool r
  let (byteLen, r) := r.u32
  let bits := r.b.extract r.o (r.o + byteLen.toNat)
  let initP : KnapsackPartition :=
    { exactMatch := none, applicable := [], nTotalLower := 0, lowestLarger := none, maxWeightExceeded := false }
  let stride := (partitionGroups target chgTarget maxW pool initP).applicable.length
  let oracle := bitStreamOracle bits stride
  let res := knapsackSolverWith stdSorter pool target chgTarget maxW oracle
  (writeResult res).u8 (tieFlags pool res (knapsackSolverWith insSorter pool target chgTarget maxW oracle))

@[export lean_cs_bnb]
def leanCsBnB (rec : ByteArray) : ByteArray :=
  (doBnB rec).b

@[export lean_cs_coingrinder]
def leanCsCoinGrinder (rec : ByteArray) : ByteArray :=
  (doCoinGrinder rec).b

@[export lean_cs_waste]
def leanCsWaste (rec : ByteArray) : ByteArray :=
  (doWaste rec).b

@[export lean_cs_knapsack]
def leanCsKnapsack (rec : ByteArray) : ByteArray :=
  (doKnapsack rec).b

end Ffi
