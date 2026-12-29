import Cost
import ScriptCost.Core
import ScriptCost.SummaryTypes

namespace BlockBounds

open Bytes Cost ScriptCost SigHash

def maxBlockWu : Nat := 4000000
def maxBlockBaseBytes : Nat := 1000000
def maxBlockSigOpsCost : Nat := 80000
def maxStdTxWu : Nat := 400000
def maxStdTxBaseBytes : Nat := 100000
def maxStdTxSigOpsCost : Nat := 16000
def bip54TxSigOpsCap : Nat := 2500
def minInputBaseBytes : Nat := 41
def maxOpsPerScript : Nat := 201
def maxScriptSize : Nat := 10000
def maxElementSize : Nat := 520
def maxStackCopyPerOp : Nat := 1560
def tapscriptWeightPerSig : Nat := 50
def minTapscriptInputWu : Nat := 199
def maxStackSize : Nat := 1000
def singleInputStackCapBytes : Nat := 520000
def maxCheckQueueWorkers : Nat := 16

def sumNat {α : Type} (f : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun acc x => acc + f x) 0

def maxNat {α : Type} (f : α → Nat) (xs : List α) : Nat :=
  xs.foldl (fun acc x => max acc (f x)) 0

theorem sumNat_nil {α : Type} (f : α → Nat) : sumNat f [] = 0 := rfl

theorem sumNat_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    sumNat f (x :: xs) = f x + sumNat f xs := by
  have hshift : ∀ (l : List α) (a : Nat),
      l.foldl (fun acc y => acc + f y) a = a + l.foldl (fun acc y => acc + f y) 0 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y rest ih => intro a; simp only [List.foldl_cons, Nat.zero_add]; rw [ih (a + f y), ih (f y)]; omega
  unfold sumNat; simp only [List.foldl_cons, Nat.zero_add]; exact hshift xs (f x)

theorem maxNat_nil {α : Type} (f : α → Nat) : maxNat f [] = 0 := rfl

theorem maxNat_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    maxNat f (x :: xs) = max (f x) (maxNat f xs) := by
  have hshift : ∀ (l : List α) (a : Nat),
      l.foldl (fun acc y => max acc (f y)) a = max a (l.foldl (fun acc y => max acc (f y)) 0) := by
    intro l; induction l with
    | nil => intro a; simp
    | cons y rest ih => intro a; simp only [List.foldl_cons, Nat.zero_max]; rw [ih (max a (f y)), ih (f y)]; omega
  unfold maxNat; simp only [List.foldl_cons, Nat.zero_max]; exact hshift xs (f x)

theorem sumNat_mono {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : sumNat f xs ≤ sumNat g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    rw [sumNat_cons, sumNat_cons]
    exact Nat.add_le_add (h x (List.mem_cons_self ..)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sumNat_add {α : Type} (f g : α → Nat) (xs : List α) :
    sumNat (fun x => f x + g x) xs = sumNat f xs + sumNat g xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]; omega

theorem sumNat_mul_left {α : Type} (k : Nat) (f : α → Nat) (xs : List α) :
    sumNat (fun x => k * f x) xs = k * sumNat f xs := by
  induction xs with
  | nil => simp [sumNat_nil]
  | cons x rest ih => rw [sumNat_cons, sumNat_cons, ih, Nat.mul_add]

theorem sumNat_mul_right {α : Type} (f : α → Nat) (k : Nat) (xs : List α) :
    sumNat (fun x => f x * k) xs = sumNat f xs * k := by
  induction xs with
  | nil => simp [sumNat_nil]
  | cons x rest ih => rw [sumNat_cons, sumNat_cons, ih, Nat.add_mul]

theorem sumNat_const {α : Type} (k : Nat) (xs : List α) :
    sumNat (fun _ => k) xs = xs.length * k := by
  induction xs with
  | nil => simp [sumNat_nil]
  | cons x rest ih => rw [sumNat_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

theorem maxNat_le {α : Type} (f : α → Nat) (xs : List α) (b : Nat)
    (h : ∀ x ∈ xs, f x ≤ b) : maxNat f xs ≤ b := by
  induction xs with
  | nil => exact Nat.zero_le b
  | cons x rest ih =>
    rw [maxNat_cons]
    exact Nat.max_le.mpr ⟨h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

def singleInputPeakCapBound (w : Nat) : Nat :=
  max 1090176 (max (569632 + w) (49632 + 2 * w))

def blockPeakCapBound (maxWu : Nat) : Nat :=
  25 * maxWu + maxCheckQueueWorkers * 1090176 + 2 * maxWu

def verifyScriptPeakCapBound (w : Nat) : Nat :=
  max 1090176 (max (1003 * 544 + 25 * w) (2 * (25 * w) + max 1632 (25 + w)))

structure CoupledInputSpec where
  baseBytes : Nat
  witBytes : Nat
  isTapscript : Bool
  isWitnessV0 : Bool
  steps : Nat
  ecdsaChecks : Nat
  scriptSigEcdsaChecks : Nat
  schnorrChecks : Nat
  tapTweaks : Nat
  uncachedLegacySigHashes : Nat
  uncachedWitV0SigHashes : Nat
  hashOps : Nat
  hash160Ops : Nat := 0
  ripemd160Ops : Nat
  sha1Ops : Nat
  findAndDeleteSigs : Nat
  scriptCodeBytes : Nat
  singleOutBytes : Nat
  peakAllocBytes : Nat
  stackCopyOps : Nat := 0
  stackCopyBytes : Nat := 0
  scriptBytes : Nat := 0
  isP2sh : Bool := false

def CoupledInputSpec.weightWu (inp : CoupledInputSpec) : Nat :=
  4 * inp.baseBytes + inp.witBytes

def CoupledInputSpec.nonPushOpBound (sigPushOnly : Bool) (inp : CoupledInputSpec) : Nat :=
  if inp.isTapscript then inp.witBytes
  else maxOpsPerScript + (if inp.isP2sh then 1 else 0) +
    (if sigPushOnly then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes)))

def CoupledInputSpec.baseStepBound (sigPushOnly : Bool) (inp : CoupledInputSpec) : Nat :=
  if inp.isTapscript then 2 * inp.witBytes + 35
  else inp.nonPushOpBound sigPushOnly + (2 * maxScriptSize + 45) + 2 * (inp.baseBytes - minInputBaseBytes)

def CoupledInputSpec.stackCopyCap (_sigPushOnly : Bool) (inp : CoupledInputSpec) : Nat :=
  inp.stackCopyOps * maxStackCopyPerOp +
    (if inp.isTapscript then inp.witBytes + 34
     else (maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes))

def CoupledInputSpec.Valid (sigPushOnly : Bool) (inp : CoupledInputSpec) : Prop :=
  minInputBaseBytes ≤ inp.baseBytes ∧
  !(inp.isTapscript && inp.isWitnessV0) ∧
  inp.scriptSigEcdsaChecks ≤ (if sigPushOnly then 0 else maxOpsPerScript) ∧
  inp.ecdsaChecks ≤ maxOpsPerScript + inp.scriptSigEcdsaChecks ∧
  inp.uncachedLegacySigHashes + inp.uncachedWitV0SigHashes ≤ inp.ecdsaChecks ∧
  inp.uncachedWitV0SigHashes ≤ (if inp.isWitnessV0 then maxOpsPerScript else 0) ∧
  tapscriptWeightPerSig * inp.schnorrChecks ≤ inp.weightWu ∧
  inp.tapTweaks ≤ 1 ∧
  minTapscriptInputWu * inp.tapTweaks ≤ inp.weightWu ∧
  inp.hashOps + inp.hash160Ops ≤ inp.nonPushOpBound sigPushOnly ∧
  inp.ripemd160Ops + inp.hash160Ops ≤ inp.nonPushOpBound sigPushOnly ∧
  inp.sha1Ops ≤ inp.nonPushOpBound sigPushOnly ∧
  inp.stackCopyOps ≤ inp.nonPushOpBound sigPushOnly ∧
  inp.steps ≤ inp.baseStepBound sigPushOnly ∧
  inp.stackCopyBytes ≤ inp.stackCopyCap sigPushOnly ∧
  inp.findAndDeleteSigs ≤ maxOpsPerScript + inp.scriptSigEcdsaChecks ∧
  inp.scriptCodeBytes ≤ maxScriptSize ∧
  inp.scriptBytes ≤ (if inp.isTapscript then inp.witBytes else 2 * maxScriptSize) ∧
  inp.peakAllocBytes ≤ singleInputPeakCapBound inp.witBytes

def CoupledInputSpec.SingleInputValid (maxWu maxBase : Nat) (sigPushOnly : Bool)
    (inp : CoupledInputSpec) : Prop :=
  inp.Valid sigPushOnly ∧
  inp.baseBytes ≤ maxBase ∧
  inp.witBytes ≤ maxWu ∧
  inp.weightWu ≤ maxWu ∧
  inp.singleOutBytes ≤ maxBase ∧
  (inp.isTapscript = true →
    inp.ecdsaChecks = 0 ∧ inp.uncachedLegacySigHashes = 0 ∧ inp.uncachedWitV0SigHashes = 0 ∧
    inp.findAndDeleteSigs = 0 ∧ inp.isP2sh = false ∧
    inp.schnorrChecks + inp.hashOps + inp.hash160Ops + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ inp.witBytes) ∧
  (inp.isWitnessV0 = true →
    inp.scriptSigEcdsaChecks = 0 ∧ inp.ecdsaChecks ≤ maxOpsPerScript ∧
    inp.uncachedLegacySigHashes = 0 ∧ inp.schnorrChecks = 0 ∧ inp.tapTweaks = 0 ∧
    inp.findAndDeleteSigs = 0 ∧
    inp.ecdsaChecks + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
      inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ maxOpsPerScript ∧
    inp.hashOps + inp.hash160Ops ≤ maxOpsPerScript + (if inp.isP2sh then 1 else 0) ∧
    inp.ripemd160Ops + inp.hash160Ops ≤ maxOpsPerScript + (if inp.isP2sh then 1 else 0)) ∧
  (inp.isTapscript = false → inp.isWitnessV0 = false →
    inp.uncachedWitV0SigHashes = 0 ∧ inp.schnorrChecks = 0 ∧ inp.tapTweaks = 0 ∧ inp.witBytes = 0 ∧
    max inp.ecdsaChecks inp.findAndDeleteSigs + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
      inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤
      maxOpsPerScript + (if sigPushOnly || inp.isP2sh then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes))) ∧
    (inp.isP2sh = true → inp.scriptCodeBytes ≤ maxElementSize ∧ inp.scriptSigEcdsaChecks = 0))

def CoupledInputSpec.FamilyValid (sigPushOnly : Bool) (inp : CoupledInputSpec) : Prop :=
  inp.Valid sigPushOnly ∧
  inp.scriptSigEcdsaChecks ≤ (if sigPushOnly then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes))) ∧
  (inp.isTapscript = true →
    inp.ecdsaChecks = 0 ∧ inp.uncachedLegacySigHashes = 0 ∧ inp.uncachedWitV0SigHashes = 0 ∧
    inp.findAndDeleteSigs = 0 ∧
    inp.hashOps + inp.hash160Ops + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ inp.witBytes) ∧
  (inp.isWitnessV0 = true →
    inp.scriptSigEcdsaChecks = 0 ∧ inp.ecdsaChecks ≤ maxOpsPerScript ∧
    inp.uncachedLegacySigHashes = 0 ∧ inp.schnorrChecks = 0 ∧ inp.tapTweaks = 0 ∧
    inp.findAndDeleteSigs = 0 ∧
    inp.ecdsaChecks + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
      inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ maxOpsPerScript ∧
    inp.hashOps + inp.hash160Ops ≤ maxOpsPerScript + (if inp.isP2sh then 1 else 0) ∧
    inp.ripemd160Ops + inp.hash160Ops ≤ maxOpsPerScript + (if inp.isP2sh then 1 else 0)) ∧
  (inp.isTapscript = false → inp.isWitnessV0 = false →
    inp.uncachedWitV0SigHashes = 0 ∧ inp.schnorrChecks = 0 ∧ inp.tapTweaks = 0 ∧
    inp.witBytes = 0 ∧
    max inp.ecdsaChecks inp.findAndDeleteSigs + inp.hashOps + (inp.hash160Ops - (if inp.isP2sh then 1 else 0)) +
      inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤
      maxOpsPerScript + (if sigPushOnly || inp.isP2sh then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes))))

def CoupledInputSpec.StdPolicyValid (inp : CoupledInputSpec) : Prop :=
  inp.FamilyValid true ∧
  (inp.isTapscript = false → inp.isWitnessV0 = false →
    292 * inp.uncachedLegacySigHashes ≤ inp.weightWu ∧
    456 * inp.ecdsaChecks ≤ maxOpsPerScript * inp.weightWu) ∧
  (inp.isWitnessV0 = true →
    72 * inp.uncachedWitV0SigHashes ≤ inp.witBytes ∧
    437 * inp.ecdsaChecks ≤ maxOpsPerScript * inp.weightWu)

def CoupledInputSpec.sha256Cost (txBaseBytes : Nat) (inp : CoupledInputSpec) : Nat :=
  inp.uncachedLegacySigHashes *
    (txBaseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36) +
  inp.ecdsaChecks * 36 +
  inp.uncachedWitV0SigHashes *
    (188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes) +
  inp.schnorrChecks * 340 +
  (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) +
  (if inp.isTapscript then 193 + 4 * inp.witBytes else if inp.isWitnessV0 then inp.witBytes else 0) +
  inp.hashOps * 552 + inp.hash160Ops * 520

def CoupledInputSpec.sha256CallsCost (inp : CoupledInputSpec) : Nat :=
  inp.ecdsaChecks * 2 +
  inp.uncachedWitV0SigHashes * 2 +
  inp.schnorrChecks * 2 +
  (if inp.isTapscript then 131 else if inp.isWitnessV0 then 1 else 0) +
  inp.hashOps * 2 + inp.hash160Ops

def CoupledInputSpec.toCost (txBaseBytes : Nat) (inp : CoupledInputSpec) : Cost :=
  { steps := inp.steps
    sha256Bytes := inp.sha256Cost txBaseBytes
    sha256Calls := inp.sha256CallsCost
    ripemd160Bytes := inp.ripemd160Ops * maxElementSize + inp.hash160Ops * 32
    ripemd160Calls := inp.ripemd160Ops + inp.hash160Ops
    sha1Bytes := inp.sha1Ops * maxElementSize
    sha1Calls := inp.sha1Ops
    ecdsaChecks := inp.ecdsaChecks
    schnorrChecks := inp.schnorrChecks
    tapTweaks := inp.tapTweaks
    pubkeyParses := inp.ecdsaChecks + inp.schnorrChecks + 2 * inp.tapTweaks
    findAndDeleteBytes := inp.findAndDeleteSigs * inp.scriptCodeBytes
    stackCopyBytes := inp.stackCopyBytes
    curAllocBytes := 0
    peakAllocBytes := inp.peakAllocBytes }

structure CoupledTxSpec where
  baseBytes : Nat
  witBytes : Nat
  sigOpsCost : Nat
  inputs : List CoupledInputSpec

def CoupledTxSpec.weightWu (tx : CoupledTxSpec) : Nat :=
  4 * tx.baseBytes + tx.witBytes

def CoupledTxSpec.precomputeSha256 (tx : CoupledTxSpec) : Nat :=
  tx.baseBytes + 96 + tx.inputs.length * 10011

def CoupledTxSpec.precomputeSha256Calls (_tx : CoupledTxSpec) : Nat := 8

def CoupledTxSpec.cost (tx : CoupledTxSpec) : Cost :=
  let preCost : Cost := { sha256Bytes := tx.precomputeSha256, sha256Calls := tx.precomputeSha256Calls }
  tx.inputs.foldl (fun acc inp => Cost.add acc (inp.toCost tx.baseBytes)) preCost

def CoupledTxSpec.Valid (sigPushOnly : Bool) (tx : CoupledTxSpec) : Prop :=
  (∀ inp ∈ tx.inputs, inp.Valid sigPushOnly) ∧
  1 ≤ tx.inputs.length ∧
  sumNat (fun inp => inp.baseBytes) tx.inputs ≤ tx.baseBytes ∧
  sumNat (fun inp => inp.witBytes) tx.inputs ≤ tx.witBytes ∧
  sumNat (fun inp => inp.singleOutBytes) tx.inputs ≤ tx.baseBytes ∧
  4 * sumNat (fun inp => inp.scriptSigEcdsaChecks) tx.inputs +
    sumNat (fun inp => inp.uncachedWitV0SigHashes) tx.inputs ≤ tx.sigOpsCost

def CoupledTxSpec.FamilyValid (sigPushOnly : Bool) (tx : CoupledTxSpec) : Prop :=
  tx.Valid sigPushOnly ∧ ∀ inp ∈ tx.inputs, inp.FamilyValid sigPushOnly

def CoupledTxSpec.StdPolicyValid (tx : CoupledTxSpec) : Prop :=
  tx.FamilyValid true ∧ ∀ inp ∈ tx.inputs, inp.StdPolicyValid

structure CoupledBlockSpec where
  maxWu : Nat
  maxBase : Nat
  maxSigOpsCost : Nat
  txs : List CoupledTxSpec

def CoupledBlockSpec.cost (blk : CoupledBlockSpec) : Cost :=
  blk.txs.foldl (fun acc tx => Cost.add acc tx.cost) Cost.zero

def CoupledBlockSpec.Valid (sigPushOnly : Bool) (blk : CoupledBlockSpec) : Prop :=
  (∀ tx ∈ blk.txs, tx.Valid sigPushOnly) ∧
  sumNat (fun tx => tx.baseBytes) blk.txs ≤ blk.maxBase ∧
  sumNat (fun tx => tx.weightWu) blk.txs ≤ blk.maxWu ∧
  sumNat (fun tx => tx.sigOpsCost) blk.txs ≤ blk.maxSigOpsCost

def CoupledBlockSpec.FamilyValid (sigPushOnly : Bool) (blk : CoupledBlockSpec) : Prop :=
  blk.Valid sigPushOnly ∧ ∀ tx ∈ blk.txs, tx.FamilyValid sigPushOnly

def CoupledBlockSpec.StdPolicyValid (blk : CoupledBlockSpec) : Prop :=
  blk.FamilyValid true ∧ ∀ tx ∈ blk.txs, tx.StdPolicyValid

structure FamilyBudget where
  family : String
  cost : Cost
  deriving DecidableEq, Repr

structure BudgetParams where
  maxWu : Nat
  maxBase : Nat
  maxSigOpsCost : Nat
  sigPushOnly : Bool
  bip54TxCap : Option Nat := none
  stdPolicy : Bool := false
  deriving DecidableEq, Repr

end BlockBounds
