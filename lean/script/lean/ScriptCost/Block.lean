import Cost
import ScriptCost.Core
import ScriptCost.SummaryTypes
import BlockBounds.Types

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost BlockBounds

private theorem cost_le_add_right (a b : Cost) : Cost.le a (Cost.add a b) := by
  unfold Cost.le Cost.add; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
private theorem cost_le_foldl_add {α : Type} (f : α → Cost) (xs : List α) (init : Cost) :
    Cost.le init (xs.foldl (fun acc x => Cost.add acc (f x)) init) := by
  induction xs generalizing init with
  | nil => exact cost_le_refl init
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact cost_le_trans (cost_le_add_right init (f x)) (ih (Cost.add init (f x)))
private theorem cost_foldl_add_cur_zero {α : Type} (f : α → Cost) (xs : List α) (init : Cost)
    (hinit : init.curAllocBytes = 0) (hf : ∀ x ∈ xs, (f x).curAllocBytes = 0) :
    (xs.foldl (fun acc x => Cost.add acc (f x)) init).curAllocBytes = 0 := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (Cost.add init (f x))
      (by unfold Cost.add; dsimp only; rw [hinit, hf x (List.mem_cons_self ..)])
      (fun y hy => hf y (List.mem_cons_of_mem x hy))
private theorem cost_foldl_add_shift {α : Type} (f : α → Cost) (xs : List α) (init : Cost)
    (hinit : init.WellFormed) (hf : ∀ x ∈ xs, (f x).WellFormed) :
    xs.foldl (fun acc x => Cost.add acc (f x)) init =
      Cost.add init (xs.foldl (fun acc x => Cost.add acc (f x)) Cost.zero) := by
  induction xs generalizing init with
  | nil => exact (cost_add_zero_right init hinit).symm
  | cons x rest ih =>
    have hfx := hf x (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, (f y).WellFormed := fun y hy => hf y (List.mem_cons_of_mem x hy)
    simp only [List.foldl_cons, cost_add_zero_left]
    rw [ih (Cost.add init (f x)) (cost_add_wellFormed hfx) hrest, ih (f x) hfx hrest, cost_add_assoc]

def runShortCircuit {α : Type} (f : α → CostM (Except ScriptError Unit)) :
    List α → CostM (Except ScriptError Unit)
  | [] => pure (.ok ())
  | x :: rest => do
    match ← f x with
    | .error e => pure (.error e)
    | .ok () => runShortCircuit f rest

private theorem runShortCircuit_eq_zip_prefix_foldl {α β : Type}
    (f : α → CostM (Except ScriptError Unit)) (xs : List α) (ys : List β) (c : Cost)
    (hlen : xs.length ≤ ys.length) :
    ∃ (zs : List (α × β)) (rem : List β), ys = zs.map Prod.snd ++ rem ∧
      (∀ p ∈ zs, ∃ k : Nat, xs[k]? = some p.1 ∧ ys[k]? = some p.2) ∧
      (runShortCircuit f xs c).2 = zs.foldl (fun acc p => (f p.1 acc).2) c := by
  induction xs generalizing ys c with
  | nil => exact ⟨[], ys, rfl, fun _ h => (nomatch h), rfl⟩
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y restY =>
      unfold runShortCircuit; simp only [Bind.bind, Pure.pure]
      cases (f x c).1 with
      | error _ => exact ⟨[(x, y)], restY, rfl, fun p hp => by
          simp only [List.mem_singleton] at hp; subst hp; exact ⟨0, rfl, rfl⟩, rfl⟩
      | ok _ =>
        rcases ih restY (f x c).2 (by simpa using hlen) with ⟨zs, rem, hys, hmem, hfold⟩
        refine ⟨(x, y) :: zs, rem, by simp [hys], fun p hp => ?_, hfold⟩
        rcases List.mem_cons.mp hp with rfl | hrest
        · exact ⟨0, rfl, rfl⟩
        · rcases hmem p hrest with ⟨k, hx, hy⟩; exact ⟨k + 1, hx, hy⟩

theorem costDeltaLe_shortCircuit_zip {α β : Type}
    (f : α → CostM (Except ScriptError Unit)) (bound : β → Cost)
    (xs : List α) (ys : List β) (c : Cost) (hlen : xs.length ≤ ys.length)
    (hcur : ∀ y ∈ ys, (bound y).curAllocBytes = 0)
    (hstep : ∀ (k : Nat) (x : α) (y : β) (s : Cost),
      xs[k]? = some x → ys[k]? = some y → CostDeltaLe (bound y) s (f x s).2) :
    CostDeltaLe (ys.foldl (fun acc y => Cost.add acc (bound y)) Cost.zero) c
      (runShortCircuit f xs c).2 := by
  rcases runShortCircuit_eq_zip_prefix_foldl f xs ys c hlen with ⟨zs, rem, hys, hmem, hfold⟩
  have hpre := Cost.costDeltaLe_foldl (fun (p : α × β) s => (f p.1 s).2) (fun p => bound p.2) zs c
    (fun p hp => by rcases hmem p hp with ⟨_, _, hy⟩; exact hcur p.2 (List.mem_of_getElem? hy))
    (fun p hp s => by rcases hmem p hp with ⟨k, hx, hy⟩; exact hstep k p.1 p.2 s hx hy)
  rw [hfold]
  exact costDeltaLe_mono (by rw [hys, List.foldl_append, List.foldl_map]; exact cost_le_foldl_add bound rem _) hpre

theorem costDeltaLe_shortCircuit {α : Type}
    (f : α → CostM (Except ScriptError Unit)) (bound : α → Cost) (xs : List α) (c : Cost)
    (hcur : ∀ x ∈ xs, (bound x).curAllocBytes = 0)
    (hstep : ∀ x ∈ xs, ∀ s, CostDeltaLe (bound x) s (f x s).2) :
    CostDeltaLe (xs.foldl (fun acc x => Cost.add acc (bound x)) Cost.zero) c
      (runShortCircuit f xs c).2 :=
  costDeltaLe_shortCircuit_zip f bound xs xs c (Nat.le_refl _) hcur fun _ x y s hx hy => by
    rw [hx] at hy; injection hy with hxy; subst hxy; exact hstep x (List.mem_of_getElem? hx) s

private theorem precomputedTxData_init_valid_hashes (tx : Tx) (spent : List TxOut) (force : Bool) :
    ValidPrecomputedHashes (some (PrecomputedTxData.init tx spent force)) := by
  intro pre hpre; cases hpre; unfold PrecomputedTxData.init; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> (split <;> simp [sha256_length, zero32])

def txPrecomputeSha256Cap (tx : Tx) (spent : List TxOut) : Nat :=
  txBaseSize tx + 96 +
    if spent.length == tx.vin.length then (getSpentAmountsBytes spent).length + (getSpentScriptsBytes spent).length else 0
def txPrecomputeCostCap (tx : Tx) (spent : List TxOut) : Cost :=
  { sha256Bytes := txPrecomputeSha256Cap tx spent, sha256Calls := 8 }

theorem precomputeTxDataCost_delta_le (tx : Tx) (spent : List TxOut) (force : Bool) (c : Cost)
    (hv : validPrevoutHashes tx) :
    let res := precomputeTxDataCost tx spent force c
    res.1 = PrecomputedTxData.init tx spent force ∧
    ValidPrecomputedHashes (some res.1) ∧
    CostDeltaLe (txPrecomputeCostCap tx spent) c res.2 := by
  have hval := precomputeTxDataCost_val_eq tx spent force c
  have h143 := precompute_bip143_input_bytes_le tx hv
  refine ⟨hval, hval ▸ precomputedTxData_init_valid_hashes tx spent force, ?_⟩
  unfold precomputeTxDataCost CostDeltaLe Cost.le Cost.add txPrecomputeCostCap txPrecomputeSha256Cap
  simp only [Bind.bind, Pure.pure, tickSha256]
  cases hlen : (spent.length == tx.vin.length) <;>
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;>
    split <;> split <;> (try split) <;> dsimp only <;>
    exact ⟨rfl, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem spentPrecomputeBytes_le (spent : List TxOut)
    (hspk : ∀ so ∈ spent, so.scriptPubKey.length ≤ 10000) :
    (getSpentAmountsBytes spent).length + (getSpentScriptsBytes spent).length ≤ spent.length * 10011 := by
  unfold getSpentAmountsBytes getSpentScriptsBytes
  rw [foldl_append_length, foldl_append_length]; simp only [List.length_nil]
  induction spent with
  | nil => simp
  | cons so rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [foldl_add_shift (fun o : TxOut => (le64bytes o.nValue.toUInt64).length) rest _,
        foldl_add_shift (fun o : TxOut => (serBytes o.scriptPubKey).length) rest _]
    have hrec := ih (fun o ho => hspk o (List.mem_cons_of_mem so ho))
    have hso := hspk so (List.mem_cons_self ..)
    have hamt : (le64bytes so.nValue.toUInt64).length = 8 := by simp [le64bytes]
    have hcs : compactSizeLen so.scriptPubKey.length ≤ 3 := Nat.le_trans (compactSizeLen_mono hso) (by decide)
    have hscr : (serBytes so.scriptPubKey).length ≤ 10003 := by rw [serBytes_length]; omega
    omega

def indexedPairs {α : Type} (idx : Nat) : List α → List (Nat × α)
  | [] => []
  | x :: rest => (idx, x) :: indexedPairs (idx + 1) rest
private theorem indexedPairs_length {α : Type} (idx : Nat) (xs : List α) :
    (indexedPairs idx xs).length = xs.length := by
  induction xs generalizing idx with | nil => rfl | cons _ rest ih => simp [indexedPairs, ih]
private theorem indexedPairs_getElem? {α : Type} (idx : Nat) (xs : List α) (k : Nat) :
    (indexedPairs idx xs)[k]? = (xs[k]?).map (fun x => (idx + k, x)) := by
  induction xs generalizing idx k with
  | nil => simp [indexedPairs]
  | cons _ rest ih =>
    cases k with
    | zero => simp [indexedPairs]
    | succ k' =>
      simp only [indexedPairs, List.getElem?_cons_succ, ih (idx + 1) k']
      cases rest[k']? <;> simp [Nat.add_assoc, Nat.add_comm 1 k']

private theorem verifyTxInputsCost_eq_shortCircuit (tx : Tx) (spent : List TxOut)
    (pre : PrecomputedTxData) (flags : VerifyFlags) (idx : Nat) (pairs : List (TxIn × TxOut)) (c : Cost) :
    verifyTxInputsCost tx spent pre flags idx pairs c =
      runShortCircuit (fun p : Nat × (TxIn × TxOut) =>
        verifyScriptRealCost tx p.1 p.2.2.nValue (some pre) p.2.1.scriptSig p.2.2.scriptPubKey p.2.1.scriptWitness flags)
        (indexedPairs idx pairs) c := by
  induction pairs generalizing idx c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨ti, so⟩
    unfold verifyTxInputsCost indexedPairs runShortCircuit; simp only [Bind.bind, Pure.pure]
    cases (verifyScriptRealCost tx idx so.nValue (some pre) ti.scriptSig so.scriptPubKey ti.scriptWitness flags c).1 with
    | error _ => rfl | ok _ => exact ih (idx + 1) _

private theorem verifyBlockCost_eq_shortCircuit (txs : List (Tx × List TxOut))
    (flags : VerifyFlags) (c : Cost) :
    verifyBlockCost txs flags c =
      runShortCircuit (fun p : Tx × List TxOut => verifyTxCost p.1 p.2 flags) txs c := by
  induction txs generalizing c with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨tx, spent⟩
    unfold verifyBlockCost runShortCircuit; simp only [Bind.bind, Pure.pure]
    cases (verifyTxCost tx spent flags c).1 with | error _ => rfl | ok _ => exact ih _

abbrev InputCapFn : Type :=
  Tx → Nat → Option PrecomputedTxData → List (List UInt8) → VerifyFlags → Cost
abbrev InputCapCurZero (inputCap : InputCapFn) : Prop :=
  ∀ tx nIn txdata wit flags, (inputCap tx nIn txdata wit flags).curAllocBytes = 0
abbrev InputCostBound (inputCap : InputCapFn) : Prop :=
  ∀ tx nIn amt txdata ss spk wit flags c, validPrevoutHashes tx → ValidPrecomputedHashes txdata →
    CostDeltaLe (inputCap tx nIn txdata wit flags) c
      (verifyScriptRealCost tx nIn amt txdata ss spk wit flags c).2

def txInputsCostCap (inputCap : InputCapFn) (tx : Tx) (pre : PrecomputedTxData)
    (flags : VerifyFlags) (idx : Nat) (pairs : List (TxIn × TxOut)) : Cost :=
  (indexedPairs idx pairs).foldl
    (fun acc p => Cost.add acc (inputCap tx p.1 (some pre) p.2.1.scriptWitness flags)) Cost.zero
def txCostCap (inputCap : InputCapFn) (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) : Cost :=
  Cost.add (txPrecomputeCostCap tx spent)
    (txInputsCostCap inputCap tx (PrecomputedTxData.init tx spent false) flags 0 (tx.vin.zip spent))
def blockCostCap (inputCap : InputCapFn) (txs : List (Tx × List TxOut)) (flags : VerifyFlags) : Cost :=
  txs.foldl (fun acc p => Cost.add acc (txCostCap inputCap p.1 p.2 flags)) Cost.zero

section GenericBounds
variable (inputCap : InputCapFn) (hCapCur : InputCapCurZero inputCap) (hInput : InputCostBound inputCap)
include hCapCur

private theorem txCostCap_cur_zero (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) :
    (txCostCap inputCap tx spent flags).curAllocBytes = 0 := by
  have h1 : (txPrecomputeCostCap tx spent).curAllocBytes = 0 := rfl
  have h2 : (txInputsCostCap inputCap tx (PrecomputedTxData.init tx spent false) flags 0 (tx.vin.zip spent)).curAllocBytes = 0 :=
    cost_foldl_add_cur_zero _ _ Cost.zero rfl (fun p _ => hCapCur tx p.1 _ p.2.1.scriptWitness flags)
  unfold txCostCap Cost.add; dsimp only; omega

include hInput

theorem verifyTxInputsCost_delta_le (tx : Tx) (spent : List TxOut) (pre : PrecomputedTxData)
    (flags : VerifyFlags) (idx : Nat) (pairs : List (TxIn × TxOut)) (c : Cost)
    (hv : validPrevoutHashes tx) (hpre : ValidPrecomputedHashes (some pre)) :
    CostDeltaLe (txInputsCostCap inputCap tx pre flags idx pairs) c
      (verifyTxInputsCost tx spent pre flags idx pairs c).2 := by
  rw [verifyTxInputsCost_eq_shortCircuit]
  exact costDeltaLe_shortCircuit
    (fun p : Nat × (TxIn × TxOut) =>
      verifyScriptRealCost tx p.1 p.2.2.nValue (some pre) p.2.1.scriptSig p.2.2.scriptPubKey p.2.1.scriptWitness flags)
    (fun p : Nat × (TxIn × TxOut) => inputCap tx p.1 (some pre) p.2.1.scriptWitness flags)
    (indexedPairs idx pairs) c (fun p _ => hCapCur tx p.1 (some pre) p.2.1.scriptWitness flags)
    (fun p _ s => hInput tx p.1 p.2.2.nValue (some pre) p.2.1.scriptSig p.2.2.scriptPubKey p.2.1.scriptWitness flags s hv hpre)

theorem verifyTxCost_delta_le (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) (c : Cost)
    (hv : validPrevoutHashes tx) :
    CostDeltaLe (txCostCap inputCap tx spent flags) c (verifyTxCost tx spent flags c).2 := by
  unfold verifyTxCost txCostCap; simp only [Bind.bind]
  have ⟨hval, hvpre, hpreDelta⟩ := precomputeTxDataCost_delta_le tx spent false c hv
  have hvi := verifyTxInputsCost_delta_le inputCap hCapCur hInput tx spent
    (precomputeTxDataCost tx spent false c).1 flags 0 (tx.vin.zip spent)
    (precomputeTxDataCost tx spent false c).2 hv hvpre
  rw [← hval]; exact costDeltaLe_trans hpreDelta hvi rfl

theorem verifyBlockCost_delta_le (txs : List (Tx × List TxOut)) (flags : VerifyFlags) (c : Cost)
    (hv : ∀ p ∈ txs, validPrevoutHashes p.1) :
    CostDeltaLe (blockCostCap inputCap txs flags) c (verifyBlockCost txs flags c).2 := by
  have hsc := costDeltaLe_shortCircuit
    (fun p : Tx × List TxOut => verifyTxCost p.1 p.2 flags)
    (fun p : Tx × List TxOut => txCostCap inputCap p.1 p.2 flags) txs c
    (fun p _ => txCostCap_cur_zero inputCap hCapCur p.1 p.2 flags)
    (fun p hp s => verifyTxCost_delta_le inputCap hCapCur hInput p.1 p.2 flags s (hv p hp))
  rw [verifyBlockCost_eq_shortCircuit]; exact hsc

theorem verifyTxCost_phi_bound (w : CostWeights) (tx : Tx) (spent : List TxOut) (flags : VerifyFlags)
    (c : Cost) (hv : validPrevoutHashes tx) :
    Cost.evalPhi w (verifyTxCost tx spent flags c).2 ≤ Cost.evalPhi w (Cost.add c (txCostCap inputCap tx spent flags)) :=
  cost_evalPhi_mono w (verifyTxCost_delta_le inputCap hCapCur hInput tx spent flags c hv).2
theorem verifyBlockCost_phi_bound (w : CostWeights) (txs : List (Tx × List TxOut))
    (flags : VerifyFlags) (c : Cost) (hv : ∀ p ∈ txs, validPrevoutHashes p.1) :
    Cost.evalPhi w (verifyBlockCost txs flags c).2 ≤ Cost.evalPhi w (Cost.add c (blockCostCap inputCap txs flags)) :=
  cost_evalPhi_mono w (verifyBlockCost_delta_le inputCap hCapCur hInput txs flags c hv).2
end GenericBounds

def CoupledInputBound (tx : Tx) (pre : PrecomputedTxData) (flags : VerifyFlags) (baseBytes : Nat)
    (nIn : Nat) (ti : TxIn) (so : TxOut) (inp : CoupledInputSpec) : Prop :=
  ∀ c, CostDeltaLe (inp.toCost baseBytes) c
    (verifyScriptRealCost tx nIn so.nValue (some pre) ti.scriptSig so.scriptPubKey ti.scriptWitness flags c).2

def CoupledTxMatches (tx : Tx) (spent : List TxOut) (flags : VerifyFlags) (spec : CoupledTxSpec) : Prop :=
  validPrevoutHashes tx ∧ txBaseSize tx ≤ spec.baseBytes ∧
  (tx.vin.zip spent).length ≤ spec.inputs.length ∧
  (spent.length = tx.vin.length → ∀ so ∈ spent, so.scriptPubKey.length ≤ 10000) ∧
  ∀ (k : Nat) (ti : TxIn) (so : TxOut) (inp : CoupledInputSpec),
    (tx.vin.zip spent)[k]? = some (ti, so) → spec.inputs[k]? = some inp →
    CoupledInputBound tx (PrecomputedTxData.init tx spent false) flags spec.baseBytes k ti so inp

private theorem txPrecomputeCostCap_le_coupled (tx : Tx) (spent : List TxOut) (spec : CoupledTxSpec)
    (hbase : txBaseSize tx ≤ spec.baseBytes) (hlen : (tx.vin.zip spent).length ≤ spec.inputs.length)
    (hspk : spent.length = tx.vin.length → ∀ so ∈ spent, so.scriptPubKey.length ≤ 10000) :
    Cost.le (txPrecomputeCostCap tx spent)
      { sha256Bytes := spec.precomputeSha256, sha256Calls := spec.precomputeSha256Calls } := by
  have hsha : txPrecomputeSha256Cap tx spent ≤ spec.precomputeSha256 := by
    unfold txPrecomputeSha256Cap CoupledTxSpec.precomputeSha256
    cases heq : (spent.length == tx.vin.length)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hspLe : spent.length ≤ spec.inputs.length := by
        have := beq_iff_eq.mp heq; rw [List.length_zip] at hlen; omega
      have := spentPrecomputeBytes_le spent (hspk (beq_iff_eq.mp heq))
      have := Nat.mul_le_mul_right 10011 hspLe; omega
  unfold Cost.le txPrecomputeCostCap CoupledTxSpec.precomputeSha256Calls; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem coupledTxSpec_cost_eq (spec : CoupledTxSpec) :
    spec.cost = Cost.add { sha256Bytes := spec.precomputeSha256, sha256Calls := spec.precomputeSha256Calls }
      (spec.inputs.foldl (fun acc inp => Cost.add acc (inp.toCost spec.baseBytes)) Cost.zero) :=
  cost_foldl_add_shift _ spec.inputs _ (Nat.zero_le _) (fun _ _ => Nat.zero_le _)
private theorem coupledTxSpec_cost_cur_zero (spec : CoupledTxSpec) : spec.cost.curAllocBytes = 0 :=
  cost_foldl_add_cur_zero _ spec.inputs _ rfl (fun _ _ => rfl)

theorem verifyTxInputsCost_to_coupledTxSpec (tx : Tx) (spent : List TxOut) (pre : PrecomputedTxData)
    (flags : VerifyFlags) (baseBytes idx : Nat) (pairs : List (TxIn × TxOut))
    (inps : List CoupledInputSpec) (c : Cost) (hlen : pairs.length ≤ inps.length)
    (hInput : ∀ (k : Nat) (ti : TxIn) (so : TxOut) (inp : CoupledInputSpec),
      pairs[k]? = some (ti, so) → inps[k]? = some inp →
      CoupledInputBound tx pre flags baseBytes (idx + k) ti so inp) :
    CostDeltaLe (inps.foldl (fun acc inp => Cost.add acc (inp.toCost baseBytes)) Cost.zero)
      c (verifyTxInputsCost tx spent pre flags idx pairs c).2 := by
  rw [verifyTxInputsCost_eq_shortCircuit]
  exact costDeltaLe_shortCircuit_zip
    (fun p : Nat × (TxIn × TxOut) =>
      verifyScriptRealCost tx p.1 p.2.2.nValue (some pre) p.2.1.scriptSig p.2.2.scriptPubKey p.2.1.scriptWitness flags)
    (fun inp : CoupledInputSpec => inp.toCost baseBytes)
    (indexedPairs idx pairs) inps c (by rw [indexedPairs_length]; exact hlen) (fun _ _ => rfl)
    fun k p inp s hp hi => by
      rw [indexedPairs_getElem?] at hp
      cases hpk : pairs[k]? with
      | none => rw [hpk] at hp; cases hp
      | some q =>
        rcases q with ⟨ti, so⟩; rw [hpk] at hp; injection hp with hp'; subst hp'
        exact hInput k ti so inp hpk hi s

theorem verifyTxCost_to_coupledTxSpec (tx : Tx) (spent : List TxOut) (flags : VerifyFlags)
    (spec : CoupledTxSpec) (c : Cost) (hMatch : CoupledTxMatches tx spent flags spec) :
    CostDeltaLe spec.cost c (verifyTxCost tx spent flags c).2 := by
  rcases hMatch with ⟨hv, hbase, hlen, hspk, hInput⟩
  unfold verifyTxCost; simp only [Bind.bind]
  have ⟨hval, _, hpreDelta⟩ := precomputeTxDataCost_delta_le tx spent false c hv
  have hpreDelta' := costDeltaLe_mono (txPrecomputeCostCap_le_coupled tx spent spec hbase hlen hspk) hpreDelta
  have hvi := verifyTxInputsCost_to_coupledTxSpec tx spent
    (precomputeTxDataCost tx spent false c).1 flags spec.baseBytes 0 (tx.vin.zip spent) spec.inputs
    (precomputeTxDataCost tx spent false c).2 hlen fun k ti so inp hp hi => by
      rw [hval, Nat.zero_add]; exact hInput k ti so inp hp hi
  have hcomb := costDeltaLe_trans hpreDelta' hvi rfl
  rwa [← coupledTxSpec_cost_eq spec] at hcomb

theorem verifyBlockCost_to_coupledBlockSpec (txs : List (Tx × List TxOut)) (flags : VerifyFlags)
    (blk : CoupledBlockSpec) (c : Cost) (hlen : txs.length ≤ blk.txs.length)
    (hMatch : ∀ (k : Nat) (tx : Tx) (spent : List TxOut) (spec : CoupledTxSpec),
      txs[k]? = some (tx, spent) → blk.txs[k]? = some spec → CoupledTxMatches tx spent flags spec) :
    CostDeltaLe blk.cost c (verifyBlockCost txs flags c).2 := by
  have hsc := costDeltaLe_shortCircuit_zip
    (fun p : Tx × List TxOut => verifyTxCost p.1 p.2 flags) CoupledTxSpec.cost
    txs blk.txs c hlen (fun spec _ => coupledTxSpec_cost_cur_zero spec)
    (fun k p spec s ht hs => verifyTxCost_to_coupledTxSpec p.1 p.2 flags spec s (hMatch k p.1 p.2 spec ht hs))
  rw [verifyBlockCost_eq_shortCircuit]; exact hsc

theorem verifyTxCost_to_coupledTxSpec_le (tx : Tx) (spent : List TxOut) (flags : VerifyFlags)
    (spec : CoupledTxSpec) (hMatch : CoupledTxMatches tx spent flags spec) :
    Cost.le (verifyTxCost tx spent flags Cost.zero).2 spec.cost :=
  cost_add_zero_left spec.cost ▸ (verifyTxCost_to_coupledTxSpec tx spent flags spec Cost.zero hMatch).2

theorem verifyBlockCost_to_coupledBlockSpec_le (txs : List (Tx × List TxOut)) (flags : VerifyFlags)
    (blk : CoupledBlockSpec) (hlen : txs.length ≤ blk.txs.length)
    (hMatch : ∀ (k : Nat) (tx : Tx) (spent : List TxOut) (spec : CoupledTxSpec),
      txs[k]? = some (tx, spent) → blk.txs[k]? = some spec → CoupledTxMatches tx spent flags spec) :
    Cost.le (verifyBlockCost txs flags Cost.zero).2 blk.cost :=
  cost_add_zero_left blk.cost ▸ (verifyBlockCost_to_coupledBlockSpec txs flags blk Cost.zero hlen hMatch).2

private def budgetPeakCap (witnessBytes : Nat) : Nat :=
  let s := 25 * witnessBytes
  max 1090176 (max (1003 * 544 + s) (2 * s + max 1632 (25 + witnessBytes)))
private def budgetShaPerIn (baseBytes witnessBytes spentBytes : Nat) (sigPushOnly : Bool) : Nat :=
  let ecdsaCap := if sigPushOnly then 201 else 402
  let witSha := max (witnessBytes + 201 * max 552 (baseBytes + 96 + 188 + compactSizeLen 10000 + 10000))
    (16595 + witnessBytes * 554 + (witnessBytes / 50 + 1) * (176 + max 132 (40 + spentBytes) + (baseBytes + 32)))
  ecdsaCap * max 552 (baseBytes + compactSizeLen 10000 + 10000 + 36) +
    201 * max 552 (baseBytes + compactSizeLen 520 + 520 + 36) + witSha
def budgetTxCap (nInputs baseBytes witnessBytes spentBytes : Nat) (sigPushOnly : Bool) : Cost :=
  let ecdsaPerIn := if sigPushOnly then 201 else 402
  let shaCallsPerIn := (if sigPushOnly then 402 else 804) + 402 + max 1609 (131 + 2 * witnessBytes)
  let schnorrTot := witnessBytes / 50 + nInputs
  { steps := nInputs * (20520 * 1561) + witnessBytes + (nInputs * 10000 + witnessBytes) * 1561
    sha256Bytes := baseBytes + 96 + 8 * nInputs + spentBytes + 9 * nInputs +
      nInputs * budgetShaPerIn baseBytes witnessBytes spentBytes sigPushOnly
    sha256Calls := 8 + nInputs * shaCallsPerIn
    ripemd160Bytes := nInputs * (603 * 520 + 201 * 520) + witnessBytes * 520
    ripemd160Calls := nInputs * (603 + 201) + witnessBytes
    sha1Bytes := nInputs * (603 * 520 + 201 * 520) + witnessBytes * 520
    sha1Calls := nInputs * (603 + 201) + witnessBytes
    ecdsaChecks := nInputs * ecdsaPerIn, schnorrChecks := schnorrTot, tapTweaks := nInputs
    pubkeyParses := nInputs * ecdsaPerIn + schnorrTot + 2 * nInputs
    findAndDeleteBytes := nInputs * (ecdsaPerIn * 10000), peakAllocBytes := budgetPeakCap witnessBytes }

def budgetUnserializeCap (wireBytes : Nat) : Cost :=
  { curAllocBytes := 6 * wireBytes, peakAllocBytes := 25 * wireBytes }
theorem budgetTxCap_sigPushOnly_le (nInputs baseBytes witnessBytes spentBytes : Nat) :
    Cost.le (budgetTxCap nInputs baseBytes witnessBytes spentBytes true)
      (budgetTxCap nInputs baseBytes witnessBytes spentBytes false) := by
  unfold Cost.le budgetTxCap budgetShaPerIn
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨Nat.le_refl _, ?_, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    ?_, Nat.le_refl _, Nat.le_refl _, ?_, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    apply Nat.add_le_add_right
    exact Nat.mul_le_mul_right _ (by omega)
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega
  · exact Nat.mul_le_mul_left _ (by omega)
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _) _
  · exact Nat.mul_le_mul_left _ (by omega)
theorem budgetUnserializeCap_wellFormed (wireBytes : Nat) :
    (budgetUnserializeCap wireBytes).WellFormed := by
  unfold Cost.WellFormed budgetUnserializeCap; dsimp only; omega

end ScriptCost
