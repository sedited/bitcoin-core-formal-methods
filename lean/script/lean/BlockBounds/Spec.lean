import Cost
import ScriptCost.Core
import ScriptCost.SummaryTypes
import BlockBounds.Types

namespace BlockBounds

open Bytes SigHash Verify Cost ScriptCost

theorem sumNat_mem_le {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) :
    f x ≤ sumNat f xs := by
  induction xs with
  | nil => cases h
  | cons y rest ih =>
    rw [sumNat_cons]
    rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := ih hr; omega

theorem sumNat_mul_le_mul_sumNat {α : Type} (f g : α → Nat) (xs : List α) :
    sumNat (fun x => f x * g x) xs ≤ sumNat f xs * sumNat g xs :=
  calc sumNat (fun x => f x * g x) xs
      ≤ sumNat (fun x => f x * sumNat g xs) xs :=
        sumNat_mono _ _ xs (fun x hx => Nat.mul_le_mul_left (f x) (sumNat_mem_le g hx))
    _ = sumNat f xs * sumNat g xs := sumNat_mul_right f (sumNat g xs) xs

theorem nat_le_div_of_mul_le {a b k : Nat} (hk : 0 < k) (h : k * a ≤ b) : a ≤ b / k :=
  (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact h)

theorem compactSizeLen_le_3_of_le_10000 {n : Nat} (h : n ≤ maxScriptSize) :
    compactSizeLen n ≤ 3 := by
  unfold compactSizeLen maxScriptSize at *; split; · omega
  · split <;> omega

theorem txInBaseSize_ge_41 (ti : TxIn) : minInputBaseBytes ≤ txInBaseSize ti := by
  unfold txInBaseSize minInputBaseBytes; have := compactSizeLen_pos ti.scriptSig.length; omega

theorem vinBaseSize_ge_41_mul_length (vin : List TxIn) :
    minInputBaseBytes * vin.length ≤ vinBaseSize vin := by
  unfold vinBaseSize
  induction vin with
  | nil => simp
  | cons ti rest ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.zero_add]
    rw [foldl_add_shift txInBaseSize rest (txInBaseSize ti), Nat.mul_add, Nat.mul_one]
    have := txInBaseSize_ge_41 ti; omega

theorem txBaseSize_ge_41_mul_vin_length (tx : Tx) :
    minInputBaseBytes * tx.vin.length ≤ txBaseSize tx := by
  have := vinBaseSize_ge_41_mul_length tx.vin; unfold txBaseSize; omega

theorem vin_length_le_div_41 (tx : Tx) (maxBase : Nat) (h : txBaseSize tx ≤ maxBase) :
    tx.vin.length ≤ maxBase / minInputBaseBytes :=
  nat_le_div_of_mul_le (by decide : 0 < minInputBaseBytes)
    (Nat.le_trans (txBaseSize_ge_41_mul_vin_length tx) h)

theorem singleOut_sum_le_voutPayloadSize (vout : List TxOut) (n : Nat) :
    (List.range n).foldl
      (fun acc i => acc + match vout[i]? with | some o => txOutSize o | none => 0) 0 ≤
      voutPayloadSize vout := by
  have hbase : ∀ k, k ≤ vout.length →
      (List.range k).foldl
        (fun acc i => acc + match vout[i]? with | some o => txOutSize o | none => 0) 0 ≤
        voutPayloadSize vout := fun k hk =>
    foldl_range_le_list_foldl vout _ txOutSize k hk (fun i _ => by cases vout[i]? <;> exact Nat.le_refl _)
  by_cases hle : n ≤ vout.length
  · exact hbase n hle
  · have hsplit : ∀ k, vout.length ≤ k →
        (List.range k).foldl
          (fun acc i => acc + match vout[i]? with | some o => txOutSize o | none => 0) 0 =
        (List.range vout.length).foldl
          (fun acc i => acc + match vout[i]? with | some o => txOutSize o | none => 0) 0 := by
      intro k hk; induction k with
      | zero => exact congrArg (List.foldl _ 0 ∘ List.range) (by omega)
      | succ m ih =>
        by_cases hm : vout.length ≤ m
        · rw [foldl_range_add, List.getElem?_eq_none (by omega), Nat.add_zero]; exact ih hm
        · exact congrArg (List.foldl _ 0 ∘ List.range) (by omega)
    rw [hsplit n (by omega)]; exact hbase vout.length (Nat.le_refl _)

theorem singleOut_sum_le_txBaseSize (tx : Tx) :
    (List.range tx.vin.length).foldl
      (fun acc i => acc + match tx.vout[i]? with | some o => txOutSize o | none => 0) 0 ≤
      txBaseSize tx := by
  have := singleOut_sum_le_voutPayloadSize tx.vout tx.vin.length; unfold txBaseSize; omega

theorem taproot_spent_txOutSize_eq_43 (so : TxOut) (h : so.scriptPubKey.length = 34) :
    txOutSize so = 43 := by
  unfold txOutSize; rw [h]; simp [compactSizeLen]

theorem verifyScriptPeakCapBound_mono {w1 w2 : Nat} (h : w1 ≤ w2) :
    verifyScriptPeakCapBound w1 ≤ verifyScriptPeakCapBound w2 := by
  unfold verifyScriptPeakCapBound; omega

theorem verifyScriptPeakCap_le_bound (witness : List (List UInt8)) (w : Nat)
    (hwlen : witness.length ≤ w) (hsb : stackBytes witness ≤ 25 * w) :
    verifyScriptPeakCap witness ≤ verifyScriptPeakCapBound w := by
  unfold verifyScriptPeakCap witnessProgramPeakCap verifyScriptPeakCapBound; omega

def singleInputStackWitPeakBound (witBytes scriptBytes : Nat) : Nat :=
  singleInputStackCapBytes + witBytes + scriptBytes

theorem singleInputPeakCapBound_mono {w1 w2 : Nat} (h : w1 ≤ w2) :
    singleInputPeakCapBound w1 ≤ singleInputPeakCapBound w2 := by
  unfold singleInputPeakCapBound; omega

theorem singleInputPeakCapBound_le_blockPeakCapBound {w maxWu : Nat} (h : w ≤ maxWu) :
    singleInputPeakCapBound w ≤ blockPeakCapBound maxWu := by
  unfold singleInputPeakCapBound blockPeakCapBound maxCheckQueueWorkers; omega

theorem singleInputStackWitPeakBound_le_singleInputPeakCapBound (witBytes scriptBytes : Nat) :
    singleInputStackWitPeakBound witBytes scriptBytes ≤
      singleInputPeakCapBound (witBytes + scriptBytes) := by
  unfold singleInputStackWitPeakBound singleInputStackCapBytes singleInputPeakCapBound; omega

theorem stackBytes_eq_len_add_totalBytes (s : List (List UInt8)) :
    stackBytes s = 24 * s.length + witnessTotalBytes s := by
  have h : ∀ (l : List (List UInt8)) (a b : Nat),
      l.foldl (fun acc x => acc + 24 + x.length) (a + b) =
        a + 24 * l.length + l.foldl (fun acc x => acc + x.length) b := by
    intro l; induction l with
    | nil => intro a b; simp
    | cons x xs ih =>
      intro a b; simp only [List.foldl_cons, List.length_cons]
      have hrew : a + b + 24 + x.length = (a + 24) + (b + x.length) := by omega
      rw [hrew, ih (a + 24) (b + x.length)]; omega
  simpa [stackBytes, witnessTotalBytes] using h s 0 0

theorem verifyScriptPeakCap_le_singleInputBound (witness : List (List UInt8)) (w : Nat)
    (hwlen : witness.length ≤ maxStackSize) (htb : witnessTotalBytes witness ≤ w) :
    verifyScriptPeakCap witness ≤ singleInputPeakCapBound w := by
  have hsb := stackBytes_eq_len_add_totalBytes witness
  unfold maxStackSize at hwlen
  unfold verifyScriptPeakCap witnessProgramPeakCap singleInputPeakCapBound; omega

theorem coupledInput_nonPushOpBound_mul_164_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) :
    164 * inp.nonPushOpBound sigPushOnly ≤ 202 * inp.weightWu := by
  have h41 := hv.1; unfold minInputBaseBytes at h41
  unfold CoupledInputSpec.nonPushOpBound minInputBaseBytes maxOpsPerScript CoupledInputSpec.weightWu
  cases inp.isTapscript <;> cases inp.isP2sh <;> cases sigPushOnly <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem coupledInput_baseStepBound_nonTap_mul_164_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) (hts : inp.isTapscript = false) :
    164 * inp.baseStepBound sigPushOnly ≤ 20247 * inp.weightWu := by
  have h41 := hv.1; unfold minInputBaseBytes at h41
  unfold CoupledInputSpec.baseStepBound CoupledInputSpec.nonPushOpBound
    minInputBaseBytes maxOpsPerScript maxScriptSize CoupledInputSpec.weightWu
  rw [hts]; cases inp.isP2sh <;> cases sigPushOnly <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem coupledInput_baseStepBound_tap_mul_164_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) (hts : inp.isTapscript = true) :
    164 * inp.baseStepBound sigPushOnly ≤ 363 * inp.weightWu := by
  have h41 := hv.1; unfold minInputBaseBytes at h41
  unfold CoupledInputSpec.baseStepBound CoupledInputSpec.weightWu
  rw [hts]; simp only [↓reduceIte]; omega

theorem coupledInput_steps_mul_164_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) : 164 * inp.steps ≤ 20247 * inp.weightWu := by
  have hst := hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  cases hts : inp.isTapscript with
  | false => have := coupledInput_baseStepBound_nonTap_mul_164_le sigPushOnly inp hv hts; omega
  | true => have := coupledInput_baseStepBound_tap_mul_164_le sigPushOnly inp hv hts; omega

theorem coupledInput_stackCopyBytes_mul_164_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) : 164 * inp.stackCopyBytes ≤ 325202 * inp.weightWu := by
  rcases hv with ⟨h41, _, _, _, _, _, _, _, _, _, _, _, hscOps, _, hscBytes, _, _, _, _⟩
  unfold minInputBaseBytes at h41
  unfold CoupledInputSpec.stackCopyCap maxStackCopyPerOp maxScriptSize minInputBaseBytes at hscBytes
  unfold CoupledInputSpec.nonPushOpBound minInputBaseBytes maxOpsPerScript at hscOps
  unfold CoupledInputSpec.weightWu
  have hmul : inp.stackCopyOps * 1560 ≤
      (if inp.isTapscript then inp.witBytes
       else 201 + (if inp.isP2sh then 1 else 0) + (if sigPushOnly then 0 else min 201 (4 * (inp.baseBytes - 41)))) * 1560 :=
    Nat.mul_le_mul_right 1560 hscOps
  cases hts : inp.isTapscript <;> cases hp2 : inp.isP2sh <;> cases sigPushOnly <;>
    simp only [hts, hp2, ↓reduceIte, Bool.false_eq_true] at hscBytes hmul <;> omega

theorem coupledInput_hashOps_sha256_le_weight (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) : inp.hashOps * 552 + inp.hash160Ops * 520 ≤ 681 * inp.weightWu := by
  have := coupledInput_nonPushOpBound_mul_164_le sigPushOnly inp hv
  have := hv.2.2.2.2.2.2.2.2.2.1; omega

theorem coupledInput_ripemd160_le_weight (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) : inp.ripemd160Ops * maxElementSize + inp.hash160Ops * 32 ≤ 641 * inp.weightWu := by
  have := coupledInput_nonPushOpBound_mul_164_le sigPushOnly inp hv
  have := hv.2.2.2.2.2.2.2.2.2.2.1; unfold maxElementSize; omega

theorem coupledInput_sha1_le_weight (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) : inp.sha1Ops * maxElementSize ≤ 641 * inp.weightWu := by
  have := coupledInput_nonPushOpBound_mul_164_le sigPushOnly inp hv
  have := hv.2.2.2.2.2.2.2.2.2.2.2.1; unfold maxElementSize; omega

theorem coupledInput_findAndDelete_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) :
    inp.findAndDeleteSigs * inp.scriptCodeBytes ≤
      (maxOpsPerScript + inp.scriptSigEcdsaChecks) * maxScriptSize := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfd, hsc, _, _⟩
  exact Nat.mul_le_mul hfd hsc

theorem coupledInput_sha256Calls_le (inp : CoupledInputSpec) :
    inp.sha256CallsCost ≤
      inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 +
      inp.schnorrChecks * 2 + 131 + (inp.hashOps + inp.hash160Ops) * 2 := by
  unfold CoupledInputSpec.sha256CallsCost
  cases inp.isTapscript <;> cases inp.isWitnessV0 <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem coupledInput_sha256_le (txBaseBytes : Nat) (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.Valid sigPushOnly) :
    inp.sha256Cost txBaseBytes ≤
      inp.uncachedLegacySigHashes * txBaseBytes + inp.uncachedLegacySigHashes * 10039 +
      inp.ecdsaChecks * 36 + inp.uncachedWitV0SigHashes * 10223 +
      maxOpsPerScript * inp.singleOutBytes + 340 * inp.schnorrChecks +
      inp.singleOutBytes + (193 + 4 * inp.witBytes) + 681 * inp.weightWu := by
  have hho := coupledInput_hashOps_sha256_le_weight sigPushOnly inp hv
  rcases hv with ⟨_, _, _, _, _, hw0max, _, _, _, _, _, _, _, _, _, _, hsc, _, _⟩
  have hcs := compactSizeLen_le_3_of_le_10000 hsc
  have hleg : inp.uncachedLegacySigHashes *
      (txBaseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36) ≤
      inp.uncachedLegacySigHashes * txBaseBytes + inp.uncachedLegacySigHashes * 10039 := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by unfold maxScriptSize at hsc; omega)
  have hw0_le : inp.uncachedWitV0SigHashes ≤ maxOpsPerScript := by
    cases hw0 : inp.isWitnessV0 <;> simp only [hw0, ↓reduceIte, Bool.false_eq_true] at hw0max <;> omega
  have hw0_2 : inp.uncachedWitV0SigHashes *
      (188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes) ≤
      inp.uncachedWitV0SigHashes * 10223 + maxOpsPerScript * inp.singleOutBytes :=
    calc _ ≤ inp.uncachedWitV0SigHashes * (10223 + inp.singleOutBytes) :=
            Nat.mul_le_mul_left _ (by unfold maxScriptSize at hsc; omega)
      _ = inp.uncachedWitV0SigHashes * 10223 + inp.uncachedWitV0SigHashes * inp.singleOutBytes :=
            Nat.mul_add _ _ _
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hw0_le) _
  have htap_out : (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) ≤ inp.singleOutBytes := by
    split <;> omega
  have hwit_setup : (if inp.isTapscript then 193 + 4 * inp.witBytes
      else if inp.isWitnessV0 then inp.witBytes else 0) ≤ 193 + 4 * inp.witBytes := by
    cases inp.isTapscript <;> cases inp.isWitnessV0 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  unfold CoupledInputSpec.sha256Cost; omega

theorem coupledInput_ecdsa_mul_164_le (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (hv : inp.FamilyValid sigPushOnly) :
    164 * inp.ecdsaChecks ≤ maxOpsPerScript * inp.weightWu ∧
    164 * inp.findAndDeleteSigs ≤ maxOpsPerScript * inp.weightWu := by
  rcases hv with ⟨hval, hss, _, _, _⟩
  rcases hval with ⟨h41, _, _, hec, _, _, _, _, _, _, _, _, _, _, _, hfd, _, _, _⟩
  unfold minInputBaseBytes maxOpsPerScript CoupledInputSpec.weightWu at *
  cases sigPushOnly <;> simp only [↓reduceIte, Bool.false_eq_true] at hss <;> omega

private theorem foldl_cost_add_linear {α : Type} (f : α → Cost) (g : Cost → Nat)
    (hadd : ∀ a b, g (Cost.add a b) = g a + g b) (xs : List α) (init : Cost) :
    g (xs.foldl (fun acc x => Cost.add acc (f x)) init) =
      g init + sumNat (fun x => g (f x)) xs := by
  induction xs generalizing init with
  | nil => simp [sumNat_nil]
  | cons x rest ih => simp only [List.foldl_cons, sumNat_cons, ih, hadd]; omega

private theorem foldl_cost_add_alloc {α : Type} (f : α → Cost) (xs : List α) (init : Cost)
    (hcur : init.curAllocBytes = 0) (hfcur : ∀ x ∈ xs, (f x).curAllocBytes = 0) :
    let res := xs.foldl (fun acc x => Cost.add acc (f x)) init
    res.curAllocBytes = 0 ∧
    res.peakAllocBytes = max init.peakAllocBytes (maxNat (fun x => (f x).peakAllocBytes) xs) := by
  induction xs generalizing init with
  | nil => simp [maxNat_nil, hcur]
  | cons x rest ih =>
    simp only [List.foldl_cons, maxNat_cons]
    have hxcur := hfcur x (List.mem_cons_self ..)
    have hcur1 : (Cost.add init (f x)).curAllocBytes = 0 := by unfold Cost.add; dsimp only; omega
    have hrec := ih (Cost.add init (f x)) hcur1 (fun y hy => hfcur y (List.mem_cons_of_mem x hy))
    refine ⟨hrec.1, ?_⟩; rw [hrec.2]; dsimp only [Cost.add]; rw [hcur, Nat.zero_add]; omega

theorem foldl_cost_add_fields {α : Type} (f : α → Cost) (xs : List α) (init : Cost)
    (hcur : init.curAllocBytes = 0) (hfcur : ∀ x ∈ xs, (f x).curAllocBytes = 0) :
    let res := xs.foldl (fun acc x => Cost.add acc (f x)) init
    res.steps = init.steps + sumNat (fun x => (f x).steps) xs ∧
    res.sha256Bytes = init.sha256Bytes + sumNat (fun x => (f x).sha256Bytes) xs ∧
    res.sha256Calls = init.sha256Calls + sumNat (fun x => (f x).sha256Calls) xs ∧
    res.ripemd160Bytes = init.ripemd160Bytes + sumNat (fun x => (f x).ripemd160Bytes) xs ∧
    res.ripemd160Calls = init.ripemd160Calls + sumNat (fun x => (f x).ripemd160Calls) xs ∧
    res.sha1Bytes = init.sha1Bytes + sumNat (fun x => (f x).sha1Bytes) xs ∧
    res.sha1Calls = init.sha1Calls + sumNat (fun x => (f x).sha1Calls) xs ∧
    res.ecdsaChecks = init.ecdsaChecks + sumNat (fun x => (f x).ecdsaChecks) xs ∧
    res.schnorrChecks = init.schnorrChecks + sumNat (fun x => (f x).schnorrChecks) xs ∧
    res.tapTweaks = init.tapTweaks + sumNat (fun x => (f x).tapTweaks) xs ∧
    res.pubkeyParses = init.pubkeyParses + sumNat (fun x => (f x).pubkeyParses) xs ∧
    res.findAndDeleteBytes = init.findAndDeleteBytes + sumNat (fun x => (f x).findAndDeleteBytes) xs ∧
    res.stackCopyBytes = init.stackCopyBytes + sumNat (fun x => (f x).stackCopyBytes) xs ∧
    res.curAllocBytes = 0 ∧
    res.peakAllocBytes = max init.peakAllocBytes (maxNat (fun x => (f x).peakAllocBytes) xs) :=
  have ha := foldl_cost_add_alloc f xs init hcur hfcur
  ⟨foldl_cost_add_linear f Cost.steps (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.sha256Bytes (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.sha256Calls (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.ripemd160Bytes (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.ripemd160Calls (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.sha1Bytes (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.sha1Calls (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.ecdsaChecks (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.schnorrChecks (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.tapTweaks (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.pubkeyParses (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.findAndDeleteBytes (fun _ _ => rfl) xs init,
   foldl_cost_add_linear f Cost.stackCopyBytes (fun _ _ => rfl) xs init, ha.1, ha.2⟩

theorem coupledTx_cost_fields (tx : CoupledTxSpec) :
    tx.cost.steps = sumNat (fun inp => inp.steps) tx.inputs ∧
    tx.cost.sha256Bytes = tx.precomputeSha256 + sumNat (fun inp => inp.sha256Cost tx.baseBytes) tx.inputs ∧
    tx.cost.sha256Calls = tx.precomputeSha256Calls + sumNat (fun inp => inp.sha256CallsCost) tx.inputs ∧
    tx.cost.ripemd160Bytes = sumNat (fun inp => inp.ripemd160Ops * maxElementSize + inp.hash160Ops * 32) tx.inputs ∧
    tx.cost.ripemd160Calls = sumNat (fun inp => inp.ripemd160Ops + inp.hash160Ops) tx.inputs ∧
    tx.cost.sha1Bytes = sumNat (fun inp => inp.sha1Ops * maxElementSize) tx.inputs ∧
    tx.cost.sha1Calls = sumNat (fun inp => inp.sha1Ops) tx.inputs ∧
    tx.cost.ecdsaChecks = sumNat (fun inp => inp.ecdsaChecks) tx.inputs ∧
    tx.cost.schnorrChecks = sumNat (fun inp => inp.schnorrChecks) tx.inputs ∧
    tx.cost.tapTweaks = sumNat (fun inp => inp.tapTweaks) tx.inputs ∧
    tx.cost.pubkeyParses = sumNat (fun inp => inp.ecdsaChecks + inp.schnorrChecks + 2 * inp.tapTweaks) tx.inputs ∧
    tx.cost.findAndDeleteBytes = sumNat (fun inp => inp.findAndDeleteSigs * inp.scriptCodeBytes) tx.inputs ∧
    tx.cost.stackCopyBytes = sumNat (fun inp => inp.stackCopyBytes) tx.inputs ∧
    tx.cost.curAllocBytes = 0 ∧
    tx.cost.peakAllocBytes = maxNat (fun inp => inp.peakAllocBytes) tx.inputs := by
  have h := foldl_cost_add_fields (fun inp => inp.toCost tx.baseBytes) tx.inputs
    { sha256Bytes := tx.precomputeSha256, sha256Calls := tx.precomputeSha256Calls } rfl (fun _ _ => rfl)
  unfold CoupledTxSpec.cost CoupledInputSpec.toCost at h ⊢
  simpa only [Nat.zero_add, Nat.zero_max] using h

theorem coupledTx_sumWeight_le (sigPushOnly : Bool) (tx : CoupledTxSpec)
    (hv : tx.Valid sigPushOnly) : sumNat (fun inp => inp.weightWu) tx.inputs ≤ tx.weightWu := by
  rcases hv with ⟨_, _, hbase, hwit, _, _⟩
  have heq : sumNat (fun inp => inp.weightWu) tx.inputs =
      4 * sumNat (fun inp => inp.baseBytes) tx.inputs + sumNat (fun inp => inp.witBytes) tx.inputs := by
    unfold CoupledInputSpec.weightWu; rw [sumNat_add, sumNat_mul_left]
  unfold CoupledTxSpec.weightWu; omega

theorem coupledTx_inputs_length_mul_41_le (sigPushOnly : Bool) (tx : CoupledTxSpec)
    (hv : tx.Valid sigPushOnly) : minInputBaseBytes * tx.inputs.length ≤ tx.baseBytes := by
  rcases hv with ⟨hin, _, hbase, _, _, _⟩
  have h1 : tx.inputs.length * minInputBaseBytes ≤ sumNat (fun inp => inp.baseBytes) tx.inputs := by
    rw [← sumNat_const minInputBaseBytes tx.inputs]
    exact sumNat_mono _ _ tx.inputs (fun inp hmem => (hin inp hmem).1)
  rw [Nat.mul_comm]; exact Nat.le_trans h1 hbase

def coupledBlockCost (txs : List CoupledTxSpec) : Cost :=
  txs.foldl (fun acc tx => Cost.add acc tx.cost) Cost.zero

def CoupledBlockValid (maxWu maxBase maxSigOpsCost : Nat) (sigPushOnly : Bool)
    (txs : List CoupledTxSpec) : Prop :=
  (∀ tx ∈ txs, tx.Valid sigPushOnly) ∧
  sumNat CoupledTxSpec.weightWu txs ≤ maxWu ∧
  sumNat CoupledTxSpec.baseBytes txs ≤ maxBase ∧
  sumNat CoupledTxSpec.witBytes txs ≤ maxWu ∧
  sumNat CoupledTxSpec.sigOpsCost txs ≤ maxSigOpsCost

def CoupledBlockBip54Valid (maxWu maxBase maxSigOpsCost bip54TxCap : Nat) (sigPushOnly : Bool)
    (txs : List CoupledTxSpec) : Prop :=
  CoupledBlockValid maxWu maxBase maxSigOpsCost sigPushOnly txs ∧
  ∀ tx ∈ txs, sumNat (fun inp => inp.uncachedLegacySigHashes) tx.inputs ≤ bip54TxCap

theorem coupledBlockSpec_valid_to_blockValid (sigPushOnly : Bool) (blk : CoupledBlockSpec)
    (hv : blk.Valid sigPushOnly) :
    CoupledBlockValid blk.maxWu blk.maxBase blk.maxSigOpsCost sigPushOnly blk.txs := by
  rcases hv with ⟨htxs, hbase, hwu, hsigops⟩
  exact ⟨htxs, hwu, hbase,
    Nat.le_trans (sumNat_mono _ _ blk.txs (fun tx _ => by unfold CoupledTxSpec.weightWu; omega)) hwu,
    hsigops⟩

private def coupledBlockCapCore (maxWu maxBase maxSigOpsCost : Nat) (sigPushOnly : Bool)
    (legacySha : Nat) : Cost :=
  let maxIn := maxBase / minInputBaseBytes
  let ecdsaCap := maxIn * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4)
  let schnorrCap := maxWu / tapscriptWeightPerSig
  let tapTweakCap := maxWu / minTapscriptInputWu
  let opCallsCap := (202 * maxWu) / 164
  { steps := (20247 * maxWu) / 164
    sha256Bytes := (maxBase + (96 + 10011) * maxIn) + legacySha + ecdsaCap * 36 +
      (maxSigOpsCost * 10223 + maxOpsPerScript * maxBase) + (340 * schnorrCap + maxBase) +
      (193 * maxIn + 4 * maxWu) + 681 * maxWu
    sha256Calls := 8 * maxIn + ecdsaCap * 2 + maxSigOpsCost * 2 + schnorrCap * 2 + 131 * maxIn + opCallsCap * 2
    ripemd160Bytes := 641 * maxWu
    ripemd160Calls := opCallsCap
    sha1Bytes := 641 * maxWu
    sha1Calls := opCallsCap
    ecdsaChecks := ecdsaCap
    schnorrChecks := schnorrCap
    tapTweaks := tapTweakCap
    pubkeyParses := ecdsaCap + schnorrCap + 2 * tapTweakCap
    findAndDeleteBytes := ecdsaCap * maxScriptSize
    stackCopyBytes := (325202 * maxWu) / 164
    curAllocBytes := 0
    peakAllocBytes := blockPeakCapBound maxWu }

def coupledBlockCap (maxWu maxBase maxSigOpsCost : Nat) (sigPushOnly : Bool) : Cost :=
  let ecdsaCap := (maxBase / minInputBaseBytes) * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4)
  coupledBlockCapCore maxWu maxBase maxSigOpsCost sigPushOnly (ecdsaCap * (maxBase + 10039))

def coupledBlockBip54Cap (maxWu maxBase maxSigOpsCost bip54TxCap : Nat) (sigPushOnly : Bool) : Cost :=
  let ecdsaCap := (maxBase / minInputBaseBytes) * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4)
  coupledBlockCapCore maxWu maxBase maxSigOpsCost sigPushOnly (bip54TxCap * maxBase + ecdsaCap * 10039)

private def coupledSingleInputCapCore (maxWu maxBase : Nat) (sigPushOnly : Bool)
    (legacySha : Nat) : Cost :=
  let ecdsaCap := if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript
  let nonTapOps := if sigPushOnly then 202 else 403
  let schnorrCap := maxWu / tapscriptWeightPerSig
  let witV0Sha := maxOpsPerScript * (maxBase + 10259) + maxWu + (maxOpsPerScript + 1) * 552
  let tapSha := 340 * schnorrCap + maxBase + 193 + 556 * maxWu
  { steps := max (nonTapOps + 2 * maxScriptSize + 45 + 2 * maxBase) (2 * maxWu + 35)
    sha256Bytes := (maxBase + 96 + 10011) + max legacySha (max witV0Sha tapSha)
    sha256Calls := 8 + max (ecdsaCap * 2 + nonTapOps * 2)
      (max (maxOpsPerScript * 4 + 1 + (maxOpsPerScript + 1) * 2) (schnorrCap * 2 + 131 + maxWu * 2))
    ripemd160Bytes := max (nonTapOps * maxElementSize) (maxElementSize * maxWu)
    ripemd160Calls := max nonTapOps maxWu
    sha1Bytes := max (nonTapOps * maxElementSize) (maxElementSize * maxWu)
    sha1Calls := max nonTapOps maxWu
    ecdsaChecks := ecdsaCap
    schnorrChecks := schnorrCap
    tapTweaks := 1
    pubkeyParses := ecdsaCap + schnorrCap + 2
    findAndDeleteBytes := ecdsaCap * maxScriptSize
    stackCopyBytes := max (nonTapOps * maxStackCopyPerOp + maxScriptSize + 82 + maxBase) (1561 * maxWu + 34)
    curAllocBytes := 0
    peakAllocBytes := singleInputPeakCapBound maxWu }

def coupledSingleInputCap (maxWu maxBase : Nat) (sigPushOnly : Bool) : Cost :=
  let ecdsaCap := if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript
  let nonTapOps := if sigPushOnly then 202 else 403
  coupledSingleInputCapCore maxWu maxBase sigPushOnly (ecdsaCap * (maxBase + 10075) + nonTapOps * 552)

def coupledSingleInputBip54Cap (maxWu maxBase bip54TxCap : Nat) (sigPushOnly : Bool) : Cost :=
  let ecdsaCap := if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript
  let nonTapOps := if sigPushOnly then 202 else 403
  coupledSingleInputCapCore maxWu maxBase sigPushOnly
    (min ecdsaCap bip54TxCap * (maxBase + 10039) + ecdsaCap * 36 + nonTapOps * 552)

def coupledSingleInputCost (txBaseBytes : Nat) (inp : CoupledInputSpec) : Cost :=
  Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)

theorem coupledBlock_cost_fields (txs : List CoupledTxSpec) :
    (coupledBlockCost txs).steps = sumNat (fun tx => tx.cost.steps) txs ∧
    (coupledBlockCost txs).sha256Bytes = sumNat (fun tx => tx.cost.sha256Bytes) txs ∧
    (coupledBlockCost txs).sha256Calls = sumNat (fun tx => tx.cost.sha256Calls) txs ∧
    (coupledBlockCost txs).ripemd160Bytes = sumNat (fun tx => tx.cost.ripemd160Bytes) txs ∧
    (coupledBlockCost txs).ripemd160Calls = sumNat (fun tx => tx.cost.ripemd160Calls) txs ∧
    (coupledBlockCost txs).sha1Bytes = sumNat (fun tx => tx.cost.sha1Bytes) txs ∧
    (coupledBlockCost txs).sha1Calls = sumNat (fun tx => tx.cost.sha1Calls) txs ∧
    (coupledBlockCost txs).ecdsaChecks = sumNat (fun tx => tx.cost.ecdsaChecks) txs ∧
    (coupledBlockCost txs).schnorrChecks = sumNat (fun tx => tx.cost.schnorrChecks) txs ∧
    (coupledBlockCost txs).tapTweaks = sumNat (fun tx => tx.cost.tapTweaks) txs ∧
    (coupledBlockCost txs).pubkeyParses = sumNat (fun tx => tx.cost.pubkeyParses) txs ∧
    (coupledBlockCost txs).findAndDeleteBytes = sumNat (fun tx => tx.cost.findAndDeleteBytes) txs ∧
    (coupledBlockCost txs).stackCopyBytes = sumNat (fun tx => tx.cost.stackCopyBytes) txs ∧
    (coupledBlockCost txs).curAllocBytes = 0 ∧
    (coupledBlockCost txs).peakAllocBytes = maxNat (fun tx => tx.cost.peakAllocBytes) txs := by
  have h := foldl_cost_add_fields CoupledTxSpec.cost txs Cost.zero rfl
    (fun tx _ => (coupledTx_cost_fields tx).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  unfold coupledBlockCost
  simpa only [Cost.zero, Nat.zero_add, Nat.zero_max] using h

private theorem block_field_div_wu {sigPushOnly : Bool} {txs : List CoupledTxSpec} {maxWu : Nat}
    (m k : Nat) (hm : 0 < m)
    (htxs : ∀ tx ∈ txs, tx.Valid sigPushOnly) (hwu : sumNat CoupledTxSpec.weightWu txs ≤ maxWu)
    (gt : CoupledTxSpec → Nat) (gi : CoupledInputSpec → Nat)
    (hle : ∀ tx ∈ txs, gt tx ≤ sumNat gi tx.inputs)
    (hf : ∀ inp, inp.Valid sigPushOnly → m * gi inp ≤ k * inp.weightWu) :
    sumNat gt txs ≤ (k * maxWu) / m := by
  refine Nat.le_trans (sumNat_mono gt (fun tx => sumNat gi tx.inputs) txs hle) ?_
  apply nat_le_div_of_mul_le hm
  have hper : ∀ tx ∈ txs, m * sumNat gi tx.inputs ≤ k * tx.weightWu := by
    intro tx hx
    have h1 := sumNat_mono (fun inp => m * gi inp) (fun inp => k * inp.weightWu) tx.inputs
      (fun inp hi => hf inp ((htxs tx hx).1 inp hi))
    rw [sumNat_mul_left, sumNat_mul_left] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left k (coupledTx_sumWeight_le sigPushOnly tx (htxs tx hx)))
  have h2 := sumNat_mono (fun tx => m * sumNat gi tx.inputs) (fun tx => k * tx.weightWu) txs hper
  rw [sumNat_mul_left, sumNat_mul_left] at h2
  exact Nat.le_trans h2 (Nat.mul_le_mul_left k hwu)

private theorem coupledBlock_core_le (maxWu maxBase maxSigOpsCost legacyQuadCap : Nat)
    (sigPushOnly : Bool) (txs : List CoupledTxSpec)
    (hv : CoupledBlockValid maxWu maxBase maxSigOpsCost sigPushOnly txs)
    (hquad :
      sumNat (fun tx => sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs) txs ≤
        (maxBase / minInputBaseBytes) * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4) →
      sumNat (fun tx => sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs * tx.baseBytes) txs ≤
        legacyQuadCap) :
    Cost.le (coupledBlockCost txs)
      (coupledBlockCapCore maxWu maxBase maxSigOpsCost sigPushOnly
        (legacyQuadCap +
          ((maxBase / minInputBaseBytes) * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4)) * 10039)) := by
  rcases hv with ⟨htxs, hwu, hbase, hwit, hsigops⟩
  rcases coupledBlock_cost_fields txs with
    ⟨fst, fsha, fshac, frmd, frmdc, fs1, fs1c, fec, fsc, ftap, fpkp, ffd, fscb, fcur, fpk⟩
  let maxIn := maxBase / minInputBaseBytes
  let ecdsaCap := maxIn * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4)
  have htotIn : sumNat (fun tx => tx.inputs.length) txs ≤ maxIn := by
    apply nat_le_div_of_mul_le (by decide : 0 < minInputBaseBytes); rw [← sumNat_mul_left]
    exact Nat.le_trans
      (sumNat_mono _ _ txs (fun tx hm => coupledTx_inputs_length_mul_41_le sigPushOnly tx (htxs tx hm))) hbase
  have htxs_len : txs.length ≤ maxIn := by
    refine Nat.le_trans ?_ htotIn
    have hc := sumNat_const 1 txs; rw [Nat.mul_one] at hc; rw [← hc]
    exact sumNat_mono _ _ txs (fun tx hm => (htxs tx hm).2.1)
  have hsteps : (coupledBlockCost txs).steps ≤ (20247 * maxWu) / 164 := by
    rw [fst]; exact block_field_div_wu 164 20247 (by decide) htxs hwu _ _
      (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).1) (coupledInput_steps_mul_164_le sigPushOnly)
  have hscb : (coupledBlockCost txs).stackCopyBytes ≤ (325202 * maxWu) / 164 := by
    rw [fscb]; exact block_field_div_wu 164 325202 (by decide) htxs hwu _ _
      (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.2.2.2.2.2.2.2.2.2.1)
      (coupledInput_stackCopyBytes_mul_164_le sigPushOnly)
  have hopBound_tot : sumNat (fun tx => sumNat (fun inp => inp.nonPushOpBound sigPushOnly) tx.inputs) txs ≤
      (202 * maxWu) / 164 :=
    block_field_div_wu 164 202 (by decide) htxs hwu _ _ (fun _ _ => Nat.le_refl _)
      (coupledInput_nonPushOpBound_mul_164_le sigPushOnly)
  have hOpLe : ∀ (f : CoupledInputSpec → Nat),
      (∀ inp, inp.Valid sigPushOnly → f inp ≤ inp.nonPushOpBound sigPushOnly) →
      sumNat (fun tx => sumNat f tx.inputs) txs ≤ (202 * maxWu) / 164 :=
    fun f hf => Nat.le_trans (sumNat_mono _ _ txs (fun tx hm =>
      sumNat_mono _ _ tx.inputs (fun inp hi => hf inp ((htxs tx hm).1 inp hi)))) hopBound_tot
  have hrmd : (coupledBlockCost txs).ripemd160Bytes ≤ 641 * maxWu := by
    rw [frmd]; simpa [Nat.div_one] using block_field_div_wu 1 641 (by decide) htxs hwu _
      (fun inp => inp.ripemd160Ops * maxElementSize + inp.hash160Ops * 32)
      (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.1)
      (fun inp hi => by rw [Nat.one_mul]; exact coupledInput_ripemd160_le_weight sigPushOnly inp hi)
  have hrmdc : (coupledBlockCost txs).ripemd160Calls ≤ (202 * maxWu) / 164 := by
    rw [frmdc]
    exact Nat.le_trans (sumNat_mono _ _ txs (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.2.1))
      (hOpLe (fun inp => inp.ripemd160Ops + inp.hash160Ops) (fun _ hi => hi.2.2.2.2.2.2.2.2.2.2.1))
  have hs1 : (coupledBlockCost txs).sha1Bytes ≤ 641 * maxWu := by
    rw [fs1]; simpa [Nat.div_one] using block_field_div_wu 1 641 (by decide) htxs hwu _
      (fun inp => inp.sha1Ops * maxElementSize)
      (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.2.2.1)
      (fun inp hi => by rw [Nat.one_mul]; exact coupledInput_sha1_le_weight sigPushOnly inp hi)
  have hs1c : (coupledBlockCost txs).sha1Calls ≤ (202 * maxWu) / 164 := by
    rw [fs1c]
    exact Nat.le_trans (sumNat_mono _ _ txs (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.2.2.2.1))
      (hOpLe CoupledInputSpec.sha1Ops (fun _ hi => hi.2.2.2.2.2.2.2.2.2.2.2.1))
  have hho_tot := hOpLe (fun inp => inp.hashOps + inp.hash160Ops) (fun _ hi => hi.2.2.2.2.2.2.2.2.2.1)
  have hss_ec : sumNat (fun tx => sumNat (fun inp => inp.scriptSigEcdsaChecks) tx.inputs) txs ≤
      (if sigPushOnly then 0 else maxSigOpsCost / 4) := by
    cases hspo : sigPushOnly with
    | true =>
      simp only [↓reduceIte]
      have hsum := sumNat_mono _ (fun _ => 0) txs (fun tx hm => by
        have h0 := sumNat_mono (fun inp => inp.scriptSigEcdsaChecks) (fun _ => 0) tx.inputs
          (fun inp hi => by have h := (htxs tx hm).1 inp hi; rw [hspo] at h; exact h.2.2.1)
        rw [sumNat_const, Nat.mul_zero] at h0; exact h0)
      rw [sumNat_const, Nat.mul_zero] at hsum; exact hsum
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply nat_le_div_of_mul_le (by decide : 0 < 4); rw [← sumNat_mul_left]
      exact Nat.le_trans (sumNat_mono _ _ txs (fun tx hm => by have := (htxs tx hm).2.2.2.2.2; omega)) hsigops
  have hec : (coupledBlockCost txs).ecdsaChecks ≤ ecdsaCap := by
    rw [fec]
    have h2 := sumNat_mono (fun tx => tx.cost.ecdsaChecks)
      (fun tx => tx.inputs.length * maxOpsPerScript + sumNat (fun inp => inp.scriptSigEcdsaChecks) tx.inputs) txs
      (fun tx hm => by
        rw [(coupledTx_cost_fields tx).2.2.2.2.2.2.2.1]
        have h1 := sumNat_mono (fun inp => inp.ecdsaChecks)
          (fun inp => maxOpsPerScript + inp.scriptSigEcdsaChecks) tx.inputs
          (fun inp hi => ((htxs tx hm).1 inp hi).2.2.2.1)
        rw [sumNat_add, sumNat_const] at h1; exact h1)
    rw [sumNat_add, sumNat_mul_right] at h2
    have := Nat.mul_le_mul_right maxOpsPerScript htotIn; omega
  have hsc : (coupledBlockCost txs).schnorrChecks ≤ maxWu / tapscriptWeightPerSig := by
    rw [fsc]; simpa [Nat.one_mul] using block_field_div_wu tapscriptWeightPerSig 1 (by decide) htxs hwu _
      CoupledInputSpec.schnorrChecks (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.2.2.2.2.2.1)
      (fun inp hi => by rw [Nat.one_mul]; exact hi.2.2.2.2.2.2.1)
  have htap : (coupledBlockCost txs).tapTweaks ≤ maxWu / minTapscriptInputWu := by
    rw [ftap]; simpa [Nat.one_mul] using block_field_div_wu minTapscriptInputWu 1 (by decide) htxs hwu _
      CoupledInputSpec.tapTweaks (fun tx _ => Nat.le_of_eq (coupledTx_cost_fields tx).2.2.2.2.2.2.2.2.2.1)
      (fun inp hi => by rw [Nat.one_mul]; exact hi.2.2.2.2.2.2.2.2.1)
  have hpkp : (coupledBlockCost txs).pubkeyParses ≤
      ecdsaCap + maxWu / tapscriptWeightPerSig + 2 * (maxWu / minTapscriptInputWu) := by
    have h1 := sumNat_mono (fun tx => tx.cost.pubkeyParses)
      (fun tx => tx.cost.ecdsaChecks + tx.cost.schnorrChecks + 2 * tx.cost.tapTweaks) txs
      (fun tx _ => by
        have hf := coupledTx_cost_fields tx
        rw [hf.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1,
            sumNat_add, sumNat_add, sumNat_mul_left]; exact Nat.le_refl _)
    rw [sumNat_add, sumNat_add, sumNat_mul_left, ← fpkp, ← fec, ← fsc, ← ftap] at h1; omega
  have hfd : (coupledBlockCost txs).findAndDeleteBytes ≤ ecdsaCap * maxScriptSize := by
    rw [ffd]
    have h2 := sumNat_mono (fun tx => tx.cost.findAndDeleteBytes)
      (fun tx => (tx.inputs.length * maxOpsPerScript + sumNat (fun inp => inp.scriptSigEcdsaChecks) tx.inputs) * maxScriptSize) txs
      (fun tx hm => by
        rw [(coupledTx_cost_fields tx).2.2.2.2.2.2.2.2.2.2.2.1]
        have h1 := sumNat_mono _ _ tx.inputs (fun inp hi => coupledInput_findAndDelete_le sigPushOnly inp ((htxs tx hm).1 inp hi))
        rw [sumNat_mul_right, sumNat_add, sumNat_const] at h1; exact h1)
    rw [sumNat_mul_right, sumNat_add, sumNat_mul_right] at h2
    have := Nat.mul_le_mul_right maxOpsPerScript htotIn
    exact Nat.le_trans h2 (Nat.mul_le_mul_right maxScriptSize (by omega))
  have hpk : (coupledBlockCost txs).peakAllocBytes ≤ blockPeakCapBound maxWu := by
    rw [fpk]; apply maxNat_le; intro tx hm
    rw [(coupledTx_cost_fields tx).2.2.2.2.2.2.2.2.2.2.2.2.2.2]; apply maxNat_le; intro inp hi
    have hw_inp := Nat.le_trans (sumNat_mem_le (fun i : CoupledInputSpec => i.witBytes) hi) (htxs tx hm).2.2.2.1
    exact Nat.le_trans ((htxs tx hm).1 inp hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      (singleInputPeakCapBound_le_blockPeakCapBound (Nat.le_trans hw_inp (Nat.le_trans (sumNat_mem_le CoupledTxSpec.witBytes hm) hwit)))
  have hleg_sum : sumNat (fun tx => sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs) txs ≤ ecdsaCap := by
    refine Nat.le_trans ?_ hec; rw [fec]
    exact sumNat_mono _ _ txs (fun tx hm => by
      rw [(coupledTx_cost_fields tx).2.2.2.2.2.2.2.1]
      exact sumNat_mono _ _ tx.inputs (fun inp hi => by have := ((htxs tx hm).1 inp hi).2.2.2.2.1; omega))
  have hq := hquad hleg_sum
  have hw0_sum : sumNat (fun tx => sumNat CoupledInputSpec.uncachedWitV0SigHashes tx.inputs) txs ≤ maxSigOpsCost :=
    Nat.le_trans (sumNat_mono _ _ txs (fun tx hm => by
      have hso : 4 * sumNat CoupledInputSpec.scriptSigEcdsaChecks tx.inputs +
          sumNat CoupledInputSpec.uncachedWitV0SigHashes tx.inputs ≤ tx.sigOpsCost := (htxs tx hm).2.2.2.2.2
      omega)) hsigops
  have hshac : (coupledBlockCost txs).sha256Calls ≤
      8 * maxIn + ecdsaCap * 2 + maxSigOpsCost * 2 + (maxWu / tapscriptWeightPerSig) * 2 +
      131 * maxIn + ((202 * maxWu) / 164) * 2 := by
    rw [fshac]
    have htot := sumNat_mono (fun tx => tx.cost.sha256Calls)
      (fun tx => 8 + tx.cost.ecdsaChecks * 2 + sumNat CoupledInputSpec.uncachedWitV0SigHashes tx.inputs * 2 +
        tx.cost.schnorrChecks * 2 + tx.inputs.length * 131 + sumNat (fun inp => inp.hashOps + inp.hash160Ops) tx.inputs * 2) txs
      (fun tx _ => by
        have hf := coupledTx_cost_fields tx
        have hin := sumNat_mono _ _ tx.inputs (fun inp _ => coupledInput_sha256Calls_le inp)
        simp only [sumNat_add, sumNat_mul_right, sumNat_const] at hin
        rw [hf.2.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1]; unfold CoupledTxSpec.precomputeSha256Calls
        simpa only [Nat.add_assoc, sumNat_add] using Nat.add_le_add_left hin 8)
    simp only [sumNat_add, sumNat_mul_right, sumNat_const] at htot hho_tot; rw [← fec, ← fsc] at htot
    have := Nat.mul_le_mul_right 8 htxs_len; have := Nat.mul_le_mul_right 2 hec
    have := Nat.mul_le_mul_right 2 hw0_sum; have := Nat.mul_le_mul_right 2 hsc
    have := Nat.mul_le_mul_right 131 htotIn; have := Nat.mul_le_mul_right 2 hho_tot; omega
  have hsha : (coupledBlockCost txs).sha256Bytes ≤
      (maxBase + (96 + 10011) * maxIn) + (legacyQuadCap + ecdsaCap * 10039) + ecdsaCap * 36 +
      (maxSigOpsCost * 10223 + maxOpsPerScript * maxBase) + (340 * (maxWu / tapscriptWeightPerSig) + maxBase) +
      (193 * maxIn + 4 * maxWu) + 681 * maxWu := by
    rw [fsha]
    have htot := sumNat_mono (fun tx => tx.cost.sha256Bytes)
      (fun tx => tx.baseBytes + 96 + tx.inputs.length * 10011 +
        sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs * tx.baseBytes +
        sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs * 10039 +
        tx.cost.ecdsaChecks * 36 + sumNat CoupledInputSpec.uncachedWitV0SigHashes tx.inputs * 10223 +
        maxOpsPerScript * tx.baseBytes + 340 * tx.cost.schnorrChecks +
        tx.baseBytes + 193 * tx.inputs.length + 4 * tx.witBytes + 681 * tx.weightWu) txs
      (fun tx hm => by
        have hf := coupledTx_cost_fields tx
        have hin := sumNat_mono _ _ tx.inputs
          (fun inp hi => coupledInput_sha256_le tx.baseBytes sigPushOnly inp ((htxs tx hm).1 inp hi))
        simp only [sumNat_add, sumNat_mul_right, sumNat_mul_left, sumNat_const] at hin
        have hsout : sumNat CoupledInputSpec.singleOutBytes tx.inputs ≤ tx.baseBytes := (htxs tx hm).2.2.2.2.1
        have hwit_tx : sumNat CoupledInputSpec.witBytes tx.inputs ≤ tx.witBytes := (htxs tx hm).2.2.2.1
        have hwt_tx : sumNat CoupledInputSpec.weightWu tx.inputs ≤ tx.weightWu :=
          coupledTx_sumWeight_le sigPushOnly tx (htxs tx hm)
        have hsum_in : sumNat (CoupledInputSpec.sha256Cost tx.baseBytes) tx.inputs ≤
            sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs * tx.baseBytes +
            sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs * 10039 +
            sumNat CoupledInputSpec.ecdsaChecks tx.inputs * 36 +
            sumNat CoupledInputSpec.uncachedWitV0SigHashes tx.inputs * 10223 +
            maxOpsPerScript * tx.baseBytes + 340 * sumNat CoupledInputSpec.schnorrChecks tx.inputs +
            tx.baseBytes + 193 * tx.inputs.length + 4 * tx.witBytes + 681 * tx.weightWu := by
          have := Nat.mul_le_mul_left maxOpsPerScript hsout
          have := Nat.mul_le_mul_left 4 hwit_tx; have := Nat.mul_le_mul_left 681 hwt_tx; omega
        rw [hf.2.1, hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1]; unfold CoupledTxSpec.precomputeSha256
        simpa only [Nat.add_assoc] using Nat.add_le_add_left hsum_in (tx.baseBytes + 96 + tx.inputs.length * 10011))
    simp only [sumNat_add, sumNat_mul_right, sumNat_mul_left, sumNat_const] at htot; rw [← fec, ← fsc] at htot
    have := Nat.mul_le_mul_right 96 htxs_len; have := Nat.mul_le_mul_right 10011 htotIn
    have := Nat.mul_le_mul_right 10039 hleg_sum; have := Nat.mul_le_mul_right 36 hec
    have := Nat.mul_le_mul_right 10223 hw0_sum; have := Nat.mul_le_mul_left maxOpsPerScript hbase
    have := Nat.mul_le_mul_left 340 hsc; have := Nat.mul_le_mul_left 193 htotIn
    have := Nat.mul_le_mul_left 4 hwit; have := Nat.mul_le_mul_left 681 hwu
    have := Nat.add_mul 96 10011 maxIn; omega
  unfold Cost.le coupledBlockCapCore; dsimp only
  exact ⟨hsteps, hsha, hshac, hrmd, hrmdc, hs1, hs1c, hec, hsc, htap, hpkp, hfd, hscb, by omega, hpk⟩

theorem coupledBlock_universal_bounds (maxWu maxBase maxSigOpsCost : Nat) (sigPushOnly : Bool)
    (txs : List CoupledTxSpec)
    (hv : CoupledBlockValid maxWu maxBase maxSigOpsCost sigPushOnly txs) :
    Cost.le (coupledBlockCost txs) (coupledBlockCap maxWu maxBase maxSigOpsCost sigPushOnly) := by
  have hcore := coupledBlock_core_le maxWu maxBase maxSigOpsCost
    (((maxBase / minInputBaseBytes) * maxOpsPerScript + (if sigPushOnly then 0 else maxSigOpsCost / 4)) * maxBase)
    sigPushOnly txs hv
    (fun hleg => Nat.le_trans (sumNat_mul_le_mul_sumNat _ CoupledTxSpec.baseBytes txs) (Nat.mul_le_mul hleg hv.2.2.1))
  unfold coupledBlockCap; dsimp only; rw [Nat.mul_add]; exact hcore

theorem coupledBlock_bip54_universal_bounds (maxWu maxBase maxSigOpsCost bip54TxCap : Nat)
    (sigPushOnly : Bool) (txs : List CoupledTxSpec)
    (hv : CoupledBlockBip54Valid maxWu maxBase maxSigOpsCost bip54TxCap sigPushOnly txs) :
    Cost.le (coupledBlockCost txs)
      (coupledBlockBip54Cap maxWu maxBase maxSigOpsCost bip54TxCap sigPushOnly) :=
  coupledBlock_core_le maxWu maxBase maxSigOpsCost (bip54TxCap * maxBase) sigPushOnly txs hv.1 (fun _ => by
    have h1 := sumNat_mono
      (fun tx => sumNat CoupledInputSpec.uncachedLegacySigHashes tx.inputs * tx.baseBytes)
      (fun tx => bip54TxCap * tx.baseBytes) txs
      (fun tx hm => Nat.mul_le_mul_right tx.baseBytes (hv.2 tx hm))
    rw [sumNat_mul_left] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_left bip54TxCap hv.1.2.2.1))

theorem coupledTx_universal_bounds (maxWu maxBase maxSigOpsCost : Nat) (sigPushOnly : Bool)
    (tx : CoupledTxSpec) (hv : tx.Valid sigPushOnly)
    (hwu : tx.weightWu ≤ maxWu) (hbase : tx.baseBytes ≤ maxBase)
    (hwit : tx.witBytes ≤ maxWu) (hsigops : tx.sigOpsCost ≤ maxSigOpsCost) :
    Cost.le tx.cost (coupledBlockCap maxWu maxBase maxSigOpsCost sigPushOnly) := by
  have hblk : CoupledBlockValid maxWu maxBase maxSigOpsCost sigPushOnly [tx] :=
    ⟨fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact hv,
     by simpa [sumNat_cons, sumNat_nil] using hwu, by simpa [sumNat_cons, sumNat_nil] using hbase,
     by simpa [sumNat_cons, sumNat_nil] using hwit, by simpa [sumNat_cons, sumNat_nil] using hsigops⟩
  have h := coupledBlock_universal_bounds maxWu maxBase maxSigOpsCost sigPushOnly [tx] hblk
  unfold coupledBlockCost at h; simpa [cost_add_zero_left] using h

theorem coupledBlock_phi_bound (w : CostWeights) (maxWu maxBase maxSigOpsCost : Nat)
    (sigPushOnly : Bool) (txs : List CoupledTxSpec)
    (hv : CoupledBlockValid maxWu maxBase maxSigOpsCost sigPushOnly txs) :
    Cost.evalPhi w (coupledBlockCost txs) ≤
      Cost.evalPhi w (coupledBlockCap maxWu maxBase maxSigOpsCost sigPushOnly) :=
  cost_evalPhi_mono w (coupledBlock_universal_bounds maxWu maxBase maxSigOpsCost sigPushOnly txs hv)

theorem coupledBlock_bip54_phi_bound (w : CostWeights) (maxWu maxBase maxSigOpsCost bip54TxCap : Nat)
    (sigPushOnly : Bool) (txs : List CoupledTxSpec)
    (hv : CoupledBlockBip54Valid maxWu maxBase maxSigOpsCost bip54TxCap sigPushOnly txs) :
    Cost.evalPhi w (coupledBlockCost txs) ≤
      Cost.evalPhi w (coupledBlockBip54Cap maxWu maxBase maxSigOpsCost bip54TxCap sigPushOnly) :=
  cost_evalPhi_mono w (coupledBlock_bip54_universal_bounds maxWu maxBase maxSigOpsCost bip54TxCap sigPushOnly txs hv)

private theorem singleInput_core_bounds (maxWu maxBase legCap : Nat) (sigPushOnly : Bool)
    (txBaseBytes : Nat) (inp : CoupledInputSpec) (htx : txBaseBytes ≤ maxBase)
    (hv : inp.SingleInputValid maxWu maxBase sigPushOnly)
    (hleg_cap : inp.uncachedLegacySigHashes ≤ legCap) :
    Cost.le (coupledSingleInputCost txBaseBytes inp)
      (coupledSingleInputCapCore maxWu maxBase sigPushOnly
        (legCap * (maxBase + 10039) +
          (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * 36 +
          (if sigPushOnly then 202 else 403) * 552)) := by
  let ecdsaCap := if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript
  let nonTapOps := if sigPushOnly then 202 else 403
  let schnorrCap := maxWu / tapscriptWeightPerSig
  rcases hv with ⟨hval, hbase, hwit, hwt, hsout, htapOnly, hw0Only, hlegOnly⟩
  rcases hval with ⟨h41, _, hss, hec, _, hw0max, hsc50, htap1, _, hho, hrmd, hs1, hscOps, hst, hscb, hfd, hscLen, _, hpk_s⟩
  have hec_cap : inp.ecdsaChecks ≤ ecdsaCap := by
    dsimp only [ecdsaCap]; cases sigPushOnly <;> simp at hss ⊢ <;> omega
  have hsc_cap : inp.schnorrChecks ≤ schnorrCap :=
    nat_le_div_of_mul_le (by decide : 0 < tapscriptWeightPerSig) (Nat.le_trans hsc50 hwt)
  have hnp_max : inp.nonPushOpBound sigPushOnly ≤ max nonTapOps maxWu := by
    unfold CoupledInputSpec.nonPushOpBound maxOpsPerScript minInputBaseBytes; dsimp only [nonTapOps]
    cases inp.isTapscript <;> cases inp.isP2sh <;> cases sigPushOnly <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hsteps_cap : inp.steps ≤ max (nonTapOps + 2 * maxScriptSize + 45 + 2 * maxBase) (2 * maxWu + 35) := by
    unfold CoupledInputSpec.baseStepBound CoupledInputSpec.nonPushOpBound
      maxOpsPerScript maxScriptSize minInputBaseBytes at hst
    unfold maxScriptSize; dsimp only [nonTapOps]
    cases hts : inp.isTapscript <;> cases hp2 : inp.isP2sh <;> cases sigPushOnly <;> simp only [hts, hp2, ↓reduceIte, Bool.false_eq_true] at hst ⊢ <;> omega
  have hscb_cap : inp.stackCopyBytes ≤
      max (nonTapOps * maxStackCopyPerOp + maxScriptSize + 82 + maxBase) (1561 * maxWu + 34) := by
    unfold CoupledInputSpec.stackCopyCap maxStackCopyPerOp maxScriptSize minInputBaseBytes at hscb
    unfold CoupledInputSpec.nonPushOpBound maxOpsPerScript minInputBaseBytes at hscOps
    unfold maxStackCopyPerOp maxScriptSize; dsimp only [nonTapOps]
    have hmul := Nat.mul_le_mul_right 1560 hscOps
    cases hts : inp.isTapscript <;> cases hp2 : inp.isP2sh <;> cases sigPushOnly <;> simp only [hts, hp2, ↓reduceIte, Bool.false_eq_true] at hscb hmul ⊢ <;> omega
  have hrmdc_cap : inp.ripemd160Ops + inp.hash160Ops ≤ max nonTapOps maxWu := Nat.le_trans hrmd hnp_max
  have hrmd_cap : inp.ripemd160Ops * maxElementSize + inp.hash160Ops * 32 ≤ max (nonTapOps * maxElementSize) (maxElementSize * maxWu) := by
    unfold maxElementSize; omega
  have hs1c_cap : inp.sha1Ops ≤ max nonTapOps maxWu := Nat.le_trans hs1 hnp_max
  have hs1_cap : inp.sha1Ops * maxElementSize ≤ max (nonTapOps * maxElementSize) (maxElementSize * maxWu) := by
    unfold maxElementSize; omega
  have hfd_cap : inp.findAndDeleteSigs * inp.scriptCodeBytes ≤ ecdsaCap * maxScriptSize :=
    Nat.mul_le_mul (by dsimp only [ecdsaCap]; cases sigPushOnly <;> simp at hss ⊢ <;> omega) hscLen
  have hpk_cap : inp.peakAllocBytes ≤ singleInputPeakCapBound maxWu :=
    Nat.le_trans hpk_s (singleInputPeakCapBound_mono hwit)
  have hcs3 := compactSizeLen_le_3_of_le_10000 hscLen
  have hsha_and_calls :
      inp.sha256Cost txBaseBytes ≤
        max (legCap * (maxBase + 10039) + ecdsaCap * 36 + nonTapOps * 552)
          (max (maxOpsPerScript * (maxBase + 10259) + maxWu + (maxOpsPerScript + 1) * 552)
               (340 * schnorrCap + maxBase + 193 + 556 * maxWu)) ∧
      inp.sha256CallsCost ≤
        max (ecdsaCap * 2 + nonTapOps * 2)
          (max (maxOpsPerScript * 4 + 1 + (maxOpsPerScript + 1) * 2) (schnorrCap * 2 + 131 + maxWu * 2)) := by
    cases hts : inp.isTapscript with
    | true =>
      have h0 := htapOnly hts
      unfold CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
      rw [h0.1, h0.2.1, h0.2.2.1, hts]; simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte]
      unfold CoupledInputSpec.nonPushOpBound at hho; rw [hts] at hho; simp only [↓reduceIte] at hho
      have hho_mul : inp.hashOps * 552 + inp.hash160Ops * 520 ≤ 552 * maxWu := by
        have h1 : inp.hashOps * 552 + inp.hash160Ops * 520 ≤ (inp.hashOps + inp.hash160Ops) * 552 := by
          rw [Nat.add_mul]; omega
        exact Nat.le_trans h1 (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 552 (Nat.le_trans hho hwit))
      have hsc_mul : inp.schnorrChecks * 340 ≤ 340 * schnorrCap := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 340 hsc_cap
      have hsout_le : (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) ≤ maxBase := by
        split; · exact hsout
        · exact Nat.zero_le maxBase
      have h4 := Nat.mul_le_mul_left 4 hwit
      have ht1 : inp.schnorrChecks * 340 + (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) +
          (193 + 4 * inp.witBytes) + inp.hashOps * 552 + inp.hash160Ops * 520 ≤ 340 * schnorrCap + maxBase + 193 + 556 * maxWu := by
        have h1 := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hsc_mul hsout_le) (Nat.add_le_add_left h4 193)) hho_mul
        have h2 : 340 * schnorrCap + maxBase + (193 + 4 * maxWu) + 552 * maxWu = 340 * schnorrCap + maxBase + 193 + 556 * maxWu := by
          have h556 : 4 * maxWu + 552 * maxWu = 556 * maxWu := by rw [← Nat.add_mul]
          rw [← Nat.add_assoc (340 * schnorrCap + maxBase) 193 (4 * maxWu), Nat.add_assoc (340 * schnorrCap + maxBase + 193), h556]
        rw [Nat.add_assoc (inp.schnorrChecks * 340 + (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) + (193 + 4 * inp.witBytes))]
        exact Nat.le_trans h1 (Nat.le_of_eq h2)
      exact ⟨Nat.le_trans ht1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
             Nat.le_trans (by omega : inp.schnorrChecks * 2 + 131 + inp.hashOps * 2 + inp.hash160Ops ≤ schnorrCap * 2 + 131 + maxWu * 2)
               (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩
    | false =>
      cases hw0 : inp.isWitnessV0 with
      | true =>
        rcases hw0Only hw0 with ⟨_, hec_w0, hleg0, hsc0, _, _, _, hho_w0_p2sh, _⟩
        have hho_w0 : inp.hashOps + inp.hash160Ops ≤ maxOpsPerScript + 1 := by split at hho_w0_p2sh <;> omega
        have hno_w0 : inp.uncachedWitV0SigHashes ≤ maxOpsPerScript := by
          rw [hw0] at hw0max; simp only [↓reduceIte] at hw0max; exact hw0max
        unfold CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
        rw [hleg0, hsc0, hts, hw0]; simp only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
        have := Nat.mul_le_mul hno_w0
          (show 188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes ≤
                maxBase + 10223 by unfold maxScriptSize at hscLen; omega)
        have := Nat.mul_le_mul_right 36 hec_w0
        have hho_mul : inp.hashOps * 552 + inp.hash160Ops * 520 ≤ (maxOpsPerScript + 1) * 552 := by
          have h1 := Nat.add_le_add_left (Nat.mul_le_mul_left inp.hash160Ops (by decide : 520 ≤ 552)) (inp.hashOps * 552)
          rw [← Nat.add_mul] at h1
          exact Nat.le_trans h1 (Nat.mul_le_mul_right 552 hho_w0)
        have : maxOpsPerScript * (maxBase + 10259) = maxOpsPerScript * (maxBase + 10223) + maxOpsPerScript * 36 := by
          rw [← Nat.mul_add]
        exact ⟨Nat.le_trans (by omega : inp.ecdsaChecks * 36 +
              inp.uncachedWitV0SigHashes *
                (188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes) +
              inp.witBytes + inp.hashOps * 552 + inp.hash160Ops * 520 ≤
              maxOpsPerScript * (maxBase + 10259) + maxWu + (maxOpsPerScript + 1) * 552)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
          Nat.le_trans (by omega : inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1 + inp.hashOps * 2 + inp.hash160Ops ≤
              maxOpsPerScript * 4 + 1 + (maxOpsPerScript + 1) * 2)
            (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))⟩
      | false =>
        have h0 := hlegOnly hts hw0
        unfold CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
        rw [h0.1, h0.2.1, hts, hw0]; simp only [Nat.zero_mul, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
        have := Nat.mul_le_mul hleg_cap
          (show txBaseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36 ≤ maxBase + 10039 by
            unfold maxScriptSize at hscLen; omega)
        have := Nat.mul_le_mul_right 36 hec_cap
        have hho_le : inp.hashOps + inp.hash160Ops ≤ nonTapOps := by
          unfold CoupledInputSpec.nonPushOpBound maxOpsPerScript minInputBaseBytes at hho; rw [hts] at hho
          dsimp only [nonTapOps]; cases hp2 : inp.isP2sh <;> cases sigPushOnly <;> simp only [hp2, ↓reduceIte, Bool.false_eq_true] at hho ⊢ <;> omega
        have hho_mul : inp.hashOps * 552 + inp.hash160Ops * 520 ≤ nonTapOps * 552 := by
          have h1 := Nat.add_le_add_left (Nat.mul_le_mul_left inp.hash160Ops (by decide : 520 ≤ 552)) (inp.hashOps * 552)
          rw [← Nat.add_mul] at h1
          exact Nat.le_trans h1 (Nat.mul_le_mul_right 552 hho_le)
        exact ⟨Nat.le_trans (by omega : inp.uncachedLegacySigHashes *
              (txBaseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36) +
            inp.ecdsaChecks * 36 + 0 + 0 + 0 + 0 + inp.hashOps * 552 + inp.hash160Ops * 520 ≤
            legCap * (maxBase + 10039) + ecdsaCap * 36 + nonTapOps * 552) (Nat.le_max_left _ _),
          Nat.le_trans (by omega : inp.ecdsaChecks * 2 + 0 + 0 + 0 + inp.hashOps * 2 + inp.hash160Ops ≤
              ecdsaCap * 2 + nonTapOps * 2) (Nat.le_max_left _ _)⟩
  unfold Cost.le coupledSingleInputCost coupledSingleInputCapCore Cost.add CoupledInputSpec.toCost
  dsimp only; simp only [Nat.zero_add, Nat.zero_max]
  exact ⟨hsteps_cap, by omega, by omega, hrmd_cap, hrmdc_cap, hs1_cap, hs1c_cap, hec_cap, hsc_cap,
         htap1, by omega, hfd_cap, hscb_cap, Nat.le_refl 0, hpk_cap⟩

theorem coupledSingleInput_universal_bounds (maxWu maxBase : Nat) (sigPushOnly : Bool)
    (txBaseBytes : Nat) (inp : CoupledInputSpec) (htx : txBaseBytes ≤ maxBase)
    (hv : inp.SingleInputValid maxWu maxBase sigPushOnly) :
    Cost.le (coupledSingleInputCost txBaseBytes inp) (coupledSingleInputCap maxWu maxBase sigPushOnly) := by
  have hleg : inp.uncachedLegacySigHashes ≤ (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) := by
    have hss := hv.1.2.2.1; have hec := hv.1.2.2.2.1; have hlw := hv.1.2.2.2.2.1
    cases sigPushOnly <;> simp at hss ⊢ <;> omega
  have hcore := singleInput_core_bounds maxWu maxBase
    (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) sigPushOnly txBaseBytes inp htx hv hleg
  have hdist : (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * (maxBase + 10075) =
      (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * (maxBase + 10039) +
      (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * 36 := by rw [← Nat.mul_add]
  unfold coupledSingleInputCap; dsimp only; rw [hdist]; exact hcore

theorem coupledSingleInput_bip54_universal_bounds (maxWu maxBase bip54TxCap : Nat) (sigPushOnly : Bool)
    (txBaseBytes : Nat) (inp : CoupledInputSpec) (htx : txBaseBytes ≤ maxBase)
    (hv : inp.SingleInputValid maxWu maxBase sigPushOnly) (hbip : inp.uncachedLegacySigHashes ≤ bip54TxCap) :
    Cost.le (coupledSingleInputCost txBaseBytes inp)
      (coupledSingleInputBip54Cap maxWu maxBase bip54TxCap sigPushOnly) := by
  have hleg : inp.uncachedLegacySigHashes ≤
      min (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) bip54TxCap := by
    have hss := hv.1.2.2.1; have hec := hv.1.2.2.2.1; have hlw := hv.1.2.2.2.2.1
    cases sigPushOnly <;> simp at hss ⊢ <;> omega
  exact singleInput_core_bounds maxWu maxBase
    (min (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) bip54TxCap)
    sigPushOnly txBaseBytes inp htx hv hleg

theorem coupledBlock_bip54_singleInput_cap (maxWu maxBase maxSigOpsCost bip54TxCap : Nat)
    (sigPushOnly : Bool) (txs : List CoupledTxSpec)
    (hv : CoupledBlockBip54Valid maxWu maxBase maxSigOpsCost bip54TxCap sigPushOnly txs)
    (tx : CoupledTxSpec) (htx : tx ∈ txs) (inp : CoupledInputSpec) (hinp : inp ∈ tx.inputs)
    (hsi : inp.SingleInputValid maxWu maxBase sigPushOnly) :
    Cost.le (coupledSingleInputCost tx.baseBytes inp)
      (coupledSingleInputBip54Cap maxWu maxBase bip54TxCap sigPushOnly) :=
  coupledSingleInput_bip54_universal_bounds maxWu maxBase bip54TxCap sigPushOnly tx.baseBytes inp
    (Nat.le_trans (sumNat_mem_le CoupledTxSpec.baseBytes htx) hv.1.2.2.1) hsi
    (Nat.le_trans (sumNat_mem_le (fun i : CoupledInputSpec => i.uncachedLegacySigHashes) hinp) (hv.2 tx htx))

end BlockBounds
