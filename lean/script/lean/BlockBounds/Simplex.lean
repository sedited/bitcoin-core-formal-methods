import Cost
import BlockBounds.Types

namespace BlockBounds

open Bytes Cost ScriptCost SigHash

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

theorem mul_le_mul_ceilDiv {a b W x w : Nat} (hb : 0 < b) (h : b * x ≤ a * w) :
    W * x ≤ w * ceilDiv (a * W) b := by
  have hcd : a * W ≤ b * ceilDiv (a * W) b := by
    unfold ceilDiv; have := Nat.div_add_mod (a * W + b - 1) b; have := Nat.mod_lt (a * W + b - 1) hb; omega
  have hstep : b * (W * x) ≤ b * (w * ceilDiv (a * W) b) := calc
    b * (W * x) = W * (b * x) := Nat.mul_left_comm ..
    _ ≤ W * (a * w) := Nat.mul_le_mul_left W h
    _ = w * (a * W) := by rw [Nat.mul_comm a w, Nat.mul_left_comm, Nat.mul_comm W a]
    _ ≤ w * (b * ceilDiv (a * W) b) := Nat.mul_le_mul_left w hcd
    _ = b * (w * ceilDiv (a * W) b) := Nat.mul_left_comm ..
  exact Nat.le_of_mul_le_mul_left hstep hb

private theorem ceilDiv_mul_le {a b W c : Nat} (hb : 0 < b) :
    ceilDiv ((a * c) * W) b ≤ ceilDiv (a * W) b * c := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a * W + b - 1) b; have h2 := Nat.mod_lt (a * W + b - 1) hb
  have hm : (a * c) * W ≤ b * (((a * W + b - 1) / b) * c) := calc
    (a * c) * W = c * (a * W) := by rw [Nat.mul_comm a c, Nat.mul_assoc]
    _ ≤ c * (b * ((a * W + b - 1) / b)) := Nat.mul_le_mul_left c (by omega)
    _ = b * (((a * W + b - 1) / b) * c) := by rw [Nat.mul_left_comm, Nat.mul_comm c]
  have hdiv := Nat.div_le_div_right (c := b) (show (a * c) * W + b - 1 ≤ b * (((a * W + b - 1) / b) * c) + (b - 1) by omega)
  have hred : (b * (((a * W + b - 1) / b) * c) + (b - 1)) / b = ((a * W + b - 1) / b) * c := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  omega

private theorem mul_scale_l {W x wt B : Nat} (c : Nat) (h : W * x ≤ wt * B) : W * (c * x) ≤ wt * (c * B) := by
  rw [Nat.mul_left_comm W, Nat.mul_left_comm wt]; exact Nat.mul_le_mul_left c h

private theorem mul_scale_r {W x wt B : Nat} (c : Nat) (h : W * x ≤ wt * B) : W * (x * c) ≤ wt * (B * c) := by
  rw [← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right c h

theorem le_maxNat_of_mem {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) : f x ≤ maxNat f xs := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    rw [maxNat_cons]; rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)

theorem maxNat_mem_of_ne_nil {α : Type} (f : α → Nat) (xs : List α) (hne : xs ≠ []) :
    ∃ x ∈ xs, maxNat f xs = f x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    rw [maxNat_cons]; cases rest with
    | nil => rw [maxNat_nil, Nat.max_zero]; exact ⟨a, List.mem_cons_self .., rfl⟩
    | cons b rs =>
      rcases ih (List.cons_ne_nil b rs) with ⟨y, hy, heq⟩
      by_cases hge : f a ≥ maxNat f (b :: rs)
      · exact ⟨a, List.mem_cons_self .., by omega⟩
      · exact ⟨y, List.mem_cons_of_mem a hy, by omega⟩

private theorem sumNat_mem_le {α : Type} (f : α → Nat) {x : α} {xs : List α} (h : x ∈ xs) : f x ≤ sumNat f xs := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    rw [sumNat_cons]; rcases List.mem_cons.mp h with rfl | hr
    · omega
    · have := ih hr; omega

private theorem nat_le_div_of_mul_le {a b k : Nat} (hk : 0 < k) (h : k * a ≤ b) : a ≤ b / k :=
  (Nat.le_div_iff_mul_le hk).mpr (by rw [Nat.mul_comm]; exact h)

private theorem compactSizeLen_le_3 {n : Nat} (h : n ≤ maxScriptSize) : compactSizeLen n ≤ 3 := by
  unfold compactSizeLen maxScriptSize at *
  split
  · omega
  · split <;> omega

private theorem singleInputPeakCapBound_mono {w1 w2 : Nat} (h : w1 ≤ w2) :
    singleInputPeakCapBound w1 ≤ singleInputPeakCapBound w2 := by unfold singleInputPeakCapBound; omega

private theorem singleInputPeakCapBound_le_block (w : Nat) :
    singleInputPeakCapBound w ≤ blockPeakCapBound w := by
  unfold singleInputPeakCapBound blockPeakCapBound maxCheckQueueWorkers; omega

private theorem p2sh_sub_le (h : Nat) (b : Bool) :
    h ≤ (h - (if b then 1 else 0)) + 1 := by
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem simplexK_bound {a b c d K wA wB wC wD : Nat} (h : a + b + c + d ≤ K) :
    a * wA + b * wB + c * wC + d * wD ≤ K * max wA (max wB (max wC wD)) := by
  let m := max wA (max wB (max wC wD))
  have h1 := Nat.mul_le_mul_left a (show wA ≤ m from Nat.le_max_left _ _)
  have h2 := Nat.mul_le_mul_left b (show wB ≤ m from Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
  have h3 := Nat.mul_le_mul_left c (show wC ≤ m from Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
  have h4 := Nat.mul_le_mul_left d (show wD ≤ m from Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _))
  have hsum : a * m + b * m + c * m + d * m = (a + b + c + d) * m := by simp only [Nat.add_mul]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_right m h)

theorem simplex3_bound {a b c K wA wB wC : Nat} (h : a + b + c ≤ K) :
    a * wA + b * wB + c * wC ≤ K * max wA (max wB wC) := by
  have hk := simplexK_bound (a := a) (b := b) (c := c) (d := 0) (wA := wA) (wB := wB) (wC := wC) (wD := 0) (by omega)
  simp only [Nat.zero_mul, Nat.add_zero, Nat.max_zero] at hk; exact hk

theorem simplex5_bound {a b c d e K wA wB wC wD wE : Nat} (h : a + b + c + d + e ≤ K) :
    a * wA + b * wB + c * wC + d * wD + e * wE ≤ K * max wA (max wB (max wC (max wD wE))) := by
  let m := max wA (max wB (max wC (max wD wE)))
  have h1 := Nat.mul_le_mul_left a (show wA ≤ m by omega)
  have h2 := Nat.mul_le_mul_left b (show wB ≤ m by omega)
  have h3 := Nat.mul_le_mul_left c (show wC ≤ m by omega)
  have h4 := Nat.mul_le_mul_left d (show wD ≤ m by omega)
  have h5 := Nat.mul_le_mul_left e (show wE ≤ m by omega)
  have hsum : a * m + b * m + c * m + d * m + e * m = (a + b + c + d + e) * m := by simp only [Nat.add_mul]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_right m h)

theorem simplex6_bound {a b c d e f K wA wB wC wD wE wF : Nat} (h : a + b + c + d + e + f ≤ K) :
    a * wA + b * wB + c * wC + d * wD + e * wE + f * wF ≤
      K * max wA (max wB (max wC (max wD (max wE wF)))) := by
  let m := max wA (max wB (max wC (max wD (max wE wF))))
  have h1 := Nat.mul_le_mul_left a (show wA ≤ m by omega)
  have h2 := Nat.mul_le_mul_left b (show wB ≤ m by omega)
  have h3 := Nat.mul_le_mul_left c (show wC ≤ m by omega)
  have h4 := Nat.mul_le_mul_left d (show wD ≤ m by omega)
  have h5 := Nat.mul_le_mul_left e (show wE ≤ m by omega)
  have h6 := Nat.mul_le_mul_left f (show wF ≤ m by omega)
  have hsum : a * m + b * m + c * m + d * m + e * m + f * m = (a + b + c + d + e + f) * m := by simp only [Nat.add_mul]
  exact Nat.le_trans (by omega) (Nat.mul_le_mul_right m h)

theorem simplex_capped_bound (a b A N c_a c_b : Nat)
    (ha : a ≤ A) (hAN : A ≤ N) (hsum : a + b ≤ N) :
    a * c_a + b * c_b ≤ max (N * c_b) (A * c_a + (N - A) * c_b) := by
  by_cases hcmp : c_a ≤ c_b
  · have h1 := Nat.add_le_add_right (Nat.mul_le_mul_left a hcmp) (b * c_b)
    rw [← Nat.add_mul] at h1
    exact Nat.le_trans (Nat.le_trans h1 (Nat.mul_le_mul_right c_b hsum)) (Nat.le_max_left _ _)
  · have h1 := Nat.add_le_add_left (Nat.mul_le_mul_right c_b (show b ≤ N - a by omega)) (a * c_a)
    have hsplit : N - a = (A - a) + (N - A) := by omega
    rw [hsplit, Nat.add_mul] at h1
    have h2 := Nat.mul_le_mul_left (A - a) (show c_b ≤ c_a by omega)
    have h3 : a * c_a + (A - a) * c_a = A * c_a := by rw [← Nat.add_mul]; congr 1; omega
    exact Nat.le_trans (by omega) (Nat.le_max_right _ _)

theorem bare_scriptSig_nonpush_dominated_by_spk (k : Nat) :
    164 * 1 < maxOpsPerScript * 4 ∧ 164 * 1 < maxOpsPerScript * 8 ∧
    164 * (maxOpsPerScript + k) ≤ maxOpsPerScript * (4 * (minInputBaseBytes + k)) ∧
    (0 < k → 164 * (maxOpsPerScript + k) < maxOpsPerScript * (4 * (minInputBaseBytes + k))) := by
  unfold maxOpsPerScript minInputBaseBytes; refine ⟨by decide, by decide, by omega, fun _ => by omega⟩

theorem checkmultisig_dominated_by_checksig (nKeys : Nat) (hn : nKeys ≤ 20) :
    nKeys < 1 + nKeys ∧ min 6 nKeys < 1 + nKeys ∧ 20 < 21 ∧ 6 < 21 := by omega

def familyMaxAdditivePhi (w : CostWeights) (fs : List FamilyBudget) : Nat :=
  maxNat (fun fb => Cost.evalAdditivePhi w fb.cost) fs

def familyMaxPhi (w : CostWeights) (fs : List FamilyBudget) : Nat :=
  maxNat (fun fb => Cost.evalPhi w fb.cost) fs

theorem familyMaxPhi_ge_of_mem (w : CostWeights) {fb : FamilyBudget} {fs : List FamilyBudget}
    (h : fb ∈ fs) : Cost.evalPhi w fb.cost ≤ familyMaxPhi w fs :=
  le_maxNat_of_mem (fun x : FamilyBudget => Cost.evalPhi w x.cost) h

theorem evalPhi_le_familyMaxPhi_of_mem (w : CostWeights) {c : Cost} {fb : FamilyBudget}
    {fs : List FamilyBudget} (hmem : fb ∈ fs) (hle : Cost.le c fb.cost) :
    Cost.evalPhi w c ≤ familyMaxPhi w fs :=
  Nat.le_trans (cost_evalPhi_mono w hle) (familyMaxPhi_ge_of_mem w hmem)

private theorem familyMaxAdditivePhi_ge_idx (w : CostWeights) (fs : List FamilyBudget)
    (i : Nat) (h : i < fs.length) : Cost.evalAdditivePhi w fs[i].cost ≤ familyMaxAdditivePhi w fs :=
  le_maxNat_of_mem (fun x : FamilyBudget => Cost.evalAdditivePhi w x.cost) (List.getElem_mem h)

private theorem familyMaxAdditivePhi_ge_append_left (w : CostWeights) (xs ys : List FamilyBudget)
    (i : Nat) (h : i < xs.length) : Cost.evalAdditivePhi w xs[i].cost ≤ familyMaxAdditivePhi w (xs ++ ys) :=
  le_maxNat_of_mem (fun x : FamilyBudget => Cost.evalAdditivePhi w x.cost) (List.mem_append_left ys (List.getElem_mem h))

private theorem familyMaxAdditivePhi_ge_append_right (w : CostWeights) (xs ys : List FamilyBudget)
    (i : Nat) (h : i < ys.length) : Cost.evalAdditivePhi w ys[i].cost ≤ familyMaxAdditivePhi w (xs ++ ys) :=
  le_maxNat_of_mem (fun x : FamilyBudget => Cost.evalAdditivePhi w x.cost) (List.mem_append_right xs (List.getElem_mem h))

private theorem fixed_add_mul_max2_le {F K a b M : Nat}
    (ha : F + K * a ≤ M) (hb : F + K * b ≤ M) : F + K * max a b ≤ M := by
  by_cases h1 : b ≤ a
  · rw [Nat.max_eq_left h1]; exact ha
  · rw [Nat.max_eq_right (by omega)]; exact hb

private theorem fixed_add_mul_max5_le {F K a b c d e M : Nat}
    (ha : F + K * a ≤ M) (hb : F + K * b ≤ M) (hc : F + K * c ≤ M)
    (hd : F + K * d ≤ M) (he : F + K * e ≤ M) :
    F + K * max a (max b (max c (max d e))) ≤ M :=
  fixed_add_mul_max2_le ha (fixed_add_mul_max2_le hb (fixed_add_mul_max2_le hc (fixed_add_mul_max2_le hd he)))

private theorem fixed_add_mul_max6_le {F K a b c d e f M : Nat}
    (ha : F + K * a ≤ M) (hb : F + K * b ≤ M) (hc : F + K * c ≤ M)
    (hd : F + K * d ≤ M) (he : F + K * e ≤ M) (hf : F + K * f ≤ M) :
    F + K * max a (max b (max c (max d (max e f)))) ≤ M :=
  fixed_add_mul_max2_le ha (fixed_add_mul_max5_le hb hc hd he hf)

private abbrev cHash256 (w : CostWeights) : Nat := w.wSha256 * 552 + w.wSha256Calls * 2
private abbrev cHash160 (w : CostWeights) : Nat := w.wSha256 * 520 + w.wSha256Calls + w.wRipemd160 * 32 + w.wRipemd160Calls
private abbrev cRipemd160 (w : CostWeights) : Nat := w.wRipemd160 * maxElementSize + w.wRipemd160Calls
private abbrev cSha1 (w : CostWeights) : Nat := w.wSha1 * maxElementSize + w.wSha1Calls
private abbrev cStack (w : CostWeights) : Nat := w.wStackCopy * maxStackCopyPerOp
private abbrev cFad (w : CostWeights) : Nat := w.wFindAndDelete * maxScriptSize
private abbrev cSchnorr (w : CostWeights) : Nat := w.wSha256 * 340 + w.wSha256Calls * 2 + w.wSchnorr + w.wPubkeyParse
private abbrev cWitV0 (w : CostWeights) (sha : Nat) : Nat := w.wSha256 * sha + w.wSha256Calls * 4 + w.wEcdsa + w.wPubkeyParse
private abbrev cLeg (w : CostWeights) (sha : Nat) : Nat := w.wSha256 * sha + w.wSha256Calls * 2 + w.wEcdsa + w.wPubkeyParse + w.wFindAndDelete * maxScriptSize

private theorem mul_cHash256 (k : Nat) (w : CostWeights) :
    k * cHash256 w = w.wSha256 * (k * 552) + w.wSha256Calls * (k * 2) := by
  dsimp only [cHash256]; rw [Nat.mul_add, Nat.mul_left_comm k w.wSha256 552, Nat.mul_left_comm k w.wSha256Calls 2]

private theorem mul_cHash160 (k : Nat) (w : CostWeights) :
    k * cHash160 w = w.wSha256 * (k * 520) + w.wSha256Calls * k + w.wRipemd160 * (k * 32) + w.wRipemd160Calls * k := by
  dsimp only [cHash160]; simp only [Nat.mul_add]
  rw [Nat.mul_left_comm k w.wSha256 520, Nat.mul_comm k w.wSha256Calls, Nat.mul_left_comm k w.wRipemd160 32, Nat.mul_comm k w.wRipemd160Calls]

private theorem mul_cRipemd160 (k : Nat) (w : CostWeights) :
    k * cRipemd160 w = w.wRipemd160 * (k * maxElementSize) + w.wRipemd160Calls * k := by
  dsimp only [cRipemd160]; rw [Nat.mul_add, Nat.mul_left_comm k w.wRipemd160 maxElementSize, Nat.mul_comm k w.wRipemd160Calls]

private theorem mul_cSha1 (k : Nat) (w : CostWeights) : k * cSha1 w = w.wSha1 * (k * maxElementSize) + w.wSha1Calls * k := by
  dsimp only [cSha1]; rw [Nat.mul_add, Nat.mul_left_comm k w.wSha1 maxElementSize, Nat.mul_comm k w.wSha1Calls]

private theorem mul_cStack (k : Nat) (w : CostWeights) : k * cStack w = w.wStackCopy * (k * maxStackCopyPerOp) :=
  Nat.mul_left_comm k w.wStackCopy maxStackCopyPerOp

private theorem mul_cFad (k : Nat) (w : CostWeights) : k * cFad w = w.wFindAndDelete * (k * maxScriptSize) :=
  Nat.mul_left_comm k w.wFindAndDelete maxScriptSize

private theorem mul_cSchnorr (k : Nat) (w : CostWeights) :
    k * cSchnorr w = w.wSha256 * (k * 340) + w.wSha256Calls * (k * 2) + w.wSchnorr * k + w.wPubkeyParse * k := by
  dsimp only [cSchnorr]; simp only [Nat.mul_add]
  rw [Nat.mul_left_comm k w.wSha256 340, Nat.mul_left_comm k w.wSha256Calls 2, Nat.mul_comm k w.wSchnorr, Nat.mul_comm k w.wPubkeyParse]

private theorem mul_cWitV0 (k sha : Nat) (w : CostWeights) :
    k * cWitV0 w sha = w.wSha256 * (k * sha) + w.wSha256Calls * (k * 4) + w.wEcdsa * k + w.wPubkeyParse * k := by
  dsimp only [cWitV0]; simp only [Nat.mul_add]
  rw [Nat.mul_left_comm k w.wSha256 sha, Nat.mul_left_comm k w.wSha256Calls 4, Nat.mul_comm k w.wEcdsa, Nat.mul_comm k w.wPubkeyParse]

private theorem mul_cLeg (k sha : Nat) (w : CostWeights) :
    k * cLeg w sha = w.wSha256 * (k * sha) + w.wSha256Calls * (k * 2) + w.wEcdsa * k + w.wPubkeyParse * k + w.wFindAndDelete * (k * maxScriptSize) := by
  dsimp only [cLeg]; simp only [Nat.mul_add]
  rw [Nat.mul_left_comm k w.wSha256 sha, Nat.mul_left_comm k w.wSha256Calls 2, Nat.mul_comm k w.wEcdsa, Nat.mul_comm k w.wPubkeyParse, Nat.mul_left_comm k w.wFindAndDelete maxScriptSize]

private theorem hash5_bundle (w : CostWeights) (h256 h160 h160B rmd s1 st : Nat) (hh : h160 ≤ h160B) :
    w.wSha256 * (h256 * 552 + h160 * 520) + w.wSha256Calls * (h256 * 2 + h160) +
    w.wRipemd160 * (rmd * maxElementSize + h160 * 32) + w.wRipemd160Calls * (rmd + h160) +
    w.wSha1 * (s1 * maxElementSize) + w.wSha1Calls * s1 + w.wStackCopy * (st * maxStackCopyPerOp) ≤
    h256 * cHash256 w + h160B * cHash160 w + rmd * cRipemd160 w + s1 * cSha1 w + st * cStack w := by
  rw [mul_cHash256, mul_cHash160, mul_cRipemd160, mul_cSha1, mul_cStack]
  rw [Nat.mul_add w.wSha256, Nat.mul_add w.wSha256Calls, Nat.mul_add w.wRipemd160, Nat.mul_add w.wRipemd160Calls]
  have := Nat.mul_le_mul_left w.wSha256 (Nat.mul_le_mul_right 520 hh)
  have := Nat.mul_le_mul_left w.wSha256Calls hh
  have := Nat.mul_le_mul_left w.wRipemd160 (Nat.mul_le_mul_right 32 hh)
  have := Nat.mul_le_mul_left w.wRipemd160Calls hh; omega

theorem foldl_evalAdditivePhi {α : Type} (w : CostWeights) (f : α → Cost) (xs : List α) (init : Cost) :
    Cost.evalAdditivePhi w (xs.foldl (fun acc x => Cost.add acc (f x)) init) =
      Cost.evalAdditivePhi w init + sumNat (fun x => Cost.evalAdditivePhi w (f x)) xs := by
  induction xs generalizing init with
  | nil => simp [sumNat_nil]
  | cons x rest ih => simp only [List.foldl_cons]; rw [ih (Cost.add init (f x)), cost_evalAdditivePhi_add, sumNat_cons]; omega

private theorem foldl_cur_peak {α : Type} (f : α → Cost) (xs : List α) (init : Cost)
    (hcur : init.curAllocBytes = 0) (hfcur : ∀ x ∈ xs, (f x).curAllocBytes = 0) :
    (xs.foldl (fun acc x => Cost.add acc (f x)) init).curAllocBytes = 0 ∧
    (xs.foldl (fun acc x => Cost.add acc (f x)) init).peakAllocBytes =
      max init.peakAllocBytes (maxNat (fun x => (f x).peakAllocBytes) xs) := by
  induction xs generalizing init with
  | nil => simp [maxNat_nil, hcur]
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hcur1 : (Cost.add init (f x)).curAllocBytes = 0 := by have := hfcur x (List.mem_cons_self ..); unfold Cost.add; dsimp only; omega
    have hrec := ih (Cost.add init (f x)) hcur1 (fun y hy => hfcur y (List.mem_cons_of_mem x hy))
    rw [maxNat_cons]; refine ⟨hrec.1, ?_⟩; rw [hrec.2]; unfold Cost.add; dsimp only; rw [hcur, Nat.zero_add]; omega

private theorem evalPhi_le_familyMaxPhi_of_additive (w : CostWeights) {c : Cost}
    {fs : List FamilyBudget} {P : Nat}
    (hadd : Cost.evalAdditivePhi w c ≤ familyMaxAdditivePhi w fs)
    (hcur : c.curAllocBytes = 0) (hpk : c.peakAllocBytes ≤ P)
    (hfpk : ∀ fb ∈ fs, P ≤ fb.cost.peakAllocBytes) (hne : fs ≠ []) :
    Cost.evalPhi w c ≤ familyMaxPhi w fs := by
  rcases maxNat_mem_of_ne_nil (fun fb => Cost.evalAdditivePhi w fb.cost) fs hne with ⟨fb, hmem, heq⟩
  have hphi : Cost.evalPhi w c ≤ Cost.evalPhi w fb.cost := by
    unfold familyMaxAdditivePhi at hadd; rw [heq] at hadd; unfold Cost.evalPhi; rw [hcur, Nat.mul_zero]
    have := Nat.mul_le_mul_left w.wPeakAlloc (Nat.le_trans hpk (hfpk fb hmem)); omega
  exact Nat.le_trans hphi (familyMaxPhi_ge_of_mem w hmem)

theorem weight_partition_phi_bound {α : Type} (w : CostWeights)
    (wt : α → Nat) (costOf : α → Cost) (items : List α)
    (W P : Nat) (hW : 0 < W) (families : List FamilyBudget)
    (hwt : sumNat wt items ≤ W) (hcur : ∀ x ∈ items, (costOf x).curAllocBytes = 0)
    (hpk : ∀ x ∈ items, (costOf x).peakAllocBytes ≤ P)
    (hdom : ∀ x ∈ items, W * Cost.evalAdditivePhi w (costOf x) ≤ wt x * familyMaxAdditivePhi w families)
    (hfpk : ∀ fb ∈ families, P ≤ fb.cost.peakAllocBytes) (hnonempty : families ≠ []) :
    Cost.evalPhi w (items.foldl (fun acc x => Cost.add acc (costOf x)) Cost.zero) ≤ familyMaxPhi w families := by
  have hcp := foldl_cur_peak costOf items Cost.zero rfl hcur
  have hadd := foldl_evalAdditivePhi w costOf items Cost.zero
  have hz : Cost.evalAdditivePhi w Cost.zero = 0 := by unfold Cost.evalAdditivePhi Cost.zero; simp
  rw [hz, Nat.zero_add] at hadd
  have hmul : W * Cost.evalAdditivePhi w (items.foldl (fun acc x => Cost.add acc (costOf x)) Cost.zero) ≤
      W * familyMaxAdditivePhi w families := by
    rw [hadd, ← sumNat_mul_left]
    exact Nat.le_trans (sumNat_mono _ _ items hdom) (by rw [sumNat_mul_right]; exact Nat.mul_le_mul_right _ hwt)
  have hpk_res : (items.foldl (fun acc x => Cost.add acc (costOf x)) Cost.zero).peakAllocBytes ≤ P := by
    rw [hcp.2]; dsimp only [Cost.zero]; rw [Nat.zero_max]; exact maxNat_le _ items P hpk
  exact evalPhi_le_familyMaxPhi_of_additive w (Nat.le_of_mul_le_mul_left hmul hW) hcp.1 hpk_res hfpk hnonempty

private def mkLegFam (name : String) (steps sha calls rmd rmdC s1 s1C ec fad stB peak : Nat) : FamilyBudget :=
  { family := name
    cost := { steps, sha256Bytes := sha, sha256Calls := calls, ripemd160Bytes := rmd, ripemd160Calls := rmdC
              sha1Bytes := s1, sha1Calls := s1C, ecdsaChecks := ec, pubkeyParses := ec
              findAndDeleteBytes := fad, stackCopyBytes := stB, peakAllocBytes := peak } }

private def mkTapFam (name : String) (steps sha calls rmd rmdC s1 s1C sc tw stB peak : Nat) : FamilyBudget :=
  { family := name
    cost := { steps, sha256Bytes := sha, sha256Calls := calls, ripemd160Bytes := rmd, ripemd160Calls := rmdC
              sha1Bytes := s1, sha1Calls := s1C, schnorrChecks := sc, tapTweaks := tw
              pubkeyParses := sc + 2 * tw, stackCopyBytes := stB, peakAllocBytes := peak } }

private def singleInputFamilyBudgetsOf (maxWu maxBase : Nat) (sigPushOnly : Bool)
    (bip54TxCap : Option Nat) : List FamilyBudget :=
  let nonTapOps := if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript
  let schnorrCap := maxWu / tapscriptWeightPerSig
  let tapRem := maxWu - schnorrCap
  let preSha := maxBase + 96 + 10011
  let tapSetupSha := 193 + 4 * maxWu + maxBase
  let baseStepsLeg := (if sigPushOnly then 202 else 403) + 2 * maxScriptSize + 45 + 2 * maxBase
  let baseStepsTap := 2 * maxWu + 35
  let baseStackLeg := maxScriptSize + 82 + maxBase
  let baseStackTap := maxWu + 34
  let peakCap := singleInputPeakCapBound maxWu
  let legName := if bip54TxCap.isSome then "legacy_bare_bip54_sig" else "legacy_bare_sig"
  let legSha := match bip54TxCap with
    | none => preSha + 520 + nonTapOps * (maxBase + 10075)
    | some cap => preSha + 520 + min nonTapOps cap * (maxBase + 10039) + nonTapOps * 36
  [ mkLegFam legName baseStepsLeg legSha (8 + 1 + nonTapOps * 2) 32 1 0 0 nonTapOps (nonTapOps * maxScriptSize) baseStackLeg peakCap,
    mkLegFam "legacy_bare_hash256" baseStepsLeg (preSha + 520 + nonTapOps * 552) (8 + 1 + nonTapOps * 2) 32 1 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_hash160" baseStepsLeg (preSha + 520 + nonTapOps * 520) (8 + 1 + nonTapOps) (32 + nonTapOps * 32) (1 + nonTapOps) 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_ripemd160" baseStepsLeg (preSha + 520) (8 + 1) (32 + nonTapOps * maxElementSize) (1 + nonTapOps) 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_sha1" baseStepsLeg (preSha + 520) (8 + 1) 32 1 (nonTapOps * maxElementSize) nonTapOps 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_stackcopy" baseStepsLeg (preSha + 520) (8 + 1) 32 1 0 0 0 0 (nonTapOps * maxStackCopyPerOp + baseStackLeg) peakCap,
    mkLegFam "p2wsh_sig" baseStepsLeg (preSha + maxWu + 520 + maxOpsPerScript * (maxBase + 10259)) (8 + 1 + 1 + maxOpsPerScript * 4) 32 1 0 0 maxOpsPerScript 0 baseStackLeg peakCap,
    mkLegFam "p2wsh_hash256" baseStepsLeg (preSha + maxWu + 520 + maxOpsPerScript * 552) (8 + 1 + 1 + maxOpsPerScript * 2) 32 1 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "p2wsh_hash160" baseStepsLeg (preSha + maxWu + 520 + maxOpsPerScript * 520) (8 + 1 + 1 + maxOpsPerScript) (32 + maxOpsPerScript * 32) (1 + maxOpsPerScript) 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "p2wsh_ripemd160" baseStepsLeg (preSha + maxWu + 520) (8 + 1 + 1) (32 + maxOpsPerScript * maxElementSize) (1 + maxOpsPerScript) 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "p2wsh_sha1" baseStepsLeg (preSha + maxWu + 520) (8 + 1 + 1) 32 1 (maxOpsPerScript * maxElementSize) maxOpsPerScript 0 0 baseStackLeg peakCap,
    mkLegFam "p2wsh_stackcopy" baseStepsLeg (preSha + maxWu + 520) (8 + 1 + 1) 32 1 0 0 0 0 (maxOpsPerScript * maxStackCopyPerOp + baseStackLeg) peakCap,
    mkTapFam "tapscript_schnorr_hash256" baseStepsTap (preSha + tapSetupSha + schnorrCap * 340 + tapRem * 552) (8 + 131 + schnorrCap * 2 + tapRem * 2) 0 0 0 0 schnorrCap 1 baseStackTap peakCap,
    mkTapFam "tapscript_schnorr_hash160" baseStepsTap (preSha + tapSetupSha + schnorrCap * 340 + tapRem * 520) (8 + 131 + schnorrCap * 2 + tapRem) (tapRem * 32) tapRem 0 0 schnorrCap 1 baseStackTap peakCap,
    mkTapFam "tapscript_schnorr_ripemd160" baseStepsTap (preSha + tapSetupSha + schnorrCap * 340) (8 + 131 + schnorrCap * 2) (tapRem * maxElementSize) tapRem 0 0 schnorrCap 1 baseStackTap peakCap,
    mkTapFam "tapscript_schnorr_sha1" baseStepsTap (preSha + tapSetupSha + schnorrCap * 340) (8 + 131 + schnorrCap * 2) 0 0 (tapRem * maxElementSize) tapRem schnorrCap 1 baseStackTap peakCap,
    mkTapFam "tapscript_schnorr_stackcopy" baseStepsTap (preSha + tapSetupSha + schnorrCap * 340) (8 + 131 + schnorrCap * 2) 0 0 0 0 schnorrCap 1 (tapRem * maxStackCopyPerOp + baseStackTap) peakCap,
    mkTapFam "tapscript_hash256" baseStepsTap (preSha + tapSetupSha + maxWu * 552) (8 + 131 + maxWu * 2) 0 0 0 0 0 1 baseStackTap peakCap,
    mkTapFam "tapscript_hash160" baseStepsTap (preSha + tapSetupSha + maxWu * 520) (8 + 131 + maxWu) (maxWu * 32) maxWu 0 0 0 1 baseStackTap peakCap,
    mkTapFam "tapscript_ripemd160" baseStepsTap (preSha + tapSetupSha) (8 + 131) (maxWu * maxElementSize) maxWu 0 0 0 1 baseStackTap peakCap,
    mkTapFam "tapscript_sha1" baseStepsTap (preSha + tapSetupSha) (8 + 131) 0 0 (maxWu * maxElementSize) maxWu 0 1 baseStackTap peakCap,
    mkTapFam "tapscript_stackcopy" baseStepsTap (preSha + tapSetupSha) (8 + 131) 0 0 0 0 0 1 (maxWu * maxStackCopyPerOp + baseStackTap) peakCap ]

private theorem singleInputFamilyBudgetsOf_len (maxWu maxBase : Nat) (sigPushOnly : Bool)
    (bip54TxCap : Option Nat) : (singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly bip54TxCap).length = 22 := rfl

def coupledSingleInputFamilyBudgets (maxWu maxBase : Nat) (sigPushOnly : Bool) : List FamilyBudget :=
  singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly none

def coupledSingleInputBip54FamilyBudgets (maxWu maxBase bip54TxCap : Nat) (sigPushOnly : Bool) : List FamilyBudget :=
  singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly (some bip54TxCap)

private theorem inp_steps_stack_single_tap (sigPushOnly : Bool) (maxWu : Nat) (inp : CoupledInputSpec)
    (hts : inp.isTapscript = true) (hwit : inp.witBytes ≤ maxWu)
    (hst : inp.steps ≤ inp.baseStepBound sigPushOnly) (hscB : inp.stackCopyBytes ≤ inp.stackCopyCap sigPushOnly) :
    inp.steps ≤ 2 * maxWu + 35 ∧ inp.stackCopyBytes ≤ inp.stackCopyOps * maxStackCopyPerOp + (maxWu + 34) := by
  unfold CoupledInputSpec.baseStepBound at hst
  unfold CoupledInputSpec.stackCopyCap at hscB; rw [hts] at hst hscB; simp only [↓reduceIte] at hst hscB; omega

private theorem inp_steps_stack_single_nonTap (sigPushOnly : Bool) (maxBase : Nat) (inp : CoupledInputSpec)
    (hts : inp.isTapscript = false) (hbase : inp.baseBytes ≤ maxBase)
    (hst : inp.steps ≤ inp.baseStepBound sigPushOnly) (hscB : inp.stackCopyBytes ≤ inp.stackCopyCap sigPushOnly) :
    inp.steps ≤ (if sigPushOnly then 202 else 403) + 2 * maxScriptSize + 45 + 2 * maxBase ∧
    inp.stackCopyBytes ≤ inp.stackCopyOps * maxStackCopyPerOp + (maxScriptSize + 82 + maxBase) := by
  unfold CoupledInputSpec.baseStepBound at hst
  unfold CoupledInputSpec.nonPushOpBound maxOpsPerScript minInputBaseBytes at hst
  unfold CoupledInputSpec.stackCopyCap at hscB
  rw [hts] at hst hscB; cases hp2 : inp.isP2sh <;> cases sigPushOnly <;> simp only [hp2, ↓reduceIte, Bool.false_eq_true] at hst hscB ⊢ <;> omega

private theorem singleInput_family_phi_core (w : CostWeights) (maxWu maxBase : Nat)
    (sigPushOnly : Bool) (bip54TxCap : Option Nat) (txBaseBytes : Nat) (inp : CoupledInputSpec)
    (htx : txBaseBytes ≤ maxBase)
    (hcap : ∀ c, bip54TxCap = some c → (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) ≤ c)
    (hv : inp.SingleInputValid maxWu maxBase sigPushOnly) :
    Cost.evalPhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
      familyMaxPhi w (singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly bip54TxCap) := by
  rcases hv with ⟨hval, hbase, hwit, hwt, hsout, htapOnly, hw0Only, hlegOnly⟩
  rcases hval with ⟨_, _, _, _, hlegw0, _, hsc50, htap1, _, _, _, _, _, hst, hscB, _, hscLen, _, hpk_in⟩
  have hcs3 := compactSizeLen_le_3 hscLen
  have hcur : (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)).curAllocBytes = 0 := rfl
  have hpk : (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)).peakAllocBytes ≤ singleInputPeakCapBound maxWu := by
    unfold Cost.add CoupledInputSpec.toCost; dsimp only; rw [Nat.zero_add, Nat.zero_max]
    exact Nat.le_trans hpk_in (singleInputPeakCapBound_mono hwit)
  have hfpk : ∀ fb ∈ singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly bip54TxCap,
      singleInputPeakCapBound maxWu ≤ fb.cost.peakAllocBytes := by
    intro fb hfb; unfold singleInputFamilyBudgetsOf at hfb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hfb
    rcases hfb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
  apply evalPhi_le_familyMaxPhi_of_additive w _ hcur hpk hfpk (by unfold singleInputFamilyBudgetsOf; exact List.cons_ne_nil _ _)
  have hidx : ∀ (i : Nat) (hi : i < 22),
      Cost.evalAdditivePhi w ((singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly bip54TxCap)[i]'(by rw [singleInputFamilyBudgetsOf_len]; exact hi)).cost ≤
      familyMaxAdditivePhi w (singleInputFamilyBudgetsOf maxWu maxBase sigPushOnly bip54TxCap) :=
    fun i hi => familyMaxAdditivePhi_ge_idx w _ i (by rw [singleInputFamilyBudgetsOf_len]; exact hi)
  let preSha := maxBase + 96 + 10011
  cases hts : inp.isTapscript with
  | true =>
    rcases htapOnly hts with ⟨hec0, hleg0, hw00, hfd0, _, hpart⟩
    rcases inp_steps_stack_single_tap sigPushOnly maxWu inp hts hwit hst hscB with ⟨hsteps_le, hstack_le⟩
    have hsc_cap : inp.schnorrChecks ≤ maxWu / tapscriptWeightPerSig :=
      nat_le_div_of_mul_le (by decide : 0 < tapscriptWeightPerSig) (Nat.le_trans hsc50 hwt)
    have hsc_le_wu : maxWu / tapscriptWeightPerSig ≤ maxWu := Nat.div_le_self maxWu 50
    let schnorrCap := maxWu / tapscriptWeightPerSig
    let tapRem := maxWu - schnorrCap
    let tapSetupSha := 193 + 4 * maxWu + maxBase
    let fixedTap := w.wSteps * (2 * maxWu + 35) + w.wSha256 * (preSha + tapSetupSha) +
      w.wSha256Calls * (8 + 131) + w.wTapTweak * 1 + w.wPubkeyParse * 2 + w.wStackCopy * (maxWu + 34)
    have hadd_le : Cost.evalAdditivePhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
        fixedTap + inp.schnorrChecks * cSchnorr w +
          (inp.hashOps * cHash256 w + inp.hash160Ops * cHash160 w + inp.ripemd160Ops * cRipemd160 w +
           inp.sha1Ops * cSha1 w + inp.stackCopyOps * cStack w) := by
      unfold Cost.evalAdditivePhi Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
      dsimp only; rw [hec0, hleg0, hw00, hfd0, hts]; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, ↓reduceIte]
      have hsout_le : (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) ≤ maxBase := by split <;> omega
      have hb := hash5_bundle w inp.hashOps inp.hash160Ops inp.hash160Ops inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps (Nat.le_refl _)
      have m_st := Nat.mul_le_mul_left w.wSteps hsteps_le
      have m_scb := Nat.mul_le_mul_left w.wStackCopy hstack_le
      have m_sha := Nat.mul_le_mul_left w.wSha256 (show txBaseBytes + 96 + 10011 + (inp.schnorrChecks * 340 + (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) + (193 + 4 * inp.witBytes) + inp.hashOps * 552 + inp.hash160Ops * 520) ≤ (preSha + tapSetupSha) + inp.schnorrChecks * 340 + (inp.hashOps * 552 + inp.hash160Ops * 520) by dsimp only [preSha, tapSetupSha]; omega)
      have m_shac := Nat.mul_le_mul_left w.wSha256Calls (show 8 + (inp.schnorrChecks * 2 + 131 + inp.hashOps * 2 + inp.hash160Ops) ≤ (8 + 131) + inp.schnorrChecks * 2 + (inp.hashOps * 2 + inp.hash160Ops) by omega)
      have m_tw := Nat.mul_le_mul_left w.wTapTweak htap1
      have m_pk := Nat.mul_le_mul_left w.wPubkeyParse (show inp.schnorrChecks + 2 * inp.tapTweaks ≤ inp.schnorrChecks + 2 by omega)
      rw [mul_cSchnorr]; dsimp only [fixedTap]
      rw [Nat.mul_add w.wStackCopy] at m_scb
      rw [Nat.mul_add w.wSha256 (preSha + tapSetupSha + _), Nat.mul_add w.wSha256 (preSha + tapSetupSha)] at m_sha
      rw [Nat.mul_add w.wSha256Calls (8 + 131 + _), Nat.mul_add w.wSha256Calls (8 + 131)] at m_shac
      rw [Nat.mul_add w.wPubkeyParse inp.schnorrChecks 2] at m_pk; omega
    let bRest := inp.hashOps + inp.hash160Ops + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps
    let c_rest := max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w))))
    have hsim5 := simplex5_bound (K := bRest) (wA := cHash256 w) (wB := cHash160 w) (wC := cRipemd160 w) (wD := cSha1 w) (wE := cStack w) (Nat.le_refl bRest)
    have hcapB := simplex_capped_bound inp.schnorrChecks bRest schnorrCap maxWu (cSchnorr w) c_rest hsc_cap hsc_le_wu (by dsimp only [bRest]; omega)
    have htot : Cost.evalAdditivePhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
        max (fixedTap + maxWu * c_rest) ((fixedTap + schnorrCap * cSchnorr w) + tapRem * c_rest) := by
      have h1 := Nat.le_trans (Nat.add_le_add_left hsim5 _) hcapB; dsimp only [tapRem]; omega
    refine Nat.le_trans htot (Nat.max_le.mpr ⟨?_, ?_⟩)
    · apply fixed_add_mul_max5_le
      · refine Nat.le_trans ?_ (hidx 17 (by decide)); rw [mul_cHash256]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 18 (by decide)); rw [mul_cHash160]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 19 (by decide)); rw [mul_cRipemd160]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 20 (by decide)); rw [mul_cSha1]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 21 (by decide)); rw [mul_cStack]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha]; simp only [Nat.mul_add]; omega
    · apply fixed_add_mul_max5_le
      · refine Nat.le_trans ?_ (hidx 12 (by decide)); rw [mul_cSchnorr, mul_cHash256]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha, schnorrCap, tapRem]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 13 (by decide)); rw [mul_cSchnorr, mul_cHash160]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha, schnorrCap, tapRem]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 14 (by decide)); rw [mul_cSchnorr, mul_cRipemd160]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha, schnorrCap, tapRem]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 15 (by decide)); rw [mul_cSchnorr, mul_cSha1]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha, schnorrCap, tapRem]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 16 (by decide)); rw [mul_cSchnorr, mul_cStack]; unfold singleInputFamilyBudgetsOf mkTapFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add]; dsimp only [fixedTap, preSha, tapSetupSha, schnorrCap, tapRem]; simp only [Nat.mul_add]; omega
  | false =>
    rcases inp_steps_stack_single_nonTap sigPushOnly maxBase inp hts hbase hst hscB with ⟨hsteps_le, hstack_le⟩
    let nonTapOps := if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript
    let baseStepsLeg := (if sigPushOnly then 202 else 403) + 2 * maxScriptSize + 45 + 2 * maxBase
    let baseStackLeg := maxScriptSize + 82 + maxBase
    cases hw0 : inp.isWitnessV0 with
    | true =>
      rcases hw0Only hw0 with ⟨_, _, hleg0, hsc0, htap0, hfd0, hpart, _, _⟩
      have hw0_le : inp.uncachedWitV0SigHashes ≤ inp.ecdsaChecks := by omega
      let h160' := inp.hash160Ops - (if inp.isP2sh then 1 else 0)
      have hh160_le : inp.hash160Ops ≤ h160' + 1 := p2sh_sub_le inp.hash160Ops inp.isP2sh
      let fixedW0 := w.wSteps * baseStepsLeg + w.wSha256 * (preSha + maxWu + 520) +
        w.wSha256Calls * (8 + 1 + 1) + w.wRipemd160 * 32 + w.wRipemd160Calls + w.wStackCopy * baseStackLeg
      have hadd_le : Cost.evalAdditivePhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
          fixedW0 + inp.ecdsaChecks * cWitV0 w (maxBase + 10259) + inp.hashOps * cHash256 w +
          h160' * cHash160 w + inp.ripemd160Ops * cRipemd160 w + inp.sha1Ops * cSha1 w + inp.stackCopyOps * cStack w := by
        unfold Cost.evalAdditivePhi Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
        dsimp only; rw [hleg0, hsc0, htap0, hfd0, hts, hw0]
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
        have hmul_w0 := Nat.mul_le_mul hw0_le (show 188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes ≤ maxBase + 10223 by unfold maxScriptSize at hscLen; omega)
        have hdist : inp.ecdsaChecks * (maxBase + 10259) = inp.ecdsaChecks * (maxBase + 10223) + inp.ecdsaChecks * 36 := by rw [← Nat.mul_add]
        have hb := hash5_bundle w inp.hashOps inp.hash160Ops (h160' + 1) inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps hh160_le
        rw [Nat.add_mul h160' 1, Nat.one_mul] at hb
        have m_st := Nat.mul_le_mul_left w.wSteps hsteps_le
        have m_scb := Nat.mul_le_mul_left w.wStackCopy hstack_le
        have m_sha := Nat.mul_le_mul_left w.wSha256 (show txBaseBytes + 96 + 10011 + (inp.ecdsaChecks * 36 + inp.uncachedWitV0SigHashes * (188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes) + inp.witBytes + inp.hashOps * 552 + inp.hash160Ops * 520) ≤ (preSha + maxWu) + inp.ecdsaChecks * (maxBase + 10259) + (inp.hashOps * 552 + inp.hash160Ops * 520) by dsimp only [preSha]; omega)
        have m_shac := Nat.mul_le_mul_left w.wSha256Calls (show 8 + (inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1 + inp.hashOps * 2 + inp.hash160Ops) ≤ (8 + 1) + inp.ecdsaChecks * 4 + (inp.hashOps * 2 + inp.hash160Ops) by omega)
        rw [mul_cWitV0]; dsimp only [fixedW0, baseStepsLeg, baseStackLeg]
        have hc160_def : cHash160 w = w.wSha256 * 520 + w.wSha256Calls + w.wRipemd160 * 32 + w.wRipemd160Calls := rfl
        rw [Nat.mul_add w.wStackCopy] at m_scb
        rw [Nat.mul_add w.wSha256 (preSha + maxWu + _), Nat.mul_add w.wSha256 (preSha + maxWu)] at m_sha
        rw [Nat.mul_add w.wSha256Calls (8 + 1 + _), Nat.mul_add w.wSha256Calls (8 + 1)] at m_shac
        rw [Nat.mul_add w.wSha256 (preSha + maxWu) 520, Nat.mul_add w.wSha256Calls (8 + 1) 1]; omega
      have hsim := simplex6_bound (a := inp.ecdsaChecks) (b := inp.hashOps) (c := h160') (d := inp.ripemd160Ops) (e := inp.sha1Ops) (f := inp.stackCopyOps)
        (K := maxOpsPerScript) (wA := cWitV0 w (maxBase + 10259)) (wB := cHash256 w) (wC := cHash160 w) (wD := cRipemd160 w) (wE := cSha1 w) (wF := cStack w) hpart
      have htot : Cost.evalAdditivePhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
          fixedW0 + maxOpsPerScript * max (cWitV0 w (maxBase + 10259)) (max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w))))) := by omega
      refine Nat.le_trans htot (fixed_add_mul_max6_le ?_ ?_ ?_ ?_ ?_ ?_)
      · refine Nat.le_trans ?_ (hidx 6 (by decide)); rw [mul_cWitV0]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedW0, preSha, baseStepsLeg, baseStackLeg]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 7 (by decide)); rw [mul_cHash256]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedW0, preSha, baseStepsLeg, baseStackLeg]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 8 (by decide)); rw [mul_cHash160]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedW0, preSha, baseStepsLeg, baseStackLeg]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 9 (by decide)); rw [mul_cRipemd160]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedW0, preSha, baseStepsLeg, baseStackLeg]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 10 (by decide)); rw [mul_cSha1]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedW0, preSha, baseStepsLeg, baseStackLeg]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 11 (by decide)); rw [mul_cStack]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedW0, preSha, baseStepsLeg, baseStackLeg]; simp only [Nat.mul_add]; omega
    | false =>
      rcases hlegOnly hts hw0 with ⟨hw00, hsc0, htap0, _, hpart, _⟩
      have hleg_ec : inp.uncachedLegacySigHashes ≤ inp.ecdsaChecks := by omega
      let sigOps := max inp.ecdsaChecks inp.findAndDeleteSigs
      let h160' := inp.hash160Ops - (if inp.isP2sh then 1 else 0)
      have hh160_le : inp.hash160Ops ≤ h160' + 1 := p2sh_sub_le inp.hash160Ops inp.isP2sh
      have hpart_le : sigOps + inp.hashOps + h160' + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ nonTapOps := by
        dsimp only [sigOps, h160', nonTapOps]; cases sigPushOnly <;> cases hp2 : inp.isP2sh <;> simp only [hp2, Bool.true_or, Bool.false_or, ↓reduceIte, Bool.false_eq_true] at hpart ⊢ <;> omega
      let fixedLeg := w.wSteps * baseStepsLeg + w.wSha256 * (preSha + 520) + w.wSha256Calls * (8 + 1) +
        w.wRipemd160 * 32 + w.wRipemd160Calls + w.wStackCopy * baseStackLeg
      have hadd_le : Cost.evalAdditivePhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
          fixedLeg + sigOps * cLeg w (maxBase + 10075) + inp.hashOps * cHash256 w +
          h160' * cHash160 w + inp.ripemd160Ops * cRipemd160 w + inp.sha1Ops * cSha1 w + inp.stackCopyOps * cStack w := by
        unfold Cost.evalAdditivePhi Cost.add CoupledInputSpec.toCost CoupledInputSpec.sha256Cost CoupledInputSpec.sha256CallsCost
        dsimp only; rw [hw00, hsc0, htap0, hts, hw0]
        simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, Nat.lt_irrefl]
        have hec_le : inp.ecdsaChecks ≤ sigOps := Nat.le_max_left _ _
        have hfd_le : inp.findAndDeleteSigs ≤ sigOps := Nat.le_max_right _ _
        have hmul_leg := Nat.mul_le_mul (Nat.le_trans hleg_ec hec_le) (show txBaseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36 ≤ maxBase + 10039 by unfold maxScriptSize at hscLen; omega)
        have hdist : sigOps * (maxBase + 10075) = sigOps * (maxBase + 10039) + sigOps * 36 := by rw [← Nat.mul_add]
        have hb := hash5_bundle w inp.hashOps inp.hash160Ops (h160' + 1) inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps hh160_le
        rw [Nat.add_mul h160' 1, Nat.one_mul] at hb
        have m_st := Nat.mul_le_mul_left w.wSteps hsteps_le
        have m_scb := Nat.mul_le_mul_left w.wStackCopy hstack_le
        have m_sha := Nat.mul_le_mul_left w.wSha256 (show txBaseBytes + 96 + 10011 + (inp.uncachedLegacySigHashes * (txBaseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36) + inp.ecdsaChecks * 36 + inp.hashOps * 552 + inp.hash160Ops * 520) ≤ preSha + sigOps * (maxBase + 10075) + (inp.hashOps * 552 + inp.hash160Ops * 520) by dsimp only [preSha]; have := Nat.mul_le_mul_right 36 hec_le; omega)
        have m_shac := Nat.mul_le_mul_left w.wSha256Calls (show 8 + (inp.ecdsaChecks * 2 + inp.hashOps * 2 + inp.hash160Ops) ≤ 8 + sigOps * 2 + (inp.hashOps * 2 + inp.hash160Ops) by omega)
        have m_ec := Nat.mul_le_mul_left w.wEcdsa hec_le
        have m_pk := Nat.mul_le_mul_left w.wPubkeyParse hec_le
        have m_fd := Nat.mul_le_mul_left w.wFindAndDelete (Nat.mul_le_mul hfd_le hscLen)
        rw [mul_cLeg]; dsimp only [fixedLeg, baseStepsLeg, baseStackLeg]
        have hc160_def : cHash160 w = w.wSha256 * 520 + w.wSha256Calls + w.wRipemd160 * 32 + w.wRipemd160Calls := rfl
        rw [Nat.mul_add w.wStackCopy] at m_scb
        rw [Nat.mul_add w.wSha256 (preSha + _), Nat.mul_add w.wSha256 preSha] at m_sha
        rw [Nat.mul_add w.wSha256Calls (8 + _), Nat.mul_add w.wSha256Calls 8 (sigOps * 2)] at m_shac
        rw [Nat.mul_add w.wSha256 preSha 520, Nat.mul_add w.wSha256Calls 8 1]; omega
      have hsim := simplex6_bound (a := sigOps) (b := inp.hashOps) (c := h160') (d := inp.ripemd160Ops) (e := inp.sha1Ops) (f := inp.stackCopyOps)
        (K := nonTapOps) (wA := cLeg w (maxBase + 10075)) (wB := cHash256 w) (wC := cHash160 w) (wD := cRipemd160 w) (wE := cSha1 w) (wF := cStack w) hpart_le
      have htot : Cost.evalAdditivePhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
          fixedLeg + nonTapOps * max (cLeg w (maxBase + 10075)) (max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w))))) := by omega
      refine Nat.le_trans htot (fixed_add_mul_max6_le ?_ ?_ ?_ ?_ ?_ ?_)
      · refine Nat.le_trans ?_ (hidx 0 (by decide))
        have hleg_sha : (match bip54TxCap with | none => preSha + 520 + nonTapOps * (maxBase + 10075) | some cap => preSha + 520 + min nonTapOps cap * (maxBase + 10039) + nonTapOps * 36) =
            preSha + 520 + nonTapOps * (maxBase + 10075) := by
          cases bip54TxCap with
          | none => rfl
          | some cap =>
            dsimp only [nonTapOps]; rw [Nat.min_eq_left (hcap cap rfl)]
            have h1 : (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * (maxBase + 10075) = (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * (maxBase + 10039) + (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) * 36 := by rw [← Nat.mul_add]
            omega
        rw [mul_cLeg]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
        dsimp only [fixedLeg, preSha, baseStepsLeg, baseStackLeg, nonTapOps] at hleg_sha ⊢; rw [hleg_sha]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 1 (by decide)); rw [mul_cHash256]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedLeg, preSha, baseStepsLeg, baseStackLeg, nonTapOps]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 2 (by decide)); rw [mul_cHash160]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedLeg, preSha, baseStepsLeg, baseStackLeg, nonTapOps]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 3 (by decide)); rw [mul_cRipemd160]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedLeg, preSha, baseStepsLeg, baseStackLeg, nonTapOps]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 4 (by decide)); rw [mul_cSha1]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedLeg, preSha, baseStepsLeg, baseStackLeg, nonTapOps]; simp only [Nat.mul_add]; omega
      · refine Nat.le_trans ?_ (hidx 5 (by decide)); rw [mul_cStack]; unfold singleInputFamilyBudgetsOf mkLegFam Cost.evalAdditivePhi
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add, Nat.mul_one]; dsimp only [fixedLeg, preSha, baseStepsLeg, baseStackLeg, nonTapOps]; simp only [Nat.mul_add]; omega

theorem coupledSingleInput_family_phi_bound (w : CostWeights) (maxWu maxBase : Nat)
    (sigPushOnly : Bool) (txBaseBytes : Nat) (inp : CoupledInputSpec)
    (htx : txBaseBytes ≤ maxBase) (hv : inp.SingleInputValid maxWu maxBase sigPushOnly) :
    Cost.evalPhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
      familyMaxPhi w (coupledSingleInputFamilyBudgets maxWu maxBase sigPushOnly) :=
  singleInput_family_phi_core w maxWu maxBase sigPushOnly none txBaseBytes inp htx (fun _ h => by cases h) hv

theorem coupledSingleInput_bip54_family_phi_bound (w : CostWeights) (maxWu maxBase bip54TxCap : Nat)
    (sigPushOnly : Bool) (txBaseBytes : Nat) (inp : CoupledInputSpec)
    (htx : txBaseBytes ≤ maxBase) (hcap : (if sigPushOnly then maxOpsPerScript else 2 * maxOpsPerScript) ≤ bip54TxCap)
    (hv : inp.SingleInputValid maxWu maxBase sigPushOnly) :
    Cost.evalPhi w (Cost.add { sha256Bytes := txBaseBytes + 96 + 10011, sha256Calls := 8 } (inp.toCost txBaseBytes)) ≤
      familyMaxPhi w (coupledSingleInputBip54FamilyBudgets maxWu maxBase bip54TxCap sigPushOnly) :=
  singleInput_family_phi_core w maxWu maxBase sigPushOnly (some bip54TxCap) txBaseBytes inp htx
    (fun _ h => by injection h with heq; subst heq; exact hcap) hv

private def blockTapFams (p : BudgetParams) : List FamilyBudget :=
  let baseStepsTap := ceilDiv (35 * p.maxWu) 164 + 2 * p.maxWu
  let baseStackTap := ceilDiv (34 * p.maxWu) 164 + p.maxWu
  let schnorrMax := ceilDiv p.maxWu tapscriptWeightPerSig
  let tapTweakMax := ceilDiv p.maxWu minTapscriptInputWu
  let preSha := ceilDiv ((203 + p.bip54TxCap.getD 0) * p.maxWu) 4 + ceilDiv (10107 * p.maxWu) 164
  let preCalls := ceilDiv (8 * p.maxWu) 164
  let peakCap := blockPeakCapBound p.maxWu
  let tapSha := preSha + schnorrMax * 340 + ceilDiv (193 * p.maxWu) 164 + 4 * p.maxWu
  let tapCalls := preCalls + schnorrMax * 2 + ceilDiv (131 * p.maxWu) 164
  [ mkTapFam "tapscript_hash256" baseStepsTap (tapSha + p.maxWu * 552) (tapCalls + p.maxWu * 2) 0 0 0 0 schnorrMax tapTweakMax baseStackTap peakCap,
    mkTapFam "tapscript_hash160" baseStepsTap (tapSha + p.maxWu * 520) (tapCalls + p.maxWu) (p.maxWu * 32) p.maxWu 0 0 schnorrMax tapTweakMax baseStackTap peakCap,
    mkTapFam "tapscript_ripemd160" baseStepsTap tapSha tapCalls (p.maxWu * maxElementSize) p.maxWu 0 0 schnorrMax tapTweakMax baseStackTap peakCap,
    mkTapFam "tapscript_sha1" baseStepsTap tapSha tapCalls 0 0 (p.maxWu * maxElementSize) p.maxWu schnorrMax tapTweakMax baseStackTap peakCap,
    mkTapFam "tapscript_stackcopy" baseStepsTap tapSha tapCalls 0 0 0 0 schnorrMax tapTweakMax (p.maxWu * maxStackCopyPerOp + baseStackTap) peakCap ]

private def blockGenFams (p : BudgetParams) : List FamilyBudget :=
  let inputsMax := ceilDiv p.maxWu 164
  let ops201 := ceilDiv (maxOpsPerScript * p.maxWu) 164
  let baseStepsLeg := ceilDiv (20247 * p.maxWu) 164
  let baseStackLeg := ceilDiv (10082 * p.maxWu) 164
  let legacyTxMul := p.bip54TxCap.getD 0
  let preSha := ceilDiv ((203 + legacyTxMul) * p.maxWu) 4 + ceilDiv (10107 * p.maxWu) 164
  let preCalls := ceilDiv (8 * p.maxWu) 164
  let peakCap := blockPeakCapBound p.maxWu
  let legName := if p.bip54TxCap.isSome then "legacy_bare_bip54" else "legacy_bare"
  let legShaPerOp := (if legacyTxMul = 0 then p.maxBase else 0) + 10075
  let p2shSha := preSha + inputsMax * 520
  let p2shCalls := preCalls + inputsMax + inputsMax
  let p2shRmd := inputsMax * 32
  [ mkLegFam legName baseStepsLeg (p2shSha + ops201 * legShaPerOp) (preCalls + inputsMax + ops201 * 2) p2shRmd inputsMax 0 0 ops201 (ops201 * maxScriptSize) baseStackLeg peakCap,
    mkLegFam "legacy_bare_hash256" baseStepsLeg (p2shSha + ops201 * 552) (p2shCalls + ops201 * 2) p2shRmd inputsMax 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_hash160" baseStepsLeg (p2shSha + ops201 * 520) (p2shCalls + ops201) (p2shRmd + ops201 * 32) (inputsMax + ops201) 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_ripemd160" baseStepsLeg p2shSha p2shCalls (p2shRmd + ops201 * maxElementSize) (inputsMax + ops201) 0 0 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_sha1" baseStepsLeg p2shSha p2shCalls p2shRmd inputsMax (ops201 * maxElementSize) ops201 0 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_stackcopy" baseStepsLeg p2shSha p2shCalls p2shRmd inputsMax 0 0 0 0 (ops201 * maxStackCopyPerOp + baseStackLeg) peakCap,
    mkLegFam "p2wsh" baseStepsLeg (p2shSha + ops201 * 10259) (p2shCalls + ops201 * 4) p2shRmd inputsMax 0 0 ops201 0 baseStackLeg peakCap ]

private def blockStdFams (p : BudgetParams) : List FamilyBudget :=
  let inputsMax := ceilDiv p.maxWu 164
  let ops201 := ceilDiv (maxOpsPerScript * p.maxWu) 164
  let baseStepsLeg := ceilDiv (20247 * p.maxWu) 164
  let baseStackLeg := ceilDiv (10082 * p.maxWu) 164
  let preSha := ceilDiv ((203 + p.bip54TxCap.getD 0) * p.maxWu) 4 + ceilDiv (10107 * p.maxWu) 164
  let preCalls := ceilDiv (8 * p.maxWu) 164
  let peakCap := blockPeakCapBound p.maxWu
  let ecdsaStd := ceilDiv (maxOpsPerScript * p.maxWu) 437
  let stdSha := preSha + inputsMax * 520 + ceilDiv p.maxWu 292 * (p.maxBase + 10039) + ecdsaStd * 36
  let stdCalls := preCalls + inputsMax + ecdsaStd * 2 + ceilDiv p.maxWu 72 * 2 + inputsMax
  let p2shRmd := inputsMax * 32
  [ mkLegFam "legacy_bare_std_fad" baseStepsLeg stdSha stdCalls p2shRmd inputsMax 0 0 ecdsaStd (ops201 * maxScriptSize) baseStackLeg peakCap,
    mkLegFam "legacy_bare_std_hash256" baseStepsLeg (stdSha + ops201 * 552) (stdCalls + ops201 * 2) p2shRmd inputsMax 0 0 ecdsaStd 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_std_hash160" baseStepsLeg (stdSha + ops201 * 520) (stdCalls + ops201) (p2shRmd + ops201 * 32) (inputsMax + ops201) 0 0 ecdsaStd 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_std_ripemd160" baseStepsLeg stdSha stdCalls (p2shRmd + ops201 * maxElementSize) (inputsMax + ops201) 0 0 ecdsaStd 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_std_sha1" baseStepsLeg stdSha stdCalls p2shRmd inputsMax (ops201 * maxElementSize) ops201 ecdsaStd 0 baseStackLeg peakCap,
    mkLegFam "legacy_bare_std_stackcopy" baseStepsLeg stdSha stdCalls p2shRmd inputsMax 0 0 ecdsaStd 0 (ops201 * maxStackCopyPerOp + baseStackLeg) peakCap ]

def blockFamilyBudgets (p : BudgetParams) : List FamilyBudget :=
  (if p.stdPolicy then blockStdFams p else blockGenFams p) ++ blockTapFams p

def coupledBlockFamilyBudgets (maxWu maxBase maxSigOpsCost : Nat) : List FamilyBudget :=
  blockFamilyBudgets { maxWu, maxBase, maxSigOpsCost, sigPushOnly := false, bip54TxCap := none, stdPolicy := false }

def coupledBlockBip54FamilyBudgets (maxWu maxBase maxSigOpsCost bip54TxCap : Nat) : List FamilyBudget :=
  blockFamilyBudgets { maxWu, maxBase, maxSigOpsCost, sigPushOnly := false, bip54TxCap := some bip54TxCap, stdPolicy := false }

def coupledBlockStdPolicyFamilyBudgets (maxWu maxBase maxSigOpsCost : Nat) : List FamilyBudget :=
  blockFamilyBudgets { maxWu, maxBase, maxSigOpsCost, sigPushOnly := true, bip54TxCap := none, stdPolicy := true }

private theorem tx_sumWeight_le (sigPushOnly : Bool) (tx : CoupledTxSpec) (hv : tx.Valid sigPushOnly) :
    sumNat CoupledInputSpec.weightWu tx.inputs ≤ tx.weightWu := by
  rcases hv with ⟨_, _, hbase, hwit, _, _⟩
  have : sumNat CoupledInputSpec.weightWu tx.inputs = 4 * sumNat (fun inp => inp.baseBytes) tx.inputs + sumNat (fun inp => inp.witBytes) tx.inputs := by
    unfold CoupledInputSpec.weightWu; rw [sumNat_add, sumNat_mul_left]
  unfold CoupledTxSpec.weightWu; omega

private theorem tx_inputs_len_41_le (sigPushOnly : Bool) (tx : CoupledTxSpec) (hv : tx.Valid sigPushOnly) :
    minInputBaseBytes * tx.inputs.length ≤ tx.baseBytes := by
  rcases hv with ⟨hin, _, hbase, _, _, _⟩
  have h1 : tx.inputs.length * minInputBaseBytes ≤ sumNat (fun inp => inp.baseBytes) tx.inputs := by
    rw [← sumNat_const minInputBaseBytes tx.inputs]; exact sumNat_mono _ _ tx.inputs (fun inp hm => (hin inp hm).1)
  rw [Nat.mul_comm]; exact Nat.le_trans h1 hbase

private theorem inp_nonTap_bounds_164 (sigPushOnly : Bool) (inp : CoupledInputSpec)
    (h41 : minInputBaseBytes ≤ inp.baseBytes) (hnt : inp.isTapscript = false) :
    164 * (maxOpsPerScript + (if sigPushOnly || inp.isP2sh then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes)))) ≤ maxOpsPerScript * (4 * inp.baseBytes) ∧
    164 * inp.baseStepBound sigPushOnly ≤ 20247 * (4 * inp.baseBytes) ∧
    164 * ((maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes)) ≤ 10082 * (4 * inp.baseBytes) := by
  unfold CoupledInputSpec.baseStepBound CoupledInputSpec.nonPushOpBound minInputBaseBytes maxOpsPerScript maxScriptSize at *
  rw [hnt]; cases inp.isP2sh <;> cases sigPushOnly <;> simp only [↓reduceIte, Bool.false_eq_true, Bool.or_true, Bool.or_false] <;> omega

private def inpLocalSha (maxBase legacyTxMul : Nat) (inp : CoupledInputSpec) : Nat :=
  (if legacyTxMul = 0 then inp.uncachedLegacySigHashes * maxBase else 0) +
  inp.uncachedLegacySigHashes * 10039 + inp.ecdsaChecks * 36 +
  inp.uncachedWitV0SigHashes * 10223 + inp.schnorrChecks * 340 +
  (if inp.isTapscript then 193 + 4 * inp.witBytes else if inp.isWitnessV0 then inp.witBytes else 0) +
  inp.hashOps * 552 + inp.hash160Ops * 520

private def inpLocalPhi (w : CostWeights) (maxBase legacyTxMul : Nat) (inp : CoupledInputSpec) : Nat :=
  w.wSteps * inp.steps + w.wSha256 * inpLocalSha maxBase legacyTxMul inp +
  w.wSha256Calls * inp.sha256CallsCost +
  w.wRipemd160 * (inp.ripemd160Ops * maxElementSize + inp.hash160Ops * 32) +
  w.wRipemd160Calls * (inp.ripemd160Ops + inp.hash160Ops) +
  w.wSha1 * (inp.sha1Ops * maxElementSize) + w.wSha1Calls * inp.sha1Ops +
  w.wEcdsa * inp.ecdsaChecks + w.wSchnorr * inp.schnorrChecks + w.wTapTweak * inp.tapTweaks +
  w.wPubkeyParse * (inp.ecdsaChecks + inp.schnorrChecks + 2 * inp.tapTweaks) +
  w.wFindAndDelete * (inp.findAndDeleteSigs * inp.scriptCodeBytes) + w.wStackCopy * inp.stackCopyBytes

private abbrev sharedTxPhiOf (w : CostWeights) (maxWu legacyTxMul : Nat) : Nat :=
  w.wSha256 * (ceilDiv ((203 + legacyTxMul) * maxWu) 4 + ceilDiv (10107 * maxWu) 164) +
  w.wSha256Calls * ceilDiv (8 * maxWu) 164

private theorem tx_additive_split (w : CostWeights) (maxWu maxBase legacyTxMul : Nat)
    (sigPushOnly : Bool) (tx : CoupledTxSpec)
    (htxV : tx.Valid sigPushOnly) (htx_base : tx.baseBytes ≤ maxBase)
    (hleg_quad : legacyTxMul ≠ 0 → sumNat (fun inp => inp.uncachedLegacySigHashes) tx.inputs ≤ legacyTxMul) :
    maxWu * Cost.evalAdditivePhi w tx.cost ≤
      tx.weightWu * sharedTxPhiOf w maxWu legacyTxMul + maxWu * sumNat (inpLocalPhi w maxBase legacyTxMul) tx.inputs := by
  have hlen41 := tx_inputs_len_41_le sigPushOnly tx htxV
  have h4base : 4 * tx.baseBytes ≤ tx.weightWu := by unfold CoupledTxSpec.weightWu; omega
  have h164len : 164 * tx.inputs.length ≤ tx.weightWu := by unfold minInputBaseBytes at hlen41; omega
  have h164one : 164 * 1 ≤ tx.weightWu := by have := htxV.2.1; omega
  have hpre_sha : maxWu * ((203 + legacyTxMul) * tx.baseBytes + 10107 * tx.inputs.length) ≤
      tx.weightWu * (ceilDiv ((203 + legacyTxMul) * maxWu) 4 + ceilDiv (10107 * maxWu) 164) := by
    have h1 := mul_le_mul_ceilDiv (a := 203 + legacyTxMul) (W := maxWu) (by decide : 0 < 4) (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h4base)
    have h2 := mul_le_mul_ceilDiv (a := 10107) (W := maxWu) (by decide : 0 < 164) (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ h164len)
    rw [Nat.mul_add maxWu, Nat.mul_add tx.weightWu]; exact Nat.add_le_add h1 h2
  have hshared : maxWu * (w.wSha256 * ((203 + legacyTxMul) * tx.baseBytes + 10107 * tx.inputs.length) +
      w.wSha256Calls * 8) ≤ tx.weightWu * sharedTxPhiOf w maxWu legacyTxMul := by
    have h1 := mul_scale_l w.wSha256 hpre_sha
    have h2 := mul_scale_l w.wSha256Calls (mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) (by omega : 164 * 8 ≤ 8 * tx.weightWu))
    rw [Nat.mul_add maxWu, Nat.mul_add tx.weightWu]; exact Nat.add_le_add h1 h2
  have hfold := foldl_evalAdditivePhi w (fun inp => inp.toCost tx.baseBytes) tx.inputs
    { sha256Bytes := tx.precomputeSha256, sha256Calls := tx.precomputeSha256Calls }
  have hin_le : ∀ inp ∈ tx.inputs,
      Cost.evalAdditivePhi w (inp.toCost tx.baseBytes) ≤
        inpLocalPhi w maxBase legacyTxMul inp +
        w.wSha256 * ((if legacyTxMul = 0 then 0 else inp.uncachedLegacySigHashes * tx.baseBytes) +
          maxOpsPerScript * inp.singleOutBytes + inp.singleOutBytes) := by
    intro inp hi
    rcases htxV.1 inp hi with ⟨_, _, _, _, _, hw0max, _, _, _, _, _, _, _, _, _, _, hsc_len, _, _⟩
    have hcs3 := compactSizeLen_le_3 hsc_len
    have h1 : inp.uncachedLegacySigHashes * (tx.baseBytes + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 36) ≤
        inp.uncachedLegacySigHashes * tx.baseBytes + inp.uncachedLegacySigHashes * 10039 := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by unfold maxScriptSize at hsc_len; omega)
    have h1' : inp.uncachedLegacySigHashes * tx.baseBytes ≤
        (if legacyTxMul = 0 then inp.uncachedLegacySigHashes * maxBase else 0) +
        (if legacyTxMul = 0 then 0 else inp.uncachedLegacySigHashes * tx.baseBytes) := by
      by_cases hlm : legacyTxMul = 0
      · simp only [hlm, ↓reduceIte, Nat.add_zero]; exact Nat.mul_le_mul_left _ htx_base
      · simp only [hlm, ↓reduceIte, Nat.zero_add]; exact Nat.le_refl _
    have hw0_201 : inp.uncachedWitV0SigHashes ≤ maxOpsPerScript := by
      cases h : inp.isWitnessV0 <;> simp only [h, ↓reduceIte, Bool.false_eq_true] at hw0max <;> omega
    have h2 : inp.uncachedWitV0SigHashes * (188 + compactSizeLen inp.scriptCodeBytes + inp.scriptCodeBytes + 32 + inp.singleOutBytes) ≤
        inp.uncachedWitV0SigHashes * 10223 + maxOpsPerScript * inp.singleOutBytes := calc
      _ ≤ inp.uncachedWitV0SigHashes * (10223 + inp.singleOutBytes) := Nat.mul_le_mul_left _ (by unfold maxScriptSize at hsc_len; omega)
      _ = inp.uncachedWitV0SigHashes * 10223 + inp.uncachedWitV0SigHashes * inp.singleOutBytes := Nat.mul_add ..
      _ ≤ inp.uncachedWitV0SigHashes * 10223 + maxOpsPerScript * inp.singleOutBytes := Nat.add_le_add_left (Nat.mul_le_mul_right _ hw0_201) _
    have h3 : (if inp.schnorrChecks > 0 then inp.singleOutBytes else 0) ≤ inp.singleOutBytes := by split <;> omega
    have msha := Nat.mul_le_mul_left w.wSha256 (show inp.sha256Cost tx.baseBytes ≤ inpLocalSha maxBase legacyTxMul inp +
        ((if legacyTxMul = 0 then 0 else inp.uncachedLegacySigHashes * tx.baseBytes) + maxOpsPerScript * inp.singleOutBytes + inp.singleOutBytes) by
      unfold CoupledInputSpec.sha256Cost inpLocalSha; omega)
    rw [Nat.mul_add] at msha; unfold Cost.evalAdditivePhi CoupledInputSpec.toCost inpLocalPhi; dsimp only; omega
  have hsum1 := sumNat_mono _ _ tx.inputs hin_le
  rw [sumNat_add, sumNat_mul_left] at hsum1
  have hsum_sha : sumNat (fun inp => (if legacyTxMul = 0 then 0 else inp.uncachedLegacySigHashes * tx.baseBytes) +
      maxOpsPerScript * inp.singleOutBytes + inp.singleOutBytes) tx.inputs ≤ legacyTxMul * tx.baseBytes + 202 * tx.baseBytes := by
    simp only [sumNat_add, sumNat_mul_left]
    have hleg_s : sumNat (fun inp => if legacyTxMul = 0 then 0 else inp.uncachedLegacySigHashes * tx.baseBytes) tx.inputs ≤ legacyTxMul * tx.baseBytes := by
      by_cases hlm : legacyTxMul = 0
      · simp only [hlm, ↓reduceIte, sumNat_const, Nat.mul_zero, Nat.zero_mul, Nat.le_refl]
      · simp only [hlm, ↓reduceIte]
        rw [sumNat_mul_right (fun inp : CoupledInputSpec => inp.uncachedLegacySigHashes) tx.baseBytes]
        exact Nat.mul_le_mul_right tx.baseBytes (hleg_quad hlm)
    have hs2 := Nat.mul_le_mul_left maxOpsPerScript htxV.2.2.2.2.1
    have hse : sumNat CoupledInputSpec.singleOutBytes tx.inputs = sumNat (fun inp : CoupledInputSpec => inp.singleOutBytes) tx.inputs := rfl
    rw [hse]; unfold maxOpsPerScript at hs2 ⊢; omega
  have htx_le : Cost.evalAdditivePhi w tx.cost ≤
      (w.wSha256 * ((203 + legacyTxMul) * tx.baseBytes + 10107 * tx.inputs.length) + w.wSha256Calls * 8) +
      sumNat (inpLocalPhi w maxBase legacyTxMul) tx.inputs := by
    unfold CoupledTxSpec.cost; rw [hfold]
    have hpre_eval : Cost.evalAdditivePhi w { sha256Bytes := tx.precomputeSha256, sha256Calls := tx.precomputeSha256Calls } =
        w.wSha256 * tx.precomputeSha256 + w.wSha256Calls * 8 := by unfold Cost.evalAdditivePhi CoupledTxSpec.precomputeSha256Calls; simp
    rw [hpre_eval]; unfold CoupledTxSpec.precomputeSha256
    have h96 : 96 ≤ 96 * tx.inputs.length := by have := htxV.2.1; omega
    have m1 := Nat.mul_le_mul_left w.wSha256 (show tx.baseBytes + 96 + tx.inputs.length * 10011 + (legacyTxMul * tx.baseBytes + 202 * tx.baseBytes) ≤
        (203 + legacyTxMul) * tx.baseBytes + 10107 * tx.inputs.length by rw [Nat.add_mul]; omega)
    have m2 := Nat.mul_le_mul_left w.wSha256 hsum_sha; rw [Nat.mul_add] at m1; omega
  have hmul := Nat.mul_le_mul_left maxWu htx_le; rw [Nat.mul_add] at hmul; omega

private abbrev tapFixedPhi (w : CostWeights) (maxWu : Nat) : Nat :=
  let schnorrMax := ceilDiv maxWu tapscriptWeightPerSig
  let tapTweakMax := ceilDiv maxWu minTapscriptInputWu
  w.wSteps * (ceilDiv (35 * maxWu) 164 + 2 * maxWu) + w.wStackCopy * (ceilDiv (34 * maxWu) 164 + maxWu) +
  w.wSha256 * (schnorrMax * 340 + ceilDiv (193 * maxWu) 164 + 4 * maxWu) +
  w.wSha256Calls * (schnorrMax * 2 + ceilDiv (131 * maxWu) 164) +
  (w.wSchnorr + w.wPubkeyParse) * schnorrMax + (w.wTapTweak + 2 * w.wPubkeyParse) * tapTweakMax

private theorem tapscript_inp_local_bound (w : CostWeights)
    (maxWu maxBase legacyTxMul sharedTxPhi M : Nat) (sigPushOnly : Bool)
    (inp : CoupledInputSpec) (hval : inp.Valid sigPushOnly) (hts : inp.isTapscript = true)
    (hec0 : inp.ecdsaChecks = 0) (hleg0 : inp.uncachedLegacySigHashes = 0)
    (hw00 : inp.uncachedWitV0SigHashes = 0) (hfd0 : inp.findAndDeleteSigs = 0)
    (hhs_le : inp.hashOps + inp.hash160Ops + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ inp.witBytes)
    (hF_256 : tapFixedPhi w maxWu + maxWu * cHash256 w ≤ M - sharedTxPhi)
    (hF_160 : tapFixedPhi w maxWu + maxWu * cHash160 w ≤ M - sharedTxPhi)
    (hF_rmd : tapFixedPhi w maxWu + maxWu * cRipemd160 w ≤ M - sharedTxPhi)
    (hF_s : tapFixedPhi w maxWu + maxWu * cSha1 w ≤ M - sharedTxPhi)
    (hF_st : tapFixedPhi w maxWu + maxWu * cStack w ≤ M - sharedTxPhi) :
    maxWu * inpLocalPhi w maxBase legacyTxMul inp ≤ inp.weightWu * (M - sharedTxPhi) := by
  let schnorrMax := ceilDiv maxWu tapscriptWeightPerSig
  let tapTweakMax := ceilDiv maxWu minTapscriptInputWu
  have hbase41 := hval.1; have hst := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hscB := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwit_le : inp.witBytes ≤ inp.weightWu := by unfold CoupledInputSpec.weightWu; omega
  have h164_wt : 164 ≤ inp.weightWu := by unfold minInputBaseBytes at hbase41; unfold CoupledInputSpec.weightWu; omega
  have hsc_cd : maxWu * inp.schnorrChecks ≤ inp.weightWu * schnorrMax := by
    have h1 := mul_le_mul_ceilDiv (W := maxWu) (a := 1) (by decide : 0 < tapscriptWeightPerSig) (by rw [Nat.one_mul]; exact hval.2.2.2.2.2.2.1)
    rw [Nat.one_mul] at h1; exact h1
  have htw_cd : maxWu * inp.tapTweaks ≤ inp.weightWu * tapTweakMax := by
    have h1 := mul_le_mul_ceilDiv (W := maxWu) (a := 1) (by decide : 0 < minTapscriptInputWu) (by rw [Nat.one_mul]; exact hval.2.2.2.2.2.2.2.2.1)
    rw [Nat.one_mul] at h1; exact h1
  have h193_cd : maxWu * 193 ≤ inp.weightWu * ceilDiv (193 * maxWu) 164 := mul_le_mul_ceilDiv (by decide : 0 < 164) (by omega)
  have h131_cd : maxWu * 131 ≤ inp.weightWu * ceilDiv (131 * maxWu) 164 := mul_le_mul_ceilDiv (by decide : 0 < 164) (by omega)
  have h35_cd : maxWu * 35 ≤ inp.weightWu * ceilDiv (35 * maxWu) 164 := mul_le_mul_ceilDiv (by decide : 0 < 164) (by omega)
  have h34_cd : maxWu * 34 ≤ inp.weightWu * ceilDiv (34 * maxWu) 164 := mul_le_mul_ceilDiv (by decide : 0 < 164) (by omega)
  have hw_cd : maxWu * inp.witBytes ≤ inp.weightWu * maxWu := by rw [Nat.mul_comm inp.weightWu]; exact Nat.mul_le_mul_left _ hwit_le
  have hsteps_cd : maxWu * inp.steps ≤ inp.weightWu * (ceilDiv (35 * maxWu) 164 + 2 * maxWu) := by
    unfold CoupledInputSpec.baseStepBound at hst; rw [hts] at hst; simp only [↓reduceIte] at hst
    have h2w := mul_scale_l 2 hw_cd
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show inp.steps ≤ 35 + 2 * inp.witBytes by omega))
      (by rw [Nat.mul_add, Nat.mul_add]; exact Nat.add_le_add h35_cd h2w)
  have hstack_cd : maxWu * (inp.witBytes + 34) ≤ inp.weightWu * (ceilDiv (34 * maxWu) 164 + maxWu) := by
    rw [Nat.mul_add maxWu, Nat.mul_add inp.weightWu]; omega
  let c_rest := max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w))))
  have hsim := simplex5_bound (K := inp.witBytes) (wA := cHash256 w) (wB := cHash160 w) (wC := cRipemd160 w) (wD := cSha1 w) (wE := cStack w) hhs_le
  have hbase_tap : inpLocalPhi w maxBase legacyTxMul inp ≤
      w.wSteps * inp.steps + w.wStackCopy * (inp.witBytes + 34) +
      w.wSha256 * (inp.schnorrChecks * 340 + 193 + 4 * inp.witBytes) +
      w.wSha256Calls * (inp.schnorrChecks * 2 + 131) +
      (w.wSchnorr + w.wPubkeyParse) * inp.schnorrChecks + (w.wTapTweak + 2 * w.wPubkeyParse) * inp.tapTweaks +
      inp.witBytes * c_rest := by
    unfold inpLocalPhi inpLocalSha CoupledInputSpec.sha256CallsCost
    unfold CoupledInputSpec.stackCopyCap at hscB; rw [hts] at hscB; simp only [↓reduceIte] at hscB
    rw [hec0, hleg0, hw00, hfd0, hts]; simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, ↓reduceIte, ite_self]
    have hb := hash5_bundle w inp.hashOps inp.hash160Ops inp.hash160Ops inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps (Nat.le_refl _)
    have m_scb := Nat.mul_le_mul_left w.wStackCopy hscB; rw [Nat.mul_add w.wStackCopy] at m_scb
    have hsha_a : inp.schnorrChecks * 340 + (193 + 4 * inp.witBytes) + inp.hashOps * 552 + inp.hash160Ops * 520 =
        (inp.schnorrChecks * 340 + 193 + 4 * inp.witBytes) + (inp.hashOps * 552 + inp.hash160Ops * 520) := by omega
    have hshac_a : inp.schnorrChecks * 2 + 131 + inp.hashOps * 2 + inp.hash160Ops =
        (inp.schnorrChecks * 2 + 131) + (inp.hashOps * 2 + inp.hash160Ops) := by omega
    rw [hsha_a, hshac_a, Nat.mul_add w.wSha256, Nat.mul_add w.wSha256Calls, Nat.mul_add w.wPubkeyParse, Nat.add_mul w.wSchnorr, Nat.add_mul w.wTapTweak]
    have := Nat.mul_left_comm w.wPubkeyParse 2 inp.tapTweaks; have := Nat.mul_assoc 2 w.wPubkeyParse inp.tapTweaks
    dsimp only [c_rest]; omega
  have m1 := mul_scale_l w.wSteps hsteps_cd; have m2 := mul_scale_l w.wStackCopy hstack_cd
  have m3 := mul_scale_l w.wSha256 (show maxWu * (inp.schnorrChecks * 340 + 193 + 4 * inp.witBytes) ≤ inp.weightWu * (schnorrMax * 340 + ceilDiv (193 * maxWu) 164 + 4 * maxWu) by
    have := mul_scale_r 340 hsc_cd; have := mul_scale_l 4 hw_cd; rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu]; omega)
  have m4 := mul_scale_l w.wSha256Calls (show maxWu * (inp.schnorrChecks * 2 + 131) ≤ inp.weightWu * (schnorrMax * 2 + ceilDiv (131 * maxWu) 164) by
    have := mul_scale_r 2 hsc_cd; rw [Nat.mul_add maxWu, Nat.mul_add inp.weightWu]; omega)
  have m5 := mul_scale_l (w.wSchnorr + w.wPubkeyParse) hsc_cd
  have m6 := mul_scale_l (w.wTapTweak + 2 * w.wPubkeyParse) htw_cd
  have m7 := mul_scale_r c_rest hw_cd
  have hstep := Nat.mul_le_mul_left maxWu hbase_tap
  refine Nat.le_trans (Nat.le_trans hstep ?_) (Nat.mul_le_mul_left inp.weightWu (fixed_add_mul_max5_le hF_256 hF_160 hF_rmd hF_s hF_st))
  unfold tapFixedPhi; dsimp only [schnorrMax, tapTweakMax, c_rest] at m3 m4 m5 m6 m7 ⊢
  rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu]
  rw [Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu]; omega

private abbrev legBasePhi (w : CostWeights) (maxWu : Nat) : Nat :=
  w.wSteps * ceilDiv (20247 * maxWu) 164 + w.wStackCopy * ceilDiv (10082 * maxWu) 164 +
  ceilDiv maxWu 164 * cHash160 w

private theorem nonTap_general_inp_local_bound (w : CostWeights)
    (maxWu maxBase legacyTxMul sharedTxPhi M : Nat) (sigPushOnly : Bool)
    (inp : CoupledInputSpec) (hfv : inp.FamilyValid sigPushOnly) (hts : inp.isTapscript = false)
    (hM_leg : legBasePhi w maxWu + ceilDiv (maxOpsPerScript * maxWu) 164 * cLeg w ((if legacyTxMul = 0 then maxBase else 0) + 10075) ≤ M - sharedTxPhi)
    (hM_256 : legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164 + ceilDiv (maxOpsPerScript * maxWu) 164 * cHash256 w ≤ M - sharedTxPhi)
    (hM_160 : legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164 + ceilDiv (maxOpsPerScript * maxWu) 164 * cHash160 w ≤ M - sharedTxPhi)
    (hM_rmd : legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164 + ceilDiv (maxOpsPerScript * maxWu) 164 * cRipemd160 w ≤ M - sharedTxPhi)
    (hM_s : legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164 + ceilDiv (maxOpsPerScript * maxWu) 164 * cSha1 w ≤ M - sharedTxPhi)
    (hM_st : legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164 + ceilDiv (maxOpsPerScript * maxWu) 164 * cStack w ≤ M - sharedTxPhi)
    (hM_w0 : legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164 + ceilDiv (maxOpsPerScript * maxWu) 164 * cWitV0 w 10259 ≤ M - sharedTxPhi)
    (hM_wit : w.wSha256 * maxWu ≤ M - sharedTxPhi) :
    maxWu * inpLocalPhi w maxBase legacyTxMul inp ≤ inp.weightWu * (M - sharedTxPhi) := by
  rcases hfv with ⟨hval, _, _, hw0F, hlegF⟩
  have h41 := hval.1; have hst := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hscB := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscLen := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases inp_nonTap_bounds_164 sigPushOnly inp h41 hts with ⟨hop164, hst164, hstk164⟩
  let wtBase := 4 * inp.baseBytes
  have hwt164 : 164 ≤ wtBase := by unfold minInputBaseBytes at h41; dsimp only [wtBase]; omega
  have hbst_cd := mul_scale_l w.wSteps (mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) (Nat.le_trans (Nat.mul_le_mul_left 164 hst) hst164))
  have hstack_cd := mul_scale_l w.wStackCopy (mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) hstk164)
  have h1_cd : maxWu * 1 ≤ wtBase * ceilDiv maxWu 164 := by
    have h1 := mul_le_mul_ceilDiv (W := maxWu) (a := 1) (by decide : 0 < 164) (by rw [Nat.mul_one, Nat.one_mul]; exact hwt164)
    rw [Nat.one_mul] at h1; exact h1
  have hc160_cd : maxWu * cHash160 w ≤ wtBase * (ceilDiv maxWu 164 * cHash160 w) := by
    have := mul_scale_r (cHash160 w) h1_cd; rw [Nat.one_mul] at this; exact this
  let h160' := inp.hash160Ops - (if inp.isP2sh then 1 else 0)
  have hh160_le : inp.hash160Ops ≤ h160' + 1 := p2sh_sub_le inp.hash160Ops inp.isP2sh
  cases hw0 : inp.isWitnessV0 with
  | false =>
    rcases hlegF hts hw0 with ⟨hw00, hsc0, htap0, hwit0, hsim_in⟩
    have hwt_eq : inp.weightWu = wtBase := by unfold CoupledInputSpec.weightWu; dsimp only [wtBase]; omega
    have hleg_ec : inp.uncachedLegacySigHashes ≤ inp.ecdsaChecks := by have := hval.2.2.2.2.1; omega
    let sigOps := max inp.ecdsaChecks inp.findAndDeleteSigs
    let legSha := (if legacyTxMul = 0 then maxBase else 0) + 10075
    have hbase_leg : inpLocalPhi w maxBase legacyTxMul inp ≤
        w.wSteps * inp.steps + w.wStackCopy * ((maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes)) + cHash160 w +
        (sigOps * cLeg w legSha + inp.hashOps * cHash256 w + h160' * cHash160 w +
         inp.ripemd160Ops * cRipemd160 w + inp.sha1Ops * cSha1 w + inp.stackCopyOps * cStack w) := by
      unfold inpLocalPhi inpLocalSha CoupledInputSpec.sha256CallsCost
      unfold CoupledInputSpec.stackCopyCap at hscB; rw [hts] at hscB; simp only [Bool.false_eq_true, ↓reduceIte] at hscB
      rw [hw00, hsc0, htap0, hts, hw0]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
      have hec_le : inp.ecdsaChecks ≤ sigOps := Nat.le_max_left _ _; have hfd_le : inp.findAndDeleteSigs ≤ sigOps := Nat.le_max_right _ _
      have h1 : (if legacyTxMul = 0 then inp.uncachedLegacySigHashes * maxBase else 0) + inp.uncachedLegacySigHashes * 10039 + inp.ecdsaChecks * 36 ≤ sigOps * legSha := by
        dsimp only [legSha]; have hls := Nat.le_trans hleg_ec hec_le
        split
        · have := Nat.mul_le_mul_right maxBase hls; have := Nat.mul_le_mul_right 10039 hls; have := Nat.mul_le_mul_right 36 hec_le; rw [Nat.mul_add]; omega
        · have := Nat.mul_le_mul_right 10039 hls; have := Nat.mul_le_mul_right 36 hec_le; omega
      have hb := hash5_bundle w inp.hashOps inp.hash160Ops (h160' + 1) inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps hh160_le
      rw [Nat.add_mul h160' 1, Nat.one_mul] at hb
      have m_scb := Nat.mul_le_mul_left w.wStackCopy hscB
      have hsha_r : (if legacyTxMul = 0 then inp.uncachedLegacySigHashes * maxBase else 0) + inp.uncachedLegacySigHashes * 10039 + inp.ecdsaChecks * 36 + inp.hashOps * 552 + inp.hash160Ops * 520 =
          ((if legacyTxMul = 0 then inp.uncachedLegacySigHashes * maxBase else 0) + inp.uncachedLegacySigHashes * 10039 + inp.ecdsaChecks * 36) + (inp.hashOps * 552 + inp.hash160Ops * 520) := by omega
      have hshac_r : inp.ecdsaChecks * 2 + inp.hashOps * 2 + inp.hash160Ops = inp.ecdsaChecks * 2 + (inp.hashOps * 2 + inp.hash160Ops) := by omega
      have m_sha := Nat.mul_le_mul_left w.wSha256 (Nat.add_le_add_right h1 (inp.hashOps * 552 + inp.hash160Ops * 520))
      have m_shac := Nat.mul_le_mul_left w.wSha256Calls (show inp.ecdsaChecks * 2 + (inp.hashOps * 2 + inp.hash160Ops) ≤ sigOps * 2 + (inp.hashOps * 2 + inp.hash160Ops) by omega)
      have m_ec := Nat.mul_le_mul_left w.wEcdsa hec_le; have m_pk := Nat.mul_le_mul_left w.wPubkeyParse hec_le
      have m_fd := Nat.mul_le_mul_left w.wFindAndDelete (Nat.mul_le_mul hfd_le hscLen)
      rw [mul_cLeg]; rw [hsha_r, hshac_r]; rw [Nat.mul_add w.wStackCopy] at m_scb
      rw [Nat.mul_add w.wSha256 (sigOps * legSha) _] at m_sha
      rw [Nat.mul_add w.wSha256Calls (sigOps * 2) _] at m_shac; omega
    let opK := maxOpsPerScript + (if sigPushOnly || inp.isP2sh then 0 else min maxOpsPerScript (4 * (inp.baseBytes - minInputBaseBytes)))
    have hsim := simplex6_bound (a := sigOps) (b := inp.hashOps) (c := h160') (d := inp.ripemd160Ops) (e := inp.sha1Ops) (f := inp.stackCopyOps)
      (K := opK) (wA := cLeg w legSha) (wB := cHash256 w) (wC := cHash160 w) (wD := cRipemd160 w) (wE := cSha1 w) (wF := cStack w) hsim_in
    let c_max := max (cLeg w legSha) (max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w)))))
    have m_op := mul_scale_r c_max (mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) hop164)
    have hM_max : legBasePhi w maxWu + ceilDiv (maxOpsPerScript * maxWu) 164 * c_max ≤ M - sharedTxPhi :=
      fixed_add_mul_max6_le hM_leg
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hM_256)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hM_160)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hM_rmd)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hM_s)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) _) hM_st)
    have htot := Nat.mul_le_mul_left maxWu (Nat.le_trans hbase_leg (Nat.add_le_add_left hsim _))
    rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu] at htot; rw [hwt_eq]
    refine Nat.le_trans (Nat.le_trans htot ?_) (Nat.mul_le_mul_left wtBase hM_max)
    unfold legBasePhi; rw [Nat.mul_add wtBase, Nat.mul_add wtBase, Nat.mul_add wtBase]
    dsimp only [wtBase, c_max, opK] at m_op htot hc160_cd ⊢; omega
  | true =>
    rcases hw0F hw0 with ⟨_, _, hleg0, hsc0, htap0, hfd0, hsum201, _, _⟩
    have hw0_le : inp.uncachedWitV0SigHashes ≤ inp.ecdsaChecks := by have := hval.2.2.2.2.1; omega
    have h201_cd : maxWu * maxOpsPerScript ≤ wtBase * ceilDiv (maxOpsPerScript * maxWu) 164 :=
      mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) (by unfold maxOpsPerScript; omega)
    have hbase_w0 : inpLocalPhi w maxBase legacyTxMul inp ≤
        (w.wSteps * inp.steps + w.wStackCopy * ((maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes)) +
        cHash160 w + w.wSha256Calls * 1 +
        (inp.ecdsaChecks * cWitV0 w 10259 + inp.hashOps * cHash256 w + h160' * cHash160 w +
         inp.ripemd160Ops * cRipemd160 w + inp.sha1Ops * cSha1 w + inp.stackCopyOps * cStack w)) +
        w.wSha256 * inp.witBytes := by
      unfold inpLocalPhi inpLocalSha CoupledInputSpec.sha256CallsCost
      unfold CoupledInputSpec.stackCopyCap at hscB; rw [hts] at hscB; simp only [Bool.false_eq_true, ↓reduceIte] at hscB
      rw [hleg0, hsc0, htap0, hfd0, hts, hw0]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte, ite_self]
      have hb := hash5_bundle w inp.hashOps inp.hash160Ops (h160' + 1) inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps hh160_le
      rw [Nat.add_mul h160' 1, Nat.one_mul] at hb
      have m_scb := Nat.mul_le_mul_left w.wStackCopy hscB
      have m_sha := Nat.mul_le_mul_left w.wSha256 (show inp.ecdsaChecks * 36 + inp.uncachedWitV0SigHashes * 10223 + inp.witBytes + inp.hashOps * 552 + inp.hash160Ops * 520 ≤ inp.witBytes + inp.ecdsaChecks * 10259 + (inp.hashOps * 552 + inp.hash160Ops * 520) by have := Nat.mul_le_mul_right 10223 hw0_le; omega)
      have m_shac := Nat.mul_le_mul_left w.wSha256Calls (show inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1 + inp.hashOps * 2 + inp.hash160Ops ≤ 1 + inp.ecdsaChecks * 4 + (inp.hashOps * 2 + inp.hash160Ops) by omega)
      rw [mul_cWitV0]; rw [Nat.mul_add w.wStackCopy] at m_scb
      rw [Nat.mul_add w.wSha256 (inp.witBytes + _), Nat.mul_add w.wSha256 inp.witBytes] at m_sha
      rw [Nat.mul_add w.wSha256Calls (1 + _), Nat.mul_add w.wSha256Calls 1] at m_shac; omega
    have hsim := simplex6_bound (a := inp.ecdsaChecks) (b := inp.hashOps) (c := h160') (d := inp.ripemd160Ops) (e := inp.sha1Ops) (f := inp.stackCopyOps)
      (K := maxOpsPerScript) (wA := cWitV0 w 10259) (wB := cHash256 w) (wC := cHash160 w) (wD := cRipemd160 w) (wE := cSha1 w) (wF := cStack w) hsum201
    let c_w0max := max (cWitV0 w 10259) (max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w)))))
    have m_1c := mul_scale_l w.wSha256Calls h1_cd
    have m_cw := mul_scale_r c_w0max h201_cd
    have hM_w0max : (legBasePhi w maxWu + w.wSha256Calls * ceilDiv maxWu 164) + ceilDiv (maxOpsPerScript * maxWu) 164 * c_w0max ≤ M - sharedTxPhi :=
      fixed_add_mul_max6_le hM_w0 hM_256 hM_160 hM_rmd hM_s hM_st
    have hwit_term : maxWu * (w.wSha256 * inp.witBytes) ≤ inp.witBytes * (M - sharedTxPhi) := calc
      maxWu * (w.wSha256 * inp.witBytes) = inp.witBytes * (w.wSha256 * maxWu) := by rw [Nat.mul_left_comm, Nat.mul_comm maxWu inp.witBytes, Nat.mul_left_comm]
      _ ≤ inp.witBytes * (M - sharedTxPhi) := Nat.mul_le_mul_left _ hM_wit
    have hbase_term : maxWu * (w.wSteps * inp.steps + w.wStackCopy * ((maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes)) +
        cHash160 w + w.wSha256Calls * 1 + maxOpsPerScript * c_w0max) ≤ wtBase * (M - sharedTxPhi) := by
      refine Nat.le_trans ?_ (Nat.mul_le_mul_left wtBase hM_w0max)
      unfold legBasePhi
      rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu]
      rw [Nat.mul_add wtBase, Nat.mul_add wtBase, Nat.mul_add wtBase, Nat.mul_add wtBase]
      dsimp only [wtBase, c_w0max] at m_1c m_cw hc160_cd ⊢; omega
    have hstep := Nat.mul_le_mul_left maxWu (Nat.le_trans hbase_w0 (Nat.add_le_add_right (Nat.add_le_add_left hsim _) _))
    dsimp only [c_w0max] at hbase_term
    rw [Nat.mul_add maxWu] at hstep; have hwt_sp : inp.weightWu = wtBase + inp.witBytes := rfl; rw [hwt_sp, Nat.add_mul]; omega

private abbrev stdFixedPhi (w : CostWeights) (maxWu maxBase : Nat) : Nat :=
  let ecdsaStd := ceilDiv (maxOpsPerScript * maxWu) 437
  legBasePhi w maxWu + w.wSha256 * (ceilDiv maxWu 292 * (maxBase + 10039) + ecdsaStd * 36) +
  w.wSha256Calls * (ecdsaStd * 2 + ceilDiv maxWu 72 * 2 + ceilDiv maxWu 164) +
  (w.wEcdsa + w.wPubkeyParse) * ecdsaStd

private theorem nonTap_stdPolicy_inp_local_bound (w : CostWeights)
    (maxWu maxBase sharedTxPhi M : Nat) (hB : 31720 ≤ maxBase)
    (inp : CoupledInputSpec) (hstd : inp.StdPolicyValid) (hts : inp.isTapscript = false)
    (hM_fad : stdFixedPhi w maxWu maxBase + ceilDiv (maxOpsPerScript * maxWu) 164 * cFad w ≤ M - sharedTxPhi)
    (hM_256 : stdFixedPhi w maxWu maxBase + ceilDiv (maxOpsPerScript * maxWu) 164 * cHash256 w ≤ M - sharedTxPhi)
    (hM_160 : stdFixedPhi w maxWu maxBase + ceilDiv (maxOpsPerScript * maxWu) 164 * cHash160 w ≤ M - sharedTxPhi)
    (hM_rmd : stdFixedPhi w maxWu maxBase + ceilDiv (maxOpsPerScript * maxWu) 164 * cRipemd160 w ≤ M - sharedTxPhi)
    (hM_s : stdFixedPhi w maxWu maxBase + ceilDiv (maxOpsPerScript * maxWu) 164 * cSha1 w ≤ M - sharedTxPhi)
    (hM_st : stdFixedPhi w maxWu maxBase + ceilDiv (maxOpsPerScript * maxWu) 164 * cStack w ≤ M - sharedTxPhi) :
    maxWu * inpLocalPhi w maxBase 0 inp ≤ inp.weightWu * (M - sharedTxPhi) := by
  let ops201 := ceilDiv (maxOpsPerScript * maxWu) 164; let ecdsaStd := ceilDiv (maxOpsPerScript * maxWu) 437
  let sighashStd := ceilDiv maxWu 292; let witSighashStd := ceilDiv maxWu 72
  rcases hstd with ⟨⟨hval, _, _, hw0F, hlegF⟩, hleg_std, hw0_std⟩
  have h41 := hval.1; have hst := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have hscB := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscLen := hval.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rcases inp_nonTap_bounds_164 true inp h41 hts with ⟨_, hst164, hstk164⟩
  have h4base_wt : 4 * inp.baseBytes ≤ inp.weightWu := by unfold CoupledInputSpec.weightWu; omega
  have h164_wt : 164 ≤ inp.weightWu := by unfold minInputBaseBytes at h41; omega
  have hbst_cd := mul_scale_l w.wSteps (mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) (Nat.le_trans (Nat.mul_le_mul_left 164 hst) (Nat.le_trans hst164 (Nat.mul_le_mul_left 20247 h4base_wt))))
  have hstack_cd := mul_scale_l w.wStackCopy (mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 164) (Nat.le_trans hstk164 (Nat.mul_le_mul_left 10082 h4base_wt)))
  have h1_cd : maxWu * 1 ≤ inp.weightWu * ceilDiv maxWu 164 := by
    have h1 := mul_le_mul_ceilDiv (W := maxWu) (a := 1) (by decide : 0 < 164) (by rw [Nat.mul_one, Nat.one_mul]; exact h164_wt)
    rw [Nat.one_mul] at h1; exact h1
  have hc160_cd : maxWu * cHash160 w ≤ inp.weightWu * (ceilDiv maxWu 164 * cHash160 w) := by
    have := mul_scale_r (cHash160 w) h1_cd; rw [Nat.one_mul] at this; exact this
  have h201_cd : maxWu * maxOpsPerScript ≤ inp.weightWu * ops201 :=
    mul_le_mul_ceilDiv (by decide : 0 < 164) (by unfold maxOpsPerScript; omega)
  let c_r := max (cFad w) (max (cHash256 w) (max (cHash160 w) (max (cRipemd160 w) (max (cSha1 w) (cStack w)))))
  have m_op := mul_scale_r c_r h201_cd
  have hM_max := fixed_add_mul_max6_le hM_fad hM_256 hM_160 hM_rmd hM_s hM_st
  let h160' := inp.hash160Ops - (if inp.isP2sh then 1 else 0)
  have hh160_le : inp.hash160Ops ≤ h160' + 1 := p2sh_sub_le inp.hash160Ops inp.isP2sh
  cases hw0 : inp.isWitnessV0 with
  | false =>
    rcases hlegF hts hw0 with ⟨hw00, hsc0, htap0, _, hsim_in⟩; rcases hleg_std hts hw0 with ⟨hsh_292, hec_456⟩
    have hsh_cd : maxWu * inp.uncachedLegacySigHashes ≤ inp.weightWu * sighashStd := by
      have h1 := mul_le_mul_ceilDiv (W := maxWu) (a := 1) (by decide : 0 < 292) (by rw [Nat.one_mul]; exact hsh_292); rw [Nat.one_mul] at h1; exact h1
    have hec_cd : maxWu * inp.ecdsaChecks ≤ inp.weightWu * ecdsaStd := mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 437) (by omega)
    have hsum_le : inp.findAndDeleteSigs + inp.hashOps + h160' + inp.ripemd160Ops + inp.sha1Ops + inp.stackCopyOps ≤ maxOpsPerScript := by
      simp only [Bool.true_or, ↓reduceIte] at hsim_in; dsimp only [h160']; omega
    have hsim := simplex6_bound (a := inp.findAndDeleteSigs) (b := inp.hashOps) (c := h160') (d := inp.ripemd160Ops) (e := inp.sha1Ops) (f := inp.stackCopyOps)
      (K := maxOpsPerScript) (wA := cFad w) (wB := cHash256 w) (wC := cHash160 w) (wD := cRipemd160 w) (wE := cSha1 w) (wF := cStack w) hsum_le
    have hbase : inpLocalPhi w maxBase 0 inp ≤
        w.wSteps * inp.steps + w.wStackCopy * ((maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes)) + cHash160 w +
        w.wSha256 * (inp.uncachedLegacySigHashes * (maxBase + 10039) + inp.ecdsaChecks * 36) +
        w.wSha256Calls * (inp.ecdsaChecks * 2) + (w.wEcdsa + w.wPubkeyParse) * inp.ecdsaChecks +
        maxOpsPerScript * c_r := by
      unfold inpLocalPhi inpLocalSha CoupledInputSpec.sha256CallsCost
      unfold CoupledInputSpec.stackCopyCap at hscB; rw [hts] at hscB; simp only [Bool.false_eq_true, ↓reduceIte] at hscB
      rw [hw00, hsc0, htap0, hts, hw0]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
      have hb := hash5_bundle w inp.hashOps inp.hash160Ops (h160' + 1) inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps hh160_le
      rw [Nat.add_mul h160' 1, Nat.one_mul] at hb
      have m_scb := Nat.mul_le_mul_left w.wStackCopy hscB
      have m_fd := Nat.mul_le_mul_left w.wFindAndDelete (Nat.mul_le_mul_left inp.findAndDeleteSigs hscLen)
      rw [← mul_cFad] at m_fd
      have hsha_r : inp.uncachedLegacySigHashes * maxBase + inp.uncachedLegacySigHashes * 10039 + inp.ecdsaChecks * 36 + inp.hashOps * 552 + inp.hash160Ops * 520 =
          (inp.uncachedLegacySigHashes * (maxBase + 10039) + inp.ecdsaChecks * 36) + (inp.hashOps * 552 + inp.hash160Ops * 520) := by rw [Nat.mul_add]; omega
      have hshac_r : inp.ecdsaChecks * 2 + inp.hashOps * 2 + inp.hash160Ops = inp.ecdsaChecks * 2 + (inp.hashOps * 2 + inp.hash160Ops) := by omega
      rw [hsha_r, hshac_r, Nat.mul_add w.wSha256, Nat.mul_add w.wSha256Calls, Nat.add_mul w.wEcdsa]; rw [Nat.mul_add w.wStackCopy] at m_scb
      dsimp only [c_r]; omega
    have m_sha := mul_scale_l w.wSha256 (show maxWu * (inp.uncachedLegacySigHashes * (maxBase + 10039) + inp.ecdsaChecks * 36) ≤ inp.weightWu * (sighashStd * (maxBase + 10039) + ecdsaStd * 36) by
      have := mul_scale_r (maxBase + 10039) hsh_cd; have := mul_scale_r 36 hec_cd; rw [Nat.mul_add maxWu, Nat.mul_add inp.weightWu]; omega)
    have m_shac := mul_scale_l w.wSha256Calls (show maxWu * (inp.ecdsaChecks * 2) ≤ inp.weightWu * (ecdsaStd * 2 + witSighashStd * 2 + ceilDiv maxWu 164) by
      have := mul_scale_r 2 hec_cd; rw [Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu]; omega)
    have m_ec := mul_scale_l (w.wEcdsa + w.wPubkeyParse) hec_cd
    have hstep := Nat.mul_le_mul_left maxWu hbase
    refine Nat.le_trans (Nat.le_trans hstep ?_) (Nat.mul_le_mul_left inp.weightWu hM_max)
    unfold stdFixedPhi legBasePhi; dsimp only [ops201, ecdsaStd, sighashStd, witSighashStd, c_r] at m_sha m_shac m_ec m_op hc160_cd hstep ⊢
    rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu]
    rw [Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu]; omega
  | true =>
    rcases hw0F hw0 with ⟨_, _, hleg0, hsc0, htap0, hfd0, hsum201, _, _⟩; rcases hw0_std hw0 with ⟨hw0_72, hec_437⟩
    have hwit_le : inp.witBytes ≤ inp.weightWu := by unfold CoupledInputSpec.weightWu; omega
    have hw0_w : 72 * inp.uncachedWitV0SigHashes ≤ inp.weightWu := by omega
    have hw0_sha_292 : 292 * (inp.uncachedWitV0SigHashes * 10223 + inp.witBytes) ≤ (maxBase + 10039) * inp.weightWu := by
      have h1 : 72 * (292 * (inp.uncachedWitV0SigHashes * 10223)) ≤ 72 * (41460 * inp.weightWu) := calc
        _ = (292 * 10223) * (72 * inp.uncachedWitV0SigHashes) := by rw [Nat.mul_left_comm 72 292, ← Nat.mul_assoc 72, Nat.mul_comm (72 * inp.uncachedWitV0SigHashes) 10223, ← Nat.mul_assoc]
        _ ≤ (292 * 10223) * inp.weightWu := Nat.mul_le_mul_left _ hw0_w
        _ ≤ (72 * 41460) * inp.weightWu := Nat.mul_le_mul_right _ (by decide)
        _ = 72 * (41460 * inp.weightWu) := Nat.mul_assoc ..
      have h2 := Nat.le_of_mul_le_mul_left h1 (by decide : 0 < 72); have h3 := Nat.mul_le_mul_left 292 hwit_le
      have h4 := Nat.mul_le_mul_right inp.weightWu (show 41460 + 292 ≤ maxBase + 10039 by omega); rw [Nat.mul_add]; rw [Nat.add_mul] at h4; omega
    have hw0_sha_cd : maxWu * (inp.uncachedWitV0SigHashes * 10223 + inp.witBytes) ≤ inp.weightWu * (sighashStd * (maxBase + 10039)) := by
      have h1 := mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 292) hw0_sha_292
      have h2 := ceilDiv_mul_le (a := 1) (b := 292) (W := maxWu) (c := maxBase + 10039) (by decide : 0 < 292)
      rw [Nat.one_mul, Nat.one_mul] at h2; exact Nat.le_trans h1 (Nat.mul_le_mul_left inp.weightWu h2)
    have hw0_c_cd : maxWu * inp.uncachedWitV0SigHashes ≤ inp.weightWu * witSighashStd := by
      have h1 := mul_le_mul_ceilDiv (W := maxWu) (a := 1) (by decide : 0 < 72) (by rw [Nat.one_mul]; exact hw0_w); rw [Nat.one_mul] at h1; exact h1
    have hec_cd : maxWu * inp.ecdsaChecks ≤ inp.weightWu * ecdsaStd := mul_le_mul_ceilDiv (W := maxWu) (by decide : 0 < 437) hec_437
    have hsim := simplex6_bound (a := 0) (b := inp.hashOps) (c := h160') (d := inp.ripemd160Ops) (e := inp.sha1Ops) (f := inp.stackCopyOps)
      (K := maxOpsPerScript) (wA := cFad w) (wB := cHash256 w) (wC := cHash160 w) (wD := cRipemd160 w) (wE := cSha1 w) (wF := cStack w) (by dsimp only [h160']; omega)
    simp only [Nat.zero_mul, Nat.zero_add] at hsim
    have hbase : inpLocalPhi w maxBase 0 inp ≤
        w.wSteps * inp.steps + w.wStackCopy * ((maxScriptSize + 82) + (inp.baseBytes - minInputBaseBytes)) + cHash160 w +
        w.wSha256 * ((inp.uncachedWitV0SigHashes * 10223 + inp.witBytes) + inp.ecdsaChecks * 36) +
        w.wSha256Calls * (inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1) +
        (w.wEcdsa + w.wPubkeyParse) * inp.ecdsaChecks + maxOpsPerScript * c_r := by
      unfold inpLocalPhi inpLocalSha CoupledInputSpec.sha256CallsCost
      unfold CoupledInputSpec.stackCopyCap at hscB; rw [hts] at hscB; simp only [Bool.false_eq_true, ↓reduceIte] at hscB
      rw [hleg0, hsc0, htap0, hfd0, hts, hw0]; simp only [Nat.zero_mul, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
      have hb := hash5_bundle w inp.hashOps inp.hash160Ops (h160' + 1) inp.ripemd160Ops inp.sha1Ops inp.stackCopyOps hh160_le
      rw [Nat.add_mul h160' 1, Nat.one_mul] at hb; have m_scb := Nat.mul_le_mul_left w.wStackCopy hscB
      have hsha_r : inp.ecdsaChecks * 36 + inp.uncachedWitV0SigHashes * 10223 + inp.witBytes + inp.hashOps * 552 + inp.hash160Ops * 520 =
          ((inp.uncachedWitV0SigHashes * 10223 + inp.witBytes) + inp.ecdsaChecks * 36) + (inp.hashOps * 552 + inp.hash160Ops * 520) := by omega
      have hshac_r : inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1 + inp.hashOps * 2 + inp.hash160Ops =
          (inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1) + (inp.hashOps * 2 + inp.hash160Ops) := by omega
      rw [hsha_r, hshac_r, Nat.mul_add w.wSha256, Nat.mul_add w.wSha256Calls, Nat.add_mul w.wEcdsa]
      rw [Nat.mul_add w.wStackCopy] at m_scb; dsimp only [c_r]; omega
    have m_sha := mul_scale_l w.wSha256 (show maxWu * ((inp.uncachedWitV0SigHashes * 10223 + inp.witBytes) + inp.ecdsaChecks * 36) ≤ inp.weightWu * (sighashStd * (maxBase + 10039) + ecdsaStd * 36) by
      have := mul_scale_r 36 hec_cd; rw [Nat.mul_add maxWu, Nat.mul_add inp.weightWu]; omega)
    have m_shac := mul_scale_l w.wSha256Calls (show maxWu * (inp.ecdsaChecks * 2 + inp.uncachedWitV0SigHashes * 2 + 1) ≤ inp.weightWu * (ecdsaStd * 2 + witSighashStd * 2 + ceilDiv maxWu 164) by
      have := mul_scale_r 2 hec_cd; have := mul_scale_r 2 hw0_c_cd; rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu]; omega)
    have m_ec := mul_scale_l (w.wEcdsa + w.wPubkeyParse) hec_cd
    have hstep := Nat.mul_le_mul_left maxWu hbase
    refine Nat.le_trans (Nat.le_trans hstep ?_) (Nat.mul_le_mul_left inp.weightWu hM_max)
    unfold stdFixedPhi legBasePhi; dsimp only [ops201, ecdsaStd, sighashStd, witSighashStd, c_r] at m_sha m_shac m_ec m_op hc160_cd hstep ⊢
    rw [Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu, Nat.mul_add maxWu]
    rw [Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu, Nat.mul_add inp.weightWu]; omega

theorem block_family_phi_bound (w : CostWeights) (p : BudgetParams) (blk : CoupledBlockSpec)
    (hWu : blk.maxWu = p.maxWu) (hBase : blk.maxBase = p.maxBase) (hW : 0 < p.maxWu)
    (hv : blk.FamilyValid p.sigPushOnly)
    (hbip : ∀ cap, p.bip54TxCap = some cap → 0 < cap ∧ ∀ tx ∈ blk.txs, sumNat (fun inp => inp.uncachedLegacySigHashes) tx.inputs ≤ cap)
    (hstd : p.stdPolicy = true → p.sigPushOnly = true ∧ p.bip54TxCap = none ∧ 31720 ≤ p.maxBase ∧ blk.StdPolicyValid) :
    Cost.evalPhi w blk.cost ≤ familyMaxPhi w (blockFamilyBudgets p) := by
  let legacyTxMul := p.bip54TxCap.getD 0
  let M := familyMaxAdditivePhi w (blockFamilyBudgets p)
  let S := sharedTxPhiOf w p.maxWu legacyTxMul
  have htap_idx : ∀ (i : Nat) (hi : i < (blockTapFams p).length), Cost.evalAdditivePhi w (blockTapFams p)[i].cost ≤ M :=
    fun i hi => familyMaxAdditivePhi_ge_append_right w _ (blockTapFams p) i hi
  have htap_len : (blockTapFams p).length = 5 := rfl
  have hpk2 : w.wPubkeyParse * (2 * ceilDiv p.maxWu minTapscriptInputWu) = 2 * w.wPubkeyParse * ceilDiv p.maxWu minTapscriptInputWu := by
    rw [Nat.mul_left_comm, Nat.mul_assoc]
  have hF_tap_256 : tapFixedPhi w p.maxWu + p.maxWu * cHash256 w ≤ M - S := by
    have hf := htap_idx 0 (by rw [htap_len]; decide); rw [mul_cHash256]; unfold blockTapFams mkTapFam Cost.evalAdditivePhi at hf
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
    dsimp only [M, S, legacyTxMul, tapFixedPhi, sharedTxPhiOf] at hf ⊢; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
  have hF_tap_160 : tapFixedPhi w p.maxWu + p.maxWu * cHash160 w ≤ M - S := by
    have hf := htap_idx 1 (by rw [htap_len]; decide); rw [mul_cHash160]; unfold blockTapFams mkTapFam Cost.evalAdditivePhi at hf
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
    dsimp only [M, S, legacyTxMul, tapFixedPhi, sharedTxPhiOf] at hf ⊢; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
  have hF_tap_rmd : tapFixedPhi w p.maxWu + p.maxWu * cRipemd160 w ≤ M - S := by
    have hf := htap_idx 2 (by rw [htap_len]; decide); rw [mul_cRipemd160]; unfold blockTapFams mkTapFam Cost.evalAdditivePhi at hf
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
    dsimp only [M, S, legacyTxMul, tapFixedPhi, sharedTxPhiOf] at hf ⊢; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
  have hF_tap_s : tapFixedPhi w p.maxWu + p.maxWu * cSha1 w ≤ M - S := by
    have hf := htap_idx 3 (by rw [htap_len]; decide); rw [mul_cSha1]; unfold blockTapFams mkTapFam Cost.evalAdditivePhi at hf
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
    dsimp only [M, S, legacyTxMul, tapFixedPhi, sharedTxPhiOf] at hf ⊢; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
  have hF_tap_st : tapFixedPhi w p.maxWu + p.maxWu * cStack w ≤ M - S := by
    have hf := htap_idx 4 (by rw [htap_len]; decide); rw [mul_cStack]; unfold blockTapFams mkTapFam Cost.evalAdditivePhi at hf
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
    dsimp only [M, S, legacyTxMul, tapFixedPhi, sharedTxPhiOf] at hf ⊢; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
  have hshared_le_M : S ≤ M := by
    have hf := htap_idx 4 (by rw [htap_len]; decide); unfold blockTapFams mkTapFam Cost.evalAdditivePhi at hf
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_add] at hf
    dsimp only [M, S, legacyTxMul, sharedTxPhiOf] at hf ⊢; simp only [Nat.mul_add]; omega
  have hM_wit : w.wSha256 * p.maxWu ≤ M - S := by
    have := Nat.mul_le_mul_left w.wSha256 (show p.maxWu ≤ 4 * p.maxWu by omega)
    dsimp only [tapFixedPhi] at hF_tap_s; simp only [Nat.mul_add] at hF_tap_s; omega
  have hfpk : ∀ fb ∈ blockFamilyBudgets p, blockPeakCapBound p.maxWu ≤ fb.cost.peakAllocBytes := by
    intro fb hfb; unfold blockFamilyBudgets at hfb
    rcases List.mem_append.mp hfb with h1 | h2
    · cases hsp : p.stdPolicy <;> rw [hsp] at h1 <;> simp only [↓reduceIte, Bool.false_eq_true] at h1
      · unfold blockGenFams at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
      · unfold blockStdFams at h1; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
    · unfold blockTapFams at h2; simp only [List.mem_cons, List.not_mem_nil, or_false] at h2; rcases h2 with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_refl _
  have hne : blockFamilyBudgets p ≠ [] := by unfold blockFamilyBudgets; cases p.stdPolicy <;> simp [blockGenFams, blockStdFams]
  unfold CoupledBlockSpec.cost
  apply weight_partition_phi_bound w CoupledTxSpec.weightWu CoupledTxSpec.cost blk.txs p.maxWu
    (blockPeakCapBound p.maxWu) hW (blockFamilyBudgets p) (by rw [← hWu]; exact hv.1.2.2.1)
  · intro tx _
    exact (foldl_cur_peak (fun inp => inp.toCost tx.baseBytes) tx.inputs { sha256Bytes := tx.precomputeSha256, sha256Calls := tx.precomputeSha256Calls } rfl (fun _ _ => rfl)).1
  · intro tx hm
    have hcp := foldl_cur_peak (fun inp => inp.toCost tx.baseBytes) tx.inputs { sha256Bytes := tx.precomputeSha256, sha256Calls := tx.precomputeSha256Calls } rfl (fun _ _ => rfl)
    unfold CoupledTxSpec.cost; rw [hcp.2]; dsimp only; rw [Nat.zero_max]; apply maxNat_le; intro inp hi
    have h1 := ((hv.1.1 tx hm).1 inp hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hw_inp := Nat.le_trans (sumNat_mem_le (fun i : CoupledInputSpec => i.witBytes) hi) (hv.1.1 tx hm).2.2.2.1
    have hw_tx : tx.witBytes ≤ p.maxWu := by
      have hwt := Nat.le_trans (sumNat_mem_le (fun t : CoupledTxSpec => t.weightWu) hm) hv.1.2.2.1
      unfold CoupledTxSpec.weightWu at hwt; omega
    exact Nat.le_trans h1 (Nat.le_trans (singleInputPeakCapBound_mono (Nat.le_trans hw_inp hw_tx)) (singleInputPeakCapBound_le_block p.maxWu))
  · intro tx hm
    have htxF := hv.2 tx hm
    have hbase_le : tx.baseBytes ≤ p.maxBase := by rw [← hBase]; exact Nat.le_trans (sumNat_mem_le (fun t : CoupledTxSpec => t.baseBytes) hm) hv.1.2.1
    have hquad : legacyTxMul ≠ 0 → sumNat (fun inp => inp.uncachedLegacySigHashes) tx.inputs ≤ legacyTxMul := by
      intro hne0; cases hb : p.bip54TxCap with
      | none => exfalso; apply hne0; dsimp only [legacyTxMul]; rw [hb]; rfl
      | some cap => have heq : legacyTxMul = cap := by dsimp only [legacyTxMul]; rw [hb]; rfl
                    rw [heq]; exact (hbip cap hb).2 tx hm
    have hsplit := tx_additive_split w p.maxWu p.maxBase legacyTxMul p.sigPushOnly tx htxF.1 hbase_le hquad
    have hin_bound : ∀ inp ∈ tx.inputs, p.maxWu * inpLocalPhi w p.maxBase legacyTxMul inp ≤ inp.weightWu * (M - S) := by
      intro inp hi; cases hts : inp.isTapscript with
      | true =>
        rcases (htxF.2 inp hi).2.2.1 hts with ⟨hec0, hleg0, hw00, hfd0, hhs⟩
        exact tapscript_inp_local_bound w p.maxWu p.maxBase legacyTxMul S M p.sigPushOnly inp (htxF.2 inp hi).1 hts hec0 hleg0 hw00 hfd0 hhs hF_tap_256 hF_tap_160 hF_tap_rmd hF_tap_s hF_tap_st
      | false =>
        cases hsp : p.stdPolicy with
        | false =>
          have hgen_idx : ∀ (i : Nat) (hi : i < 7), Cost.evalAdditivePhi w ((blockGenFams p)[i]'hi).cost ≤ M := by
            intro i hi; have h1 := familyMaxAdditivePhi_ge_append_left w (blockGenFams p) (blockTapFams p) i hi
            dsimp only [M]; unfold blockFamilyBudgets; rw [hsp]; simp only [Bool.false_eq_true, ↓reduceIte]; exact h1
          apply nonTap_general_inp_local_bound w p.maxWu p.maxBase legacyTxMul S M p.sigPushOnly inp (htxF.2 inp hi) hts _ _ _ _ _ _ _ hM_wit
          · have hf := hgen_idx 0 (by decide); rw [mul_cLeg]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
          · have hf := hgen_idx 1 (by decide); rw [mul_cHash256]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
          · have hf := hgen_idx 2 (by decide); rw [mul_cHash160]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
          · have hf := hgen_idx 3 (by decide); rw [mul_cRipemd160]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
          · have hf := hgen_idx 4 (by decide); rw [mul_cSha1]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
          · have hf := hgen_idx 5 (by decide); rw [mul_cStack]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
          · have hf := hgen_idx 6 (by decide); rw [mul_cWitV0]; unfold blockGenFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add] at hf ⊢; omega
        | true =>
          rcases hstd hsp with ⟨_, hbipNone, hB, hblkStd⟩
          have hlm0 : legacyTxMul = 0 := by dsimp only [legacyTxMul]; rw [hbipNone]; rfl
          have hstd_idx : ∀ (i : Nat) (hi : i < 6), Cost.evalAdditivePhi w ((blockStdFams p)[i]'hi).cost ≤ M := by
            intro i hi; have h1 := familyMaxAdditivePhi_ge_append_left w (blockStdFams p) (blockTapFams p) i hi
            dsimp only [M]; unfold blockFamilyBudgets; rw [hsp]; simp only [↓reduceIte]; exact h1
          rw [hlm0]; apply nonTap_stdPolicy_inp_local_bound w p.maxWu p.maxBase S M hB inp ((hblkStd.2 tx hm).2 inp hi) hts
          · have hf := hstd_idx 0 (by decide); rw [mul_cFad]; unfold blockStdFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, stdFixedPhi, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
          · have hf := hstd_idx 1 (by decide); rw [mul_cHash256]; unfold blockStdFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, stdFixedPhi, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
          · have hf := hstd_idx 2 (by decide); rw [mul_cHash160]; unfold blockStdFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, stdFixedPhi, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
          · have hf := hstd_idx 3 (by decide); rw [mul_cRipemd160]; unfold blockStdFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, stdFixedPhi, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
          · have hf := hstd_idx 4 (by decide); rw [mul_cSha1]; unfold blockStdFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, stdFixedPhi, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
          · have hf := hstd_idx 5 (by decide); rw [mul_cStack]; unfold blockStdFams mkLegFam Cost.evalAdditivePhi at hf
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.mul_zero, Nat.add_zero, Nat.mul_add] at hf
            dsimp only [M, S, legacyTxMul, stdFixedPhi, legBasePhi, sharedTxPhiOf] at hf ⊢; rw [mul_cHash160]; simp only [Nat.mul_add, Nat.add_mul] at hf ⊢; omega
    have hsum_in : p.maxWu * sumNat (inpLocalPhi w p.maxBase legacyTxMul) tx.inputs ≤ tx.weightWu * (M - S) := by
      rw [← sumNat_mul_left]
      exact Nat.le_trans (sumNat_mono _ _ tx.inputs hin_bound) (by rw [sumNat_mul_right]; exact Nat.mul_le_mul_right _ (tx_sumWeight_le p.sigPushOnly tx htxF.1))
    have hcomb := Nat.le_trans hsplit (Nat.add_le_add_left hsum_in _)
    rw [← Nat.mul_add] at hcomb
    have hsub : sharedTxPhiOf w p.maxWu legacyTxMul + (M - S) = M := by dsimp only [S]; omega
    rw [hsub] at hcomb; exact hcomb
  · exact hfpk
  · exact hne

theorem coupledBlock_family_phi_bound (w : CostWeights) (sigPushOnly : Bool)
    (blk : CoupledBlockSpec) (hW : 0 < blk.maxWu) (hv : blk.FamilyValid sigPushOnly) :
    Cost.evalPhi w blk.cost ≤ familyMaxPhi w (coupledBlockFamilyBudgets blk.maxWu blk.maxBase blk.maxSigOpsCost) :=
  block_family_phi_bound w { maxWu := blk.maxWu, maxBase := blk.maxBase, maxSigOpsCost := blk.maxSigOpsCost, sigPushOnly, bip54TxCap := none, stdPolicy := false }
    blk rfl rfl hW hv (fun _ h => by cases h) (fun h => by cases h)

theorem coupledBlock_bip54_family_phi_bound (w : CostWeights) (bip54TxCap : Nat)
    (sigPushOnly : Bool) (blk : CoupledBlockSpec) (hW : 0 < blk.maxWu) (hbip : 0 < bip54TxCap)
    (hv : blk.FamilyValid sigPushOnly)
    (hbipTx : ∀ tx ∈ blk.txs, sumNat (fun inp => inp.uncachedLegacySigHashes) tx.inputs ≤ bip54TxCap) :
    Cost.evalPhi w blk.cost ≤ familyMaxPhi w (coupledBlockBip54FamilyBudgets blk.maxWu blk.maxBase blk.maxSigOpsCost bip54TxCap) :=
  block_family_phi_bound w { maxWu := blk.maxWu, maxBase := blk.maxBase, maxSigOpsCost := blk.maxSigOpsCost, sigPushOnly, bip54TxCap := some bip54TxCap, stdPolicy := false }
    blk rfl rfl hW hv (fun _ h => by injection h with heq; subst heq; exact ⟨hbip, hbipTx⟩) (fun h => by cases h)

theorem coupledBlock_stdPolicy_family_phi_bound (w : CostWeights) (blk : CoupledBlockSpec)
    (hW : 0 < blk.maxWu) (hB : 31720 ≤ blk.maxBase) (hv : blk.StdPolicyValid) :
    Cost.evalPhi w blk.cost ≤ familyMaxPhi w (coupledBlockStdPolicyFamilyBudgets blk.maxWu blk.maxBase blk.maxSigOpsCost) :=
  block_family_phi_bound w { maxWu := blk.maxWu, maxBase := blk.maxBase, maxSigOpsCost := blk.maxSigOpsCost, sigPushOnly := true, bip54TxCap := none, stdPolicy := true }
    blk rfl rfl hW hv.1 (fun _ h => by cases h) (fun _ => ⟨rfl, rfl, hB, hv⟩)

end BlockBounds
