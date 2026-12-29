import PowArith.Pow

open Arith256 Pow

namespace Pow

/-!
# Deep Proof-of-Work Retargeting & Header Presync Soundness Proofs

This module establishes Bitcoin Core's core Proof-of-Work difficulty adjustment,
compact target encoding, chainwork (`getBitsProof`), header presync
(`permittedDifficultyTransition`), and BIP94 retarget security theorems.

Headline theorems:
1. `clampedTimespan_bounds` & `calculateNextWorkRequired_target_le_powLimit`:
   4× retarget timespan clamp bounds and `powLimit` target ceiling.
2. `calculateNextWorkRequired_mono_timespan`:
   Monotonicity of both decoded target and compact `nBits` in the retarget timespan.
3. `getBlockProof_pos_of_valid_target` & `getBlockProof_antitone_target`:
   Strict positivity and antitone monotonicity of block chainwork (`getBitsProof`).
4. `calculateNextWorkRequired_permitted` & `getNextWorkRequired_permitted`:
   Soundness of `calculateNextWorkRequired` / `getNextWorkRequired` with respect to
   header presync's `permittedDifficultyTransition` check (plus concrete mainnet corollary).
5. `calculateNextWorkRequired_bip94_indep_lastBits`,
   `calculateNextWorkRequired_bip94_window`, and
   `calculateNextWorkRequired_bip94_permitted_from_firstBits`:
   BIP94 retarget anchor preservation (immunity to min-difficulty last-block reset).
-/

/-! ## Section 1: Bit-level & `bits256` helpers -/

private theorem uint32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b := by
  rw [← UInt32.ofNat_toNat (x := a), ← UInt32.ofNat_toNat (x := b), h]

private theorem uint32_ofNat_toNat_of_lt {n : Nat} (h : n < 2 ^ 32) :
    (UInt32.ofNat n).toNat = n := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt h]

private theorem two_pow_24_lt_pow_64 : (2 ^ 24 : Nat) < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by decide)

private theorem bits256_pos_eq (v : Nat) (hpos : 0 < v) (hlt : v < MOD256) :
    bits256 v = Nat.log2 v + 1 := by
  unfold bits256
  rw [Nat.mod_eq_of_lt hlt]
  have hne : (v == 0) = false := by simp [Nat.ne_of_gt hpos]
  simp [hne]

private theorem bits256_bounds (v : Nat) (hpos : 0 < v) (hlt : v < MOD256) :
    1 ≤ bits256 v ∧ bits256 v ≤ 256 ∧
    2 ^ (bits256 v - 1) ≤ v ∧ v < 2 ^ (bits256 v) := by
  have hnz : v ≠ 0 := Nat.ne_of_gt hpos
  rw [bits256_pos_eq v hpos hlt]
  have hlo : 2 ^ Nat.log2 v ≤ v := Nat.log2_self_le hnz
  have hhi : v < 2 ^ (Nat.log2 v + 1) := (Nat.log2_lt hnz).mp (Nat.lt_succ_self _)
  have hlt256 : Nat.log2 v < 256 := (Nat.log2_lt hnz).mpr hlt
  refine ⟨by omega, by omega, by simpa using hlo, hhi⟩

private theorem bits256_mono {v₁ v₂ : Nat} (hle : v₁ ≤ v₂) (h2 : v₂ < MOD256) :
    bits256 v₁ ≤ bits256 v₂ := by
  by_cases h1 : v₁ = 0
  · subst h1
    unfold bits256
    simp
  · have hp1 : 0 < v₁ := Nat.pos_of_ne_zero h1
    have hp2 : 0 < v₂ := Nat.lt_of_lt_of_le hp1 hle
    have hb1 := bits256_bounds v₁ hp1 (Nat.lt_of_le_of_lt hle h2)
    have hb2 := bits256_bounds v₂ hp2 h2
    apply Nat.le_of_not_lt
    intro hgt
    have hge : bits256 v₂ ≤ bits256 v₁ - 1 := by omega
    have hpow : 2 ^ bits256 v₂ ≤ 2 ^ (bits256 v₁ - 1) :=
      Nat.pow_le_pow_right (by decide) hge
    omega

private theorem bits256_le_of_lt_pow {v k : Nat} (hlt : v < 2 ^ k) (hmod : v < MOD256) :
    bits256 v ≤ k := by
  by_cases h0 : v = 0
  · subst h0; unfold bits256; simp
  · have hb := bits256_bounds v (Nat.pos_of_ne_zero h0) hmod
    apply Nat.le_of_not_lt
    intro hgt
    have hk : k ≤ bits256 v - 1 := by omega
    have hpow : 2 ^ k ≤ 2 ^ (bits256 v - 1) := Nat.pow_le_pow_right (by decide) hk
    omega

private theorem and_bit23_eq (x : Nat) (hx : x < 2 ^ 24) :
    x &&& 0x00800000 = if x < 2 ^ 23 then 0 else 2 ^ 23 := by
  have hmask : (0x00800000 : Nat) = 2 ^ 23 := by decide
  rw [hmask]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : 23 = i
  · subst hi
    simp only [decide_true, Bool.and_true]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    split
    · rename_i hlt
      have hd : x / 2 ^ 23 = 0 := Nat.div_eq_of_lt hlt
      simp [hd]
    · rename_i hge
      have hge' : 2 ^ 23 ≤ x := Nat.le_of_not_lt hge
      have hd : x / 2 ^ 23 = 1 := by
        have h1 : 1 ≤ x / 2 ^ 23 := Nat.div_pos hge' (by decide)
        have h2 : x / 2 ^ 23 < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      rw [Nat.testBit_two_pow]
      simp [hd]
  · simp only [hi, decide_false, Bool.and_false]
    split
    · simp
    · rw [Nat.testBit_two_pow]
      simp [hi]

private theorem or_shiftLeft_eq_add (m s k : Nat) (hm : m < 2 ^ k) :
    m ||| (s <<< k) = m + s * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · have hge : ¬(k ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ k = 2 ^ (k - i) * 2 ^ i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (m + s * 2 ^ k) / 2 ^ i = m / 2 ^ i + s * 2 ^ (k - i) := by
      rw [hsplit, ← Nat.mul_assoc,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (a := 2) (n := i) (by decide))]
    have heven : 2 ∣ 2 ^ (k - i) := by
      have hk1 : 1 ≤ k - i := by omega
      have : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
        rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
      exact ⟨2 ^ (k - i - 1), this⟩
    rcases heven with ⟨q, hq⟩
    rw [hdiv, hq, ← Nat.mul_assoc, Nat.mul_right_comm]
    simp [Nat.add_mul_mod_self_right]
  · have hge : k ≤ i := by omega
    simp only [hge, decide_true, Bool.true_and]
    have hm0 : m.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide) hge))
    rw [hm0, Bool.false_or]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hsplit : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hge]
    have hdiv : (m + s * 2 ^ k) / 2 ^ i = s / 2 ^ (i - k) := by
      rw [hsplit, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.pow_pos (a := 2) (n := k) (by decide)),
          Nat.div_eq_of_lt hm, Nat.zero_add]
    rw [hdiv]

private theorem div_pow_lt_pow {v a b : Nat} (hv : v < 2 ^ (a + b)) :
    v / 2 ^ a < 2 ^ b := by
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, Nat.add_comm]
  exact hv

private theorem pow_le_div_pow {v a b : Nat} (hv : 2 ^ (a + b) ≤ v) :
    2 ^ b ≤ v / 2 ^ a := by
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add, Nat.add_comm]
  exact hv

/-! ## Section 2: Exact Characterization & Monotonicity of `getCompact` / `setCompact` -/

/-- The bit-shift (multiple of 8) discarded when round-tripping `v < 2^256`
through `getCompact v false` and `setCompact`. -/
def compactShift (v : Nat) : Nat :=
  let s := bits256 v / 8 + 1
  if s ≤ 3 then 0 else 8 * (s - 3)

theorem getCompact_false_toNat (v : Nat) (hv : v < MOD256) :
    (getCompact v false).toNat =
      if v = 0 then 0
      else
        let s := bits256 v / 8 + 1
        let m := if s ≤ 3 then v * 2 ^ (8 * (3 - s)) else v / 2 ^ (8 * (s - 3))
        m + s * 2 ^ 24 := by
  by_cases hv0 : v = 0
  · subst hv0
    simp [getCompact_zero]
  · simp only [hv0, ↓reduceIte]
    have hpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hb := bits256_bounds v hpos hv
    let b := bits256 v
    have hb1 : 1 ≤ b := hb.1
    have hb256 : b ≤ 256 := hb.2.1
    have hlo : 2 ^ (b - 1) ≤ v := hb.2.2.1
    have hhi : v < 2 ^ b := hb.2.2.2
    unfold getCompact
    simp only [Nat.mod_eq_of_lt hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    let nSize0 := (b + 7) / 8
    have hnSize0_ge : 1 ≤ nSize0 := by omega
    have hnSize0_le : nSize0 ≤ 32 := by omega
    have hb_hi : b ≤ 8 * nSize0 := by omega
    have hb_lo : 8 * (nSize0 - 1) + 1 ≤ b := by omega
    let nCompact0 :=
      if nSize0 ≤ 3 then (v % 2 ^ 64) <<< (8 * (3 - nSize0))
      else (shr256 v (8 * (nSize0 - 3))) % 2 ^ 64
    have hnC0_eq :
        nCompact0 = if nSize0 ≤ 3 then v * 2 ^ (8 * (3 - nSize0))
                    else v / 2 ^ (8 * (nSize0 - 3)) := by
      change (if nSize0 ≤ 3 then (v % 2 ^ 64) <<< (8 * (3 - nSize0))
              else (shr256 v (8 * (nSize0 - 3))) % 2 ^ 64) = _
      split
      · rename_i hle3
        have hv24 : v < 2 ^ 24 :=
          Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
        have hv64 : v < 2 ^ 64 := Nat.lt_trans hv24 two_pow_24_lt_pow_64
        rw [Nat.mod_eq_of_lt hv64, Nat.shiftLeft_eq]
      · rename_i hgt3
        unfold shr256
        have hs256 : ¬(8 * (nSize0 - 3) ≥ 256) := by omega
        simp only [hs256, ↓reduceIte, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]
        have hlt24 : v / 2 ^ (8 * (nSize0 - 3)) < 2 ^ 24 := by
          apply div_pow_lt_pow
          exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
        exact Nat.mod_eq_of_lt (Nat.lt_trans hlt24 two_pow_24_lt_pow_64)
    have hnC0_lt24 : nCompact0 < 2 ^ 24 := by
      rw [hnC0_eq]
      split
      · rename_i hle3
        have h1 : v < 2 ^ (8 * nSize0) :=
          Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) hb_hi)
        have h2 : v * 2 ^ (8 * (3 - nSize0)) < 2 ^ (8 * nSize0) * 2 ^ (8 * (3 - nSize0)) :=
          Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
        rw [← Nat.pow_add] at h2
        have hexp : 8 * nSize0 + 8 * (3 - nSize0) = 24 := by omega
        rwa [hexp] at h2
      · rename_i hgt3
        apply div_pow_lt_pow
        exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    have hbit23_iff : nCompact0 < 2 ^ 23 ↔ b < 8 * nSize0 := by
      rw [hnC0_eq]
      split
      · rename_i hle3
        constructor
        · intro hlt
          apply Nat.lt_of_not_ge
          intro hge
          have hbeq : b = 8 * nSize0 := by omega
          have hvlo : 2 ^ (8 * nSize0 - 1) ≤ v := by
            rw [← hbeq]; exact hlo
          have hmul : 2 ^ (8 * nSize0 - 1) * 2 ^ (8 * (3 - nSize0)) ≤ v * 2 ^ (8 * (3 - nSize0)) :=
            Nat.mul_le_mul_right _ hvlo
          rw [← Nat.pow_add] at hmul
          have hexp : 8 * nSize0 - 1 + 8 * (3 - nSize0) = 23 := by omega
          rw [hexp] at hmul
          omega
        · intro hblt
          have h1 : v < 2 ^ (8 * nSize0 - 1) :=
            Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
          have h2 : v * 2 ^ (8 * (3 - nSize0)) < 2 ^ (8 * nSize0 - 1) * 2 ^ (8 * (3 - nSize0)) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
          rw [← Nat.pow_add] at h2
          have hexp : 8 * nSize0 - 1 + 8 * (3 - nSize0) = 23 := by omega
          rwa [hexp] at h2
      · rename_i hgt3
        constructor
        · intro hlt
          apply Nat.lt_of_not_ge
          intro hge
          have hbeq : b = 8 * nSize0 := by omega
          have hvlo : 2 ^ (8 * (nSize0 - 3) + 23) ≤ v := by
            have : 8 * (nSize0 - 3) + 23 = b - 1 := by omega
            rw [this]; exact hlo
          have hdiv := pow_le_div_pow hvlo
          omega
        · intro hblt
          apply div_pow_lt_pow
          exact Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by omega))
    change (UInt32.ofNat (
      let p := if (nCompact0 &&& 0x00800000) != 0 then (nCompact0 >>> 8, nSize0 + 1)
               else (nCompact0, nSize0)
      p.1 ||| (p.2 <<< 24))).toNat =
      (if b / 8 + 1 ≤ 3 then v * 2 ^ (8 * (3 - (b / 8 + 1)))
       else v / 2 ^ (8 * (b / 8 + 1 - 3))) + (b / 8 + 1) * 2 ^ 24
    dsimp only
    rw [and_bit23_eq nCompact0 hnC0_lt24]
    by_cases hlt23 : nCompact0 < 2 ^ 23
    · simp only [hlt23, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true]
      have hblt : b < 8 * nSize0 := hbit23_iff.mp hlt23
      have hs_eq : b / 8 + 1 = nSize0 := by omega
      have htot_lt : nCompact0 + nSize0 * 2 ^ 24 < 2 ^ 32 := by omega
      rw [or_shiftLeft_eq_add _ _ 24 hnC0_lt24, uint32_ofNat_toNat_of_lt htot_lt, hs_eq, hnC0_eq]
    · have hne23 : ((if nCompact0 < 2 ^ 23 then 0 else 2 ^ 23) != 0) = true := by
        simp [hlt23]
      simp only [hne23, ↓reduceIte]
      have hbeq : b = 8 * nSize0 := by
        have hnotlt : ¬(b < 8 * nSize0) := fun h => hlt23 (hbit23_iff.mpr h)
        omega
      have hs_eq : b / 8 + 1 = nSize0 + 1 := by omega
      have hm_lt16 : nCompact0 >>> 8 < 2 ^ 16 := by
        rw [Nat.shiftRight_eq_div_pow]
        exact div_pow_lt_pow (a := 8) (b := 16) hnC0_lt24
      have hm_lt24 : nCompact0 >>> 8 < 2 ^ 24 := by omega
      have htot_lt : nCompact0 >>> 8 + (nSize0 + 1) * 2 ^ 24 < 2 ^ 32 := by omega
      rw [or_shiftLeft_eq_add _ _ 24 hm_lt24, uint32_ofNat_toNat_of_lt htot_lt, hs_eq]
      congr 1
      rw [Nat.shiftRight_eq_div_pow, hnC0_eq]
      split
      · rename_i hle3
        split
        · rename_i hsle3
          have hexp : 8 * (3 - nSize0) = 8 * (3 - (nSize0 + 1)) + 8 := by omega
          rw [hexp, Nat.pow_add, ← Nat.mul_assoc,
              Nat.mul_div_cancel _ (by decide)]
        · rename_i hsgt3
          have hn3 : nSize0 = 3 := by omega
          rw [hn3]
          simp
      · rename_i hgt3
        have hsgt3 : ¬(nSize0 + 1 ≤ 3) := by omega
        simp only [hsgt3, ↓reduceIte]
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
        have hexp : 8 * (nSize0 - 3) + 8 = 8 * (nSize0 + 1 - 3) := by omega
        rw [hexp]

private theorem getCompact_false_parts (v : Nat) (hpos : 0 < v) (hv : v < MOD256) :
    let s := bits256 v / 8 + 1
    let m := if s ≤ 3 then v * 2 ^ (8 * (3 - s)) else v / 2 ^ (8 * (s - 3))
    1 ≤ s ∧ s ≤ 33 ∧ 0 < m ∧ m < 2 ^ 23 ∧ (s = 33 → m < 2 ^ 16) := by
  have hb := bits256_bounds v hpos hv
  let b := bits256 v
  let s := b / 8 + 1
  have hb1 : 1 ≤ b := hb.1
  have hb256 : b ≤ 256 := hb.2.1
  have hv_lo : 2 ^ (b - 1) ≤ v := hb.2.2.1
  have hv_hi : v < 2 ^ b := hb.2.2.2
  have hs1 : 1 ≤ s := by omega
  have hs33 : s ≤ 33 := by omega
  have hb_lo : 8 * (s - 1) ≤ b := by omega
  have hb_hi : b ≤ 8 * s - 1 := by omega
  refine ⟨hs1, hs33, ?_, ?_, ?_⟩
  · split
    · exact Nat.mul_pos hpos (Nat.pow_pos (by decide))
    · rename_i hsgt3
      apply Nat.div_pos
      · have hle : 2 ^ (8 * (s - 3)) ≤ 2 ^ (b - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.le_trans hle hv_lo
      · exact Nat.pow_pos (by decide)
  · split
    · rename_i hsle3
      have h1 : v < 2 ^ (8 * s - 1) :=
        Nat.lt_of_lt_of_le hv_hi (Nat.pow_le_pow_right (by decide) hb_hi)
      have h2 : v * 2 ^ (8 * (3 - s)) < 2 ^ (8 * s - 1) * 2 ^ (8 * (3 - s)) :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by decide))
      rw [← Nat.pow_add] at h2
      have hexp : 8 * s - 1 + 8 * (3 - s) = 23 := by omega
      rwa [hexp] at h2
    · rename_i hsgt3
      apply div_pow_lt_pow
      exact Nat.lt_of_lt_of_le hv_hi (Nat.pow_le_pow_right (by decide) (by omega))
  · intro hs33eq
    have hsgt3 : ¬(s ≤ 3) := by omega
    change (if s ≤ 3 then v * 2 ^ (8 * (3 - s)) else v / 2 ^ (8 * (s - 3))) < 2 ^ 16
    simp only [hsgt3, ↓reduceIte]
    have hexp : 8 * (s - 3) = 240 := by omega
    rw [hexp]
    apply div_pow_lt_pow (a := 240) (b := 16)
    exact hv

/-- `getCompact a false` is monotone in `norm256 a` as a `UInt32` compact target! -/
theorem getCompact_false_mono (a b : Nat) (hab : norm256 a ≤ norm256 b) :
    getCompact a false ≤ getCompact b false := by
  have ha : norm256 a < MOD256 := norm256_lt a
  have hb : norm256 b < MOD256 := norm256_lt b
  have heqA : getCompact a false = getCompact (norm256 a) false := by
    unfold getCompact norm256; simp
  have heqB : getCompact b false = getCompact (norm256 b) false := by
    unfold getCompact norm256; simp
  rw [heqA, heqB]
  change (getCompact (norm256 a) false).toNat ≤ (getCompact (norm256 b) false).toNat
  rw [getCompact_false_toNat _ ha, getCompact_false_toNat _ hb]
  by_cases ha0 : norm256 a = 0
  · simp [ha0]
  · have hpa : 0 < norm256 a := Nat.pos_of_ne_zero ha0
    have hpb : 0 < norm256 b := Nat.lt_of_lt_of_le hpa hab
    have hb0 : norm256 b ≠ 0 := Nat.ne_of_gt hpb
    simp only [ha0, hb0, ↓reduceIte]
    let sa := bits256 (norm256 a) / 8 + 1
    let sb := bits256 (norm256 b) / 8 + 1
    have hbits : bits256 (norm256 a) ≤ bits256 (norm256 b) := bits256_mono hab hb
    have hsa_le_sb : sa ≤ sb := by omega
    have hpa' := getCompact_false_parts (norm256 a) hpa ha
    by_cases hseq : sa = sb
    · change (if sa ≤ 3 then norm256 a * 2 ^ (8 * (3 - sa)) else norm256 a / 2 ^ (8 * (sa - 3))) +
          sa * 2 ^ 24 ≤
        (if sb ≤ 3 then norm256 b * 2 ^ (8 * (3 - sb)) else norm256 b / 2 ^ (8 * (sb - 3))) +
          sb * 2 ^ 24
      rw [hseq]
      apply Nat.add_le_add_right
      split
      · exact Nat.mul_le_mul_right _ hab
      · exact Nat.div_le_div_right hab
    · have hlt : sa + 1 ≤ sb := by omega
      have hma : (if sa ≤ 3 then norm256 a * 2 ^ (8 * (3 - sa))
                  else norm256 a / 2 ^ (8 * (sa - 3))) < 2 ^ 23 := hpa'.2.2.2.1
      have hmul : (sa + 1) * 2 ^ 24 ≤ sb * 2 ^ 24 := Nat.mul_le_mul_right _ hlt
      change (if sa ≤ 3 then norm256 a * 2 ^ (8 * (3 - sa)) else norm256 a / 2 ^ (8 * (sa - 3))) +
          sa * 2 ^ 24 ≤
        (if sb ≤ 3 then norm256 b * 2 ^ (8 * (3 - sb)) else norm256 b / 2 ^ (8 * (sb - 3))) +
          sb * 2 ^ 24
      omega

private theorem setCompact_of_parts (m s : Nat) (hm : m < 2 ^ 23) (hs : s < 2 ^ 8) :
    let c := UInt32.ofNat (m + s * 2 ^ 24)
    (c >>> 24).toNat = s ∧
    (c &&& 0x007fffff).toNat = m ∧
    (c &&& 0x00800000).toNat = 0 := by
  have hlt32 : m + s * 2 ^ 24 < 2 ^ 32 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [UInt32.toNat_shiftRight, uint32_ofNat_toNat_of_lt hlt32]
    have h24 : (24 : UInt32).toNat % 32 = 24 := by decide
    rw [h24, Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  · rw [UInt32.toNat_and, uint32_ofNat_toNat_of_lt hlt32]
    have hmask : (0x007fffff : UInt32).toNat = 2 ^ 23 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
    have hsplit : s * 2 ^ 24 = (s * 2) * 2 ^ 23 := by omega
    rw [hsplit, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]
  · rw [UInt32.toNat_and, uint32_ofNat_toNat_of_lt hlt32]
    have hmask : (0x00800000 : UInt32).toNat = 2 ^ 23 := by decide
    rw [hmask]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : 23 = i
    · subst hi
      simp only [decide_true, Bool.and_true]
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hsplit : s * 2 ^ 24 = (s * 2) * 2 ^ 23 := by omega
      rw [hsplit, Nat.add_mul_div_right _ _ (by decide),
          Nat.div_eq_of_lt hm, Nat.zero_add]
      simp
    · simp [hi]

private theorem setCompact_of_parts_spec (c : UInt32) (m s : Nat)
    (h1 : (c >>> 24).toNat = s)
    (h2 : (c &&& 0x007fffff).toNat = m)
    (h3 : (c &&& 0x00800000) = 0)
    (hs33 : s ≤ 33) (hs33m : s = 33 → m < 2 ^ 16) :
    let r := setCompact c
    r.negative = false ∧
    r.overflow = false ∧
    r.val = if s ≤ 3 then m >>> (8 * (3 - s)) else shl256 m (8 * (s - 3)) := by
  unfold setCompact
  dsimp only
  rw [h1, h2, h3]
  refine ⟨by simp, ?_, ?_⟩
  · have hs34 : ¬(s > 34) := by omega
    have hs33' : ¬(s > 33) := by omega
    by_cases hle3 : s ≤ 3
    · have hs32 : ¬(s > 32) := by omega
      simp [hle3, hs34, hs33', hs32]
    · simp only [hle3, ↓reduceIte, hs34, hs33', decide_false, Bool.and_false,
        Bool.false_or, Bool.or_false]
      by_cases hs33eq : s = 33
      · have hm16 : m < 2 ^ 16 := hs33m hs33eq
        have hmle : ¬(m > 0xffff) := by omega
        simp [hmle]
      · have hs32 : ¬(s > 32) := by omega
        simp [hs32]
  · split <;> rfl

/-- Exact round-trip characterization of `setCompact (getCompact v false)`:
    never negative, never overflows, and equals `v` truncated to `compactShift v` bits. -/
theorem setCompact_getCompact_spec (v : Nat) (hv : v < MOD256) :
    let r := setCompact (getCompact v false)
    r.negative = false ∧
    r.overflow = false ∧
    r.val = (v / 2 ^ compactShift v) * 2 ^ compactShift v := by
  by_cases hv0 : v = 0
  · subst hv0
    have hb0 : bits256 0 = 0 := by unfold bits256; simp
    have hcs0 : compactShift 0 = 0 := by unfold compactShift; simp [hb0]
    rw [getCompact_zero, setCompact_zero, hcs0]
    simp
  · have hpos : 0 < v := Nat.pos_of_ne_zero hv0
    have hparts := getCompact_false_parts v hpos hv
    let s := bits256 v / 8 + 1
    let m := if s ≤ 3 then v * 2 ^ (8 * (3 - s)) else v / 2 ^ (8 * (s - 3))
    have hs1 : 1 ≤ s := hparts.1
    have hs33 : s ≤ 33 := hparts.2.1
    have hm_lt23 : m < 2 ^ 23 := hparts.2.2.2.1
    have hgc : getCompact v false = UInt32.ofNat (m + s * 2 ^ 24) := by
      apply uint32_eq_of_toNat_eq
      rw [getCompact_false_toNat v hv]
      simp only [hv0, ↓reduceIte]
      have hlt32 : m + s * 2 ^ 24 < 2 ^ 32 := by omega
      rw [uint32_ofNat_toNat_of_lt hlt32]
    have hcp := setCompact_of_parts m s hm_lt23 (by omega)
    have hneg_zero : (UInt32.ofNat (m + s * 2 ^ 24) &&& 0x00800000) = 0 := by
      apply uint32_eq_of_toNat_eq
      exact hcp.2.2
    have hspec := setCompact_of_parts_spec (UInt32.ofNat (m + s * 2 ^ 24)) m s
      hcp.1 hcp.2.1 hneg_zero hs33 hparts.2.2.2.2
    rw [hgc]
    refine ⟨hspec.1, hspec.2.1, ?_⟩
    rw [hspec.2.2]
    unfold compactShift
    change (if s ≤ 3 then m >>> (8 * (3 - s)) else shl256 m (8 * (s - 3))) =
      v / 2 ^ (if s ≤ 3 then 0 else 8 * (s - 3)) * 2 ^ (if s ≤ 3 then 0 else 8 * (s - 3))
    by_cases hsle3 : s ≤ 3
    · simp only [hsle3, ↓reduceIte]
      have hm_eq : m = v * 2 ^ (8 * (3 - s)) := by simp [m, hsle3]
      rw [hm_eq, Nat.shiftRight_eq_div_pow,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
      simp
    · simp only [hsle3, ↓reduceIte]
      have hm_eq : m = v / 2 ^ (8 * (s - 3)) := by simp [m, hsle3]
      rw [hm_eq]
      unfold shl256
      have hsh_lt : ¬(8 * (s - 3) ≥ 256) := by omega
      simp only [hsh_lt, ↓reduceIte]
      have hm_lt_mod : v / 2 ^ (8 * (s - 3)) < MOD256 :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hv
      rw [Nat.mod_eq_of_lt hm_lt_mod, Nat.shiftLeft_eq]
      have hmul_le : v / 2 ^ (8 * (s - 3)) * 2 ^ (8 * (s - 3)) ≤ v :=
        Nat.div_mul_le_self v _
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmul_le hv)

theorem setCompact_getCompact_negative (a : Nat) :
    (setCompact (getCompact a false)).negative = false := by
  have heq : getCompact a false = getCompact (norm256 a) false := by
    unfold getCompact norm256; simp
  rw [heq]
  exact (setCompact_getCompact_spec (norm256 a) (norm256_lt a)).1

theorem setCompact_getCompact_overflow (a : Nat) :
    (setCompact (getCompact a false)).overflow = false := by
  have heq : getCompact a false = getCompact (norm256 a) false := by
    unfold getCompact norm256; simp
  rw [heq]
  exact (setCompact_getCompact_spec (norm256 a) (norm256_lt a)).2.1

theorem setCompact_getCompact_le (a : Nat) :
    (setCompact (getCompact a false)).val ≤ norm256 a := by
  have heq : getCompact a false = getCompact (norm256 a) false := by
    unfold getCompact norm256; simp
  rw [heq, (setCompact_getCompact_spec (norm256 a) (norm256_lt a)).2.2]
  exact Nat.div_mul_le_self _ _

theorem setCompact_getCompact_pos (a : Nat) (h : 0 < norm256 a) :
    0 < (setCompact (getCompact a false)).val := by
  have heq : getCompact a false = getCompact (norm256 a) false := by
    unfold getCompact norm256; simp
  rw [heq, (setCompact_getCompact_spec (norm256 a) (norm256_lt a)).2.2]
  have hparts := getCompact_false_parts (norm256 a) h (norm256_lt a)
  unfold compactShift
  dsimp only
  split
  · simpa using h
  · rename_i hsgt3
    have hmpos : 0 < norm256 a / 2 ^ (8 * (bits256 (norm256 a) / 8 + 1 - 3)) := by
      simpa [hsgt3] using hparts.2.2.1
    exact Nat.mul_pos hmpos (Nat.pow_pos (by decide))

/-- Decoded value after compact round-trip is monotone in `norm256 a`. -/
theorem setCompact_getCompact_mono (a b : Nat) (hab : norm256 a ≤ norm256 b) :
    (setCompact (getCompact a false)).val ≤ (setCompact (getCompact b false)).val := by
  have ha := norm256_lt a
  have hb := norm256_lt b
  have heqA : getCompact a false = getCompact (norm256 a) false := by
    unfold getCompact norm256; simp
  have heqB : getCompact b false = getCompact (norm256 b) false := by
    unfold getCompact norm256; simp
  rw [heqA, heqB,
      (setCompact_getCompact_spec (norm256 a) ha).2.2,
      (setCompact_getCompact_spec (norm256 b) hb).2.2]
  let va := norm256 a
  let vb := norm256 b
  let sa := bits256 va / 8 + 1
  let sb := bits256 vb / 8 + 1
  have hbits : bits256 va ≤ bits256 vb := bits256_mono hab hb
  have hsa_le : sa ≤ sb := by omega
  have hsh_le : compactShift va ≤ compactShift vb := by
    unfold compactShift
    dsimp only
    split <;> split <;> omega
  by_cases hsh : compactShift va = compactShift vb
  · change va / 2 ^ compactShift va * 2 ^ compactShift va ≤
           vb / 2 ^ compactShift vb * 2 ^ compactShift vb
    rw [hsh]
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hab)
  · have hsh_lt : compactShift va < compactShift vb := by omega
    have hsb_gt3 : ¬(sb ≤ 3) := by
      intro hle3
      have h0 : compactShift vb = 0 := by
        unfold compactShift; dsimp only; split <;> omega
      omega
    have hsa_lt_sb : sa < sb := by
      apply Nat.lt_of_not_ge
      intro hge
      have hseq : sa = sb := by omega
      have : compactShift va = compactShift vb := by
        unfold compactShift
        change (if sa ≤ 3 then 0 else 8 * (sa - 3)) = (if sb ≤ 3 then 0 else 8 * (sb - 3))
        rw [hseq]
      exact hsh this
    have hshb : compactShift vb = 8 * (sb - 3) := by
      unfold compactShift; dsimp only; split <;> omega
    have hpb : 0 < vb := by
      apply Nat.pos_of_ne_zero
      intro hv0
      have hsb1 : sb = 1 := by simp [sb, hv0, bits256]
      omega
    have hbb := bits256_bounds vb hpb hb
    have hva_lt : va < 2 ^ (8 * (sb - 1) - 1) := by
      by_cases hva0 : va = 0
      · rw [hva0]; exact Nat.pow_pos (by decide)
      · have hba := bits256_bounds va (Nat.pos_of_ne_zero hva0) ha
        exact Nat.lt_of_lt_of_le hba.2.2.2 (Nat.pow_le_pow_right (by decide) (by omega))
    have hvb_ge : 2 ^ (8 * (sb - 1) - 1) ≤ vb :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hbb.2.2.1
    have hdiv_ge : 2 ^ 15 ≤ vb / 2 ^ compactShift vb := by
      rw [hshb]
      apply pow_le_div_pow
      have hexp : 8 * (sb - 3) + 15 = 8 * (sb - 1) - 1 := by omega
      rwa [hexp]
    have hmul_ge : 2 ^ (8 * (sb - 1) - 1) ≤ vb / 2 ^ compactShift vb * 2 ^ compactShift vb := by
      have h1 : 2 ^ 15 * 2 ^ compactShift vb ≤ vb / 2 ^ compactShift vb * 2 ^ compactShift vb :=
        Nat.mul_le_mul_right _ hdiv_ge
      rw [← Nat.pow_add] at h1
      have hexp : 15 + compactShift vb = 8 * (sb - 1) - 1 := by omega
      rwa [hexp] at h1
    have hle_va : va / 2 ^ compactShift va * 2 ^ compactShift va ≤ va :=
      Nat.div_mul_le_self _ _
    change va / 2 ^ compactShift va * 2 ^ compactShift va ≤
           vb / 2 ^ compactShift vb * 2 ^ compactShift vb
    omega

/-- Every non-overflowing compact `UInt32` target is a fixed point of
    `setCompact ∘ (getCompact · false)`. -/
theorem setCompact_getCompact_fixed (c : UInt32) (hovf : (setCompact c).overflow = false) :
    (setCompact (getCompact (setCompact c).val false)).val = (setCompact c).val := by
  have hlt : (setCompact c).val < MOD256 := setCompact_val_lt c
  rw [(setCompact_getCompact_spec (setCompact c).val hlt).2.2]
  have hword := mask_word_le c
  unfold setCompact at hovf hlt ⊢
  dsimp only at hovf hlt ⊢
  split
  · rename_i hle3
    simp only [hle3, ↓reduceIte] at hlt
    have hshr : (c &&& 0x007fffff).toNat >>> (8 * (3 - (c >>> 24).toNat)) < 2 ^ 23 := by
      rw [Nat.shiftRight_eq_div_pow]
      have hle := Nat.div_le_self (c &&& 0x007fffff).toNat (2 ^ (8 * (3 - (c >>> 24).toNat)))
      omega
    have hbits : bits256 ((c &&& 0x007fffff).toNat >>> (8 * (3 - (c >>> 24).toNat))) ≤ 23 :=
      bits256_le_of_lt_pow hshr hlt
    have hsh0 : compactShift ((c &&& 0x007fffff).toNat >>> (8 * (3 - (c >>> 24).toNat))) = 0 := by
      unfold compactShift
      dsimp only
      split <;> omega
    rw [hsh0]
    simp
  · rename_i hgt3
    simp only [hgt3, ↓reduceIte] at hovf hlt
    by_cases hw0 : (c &&& 0x007fffff).toNat = 0
    · simp [hw0, shl256, compactShift, bits256]
    · have hne : ((c &&& 0x007fffff).toNat != 0) = true := bne_iff_ne.mpr hw0
      rw [hne, Bool.true_and] at hovf
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, Nat.not_lt] at hovf
      have hsz34 : (c >>> 24).toNat ≤ 34 := hovf.1.1
      have hsh_lt : ¬(8 * ((c >>> 24).toNat - 3) ≥ 256) := by omega
      have hwmod : (c &&& 0x007fffff).toNat % MOD256 = (c &&& 0x007fffff).toNat := by
        apply Nat.mod_eq_of_lt
        have := pow2_23_lt_mod256
        omega
      have hprod_lt : (c &&& 0x007fffff).toNat * 2 ^ (8 * ((c >>> 24).toNat - 3)) < MOD256 := by
        have h1 : (c &&& 0x007fffff).toNat ≤ 0xff ∨ (c >>> 24).toNat ≤ 33 := hovf.1.2
        have h2 : (c &&& 0x007fffff).toNat ≤ 0xffff ∨ (c >>> 24).toNat ≤ 32 := hovf.2
        have hbound : (c &&& 0x007fffff).toNat * 2 ^ (8 * ((c >>> 24).toNat - 3)) < MAX256 := by
          by_cases hs34 : (c >>> 24).toNat = 34
          · have hwff : (c &&& 0x007fffff).toNat ≤ 0xff := by omega
            rw [hs34]
            exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 248) hwff) bound_34
          · by_cases hs33 : (c >>> 24).toNat = 33
            · have hwffff : (c &&& 0x007fffff).toNat ≤ 0xffff := by omega
              rw [hs33]
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 240) hwffff) bound_33
            · have hs32 : (c >>> 24).toNat ≤ 32 := by omega
              have hpow : 2 ^ (8 * ((c >>> 24).toNat - 3)) ≤ 2 ^ 232 :=
                Nat.pow_le_pow_right (by decide) (by omega)
              exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hword hpow) bound_32
        unfold MAX256 at hbound; omega
      have hshl_eq : shl256 (c &&& 0x007fffff).toNat (8 * ((c >>> 24).toNat - 3)) =
          (c &&& 0x007fffff).toNat * 2 ^ (8 * ((c >>> 24).toNat - 3)) := by
        unfold shl256
        simp only [hsh_lt, ↓reduceIte, hwmod, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt hprod_lt
      rw [hshl_eq]
      let k := 8 * ((c >>> 24).toNat - 3)
      let w := (c &&& 0x007fffff).toNat
      have hwk_lt : w * 2 ^ k < 2 ^ (8 * (c >>> 24).toNat - 1) := by
        have hw23 : w < 2 ^ 23 := by omega
        have hmul := Nat.mul_lt_mul_of_pos_right hw23 (Nat.pow_pos (a := 2) (n := k) (by decide))
        rw [← Nat.pow_add] at hmul
        have hexp : 23 + k = 8 * (c >>> 24).toNat - 1 := by omega
        rwa [hexp] at hmul
      have hbits : bits256 (w * 2 ^ k) ≤ 8 * (c >>> 24).toNat - 1 :=
        bits256_le_of_lt_pow hwk_lt hprod_lt
      have hcs_le : compactShift (w * 2 ^ k) ≤ k := by
        unfold compactShift
        dsimp only
        split <;> omega
      generalize hsh_eq : compactShift (w * 2 ^ k) = sh at hcs_le ⊢
      have hpow_split : 2 ^ k = 2 ^ (k - sh) * 2 ^ sh := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hcs_le]
      change w * 2 ^ k / 2 ^ sh * 2 ^ sh = w * 2 ^ k
      rw [hpow_split, ← Nat.mul_assoc,
          Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-! ## Section 3: Headline Theorem 1 — 4× Retarget Timespan Clamp & `powLimit` Ceiling -/

/-- **Headline Theorem 1a (4× Retarget Timespan Clamp Bounds):**
    For any `nPowTargetTimespan > 0`, `clampTimespan actual nPowTargetTimespan`
    lies in `[nPowTargetTimespan / 4, 4 * nPowTargetTimespan]` (both truncated
    and Euclidean division coincide for positive targets). -/
theorem clampedTimespan_bounds (actual target : Int) (ht : 0 < target) :
    Int.tdiv target 4 ≤ clampTimespan actual target ∧
    clampTimespan actual target ≤ 4 * target ∧
    target / 4 ≤ clampTimespan actual target ∧
    0 ≤ clampTimespan actual target := by
  have hnn : 0 ≤ target := Int.le_of_lt ht
  have hlo := clampTimespan_ge_lo actual target hnn
  have hhi := clampTimespan_le_hi actual target hnn
  have htd : Int.tdiv target 4 = target / 4 := Int.tdiv_eq_ediv_of_nonneg hnn
  refine ⟨hlo, by omega, by omega, by omega⟩

/-- **Headline Theorem 1b (`calculateNextWorkRequired` Target Never Exceeds `powLimit`):**
    When retargeting is enabled (`fPowNoRetargeting = false`), the decoded target
    of `calculateNextWorkRequired` never exceeds `norm256 params.powLimit`, and is
    neither negative nor overflowing. -/
theorem calculateNextWorkRequired_target_le_powLimit
    (lastBits firstBits : UInt32) (lastTime firstTime : Int) (params : ConsensusParams)
    (hnoRetarget : params.fPowNoRetargeting = false) :
    let newBits := calculateNextWorkRequired lastBits firstBits lastTime firstTime params
    (setCompact newBits).val ≤ norm256 params.powLimit ∧
    (setCompact newBits).negative = false ∧
    (setCompact newBits).overflow = false := by
  unfold calculateNextWorkRequired
  simp only [hnoRetarget, Bool.false_eq_true, ↓reduceIte]
  let bnNew := retargetTarget
    (if params.enforceBIP94 then firstBits else lastBits)
    (clampTimespan (lastTime - firstTime) params.nPowTargetTimespan)
    params.nPowTargetTimespan params.powLimit
  have hlt : bnNew < MOD256 := retargetTarget_lt_mod256 _ _ _ _
  have hle : bnNew ≤ norm256 params.powLimit := retargetTarget_le_powLimit _ _ _ _
  have hle_norm : (setCompact (getCompact bnNew false)).val ≤ norm256 bnNew :=
    setCompact_getCompact_le bnNew
  have hnorm_eq : norm256 bnNew = bnNew := Nat.mod_eq_of_lt hlt
  rw [hnorm_eq] at hle_norm
  exact ⟨Nat.le_trans hle_norm hle,
         setCompact_getCompact_negative bnNew,
         setCompact_getCompact_overflow bnNew⟩

/-- General `powLimit` ceiling including `fPowNoRetargeting = true` when `lastBits` is valid. -/
theorem calculateNextWorkRequired_target_le_powLimit_of_valid
    (lastBits firstBits : UInt32) (lastTime firstTime : Int) (params : ConsensusParams)
    (t : Nat) (hvalid : deriveTarget lastBits params.powLimit = some t) :
    (setCompact (calculateNextWorkRequired lastBits firstBits lastTime firstTime params)).val ≤
      norm256 params.powLimit := by
  by_cases hnr : params.fPowNoRetargeting = true
  · rw [calculateNextWorkRequired_noRetarget _ _ _ _ _ hnr]
    have hb := deriveTarget_some_bounds lastBits params.powLimit t hvalid
    unfold deriveTarget at hvalid
    dsimp only at hvalid
    split at hvalid
    · contradiction
    · injection hvalid with ht
      rw [ht]
      exact hb.2.1
  · have hfalse : params.fPowNoRetargeting = false := by
      cases h : params.fPowNoRetargeting <;> simp_all
    exact (calculateNextWorkRequired_target_le_powLimit lastBits firstBits lastTime firstTime params hfalse).1

/-- Whenever `deriveTarget` succeeds on the output of `calculateNextWorkRequired`,
    the derived target is bounded by `norm256 params.powLimit`. -/
theorem calculateNextWorkRequired_deriveTarget_le_powLimit
    (lastBits firstBits : UInt32) (lastTime firstTime : Int) (params : ConsensusParams)
    (t : Nat)
    (h : deriveTarget (calculateNextWorkRequired lastBits firstBits lastTime firstTime params)
      params.powLimit = some t) :
    0 < t ∧ t ≤ norm256 params.powLimit := by
  have hb := deriveTarget_some_bounds _ _ _ h
  exact ⟨hb.1, hb.2.1⟩

/-! ## Section 4: Headline Theorem 2 — Timespan Monotonicity -/

/-- `clampTimespan` is monotonically non-decreasing in the actual timespan. -/
theorem clampTimespan_mono (actual₁ actual₂ target : Int)
    (hle : actual₁ ≤ actual₂) (ht : 0 ≤ target) :
    clampTimespan actual₁ target ≤ clampTimespan actual₂ target := by
  unfold clampTimespan
  dsimp only
  have hlo : Int.tdiv target 4 ≤ target * 4 := by
    rw [Int.tdiv_eq_ediv_of_nonneg ht]
    omega
  repeat (first | split | omega)

/-- `retargetTarget` is monotonically non-decreasing in the timespan (provided
    the timespan fits in `UInt32` and the 256-bit product does not overflow). -/
theorem retargetTarget_mono_timespan (baseBits : UInt32)
    (ts₁ ts₂ targetTimespan : Int) (powLimit : Nat)
    (hnn : 0 ≤ ts₁) (hle : ts₁ ≤ ts₂) (hu32 : ts₂ < 2 ^ 32)
    (hnoOvfl : (setCompact baseBits).val * ts₂.toNat < MOD256) :
    retargetTarget baseBits ts₁ targetTimespan powLimit ≤
      retargetTarget baseBits ts₂ targetTimespan powLimit := by
  unfold retargetTarget
  dsimp only
  have hnat_le : ts₁.toNat ≤ ts₂.toNat := by omega
  have hnat2_lt : ts₂.toNat < 2 ^ 32 := by omega
  have hnat1_lt : ts₁.toNat < 2 ^ 32 := Nat.lt_of_le_of_lt hnat_le hnat2_lt
  have hu1 : (UInt32.ofNat ts₁.toNat).toNat = ts₁.toNat := uint32_ofNat_toNat_of_lt hnat1_lt
  have hu2 : (UInt32.ofNat ts₂.toNat).toNat = ts₂.toNat := uint32_ofNat_toNat_of_lt hnat2_lt
  rw [hu1, hu2]
  have hmul_le : (setCompact baseBits).val * ts₁.toNat ≤ (setCompact baseBits).val * ts₂.toNat :=
    Nat.mul_le_mul_left _ hnat_le
  have hmul1_lt : (setCompact baseBits).val * ts₁.toNat < MOD256 :=
    Nat.lt_of_le_of_lt hmul_le hnoOvfl
  have hm1 : mul256 (setCompact baseBits).val ts₁.toNat = (setCompact baseBits).val * ts₁.toNat :=
    Nat.mod_eq_of_lt hmul1_lt
  have hm2 : mul256 (setCompact baseBits).val ts₂.toNat = (setCompact baseBits).val * ts₂.toNat :=
    Nat.mod_eq_of_lt hnoOvfl
  rw [hm1, hm2]
  have hdiv_le : div256 ((setCompact baseBits).val * ts₁.toNat) (UInt64.ofInt targetTimespan).toNat ≤
      div256 ((setCompact baseBits).val * ts₂.toNat) (UInt64.ofInt targetTimespan).toNat := by
    unfold div256
    split
    · exact Nat.le_refl 0
    · rw [Nat.mod_eq_of_lt hmul1_lt, Nat.mod_eq_of_lt hnoOvfl]
      exact Nat.div_le_div_right hmul_le
  split <;> split <;> omega

/-- **Headline Theorem 2 (Timespan Monotonicity of `calculateNextWorkRequired`):**
    For a slower retarget period (`lastTime₁ - firstTime₁ ≤ lastTime₂ - firstTime₂`),
    under standard non-overflow bounds (`0 < T`, `4 * T < 2^32`, `baseTarget * (4 * T) < 2^256`),
    both the decoded target AND the compact `UInt32` `nBits` produced by
    `calculateNextWorkRequired` are monotonically non-decreasing.
    Equivalently: slower blocks never produce a harder target; faster blocks never
    produce an easier target. -/
theorem calculateNextWorkRequired_mono_timespan
    (lastBits firstBits : UInt32) (lastTime₁ firstTime₁ lastTime₂ firstTime₂ : Int)
    (params : ConsensusParams)
    (hle : lastTime₁ - firstTime₁ ≤ lastTime₂ - firstTime₂)
    (hTpos : 0 < params.nPowTargetTimespan)
    (hT32 : params.nPowTargetTimespan * 4 < 2 ^ 32)
    (hnoOvfl : (setCompact (if params.enforceBIP94 then firstBits else lastBits)).val *
      (params.nPowTargetTimespan * 4).toNat < MOD256) :
    let bits₁ := calculateNextWorkRequired lastBits firstBits lastTime₁ firstTime₁ params
    let bits₂ := calculateNextWorkRequired lastBits firstBits lastTime₂ firstTime₂ params
    (setCompact bits₁).val ≤ (setCompact bits₂).val ∧ bits₁ ≤ bits₂ := by
  by_cases hnr : params.fPowNoRetargeting = true
  · simp [calculateNextWorkRequired_noRetarget _ _ _ _ _ hnr]
  · have hfalse : params.fPowNoRetargeting = false := by
      cases h : params.fPowNoRetargeting <;> simp_all
    unfold calculateNextWorkRequired
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    let baseBits := if params.enforceBIP94 then firstBits else lastBits
    let ts₁ := clampTimespan (lastTime₁ - firstTime₁) params.nPowTargetTimespan
    let ts₂ := clampTimespan (lastTime₂ - firstTime₂) params.nPowTargetTimespan
    have hb₁ := clampedTimespan_bounds (lastTime₁ - firstTime₁) params.nPowTargetTimespan hTpos
    have hb₂ := clampedTimespan_bounds (lastTime₂ - firstTime₂) params.nPowTargetTimespan hTpos
    have hts_le : ts₁ ≤ ts₂ :=
      clampTimespan_mono _ _ params.nPowTargetTimespan hle (Int.le_of_lt hTpos)
    have hts2_le_4T : ts₂.toNat ≤ (params.nPowTargetTimespan * 4).toNat := by omega
    have hnoOvfl₂ : (setCompact baseBits).val * ts₂.toNat < MOD256 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hts2_le_4T) hnoOvfl
    have hrt_le : retargetTarget baseBits ts₁ params.nPowTargetTimespan params.powLimit ≤
        retargetTarget baseBits ts₂ params.nPowTargetTimespan params.powLimit :=
      retargetTarget_mono_timespan baseBits ts₁ ts₂ params.nPowTargetTimespan params.powLimit
        hb₁.2.2.2 hts_le (by omega) hnoOvfl₂
    have hlt1 := retargetTarget_lt_mod256 baseBits ts₁ params.nPowTargetTimespan params.powLimit
    have hlt2 := retargetTarget_lt_mod256 baseBits ts₂ params.nPowTargetTimespan params.powLimit
    have hnorm_le : norm256 (retargetTarget baseBits ts₁ params.nPowTargetTimespan params.powLimit) ≤
        norm256 (retargetTarget baseBits ts₂ params.nPowTargetTimespan params.powLimit) := by
      unfold norm256
      rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]
      exact hrt_le
    exact ⟨setCompact_getCompact_mono _ _ hnorm_le, getCompact_false_mono _ _ hnorm_le⟩

/-! ## Section 5: Headline Theorem 3 — `getBlockProof` (`getBitsProof`) Positivity & Antitonicity -/

private theorem deriveTarget_some_val {nBits : UInt32} {powLimit t : Nat}
    (h : deriveTarget nBits powLimit = some t) :
    (setCompact nBits).val = t := by
  unfold deriveTarget at h
  dsimp only at h
  split at h
  · contradiction
  · injection h

/-- **Headline Theorem 3a (`getBlockProof` Strict Positivity):**
    For any valid positive target (`deriveTarget nBits powLimit = some t`),
    `getBitsProof nBits > 0`. -/
theorem getBlockProof_pos_of_valid_target (nBits : UInt32) (powLimit t : Nat)
    (h : deriveTarget nBits powLimit = some t) :
    0 < getBitsProof nBits := by
  have hb := deriveTarget_some_bounds nBits powLimit t h
  have hval := deriveTarget_some_val h
  exact getBitsProof_pos nBits hb.2.2.1 hb.2.2.2 (by omega)

/-- **Headline Theorem 3b (`getBlockProof` Antitone Monotonicity):**
    For any two valid targets `0 < t₁ ≤ t₂` (`deriveTarget nBitsᵢ powLimit = some tᵢ`),
    `getBitsProof nBits₂ ≤ getBitsProof nBits₁` (a harder/smaller target yields
    greater-or-equal chainwork). -/
theorem getBlockProof_antitone_target (nBits₁ nBits₂ : UInt32) (powLimit t₁ t₂ : Nat)
    (h₁ : deriveTarget nBits₁ powLimit = some t₁)
    (h₂ : deriveTarget nBits₂ powLimit = some t₂)
    (hle : t₁ ≤ t₂) :
    getBitsProof nBits₂ ≤ getBitsProof nBits₁ := by
  have hb₁ := deriveTarget_some_bounds nBits₁ powLimit t₁ h₁
  have hb₂ := deriveTarget_some_bounds nBits₂ powLimit t₂ h₂
  have hv₁ := deriveTarget_some_val h₁
  have hv₂ := deriveTarget_some_val h₂
  have hlt₂ : t₂ < MAX256 := by
    rw [← hv₂]
    exact setCompact_not_overflow_lt_max nBits₂ hb₂.2.2.2
  have hp₁ : getBitsProof nBits₁ = blockProofTarget t₁ := by
    unfold getBitsProof
    have ht1nz : t₁ ≠ 0 := Nat.ne_of_gt hb₁.1
    simp [hb₁.2.2.1, hb₁.2.2.2, hv₁, ht1nz]
  have hp₂ : getBitsProof nBits₂ = blockProofTarget t₂ := by
    unfold getBitsProof
    have ht2nz : t₂ ≠ 0 := Nat.ne_of_gt hb₂.1
    simp [hb₂.2.2.1, hb₂.2.2.2, hv₂, ht2nz]
  rw [hp₁, hp₂]
  exact blockProofTarget_antitone t₁ t₂ hb₁.1 hle hlt₂

/-- **Corollary (Chainwork Antitonicity in Retarget Timespan):**
    Faster blocks (`lastTime₁ - firstTime₁ ≤ lastTime₂ - firstTime₂`) produce a
    harder (smaller-or-equal) target and therefore greater-or-equal block proof
    (chainwork) `getBitsProof`. -/
theorem getBlockProof_antitone_timespan
    (lastBits firstBits : UInt32) (lastTime₁ firstTime₁ lastTime₂ firstTime₂ : Int)
    (params : ConsensusParams) (t₁ t₂ : Nat)
    (hle : lastTime₁ - firstTime₁ ≤ lastTime₂ - firstTime₂)
    (hTpos : 0 < params.nPowTargetTimespan)
    (hT32 : params.nPowTargetTimespan * 4 < 2 ^ 32)
    (hnoOvfl : (setCompact (if params.enforceBIP94 then firstBits else lastBits)).val *
      (params.nPowTargetTimespan * 4).toNat < MOD256)
    (h₁ : deriveTarget
      (calculateNextWorkRequired lastBits firstBits lastTime₁ firstTime₁ params)
      params.powLimit = some t₁)
    (h₂ : deriveTarget
      (calculateNextWorkRequired lastBits firstBits lastTime₂ firstTime₂ params)
      params.powLimit = some t₂) :
    getBitsProof (calculateNextWorkRequired lastBits firstBits lastTime₂ firstTime₂ params) ≤
      getBitsProof (calculateNextWorkRequired lastBits firstBits lastTime₁ firstTime₁ params) := by
  have hmono := (calculateNextWorkRequired_mono_timespan lastBits firstBits
    lastTime₁ firstTime₁ lastTime₂ firstTime₂ params hle hTpos hT32 hnoOvfl).1
  have hv₁ := deriveTarget_some_val h₁
  have hv₂ := deriveTarget_some_val h₂
  exact getBlockProof_antitone_target _ _ params.powLimit t₁ t₂ h₁ h₂ (by omega)

/-! ## Section 6: Headline Theorem 4 — Retarget ↔ Header Presync Soundness -/

private theorem uint64_ofInt_toNat_of_bounds (x : Int) (hpos : 0 ≤ x) (hlt : x < 2 ^ 64) :
    (UInt64.ofInt x).toNat = x.toNat := by
  rw [UInt64.ofInt, UInt64.toNat_ofNat', Int.emod_eq_of_lt hpos hlt]
  have hnat : x.toNat < 2 ^ 64 := by omega
  exact Nat.mod_eq_of_lt hnat

/-- **Headline Theorem 4a (Retarget ↔ Header Presync Soundness):**
    At a retarget height (`Int.tmod height (difficultyAdjustmentInterval params) = 0`),
    the `newBits` produced by `calculateNextWorkRequired` from any valid previous
    target `oldBits` (`deriveTarget oldBits params.powLimit = some t`) ALWAYS
    satisfies `permittedDifficultyTransition params height oldBits newBits = true`
    (assuming standard non-overflow consensus bounds, and either non-BIP94,
    `firstBits = oldBits`, or min-difficulty allowed). -/
theorem calculateNextWorkRequired_permitted
    (params : ConsensusParams) (height : Int) (oldBits firstBits : UInt32)
    (lastTime firstTime : Int) (t : Nat)
    (hretarget : Int.tmod height (difficultyAdjustmentInterval params) = 0)
    (hvalid : deriveTarget oldBits params.powLimit = some t)
    (hTpos : 0 < params.nPowTargetTimespan)
    (hT32 : params.nPowTargetTimespan * 4 < 2 ^ 32)
    (hnoOvfl : t * (params.nPowTargetTimespan * 4).toNat < MOD256)
    (hbip : params.enforceBIP94 = false ∨ firstBits = oldBits ∨
            params.fPowAllowMinDifficultyBlocks = true) :
    permittedDifficultyTransition params height oldBits
      (calculateNextWorkRequired oldBits firstBits lastTime firstTime params) = true := by
  by_cases hmin : params.fPowAllowMinDifficultyBlocks = true
  · exact permittedDifficultyTransition_minDiff params height oldBits _ hmin
  · have hminF : params.fPowAllowMinDifficultyBlocks = false := by
      cases h : params.fPowAllowMinDifficultyBlocks <;> simp_all
    have hbase : (if params.enforceBIP94 then firstBits else oldBits) = oldBits := by
      rcases hbip with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · exact absurd h3 hmin
    have hb := deriveTarget_some_bounds oldBits params.powLimit t hvalid
    have hval := deriveTarget_some_val hvalid
    have hnoOvfl' : (setCompact oldBits).val * (params.nPowTargetTimespan * 4).toNat < MOD256 := by
      rwa [hval]
    unfold permittedDifficultyTransition
    simp only [hminF, Bool.false_eq_true, ↓reduceIte, hretarget, BEq.rfl]
    let smallestTimespan := Int.tdiv params.nPowTargetTimespan 4
    let largestTimespan := params.nPowTargetTimespan * 4
    let largestTarget := retargetTarget oldBits largestTimespan params.nPowTargetTimespan params.powLimit
    let smallestTarget := retargetTarget oldBits smallestTimespan params.nPowTargetTimespan params.powLimit
    let maxNewTarget := (setCompact (getCompact largestTarget false)).val
    let minNewTarget := (setCompact (getCompact smallestTarget false)).val
    let newBits := calculateNextWorkRequired oldBits firstBits lastTime firstTime params
    let observedNewTarget := (setCompact newBits).val
    suffices hbounds : minNewTarget ≤ observedNewTarget ∧ observedNewTarget ≤ maxNewTarget by
      have h1 : ¬(maxNewTarget < observedNewTarget) := by omega
      have h2 : ¬(minNewTarget > observedNewTarget) := by omega
      change (if maxNewTarget < observedNewTarget then false
              else if minNewTarget > observedNewTarget then false
              else true) = true
      simp [h1, h2]
    by_cases hnr : params.fPowNoRetargeting = true
    · have hnew_eq : newBits = oldBits :=
        calculateNextWorkRequired_noRetarget oldBits firstBits lastTime firstTime params hnr
      have hobs_eq : observedNewTarget = t := by
        simp [observedNewTarget, hnew_eq, hval]
      rw [hobs_eq]
      have hT64 : params.nPowTargetTimespan < 2 ^ 64 := by omega
      have hdiv_arg : (UInt64.ofInt params.nPowTargetTimespan).toNat = params.nPowTargetTimespan.toNat :=
        uint64_ofInt_toNat_of_bounds params.nPowTargetTimespan (Int.le_of_lt hTpos) hT64
      have hTnat_pos : 0 < params.nPowTargetTimespan.toNat := by omega
      have hTnat_lt_mod : params.nPowTargetTimespan.toNat < MOD256 := by
        have h1 : params.nPowTargetTimespan.toNat < 2 ^ 32 := by omega
        have h2 : (2 ^ 32 : Nat) < MOD256 := by unfold MOD256; exact Nat.pow_lt_pow_right (by decide) (by decide)
        omega
      have hTne : (params.nPowTargetTimespan.toNat == 0) = false := by
        simp [Nat.ne_of_gt hTnat_pos]
      have hmin_le : minNewTarget ≤ t := by
        have h1 : minNewTarget ≤ norm256 smallestTarget := setCompact_getCompact_le smallestTarget
        have h2 : norm256 smallestTarget = smallestTarget :=
          Nat.mod_eq_of_lt (retargetTarget_lt_mod256 _ _ _ _)
        rw [h2] at h1
        have hsm_le_t : smallestTarget ≤ t := by
          change retargetTarget oldBits smallestTimespan params.nPowTargetTimespan params.powLimit ≤ t
          unfold retargetTarget
          dsimp only
          rw [hval, hdiv_arg]
          have hsm_nn : 0 ≤ smallestTimespan := by
            change 0 ≤ Int.tdiv params.nPowTargetTimespan 4
            rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hTpos)]
            omega
          have hsm_le_T : smallestTimespan.toNat ≤ params.nPowTargetTimespan.toNat := by
            change (Int.tdiv params.nPowTargetTimespan 4).toNat ≤ params.nPowTargetTimespan.toNat
            rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hTpos)]
            omega
          have hsm_lt32 : smallestTimespan.toNat < 2 ^ 32 := by omega
          have hu_sm : (UInt32.ofNat smallestTimespan.toNat).toNat = smallestTimespan.toNat :=
            uint32_ofNat_toNat_of_lt hsm_lt32
          rw [hu_sm]
          have hmul_le : t * smallestTimespan.toNat ≤ t * (params.nPowTargetTimespan * 4).toNat :=
            Nat.mul_le_mul_left t (by omega)
          have hmul_lt : t * smallestTimespan.toNat < MOD256 := Nat.lt_of_le_of_lt hmul_le hnoOvfl
          have hm : mul256 t smallestTimespan.toNat = t * smallestTimespan.toNat :=
            Nat.mod_eq_of_lt hmul_lt
          rw [hm]
          have hdiv_eq : div256 (t * smallestTimespan.toNat) params.nPowTargetTimespan.toNat =
              t * smallestTimespan.toNat / params.nPowTargetTimespan.toNat := by
            unfold div256
            rw [Nat.mod_eq_of_lt hTnat_lt_mod, hTne, Nat.mod_eq_of_lt hmul_lt]
            rfl
          rw [hdiv_eq]
          have hq_le : t * smallestTimespan.toNat / params.nPowTargetTimespan.toNat ≤ t := by
            have hstep : t * smallestTimespan.toNat ≤ t * params.nPowTargetTimespan.toNat :=
              Nat.mul_le_mul_left t hsm_le_T
            calc t * smallestTimespan.toNat / params.nPowTargetTimespan.toNat
                ≤ t * params.nPowTargetTimespan.toNat / params.nPowTargetTimespan.toNat :=
                  Nat.div_le_div_right hstep
              _ = t := Nat.mul_div_cancel t hTnat_pos
          split <;> omega
        exact Nat.le_trans h1 hsm_le_t
      have ht_le_max : t ≤ maxNewTarget := by
        have ht_le_lg : t ≤ largestTarget := by
          change t ≤ retargetTarget oldBits largestTimespan params.nPowTargetTimespan params.powLimit
          unfold retargetTarget
          dsimp only
          rw [hval, hdiv_arg]
          have hlg_lt32 : largestTimespan.toNat < 2 ^ 32 := by omega
          have hu_lg : (UInt32.ofNat largestTimespan.toNat).toNat = largestTimespan.toNat :=
            uint32_ofNat_toNat_of_lt hlg_lt32
          rw [hu_lg]
          have hm : mul256 t largestTimespan.toNat = t * largestTimespan.toNat :=
            Nat.mod_eq_of_lt hnoOvfl
          rw [hm]
          have hdiv_eq : div256 (t * largestTimespan.toNat) params.nPowTargetTimespan.toNat =
              t * largestTimespan.toNat / params.nPowTargetTimespan.toNat := by
            unfold div256
            rw [Nat.mod_eq_of_lt hTnat_lt_mod, hTne, Nat.mod_eq_of_lt hnoOvfl]
            rfl
          rw [hdiv_eq]
          have hlg_eq : largestTimespan.toNat = 4 * params.nPowTargetTimespan.toNat := by
            change (params.nPowTargetTimespan * 4).toNat = 4 * params.nPowTargetTimespan.toNat
            omega
          rw [hlg_eq]
          have hq_eq : t * (4 * params.nPowTargetTimespan.toNat) / params.nPowTargetTimespan.toNat = 4 * t := by
            rw [← Nat.mul_assoc, Nat.mul_comm t 4, Nat.mul_div_cancel _ hTnat_pos]
          rw [hq_eq]
          split
          · exact hb.2.1
          · omega
        have hfix : (setCompact (getCompact t false)).val = t := by
          rw [← hval]
          exact setCompact_getCompact_fixed oldBits hb.2.2.2
        have ht_lt_mod : t < MOD256 := by rw [← hval]; exact setCompact_val_lt oldBits
        have hlg_lt_mod : largestTarget < MOD256 := retargetTarget_lt_mod256 _ _ _ _
        have hnorm_le : norm256 t ≤ norm256 largestTarget := by
          unfold norm256
          rw [Nat.mod_eq_of_lt ht_lt_mod, Nat.mod_eq_of_lt hlg_lt_mod]
          exact ht_le_lg
        rw [← hfix]
        exact setCompact_getCompact_mono t largestTarget hnorm_le
      exact ⟨hmin_le, ht_le_max⟩
    · have hnrF : params.fPowNoRetargeting = false := by
        cases h : params.fPowNoRetargeting <;> simp_all
      let ts := clampTimespan (lastTime - firstTime) params.nPowTargetTimespan
      let bnNew := retargetTarget oldBits ts params.nPowTargetTimespan params.powLimit
      have hnew_eq : newBits = getCompact bnNew false := by
        change calculateNextWorkRequired oldBits firstBits lastTime firstTime params = getCompact bnNew false
        unfold calculateNextWorkRequired
        simp only [hnrF, Bool.false_eq_true, ↓reduceIte, hbase]
        rfl
      have hts_b := clampedTimespan_bounds (lastTime - firstTime) params.nPowTargetTimespan hTpos
      have hsm_nn : 0 ≤ smallestTimespan := by
        change 0 ≤ Int.tdiv params.nPowTargetTimespan 4
        rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hTpos)]
        omega
      have hts_le_lg : ts ≤ largestTimespan := by
        have := hts_b.2.1; omega
      have hts_nat_le : ts.toNat ≤ largestTimespan.toNat := by omega
      have hnoOvfl_ts : (setCompact oldBits).val * ts.toNat < MOD256 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hts_nat_le) hnoOvfl'
      have hle_lo : smallestTarget ≤ bnNew :=
        retargetTarget_mono_timespan oldBits smallestTimespan ts params.nPowTargetTimespan params.powLimit
          hsm_nn hts_b.1 (by omega) hnoOvfl_ts
      have hle_hi : bnNew ≤ largestTarget :=
        retargetTarget_mono_timespan oldBits ts largestTimespan params.nPowTargetTimespan params.powLimit
          hts_b.2.2.2 hts_le_lg hT32 hnoOvfl'
      have hlt_sm := retargetTarget_lt_mod256 oldBits smallestTimespan params.nPowTargetTimespan params.powLimit
      have hlt_bn := retargetTarget_lt_mod256 oldBits ts params.nPowTargetTimespan params.powLimit
      have hlt_lg := retargetTarget_lt_mod256 oldBits largestTimespan params.nPowTargetTimespan params.powLimit
      have hnorm_lo : norm256 smallestTarget ≤ norm256 bnNew := by
        unfold norm256; rw [Nat.mod_eq_of_lt hlt_sm, Nat.mod_eq_of_lt hlt_bn]; exact hle_lo
      have hnorm_hi : norm256 bnNew ≤ norm256 largestTarget := by
        unfold norm256; rw [Nat.mod_eq_of_lt hlt_bn, Nat.mod_eq_of_lt hlt_lg]; exact hle_hi
      have hobs_eq : observedNewTarget = (setCompact (getCompact bnNew false)).val := by
        simp [observedNewTarget, hnew_eq]
      rw [hobs_eq]
      exact ⟨setCompact_getCompact_mono smallestTarget bnNew hnorm_lo,
             setCompact_getCompact_mono bnNew largestTarget hnorm_hi⟩

/-- **Headline Theorem 4b (Full `getNextWorkRequired` → `permittedDifficultyTransition` Soundness):**
    For any non-empty descending chain `last :: rest` (at either a retarget or
    non-retarget height), the `nBits` produced by `getNextWorkRequired` always
    passes `permittedDifficultyTransition`! -/
theorem getNextWorkRequired_permitted
    (params : ConsensusParams) (last : BlockNode) (rest : List BlockNode)
    (blockTime : Int) (t : Nat)
    (hvalid : deriveTarget last.bits params.powLimit = some t)
    (hTpos : 0 < params.nPowTargetTimespan)
    (hT32 : params.nPowTargetTimespan * 4 < 2 ^ 32)
    (hnoOvfl : t * (params.nPowTargetTimespan * 4).toNat < MOD256)
    (hbip : params.enforceBIP94 = false ∨
            ((last :: rest).getD (difficultyAdjustmentInterval params - 1).toNat last).bits = last.bits ∨
            params.fPowAllowMinDifficultyBlocks = true) :
    permittedDifficultyTransition params (last.height + 1) last.bits
      (getNextWorkRequired (last :: rest) blockTime params) = true := by
  by_cases hmin : params.fPowAllowMinDifficultyBlocks = true
  · exact permittedDifficultyTransition_minDiff params (last.height + 1) last.bits _ hmin
  · have hminF : params.fPowAllowMinDifficultyBlocks = false := by
      cases h : params.fPowAllowMinDifficultyBlocks <;> simp_all
    by_cases hret : Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) = 0
    · rw [getNextWorkRequired_retarget last rest blockTime params hret]
      exact calculateNextWorkRequired_permitted params (last.height + 1) last.bits
        ((last :: rest).getD (difficultyAdjustmentInterval params - 1).toNat last).bits
        last.time ((last :: rest).getD (difficultyAdjustmentInterval params - 1).toNat last).time
        t hret hvalid hTpos hT32 hnoOvfl hbip
    · rw [getNextWorkRequired_nonRetarget last rest blockTime params hret hminF,
          permittedDifficultyTransition_nonRetarget_eq params (last.height + 1) last.bits last.bits hminF hret]
      simp

/-- Standard Bitcoin mainnet PoW limit (`0x00000000ffffffff...ffff = 2^224 - 1`). -/
def MAINNET_POW_LIMIT : Nat := 2 ^ 224 - 1

/-- Standard Bitcoin mainnet consensus parameters. -/
def mainnetParams : ConsensusParams :=
  { powLimit := MAINNET_POW_LIMIT
    nPowTargetTimespan := 1209600
    nPowTargetSpacing := 600
    fPowAllowMinDifficultyBlocks := false
    fPowNoRetargeting := false
    enforceBIP94 := false }

private theorem mainnet_no_mul_overflow (t : Nat) (ht : t ≤ norm256 MAINNET_POW_LIMIT) :
    t * (mainnetParams.nPowTargetTimespan * 4).toNat < MOD256 := by
  have hlim_lt : MAINNET_POW_LIMIT < MOD256 := by
    unfold MAINNET_POW_LIMIT MOD256
    have : 2 ^ 224 ≤ 2 ^ 256 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hnorm : norm256 MAINNET_POW_LIMIT = MAINNET_POW_LIMIT := Nat.mod_eq_of_lt hlim_lt
  rw [hnorm] at ht
  have ht224 : t < 2 ^ 224 := by unfold MAINNET_POW_LIMIT at ht; omega
  have h4t : (mainnetParams.nPowTargetTimespan * 4).toNat < 2 ^ 23 := by
    unfold mainnetParams; decide
  have hmul : t * (mainnetParams.nPowTargetTimespan * 4).toNat < 2 ^ 224 * 2 ^ 23 :=
    Nat.mul_lt_mul'' ht224 h4t
  rw [← Nat.pow_add] at hmul
  have h247 : 2 ^ 247 ≤ MOD256 := by
    unfold MOD256; exact Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- **Concrete Bitcoin Mainnet Corollary:**
    On Bitcoin mainnet (`2016`-block retarget interval, `14`-day target timespan,
    `powLimit = 2^224 - 1`), EVERY retarget computed by `calculateNextWorkRequired`
    from any valid previous target `oldBits` unconditionally passes
    `permittedDifficultyTransition` — no arithmetic side conditions required! -/
theorem mainnet_calculateNextWorkRequired_permitted
    (height : Int) (oldBits firstBits : UInt32) (lastTime firstTime : Int) (t : Nat)
    (hretarget : Int.tmod height 2016 = 0)
    (hvalid : deriveTarget oldBits mainnetParams.powLimit = some t) :
    permittedDifficultyTransition mainnetParams height oldBits
      (calculateNextWorkRequired oldBits firstBits lastTime firstTime mainnetParams) = true := by
  have hint : difficultyAdjustmentInterval mainnetParams = 2016 := by decide
  have hb := deriveTarget_some_bounds oldBits mainnetParams.powLimit t hvalid
  exact calculateNextWorkRequired_permitted mainnetParams height oldBits firstBits
    lastTime firstTime t
    (by rw [hint]; exact hretarget)
    hvalid
    (by decide)
    (by decide)
    (mainnet_no_mul_overflow t hb.2.1)
    (Or.inl rfl)

/-! ## Section 7: Headline Theorem 5 — BIP94 Retarget Anchor Preservation -/

/-- **Headline Theorem 5a (BIP94 Last-Block Independence):**
    Under BIP94 (`enforceBIP94 = true`, `fPowNoRetargeting = false`), the new
    retarget `nBits` is completely independent of `lastBits` — preventing a
    20-minute min-difficulty block at the end of a period from resetting network
    difficulty to `powLimit`. -/
theorem calculateNextWorkRequired_bip94_indep_lastBits
    (lastBits₁ lastBits₂ firstBits : UInt32) (lastTime firstTime : Int)
    (params : ConsensusParams)
    (hnoRetarget : params.fPowNoRetargeting = false)
    (hbip94 : params.enforceBIP94 = true) :
    calculateNextWorkRequired lastBits₁ firstBits lastTime firstTime params =
      calculateNextWorkRequired lastBits₂ firstBits lastTime firstTime params := by
  unfold calculateNextWorkRequired
  simp [hnoRetarget, hbip94]

/-- **Headline Theorem 5b (BIP94 Exact 4× Retarget Window Preservation):**
    Under BIP94 (`enforceBIP94 = true`, `fPowNoRetargeting = false`), for ANY
    `lastBits` (even min-difficulty `powLimitBits`), the decoded target produced
    by `calculateNextWorkRequired` stays within the exact 4× retarget window
    anchored at `firstBits`, and never exceeds `norm256 params.powLimit`. -/
theorem calculateNextWorkRequired_bip94_window
    (lastBits firstBits : UInt32) (lastTime firstTime : Int) (params : ConsensusParams)
    (hnoRetarget : params.fPowNoRetargeting = false)
    (hbip94 : params.enforceBIP94 = true)
    (hTpos : 0 < params.nPowTargetTimespan)
    (hT32 : params.nPowTargetTimespan * 4 < 2 ^ 32)
    (hnoOvfl : (setCompact firstBits).val * (params.nPowTargetTimespan * 4).toNat < MOD256) :
    let newBits := calculateNextWorkRequired lastBits firstBits lastTime firstTime params
    let minTarget := (setCompact (getCompact
      (retargetTarget firstBits (Int.tdiv params.nPowTargetTimespan 4)
        params.nPowTargetTimespan params.powLimit) false)).val
    let maxTarget := (setCompact (getCompact
      (retargetTarget firstBits (params.nPowTargetTimespan * 4)
        params.nPowTargetTimespan params.powLimit) false)).val
    minTarget ≤ (setCompact newBits).val ∧
    (setCompact newBits).val ≤ maxTarget ∧
    (setCompact newBits).val ≤ norm256 params.powLimit := by
  have hle_lim := (calculateNextWorkRequired_target_le_powLimit
    lastBits firstBits lastTime firstTime params hnoRetarget).1
  unfold calculateNextWorkRequired
  simp only [hnoRetarget, Bool.false_eq_true, ↓reduceIte, hbip94]
  let smallestTimespan := Int.tdiv params.nPowTargetTimespan 4
  let largestTimespan := params.nPowTargetTimespan * 4
  let ts := clampTimespan (lastTime - firstTime) params.nPowTargetTimespan
  have hts_b := clampedTimespan_bounds (lastTime - firstTime) params.nPowTargetTimespan hTpos
  have hsm_nn : 0 ≤ smallestTimespan := by
    change 0 ≤ Int.tdiv params.nPowTargetTimespan 4
    rw [Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt hTpos)]
    omega
  have hts_le_lg : ts ≤ largestTimespan := by
    have := hts_b.2.1; omega
  have hnoOvfl_ts : (setCompact firstBits).val * ts.toNat < MOD256 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnoOvfl
  have hle_lo := retargetTarget_mono_timespan firstBits smallestTimespan ts
    params.nPowTargetTimespan params.powLimit hsm_nn hts_b.1 (by omega) hnoOvfl_ts
  have hle_hi := retargetTarget_mono_timespan firstBits ts largestTimespan
    params.nPowTargetTimespan params.powLimit hts_b.2.2.2 hts_le_lg hT32 hnoOvfl
  have hlt_sm := retargetTarget_lt_mod256 firstBits smallestTimespan params.nPowTargetTimespan params.powLimit
  have hlt_bn := retargetTarget_lt_mod256 firstBits ts params.nPowTargetTimespan params.powLimit
  have hlt_lg := retargetTarget_lt_mod256 firstBits largestTimespan params.nPowTargetTimespan params.powLimit
  have hnorm_lo : norm256 (retargetTarget firstBits smallestTimespan params.nPowTargetTimespan params.powLimit) ≤
      norm256 (retargetTarget firstBits ts params.nPowTargetTimespan params.powLimit) := by
    unfold norm256; rw [Nat.mod_eq_of_lt hlt_sm, Nat.mod_eq_of_lt hlt_bn]; exact hle_lo
  have hnorm_hi : norm256 (retargetTarget firstBits ts params.nPowTargetTimespan params.powLimit) ≤
      norm256 (retargetTarget firstBits largestTimespan params.nPowTargetTimespan params.powLimit) := by
    unfold norm256; rw [Nat.mod_eq_of_lt hlt_bn, Nat.mod_eq_of_lt hlt_lg]; exact hle_hi
  refine ⟨setCompact_getCompact_mono _ _ hnorm_lo,
          setCompact_getCompact_mono _ _ hnorm_hi, ?_⟩
  simpa [calculateNextWorkRequired, hnoRetarget, hbip94] using hle_lim

/-- **Headline Theorem 5c (BIP94 Presync Soundness Relative to `firstBits`):**
    Under BIP94 (`enforceBIP94 = true`, `fPowNoRetargeting = false`), at a retarget
    height, the new `nBits` produced by `calculateNextWorkRequired` for ANY `lastBits`
    always satisfies `permittedDifficultyTransition` relative to the period's first
    block `firstBits`. -/
theorem calculateNextWorkRequired_bip94_permitted_from_firstBits
    (params : ConsensusParams) (height : Int) (lastBits firstBits : UInt32)
    (lastTime firstTime : Int) (t : Nat)
    (hnoRetarget : params.fPowNoRetargeting = false)
    (hbip94 : params.enforceBIP94 = true)
    (hretarget : Int.tmod height (difficultyAdjustmentInterval params) = 0)
    (hvalid : deriveTarget firstBits params.powLimit = some t)
    (hTpos : 0 < params.nPowTargetTimespan)
    (hT32 : params.nPowTargetTimespan * 4 < 2 ^ 32)
    (hnoOvfl : t * (params.nPowTargetTimespan * 4).toNat < MOD256) :
    permittedDifficultyTransition params height firstBits
      (calculateNextWorkRequired lastBits firstBits lastTime firstTime params) = true := by
  rw [calculateNextWorkRequired_bip94_indep_lastBits lastBits firstBits firstBits
        lastTime firstTime params hnoRetarget hbip94]
  exact calculateNextWorkRequired_permitted params height firstBits firstBits
    lastTime firstTime t hretarget hvalid hTpos hT32 hnoOvfl (Or.inr (Or.inl rfl))

/-- When `firstBits = lastBits`, enabling BIP94 does not alter `calculateNextWorkRequired`. -/
theorem calculateNextWorkRequired_bip94_eq_of_same_bits
    (bits : UInt32) (lastTime firstTime : Int) (params : ConsensusParams) :
    calculateNextWorkRequired bits bits lastTime firstTime { params with enforceBIP94 := true } =
      calculateNextWorkRequired bits bits lastTime firstTime { params with enforceBIP94 := false } := by
  unfold calculateNextWorkRequired
  simp

end Pow
