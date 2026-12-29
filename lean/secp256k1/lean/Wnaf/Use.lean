import Wnaf.Spec
import Scalar.Split

namespace Wnaf

open Scalar Modinv

theorem fits_of_bound (r : Sc) (hr : sval r < N) (B : Nat) (hB : B ≤ 2 ^ 128) (hB2 : B < N - 2 ^ 255)
    (h : sval r < B ∨ (N - sval r) % N < B) : absval r < 2 ^ (129 - 1) := by
  have hN1 : (2 : Nat) ^ 255 < N := by decide
  have hN2 : N < 2 ^ 256 := by decide
  simp only [absval]
  rcases h with h | h
  · have : ¬ 2 ^ 255 ≤ sval r := by have : (2:Nat) ^ 128 < 2 ^ 255 := by decide
                                    omega
    simp only [this, ite_false]; omega
  · rcases Nat.eq_zero_or_pos (sval r) with h0 | h0
    · have : ¬ 2 ^ 255 ≤ sval r := by omega
      simp only [this, ite_false]; rw [h0]; decide
    · have hm : (N - sval r) % N = N - sval r := Nat.mod_eq_of_lt (by omega)
      rw [hm] at h
      have : 2 ^ 255 ≤ sval r := by omega
      simp only [this, ite_true]; omega

theorem k1b_ok : K1B ≤ 2 ^ 128 ∧ K1B < N - 2 ^ 255 := by decide
theorem k2b_ok : K2B ≤ 2 ^ 128 ∧ K2B < N - 2 ^ 255 := by decide

theorem split_lambda_fits (chk : Bool) (k : Sc) (hk : sval k < N) :
    ∃ r1 r2, split_lambda chk k = some (r1, r2) ∧ sval r1 < N ∧ sval r2 < N ∧
      (sval r1 + sval r2 * LAM) % N = sval k ∧
      absval r1 < 2 ^ (129 - 1) ∧ absval r2 < 2 ^ (129 - 1) := by
  obtain ⟨r1, r2, h, h1, h2, h3, b1, b2⟩ := split_lambda_spec chk k hk
  exact ⟨r1, r2, h, h1, h2, h3, fits_of_bound r1 h1 K1B k1b_ok.1 k1b_ok.2 b1,
    fits_of_bound r2 h2 K2B k2b_ok.1 k2b_ok.2 b2⟩

theorem half_fits (r : Sc) (hr : sval r < 2 ^ 128) : absval r < 2 ^ (129 - 1) := by
  have : ¬ 2 ^ 255 ≤ sval r := by have : (2:Nat) ^ 128 < 2 ^ 255 := by decide
                                  omega
  simp only [absval, this, ite_false]; omega

theorem i8_id (x : Int) (h1 : -128 ≤ x) (h2 : x < 128) : i8 x = x := by
  unfold i8 Int.bmod
  simp only
  split <;> omega

theorem small_digit (w : Nat) (hw : w ≤ 8) (x : Int) (h : Digit w x) : i8 x = x := by
  have hp : (2 : Int) ^ (w - 1) ≤ 2 ^ 7 := by exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : w - 1 ≤ 7)
  obtain ⟨_, h1, h3⟩ := h
  exact i8_id x (by omega) (by omega)

theorem ecmult_wnaf_small_spec (chk : Bool) (wnaf0 : Nat → Int) (len w : Nat) (a : Sc) (ha : sval a < N)
    (hlen1 : 1 ≤ len) (hlen : len ≤ 256) (hw2 : 2 ≤ w) (hw8 : w ≤ 8)
    (hfit : absval a < 2 ^ (len - 1)) :
    ∃ d d' ret, ecmult_wnaf chk wnaf0 len a w = some (d, ret) ∧
      ecmult_wnaf_small chk wnaf0 len a w = some (d', ret) ∧ ∀ i : Nat, i < len → d' i = d i := by
  obtain ⟨d, ret, h, _, hdig, _, _, _, _, _⟩ :=
    ecmult_wnaf_spec chk wnaf0 len w a ha hlen1 hlen hw2 (by omega) hfit
  refine ⟨d, fun i => if (i : Int) < len then i8 (d i) else wnaf0 i, ret, h, ?_, ?_⟩
  · have hc : (2 ≤ (w : Int) && (w : Int) ≤ 8) = true := by simp; omega
    simp only [ecmult_wnaf_small, vcheck, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      Option.bind_eq_bind, Option.bind_some, h]
    rfl
  · intro i hi
    have hi' : (i : Int) < len := by omega
    simp only [hi', ↓reduceIte]
    by_cases hz : d i = 0
    · rw [hz]; rfl
    · exact small_digit w hw8 (d i) (hdig i hi hz)

theorem small_sgnval (r : Sc) (hr : sval r < 2 ^ 128) : sgnval r = sval r := by
  have : ¬ 2 ^ 255 ≤ sval r := by have : (2:Nat) ^ 128 < 2 ^ 255 := by decide
                                  omega
  simp only [sgnval, this, ite_false]

theorem split_128_fits (chk : Bool) (k : Sc) (hk : sval k < N) :
    ∃ r1 r2, split_128 chk k = some (r1, r2) ∧ sval r1 + 2 ^ 128 * sval r2 = sval k ∧
      sval r1 < 2 ^ 128 ∧ sval r2 < 2 ^ 128 := by
  obtain ⟨r1, r2, h, h1, h2, h3⟩ := split_128_spec chk k hk
  have hN : N < 2 ^ 256 := by decide
  refine ⟨r1, r2, h, h3, ?_, ?_⟩
  · rw [h1]; exact Nat.mod_lt _ (by decide)
  · rw [h2, Nat.div_lt_iff_lt_mul (by decide)]; omega

theorem wnaf_split_128 (chk : Bool) (wnaf0 : Nat → Int) (k : Sc) (hk : sval k < N) (w : Nat)
    (hw2 : 2 ≤ w) (hw30 : w ≤ 30) :
    ∃ r1 r2 d1 ret1 d2 ret2, split_128 chk k = some (r1, r2) ∧
      ecmult_wnaf chk wnaf0 129 r1 w = some (d1, ret1) ∧ ecmult_wnaf chk wnaf0 129 r2 w = some (d2, ret2) ∧
      wsum d1 129 + 2 ^ 128 * wsum d2 129 = sval k := by
  obtain ⟨r1, r2, h, hs, b1, b2⟩ := split_128_fits chk k hk
  have hN : (2 : Nat) ^ 128 < N := by decide
  obtain ⟨d1, ret1, e1, s1, _⟩ := ecmult_wnaf_spec chk wnaf0 129 w r1 (by omega) (by decide) (by decide) hw2 hw30
    (half_fits r1 b1)
  obtain ⟨d2, ret2, e2, s2, _⟩ := ecmult_wnaf_spec chk wnaf0 129 w r2 (by omega) (by decide) (by decide) hw2 hw30
    (half_fits r2 b2)
  refine ⟨r1, r2, d1, ret1, d2, ret2, h, e1, e2, ?_⟩
  rw [s1, s2, small_sgnval r1 b1, small_sgnval r2 b2]
  omega

theorem wnaf_split_lambda (chk : Bool) (wnaf0 : Nat → Int) (k : Sc) (hk : sval k < N) (w : Nat)
    (hw2 : 2 ≤ w) (hw30 : w ≤ 30) :
    ∃ r1 r2 d1 ret1 d2 ret2, split_lambda chk k = some (r1, r2) ∧
      ecmult_wnaf chk wnaf0 129 r1 w = some (d1, ret1) ∧ ecmult_wnaf chk wnaf0 129 r2 w = some (d2, ret2) ∧
      (wsum d1 129 + wsum d2 129 * LAM) % N = sval k := by
  obtain ⟨r1, r2, h, h1, h2, h3, f1, f2⟩ := split_lambda_fits chk k hk
  obtain ⟨d1, ret1, e1, s1, _⟩ := ecmult_wnaf_spec chk wnaf0 129 w r1 h1 (by decide) (by decide) hw2 hw30 f1
  obtain ⟨d2, ret2, e2, s2, _⟩ := ecmult_wnaf_spec chk wnaf0 129 w r2 h2 (by decide) (by decide) hw2 hw30 f2
  refine ⟨r1, r2, d1, ret1, d2, ret2, h, e1, e2, ?_⟩
  rw [s1, s2]
  have ht : ∀ r : Sc, ∃ t : Int, sgnval r = sval r - N * t := by
    intro r
    unfold sgnval
    split
    · exact ⟨1, by omega⟩
    · exact ⟨0, by omega⟩
  obtain ⟨t1, ht1⟩ := ht r1
  obtain ⟨t2, ht2⟩ := ht r2
  rw [ht1, ht2]
  have e : ((sval r1 : Int) - N * t1 + ((sval r2 : Int) - N * t2) * LAM) =
      ((sval r1 + sval r2 * LAM : Nat) : Int) + N * (-t1 - t2 * LAM) := by
    rw [Int.natCast_add, Int.natCast_mul]; grind
  rw [e, Int.add_mul_emod_self_left]
  exact_mod_cast h3

end Wnaf
