import Scalar.Ops

namespace Scalar

open Modinv Field

theorem and_ones (x : UInt64) : x &&& 0xFFFFFFFFFFFFFFFF = x := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod x.toNat 64, Nat.mod_eq_of_lt x.toNat_lt]

theorem xor_ones (x : UInt64) : x ^^^ 0xFFFFFFFFFFFFFFFF = ~~~x := by
  apply UInt64.toBitVec_inj.mp
  rw [UInt64.toBitVec_xor, UInt64.toBitVec_not, show (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 by decide,
    BitVec.xor_allOnes]

theorem cond_negate_spec (chk : Bool) (r : Sc) (flag : Int) (hf : flag = 0 ∨ flag = 1) (hr : sval r < N) :
    ∃ o, cond_negate chk r flag = some (o, if flag = 1 then -1 else 1) ∧
      sval o = (if flag = 1 then (N - sval r) % N else sval r) := by
  have a0 := r.d0.toNat_lt; have a1 := r.d1.toNat_lt; have a2 := r.d2.toNat_lt; have a3 := r.d3.toNat_lt
  rcases hf with rfl | rfl
  · simp only [cond_negate]
    rw [show Field.i32 (-(0 : Int)) = some 0 from rfl, obind, is_zero_ok chk r hr, obind,
      vbind _ (by decide), sv_bind chk r _ hr]
    rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
    have hm : UInt64.ofInt 0 = 0 := rfl
    simp only [hm, UInt64.xor_zero, UInt64.and_zero, u128_accum_u64]
    by_cases hz : sval r = 0
    · have hn : UInt64.ofInt ((if decide (sval r = 0) = true then 1 else 0) - 1) = 0 := by
        simp only [hz, decide_true, ite_true, Int.sub_self]; rfl
      rw [hn]
      simp only [UInt64.and_zero]
      rw [sv_bind chk _ _ (by simp only [sval]; decide)]
      refine ⟨_, rfl, ?_⟩
      rw [hz]; simp [sval]
    · have hn : UInt64.ofInt ((if decide (sval r = 0) = true then 1 else 0) - 1) = 0xFFFFFFFFFFFFFFFF := by
        simp only [hz, decide_false, Bool.false_eq_true, ite_false]; decide
      rw [hn]
      simp only [and_ones]
      rw [sv_bind chk _ _ ?hlt]
      · refine ⟨_, rfl, ?_⟩
        simp only [sval, to_u64_toNat, UInt64.toNat_zero, Nat.add_zero] at *
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        simp only [ite_eq_right (show ¬ (0 : Int) = 1 by decide)]
        omega
      · simp only [sval, to_u64_toNat, UInt64.toNat_zero, Nat.add_zero] at *
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        omega
  · simp only [cond_negate]
    rw [show Field.i32 (-(1 : Int)) = some (-1) from rfl, obind, is_zero_ok chk r hr, obind,
      vbind _ (by decide), sv_bind chk r _ hr]
    rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
    have hm : UInt64.ofInt (-1) = 0xFFFFFFFFFFFFFFFF := rfl
    simp only [hm, xor_ones, and_ones, u128_accum_u64]
    by_cases hz : sval r = 0
    · have hn : UInt64.ofInt ((if decide (sval r = 0) = true then 1 else 0) - 1) = 0 := by
        simp only [hz, decide_true, ite_true, Int.sub_self]; rfl
      rw [hn]
      simp only [UInt64.and_zero]
      rw [sv_bind chk _ _ (by simp only [sval]; decide)]
      refine ⟨_, rfl, ?_⟩
      rw [hz]; simp [sval]
    · have hn : UInt64.ofInt ((if decide (sval r = 0) = true then 1 else 0) - 1) = 0xFFFFFFFFFFFFFFFF := by
        simp only [hz, decide_false, Bool.false_eq_true, ite_false]; decide
      rw [hn]
      simp only [and_ones]
      rw [sv_bind chk _ _ ?hlt2]
      · refine ⟨_, rfl, ?_⟩
        simp only [sval, to_u64_toNat, not_toNat, n0p, N_1, N_2, N_3, UInt64.toNat_ofNat] at *
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        simp only [ite_true]
        simp only [N] at *
        omega
      · simp only [sval, to_u64_toNat, not_toNat, n0p, N_1, N_2, N_3, UInt64.toNat_ofNat] at *
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        simp only [N] at *
        omega

def NH : Nat := (N - 1) / 2

theorem hi_key : ∀ c1 c2 c3 c4 c5 c6 : Bool,
    ((((0 : Int32) ||| (b2i c2 &&& ~~~(0 ||| b2i c1))) |||
      (b2i c5 &&& ~~~(((0 ||| b2i c1) ||| (b2i c3 &&& ~~~(0 ||| (b2i c2 &&& ~~~(0 ||| b2i c1))))) |||
        (b2i c4 &&& ~~~(0 ||| (b2i c2 &&& ~~~(0 ||| b2i c1))))))) |||
      (b2i c6 &&& ~~~(((0 ||| b2i c1) ||| (b2i c3 &&& ~~~(0 ||| (b2i c2 &&& ~~~(0 ||| b2i c1))))) |||
        (b2i c4 &&& ~~~(0 ||| (b2i c2 &&& ~~~(0 ||| b2i c1))))))) =
    if ((!c1 && c2) || (!c1 && !c3 && !c4 && (c5 || c6))) = true then 1 else 0 := by
  decide

theorem is_high_spec (chk : Bool) (a : Sc) (ha : sval a < N) :
    is_high chk a = some (if NH < sval a then 1 else 0) := by
  have a0 := a.d0.toNat_lt; have a1 := a.d1.toNat_lt; have a2 := a.d2.toNat_lt; have a3 := a.d3.toNat_lt
  simp only [is_high]
  rw [sv_bind chk a _ ha]
  simp only [hi_key, pure, Option.some.injEq]
  split <;> split <;> first
    | rfl
    | (rename_i h1 h2
       simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
         UInt64.lt_iff_toNat_lt, N_H_0, N_H_1, N_H_2, N_H_3, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod,
         gt_iff_lt] at h1
       simp only [NH, N, sval] at h2
       omega)

theorem u32_beq (a b : UInt32) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt32.toNat_inj.mp e)
    simp [h, this]

theorem b2u_shl (c : Bool) (s : UInt32) (hs : s.toNat < 64) :
    (b2u c <<< s.toUInt64).toNat = if c then 2 ^ s.toNat else 0 := by
  rw [UInt64.toNat_shiftLeft, b2u_toNat, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]
  cases c
  · simp
  · simp only [ite_true, Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hs)

end Scalar
