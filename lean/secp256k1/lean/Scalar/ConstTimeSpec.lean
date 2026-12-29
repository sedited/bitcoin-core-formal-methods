import Scalar.ConstTime
import Scalar.Split

namespace Scalar

open Field Modinv

theorem or_shr_shl (x y : UInt64) : ((x >>> 1) ||| (y <<< 63)).toNat = x.toNat / 2 + y.toNat % 2 * 2 ^ 63 := by
  have hx : (x >>> 1).toNat = x.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hy : (y <<< 63).toNat = (y.toNat % 2) <<< 63 := by
    rw [UInt64.toNat_shiftLeft]
    simp only [Nat.shiftLeft_eq, UInt64.toNat_ofNat]
    have := y.toNat_lt
    rw [show (63 : Nat) % 2 ^ 64 % 64 = 63 from rfl]
    omega
  rw [UInt64.toNat_or, hx, hy, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by have := x.toNat_lt; omega),
    Nat.shiftLeft_eq]
  omega

theorem mask_and (x m : UInt64) (h : m = 0 ∨ m = 0xFFFFFFFFFFFFFFFF) :
    (x &&& m).toNat = if m = 0 then 0 else x.toNat := by
  rcases h with rfl | rfl
  · simp
  · simp only [show ¬ ((0xFFFFFFFFFFFFFFFF : UInt64) = 0) from by decide, ite_false]
    rw [UInt64.toNat_and]
    simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [show (18446744073709551615 : Nat) = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt x.toNat_lt]

theorem mask_val (a : UInt64) :
    (0 - (a &&& 1) = 0 ∧ a.toNat % 2 = 0) ∨ (0 - (a &&& 1) = 0xFFFFFFFFFFFFFFFF ∧ a.toNat % 2 = 1) := by
  have h1 : (a &&& 1).toNat = a.toNat % 2 := by
    rw [UInt64.toNat_and]; simp [Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one a.toNat with h | h
  · left
    have : a &&& 1 = 0 := UInt64.toNat_inj.mp (by rw [h1, h]; rfl)
    rw [this]; exact ⟨rfl, h⟩
  · right
    have : a &&& 1 = 1 := UInt64.toNat_inj.mp (by rw [h1, h]; rfl)
    rw [this]; exact ⟨by decide, h⟩

theorem scalar_half_spec (chk : Bool) (a : Sc) (ha : sval a < N) :
    ∃ r, scalar_half chk a = some r ∧ sval r = (sval a + sval a % 2 * N) / 2 ∧ sval r < N := by
  have a0 := a.d0.toNat_lt; have a1 := a.d1.toNat_lt; have a2 := a.d2.toNat_lt; have a3 := a.d3.toNat_lt
  have hw0 := or_shr_shl a.d0 a.d1
  have hw1 := or_shr_shl a.d1 a.d2
  have hw2 := or_shr_shl a.d2 a.d3
  have hs3 : (a.d3 >>> 1).toNat = a.d3.toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have hsv : sval a % 2 = a.d0.toNat % 2 := by simp only [sval]; omega
  rcases mask_val a.d0 with ⟨hm, ho⟩ | ⟨hm, ho⟩
  · have z0 := mask_and (N_H_0 + 1) _ (Or.inl hm)
    have z1 := mask_and N_H_1 _ (Or.inl hm)
    have z2 := mask_and N_H_2 _ (Or.inl hm)
    have z3 := mask_and N_H_3 _ (Or.inl hm)
    simp only [hm, ite_true] at z0 z1 z2 z3
    have hval : (a.d0.toNat / 2 + a.d1.toNat % 2 * 2 ^ 63) + 2 ^ 64 * (a.d1.toNat / 2 + a.d2.toNat % 2 * 2 ^ 63) +
        2 ^ 128 * (a.d2.toNat / 2 + a.d3.toNat % 2 * 2 ^ 63) + 2 ^ 192 * (a.d3.toNat / 2) = (sval a + sval a % 2 * N) / 2 := by
      rw [hsv, ho]; simp only [sval]; omega
    simp only [scalar_half, hm]
    rw [sv_bind chk a _ ha, rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
    simp only [u128_accum_u64]
    have hlt : (sval a + sval a % 2 * N) / 2 < N := by rw [hsv, ho]; simp only [N] at *; omega
    generalize hR : (⟨_, _, _, _⟩ : Sc) = R
    have hRv : sval R = (sval a + sval a % 2 * N) / 2 := by
      rw [← hR, ← hval]
      simp only [sval, to_u64_toNat, UInt64.toNat_add, hw0, hw1, hw2, hs3, z0, z1, z2, z3]
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      omega
    refine ⟨R, ?_, hRv, by rw [hRv]; exact hlt⟩
    cases chk
    · rfl
    · simp only [ite_true]
      rw [rshift_bind _ _ (by decide)]
      simp only [hw0, hw1, hw2, hs3, z0, z1, z2, z3]
      rw [vbind _ ?_, sv_bind true R _ (by rw [hRv]; exact hlt)]
      · rfl
      · simp only [beq_iff_eq]
        apply UInt64.toNat_inj.mp
        simp only [to_u64_toNat]
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        simp only [sval, N] at *
        simp only [Nat.reducePow, UInt64.toNat_zero] at *
        omega
  · have z0 := mask_and (N_H_0 + 1) _ (Or.inr hm)
    have z1 := mask_and N_H_1 _ (Or.inr hm)
    have z2 := mask_and N_H_2 _ (Or.inr hm)
    have z3 := mask_and N_H_3 _ (Or.inr hm)
    simp only [hm, show ¬ ((0xFFFFFFFFFFFFFFFF : UInt64) = 0) from by decide, ite_false] at z0 z1 z2 z3
    have c0 : (N_H_0 + 1).toNat = 16134479119472337057 := by decide
    have c1 : N_H_1.toNat = 6725966010171805725 := by decide
    have c2 : N_H_2.toNat = 18446744073709551615 := by decide
    have c3 : N_H_3.toNat = 9223372036854775807 := by decide
    rw [c0] at z0
    rw [c1] at z1
    rw [c2] at z2
    rw [c3] at z3
    simp only [scalar_half, hm]
    rw [sv_bind chk a _ ha, rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
    simp only [u128_accum_u64]
    have hlt : (sval a + sval a % 2 * N) / 2 < N := by rw [hsv, ho]; simp only [sval, N] at *; omega
    generalize hR : (⟨_, _, _, _⟩ : Sc) = R
    have hRv : sval R = (sval a + sval a % 2 * N) / 2 := by
      rw [← hR, hsv, ho]
      simp only [sval, to_u64_toNat, UInt64.toNat_add, hw0, hw1, hw2, hs3, z0, z1, z2, z3]
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      simp only [sval, N] at *
      omega
    refine ⟨R, ?_, hRv, by rw [hRv]; exact hlt⟩
    cases chk
    · rfl
    · simp only [ite_true]
      rw [rshift_bind _ _ (by decide)]
      simp only [hw0, hw1, hw2, hs3, z0, z1, z2, z3]
      rw [vbind _ ?_, sv_bind true R _ (by rw [hRv]; exact hlt)]
      · rfl
      · simp only [beq_iff_eq]
        apply UInt64.toNat_inj.mp
        simp only [to_u64_toNat]
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        simp only [sval, N] at *
        simp only [Nat.reducePow, UInt64.toNat_zero] at *
        omega

theorem scalar_cmov_spec (chk : Bool) (r a : Sc) (flag : Int) (hf : flag = 0 ∨ flag = 1) (hr : sval r < N)
    (ha : sval a < N) : scalar_cmov chk r a flag = some (if flag = 1 then a else r) := by
  have hm : ∀ x : UInt64, x &&& ~~~(0 : UInt64) = x := fun x => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, show (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt x.toNat_lt
  have hz : ∀ x : UInt64, x &&& 0 = 0 := fun x => by apply UInt64.toNat_inj.mp; simp
  have ho : ∀ x : UInt64, x ||| 0 = x := fun x => by apply UInt64.toNat_inj.mp; simp
  have ho' : ∀ x : UInt64, 0 ||| x = x := fun x => by apply UInt64.toNat_inj.mp; simp
  unfold scalar_cmov
  rw [vbind _ (by simp [hf]), sv_bind chk a _ ha]
  rcases hf with rfl | rfl
  · simp only [show UInt64.ofInt 0 + ~~~(0 : UInt64) = ~~~0 from by decide, show ~~~(~~~(0 : UInt64)) = 0 from by decide,
      hm, hz, ho]
    rw [sv_bind chk _ _ hr]
    rfl
  · simp only [show UInt64.ofInt 1 + ~~~(0 : UInt64) = 0 from by decide, hz, ho', hm]
    rw [sv_bind chk _ _ ha]
    rfl

theorem scalar_cmov_sval (chk : Bool) (r a : Sc) (flag : Int) (hr : sval r < N) (ha : sval a < N)
    (hf : flag = 0 ∨ flag = 1) :
    ∃ o, scalar_cmov chk r a flag = some o ∧ sval o = (if flag = 1 then sval a else sval r) :=
  ⟨_, scalar_cmov_spec chk r a flag hf hr ha, by split <;> rfl⟩

end Scalar
