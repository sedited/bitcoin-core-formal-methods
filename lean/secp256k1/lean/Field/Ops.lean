import Field.Spec

namespace Field

open Modinv

theorem ofInt_toNat {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) : (UInt64.ofInt x).toNat = x.toNat := by
  rw [toNat_ofInt']
  omega

theorem impl_add_spec (r a : L5) (mr ma : Nat) (hr : MagOK mr r) (ha : MagOK ma a) (hm : mr + ma ≤ 32) :
    val (impl_add r a) = val r + val a ∧ MagOK (mr + ma) (impl_add r a) := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := hr
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  simp only [impl_add, val, MagOK] at *
  msimp
  omega

theorem impl_add_int_spec (r : L5) (m : Nat) (a : Int) (hr : MagOK m r) (ha0 : 0 ≤ a) (ha1 : a ≤ 0x7FFF)
    (hm : m ≤ 31) : val (impl_add_int r a) = val r + a.toNat ∧ MagOK (m + 1) (impl_add_int r a) := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := hr
  simp only [impl_add_int, val, MagOK] at *
  rw [UInt64.toNat_add, ofInt_toNat ha0 (by omega)]
  omega

theorem mulint_bound {n m a B : Nat} (h : n ≤ 2 * m * B) : n * a ≤ 2 * B * (m * a) := by
  calc n * a ≤ 2 * m * B * a := Nat.mul_le_mul_right a h
    _ = 2 * B * (m * a) := by
      rw [Nat.mul_assoc 2 m B, Nat.mul_comm m B, ← Nat.mul_assoc 2 B m, Nat.mul_assoc (2 * B) m a]

theorem impl_mul_int_spec (r : L5) (m : Nat) (a : Int) (hr : MagOK m r) (ha0 : 0 ≤ a) (ha1 : a ≤ 32)
    (hma : m * a.toNat ≤ 32) : val (impl_mul_int_unchecked r a) = a.toNat * val r ∧
      MagOK (m * a.toNat) (impl_mul_int_unchecked r a) := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := hr
  have b0 := mulint_bound (a := a.toNat) r0
  have b1 := mulint_bound (a := a.toNat) r1
  have b2 := mulint_bound (a := a.toNat) r2
  have b3 := mulint_bound (a := a.toNat) r3
  have b4 := mulint_bound (a := a.toNat) r4
  simp only [impl_mul_int_unchecked, val, MagOK] at *
  rw [UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_mul, UInt64.toNat_mul,
    ofInt_toNat ha0 (by omega)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by grind, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem sub_toNat (a b : UInt64) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt64.toNat_sub]; have := a.toNat_lt; omega

theorem impl_negate_spec (chk : Bool) (a : L5) (m mag : Nat) (ha : MagOK mag a) (hm : m ≤ 31) (hmag : mag ≤ m) :
    ∃ r, impl_negate_unchecked chk a (m : Int) = some r ∧ val r + val a = 2 * (m + 1) * P ∧ MagOK (m + 1) r := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := ha
  have hm1 : ((m : Int) + 1) = ((m + 1 : Nat) : Int) := by omega
  simp only [impl_negate_unchecked, i32, hm1]
  rw [ite_eq_left (by omega)]
  simp only [obind]
  have e1 : (UInt64.ofInt ((m + 1 : Nat) : Int)).toNat = m + 1 := by rw [ofInt_toNat (by omega) (by omega)]; omega
  have e2 : (UInt64.ofInt (m : Int)).toNat = m := by rw [ofInt_toNat (by omega) (by omega)]; omega
  rw [vbind _ (by simp only [u64_le, UInt64.toNat_mul, e1, e2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; wsimp; omega),
    vbind _ (by simp only [u64_le, UInt64.toNat_mul, e1, e2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; wsimp; omega),
    vbind _ (by simp only [u64_le, UInt64.toNat_mul, e1, e2, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, decide_eq_true_eq]; wsimp; omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [val, MagOK, P] at *
  have c0 : ((0xFFFFEFFFFFC2F : UInt64) * 2 * UInt64.ofInt ((m + 1 : Nat) : Int)).toNat = 9007190664804446 * (m + 1) := by
    simp only [UInt64.toNat_mul, e1, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; wsimp <;> omega
  have c1 : ((0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt ((m + 1 : Nat) : Int)).toNat = 9007199254740990 * (m + 1) := by
    simp only [UInt64.toNat_mul, e1, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; wsimp <;> omega
  have c4 : ((0x0FFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt ((m + 1 : Nat) : Int)).toNat = 562949953421310 * (m + 1) := by
    simp only [UInt64.toNat_mul, e1, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; wsimp <;> omega
  rw [sub_toNat _ _ (by rw [c0]; omega), sub_toNat _ _ (by rw [c1]; omega), sub_toNat _ _ (by rw [c1]; omega),
    sub_toNat _ _ (by rw [c1]; omega), sub_toNat _ _ (by rw [c4]; omega), c0, c1, c4]
  omega

theorem half_mask (t0 : UInt64) :
    (-(t0 &&& 1)) >>> 12 = if t0.toNat % 2 = 1 then 0xFFFFFFFFFFFFF else 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_shiftRight, UInt64.toNat_neg, UInt64.toNat_and]
  simp only [UInt64.size, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, land_one, Nat.shiftRight_eq_div_pow]
  split <;> rename_i h <;> simp only [h, UInt64.toNat_ofNat] <;> omega

theorem impl_half_spec (chk : Bool) (r : L5) (m : Nat) (hr : MagOK m r) (hm : m ≤ 32) :
    ∃ o, impl_half chk r = some o ∧ 2 * val o = val r + (r.n0.toNat % 2) * P ∧ MagOK (m / 2 + 1) o := by
  obtain ⟨r0, r1, r2, r3, r4⟩ := hr
  obtain ⟨n0, n1, n2, n3, n4⟩ := r
  simp only at r0 r1 r2 r3 r4
  simp only [impl_half, half_mask]
  by_cases h : n0.toNat % 2 = 1
  · simp only [h, ite_true]
    rw [vbind _ (by rw [u64_beq]; msimp; simp only [land_one, decide_eq_true_eq]; omega)]
    refine ⟨_, rfl, ?_⟩
    simp only [val, MagOK, P]
    msimp
    simp only [land_one]
    omega
  · simp only [h, ite_false]
    rw [vbind _ (by rw [u64_beq]; msimp; simp only [land_one, decide_eq_true_eq]; omega)]
    refine ⟨_, rfl, ?_⟩
    simp only [val, MagOK, P]
    msimp
    simp only [land_one]
    omega

end Field
