import Scalar.Inv
import Scalar.Arith
import Field.Bytes

namespace Scalar

open Modinv Field

def NC : Nat := 2 ^ 256 - N

theorem N_lt : N < 2 ^ 256 := by decide

theorem NC_eq : NC = 432420386565659656852420866394968145599 := by decide

theorem nc0 : N_C_0.toNat = 4624529908474429119 := by decide

theorem nc1 : N_C_1.toNat = 4994812053365940164 := by decide

theorem sval_lt (a : Sc) : sval a < 2 ^ 256 := by
  have := a.d0.toNat_lt; have := a.d1.toNat_lt; have := a.d2.toNat_lt; have := a.d3.toNat_lt
  simp only [sval]; omega

theorem accum_toNat (t : Nat) (x : UInt64) (h : t + x.toNat < 2 ^ 128) : u128_accum_u64 t x = t + x.toNat :=
  Nat.mod_eq_of_lt h

theorem sv_bind {β : Type} (chk : Bool) (s : Sc) (k : Unit → Option β) (h : sval s < N) :
    (scalar_verify chk s >>= k) = k () := by
  rw [scalar_verify_ok chk s h]; rfl

theorem reduce_spec (chk : Bool) (r : Sc) (o : UInt32) (ho : o.toNat ≤ 1)
    (h : (sval r + o.toNat * NC) % 2 ^ 256 < N) :
    ∃ r', reduce chk r o = some (r', o) ∧ sval r' = (sval r + o.toNat * NC) % 2 ^ 256 := by
  have e0 : (o.toUInt64 * N_C_0).toNat = o.toNat * 4624529908474429119 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, nc0]; omega
  have e1 : (o.toUInt64 * N_C_1).toNat = o.toNat * 4994812053365940164 := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, nc1]; omega
  have e2 : (o * N_C_2.toUInt32).toUInt64.toNat = o.toNat := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_mul, show N_C_2.toUInt32.toNat = 1 from rfl]; omega
  have r0 := r.d0.toNat_lt
  have r1 := r.d1.toNat_lt
  have r2 := r.d2.toNat_lt
  have r3 := r.d3.toNat_lt
  simp only [reduce]
  rw [vbind _ (by simp only [UInt32.le_iff_toNat_le, decide_eq_true_eq]; exact ho)]
  rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
  simp only [u128_accum_u64, e0, e1, e2]
  rw [sv_bind chk _ _ ?hlt]
  · refine ⟨_, rfl, ?_⟩
    simp only [sval, to_u64_toNat, NC_eq]
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    omega
  · simp only [sval, to_u64_toNat, NC_eq] at h ⊢
    simp (disch := omega) only [Nat.mod_eq_of_lt]
    omega

theorem co_int (a : Sc) : (check_overflow a).toInt = if N ≤ sval a then 1 else 0 := by
  rw [check_overflow_eq]; split <;> rfl

theorem ofint01 (c : Prop) [Decidable c] : (UInt32.ofInt (if c then 1 else 0)).toNat = if c then 1 else 0 := by
  split <;> rfl

theorem add_spec (chk : Bool) (a b : Sc) (ha : sval a < N) (hb : sval b < N) :
    ∃ r, add chk a b = some (r, if N ≤ sval a + sval b then 1 else 0) ∧ sval r = (sval a + sval b) % N := by
  have a0 := a.d0.toNat_lt; have a1 := a.d1.toNat_lt; have a2 := a.d2.toNat_lt; have a3 := a.d3.toNat_lt
  have b0 := b.d0.toNat_lt; have b1 := b.d1.toNat_lt; have b2 := b.d2.toNat_lt; have b3 := b.d3.toNat_lt
  simp only [add]
  rw [sv_bind chk a _ ha, sv_bind chk b _ hb]
  rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide),
    rshift_bind _ _ (by decide)]
  simp only [u128_accum_u64]
  generalize hS : (⟨_, _, _, _⟩ : Sc) = S
  generalize hC : u128_to_u64 _ = cy
  have hSv : sval S = (sval a + sval b) % 2 ^ 256 := by
    rw [← hS]; simp only [sval, to_u64_toNat]; simp (disch := omega) only [Nat.mod_eq_of_lt]; omega
  have hCv : cy.toNat = (sval a + sval b) / 2 ^ 256 := by
    rw [← hC]; simp only [sval, to_u64_toNat]; simp (disch := omega) only [Nat.mod_eq_of_lt]; omega
  have hN := N_lt
  have hov : ((cy.toNat : Int) + (check_overflow S).toInt) = if N ≤ sval a + sval b then 1 else 0 := by
    rw [co_int, hCv, hSv]
    by_cases h1 : N ≤ sval a + sval b
    · rw [ite_eq_left h1]
      by_cases h2 : 2 ^ 256 ≤ sval a + sval b
      · rw [ite_eq_right (by omega)]; omega
      · rw [ite_eq_left (by omega)]; omega
    · rw [ite_eq_right h1, ite_eq_right (by omega)]; omega
  rw [hov, vbind _ (by split <;> decide)]
  have ho := ofint01 (N ≤ sval a + sval b)
  obtain ⟨r, hr, hrv⟩ := reduce_spec chk S (UInt32.ofInt (if N ≤ sval a + sval b then 1 else 0))
    (by rw [ho]; split <;> omega) (by rw [ho, hSv, NC_eq]; split <;> simp only [N] at * <;> omega)
  rw [hr, obind, sv_bind chk r _ (by rw [hrv, ho, hSv, NC_eq]; split <;> simp only [N] at * <;> omega)]
  refine ⟨r, rfl, ?_⟩
  rw [hrv, ho, hSv, NC_eq]
  split <;> simp only [N] at * <;> omega

theorem be64_toNat (a : Nat → UInt8) (o : Nat) :
    (read_be64 a o).toNat = (a o).toNat * 2 ^ 56 + (a (o + 1)).toNat * 2 ^ 48 + (a (o + 2)).toNat * 2 ^ 40 +
      (a (o + 3)).toNat * 2 ^ 32 + (a (o + 4)).toNat * 2 ^ 24 + (a (o + 5)).toNat * 2 ^ 16 +
      (a (o + 6)).toNat * 2 ^ 8 + (a (o + 7)).toNat := by
  have := u8_lt (a o); have := u8_lt (a (o + 1)); have := u8_lt (a (o + 2)); have := u8_lt (a (o + 3))
  have := u8_lt (a (o + 4)); have := u8_lt (a (o + 5)); have := u8_lt (a (o + 6)); have := u8_lt (a (o + 7))
  simp only [read_be64]
  bsimp
  simp (disch := omega) only [Nat.mod_eq_of_lt]
  simp only [Nat.or_assoc]
  simp (disch := omega) only [or_disj 8, or_disj 16, or_disj 24, or_disj 32, or_disj 40, or_disj 48, or_disj 56]
  omega

theorem b32_sval (b : Nat → UInt8) : sval ⟨read_be64 b 24, read_be64 b 16, read_be64 b 8, read_be64 b 0⟩ = b32 b := by
  simp only [sval, be64_toNat, b32, bv, Nat.reduceAdd]
  omega

theorem set_b32_spec (chk : Bool) (b : Nat → UInt8) :
    ∃ r, set_b32 chk b = some (r, if N ≤ b32 b then 1 else 0) ∧ sval r = b32 b % N := by
  have hv := b32_sval b
  have hlt := sval_lt ⟨read_be64 b 24, read_be64 b 16, read_be64 b 8, read_be64 b 0⟩
  rw [hv] at hlt
  have hN := N_lt
  have ho : (check_overflow ⟨read_be64 b 24, read_be64 b 16, read_be64 b 8, read_be64 b 0⟩).toUInt32.toNat =
      if N ≤ b32 b then 1 else 0 := by
    rw [check_overflow_eq, hv]; split <;> rfl
  simp only [set_b32]
  obtain ⟨r, hr, hrv⟩ := reduce_spec chk _ _ (by rw [ho]; split <;> omega)
    (by rw [ho, hv, NC_eq]; split <;> simp only [N] at * <;> omega)
  rw [hr, obind, sv_bind chk r _ (by rw [hrv, ho, hv, NC_eq]; split <;> simp only [N] at * <;> omega)]
  refine ⟨r, ?_, ?_⟩
  · simp only [pure, ho]; split <;> rfl
  · rw [hrv, ho, hv, NC_eq]; split <;> simp only [N] at * <;> omega

theorem set_b32_seckey_spec (chk : Bool) (b : Nat → UInt8) :
    ∃ r, set_b32_seckey chk b = some (r, decide (b32 b < N ∧ b32 b ≠ 0)) ∧ sval r = b32 b % N := by
  obtain ⟨r, hr, hrv⟩ := set_b32_spec chk b
  have hrl : sval r < N := by rw [hrv]; exact Nat.mod_lt _ (by decide)
  simp only [set_b32_seckey]
  rw [hr, obind, sv_bind chk r _ hrl, is_zero_ok chk r hrl, obind]
  refine ⟨r, ?_, hrv⟩
  simp only [pure, Option.some.injEq, Prod.mk.injEq, true_and]
  rw [hrv]
  by_cases h : N ≤ b32 b
  · have : ¬ b32 b < N := by omega
    simp [h, this]
  · simp only [h, ite_false]
    have : b32 b % N = b32 b := Nat.mod_eq_of_lt (by omega)
    rw [this]
    by_cases h0 : b32 b = 0 <;> simp [h0] <;> omega

theorem get_b32_spec (chk : Bool) (a : Sc) (ha : sval a < N) :
    ∃ l, get_b32 chk a = some l ∧ l.length = 32 ∧ bval l = sval a := by
  simp only [get_b32]
  rw [sv_bind chk a _ ha]
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [bval, List.foldl_append, fold_be64, sval]
  omega

theorem set_int_spec (chk : Bool) (v : UInt32) : ∃ r, set_int chk v = some r ∧ sval r = v.toNat := by
  have hv : sval ⟨v.toUInt64, 0, 0, 0⟩ = v.toNat := by simp [sval]
  have := v.toNat_lt
  simp only [set_int]
  rw [sv_bind chk _ _ (by rw [hv]; simp only [N]; omega)]
  exact ⟨_, rfl, hv⟩

theorem sval_inj (a b : Sc) (h : sval a = sval b) : a = b := by
  have := a.d0.toNat_lt; have := a.d1.toNat_lt; have := a.d2.toNat_lt; have := a.d3.toNat_lt
  have := b.d0.toNat_lt; have := b.d1.toNat_lt; have := b.d2.toNat_lt; have := b.d3.toNat_lt
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [sval] at *
  have e0 : a0.toNat = b0.toNat := by omega
  have e1 : a1.toNat = b1.toNat := by omega
  have e2 : a2.toNat = b2.toNat := by omega
  have e3 : a3.toNat = b3.toNat := by omega
  rw [UInt64.toNat_inj.mp e0, UInt64.toNat_inj.mp e1, UInt64.toNat_inj.mp e2, UInt64.toNat_inj.mp e3]

theorem xor_zero (x y : UInt64) : (x ^^^ y = 0) ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simp only [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero, UInt64.zero_xor] at this
    exact this
  · intro h; subst h; exact UInt64.xor_self

theorem eq_spec (chk : Bool) (a b : Sc) (ha : sval a < N) (hb : sval b < N) :
    eq chk a b = some (decide (sval a = sval b)) := by
  simp only [eq]
  rw [sv_bind chk a _ ha, sv_bind chk b _ hb]
  simp only [pure, Option.some.injEq]
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, UInt64.or_eq_zero_iff, xor_zero, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
    simp only [sval, h0, h1, h2, h3]
  · intro h
    have := sval_inj a b h
    subst this
    exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

theorem split_128_spec (chk : Bool) (k : Sc) (hk : sval k < N) :
    ∃ r1 r2, split_128 chk k = some (r1, r2) ∧ sval r1 = sval k % 2 ^ 128 ∧ sval r2 = sval k / 2 ^ 128 ∧
      sval r1 + 2 ^ 128 * sval r2 = sval k := by
  have := k.d0.toNat_lt; have := k.d1.toNat_lt; have := k.d2.toNat_lt; have := k.d3.toNat_lt
  simp only [split_128]
  rw [sv_bind chk k _ hk, sv_bind chk _ _ (by simp only [sval, N] at *; simp; omega),
    sv_bind chk _ _ (by simp only [sval, N] at *; simp; omega)]
  refine ⟨_, _, rfl, ?_, ?_, ?_⟩ <;> simp only [sval] <;> simp <;> omega

theorem not_toNat (x : UInt64) : (~~~x).toNat = 2 ^ 64 - 1 - x.toNat := by
  rw [UInt64.toNat_not]

theorem n0p : (N_0 + 1).toNat = 13822214165235122498 := by decide

theorem negate_spec (chk : Bool) (a : Sc) (ha : sval a < N) :
    ∃ r, negate chk a = some r ∧ sval r = (N - sval a) % N := by
  have a0 := a.d0.toNat_lt; have a1 := a.d1.toNat_lt; have a2 := a.d2.toNat_lt; have a3 := a.d3.toNat_lt
  simp only [negate]
  rw [is_zero_ok chk a ha, obind, sv_bind chk a _ ha]
  rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
  simp only [u128_accum_u64]
  by_cases hz : sval a = 0
  · have hb : (decide (sval a = 0) == false) = false := by simp [hz]
    rw [hb]
    have hm : (0xFFFFFFFFFFFFFFFF : UInt64) * b2u false = 0 := by decide
    rw [hm]
    simp only [UInt64.and_zero]
    rw [sv_bind chk _ _ (by simp only [sval]; decide)]
    refine ⟨_, rfl, ?_⟩
    rw [hz]; simp [sval]
  · have hb : (decide (sval a = 0) == false) = true := by simp [hz]
    rw [hb]
    have hm : (0xFFFFFFFFFFFFFFFF : UInt64) * b2u true = 0xFFFFFFFFFFFFFFFF := by decide
    rw [hm]
    have hand : ∀ x : UInt64, x &&& 0xFFFFFFFFFFFFFFFF = x := by
      intro x; apply UInt64.toNat_inj.mp
      simp only [UInt64.toNat_and, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      rw [Nat.and_two_pow_sub_one_eq_mod x.toNat 64, Nat.mod_eq_of_lt x.toNat_lt]
    simp only [hand]
    rw [sv_bind chk _ _ ?hlt]
    · refine ⟨_, rfl, ?_⟩
      simp only [sval, to_u64_toNat, not_toNat, n0p, N_1, N_2, N_3, UInt64.toNat_ofNat] at *
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      simp only [N] at *
      omega
    · simp only [sval, to_u64_toNat, not_toNat, n0p, N_1, N_2, N_3, UInt64.toNat_ofNat] at *
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      simp only [N] at *
      omega

end Scalar
