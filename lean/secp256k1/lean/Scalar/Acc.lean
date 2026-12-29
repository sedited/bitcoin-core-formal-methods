import Scalar.Ops
import Scalar.MulImpl

namespace Scalar

open Modinv Field

def av (s : A3) : Nat := s.c0.toNat + 2 ^ 64 * s.c1.toNat + 2 ^ 128 * s.c2.toNat

theorem prod_le (a b : UInt64) : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by have := a.toNat_lt; omega) (by have := b.toNat_lt; omega)

theorem hi_lo (a b : UInt64) : (u128_hi (u128_mul a b)).toNat = a.toNat * b.toNat / 2 ^ 64 ∧
    (u128_to_u64 (u128_mul a b)).toNat = a.toNat * b.toNat % 2 ^ 64 := by
  have := prod_le a b
  rw [u128_hi, UInt64.toNat_ofNat', to_u64_toNat, u128_mul_eq, Nat.shiftRight_eq_div_pow]
  exact ⟨Nat.mod_eq_of_lt (by omega), rfl⟩

theorem b2u_t : b2u true = 1 := rfl

theorem b2u_f : b2u false = 0 := rfl

theorem lt_t {x y : UInt64} (h : x < y) : decide (x < y) = true := decide_eq_true h

theorem lt_f {x y : UInt64} (h : ¬ x < y) : decide (x < y) = false := decide_eq_false h

macro "ulin" : tactic => `(tactic| (simp only [av, UInt64.toNat_add, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
  UInt64.toNat_ofNat, b2u_toNat, Nat.reducePow, Nat.reduceMod, ite_true, ite_false, decide_true, decide_false,
  Bool.false_eq_true, ge_iff_le, UInt64.toNat_zero, UInt64.toNat_one] at *; omega))

theorem muladd_spec (chk : Bool) (s : A3) (a b : UInt64) (h : av s + a.toNat * b.toNat < 2 ^ 192) :
    ∃ s', muladd chk s a b = some s' ∧ av s' = av s + a.toNat * b.toNat := by
  have hab := prod_le a b
  have h0 := s.c0.toNat_lt; have h1 := s.c1.toNat_lt; have h2 := s.c2.toNat_lt
  obtain ⟨hth, htl⟩ := hi_lo a b
  simp only [muladd]
  generalize u128_hi (u128_mul a b) = th at hth ⊢
  generalize u128_to_u64 (u128_mul a b) = tl at htl ⊢
  generalize a.toNat * b.toNat = P at hab h hth htl ⊢
  have hl := tl.toNat_lt
  by_cases k1 : s.c0 + tl < tl
  · simp only [k1, decide_true, b2u_t]
    by_cases k2 : s.c1 + (th + 1) < th + 1
    · simp only [k2, decide_true, b2u_t]
      rw [vbind _ (by simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; right; intro hc
                      have := congrArg UInt64.toNat hc; ulin)]
      exact ⟨_, rfl, by ulin⟩
    · simp only [k2, decide_false, b2u_f]
      rw [vbind _ (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; ulin)]
      exact ⟨_, rfl, by ulin⟩
  · simp only [k1, decide_false, b2u_f]
    by_cases k2 : s.c1 + (th + 0) < th + 0
    · simp only [k2, decide_true, b2u_t]
      rw [vbind _ (by simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; right; intro hc
                      have := congrArg UInt64.toNat hc; ulin)]
      exact ⟨_, rfl, by ulin⟩
    · simp only [k2, decide_false, b2u_f]
      rw [vbind _ (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; ulin)]
      exact ⟨_, rfl, by ulin⟩

theorem c2_32 (c : UInt64) (k : UInt64) (hc : c.toNat + k.toNat < 2 ^ 32) :
    (c.toUInt32 + k.toUInt32).toUInt64.toNat = c.toNat + k.toNat := by
  rw [UInt32.toNat_toUInt64, UInt32.toNat_add, UInt64.toNat_toUInt32, UInt64.toNat_toUInt32]
  rw [Nat.mod_eq_of_lt (by omega : c.toNat < 2 ^ 32), Nat.mod_eq_of_lt (by omega : k.toNat < 2 ^ 32)]
  exact Nat.mod_eq_of_lt hc

theorem muladd32_spec (chk : Bool) (s : A3) (a b : UInt64) (h : av s + a.toNat * b.toNat < 2 ^ 160) :
    ∃ s', muladd32 chk s a b = some s' ∧ av s' = av s + a.toNat * b.toNat := by
  have hab := prod_le a b
  have h0 := s.c0.toNat_lt; have h1 := s.c1.toNat_lt; have h2 := s.c2.toNat_lt
  obtain ⟨hth, htl⟩ := hi_lo a b
  simp only [muladd32]
  generalize u128_hi (u128_mul a b) = th at hth ⊢
  generalize u128_to_u64 (u128_mul a b) = tl at htl ⊢
  generalize a.toNat * b.toNat = P at hab h hth htl ⊢
  have hl := tl.toNat_lt
  have hc2 : s.c2.toNat < 2 ^ 32 := by simp only [av] at h; omega
  by_cases k1 : s.c0 + tl < tl
  · simp only [k1, decide_true, b2u_t]
    by_cases k2 : s.c1 + (th + 1) < th + 1
    · simp only [k2, decide_true, b2u_t]
      have e := c2_32 s.c2 1 (by ulin)
      rw [vbind _ (by simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; right; intro hc
                      have := congrArg UInt64.toNat hc; rw [e] at this; ulin)]
      exact ⟨_, rfl, by simp only [av] at *; rw [e]; ulin⟩
    · simp only [k2, decide_false, b2u_f]
      have e := c2_32 s.c2 0 (by simp; omega)
      rw [vbind _ (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; ulin)]
      exact ⟨_, rfl, by simp only [av] at *; rw [e]; ulin⟩
  · simp only [k1, decide_false, b2u_f]
    by_cases k2 : s.c1 + (th + 0) < th + 0
    · simp only [k2, decide_true, b2u_t]
      have e := c2_32 s.c2 1 (by ulin)
      rw [vbind _ (by simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; right; intro hc
                      have := congrArg UInt64.toNat hc; rw [e] at this; ulin)]
      exact ⟨_, rfl, by simp only [av] at *; rw [e]; ulin⟩
    · simp only [k2, decide_false, b2u_f]
      have e := c2_32 s.c2 0 (by simp; omega)
      rw [vbind _ (by simp only [Bool.or_eq_true, decide_eq_true_eq]; left; ulin)]
      exact ⟨_, rfl, by simp only [av] at *; rw [e]; ulin⟩

theorem muladd_fast_spec (chk : Bool) (s : A3) (a b : UInt64)
    (h : s.c0.toNat + 2 ^ 64 * s.c1.toNat + a.toNat * b.toNat < 2 ^ 128) :
    ∃ s', muladd_fast chk s a b = some s' ∧ av s' = av s + a.toNat * b.toNat ∧ s'.c2 = s.c2 := by
  have hab := prod_le a b
  have h0 := s.c0.toNat_lt; have h1 := s.c1.toNat_lt
  obtain ⟨hth, htl⟩ := hi_lo a b
  simp only [muladd_fast]
  generalize u128_hi (u128_mul a b) = th at hth ⊢
  generalize u128_to_u64 (u128_mul a b) = tl at htl ⊢
  generalize a.toNat * b.toNat = P at hab h hth htl ⊢
  have hl := tl.toNat_lt
  by_cases k1 : s.c0 + tl < tl
  · simp only [k1, decide_true, b2u_t]
    rw [vbind _ (by simp only [decide_eq_true_eq]; ulin)]
    exact ⟨_, rfl, by ulin, rfl⟩
  · simp only [k1, decide_false, b2u_f]
    rw [vbind _ (by simp only [decide_eq_true_eq]; ulin)]
    exact ⟨_, rfl, by ulin, rfl⟩

theorem sumadd_spec (s : A3) (a : UInt64) (h : av s + a.toNat < 2 ^ 192) : av (sumadd s a) = av s + a.toNat := by
  have h0 := s.c0.toNat_lt; have h1 := s.c1.toNat_lt; have h2 := s.c2.toNat_lt
  have ha := a.toNat_lt
  simp only [sumadd]
  by_cases k1 : s.c0 + a < a
  · simp only [k1, decide_true, b2u_t]
    have e : ((1 : UInt64).toUInt32).toUInt64 = 1 := rfl
    rw [e]
    by_cases k2 : s.c1 + 1 < 1
    · simp only [k2, decide_true, b2u_t]; ulin
    · simp only [k2, decide_false, b2u_f]; ulin
  · simp only [k1, decide_false, b2u_f]
    have e : ((0 : UInt64).toUInt32).toUInt64 = 0 := rfl
    rw [e]
    by_cases k2 : s.c1 + 0 < 0
    · simp only [k2, decide_true, b2u_t]; ulin
    · simp only [k2, decide_false, b2u_f]; ulin

theorem sumadd_fast_spec (chk : Bool) (s : A3) (a : UInt64) (hz : s.c2 = 0) (h : av s + a.toNat < 2 ^ 128) :
    ∃ s', sumadd_fast chk s a = some s' ∧ av s' = av s + a.toNat ∧ s'.c2 = 0 := by
  have h0 := s.c0.toNat_lt; have h1 := s.c1.toNat_lt
  have ha := a.toNat_lt
  simp only [sumadd_fast]
  by_cases k1 : s.c0 + a < a
  · simp only [k1, decide_true, b2u_t]
    rw [vbind _ (by simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; left; intro hc
                    have := congrArg UInt64.toNat hc; ulin), vbind _ (by simp [hz])]
    exact ⟨_, rfl, by ulin, hz⟩
  · simp only [k1, decide_false, b2u_f]
    rw [vbind _ (by simp only [Bool.or_eq_true, decide_eq_true_eq]; right; ulin), vbind _ (by simp [hz])]
    exact ⟨_, rfl, by ulin, hz⟩

theorem extract_spec (s : A3) : (extract s).1.toNat + 2 ^ 64 * av (extract s).2 = av s ∧ (extract s).2.c2 = 0 := by
  refine ⟨?_, rfl⟩
  simp only [extract, av, UInt64.toNat_zero]
  omega

theorem extract_fast_spec (chk : Bool) (s : A3) (hz : s.c2 = 0) :
    ∃ n s', extract_fast chk s = some (n, s') ∧ n.toNat + 2 ^ 64 * av s' = av s ∧ s'.c2 = 0 ∧ s'.c1 = 0 := by
  simp only [extract_fast]
  rw [vbind _ (by simp [hz])]
  refine ⟨_, _, rfl, ?_, hz, rfl⟩
  simp only [av, hz, UInt64.toNat_zero]
  omega

end Scalar
