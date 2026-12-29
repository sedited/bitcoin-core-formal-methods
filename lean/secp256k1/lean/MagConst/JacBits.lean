import MagConst.JacMath
import Modinv.Jacobi
import Modinv.VarDiv

namespace MagConst

open Divsteps Modinv

def jb (b : Bool) : Nat := if b then 1 else 0

theorem jb_xor (a b : Bool) : jb (xor a b) = (jb a + jb b) % 2 := by
  cases a <;> cases b <;> rfl

theorem xor_mod2 (x y : Nat) : (x ^^^ y) % 2 = (x % 2 + y % 2) % 2 := by
  have h := @Nat.xor_mod_two_pow x y 1
  rw [pow_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one x with a | a <;> rcases Nat.mod_two_eq_zero_or_one y with b | b <;>
    rw [a, b] <;> decide

theorem and_mod2 (x y : Nat) : (x &&& y) % 2 = (x % 2) * (y % 2) := by
  have h := @Nat.and_mod_two_pow x y 1
  rw [pow_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one x with a | a <;> rcases Nat.mod_two_eq_zero_or_one y with b | b <;>
    rw [a, b] <;> decide

theorem jac32_xor (a b : UInt32) : (a ^^^ b).toNat % 2 = (a.toNat % 2 + b.toNat % 2) % 2 := by
  rw [UInt32.toNat_xor, xor_mod2]

theorem u32_mod2 (x : UInt64) : x.toUInt32.toNat % 2 = x.toNat % 2 := by
  rw [UInt64.toNat_toUInt32, Nat.mod_mod_of_dvd _ (by decide)]

theorem b8_tab : ∀ r : Fin 8, r.val % 2 = 1 →
    (r.val / 2 % 2 + r.val / 4 % 2) % 2 = (if r.val = 3 ∨ r.val = 5 then 1 else 0) := by decide

theorem b8_bit (f : UInt64) (F : Int) (hF : F % 2 = 1) (h : (2 : Int) ^ 3 ∣ (f.toNat : Int) - F) :
    (((f >>> 1) ^^^ (f >>> 2)).toNat % 2) = jb (b8 F) := by
  have hr : (f.toNat : Int) % 8 = F % 8 := by obtain ⟨c, hc⟩ := h; omega
  have s1 : (f >>> 1).toNat = f.toNat / 2 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  have s2 : (f >>> 2).toNat = f.toNat / 4 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  rw [UInt64.toNat_xor, s1, s2, xor_mod2]
  have e1 : f.toNat / 2 % 2 = f.toNat % 8 / 2 % 2 := by omega
  have e2 : f.toNat / 4 % 2 = f.toNat % 8 / 4 % 2 := by omega
  rw [e1, e2]
  have := b8_tab ⟨f.toNat % 8, Nat.mod_lt _ (by decide)⟩ (by simp; omega)
  simp only at this
  rw [this]
  unfold jb b8
  by_cases h3 : f.toNat % 8 = 3 ∨ f.toNat % 8 = 5
  · rw [ite_eq_left h3, ite_eq_left (by simp; omega)]
  · rw [ite_eq_right h3, ite_eq_right (by simp; omega)]

theorem b4_tab : ∀ a b : Fin 4, a.val % 2 = 1 → b.val % 2 = 1 →
    ((a.val &&& b.val) / 2 % 2) = (if a.val = 3 ∧ b.val = 3 then 1 else 0) := by decide

theorem b4_bit (f g : UInt64) (F G : Int) (hF : F % 2 = 1) (hG : G % 2 = 1) (hf : (2 : Int) ^ 2 ∣ (f.toNat : Int) - F)
    (hg : (2 : Int) ^ 2 ∣ (g.toNat : Int) - G) : ((f &&& g) >>> 1).toUInt32.toNat % 2 = jb (b4 F G) := by
  have hrf : (f.toNat : Int) % 4 = F % 4 := by obtain ⟨c, hc⟩ := hf; omega
  have hrg : (g.toNat : Int) % 4 = G % 4 := by obtain ⟨c, hc⟩ := hg; omega
  have s1 : ((f &&& g) >>> 1).toNat = (f &&& g).toNat / 2 := by
    rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
  rw [u32_mod2, s1, UInt64.toNat_and]
  have e : (f.toNat &&& g.toNat) / 2 % 2 = ((f.toNat &&& g.toNat) % 2 ^ 2) / 2 % 2 := by omega
  rw [e, Nat.and_mod_two_pow]
  have := b4_tab ⟨f.toNat % 4, Nat.mod_lt _ (by decide)⟩ ⟨g.toNat % 4, Nat.mod_lt _ (by decide)⟩ (by simp; omega)
    (by simp; omega)
  simp only at this
  rw [this]
  unfold jb b4
  by_cases h3 : f.toNat % 4 = 3 ∧ g.toNat % 4 = 3
  · rw [ite_eq_left h3, ite_eq_left (by simp; omega)]
  · rw [ite_eq_right h3, ite_eq_right (by simp; omega)]

theorem zeros_bit (z : Nat) (hz : z < 64) (X : UInt64) :
    (UInt64.ofInt (z : Int) &&& X).toUInt32.toNat % 2 = (z % 2) * (X.toNat % 2) := by
  rw [u32_mod2, UInt64.toNat_and, and_mod2, toNat_ofInt']
  congr 2
  omega

end MagConst
