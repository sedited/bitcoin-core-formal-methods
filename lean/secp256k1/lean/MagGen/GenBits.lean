import MagGen.Impl
import Scalar.Ops3
import Rep.Field

namespace MagGen

open Field Modinv Group Scalar Ecmult

theorem step_fin : ∀ t, t < 6 → ∀ x, x < 64 → ∀ y, y < 64 →
    ((x &&& ((~~~((1 : UInt32) <<< UInt32.ofNat t)).toNat % 64)) ^^^ ((y <<< t) % 64)) % 2 ^ (t + 1) =
      x % 2 ^ t + 2 ^ t * (y % 2) := by
  decide +kernel

theorem step_bits (bits bitdata : UInt32) (t : ℕ) (ht : t < 6) :
    ((bits &&& ~~~((1 : UInt32) <<< UInt32.ofNat t)) ^^^ (bitdata <<< UInt32.ofNat t)).toNat % 2 ^ (t + 1) =
      bits.toNat % 2 ^ t + 2 ^ t * (bitdata.toNat % 2) := by
  have h64 : ∀ a : ℕ, a % 2 ^ (t + 1) = a % 64 % 2 ^ (t + 1) := fun a => by
    rw [show (64 : ℕ) = 2 ^ (t + 1) * 2 ^ (5 - t) by rw [← pow_add, show t + 1 + (5 - t) = 6 by omega]; rfl,
      Nat.mod_mul_right_mod]
  have h64' : ∀ a : ℕ, a % 2 ^ t = a % 64 % 2 ^ t := fun a => by
    rw [show (64 : ℕ) = 2 ^ t * 2 ^ (6 - t) by rw [← pow_add, show t + (6 - t) = 6 by omega]; rfl,
      Nat.mod_mul_right_mod]
  have h2 : ∀ a : ℕ, a % 2 = a % 64 % 2 := fun a => by
    rw [show (64 : ℕ) = 2 * 32 by rfl, Nat.mod_mul_right_mod]
  have hs : (UInt32.ofNat t).toNat % 32 = t := by
    rw [UInt32.toNat_ofNat']; omega
  simp only [UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_shiftLeft, hs]
  rw [h64, show (64 : ℕ) = 2 ^ 6 by rfl, Nat.xor_mod_two_pow, Nat.and_mod_two_pow,
    show (2 : ℕ) ^ 32 = 2 ^ 6 * 2 ^ 26 by rfl, Nat.mod_mul_right_mod, Nat.shiftLeft_eq,
    Nat.mul_mod, h64' bits.toNat, h2 bitdata.toNat, show (2 : ℕ) ^ 6 = 64 by rfl]
  have := step_fin t ht (bits.toNat % 64) (Nat.mod_lt _ (by decide)) (bitdata.toNat % 64) (Nat.mod_lt _ (by decide))
  rw [Nat.shiftLeft_eq, Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : (64 : ℕ) ∣ 64)] at this
  convert this using 3

theorem rotr_bit (w s : UInt32) (hs : s.toNat < 32) : (rotr32 w s).toNat % 2 = w.toNat / 2 ^ s.toNat % 2 := by
  unfold rotr32
  have h31 : (s &&& 31).toNat = s.toNat := by
    rw [UInt32.toNat_and, show (31 : UInt32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hor : ∀ a b : ℕ, (a ||| b) % 2 = a % 2 ||| b % 2 := fun a b => by
    have := @Nat.or_mod_two_pow a b 1
    simpa using this
  rw [UInt32.toNat_or, hor, UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft,
    h31, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]
  by_cases h0 : s.toNat = 0
  · have hs0 : s = 0 := UInt32.toNat_inj.mp (by rw [h0]; rfl)
    subst hs0
    simp
  · have hk : ((0 - s) &&& 31).toNat % 32 = 32 - s.toNat := by
      rw [UInt32.toNat_and, show (31 : UInt32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        UInt32.toNat_sub, show (0 : UInt32).toNat = 0 from rfl]
      omega
    rw [hk, Nat.shiftLeft_eq, show (2 : ℕ) ^ 32 = 2 * 2 ^ 31 by rfl, Nat.mod_mul_right_mod,
      show 32 - s.toNat = (32 - s.toNat - 1) + 1 by omega, pow_succ, ← mul_assoc, Nat.mul_mod_left]
    simp

theorem sign_fin : ∀ m, m < 64 → ∀ q, q < 2 →
    ((m + 64 * q) / 32 % 2 = m / 32) := by
  decide +kernel

theorem abs_fin : ∀ r, r < 32 → (r ^^^ 31) = 31 - r := by
  decide +kernel

theorem sign_abs (bits : UInt32) (m : ℕ) (hm : bits.toNat % 64 = m) :
    let sign := (bits >>> (COMB_TEETH - 1).toUInt32) &&& 1
    let abs := (bits ^^^ (0 - sign)) &&& (COMB_POINTS - 1).toUInt32
    sign.toNat = m / 32 ∧ abs.toNat = (if m < 32 then m else 63 - m) := by
  intro sign abs
  have hm64 : m < 64 := by rw [← hm]; exact Nat.mod_lt _ (by decide)
  have hsign : sign.toNat = m / 32 := by
    simp only [sign, UInt32.toNat_and, UInt32.toNat_shiftRight, show (COMB_TEETH - 1).toUInt32.toNat % 32 = 5 from rfl,
      show (1 : UInt32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    omega
  refine ⟨hsign, ?_⟩
  simp only [abs, UInt32.toNat_and, show (COMB_POINTS - 1).toUInt32.toNat = 2 ^ 5 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, UInt32.toNat_xor, Nat.xor_mod_two_pow]
  have hb : bits.toNat % 2 ^ 5 = m % 32 := by omega
  rw [hb]
  by_cases h : m < 32
  · have hs0 : sign = 0 := UInt32.toNat_inj.mp (by rw [hsign]; simp; omega)
    rw [hs0, ite_eq_left h]
    simp
    omega
  · have hs1 : sign = 1 := UInt32.toNat_inj.mp (by rw [hsign]; simp; omega)
    rw [hs1, ite_eq_right h, show ((0 : UInt32) - 1).toNat % 2 ^ 5 = 31 from rfl, abs_fin (m % 32) (Nat.mod_lt _ (by decide))]
    omega

end MagGen
