import Field.Impl
import Modinv.Prim

namespace Field

open Modinv

theorem land_m52 (x : Nat) : x &&& 4503599627370495 = x % 2 ^ 52 := Nat.and_two_pow_sub_one_eq_mod x 52

theorem land_m48 (x : Nat) : x &&& 281474976710655 = x % 2 ^ 48 := Nat.and_two_pow_sub_one_eq_mod x 48

theorem land_m62 (x : Nat) : x &&& 4611686018427387903 = x % 2 ^ 62 := Nat.and_two_pow_sub_one_eq_mod x 62

theorem land_one (x : Nat) : x &&& 1 = x % 2 := Nat.and_two_pow_sub_one_eq_mod x 1

theorem vcheck_ok {chk b : Bool} (h : b = true) : vcheck chk b = some () := by
  cases chk <;> simp [vcheck, h]

theorem vbind {chk b : Bool} {β : Type} (k : Unit → Option β) (h : b = true) : (vcheck chk b >>= k) = k () := by
  rw [vcheck_ok h]; rfl

theorem obind {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem u64_beq (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

theorem u64_le (a b : UInt64) : decide (a ≤ b) = decide (a.toNat ≤ b.toNat) := by
  simp [UInt64.le_iff_toNat_le]

theorem u64_lt (a b : UInt64) : decide (a < b) = decide (a.toNat < b.toNat) := by
  simp [UInt64.lt_iff_toNat_lt]

theorem b2u_toNat (b : Bool) : (b2u b).toNat = if b then 1 else 0 := by cases b <;> rfl

theorem land_eq_m {a b : Nat} (ha : a < 2 ^ 52) (hb : b < 2 ^ 52) :
    (a &&& b = 2 ^ 52 - 1) ↔ (a = 2 ^ 52 - 1 ∧ b = 2 ^ 52 - 1) := by
  constructor
  · intro h
    have h1 : a &&& b ≤ a := Nat.and_le_left
    have h2 : a &&& b ≤ b := Nat.and_le_right
    omega
  · rintro ⟨rfl, rfl⟩; exact Nat.and_self _

theorem land_lt {a b : Nat} (ha : a < 2 ^ 52) : a &&& b < 2 ^ 52 := Nat.lt_of_le_of_lt Nat.and_le_left ha

theorem lor_lt {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) : a ||| b < 2 ^ n := Nat.or_lt_two_pow ha hb

theorem u128_mul_eq (a b : UInt64) : u128_mul a b = a.toNat * b.toNat := by
  have := a.toNat_lt
  have := b.toNat_lt
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' ‹_› ‹_›) (by decide))

theorem accum_eq {r : Nat} {a b : UInt64} (h : r + a.toNat * b.toNat < 2 ^ 128) :
    u128_accum_mul r a b = r + a.toNat * b.toNat := Nat.mod_eq_of_lt h

theorem accum_u64_eq {r : Nat} {a : UInt64} (h : r + a.toNat < 2 ^ 128) : u128_accum_u64 r a = r + a.toNat :=
  Nat.mod_eq_of_lt h

theorem to_u64_toNat (r : Nat) : (u128_to_u64 r).toNat = r % 2 ^ 64 := by
  simp [u128_to_u64, UInt64.toNat_ofNat']

theorem rshift_bind {chk : Bool} {r : Nat} (n : Nat) {β : Type} (k : Nat → Option β) (hn : n < 128) :
    (u128_rshift chk r n >>= k) = k (r / 2 ^ n) := by
  simp only [u128_rshift, bind_assoc]
  rw [vbind _ (by simp [hn])]
  simp only [Nat.shiftRight_eq_div_pow]
  rfl

theorem vb128_bind {chk : Bool} {r : Nat} (n : Nat) {β : Type} (k : Unit → Option β) (hn : n < 128) (h : r < 2 ^ n) :
    (verify_bits_128 chk r n >>= k) = k () := by
  cases chk
  · rfl
  · simp only [verify_bits_128, u128_check_bits, ite_true, bind_assoc]
    rw [vbind _ (by simp [hn])]
    simp only [obind, pure]
    rw [vbind _ (by simp [Nat.shiftRight_eq_div_pow]; omega)]

theorem vb_bind {chk : Bool} {x : UInt64} (n : UInt64) {β : Type} (k : Unit → Option β) (hn : n.toNat < 64)
    (h : x.toNat < 2 ^ n.toNat) : (verify_bits chk x n >>= k) = k () := by
  simp only [verify_bits]
  rw [vbind _ ?_]
  rw [u64_beq, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow]
  simp
  omega

theorem shl_or {a b : Nat} (i : Nat) (h : b < 2 ^ i) : a <<< i ||| b = a * 2 ^ i + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem or_disj {A B : Nat} (k : Nat) (hA : 2 ^ k ∣ A) (hB : B < 2 ^ k) : A ||| B = A + B := by
  obtain ⟨c, rfl⟩ := hA
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hB]

theorem or_low {A B : Nat} (k : Nat) (hA : A < 2 ^ k) (hB : 2 ^ k ∣ B) : A ||| B = A + B := by
  rw [Nat.or_comm, or_disj k hB hA, Nat.add_comm]

theorem shl4_or (x y : UInt64) (hx : x.toNat < 2 ^ 60) (hy : y.toNat < 16) : (x <<< 4) ||| y = x * 16 + y := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (by omega), or_disj 4 (by omega) (by omega)]
  omega

end Field
