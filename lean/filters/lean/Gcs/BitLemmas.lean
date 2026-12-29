import Gcs.Spec

namespace GcsBits

open Bip158

def valBits (bs : List Bool) : Nat := bs.foldl (fun a b => 2 * a + (if b then 1 else 0)) 0

theorem foldl_val (bs : List Bool) (acc : Nat) :
    bs.foldl (fun a b => 2 * a + (if b then 1 else 0)) acc = acc * 2 ^ bs.length + valBits bs := by
  induction bs generalizing acc with
  | nil => simp [valBits]
  | cons b bs ih =>
    simp only [List.foldl_cons, valBits]
    rw [ih, ih (2 * 0 + _)]
    simp only [List.length_cons, Nat.pow_succ]
    cases b <;> simp [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm] <;> omega

theorem valBits_append (a b : List Bool) : valBits (a ++ b) = valBits a * 2 ^ b.length + valBits b := by
  unfold valBits
  rw [List.foldl_append]
  exact foldl_val b _

theorem valBits_cons (b : Bool) (bs : List Bool) :
    valBits (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + valBits bs := by
  rw [show b :: bs = [b] ++ bs from rfl, valBits_append]
  simp [valBits]

theorem valBits_lt (bs : List Bool) : valBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [valBits]
  | cons b bs ih =>
    rw [valBits_cons, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem bitsBE_length (x n : Nat) : (bitsBE x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bitsBE, ih]

theorem bitsBE_getElem (x n j : Nat) (h : j < (bitsBE x n).length) :
    (bitsBE x n)[j] = x.testBit (n - 1 - j) := by
  induction n generalizing j with
  | zero => simp [bitsBE] at h
  | succ n ih =>
    rcases j with _ | j
    · simp [bitsBE]
    · simp only [bitsBE, List.getElem_cons_succ]
      rw [ih j (by simp [bitsBE_length] at h ⊢; omega)]
      congr 1
      omega

theorem mod_two_pow_succ (x n : Nat) : x % 2 ^ (n + 1) = (if x.testBit n then 2 ^ n else 0) + x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hb : x.testBit n
  · rw [ite_eq_left hb, Nat.add_comm (2 ^ n), ← Nat.or_two_pow_eq_add_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)),
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    by_cases h1 : i < n
    · simp [h1, show i < n + 1 by omega, show n ≠ i by omega]
    · by_cases h2 : i = n
      · subst h2; simp [hb]
      · simp [h1, show ¬ i < n + 1 by omega, show n ≠ i by omega]
  · rw [ite_eq_right hb, Nat.zero_add, Nat.testBit_mod_two_pow]
    by_cases h1 : i < n
    · simp [h1, show i < n + 1 by omega]
    · by_cases h2 : i = n
      · subst h2; simp [hb]
      · simp [h1, show ¬ i < n + 1 by omega]

theorem valBits_bitsBE (x n : Nat) : valBits (bitsBE x n) = x % 2 ^ n := by
  induction n with
  | zero => simp [bitsBE, valBits, Nat.mod_one]
  | succ n ih =>
    rw [bitsBE, valBits_cons, ih, bitsBE_length, mod_two_pow_succ]
    cases x.testBit n <;> simp

theorem bitsBE_add (x m : Nat) : ∀ k, bitsBE x (m + k) = bitsBE (x / 2 ^ m) k ++ bitsBE x m
  | 0 => by simp [bitsBE]
  | k + 1 => by
    rw [show m + (k + 1) = (m + k) + 1 by omega, bitsBE, bitsBE_add x m k, bitsBE, List.cons_append,
      Nat.testBit_div_two_pow, Nat.add_comm k m]

theorem bitsBE_congr (x y : Nat) : ∀ n, (∀ j < n, x.testBit j = y.testBit j) → bitsBE x n = bitsBE y n
  | 0, _ => rfl
  | n + 1, h => by
    rw [bitsBE, bitsBE, h n (by omega), bitsBE_congr x y n (fun j hj => h j (by omega))]

theorem bitsBE_mod (x n : Nat) : bitsBE (x % 2 ^ n) n = bitsBE x n :=
  bitsBE_congr _ _ n (fun j hj => by rw [Nat.testBit_mod_two_pow]; simp [hj])

theorem bitsBE_drop (x n o : Nat) (ho : o ≤ n) : (bitsBE x n).drop o = bitsBE x (n - o) := by
  have := bitsBE_add x (n - o) o
  rw [show n - o + o = n by omega] at this
  rw [this, List.drop_append_of_le_length (by rw [bitsBE_length]; exact Nat.le_refl _), List.drop_eq_nil_of_le (by rw [bitsBE_length]; exact Nat.le_refl _),
    List.nil_append]

theorem bitsBE_take (x m t : Nat) (ht : t ≤ m) : (bitsBE x m).take t = bitsBE (x / 2 ^ (m - t)) t := by
  have := bitsBE_add x (m - t) t
  rw [show m - t + t = m by omega] at this
  rw [this, List.take_append_of_le_length (by rw [bitsBE_length]; exact Nat.le_refl _), List.take_of_length_le (by rw [bitsBE_length]; exact Nat.le_refl _)]

theorem bitsBE_all_ones (x n : Nat) (h : ∀ j < n, x.testBit j = true) : bitsBE x n = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bitsBE, h n (by omega), ih (fun j hj => h j (by omega)), List.replicate_succ]

theorem bitsBE_zero (n : Nat) : bitsBE 0 n = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bitsBE, Nat.zero_testBit, ih, List.replicate_succ]

def byteBits (b : UInt8) : List Bool := bitsBE b.toNat 8

def bytesBits : List UInt8 → List Bool
  | [] => []
  | b :: bs => byteBits b ++ bytesBits bs

theorem byteBits_length (b : UInt8) : (byteBits b).length = 8 := bitsBE_length _ _

theorem bytesBits_length (bs : List UInt8) : (bytesBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [bytesBits, byteBits_length, ih]; omega

theorem bytesBits_append (a b : List UInt8) : bytesBits (a ++ b) = bytesBits a ++ bytesBits b := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [bytesBits, ih]

theorem byteOfBits_byteBits (b : UInt8) : byteOfBits (byteBits b) = b := by
  unfold byteOfBits byteBits
  rw [show (bitsBE b.toNat 8).foldl (fun a b => 2 * a + (if b then 1 else 0)) 0 = valBits (bitsBE b.toNat 8) from rfl,
    valBits_bitsBE, Nat.mod_eq_of_lt b.toNat_lt]
  exact UInt8.ofNat_toNat

end GcsBits
