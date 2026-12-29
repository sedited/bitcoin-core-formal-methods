import Core.DerAux

namespace Core

open Field

theorem bv_congr (a b : Nat → UInt8) (k : Nat) (h : ∀ i, i < k → a i = b i) : bv a k = bv b k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [bv]; rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem bv_lt (a : Nat → UInt8) (k : Nat) : bv a k < 256 ^ k := by
  induction k with
  | zero => simp [bv]
  | succ k ih =>
    have e : bv a (k + 1) = bv a k * 256 + (a k).toNat := rfl
    have e2 : 256 ^ (k + 1) = 256 ^ k * 256 := by rw [Nat.pow_succ]
    have := (a k).toNat_lt
    omega

theorem bv_zeros (a : Nat → UInt8) (z : Nat) (hz : ∀ i, i < z → a i = 0) : bv a z = 0 := by
  induction z with
  | zero => rfl
  | succ z ih => rw [bv, ih (fun i hi => hz i (by omega)), hz z (by omega)]; rfl

theorem bv_zero_prefix (a : Nat → UInt8) (z k : Nat) (hz : ∀ i, i < z → a i = 0) :
    bv a (z + k) = bv (fun i => a (z + i)) k := by
  induction k with
  | zero => rw [Nat.add_zero, bv_zeros a z hz]; rfl
  | succ k ih =>
    rw [← Nat.add_assoc, bv, bv, ih]

theorem bv_ge (a : Nat → UInt8) (k : Nat) (hk : 0 < k) (h0 : a 0 ≠ 0) : 256 ^ (k - 1) ≤ bv a k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [bv_cons]
  have : 1 ≤ (a 0).toNat := by
    rcases Nat.eq_zero_or_pos (a 0).toNat with e | e
    · exact absurd (UInt8.toNat_inj.mp (by rw [e]; rfl)) h0
    · exact e
  have := Nat.mul_le_mul_right (256 ^ j) this
  (try simp only [Nat.add_sub_cancel]); omega

theorem and128 (x : Nat) : x &&& 128 = 0 ↔ x / 128 % 2 = 0 := by
  have h1 : (x &&& 128) % 2 ^ 7 = 0 := by rw [Nat.and_mod_two_pow]; simp
  have h2 : (x &&& 128) / 2 ^ 7 = x / 2 ^ 7 &&& 2 ^ 1 - 1 := by rw [Nat.and_div_two_pow]
  rw [Nat.and_two_pow_sub_one_eq_mod] at h2
  have h3 : (x / 2 ^ 7) % 2 ^ 1 < 2 := Nat.mod_lt _ (by decide)
  constructor
  · intro e; rw [e] at h2; simp at h2; omega
  · intro e; simp at h2 h1; omega

theorem and80_iff (x : UInt8) : x.toUInt64 &&& 0x80 = 0 ↔ x.toNat < 128 := by
  have hx := x.toNat_lt
  have hc : x.toNat / 128 % 2 = 0 ↔ x.toNat < 128 := by omega
  rw [← hc, ← and128]
  constructor
  · intro e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64] at this
    exact this
  · intro e
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt8.toNat_toUInt64]
    exact e

theorem b32_of_copy (src : Nat → UInt8) (n : Nat) (hn : n ≤ 32) :
    b32 (fun i => if 32 - n ≤ i ∧ i < 32 - n + n then src (i - (32 - n)) else (0 : UInt8)) = bv src n := by
  have hsplit : ∀ f, b32 f = bv f ((32 - n) + n) := by
    intro f; unfold b32; congr 1; omega
  rw [hsplit, bv_zero_prefix _ (32 - n) n (fun i hi => by rw [ite_eq_right (by omega)])]
  apply bv_congr
  intro i hi
  simp only [show 32 - n ≤ 32 - n + i ∧ 32 - n + i < 32 - n + n from ⟨by omega, by omega⟩, and_self, ite_true]
  congr 1; omega

end Core
