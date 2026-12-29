import Wnaf.Impl
import Wnaf.Arith

namespace Wnaf

open Scalar Modinv

def wsum (a : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => wsum a k + a k * 2 ^ k

def Digit (w : Nat) (x : Int) : Prop := x % 2 = 1 ∧ -((2 : Int) ^ (w - 1) - 1) ≤ x ∧ x ≤ (2 : Int) ^ (w - 1) - 1

structure Inv (len w v : Nat) (sign : Int) (st : WSt) : Prop where
  sign1 : sign = 1 ∨ sign = -1
  bit0 : 0 ≤ st.bit
  bitle : st.bit ≤ len
  carry01 : st.carry = 0 ∨ st.carry = 1
  recon : sign * wsum st.wnaf st.bit.toNat + st.carry * 2 ^ st.bit.toNat = ((v % 2 ^ st.bit.toNat : Nat) : Int)
  zeros : ∀ i : Nat, st.bit ≤ i → (i : Int) < len → st.wnaf i = 0
  digits : ∀ i : Nat, (i : Int) < st.bit → st.wnaf i ≠ 0 → Digit w (sign * st.wnaf i)
  spaced : ∀ i j : Nat, i < j → (j : Int) < st.bit → st.wnaf i ≠ 0 → st.wnaf j ≠ 0 → i + w ≤ j
  gap : ∀ i : Nat, (i : Int) < st.bit → st.wnaf i ≠ 0 → (i + w : Int) ≤ st.bit ∨ st.bit = len
  lastlt : st.last < st.bit
  lastm : -1 ≤ st.last
  lastnz : 0 ≤ st.last → st.wnaf st.last.toNat ≠ 0
  above : ∀ i : Nat, st.last < i → (i : Int) < len → st.wnaf i = 0

theorem wsum_congr (a b : Nat → Int) (k : Nat) (h : ∀ i, i < k → a i = b i) : wsum a k = wsum b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wsum]
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem wsum_zero_tail (a : Nat → Int) (k m : Nat) (h : ∀ i, k ≤ i → i < k + m → a i = 0) :
    wsum a (k + m) = wsum a k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc]; simp only [wsum]
    rw [ih (fun i h1 h2 => h i h1 (by omega)), h (k + m) (by omega) (by omega)]
    simp

theorem wsum_set (a : Nat → Int) (b k : Nat) (v : Int) (hb : b < k) (hz : a b = 0) :
    wsum (fun j => if j = b then v else a j) k = wsum a k + v * 2 ^ b := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [wsum]
    rcases Nat.lt_or_ge b k with h | h
    · rw [ih h]
      have : k ≠ b := by omega
      simp only [this, ite_false]; grind
    · have hbk : b = k := by omega
      subst hbk
      rw [wsum_congr _ a b (fun i hi => by simp only [show i ≠ b by omega, ite_false])]
      simp only [ite_true, hz]; grind

end Wnaf
