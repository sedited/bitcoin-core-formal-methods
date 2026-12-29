import Modinv.Prim

namespace Modinv

theorem absum (a b x y : Int) (B : Nat) (hab : a.natAbs + b.natAbs ≤ 2 ^ 62) (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) :
    -(2 ^ 62 * (B : Int)) ≤ a * x + b * y ∧ a * x + b * y ≤ 2 ^ 62 * (B : Int) := by
  have h1 := abs_mul_le (Nat.le_refl a.natAbs) hx
  have h2 := abs_mul_le (Nat.le_refl b.natAbs) hy
  have h3 : a.natAbs * B + b.natAbs * B ≤ 2 ^ 62 * B := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hab
  omega

theorem de_range (u v D E M m X : Int) (huv : u.natAbs + v.natAbs ≤ 2 ^ 62) (hM : 0 < M)
    (hD : -2 * M < D ∧ D < M) (hE : -2 * M < E ∧ E < M)
    (hm : m = (if D < 0 then u else 0) + (if E < 0 then v else 0)) (hX : 0 ≤ X ∧ X < 2 ^ 62) :
    -(2 ^ 63 * M) < u * D + v * E + M * (m - X) ∧ u * D + v * E + M * (m - X) < 2 ^ 62 * M := by
  have hMX1 : 0 ≤ M * X := Int.mul_nonneg (by omega) hX.1
  have hMX2 : M * X ≤ M * (2 ^ 62 - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hB : ((M - 1).toNat : Int) = M - 1 := by omega
  rw [Int.mul_sub] at *
  rw [Int.mul_one] at hMX2
  by_cases hd : D < 0 <;> by_cases he : E < 0 <;> simp only [hd, he, ite_true, ite_false] at hm <;> subst hm
  · have := absum u v (D + M) (E + M) (M - 1).toNat huv (by omega) (by omega)
    rw [Int.mul_add, Int.mul_add, Int.mul_comm u M, Int.mul_comm v M] at this
    rw [Int.mul_add]
    omega
  · have := absum u v (D + M) E (M - 1).toNat huv (by omega) (by omega)
    rw [Int.mul_add, Int.mul_comm u M] at this
    rw [Int.add_zero]
    omega
  · have := absum u v D (E + M) (M - 1).toNat huv (by omega) (by omega)
    rw [Int.mul_add, Int.mul_comm v M] at this
    rw [Int.zero_add]
    omega
  · have := absum u v D E (M - 1).toNat huv (by omega) (by omega)
    rw [Int.add_zero, Int.mul_zero]
    omega

end Modinv
