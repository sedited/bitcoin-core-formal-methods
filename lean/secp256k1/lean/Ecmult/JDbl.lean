import Ecmult.GTab
import Rep.NoY
import Ecmult.Order

namespace Ecmult

open Spec WeierstrassCurve.Affine

theorem noY7 (X Y Z : F) (hZ : Z ≠ 0) (h : OnJ 7 X Y Z) : Y ≠ 0 := by
  have h' : OnJ (7 * 1 ^ 6) X Y Z := by rw [one_pow, mul_one]; exact h
  exact y_ne_zero 1 X Y Z one_ne_zero hZ h'

theorem jdbl_F (a : GTable.J) :
    ((GTable.jdbl a).X : F) = 2 ^ 2 * ((3 * (a.X : F) ^ 2 / 2) ^ 2 + 2 * -((a.X : F) * (a.Y : F) ^ 2)) ∧
    ((GTable.jdbl a).Y : F) = 2 ^ 3 * -((3 * (a.X : F) ^ 2 / 2) *
      (((3 * (a.X : F) ^ 2 / 2) ^ 2 + 2 * -((a.X : F) * (a.Y : F) ^ 2)) + -((a.X : F) * (a.Y : F) ^ 2)) +
      ((a.Y : F) ^ 2) ^ 2) ∧
    ((GTable.jdbl a).Z : F) = 2 * ((a.Y : F) * (a.Z : F)) := by
  have hL : 3 * (a.X : F) ^ 2 = 2 * (3 * (a.X : F) ^ 2 / 2) := by rw [mul_div_cancel₀ _ two_ne]
  generalize 3 * (a.X : F) ^ 2 / 2 = L at hL ⊢
  simp only [GTable.jdbl, c_fmul, c_fsub, Nat.cast_ofNat]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (3 * (a.X : F) ^ 2 + 2 * L) * hL
  · linear_combination (3 * (4 * (a.X : F) * (a.Y : F) ^ 2) - ((3 * (a.X : F) ^ 2) ^ 2 +
      3 * (a.X : F) ^ 2 * (2 * L) + 4 * L ^ 2)) * hL
  · trivial

theorem jdbl_spec (a : GTable.J) (hZ : (a.Z : F) ≠ 0) (h : OnJ 7 a.X a.Y a.Z) :
    ((GTable.jdbl a).Z : F) ≠ 0 ∧ OnJ 7 (GTable.jdbl a).X (GTable.jdbl a).Y (GTable.jdbl a).Z ∧
      ptJ 7 (GTable.jdbl a).X (GTable.jdbl a).Y (GTable.jdbl a).Z = ptJ 7 a.X a.Y a.Z + ptJ 7 a.X a.Y a.Z := by
  have hY := noY7 _ _ _ hZ h
  obtain ⟨ex, ey, ez⟩ := jdbl_F a
  have k := ptJ_dbl 7 (a.X : F) (a.Y : F) (a.Z : F) seven_ne hZ hY h
  simp only at k
  rw [ex, ey, ez]
  refine ⟨mul_ne_zero two_ne (mul_ne_zero hY hZ), ?_, ?_⟩
  · have o := k.1
    unfold OnJ at o ⊢
    linear_combination 2 ^ 6 * o
  · rw [ptJ_scale 7 _ _ _ 2 two_ne]
    exact k.2

end Ecmult
