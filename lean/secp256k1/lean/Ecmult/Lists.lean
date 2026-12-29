import Ecmult.Impl
import Ecmult.Mag

namespace Ecmult

open Field Spec Modinv Group

theorem lget_of {α : Type} [Inhabited α] (l : List α) (j : ℕ) (hj : j < l.length) :
    lget l (j : ℤ) = some (l.getD j default) := by
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

theorem lset_of {α : Type} (l : List α) (j : ℕ) (v : α) (hj : j < l.length) : lset l j v = some (l.set j v) := by
  simp [lset, hj]

theorem getD_set_ne' {α : Type} [Inhabited α] {l : List α} {i j : ℕ} {g : α} (h : j ≠ i) :
    (l.set i g).getD j default = l.getD j default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem getD_set_eq' {α : Type} [Inhabited α] {l : List α} {i : ℕ} {g : α} (h : i < l.length) :
    (l.set i g).getD i default = g := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem getD_replicate {α : Type} [Inhabited α] (n j : ℕ) : (List.replicate n (default : α)).getD j default = default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem onJ_of_ptJ_ne {b X Y Z : F} (h : ptJ b X Y Z ≠ 0) : Z ≠ 0 ∧ OnJ b X Y Z := by
  unfold ptJ at h
  by_cases hc : b ≠ 0 ∧ Z ≠ 0 ∧ Y ^ 2 = X ^ 3 + b * Z ^ 6
  · exact ⟨hc.2.1, hc.2.2⟩
  · rw [dite_eq_right hc] at h; exact absurd rfl h

theorem toPtJ_ne_inf {b : F} {r : Gej} (h : toPtJ b r ≠ 0) (hi : r.infinity = 0 ∨ r.infinity = 1) :
    r.infinity = 0 := by
  rcases hi with e | e
  · exact e
  · exact absurd (toPtJ_inf (by rw [e]; decide)) h

end Ecmult
