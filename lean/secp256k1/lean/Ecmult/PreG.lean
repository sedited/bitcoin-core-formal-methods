import Ecmult.G128
import Ecmult.Lists

namespace Ecmult

open Field Spec Modinv Group

theorem stv_stOf (v : ℕ) (h : v < 2 ^ 256) : stv (stOf v) = v := by
  simp only [stv, stOf, UInt64.toNat_ofNat', Nat.reducePow, Nat.mod_mod]
  omega

def PreOK (pre : List GeSt) (P0 : Pt 7) : Prop :=
  ∀ j : ℕ, j < 8192 → ∃ s, lget pre (j : ℤ) = some s ∧ stv s.x < Field.P ∧ stv s.y < Field.P ∧
    ∃ h, (WeierstrassCurve.Affine.Point.some (stv s.x : F) (stv s.y : F) h : Pt 7) = (2 * j + 1) • P0

theorem preOK_of (t : List (ℕ × ℕ)) (ht : t.length = 8192) (P0 : Pt 7)
    (hr : ∀ j (hj : j < 8192), Rep (t[j]'(by rw [ht]; exact hj)) ((2 * j + 1) • P0)) : PreOK (t.map geStOf) P0 := by
  intro j hj
  have hl : j < t.length := by rw [ht]; exact hj
  obtain ⟨h1, h2, h, e⟩ := hr j hj
  have hp : p < 2 ^ 256 := by decide
  refine ⟨geStOf t[j], ?_, ?_, ?_, ?_⟩
  · simp only [lget, Nat.cast_nonneg, ite_true, Int.toNat_natCast, List.getElem?_map, List.getElem?_eq_getElem hl,
      Option.map_some]
  · show stv (stOf t[j].1) < Field.P
    rw [stv_stOf _ (by omega), P_eq_p]; exact h1
  · show stv (stOf t[j].2) < Field.P
    rw [stv_stOf _ (by omega), P_eq_p]; exact h2
  · show ∃ h, (WeierstrassCurve.Affine.Point.some (stv (stOf t[j].1) : F) (stv (stOf t[j].2) : F) h : Pt 7) = _
    rw [e]
    obtain ⟨h', e'⟩ := some_eq h (congrArg (fun m : ℕ => (m : F)) (stv_stOf t[j].1 (by omega)).symm)
      (congrArg (fun m : ℕ => (m : F)) (stv_stOf t[j].2 (by omega)).symm)
    exact ⟨h', e'.symm⟩

theorem pre_g_ok : PreOK pre_g G :=
  preOK_of GTable.table1 GTable.t1_len G table1_rep

theorem pre_g_128_ok : PreOK pre_g_128 ((2 ^ 128 : ℕ) • G) :=
  preOK_of GTable.table2 GTable.t2_len _ table2_rep

end Ecmult
