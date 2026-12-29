import Ecmult.Lists
import Ecmult.Order
import Group.Lambda

namespace Ecmult

open Field Spec Modinv Group

structure OddInv (C : F) (hC : C ≠ 0) (A : Pt 7) (W : ℕ → F) (i : ℕ) (ai : Gej) (pre : List Ge) (zr : List Fe) :
    Prop where
  lp : pre.length = 8
  lz : zr.length = 8
  ok : GejOK ai
  inf : ai.infinity = 0
  on : JOn (7 * C ^ 6) ai
  pt : toPtJ (7 * C ^ 6) ai = psi 7 C seven_ne hC ((2 * (i - 1) + 1) • A)
  wz : toF ai.z = W (i - 1)
  pok : ∀ j, j < i → GeOK (pre.getD j default) ∧ (pre.getD j default).infinity = 0
  ppt : ∀ j, j < i → W j ≠ 0 ∧
    ptJ (7 * C ^ 6) (toF (pre.getD j default).x) (toF (pre.getD j default).y) (W j) =
      psi 7 C seven_ne hC ((2 * j + 1) • A)
  zok : ∀ j, j < i → Valid (zr.getD j default) ∧ (zr.getD j default).magnitude ≤ 8
  wr : ∀ j, 1 ≤ j → j < i → W j = W (j - 1) * toF (zr.getD j default)

theorem psi_ne (C : F) (hC : C ≠ 0) (A : Pt 7) (hA : A ≠ 0) (k : ℕ) (h0 : 0 < k) (hk : k < n) :
    psi 7 C seven_ne hC (k • A) ≠ 0 := by
  intro e
  apply nsmul_ne_zero A hA k h0 hk
  apply (psi 7 C seven_ne hC).injective
  rw [e, map_zero]

theorem odd_loop_spec (chk : Bool) (C : F) (hC : C ≠ 0) (A : Pt 7) (hA : A ≠ 0) (d_ge : Ge) (hd : GeOK d_ge)
    (hdi : d_ge.infinity = 0) (hdon : GeOn (7 * C ^ 6) d_ge)
    (hdpt : toPt (7 * C ^ 6) d_ge = psi 7 C seven_ne hC (2 • A)) :
    ∀ fuel i ai pre zr W, i + fuel = 8 → 1 ≤ i → OddInv C hC A W i ai pre zr →
      ∃ ai' pre' zr' W', odd_loop chk 8 d_ge fuel i ai pre zr = some (ai', pre', zr') ∧
        OddInv C hC A W' 8 ai' pre' zr' := by
  have hb : (7 : F) * C ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hC)
  intro fuel
  induction fuel with
  | zero =>
    intro i ai pre zr W hf _ hI
    have : i = 8 := by omega
    subst this
    exact ⟨ai, pre, zr, W, rfl, hI⟩
  | succ f ih =>
    intro i ai pre zr W hf h1 hI
    have hi8 : i < 8 := by omega
    obtain ⟨r, rz, e, hr, hron, hrpt, hsome, hz⟩ := gej_add_ge_var_spec chk (7 * C ^ 6) hb (noY_7 C hC) ai d_ge
      hI.ok hd hI.on hdon (some default) (fun q => absurd hI.inf q)
    obtain ⟨my, mz⟩ := gej_add_ge_var_mag hI.inf hdi e
    obtain ⟨z, rfl⟩ : ∃ z, rz = some z := Option.isSome_iff_exists.mp (by rw [hsome]; rfl)
    obtain ⟨vz, hzz⟩ := hz z rfl
    have mz' := mz z rfl
    have hpt : toPtJ (7 * C ^ 6) r = psi 7 C seven_ne hC ((2 * i + 1) • A) := by
      rw [hrpt, hI.pt, hdpt, ← map_add, ← add_nsmul]
      congr 2
      omega
    have hri : r.infinity = 0 :=
      toPtJ_ne_inf (by rw [hpt]; exact psi_ne C hC A hA _ (by omega) (by unfold n; omega)) hr.inf
    obtain ⟨hg, hgok⟩ := ge_set_xy_spec chk r.x r.y hr.x hr.y hr.mx my
    have hzr : toF r.z = W (i - 1) * toF z := by rw [hzz hI.inf, hI.wz]
    obtain ⟨rz0, hrxy⟩ := hron hri
    set W' : ℕ → F := fun j => if j = i then toF r.z else W j with hW'
    have hI' : OddInv C hC A W' (i + 1) r (pre.set i ⟨r.x, r.y, 0⟩) (zr.set i z) := by
      refine ⟨by rw [List.length_set, hI.lp], by rw [List.length_set, hI.lz], hr, hri, hron, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hpt]; congr 3
      · simp only [hW', show i + 1 - 1 = i by omega, ite_true]
      · intro j hj
        by_cases ej : j = i
        · subst ej; rw [getD_set_eq' (by rw [hI.lp]; exact hi8)]; exact ⟨hgok, rfl⟩
        · rw [getD_set_ne' ej]; exact hI.pok j (by omega)
      · intro j hj
        by_cases ej : j = i
        · subst ej
          rw [getD_set_eq' (by rw [hI.lp]; exact hi8)]
          simp only [hW', ite_true]
          refine ⟨rz0, ?_⟩
          rw [← hpt, toPtJ_fin hri]
        · rw [getD_set_ne' ej]
          simp only [hW', ej, ite_false]
          exact hI.ppt j (by omega)
      · intro j hj
        by_cases ej : j = i
        · subst ej; rw [getD_set_eq' (by rw [hI.lz]; exact hi8)]; exact ⟨vz, mz'⟩
        · rw [getD_set_ne' ej]; exact hI.zok j (by omega)
      · intro j hj1 hj
        by_cases ej : j = i
        · subst ej
          rw [getD_set_eq' (by rw [hI.lz]; exact hi8)]
          simp only [hW', ite_true, show j - 1 ≠ j by omega, ite_false]
          exact hzr
        · rw [getD_set_ne' ej]
          simp only [hW', ej, ite_false, show j - 1 ≠ i by omega]
          exact hI.wr j hj1 (by omega)
    obtain ⟨ai', pre', zr', W'', e2, hI2⟩ := ih (i + 1) r (pre.set i ⟨r.x, r.y, 0⟩) (zr.set i z) W' (by omega)
      (by omega) hI'
    refine ⟨ai', pre', zr', W'', ?_, hI2⟩
    rw [odd_loop, ite_eq_left hi8, e, obind]
    simp only [obind, lset_of zr i z (by rw [hI.lz]; exact hi8), hg,
      lset_of pre i _ (by rw [hI.lp]; exact hi8)]
    exact e2

end Ecmult
