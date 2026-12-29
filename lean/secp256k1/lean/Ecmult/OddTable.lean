import Ecmult.OddLoop

namespace Ecmult

open Field Spec Modinv Group

theorem noY_seven : NoY 7 := by
  intro X Y Z hZ h
  have h' : OnJ (7 * 1 ^ 6) X Y Z := by rw [one_pow, mul_one]; exact h
  exact y_ne_zero 1 X Y Z one_ne_zero hZ h'

theorem toPtJ_ne_zero {a : Gej} (hon : JOn 7 a) (hi : a.infinity = 0) : toPtJ 7 a ≠ 0 := by
  obtain ⟨z0, o⟩ := hon hi
  rw [toPtJ_fin hi, ptJ_some seven_ne z0 o]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

theorem zp_mul (zr : List Fe) (W : ℕ → F) (hwr : ∀ j, 1 ≤ j → j < 8 → W j = W (j - 1) * toF (zr.getD j default)) :
    ∀ k j, j + k = 7 → zp zr 8 j * W j = W 7 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 7 := by omega
    subst this
    rw [show (7 : ℕ) = 8 - 1 from rfl, zp_last, one_mul]
  | succ k ih =>
    intro j hj
    rw [zp_step zr 8 j (by omega), ← ih (j + 1) (by omega), hwr (j + 1) (by omega) (by omega),
      show j + 1 - 1 = j by omega]
    ring

theorem odd_table_spec (chk : Bool) (a : Gej) (ha : GejOK a) (hon : JOn 7 a) (hi : a.infinity = 0) :
    ∃ pre zr z, odd_multiples_table chk 8 (List.replicate 8 default) (List.replicate 8 default) a =
        some (pre, zr, z) ∧ pre.length = 8 ∧ zr.length = 8 ∧ Valid z ∧ z.magnitude = 1 ∧ toF z ≠ 0 ∧
      (∀ j, j < 8 → GeOK (pre.getD j default) ∧ (pre.getD j default).infinity = 0) ∧
      (∀ j, j < 8 → Valid (zr.getD j default) ∧ (zr.getD j default).magnitude ≤ 8) ∧
      ∀ j, j < 8 → ptJ 7 (toF (pre.getD j default).x * zp zr 8 j ^ 2) (toF (pre.getD j default).y * zp zr 8 j ^ 3)
        (toF z) = (2 * j + 1) • toPtJ 7 a := by
  have hA := toPtJ_ne_zero hon hi
  obtain ⟨d, rzd, ed, hd, di, hdon, hdpt, -, -⟩ := gej_double_var_spec chk 7 seven_ne noY_seven a ha hon none
  have dmy := (gej_double_var_ymag hi ed).1
  have di0 : d.infinity = 0 := by rw [di, hi]
  obtain ⟨hC, hdo⟩ := hdon di0
  set C := toF d.z with hCdef
  have hb : (7 : F) * C ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hC)
  obtain ⟨hdg, hdgok⟩ := ge_set_xy_spec chk d.x d.y hd.x hd.y hd.mx (by omega)
  have hdgon : GeOn (7 * C ^ 6) ⟨d.x, d.y, 0⟩ := by
    intro _
    show OnJ (7 * C ^ 6) (toF d.x) (toF d.y) 1
    unfold OnJ at hdo ⊢
    rw [one_pow, mul_one]
    exact hdo
  have hdgpt : toPt (7 * C ^ 6) ⟨d.x, d.y, 0⟩ = psi 7 C seven_ne hC (2 • toPtJ 7 a) := by
    rw [toPt_fin rfl, two_nsmul, ← hdpt, toPtJ_fin di0, psi_ptJ, div_self hC]
  obtain ⟨g0, eg0, hg0, g0i, g0x, g0y, -⟩ := ge_set_gej_zinv_spec chk (7 * C ^ 6) a d.z ha hd.z (by have := hd.mz; omega) hi
  obtain ⟨ai, eai, hai, aii, aix, aiy, -, -, -⟩ := gej_set_ge_spec chk (7 * C ^ 6) g0 hg0
  obtain ⟨az0, ao⟩ := hon hi
  have hpt0 : ptJ (7 * C ^ 6) (toF g0.x) (toF g0.y) (toF a.z) = psi 7 C seven_ne hC ((2 * (1 - 1) + 1) • toPtJ 7 a) := by
    rw [show 2 * (1 - 1) + 1 = 1 from rfl, one_nsmul, toPtJ_fin hi, psi_ptJ, g0x, g0y,
      ← ptJ_scale (7 * C ^ 6) (toF a.x) (toF a.y) (toF a.z / C) C hC]
    congr 1
    · ring
    · ring
    · field_simp
  have hI : OddInv C hC (toPtJ 7 a) (fun _ => toF a.z) 1 { ai with z := a.z } ((List.replicate 8 default).set 0 g0)
      ((List.replicate 8 default).set 0 d.z) := by
    refine ⟨by simp, by simp, ⟨hai.x, hai.y, ha.z, hai.mx, hai.my, ha.mz, hai.inf⟩, by show ai.infinity = 0; rw [aii, g0i], ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro _
      refine ⟨az0, ?_⟩
      show OnJ (7 * C ^ 6) (toF ai.x) (toF ai.y) (toF a.z)
      rw [aix, aiy, g0x, g0y]
      unfold OnJ at ao ⊢
      linear_combination C ^ 6 * ao
    · show toPtJ (7 * C ^ 6) { ai with z := a.z } = _
      rw [toPtJ_fin (by show ai.infinity = 0; rw [aii, g0i]), ← hpt0]
      simp only [aix, aiy]
    · intro j hj
      have : j = 0 := by omega
      subst this
      rw [getD_set_eq' (by simp)]
      exact ⟨hg0, g0i⟩
    · intro j hj
      have : j = 0 := by omega
      subst this
      rw [getD_set_eq' (by simp)]
      exact ⟨az0, hpt0⟩
    · intro j hj
      have : j = 0 := by omega
      subst this
      rw [getD_set_eq' (by simp)]
      exact ⟨hd.z, by have := hd.mz; omega⟩
    · intro j hj1 hj; omega
  obtain ⟨ai8, pre8, zr8, W8, eL, hI8⟩ := odd_loop_spec chk C hC (toPtJ 7 a) hA _ hdgok rfl hdgon hdgpt 7 1 _ _ _ _
    (by omega) le_rfl hI
  obtain ⟨z, ez, vz, mz, -, fz⟩ := fe_mul_F chk ai8.z d.z hI8.ok.z hd.z (by have := hI8.ok.mz; omega)
    (by have := hd.mz; omega)
  have hW7 : W8 7 ≠ 0 := (hI8.ppt 7 (by omega)).1
  have fz' : toF z = W8 7 * C := by rw [fz, hI8.wz]
  refine ⟨pre8, zr8, z, ?_, hI8.lp, hI8.lz, vz, mz, by rw [fz']; exact mul_ne_zero hW7 hC, fun j hj => hI8.pok j hj,
    fun j hj => hI8.zok j hj, ?_⟩
  · have l0 : lget ((List.replicate 8 (default : Ge)).set 0 g0) 0 = some g0 := by
      have := lget_of ((List.replicate 8 (default : Ge)).set 0 g0) 0 (by simp)
      rw [getD_set_eq' (by simp)] at this
      simpa using this
    unfold odd_multiples_table
    rw [gej_is_infinity_spec chk a ha, obind, hi, vbind _ (show ((0 : Int) == 0) = true from rfl), ed, obind]
    dsimp only
    rw [hdg, obind, eg0, obind, lset_of _ 0 _ (by simp), obind, l0, obind, eai, obind, lset_of _ 0 _ (by simp), obind,
      show (8 : ℕ) - 1 = 7 from rfl, eL, obind]
    dsimp only
    rw [ez]
    rfl
  · intro j hj
    have hc := zp_mul zr8 W8 hI8.wr (7 - j) j (by omega)
    obtain ⟨hWj, hpj⟩ := hI8.ppt j hj
    have hc0 : zp zr8 8 j ≠ 0 := fun e => hW7 (by rw [← hc, e, zero_mul])
    apply (psi 7 C seven_ne hC).injective
    rw [← hpj, psi_ptJ, fz', mul_div_assoc, div_self hC, mul_one, ← hc,
      ← ptJ_scale (7 * C ^ 6) (toF (pre8.getD j default).x) (toF (pre8.getD j default).y) (W8 j) (zp zr8 8 j) hc0]
    congr 1 <;> ring

end Ecmult
