import Ecmult.OddTable
import MagConst.Impl

namespace MagConst

open Field Spec Modinv Group Ecmult

def Ord (b0 : F) : Prop := ∀ A : Pt b0, A ≠ 0 → ∀ k : ℕ, 0 < k → k < n → k • A ≠ 0

def NoYs (b0 : F) : Prop := ∀ C : F, C ≠ 0 → NoY (b0 * C ^ 6)

theorem toPtJ_ne_zeroG {b0 : F} (hb0 : b0 ≠ 0) {a : Gej} (hon : JOn b0 a) (hi : a.infinity = 0) : toPtJ b0 a ≠ 0 := by
  obtain ⟨z0, o⟩ := hon hi
  rw [toPtJ_fin hi, ptJ_some hb0 z0 o]
  exact WeierstrassCurve.Affine.Point.some_ne_zero _

structure OddInvG (b0 : F) (hb0 : b0 ≠ 0) (C : F) (hC : C ≠ 0) (A : Pt b0) (W : ℕ → F) (i : ℕ) (ai : Gej) (pre : List Ge) (zr : List Fe) :
    Prop where
  lp : pre.length = 16
  lz : zr.length = 16
  ok : GejOK ai
  inf : ai.infinity = 0
  on : JOn (b0 * C ^ 6) ai
  pt : toPtJ (b0 * C ^ 6) ai = psi b0 C hb0 hC ((2 * (i - 1) + 1) • A)
  wz : toF ai.z = W (i - 1)
  pok : ∀ j, j < i → GeOK (pre.getD j default) ∧ (pre.getD j default).infinity = 0
  ppt : ∀ j, j < i → W j ≠ 0 ∧
    ptJ (b0 * C ^ 6) (toF (pre.getD j default).x) (toF (pre.getD j default).y) (W j) =
      psi b0 C hb0 hC ((2 * j + 1) • A)
  zok : ∀ j, j < i → Valid (zr.getD j default) ∧ (zr.getD j default).magnitude ≤ 8
  wr : ∀ j, 1 ≤ j → j < i → W j = W (j - 1) * toF (zr.getD j default)

theorem psi_neG (b0 : F) (hb0 : b0 ≠ 0) (hord : Ord b0) (C : F) (hC : C ≠ 0) (A : Pt b0) (hA : A ≠ 0) (k : ℕ)
    (h0 : 0 < k) (hk : k < n) : psi b0 C hb0 hC (k • A) ≠ 0 := by
  intro e
  apply hord A hA k h0 hk
  apply (psi b0 C hb0 hC).injective
  rw [e, map_zero]

theorem odd_loop_specG (chk : Bool) (b0 : F) (hb0 : b0 ≠ 0) (hY0 : NoYs b0) (hord : Ord b0) (C : F) (hC : C ≠ 0) (A : Pt b0) (hA : A ≠ 0) (d_ge : Ge) (hd : GeOK d_ge)
    (hdi : d_ge.infinity = 0) (hdon : GeOn (b0 * C ^ 6) d_ge)
    (hdpt : toPt (b0 * C ^ 6) d_ge = psi b0 C hb0 hC (2 • A)) :
    ∀ fuel i ai pre zr W, i + fuel = 16 → 1 ≤ i → OddInvG b0 hb0 C hC A W i ai pre zr →
      ∃ ai' pre' zr' W', odd_loop chk 16 d_ge fuel i ai pre zr = some (ai', pre', zr') ∧
        OddInvG b0 hb0 C hC A W' 16 ai' pre' zr' := by
  have hb : b0 * C ^ 6 ≠ 0 := mul_ne_zero hb0 (pow_ne_zero 6 hC)
  intro fuel
  induction fuel with
  | zero =>
    intro i ai pre zr W hf _ hI
    have : i = 16 := by omega
    subst this
    exact ⟨ai, pre, zr, W, rfl, hI⟩
  | succ f ih =>
    intro i ai pre zr W hf h1 hI
    have hi8 : i < 16 := by omega
    obtain ⟨r, rz, e, hr, hron, hrpt, hsome, hz⟩ := gej_add_ge_var_spec chk (b0 * C ^ 6) hb (hY0 C hC) ai d_ge
      hI.ok hd hI.on hdon (some default) (fun q => absurd hI.inf q)
    obtain ⟨my, mz⟩ := gej_add_ge_var_mag hI.inf hdi e
    obtain ⟨z, rfl⟩ : ∃ z, rz = some z := Option.isSome_iff_exists.mp (by rw [hsome]; rfl)
    obtain ⟨vz, hzz⟩ := hz z rfl
    have mz' := mz z rfl
    have hpt : toPtJ (b0 * C ^ 6) r = psi b0 C hb0 hC ((2 * i + 1) • A) := by
      rw [hrpt, hI.pt, hdpt, ← map_add, ← add_nsmul]
      congr 2
      omega
    have hri : r.infinity = 0 :=
      toPtJ_ne_inf (by rw [hpt]; exact psi_neG b0 hb0 hord C hC A hA _ (by omega) (by unfold n; omega)) hr.inf
    obtain ⟨hg, hgok⟩ := ge_set_xy_spec chk r.x r.y hr.x hr.y hr.mx my
    have hzr : toF r.z = W (i - 1) * toF z := by rw [hzz hI.inf, hI.wz]
    obtain ⟨rz0, hrxy⟩ := hron hri
    set W' : ℕ → F := fun j => if j = i then toF r.z else W j with hW'
    have hI' : OddInvG b0 hb0 C hC A W' (i + 1) r (pre.set i ⟨r.x, r.y, 0⟩) (zr.set i z) := by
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

theorem zp_mul16 (zr : List Fe) (W : ℕ → F) (hwr : ∀ j, 1 ≤ j → j < 16 → W j = W (j - 1) * toF (zr.getD j default)) :
    ∀ k j, j + k = 15 → zp zr 16 j * W j = W 15 := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have : j = 15 := by omega
    subst this
    rw [show (15 : ℕ) = 16 - 1 from rfl, zp_last, one_mul]
  | succ k ih =>
    intro j hj
    rw [zp_step zr 16 j (by omega), ← ih (j + 1) (by omega), hwr (j + 1) (by omega) (by omega),
      show j + 1 - 1 = j by omega]
    ring

theorem odd_table_specG (chk : Bool) (b0 : F) (hb0 : b0 ≠ 0) (hY0 : NoYs b0) (hord : Ord b0) (a : Gej) (ha : GejOK a) (hon : JOn b0 a) (hi : a.infinity = 0) :
    ∃ pre zr z, odd_multiples_table chk 16 (List.replicate 16 default) (List.replicate 16 default) a =
        some (pre, zr, z) ∧ pre.length = 16 ∧ zr.length = 16 ∧ Valid z ∧ z.magnitude = 1 ∧ toF z ≠ 0 ∧
      (∀ j, j < 16 → GeOK (pre.getD j default) ∧ (pre.getD j default).infinity = 0) ∧
      (∀ j, j < 16 → Valid (zr.getD j default) ∧ (zr.getD j default).magnitude ≤ 8) ∧
      ∀ j, j < 16 → ptJ b0 (toF (pre.getD j default).x * zp zr 16 j ^ 2) (toF (pre.getD j default).y * zp zr 16 j ^ 3)
        (toF z) = (2 * j + 1) • toPtJ b0 a := by
  have hA := toPtJ_ne_zeroG hb0 hon hi
  have hYb0 : NoY b0 := by have := hY0 1 one_ne_zero; simpa using this
  obtain ⟨d, rzd, ed, hd, di, hdon, hdpt, -, -⟩ := gej_double_var_spec chk b0 hb0 hYb0 a ha hon none
  have dmy := (gej_double_var_ymag hi ed).1
  have di0 : d.infinity = 0 := by rw [di, hi]
  obtain ⟨hC, hdo⟩ := hdon di0
  set C := toF d.z with hCdef
  have hb : b0 * C ^ 6 ≠ 0 := mul_ne_zero hb0 (pow_ne_zero 6 hC)
  obtain ⟨hdg, hdgok⟩ := ge_set_xy_spec chk d.x d.y hd.x hd.y hd.mx (by omega)
  have hdgon : GeOn (b0 * C ^ 6) ⟨d.x, d.y, 0⟩ := by
    intro _
    show OnJ (b0 * C ^ 6) (toF d.x) (toF d.y) 1
    unfold OnJ at hdo ⊢
    rw [one_pow, mul_one]
    exact hdo
  have hdgpt : toPt (b0 * C ^ 6) ⟨d.x, d.y, 0⟩ = psi b0 C hb0 hC (2 • toPtJ b0 a) := by
    rw [toPt_fin rfl, two_nsmul, ← hdpt, toPtJ_fin di0, psi_ptJ, div_self hC]
  obtain ⟨g0, eg0, hg0, g0i, g0x, g0y, -⟩ := ge_set_gej_zinv_spec chk (b0 * C ^ 6) a d.z ha hd.z (by have := hd.mz; omega) hi
  obtain ⟨ai, eai, hai, aii, aix, aiy, -, -, -⟩ := gej_set_ge_spec chk (b0 * C ^ 6) g0 hg0
  obtain ⟨az0, ao⟩ := hon hi
  have hpt0 : ptJ (b0 * C ^ 6) (toF g0.x) (toF g0.y) (toF a.z) = psi b0 C hb0 hC ((2 * (1 - 1) + 1) • toPtJ b0 a) := by
    rw [show 2 * (1 - 1) + 1 = 1 from rfl, one_nsmul, toPtJ_fin hi, psi_ptJ, g0x, g0y,
      ← ptJ_scale (b0 * C ^ 6) (toF a.x) (toF a.y) (toF a.z / C) C hC]
    congr 1
    · ring
    · ring
    · field_simp
  have hI : OddInvG b0 hb0 C hC (toPtJ b0 a) (fun _ => toF a.z) 1 { ai with z := a.z } ((List.replicate 16 default).set 0 g0)
      ((List.replicate 16 default).set 0 d.z) := by
    refine ⟨by simp, by simp, ⟨hai.x, hai.y, ha.z, hai.mx, hai.my, ha.mz, hai.inf⟩, by show ai.infinity = 0; rw [aii, g0i], ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
    · intro _
      refine ⟨az0, ?_⟩
      show OnJ (b0 * C ^ 6) (toF ai.x) (toF ai.y) (toF a.z)
      rw [aix, aiy, g0x, g0y]
      unfold OnJ at ao ⊢
      linear_combination C ^ 6 * ao
    · show toPtJ (b0 * C ^ 6) { ai with z := a.z } = _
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
  obtain ⟨ai8, pre8, zr8, W8, eL, hI8⟩ := odd_loop_specG chk b0 hb0 hY0 hord C hC (toPtJ b0 a) hA _ hdgok rfl hdgon hdgpt 15 1 _ _ _ _
    (by omega) le_rfl hI
  obtain ⟨z, ez, vz, mz, -, fz⟩ := fe_mul_F chk ai8.z d.z hI8.ok.z hd.z (by have := hI8.ok.mz; omega)
    (by have := hd.mz; omega)
  have hW7 : W8 15 ≠ 0 := (hI8.ppt 15 (by omega)).1
  have fz' : toF z = W8 15 * C := by rw [fz, hI8.wz]
  refine ⟨pre8, zr8, z, ?_, hI8.lp, hI8.lz, vz, mz, by rw [fz']; exact mul_ne_zero hW7 hC, fun j hj => hI8.pok j hj,
    fun j hj => hI8.zok j hj, ?_⟩
  · have l0 : lget ((List.replicate 16 (default : Ge)).set 0 g0) 0 = some g0 := by
      have := lget_of ((List.replicate 16 (default : Ge)).set 0 g0) 0 (by simp)
      rw [getD_set_eq' (by simp)] at this
      simpa using this
    unfold odd_multiples_table
    rw [gej_is_infinity_spec chk a ha, obind, hi, vbind _ (show ((0 : Int) == 0) = true from rfl), ed, obind]
    dsimp only
    rw [hdg, obind, eg0, obind, lset_of _ 0 _ (by simp), obind, l0, obind, eai, obind, lset_of _ 0 _ (by simp), obind,
      show (16 : ℕ) - 1 = 15 from rfl, eL, obind]
    dsimp only
    rw [ez]
    rfl
  · intro j hj
    have hc := zp_mul16 zr8 W8 hI8.wr (15 - j) j (by omega)
    obtain ⟨hWj, hpj⟩ := hI8.ppt j hj
    have hc0 : zp zr8 16 j ≠ 0 := fun e => hW7 (by rw [← hc, e, zero_mul])
    apply (psi b0 C hb0 hC).injective
    rw [← hpj, psi_ptJ, fz', mul_div_assoc, div_self hC, mul_one, ← hc,
      ← ptJ_scale (b0 * C ^ 6) (toF (pre8.getD j default).x) (toF (pre8.getD j default).y) (W8 j) (zp zr8 16 j) hc0]
    congr 1 <;> ring

end MagConst
