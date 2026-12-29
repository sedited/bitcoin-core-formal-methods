import Ecmult.PreG
import Ecmult.Order
import Wnaf.Inv

namespace Ecmult

open Field Spec Modinv Group Wnaf

structure ATab (Z : F) (hZ : Z ≠ 0) (A : Pt 7) (pre : List Ge) (aux : List Fe) : Prop where
  lp : pre.length = 8
  la : aux.length = 8
  ok : ∀ j, j < 8 → GeOK (pre.getD j default)
  inf : ∀ j, j < 8 → (pre.getD j default).infinity = 0
  my : ∀ j, j < 8 → (pre.getD j default).y.magnitude ≤ 1
  on : ∀ j, j < 8 → GeOn (7 * Z ^ 6) (pre.getD j default)
  pt : ∀ j, j < 8 → toPt (7 * Z ^ 6) (pre.getD j default) = psi 7 Z seven_ne hZ ((2 * j + 1) • A)
  aok : ∀ j, j < 8 → Valid (aux.getD j default) ∧ (aux.getD j default).magnitude ≤ 4
  ax : ∀ j, j < 8 → toF (aux.getD j default) = (beta : F) * toF (pre.getD j default).x

theorem idx_pos (w : ℕ) (n : ℤ) (hd : Digit w n) (h0 : 0 < n) :
    ∃ j : ℕ, (n - 1).tdiv 2 = j ∧ (2 * j + 1 : ℤ) = n ∧ (2 * j + 1 : ℤ) ≤ 2 ^ (w - 1) - 1 := by
  obtain ⟨hodd, -, hhi⟩ := hd
  refine ⟨((n - 1) / 2).toNat, ?_, ?_, ?_⟩
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  · omega
  · omega

theorem idx_neg (w : ℕ) (n : ℤ) (hd : Digit w n) (h0 : ¬ 0 < n) :
    ∃ j : ℕ, (-n - 1).tdiv 2 = j ∧ (2 * j + 1 : ℤ) = -n ∧ (2 * j + 1 : ℤ) ≤ 2 ^ (w - 1) - 1 := by
  obtain ⟨hodd, hlo, -⟩ := hd
  have hn : n ≠ 0 := by rintro rfl; simp at hodd
  refine ⟨((-n - 1) / 2).toNat, ?_, ?_, ?_⟩
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  · omega
  · omega

theorem table_verify_ok (chk : Bool) (w : ℕ) (n : ℤ) (hd : Digit w n) : table_verify chk n w = some () := by
  obtain ⟨hodd, hlo, hhi⟩ := hd
  simp only [table_verify]
  rw [vbind _ (by simp [hodd]), vbind _ (by simp; omega)]
  exact vcheck_ok (by simp; omega)

theorem toPt_negy (b : F) (g : Ge) (y : Fe) (hy : toF y = -toF g.y) :
    toPt b { g with y := y } = -toPt b g := by
  unfold toPt
  simp only
  split
  · rw [hy, ptJ_neg]
  · rw [neg_zero]

theorem toPtZ_negy (b Z : F) (g : Ge) (y : Fe) (hy : toF y = -toF g.y) :
    toPtZ b { g with y := y } Z = -toPtZ b g Z := by
  unfold toPtZ
  simp only
  split
  · rw [hy, ptJ_neg]
  · rw [neg_zero]

theorem geOn_negy (b : F) (g : Ge) (y : Fe) (hy : toF y = -toF g.y) (h : GeOn b g) : GeOn b { g with y := y } := by
  intro hi
  have o := h hi
  unfold OnJ at o ⊢
  simp only [hy, neg_sq]
  exact o

theorem geOnZ_negy (b Z : F) (g : Ge) (y : Fe) (hy : toF y = -toF g.y) (h : GeOnZ b g Z) :
    GeOnZ b { g with y := y } Z := by
  intro hi
  obtain ⟨z0, o⟩ := h hi
  refine ⟨z0, ?_⟩
  unfold OnJ at o ⊢
  simp only [hy, neg_sq]
  exact o

theorem table_get_ge_spec (chk : Bool) (Z : F) (hZ : Z ≠ 0) (A : Pt 7) (pre : List Ge) (aux : List Fe)
    (T : ATab Z hZ A pre aux) (n : ℤ) (hd : Digit 5 n) :
    ∃ t, table_get_ge chk pre n 5 = some t ∧ GeOK t ∧ GeOn (7 * Z ^ 6) t ∧
      toPt (7 * Z ^ 6) t = psi 7 Z seven_ne hZ (n • A) := by
  unfold table_get_ge
  rw [table_verify_ok chk 5 n hd, obind]
  by_cases h0 : 0 < n
  · obtain ⟨j, ej, e2, e3⟩ := idx_pos 5 n hd h0
    have hj : j < 8 := by norm_num at e3; omega
    rw [ite_eq_left h0, ej, lget_of pre j (by rw [T.lp]; exact hj)]
    refine ⟨_, rfl, T.ok j hj, T.on j hj, ?_⟩
    rw [T.pt j hj, ← e2, ← natCast_zsmul]
    push_cast
    rfl
  · obtain ⟨j, ej, e2, e3⟩ := idx_neg 5 n hd h0
    have hj : j < 8 := by norm_num at e3; omega
    rw [ite_eq_right h0, ej, lget_of pre j (by rw [T.lp]; exact hj), obind]
    have hok := T.ok j hj
    obtain ⟨y, ey, vy, my, -, fy⟩ := fe_negate_F chk _ 1 hok.y (by decide) (by decide) (T.my j hj)
    rw [ey, obind]
    refine ⟨_, rfl, ⟨hok.x, vy, hok.mx, by rw [my]; decide, hok.inf⟩, geOn_negy _ _ _ fy (T.on j hj), ?_⟩
    rw [toPt_negy _ _ _ fy, T.pt j hj, ← map_neg, show n = -((2 * j + 1 : ℕ) : ℤ) by push_cast; omega,
      neg_zsmul, natCast_zsmul]

theorem table_get_ge_lambda_spec (chk : Bool) (Z : F) (hZ : Z ≠ 0) (A : Pt 7) (pre : List Ge) (aux : List Fe)
    (T : ATab Z hZ A pre aux) (n : ℤ) (hd : Digit 5 n) :
    ∃ t, table_get_ge_lambda chk pre aux n 5 = some t ∧ GeOK t ∧ GeOn (7 * Z ^ 6) t ∧
      toPt (7 * Z ^ 6) t = psi 7 Z seven_ne hZ (n • (lambda • A)) := by
  have hb : (7 : F) * Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  have key : ∀ j, j < 8 → ∃ t, ge_set_xy chk (aux.getD j default) (pre.getD j default).y = some t ∧ GeOK t ∧
      t.y = (pre.getD j default).y ∧ t.infinity = 0 ∧ GeOn (7 * Z ^ 6) t ∧
      toPt (7 * Z ^ 6) t = psi 7 Z seven_ne hZ ((2 * j + 1) • (lambda • A)) := by
    intro j hj
    have hok := T.ok j hj
    obtain ⟨va, ma⟩ := T.aok j hj
    obtain ⟨e, hg⟩ := ge_set_xy_spec chk _ _ va hok.y ma hok.my
    refine ⟨_, e, hg, rfl, rfl, ?_, ?_⟩
    · intro _
      have o := T.on j hj (T.inf j hj)
      show OnJ (7 * Z ^ 6) (toF (aux.getD j default)) (toF (pre.getD j default).y) 1
      rw [T.ax j hj]
      unfold OnJ at o ⊢
      rw [mul_pow, beta_cube, one_mul]
      exact o
    · rw [toPt_fin rfl]
      simp only
      rw [T.ax j hj, ← phi_ptJ _ _ _ _ hb, ← toPt_fin (T.inf j hj), T.pt j hj, ← lambda_E h1_holds Z hZ,
        ← map_nsmul, smul_comm]
  unfold table_get_ge_lambda
  rw [table_verify_ok chk 5 n hd, obind]
  by_cases h0 : 0 < n
  · obtain ⟨j, ej, e2, e3⟩ := idx_pos 5 n hd h0
    have hj : j < 8 := by norm_num at e3; omega
    obtain ⟨t, et, ht, -, -, hon, hpt⟩ := key j hj
    rw [ite_eq_left h0, ej, lget_of aux j (by rw [T.la]; exact hj), obind, lget_of pre j (by rw [T.lp]; exact hj), obind, et]
    refine ⟨_, rfl, ht, hon, ?_⟩
    rw [hpt, ← e2, ← natCast_zsmul]
    push_cast
    rfl
  · obtain ⟨j, ej, e2, e3⟩ := idx_neg 5 n hd h0
    have hj : j < 8 := by norm_num at e3; omega
    obtain ⟨t, et, ht, ty, -, hon, hpt⟩ := key j hj
    rw [ite_eq_right h0, ej, lget_of aux j (by rw [T.la]; exact hj), obind, lget_of pre j (by rw [T.lp]; exact hj), obind,
      et, obind]
    obtain ⟨y, ey, vy, my, -, fy⟩ := fe_negate_F chk _ 1 ht.y (by decide) (by decide) (by rw [ty]; exact T.my j hj)
    rw [ey, obind]
    refine ⟨_, rfl, ⟨ht.x, vy, ht.mx, by rw [my]; decide, ht.inf⟩, geOn_negy _ _ _ fy hon, ?_⟩
    rw [toPt_negy _ _ _ fy, hpt, ← map_neg, show n = -((2 * j + 1 : ℕ) : ℤ) by push_cast; omega,
      neg_zsmul, natCast_zsmul]

theorem ge_from_storage_ymag {chk : Bool} {s : GeSt} {r : Ge} (h : ge_from_storage chk s = some r) :
    r.y.magnitude = 1 := by
  simp only [ge_from_storage] at h
  obpeel h
  obtain ⟨y, hy, h⟩ := obind_eq_some h
  obpeel h
  cases h
  simp only [fe_from_storage] at hy
  obpeel hy
  cases hy
  rfl

theorem table_get_ge_storage_spec (chk : Bool) (Z : F) (hZ : Z ≠ 0) (pre : List GeSt) (P0 : Pt 7)
    (hp : PreOK pre P0) (n : ℤ) (hd : Digit 15 n) :
    ∃ t, table_get_ge_storage chk pre n 15 = some t ∧ GeOK t ∧ GeOnZ (7 * Z ^ 6) t (Z⁻¹) ∧
      toPtZ (7 * Z ^ 6) t (Z⁻¹) = psi 7 Z seven_ne hZ (n • P0) := by
  have key : ∀ j : ℕ, j < 8192 → ∃ s r, lget pre (j : ℤ) = some s ∧ ge_from_storage chk s = some r ∧ GeOK r ∧
      r.infinity = 0 ∧ r.y.magnitude = 1 ∧ GeOnZ (7 * Z ^ 6) r (Z⁻¹) ∧
      toPtZ (7 * Z ^ 6) r (Z⁻¹) = psi 7 Z seven_ne hZ ((2 * j + 1) • P0) := by
    intro j hj
    obtain ⟨s, es, sx, sy, hn, hpt⟩ := hp j hj
    obtain ⟨r, er, hr, ri, -, -, fx, fy⟩ := ge_from_storage_spec chk s sx sy
    have fx' : toF r.x = (stv s.x : F) := by rw [← fx, ZMod.natCast_zmod_val]
    have fy' : toF r.y = (stv s.y : F) := by rw [← fy, ZMod.natCast_zmod_val]
    have hq := (nonsingular_iff 7 _ _ seven_ne).mp hn
    refine ⟨s, r, es, er, hr, ri, ge_from_storage_ymag er, fun _ => ⟨inv_ne_zero hZ, ?_⟩, ?_⟩
    · rw [fx', fy']
      unfold OnJ
      rw [inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 6 hZ), mul_one]
      exact hq
    · unfold toPtZ
      rw [ite_eq_left ri, fx', fy', ← one_div, ← psi_ptJ 7 Z _ _ _ seven_ne hZ, ← hpt]
      congr 1
      rw [ptJ_some seven_ne one_ne_zero (by unfold OnJ; rw [one_pow, mul_one]; exact hq)]
      simp only [one_pow, div_one]
  unfold table_get_ge_storage
  rw [table_verify_ok chk 15 n hd, obind]
  by_cases h0 : 0 < n
  · obtain ⟨j, ej, e2, e3⟩ := idx_pos 15 n hd h0
    have hj : j < 8192 := by norm_num at e3; omega
    obtain ⟨s, r, es, er, hr, -, -, hon, hpt⟩ := key j hj
    rw [ite_eq_left h0, ej, es, obind, er]
    refine ⟨_, rfl, hr, hon, ?_⟩
    rw [hpt, ← e2, ← natCast_zsmul]
    push_cast
    rfl
  · obtain ⟨j, ej, e2, e3⟩ := idx_neg 15 n hd h0
    have hj : j < 8192 := by norm_num at e3; omega
    obtain ⟨s, r, es, er, hr, -, rm, hon, hpt⟩ := key j hj
    rw [ite_eq_right h0, ej, es, obind, er, obind]
    obtain ⟨y, ey, vy, my, -, fy⟩ := fe_negate_F chk _ 1 hr.y (by decide) (by decide) (by rw [rm])
    rw [ey, obind]
    refine ⟨_, rfl, ⟨hr.x, vy, hr.mx, by rw [my]; decide, hr.inf⟩, geOnZ_negy _ _ _ _ fy hon, ?_⟩
    rw [toPtZ_negy _ _ _ _ fy, hpt, ← map_neg, show n = -((2 * j + 1 : ℕ) : ℤ) by push_cast; omega,
      neg_zsmul, natCast_zsmul]

end Ecmult
