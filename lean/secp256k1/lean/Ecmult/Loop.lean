import Ecmult.Get
import Mathlib.Tactic.Module

namespace Ecmult

open Field Spec Modinv Group Wnaf

def DigOK (w : ℕ) (x : ℕ → ℤ) (bits : ℤ) : Prop :=
  0 ≤ bits ∧ bits ≤ 129 ∧ (∀ i : ℕ, i < 129 → x i ≠ 0 → Digit w (x i)) ∧ (∀ i : ℕ, i < 129 → bits ≤ i → x i = 0)

structure LoopHyp (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) : Prop where
  zv : Valid c.Z
  zm : c.Z.magnitude ≤ 8
  a0 : c.no = 0 → A = 0
  tab : 0 < c.no → ATab (toF c.Z) hZ A c.pre_a c.aux
  d1 : 0 < c.no → DigOK 5 c.ps.wnaf_na_1 c.ps.bits_na_1
  dl : 0 < c.no → DigOK 5 c.ps.wnaf_na_lam c.ps.bits_na_lam
  g1 : DigOK 15 c.wnaf_ng_1 c.bits_ng_1
  g128 : DigOK 15 c.wnaf_ng_128 c.bits_ng_128

def term (c : LoopCtx) (A : Pt 7) (i : ℕ) : Pt 7 :=
  c.ps.wnaf_na_1 i • A + c.ps.wnaf_na_lam i • (lambda • A) + c.wnaf_ng_1 i • G +
    c.wnaf_ng_128 i • ((2 ^ 128 : ℕ) • G)

def wsums (c : LoopCtx) (A : Pt 7) (k : ℕ) : Pt 7 :=
  wsum c.ps.wnaf_na_1 k • A + wsum c.ps.wnaf_na_lam k • (lambda • A) + wsum c.wnaf_ng_1 k • G +
    wsum c.wnaf_ng_128 k • ((2 ^ 128 : ℕ) • G)

theorem aget_of (x : ℕ → ℤ) (i : ℕ) (hi : i < 129) : aget 129 x (i : ℤ) = some (x i) := by
  simp [aget, hi]

theorem bne_of {n : ℤ} (h : n ≠ 0) : (n != 0) = true := by simpa using h

theorem bne_of' {n : ℤ} (h : n = 0) : (n != 0) = false := by simp [h]

theorem add_a1_spec (chk : Bool) (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) (H : LoopHyp c A hZ) (hno : 0 < c.no)
    (i : ℕ) (hi : i < 129) (r : Gej) (hr : GejOK r) (hon : JOn (7 * toF c.Z ^ 6) r) :
    ∃ r', add_a1 chk c i r = some r' ∧ GejOK r' ∧ JOn (7 * toF c.Z ^ 6) r' ∧
      toPtJ (7 * toF c.Z ^ 6) r' = toPtJ (7 * toF c.Z ^ 6) r + psi 7 (toF c.Z) seven_ne hZ (c.ps.wnaf_na_1 i • A) := by
  have hb : (7 : F) * toF c.Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  obtain ⟨-, -, hdig, hz⟩ := H.d1 hno
  unfold add_a1
  rw [show WINDOW_A = 5 from rfl]
  by_cases hbi : (i : ℤ) < c.ps.bits_na_1
  · rw [ite_eq_left hbi, aget_of _ i hi, obind]
    by_cases hn : c.ps.wnaf_na_1 i = 0
    · rw [bne_of' hn, ite_eq_right Bool.false_ne_true]
      exact ⟨r, rfl, hr, hon, by rw [hn, zero_zsmul, map_zero, add_zero]⟩
    · rw [bne_of hn, ite_eq_left rfl]
      obtain ⟨t, et, ht, hton, htpt⟩ := table_get_ge_spec chk _ hZ A _ _ (H.tab hno) _ (hdig i hi hn)
      obtain ⟨r', rz, e, hr', hon', hpt', -⟩ := gej_add_ge_var_spec chk _ hb (noY_7 _ hZ) r t hr ht hon hton none
        (fun _ => rfl)
      rw [et, obind, e, obind]
      exact ⟨r', rfl, hr', hon', by rw [hpt', htpt]⟩
  · rw [ite_eq_right hbi]
    exact ⟨r, rfl, hr, hon, by rw [hz i hi (by omega), zero_zsmul, map_zero, add_zero]⟩

theorem add_al_spec (chk : Bool) (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) (H : LoopHyp c A hZ) (hno : 0 < c.no)
    (i : ℕ) (hi : i < 129) (r : Gej) (hr : GejOK r) (hon : JOn (7 * toF c.Z ^ 6) r) :
    ∃ r', add_al chk c i r = some r' ∧ GejOK r' ∧ JOn (7 * toF c.Z ^ 6) r' ∧
      toPtJ (7 * toF c.Z ^ 6) r' = toPtJ (7 * toF c.Z ^ 6) r +
        psi 7 (toF c.Z) seven_ne hZ (c.ps.wnaf_na_lam i • (lambda • A)) := by
  have hb : (7 : F) * toF c.Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  obtain ⟨-, -, hdig, hz⟩ := H.dl hno
  unfold add_al
  rw [show WINDOW_A = 5 from rfl]
  by_cases hbi : (i : ℤ) < c.ps.bits_na_lam
  · rw [ite_eq_left hbi, aget_of _ i hi, obind]
    by_cases hn : c.ps.wnaf_na_lam i = 0
    · rw [bne_of' hn, ite_eq_right Bool.false_ne_true]
      exact ⟨r, rfl, hr, hon, by rw [hn, zero_zsmul, map_zero, add_zero]⟩
    · rw [bne_of hn, ite_eq_left rfl]
      obtain ⟨t, et, ht, hton, htpt⟩ := table_get_ge_lambda_spec chk _ hZ A _ _ (H.tab hno) _ (hdig i hi hn)
      obtain ⟨r', rz, e, hr', hon', hpt', -⟩ := gej_add_ge_var_spec chk _ hb (noY_7 _ hZ) r t hr ht hon hton none
        (fun _ => rfl)
      rw [et, obind, e, obind]
      exact ⟨r', rfl, hr', hon', by rw [hpt', htpt]⟩
  · rw [ite_eq_right hbi]
    exact ⟨r, rfl, hr, hon, by rw [hz i hi (by omega), zero_zsmul, map_zero, add_zero]⟩

theorem add_g1_spec (chk : Bool) (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) (H : LoopHyp c A hZ)
    (i : ℕ) (hi : i < 129) (r : Gej) (hr : GejOK r) (hon : JOn (7 * toF c.Z ^ 6) r) :
    ∃ r', add_g1 chk c i r = some r' ∧ GejOK r' ∧ JOn (7 * toF c.Z ^ 6) r' ∧
      toPtJ (7 * toF c.Z ^ 6) r' = toPtJ (7 * toF c.Z ^ 6) r + psi 7 (toF c.Z) seven_ne hZ (c.wnaf_ng_1 i • G) := by
  have hb : (7 : F) * toF c.Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  obtain ⟨-, -, hdig, hz⟩ := H.g1
  unfold add_g1
  rw [show WINDOW_G = 15 from rfl]
  by_cases hbi : (i : ℤ) < c.bits_ng_1
  · rw [ite_eq_left hbi, aget_of _ i hi, obind]
    by_cases hn : c.wnaf_ng_1 i = 0
    · rw [bne_of' hn, ite_eq_right Bool.false_ne_true]
      exact ⟨r, rfl, hr, hon, by rw [hn, zero_zsmul, map_zero, add_zero]⟩
    · rw [bne_of hn, ite_eq_left rfl]
      obtain ⟨t, et, ht, hton, htpt⟩ := table_get_ge_storage_spec chk _ hZ pre_g G pre_g_ok _ (hdig i hi hn)
      obtain ⟨r', e, hr', hon', hpt'⟩ := gej_add_zinv_var_spec chk _ hb (noY_7 _ hZ) r t c.Z hr ht H.zv H.zm hZ hon hton
      rw [et, obind, e]
      exact ⟨r', rfl, hr', hon', by rw [hpt', htpt]⟩
  · rw [ite_eq_right hbi]
    exact ⟨r, rfl, hr, hon, by rw [hz i hi (by omega), zero_zsmul, map_zero, add_zero]⟩

theorem add_g128_spec (chk : Bool) (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) (H : LoopHyp c A hZ)
    (i : ℕ) (hi : i < 129) (r : Gej) (hr : GejOK r) (hon : JOn (7 * toF c.Z ^ 6) r) :
    ∃ r', add_g128 chk c i r = some r' ∧ GejOK r' ∧ JOn (7 * toF c.Z ^ 6) r' ∧
      toPtJ (7 * toF c.Z ^ 6) r' = toPtJ (7 * toF c.Z ^ 6) r +
        psi 7 (toF c.Z) seven_ne hZ (c.wnaf_ng_128 i • ((2 ^ 128 : ℕ) • G)) := by
  have hb : (7 : F) * toF c.Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  obtain ⟨-, -, hdig, hz⟩ := H.g128
  unfold add_g128
  rw [show WINDOW_G = 15 from rfl]
  by_cases hbi : (i : ℤ) < c.bits_ng_128
  · rw [ite_eq_left hbi, aget_of _ i hi, obind]
    by_cases hn : c.wnaf_ng_128 i = 0
    · rw [bne_of' hn, ite_eq_right Bool.false_ne_true]
      exact ⟨r, rfl, hr, hon, by rw [hn, zero_zsmul, map_zero, add_zero]⟩
    · rw [bne_of hn, ite_eq_left rfl]
      obtain ⟨t, et, ht, hton, htpt⟩ := table_get_ge_storage_spec chk _ hZ pre_g_128 _ pre_g_128_ok _ (hdig i hi hn)
      obtain ⟨r', e, hr', hon', hpt'⟩ := gej_add_zinv_var_spec chk _ hb (noY_7 _ hZ) r t c.Z hr ht H.zv H.zm hZ hon hton
      rw [et, obind, e]
      exact ⟨r', rfl, hr', hon', by rw [hpt', htpt]⟩
  · rw [ite_eq_right hbi]
    exact ⟨r, rfl, hr, hon, by rw [hz i hi (by omega), zero_zsmul, map_zero, add_zero]⟩

theorem step_spec (chk : Bool) (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) (H : LoopHyp c A hZ)
    (i : ℕ) (hi : i < 129) (r : Gej) (hr : GejOK r) (hon : JOn (7 * toF c.Z ^ 6) r) :
    ∃ r', strauss_step chk c i r = some r' ∧ GejOK r' ∧ JOn (7 * toF c.Z ^ 6) r' ∧
      toPtJ (7 * toF c.Z ^ 6) r' = toPtJ (7 * toF c.Z ^ 6) r + toPtJ (7 * toF c.Z ^ 6) r +
        psi 7 (toF c.Z) seven_ne hZ (term c A i) := by
  have hb : (7 : F) * toF c.Z ^ 6 ≠ 0 := mul_ne_zero seven_ne (pow_ne_zero 6 hZ)
  obtain ⟨r1, rz, e1, hr1, -, hon1, hpt1, -⟩ := gej_double_var_spec chk _ hb (noY_7 _ hZ) r hr hon none
  have hA : ∃ r2, (if 0 < c.no then add_a1 chk c i r1 >>= fun r => add_al chk c i r else pure r1) = some r2 ∧
      GejOK r2 ∧ JOn (7 * toF c.Z ^ 6) r2 ∧ toPtJ (7 * toF c.Z ^ 6) r2 = toPtJ (7 * toF c.Z ^ 6) r1 +
        psi 7 (toF c.Z) seven_ne hZ (c.ps.wnaf_na_1 i • A + c.ps.wnaf_na_lam i • (lambda • A)) := by
    by_cases hno : 0 < c.no
    · rw [ite_eq_left hno]
      obtain ⟨ra, ea, hra, hona, hpta⟩ := add_a1_spec chk c A hZ H hno i hi r1 hr1 hon1
      obtain ⟨rb, eb, hrb, honb, hptb⟩ := add_al_spec chk c A hZ H hno i hi ra hra hona
      rw [ea, obind]
      exact ⟨rb, eb, hrb, honb, by rw [hptb, hpta, map_add, add_assoc]⟩
    · rw [ite_eq_right hno]
      have hA0 := H.a0 (by omega)
      subst hA0
      exact ⟨r1, rfl, hr1, hon1, by simp only [nsmul_zero, smul_zero, zsmul_zero, add_zero, map_zero]⟩
  obtain ⟨r2, e2, hr2, hon2, hpt2⟩ := hA
  obtain ⟨r3, e3, hr3, hon3, hpt3⟩ := add_g1_spec chk c A hZ H i hi r2 hr2 hon2
  obtain ⟨r4, e4, hr4, hon4, hpt4⟩ := add_g128_spec chk c A hZ H i hi r3 hr3 hon3
  refine ⟨r4, ?_, hr4, hon4, ?_⟩
  · unfold strauss_step
    rw [e1, obind]
    dsimp only
    by_cases hno : 0 < c.no
    · rw [ite_eq_left hno] at e2 ⊢
      obtain ⟨ra, ea, eb⟩ := obind_eq_some e2
      rw [ea, obind, eb, obind, e3, obind, e4]
    · rw [ite_eq_right hno] at e2 ⊢
      cases e2
      rw [pure_bind, e3, obind, e4]
  · rw [hpt4, hpt3, hpt2, hpt1, term]
    simp only [map_add]
    abel

theorem wsums_succ (c : LoopCtx) (A : Pt 7) (P : Pt 7) (k : ℕ) :
    (2 ^ k : ℕ) • (P + P + term c A k) + wsums c A k = (2 ^ (k + 1) : ℕ) • P + wsums c A (k + 1) := by
  simp only [wsums, term, wsum]
  rw [← natCast_zsmul, ← natCast_zsmul]
  push_cast
  module

theorem loop_spec (chk : Bool) (c : LoopCtx) (A : Pt 7) (hZ : toF c.Z ≠ 0) (H : LoopHyp c A hZ) :
    ∀ k, k ≤ 129 → ∀ (r : Gej) (P : Pt 7), GejOK r → JOn (7 * toF c.Z ^ 6) r →
      toPtJ (7 * toF c.Z ^ 6) r = psi 7 (toF c.Z) seven_ne hZ P →
      ∃ r', strauss_loop chk c k r = some r' ∧ GejOK r' ∧ JOn (7 * toF c.Z ^ 6) r' ∧
        toPtJ (7 * toF c.Z ^ 6) r' = psi 7 (toF c.Z) seven_ne hZ ((2 ^ k : ℕ) • P + wsums c A k) := by
  intro k
  induction k with
  | zero =>
    intro _ r P hr hon hpt
    refine ⟨r, rfl, hr, hon, ?_⟩
    rw [hpt]
    simp [wsums, wsum]
  | succ k ih =>
    intro hk r P hr hon hpt
    obtain ⟨r1, e1, hr1, hon1, hpt1⟩ := step_spec chk c A hZ H k (by omega) r hr hon
    obtain ⟨r2, e2, hr2, hon2, hpt2⟩ := ih (by omega) r1 (P + P + term c A k) hr1 hon1
      (by rw [hpt1, hpt, map_add, map_add])
    refine ⟨r2, ?_, hr2, hon2, ?_⟩
    · show (strauss_step chk c (k : ℤ) r >>= fun r => strauss_loop chk c k r) = some r2
      rw [e1, obind, e2]
    · rw [hpt2, wsums_succ]

end Ecmult
