import Group.AddGe
import MagGen.Impl
import Ecmult.Correct

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

theorem noY7 : NoY 7 := by
  have := noY_7 1 one_ne_zero
  simpa using this

theorem gej_add_var_spec (chk : Bool) (b : F) (hb : b ≠ 0) (hY : NoY b) (a q : Gej) (ha : GejOK a) (hq : GejOK q)
    (hona : JOn b a) (honq : JOn b q) :
    ∃ r, gej_add_var chk a q = some r ∧ GejOK r ∧ JOn b r ∧ toPtJ b r = toPtJ b a + toPtJ b q := by
  have mx := ha.mx
  have my := ha.my
  have mzz := ha.mz
  have qmx := hq.mx
  have qmy := hq.my
  have qmz := hq.mz
  simp only [gej_add_var]
  rw [gej_verify_ok chk _ ha, obind, gej_verify_ok chk _ hq, obind]
  suffices H : ∃ r, gej_add_var_impl chk a q = some r ∧ GejOK r ∧ JOn b r ∧ toPtJ b r = toPtJ b a + toPtJ b q by
    obtain ⟨r, e, hr, h2, h3⟩ := H
    rw [e, obind, gej_verify_ok chk _ hr, obind]
    exact ⟨r, rfl, hr, h2, h3⟩
  simp only [gej_add_var_impl]
  by_cases ai : a.infinity = 0
  swap
  · rw [bne_inf' _ ai]
    simp only [ite_true]
    exact ⟨q, rfl, hq, honq, by rw [toPtJ_inf ai, zero_add]⟩
  rw [bne_inf _ ai]
  simp only [Bool.false_eq_true, ite_false]
  by_cases qi : q.infinity = 0
  swap
  · rw [bne_inf' _ qi]
    simp only [ite_true]
    exact ⟨a, rfl, ha, hona, by rw [toPtJ_inf qi, add_zero]⟩
  rw [bne_inf _ qi]
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨z0, oa⟩ := hona ai
  obtain ⟨zq, oq⟩ := honq qi
  obtain ⟨z22, e0, v0, m0, -, f0⟩ := fe_sqr_F chk q.z hq.z (by omega)
  obtain ⟨z12, e1, v1, m1, -, f1⟩ := fe_sqr_F chk a.z ha.z (by omega)
  obtain ⟨u1, e2, v2, m2, -, f2⟩ := fe_mul_F chk a.x z22 ha.x v0 (by omega) (by omega)
  obtain ⟨u2, e3, v3, m3, -, f3⟩ := fe_mul_F chk q.x z12 hq.x v1 (by omega) (by omega)
  obtain ⟨s1, e4, v4, m4, -, f4⟩ := fe_mul_F chk a.y z22 ha.y v0 (by omega) (by omega)
  obtain ⟨s1', e5, v5, m5, -, f5⟩ := fe_mul_F chk s1 q.z v4 hq.z (by omega) (by omega)
  obtain ⟨s2, e6, v6, m6, -, f6⟩ := fe_mul_F chk q.y z12 hq.y v1 (by omega) (by omega)
  obtain ⟨s2', e7, v7, m7, -, f7⟩ := fe_mul_F chk s2 a.z v6 ha.z (by omega) (by omega)
  obtain ⟨h1, e8, v8, m8, -, f8⟩ := fe_negate_F chk u1 1 v2 (by decide) (by decide) (by omega)
  obtain ⟨h2, e9, v9, m9, -, f9⟩ := fe_add_F chk h1 u2 v8 v3 (by omega)
  obtain ⟨i1, e10, v10, m10, -, f10⟩ := fe_negate_F chk s2' 1 v7 (by decide) (by decide) (by omega)
  obtain ⟨i2, e11, v11, m11, -, f11⟩ := fe_add_F chk i1 s1' v10 v5 (by omega)
  have hF : toF h2 = toF q.x * toF a.z ^ 2 - toF a.x * toF q.z ^ 2 := by rw [f9, f8, f3, f2, f1, f0]; ring
  have iF : toF i2 = toF a.y * toF q.z ^ 3 - toF q.y * toF a.z ^ 3 := by
    rw [f11, f10, f7, f6, f5, f4, f1, f0]; ring
  rw [e0, obind, e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, e6, obind, e7, obind, e8, obind, e9, obind,
    e10, obind, e11, obind, fe_normalizes_to_zero_var_F chk h2 v9, obind]
  rw [toPtJ_fin ai, toPtJ_fin qi]
  by_cases hh : toF h2 = 0
  · simp only [hh, decide_true, ite_true]
    rw [fe_normalizes_to_zero_var_F chk i2 v11, obind]
    by_cases ii : toF i2 = 0
    · simp only [ii, decide_true, ite_true]
      obtain ⟨r, rz, e, hr, -, hro, hp, -, -⟩ := gej_double_var_spec chk b hb hY a ha hona none
      rw [e, obind]
      have eq := ptJ_eq_of b _ _ _ _ _ _ z0 zq (by rw [← hF]; exact hh) (by rw [← iF]; exact ii)
      exact ⟨r, rfl, hr, hro, by rw [hp, toPtJ_fin ai, ← eq]⟩
    · simp only [ii, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨r, e, hr, ri, -, -, -⟩ := gej_set_infinity_spec chk
      have hopp := ptJ_add_opp b _ _ _ _ _ _ hb z0 zq oa oq (by rw [← hF]; exact hh) (by rw [← iF]; exact ii)
      exact ⟨r, e, hr, fun h => absurd h (by rw [ri]; decide), by rw [toPtJ_inf (by rw [ri]; decide), hopp]⟩
  · simp only [hh, decide_false, Bool.false_eq_true, ite_false]
    obtain ⟨t, e12, v12, m12, -, f12⟩ := fe_mul_F chk h2 q.z v9 hq.z (by omega) (by omega)
    obtain ⟨rz, e13, v13, m13, -, f13⟩ := fe_mul_F chk a.z t ha.z v12 (by omega) (by omega)
    obtain ⟨g2, e14, v14, m14, -, f14⟩ := fe_sqr_F chk h2 v9 (by omega)
    obtain ⟨g3, e15, v15, m15, -, f15⟩ := fe_negate_F chk g2 1 v14 (by decide) (by decide) (by omega)
    obtain ⟨k3, e16, v16, m16, -, f16⟩ := fe_mul_F chk g3 h2 v15 v9 (by omega) (by omega)
    obtain ⟨t1, e17, v17, m17, -, f17⟩ := fe_mul_F chk u1 g3 v2 v15 (by omega) (by omega)
    obtain ⟨x1, e18, v18, m18, -, f18⟩ := fe_sqr_F chk i2 v11 (by omega)
    obtain ⟨x2, e19, v19, m19, -, f19⟩ := fe_add_F chk x1 k3 v18 v16 (by omega)
    obtain ⟨x3, e20, v20, m20, -, f20⟩ := fe_add_F chk x2 t1 v19 v17 (by omega)
    obtain ⟨x4, e21, v21, m21, -, f21⟩ := fe_add_F chk x3 t1 v20 v17 (by omega)
    obtain ⟨t2, e22, v22, m22, -, f22⟩ := fe_add_F chk t1 x4 v17 v21 (by omega)
    obtain ⟨y1, e23, v23, m23, -, f23⟩ := fe_mul_F chk t2 i2 v22 v11 (by omega) (by omega)
    obtain ⟨k4, e24, v24, m24, -, f24⟩ := fe_mul_F chk k3 s1' v16 v5 (by omega) (by omega)
    obtain ⟨y2, e25, v25, m25, -, f25⟩ := fe_add_F chk y1 k4 v23 v24 (by omega)
    rw [e12, obind, e13, obind, e14, obind, e15, obind, e16, obind, e17, obind, e18, obind, e19, obind, e20, obind,
      e21, obind, e22, obind, e23, obind, e24, obind, e25, obind]
    have hu1 : toF u1 = toF a.x * toF q.z ^ 2 := by rw [f2, f0]
    have hs1 : toF s1' = toF a.y * toF q.z ^ 3 := by rw [f5, f4, f0]; ring
    have key := ptJ_add_eq b _ _ _ _ _ _ (toF u1) (toF s1') (toF h2) (toF i2) (toF x4) (toF y2)
      (toF rz) hb z0 zq oa oq hu1 hs1 (by rw [hF, hu1]) (by rw [iF, hs1]) hh
      (by rw [f21, f20, f19, f18, f17, f16, f15, f14]; ring)
      (by rw [f25, f24, f23, f22, f21, f20, f19, f18, f17, f16, f15, f14]; ring)
      (by rw [f13, f12]; ring)
    have hr : GejOK ⟨x4, y2, rz, 0⟩ := gejOK_mk v21 v25 v13 (by omega) (by omega) (by omega) (Or.inl rfl)
    refine ⟨⟨x4, y2, rz, 0⟩, rfl, hr, fun _ => ⟨?_, key.1⟩, by rw [toPtJ_fin rfl]; exact key.2⟩
    rw [f13, f12]; exact mul_ne_zero z0 (mul_ne_zero hh zq)

theorem split_zero (chk : Bool) : split_128 chk scalar_zero = some (scalar_zero, scalar_zero) := by
  obtain ⟨r1, r2, e, h1, h2, -⟩ := split_128_spec chk scalar_zero (by decide)
  rw [e]
  have e1 : r1 = scalar_zero := sval_inj _ _ (by rw [h1]; rfl)
  have e2 : r2 = scalar_zero := sval_inj _ _ (by rw [h2]; rfl)
  rw [e1, e2]

theorem wnaf_zero_bits (chk : Bool) :
    (Wnaf.ecmult_wnaf chk (fun _ => 0) 129 scalar_zero (WINDOW_G : Int)).map Prod.snd = some 0 := by
  cases chk <;> decide +kernel

theorem wnaf_zero (chk : Bool) : ∃ w, Wnaf.ecmult_wnaf chk (fun _ => 0) 129 scalar_zero (WINDOW_G : Int) = some (w, 0) := by
  have h := wnaf_zero_bits chk
  cases e : Wnaf.ecmult_wnaf chk (fun _ => 0) 129 scalar_zero (WINDOW_G : Int) with
  | none => rw [e] at h; simp at h
  | some p => rw [e] at h; simp at h; exact ⟨p.1, by rw [← h]⟩

theorem step_nog (chk : Bool) (no : ℕ) (pre : List Ge) (aux : List Fe) (ps : PointState) (w1 w2 w1' w2' : ℕ → ℤ)
    (Z : Fe) (i : ℤ) (hi : 0 ≤ i) (r : Gej) :
    strauss_step chk ⟨no, pre, aux, ps, w1, w2, 0, 0, Z⟩ i r = strauss_step chk ⟨no, pre, aux, ps, w1', w2', 0, 0, Z⟩ i r := by
  simp only [strauss_step, add_g1, add_g128, add_a1, add_al, show ¬ (i < 0) from by omega, ite_false]

theorem loop_nog (chk : Bool) (no : ℕ) (pre : List Ge) (aux : List Fe) (ps : PointState) (w1 w2 w1' w2' : ℕ → ℤ)
    (Z : Fe) : ∀ k (r : Gej),
    strauss_loop chk ⟨no, pre, aux, ps, w1, w2, 0, 0, Z⟩ k r = strauss_loop chk ⟨no, pre, aux, ps, w1', w2', 0, 0, Z⟩ k r := by
  intro k
  induction k with
  | zero => intro r; rfl
  | succ k ih =>
    intro r
    simp only [strauss_loop]
    rw [step_nog chk no pre aux ps w1 w2 w1' w2' Z k (by omega) r]
    congr 1
    funext r'
    exact ih r'

theorem g_null_eq (chk : Bool) (no : ℕ) (ps : PointState) (pre : List Ge) (aux : List Fe) (Z : Fe) (bits : ℤ) :
    strauss_g chk no ps pre aux Z bits scalar_zero = strauss_g_null chk no ps pre aux Z bits := by
  obtain ⟨w, ew⟩ := wnaf_zero chk
  simp only [strauss_g, strauss_g_null]
  rw [split_zero, obind]
  simp only
  rw [ew]
  simp only [obind]
  rw [show (max_bits (max_bits bits 0) 0).toNat = bits.toNat by simp only [max_bits]; split_ifs <;> omega]
  congr 1
  funext r
  rw [loop_nog chk no pre aux ps w w (fun _ => 0) (fun _ => 0) Z]

theorem ng_null_eq (chk : Bool) (a : Gej) (na : Sc) : ecmult_ng_null chk a na = ecmult chk a na scalar_zero := by
  simp only [ecmult_ng_null, ecmult, strauss_wnaf, g_null_eq]

theorem ecmult_ng_null_spec (chk : Bool) (a : Gej) (na : Sc) (ha : GejOK a) (hon : JOn 7 a) (hna : sval na < N) :
    ∃ r, ecmult_ng_null chk a na = some r ∧ GejOK r ∧ JOn 7 r ∧ toPtJ 7 r = sval na • toPtJ 7 a := by
  rw [ng_null_eq]
  obtain ⟨r, e, hr, hon', hpt⟩ := ecmult_contract chk a na scalar_zero ha hon hna (by decide)
  exact ⟨r, e, hr, hon', by rw [hpt, show sval scalar_zero = 0 from rfl, zero_nsmul, add_zero]⟩

theorem multi_loop_spec (chk : Bool) (pts : List (Sc × Ge))
    (hp : ∀ x ∈ pts, sval x.1 < N ∧ GeOK x.2 ∧ GeOn 7 x.2) :
    ∀ k i (r : Gej), i + k = pts.length → GejOK r → JOn 7 r →
      ∃ r', multi_loop chk pts k i r = some r' ∧ GejOK r' ∧ JOn 7 r' ∧
        toPtJ 7 r' = toPtJ 7 r + ((pts.drop i).map (fun x => sval x.1 • toPt 7 x.2)).sum := by
  intro k
  induction k with
  | zero =>
    intro i r hi hr hon
    refine ⟨r, rfl, hr, hon, ?_⟩
    rw [List.drop_of_length_le (by omega)]
    simp
  | succ k ih =>
    intro i r hi hr hon
    have hil : i < pts.length := by omega
    simp only [multi_loop, hil, ite_true]
    rw [List.getElem?_eq_getElem hil, obind]
    obtain ⟨hs, hgk, hgo⟩ := hp pts[i] (List.getElem_mem hil)
    obtain ⟨pj, ep, hpj, -, -, -, -, hpon, hppt⟩ := gej_set_ge_spec chk 7 pts[i].2 hgk
    rw [ep, obind]
    obtain ⟨t, et, ht, hton, htpt⟩ := ecmult_ng_null_spec chk pj pts[i].1 hpj (hpon hgo) hs
    rw [et, obind]
    obtain ⟨r2, er, hr2, hr2on, hr2pt⟩ := gej_add_var_spec chk 7 seven_ne noY7 r t hr ht hon hton
    rw [er, obind]
    obtain ⟨r', e', h1, h2, h3⟩ := ih (i + 1) r2 (by omega) hr2 hr2on
    refine ⟨r', e', h1, h2, ?_⟩
    rw [h3, hr2pt, htpt, hppt, List.drop_eq_getElem_cons hil, List.map_cons, List.sum_cons, add_assoc]

theorem multi_simple_spec (chk : Bool) (inp : Option Sc) (hinp : ∀ g, inp = some g → sval g < N)
    (pts : List (Sc × Ge)) (hp : ∀ x ∈ pts, sval x.1 < N ∧ GeOK x.2 ∧ GeOn 7 x.2) :
    ∃ r, ecmult_multi_simple_var chk inp pts = some r ∧ GejOK r ∧ JOn 7 r ∧
      toPtJ 7 r = (match inp with | some g => sval g | none => 0) • G + (pts.map (fun x => sval x.1 • toPt 7 x.2)).sum := by
  obtain ⟨i0, ei, hi0, ii0, -, -, -⟩ := gej_set_infinity_spec chk
  have hon0 : JOn 7 i0 := fun h => absurd h (by rw [ii0]; decide)
  unfold ecmult_multi_simple_var
  rw [ei, obind, obind]
  have h1 : ∃ r, ecmult_opt chk i0 scalar_zero inp = some r ∧ GejOK r ∧ JOn 7 r ∧
      toPtJ 7 r = (match inp with | some g => sval g | none => 0) • G := by
    cases inp with
    | none =>
      obtain ⟨r, e, hr, hon, hpt⟩ := ecmult_ng_null_spec chk i0 scalar_zero hi0 hon0 (by decide)
      exact ⟨r, e, hr, hon, by rw [hpt, show sval scalar_zero = 0 from rfl, zero_nsmul, zero_nsmul]⟩
    | some g =>
      obtain ⟨r, e, hr, hon, hpt⟩ := ecmult_contract chk i0 scalar_zero g hi0 hon0 (by decide) (hinp g rfl)
      exact ⟨r, e, hr, hon, by rw [hpt, show sval scalar_zero = 0 from rfl, zero_nsmul, zero_add]⟩
  obtain ⟨r, e, hr, hon, hpt⟩ := h1
  rw [e, obind]
  obtain ⟨r', e', h1, h2, h3⟩ := multi_loop_spec chk pts hp pts.length 0 r (by omega) hr hon
  exact ⟨r', e', h1, h2, by rw [h3, hpt, List.drop_zero]⟩

end MagGen
