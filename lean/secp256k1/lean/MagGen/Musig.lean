import MagGen.GenBlind
import MagGen.AllGejVar
import MagGen.Multi

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

theorem inf0_of_ne {r : Gej} (hr : GejOK r) {P : Pt 7} (hp : toPtJ 7 r = P) (hne : P ≠ 0) : r.infinity = 0 := by
  rcases hr.inf with e | e
  · exact e
  · exact absurd (by rw [← hp, toPtJ_inf (by rw [e]; decide)]) hne

theorem smul_G_ne (k : Sc) (hk : sval k < N) (h0 : sval k ≠ 0) : sval k • G ≠ 0 :=
  nsmul_ne_zero G Group.G_ne _ (Nat.pos_of_ne_zero h0) (by rw [show n = N by decide]; exact hk)

theorem musig_nonce_pts_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (h : GenInv ctx) (k0 k1 : Sc) (hk0 : sval k0 < N)
    (hk1 : sval k1 < N) (hz0 : sval k0 ≠ 0) (hz1 : sval k1 ≠ 0) :
    ∃ r, musig_nonce_pts chk prec_gen ctx k0 k1 = some r ∧ r.length = 2 ∧
      GeOK (r.getD 0 default) ∧ (r.getD 0 default).infinity = 0 ∧ GeOn 7 (r.getD 0 default) ∧
      toPt 7 (r.getD 0 default) = sval k0 • G ∧
      GeOK (r.getD 1 default) ∧ (r.getD 1 default).infinity = 0 ∧ GeOn 7 (r.getD 1 default) ∧
      toPt 7 (r.getD 1 default) = sval k1 • G := by
  obtain ⟨p0, e0, hp0, hon0, hpt0⟩ := ecmult_gen_gej_spec chk ctx h k0 hk0
  obtain ⟨p1, e1, hp1, hon1, hpt1⟩ := ecmult_gen_gej_spec chk ctx h k1 hk1
  have i0 := inf0_of_ne hp0 hpt0 (smul_G_ne k0 hk0 hz0)
  have i1 := inf0_of_ne hp1 hpt1 (smul_G_ne k1 hk1 hz1)
  obtain ⟨r, er, hl, hr⟩ := ge_set_all_gej_spec chk h0 7 [p0, p1]
    (fun t ht => by match t, ht with | 0, _ => exact hp0 | 1, _ => exact hp1)
    (fun t ht => by match t, ht with | 0, _ => exact i0 | 1, _ => exact i1)
    (fun t ht => by match t, ht with | 0, _ => exact hon0 | 1, _ => exact hon1)
  unfold musig_nonce_pts
  rw [is_zero_ok chk k0 hk0, obind, vbind _ (by simp [hz0]), is_zero_ok chk k1 hk1, obind, vbind _ (by simp [hz1]),
    e0, obind, e1, obind, er]
  obtain ⟨g0, o0, f0, q0⟩ := hr 0 (by simp)
  obtain ⟨g1, o1, f1, q1⟩ := hr 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at f0 q0 f1 q1
  exact ⟨r, rfl, by simpa using hl, g0, by rw [f0, i0], o0, by rw [q0, hpt0], g1, by rw [f1, i1], o1, by rw [q1, hpt1]⟩

theorem musig_nonce_pts_zero (ctx : GenCtx) (k0 k1 : Sc) (hk0 : sval k0 < N) (hz0 : sval k0 = 0) :
    musig_nonce_pts true prec_gen ctx k0 k1 = none := by
  unfold musig_nonce_pts
  rw [is_zero_ok true k0 hk0, obind]
  simp [hz0, vcheck]

theorem sum_loop_spec (chk : Bool) (nonces : List (Ge × Ge))
    (hn : ∀ x ∈ nonces, GeOK x.1 ∧ GeOn 7 x.1 ∧ GeOK x.2 ∧ GeOn 7 x.2) :
    ∀ k i (s0 s1 : Gej), i + k = nonces.length → GejOK s0 → JOn 7 s0 → GejOK s1 → JOn 7 s1 →
      ∃ t0 t1, sum_loop chk nonces k i (s0, s1) = some (t0, t1) ∧ GejOK t0 ∧ JOn 7 t0 ∧ GejOK t1 ∧ JOn 7 t1 ∧
        toPtJ 7 t0 = toPtJ 7 s0 + ((nonces.drop i).map (fun x => toPt 7 x.1)).sum ∧
        toPtJ 7 t1 = toPtJ 7 s1 + ((nonces.drop i).map (fun x => toPt 7 x.2)).sum := by
  intro k
  induction k with
  | zero =>
    intro i s0 s1 hi h0 o0 h1 o1
    refine ⟨s0, s1, rfl, h0, o0, h1, o1, ?_, ?_⟩ <;> rw [List.drop_of_length_le (by omega)] <;> simp
  | succ k ih =>
    intro i s0 s1 hi h0 o0 h1 o1
    have hil : i < nonces.length := by omega
    simp only [sum_loop, hil, ite_true]
    rw [List.getElem?_eq_getElem hil, obind]
    obtain ⟨g0, n0, g1, n1⟩ := hn nonces[i] (List.getElem_mem hil)
    have hr0 : s0.infinity ≠ 0 → (none : Option Fe) = none := fun _ => rfl
    obtain ⟨u0, z0, eu0, hu0, uon0, upt0, -, -⟩ := gej_add_ge_var_spec chk 7 seven_ne noY7 s0 nonces[i].1 h0 g0 o0 n0
      none hr0
    obtain ⟨u1, z1, eu1, hu1, uon1, upt1, -, -⟩ := gej_add_ge_var_spec chk 7 seven_ne noY7 s1 nonces[i].2 h1 g1 o1 n1
      none (fun _ => rfl)
    rw [eu0, obind, eu1, obind]
    obtain ⟨t0, t1, e, a0, b0, a1, b1, c0, c1⟩ := ih (i + 1) u0 u1 (by omega) hu0 uon0 hu1 uon1
    refine ⟨t0, t1, e, a0, b0, a1, b1, ?_, ?_⟩
    · rw [c0, upt0, List.drop_eq_getElem_cons hil, List.map_cons, List.sum_cons, add_assoc]
    · rw [c1, upt1, List.drop_eq_getElem_cons hil, List.map_cons, List.sum_cons, add_assoc]

theorem musig_nonce_agg_spec (chk : Bool) (h0 : H0) (fuel : ℕ) (hfuel : 12 ≤ fuel) (nonces : List (Ge × Ge))
    (hn : ∀ x ∈ nonces, GeOK x.1 ∧ GeOn 7 x.1 ∧ GeOK x.2 ∧ GeOn 7 x.2) :
    ∃ s0 s1 r, musig_nonce_agg_pts chk fuel nonces = some r ∧ AllOK 7 [s0, s1] r ∧
      toPtJ 7 s0 = (nonces.map (fun x => toPt 7 x.1)).sum ∧ toPtJ 7 s1 = (nonces.map (fun x => toPt 7 x.2)).sum := by
  obtain ⟨i0, ei, hi0, ii0, -, -, -⟩ := gej_set_infinity_spec chk
  have hon0 : JOn 7 i0 := fun h => absurd h (by rw [ii0]; decide)
  obtain ⟨t0, t1, es, a0, b0, a1, b1, c0, c1⟩ := sum_loop_spec chk nonces hn nonces.length 0 i0 i0 (by omega) hi0 hon0
    hi0 hon0
  obtain ⟨r, er, hr⟩ := ge_set_all_gej_var_spec chk h0 fuel hfuel 7 [t0, t1]
    (fun t ht => by match t, ht with | 0, _ => exact a0 | 1, _ => exact a1)
    (fun t ht => by match t, ht with | 0, _ => exact b0 | 1, _ => exact b1)
  unfold musig_nonce_agg_pts
  rw [ei, obind, obind, es, obind]
  refine ⟨t0, t1, r, er, hr, ?_, ?_⟩
  · rw [c0, toPtJ_inf (by rw [ii0]; decide), zero_add, List.drop_zero]
  · rw [c1, toPtJ_inf (by rw [ii0]; decide), zero_add, List.drop_zero]

theorem musig_effective_nonce_spec (chk : Bool) (n0 n1 : Ge) (b : Sc) (g0 : GeOK n0) (o0 : GeOn 7 n0) (g1 : GeOK n1)
    (o1 : GeOn 7 n1) (hb : sval b < N) :
    ∃ r, musig_effective_nonce chk n0 n1 b = some r ∧ GejOK r ∧ JOn 7 r ∧ toPtJ 7 r = toPt 7 n0 + sval b • toPt 7 n1 := by
  obtain ⟨t, et, ht, -, -, -, -, ton, tpt⟩ := gej_set_ge_spec chk 7 n1 g1
  obtain ⟨o, eo, ho, oon, opt⟩ := ecmult_ng_null_spec chk t b ht (ton o1) hb
  obtain ⟨u, z, eu, hu, uon, upt, -, -⟩ := gej_add_ge_var_spec chk 7 seven_ne noY7 o n0 ho g0 oon o0 none (fun _ => rfl)
  unfold musig_effective_nonce
  rw [et, obind, eo, obind, eu, obind]
  exact ⟨u, rfl, hu, uon, by rw [upt, opt, tpt, add_comm]⟩

end MagGen
