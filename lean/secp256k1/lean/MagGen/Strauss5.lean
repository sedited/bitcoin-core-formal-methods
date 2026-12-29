import MagGen.Strauss4

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult Wnaf

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ t ∈ Finset.Ico 0 n, f t
  | 0 => by simp
  | n + 1 => by rw [sum_range_succ', list_sum_range f n, ← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
      Finset.sum_range_succ]

theorem sum_idx {M : Type} [AddCommMonoid M] {α : Type} (g : α → M) (d : α) :
    ∀ l : List α, ((List.range l.length).map (fun i => g (l[i]?.getD d))).sum = (l.map g).sum
  | [] => by simp
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.sum_cons, List.map_cons, List.sum_cons]
    simp only [Function.comp_def, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    rw [sum_idx g d l]

theorem dig0 : DigOK 15 (fun _ => 0) 0 := ⟨le_rfl, by decide, fun i _ h => absurd rfl h, fun _ _ _ => rfl⟩

theorem strauss_wnaf_n_spec (chk : Bool) (a : List Gej) (na : List Sc) (hl : na.length = a.length)
    (hok : ∀ t (h : t < a.length), GejOK a[t]) (hon : ∀ t (h : t < a.length), JOn 7 a[t])
    (hn : ∀ t, t < a.length → sval (na.getD t scalar_zero) < N) (ng : Option Sc) (hng : ∀ g, ng = some g → sval g < N) :
    ∃ r, strauss_wnaf_n chk a na ng = some r ∧ GejOK r ∧ JOn 7 r ∧
      toPtJ 7 r = ((List.range a.length).map (fun i => sval (na.getD i scalar_zero) • toPtJ 7 (a[i]?.getD gejDefault))).sum +
        (match ng with | some g => sval g | none => 0) • G := by
  obtain ⟨z1, ez1, vz1, -, mz1, fz1, -⟩ := fe_set_int_F chk 1 (by decide) (by decide)
  have fz1' : toF z1 = 1 := by rw [fz1]; simp
  obtain ⟨st, As, ep, hI⟩ := prep_loop_spec chk a na hl hok hon hn a.length 0 _ [] (by omega)
    (prep_init a na z1 vz1 (by rw [mz1]; decide) (by rw [fz1']; exact one_ne_zero))
  obtain ⟨pre, aux, eg, eb, lpre, laux, htab⟩ := tabs_spec chk a na st As hI
  have etabs : tabs_n chk st = some { st with pre := pre, aux := aux } := by
    unfold tabs_n tabs_pre; rw [eg, obind, eb, obind]; rfl
  have hZ : toF st.Z ≠ 0 := hI.z0
  obtain ⟨wg1, bg1, wg128, bg128, eG, Dg1, Dg128, hgsum⟩ : ∃ wg1 bg1 wg128 bg128,
      g_wnaf_n chk st.bits ng = some (wg1, bg1, wg128, bg128, max_bits (max_bits st.bits bg1) bg128) ∧ DigOK 15 wg1 bg1 ∧
      DigOK 15 wg128 bg128 ∧ wsum wg1 129 + 2 ^ 128 * wsum wg128 129 = (match ng with | some g => sval g | none => 0) := by
    cases ng with
    | none =>
      refine ⟨fun _ => 0, 0, fun _ => 0, 0, ?_, dig0, dig0, ?_⟩
      · have : max_bits (max_bits st.bits 0) 0 = st.bits := by
          have := hI.b0; simp only [max_bits]; split_ifs <;> omega
        rw [this]; rfl
      · have : ∀ k, wsum (fun _ => (0 : ℤ)) k = 0 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => simp [wsum, ih]
        simp [this]
    | some g =>
      obtain ⟨r1, r2, w1, b1, w2, b2, eS, e1, e2, D1, D2, hsum⟩ := g_wnafs chk (fun _ => 0) (fun _ => 0) g (hng g rfl)
      refine ⟨w1, b1, w2, b2, ?_, D1, D2, hsum⟩
      unfold g_wnaf_n
      dsimp only
      rw [eS, obind]
      dsimp only
      rw [show ((WINDOW_G : ℕ) : ℤ) = 15 from rfl, e1, obind]
      dsimp only
      rw [e2, obind]
      rfl
  set st' : PrepSt := { st with pre := pre, aux := aux } with hst'
  obtain ⟨m1, m2, m3⟩ := max_bits_ge st.bits bg1
  obtain ⟨n1, n2, n3⟩ := max_bits_ge (max_bits st.bits bg1) bg128
  set bb := max_bits (max_bits st.bits bg1) bg128 with hbb
  have hb0 := hI.b0
  have hb1 := hI.b1
  have bb0 : 0 ≤ bb := by omega
  have bb1 : bb ≤ 129 := by obtain ⟨-, q, -⟩ := Dg1; obtain ⟨-, q', -⟩ := Dg128; omega
  have H : Tabs st' As wg1 wg128 bg1 bg128 hZ :=
    ⟨hI.zv, by have := hI.zm; show st.Z.magnitude ≤ 8; omega, fun t ht => htab t ht,
      fun t ht => ⟨(hI.dig t ht).1, (hI.dig t ht).2.1⟩, Dg1, Dg128⟩
  obtain ⟨r0, er0, hr0, ri0, -⟩ := gej_set_infinity_spec chk
  obtain ⟨r', e', hr', hon', hpt'⟩ := loop_n_spec chk st' As wg1 wg128 bg1 bg128 hZ H bb.toNat (by omega) r0 0 hr0
    (fun h => absurd h (by rw [ri0]; decide)) (by rw [toPtJ_inf (by rw [ri0]; decide), map_zero])
  rw [nsmul_zero, zero_add] at hpt'
  obtain ⟨res, eres, hres, honres, hptres⟩ := final_spec chk r' st'.Z hr' hI.zv (by have := hI.zm; show st.Z.magnitude ≤ 8; omega)
    hZ hon' _ hpt'
  refine ⟨res, ?_, hres, honres, ?_⟩
  · unfold strauss_wnaf_n
    rw [ez1, obind, ep, obind, etabs, obind, show st'.bits = st.bits from rfl, eG, obind]
    dsimp only
    rw [er0, obind, e', obind]
    exact eres
  · rw [hptres, wsumsN, hI.sum, list_sum_range]
    have hk : (bb.toNat : ℤ) = bb := Int.toNat_of_nonneg bb0
    obtain ⟨-, -, -, z1g⟩ := Dg1
    obtain ⟨-, -, -, z2g⟩ := Dg128
    rw [wsum_to wg1 bb.toNat bg1 (by omega) (by omega) z1g, wsum_to wg128 bb.toNat bg128 (by omega) (by omega) z2g]
    have hT : tsum st' As (asum bb.toNat) 0 = ∑ t ∈ Finset.Ico 0 st.no, (wsum (st.ps.getD t ps0).wnaf_na_1 129 •
        As.getD t 0 + wsum (st.ps.getD t ps0).wnaf_na_lam 129 • (lambda • As.getD t 0)) := by
      unfold tsum asum
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Ico] at ht
      obtain ⟨⟨-, -, -, y1⟩, ⟨-, -, -, yl⟩, c1, cl⟩ := hI.dig t ht.2
      rw [wsum_to _ bb.toNat _ (by omega) (by rw [hk]; omega) y1,
        wsum_to _ bb.toNat _ (by omega) (by rw [hk]; omega) yl]
    rw [hT, add_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    rw [← natCast_zsmul G (2 ^ 128), smul_smul, ← add_zsmul, ← natCast_zsmul G]
    refine congrArg (fun x : ℤ => x • G) ?_
    cases ng with
    | none => simp only at hgsum ⊢; push_cast; linarith
    | some g => simp only at hgsum ⊢; push_cast; linarith

theorem strauss_batch_spec (chk : Bool) (inp : Option Sc) (hinp : ∀ g, inp = some g → sval g < N)
    (pts : List (Sc × Ge)) (hp : ∀ x ∈ pts, sval x.1 < N ∧ GeOK x.2 ∧ GeOn 7 x.2) :
    ∃ r, strauss_batch chk inp pts = some r ∧ GejOK r ∧ JOn 7 r ∧
      toPtJ 7 r = (match inp with | some g => sval g | none => 0) • G + (pts.map (fun x => sval x.1 • toPt 7 x.2)).sum := by
  obtain ⟨i0, ei, hi0, ii0, -, -, -⟩ := gej_set_infinity_spec chk
  unfold strauss_batch
  rw [ei, obind]
  by_cases hz : inp.isNone = true ∧ pts.length = 0
  · rw [ite_eq_left hz]
    obtain ⟨h1, h2⟩ := hz
    have : inp = none := Option.isNone_iff_eq_none.mp h1
    subst this
    rw [List.eq_nil_of_length_eq_zero h2]
    refine ⟨i0, rfl, hi0, fun h => absurd h (by rw [ii0]; decide), ?_⟩
    rw [toPtJ_inf (by rw [ii0]; decide)]
    simp
  rw [ite_eq_right hz]
  have hm : ∀ (l : List (Sc × Ge)), (∀ x ∈ l, sval x.1 < N ∧ GeOK x.2 ∧ GeOn 7 x.2) →
      ∃ ps, l.mapM (fun p => gej_set_ge chk p.2) = some ps ∧ ps.length = l.length ∧
        ∀ t (h : t < ps.length), GejOK ps[t] ∧ JOn 7 ps[t] ∧ toPtJ 7 ps[t] = toPt 7 (l[t]?.getD (scalar_zero, default)).2 := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, rfl, fun t h => absurd h (by simp)⟩
    | cons x l ih =>
      intro hl
      obtain ⟨-, gx, ox⟩ := hl x (by simp)
      obtain ⟨g, eg, hg, -, -, -, -, gon, gpt⟩ := gej_set_ge_spec chk 7 x.2 gx
      obtain ⟨ps, eps, lps, hps⟩ := ih (fun y hy => hl y (by simp [hy]))
      refine ⟨g :: ps, ?_, by simp [lps], fun t h => ?_⟩
      · rw [List.mapM_cons, eg, obind, eps, obind]; rfl
      · cases t with
        | zero => exact ⟨hg, gon ox, by simpa using gpt⟩
        | succ t =>
          simp only [List.getElem_cons_succ, List.getElem?_cons_succ]
          exact hps t (by simpa using h)
  obtain ⟨ps, eps, lps, hps⟩ := hm pts hp
  rw [eps, obind]
  obtain ⟨r, e, hr, hon, hpt⟩ := strauss_wnaf_n_spec chk ps (pts.map Prod.fst) (by simp [lps])
    (fun t h => (hps t h).1) (fun t h => (hps t h).2.1)
    (fun t ht => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show t < pts.length by omega)]
      exact (hp _ (List.getElem_mem _)).1) inp hinp
  refine ⟨r, e, hr, hon, ?_⟩
  rw [hpt, add_comm]
  congr 1
  rw [lps]
  clear e hpt
  have : ∀ i, i < pts.length → sval ((pts.map Prod.fst).getD i scalar_zero) • toPtJ 7 (ps[i]?.getD gejDefault) =
      sval (pts[i]?.getD (scalar_zero, default)).1 • toPt 7 (pts[i]?.getD (scalar_zero, default)).2 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem (show i < ps.length by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [(hps i (by omega)).2.2, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [sum_congr_lt _ _ _ this]
  exact sum_idx (fun p : Sc × Ge => sval p.1 • toPt 7 p.2) (scalar_zero, default) pts

end MagGen
