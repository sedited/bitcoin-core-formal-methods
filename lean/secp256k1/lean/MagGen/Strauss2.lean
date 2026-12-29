import MagGen.Strauss1

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult Wnaf

theorem sum_range_succ' {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range (n + 1)).map f).sum = ((List.range n).map f).sum + f n := by
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

theorem sum_congr_lt {M : Type} [AddCommMonoid M] (f g : ℕ → M) (n : ℕ) (h : ∀ i, i < n → f i = g i) :
    ((List.range n).map f).sum = ((List.range n).map g).sum := by
  congr 1
  apply List.map_congr_left
  intro i hi
  exact h i (List.mem_range.mp hi)

theorem ps_append (l : List PointState) (p : PointState) (t : ℕ) (h : t < l.length) :
    (l ++ [p]).getD t ps0 = l.getD t ps0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem ps_last (l : List PointState) (p : PointState) : (l ++ [p]).getD l.length ps0 = p := by
  simp [List.getD_eq_getElem?_getD]

theorem pt_append (l : List (Pt 7)) (p : Pt 7) (t : ℕ) (h : t < l.length) : (l ++ [p]).getD t 0 = l.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem pt_last (l : List (Pt 7)) (p : Pt 7) : (l ++ [p]).getD l.length 0 = p := by
  simp [List.getD_eq_getElem?_getD]

theorem prep_skip_ok (chk : Bool) (ai : Gej) (ni : Sc) (hai : GejOK ai) (hn : sval ni < N) :
    prep_skip chk ai ni = some (decide (sval ni = 0) || (ai.infinity != 0)) := by
  unfold prep_skip
  rw [is_zero_ok chk ni hn, obind]
  by_cases h : sval ni = 0
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, Bool.false_or]
    rw [gej_is_infinity_spec chk ai hai, obind]
    rfl

theorem prep_wnaf_ok (chk : Bool) (ni : Sc) (hn : sval ni < N) :
    ∃ w1 b1 wl bl, prep_wnaf chk ni = some (w1, b1, wl, bl) ∧ DigOK 5 w1 b1 ∧ DigOK 5 wl bl ∧
      (wsum w1 129 + wsum wl 129 * LAM) % N = sval ni := by
  obtain ⟨r1, r2, w1, b1, wl, bl, eS, e1, e2, D1, Dl, hsum⟩ := a_wnafs chk (fun _ => 0) (fun _ => 0) ni hn
  refine ⟨w1, b1, wl, bl, ?_, D1, Dl, hsum⟩
  obtain ⟨-, q1, -⟩ := D1
  obtain ⟨-, ql, -⟩ := Dl
  unfold prep_wnaf
  rw [eS, obind]
  dsimp only
  rw [show ((WINDOW_A : ℕ) : ℤ) = 5 from rfl, e1, obind]
  dsimp only
  rw [e2, obind, vbind _ (by simpa using q1), vbind _ (by simpa using ql)]
  rfl

theorem ptJ_congr {k a a' b b' c c' : F} (h1 : a = a') (h2 : b = b') (h3 : c = c') : ptJ k a b c = ptJ k a' b' c' := by
  rw [h1, h2, h3]

theorem prepinv_add (a : List Gej) (na : List Sc) (np : ℕ) (st : PrepSt) (As : List (Pt 7))
    (hI : PrepInv a na np st As) (ai : Gej) (hag : a[np]?.getD gejDefault = ai) (ni : Sc)
    (hni : na.getD np scalar_zero = ni) (A : Pt 7) (hA : toPtJ 7 ai = A) (hA0 : A ≠ 0)
    (w1 : ℕ → ℤ) (b1 : ℤ) (wl : ℕ → ℤ) (bl : ℤ) (D1 : DigOK 5 w1 b1) (Dl : DigOK 5 wl bl)
    (hsum : (wsum w1 129 + wsum wl 129 * LAM) % N = sval ni) (pre : List Ge) (aux' : List Fe) (z : Fe)
    (lp : pre.length = 8) (la' : aux'.length = 8)
    (hok : ∀ j, j < 8 → GeOK (pre.getD j default) ∧ (pre.getD j default).infinity = 0)
    (hauxok : ∀ k, k < 8 → Valid (aux'.getD k default) ∧ (aux'.getD k default).magnitude ≤ 8)
    (vz : Valid z) (mz : z.magnitude ≤ 1) (hz0 : toF z ≠ 0)
    (hpt : ∀ j, j < 8 → ptJ 7 (toF (pre.getD j default).x * zp aux' 8 j ^ 2) (toF (pre.getD j default).y * zp aux' 8 j ^ 3)
      (toF z) = (2 * j + 1) • A)
    (hprod : st.no ≠ 0 → toF z = toF st.Z * prodAll aux' 8) (hP : prodAll aux' 8 ≠ 0) :
    PrepInv a na (np + 1) ⟨st.no + 1, z, max_bits (max_bits st.bits b1) bl, st.ps ++ [⟨w1, wl, b1, bl⟩],
      st.pre ++ pre, st.aux ++ aux'⟩ (As ++ [A]) := by
  obtain ⟨p1, q1, dd1, zz1⟩ := D1
  obtain ⟨pl, ql, ddl, zzl⟩ := Dl
  obtain ⟨m1, m2, m3⟩ := max_bits_ge st.bits b1
  obtain ⟨n1, n2, n3⟩ := max_bits_ge (max_bits st.bits b1) bl
  have lpre := hI.lp
  have laux := hI.la
  have hb0 : 0 ≤ max_bits (max_bits st.bits b1) bl := by have := hI.b0; omega
  have hb1 : max_bits (max_bits st.bits b1) bl ≤ 129 := by have := hI.b1; omega
  constructor
  · simp [lpre, lp]; ring
  · simp [laux, la']; ring
  · simp [hI.lps]
  · simp [hI.lA]
  · exact vz
  · exact mz
  · exact hz0
  · intro k hk
    dsimp only at hk ⊢
    by_cases hk0 : k < 8 * st.no
    · rw [getD_append_lt _ _ _ (by omega)]; exact hI.ok k hk0
    · rw [getD_append_ge _ _ _ (by omega), lpre]; exact hok _ (by omega)
  · intro k hk
    dsimp only at hk ⊢
    by_cases hk0 : k < 8 * st.no
    · rw [getD_append_lt _ _ _ (by omega)]; exact hI.zok k hk0
    · rw [getD_append_ge _ _ _ (by omega), laux]; exact hauxok _ (by omega)
  · intro t j ht hj
    dsimp only at ht ⊢
    have e8 : 8 * (st.no + 1) = st.aux.length + 8 := by rw [laux]; ring
    by_cases htn : t < st.no
    · have hk : 8 * t + j < st.aux.length := by rw [laux]; omega
      have hno : st.no ≠ 0 := by omega
      rw [getD_append_lt _ _ _ (by omega), e8, zp_append_lo _ _ _ _ hk, pt_append _ _ _ (by rw [hI.lA]; exact htn),
        ← hI.pt t j htn hj, hprod hno, ← laux,
        ← ptJ_scale 7 _ _ (toF st.Z) (prodAll aux' 8) hP]
      apply ptJ_congr <;> ring
    · have htn' : t = st.no := by omega
      subst htn'
      have hjj : 8 * st.no + j = st.aux.length + j := by rw [laux]
      rw [getD_append_ge _ _ _ (by omega), lpre, show 8 * st.no + j - 8 * st.no = j by omega, e8, hjj,
        zp_append_hi _ _ _ _ hj, show st.no = As.length from hI.lA.symm, pt_last]
      exact hpt j hj
  · intro t ht
    dsimp only at ht ⊢
    by_cases htn : t < st.no
    · rw [ps_append _ _ _ (by rw [hI.lps]; exact htn)]
      obtain ⟨d1, d2, d3, d4⟩ := hI.dig t htn
      exact ⟨d1, d2, by omega, by omega⟩
    · have htn' : t = st.no := by omega
      subst htn'
      rw [show st.no = st.ps.length from hI.lps.symm, ps_last]
      exact ⟨⟨p1, q1, dd1, zz1⟩, ⟨pl, ql, ddl, zzl⟩, by show b1 ≤ _; omega, by show bl ≤ _; omega⟩
  · intro t ht
    dsimp only at ht ⊢
    by_cases htn : t < st.no
    · rw [pt_append _ _ _ (by rw [hI.lA]; exact htn)]; exact hI.ane t htn
    · have htn' : t = st.no := by omega
      subst htn'
      rw [show st.no = As.length from hI.lA.symm, pt_last]
      exact hA0
  · exact hb0
  · exact hb1
  · dsimp only
    rw [sum_range_succ', hI.sum, sum_range_succ', hag, hni]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply sum_congr_lt
      intro t ht
      rw [ps_append _ _ _ (by rw [hI.lps]; exact ht), pt_append _ _ _ (by rw [hI.lA]; exact ht)]
    · rw [show st.no = st.ps.length from hI.lps.symm, ps_last, show st.ps.length = As.length by rw [hI.lps, hI.lA],
        pt_last, ← hA]
      exact (a_part _ w1 wl ni hsum).symm

theorem prep_point_spec (chk : Bool) (a : List Gej) (na : List Sc) (np : ℕ) (st : PrepSt) (As : List (Pt 7))
    (hI : PrepInv a na np st As) (hnp : np < a.length) (hai : GejOK a[np]) (hon : JOn 7 a[np])
    (hn : sval (na.getD np scalar_zero) < N) :
    ∃ st' As', prep_point chk st a[np] (na.getD np scalar_zero) = some st' ∧ PrepInv a na (np + 1) st' As' := by
  set ai := a[np] with hai_def
  set ni := na.getD np scalar_zero with hni
  have hag : a[np]?.getD gejDefault = ai := by simp [hai_def, List.getElem?_eq_getElem hnp]
  unfold prep_point
  rw [prep_skip_ok chk ai ni hai hn, obind]
  by_cases hskip : sval ni = 0 ∨ ai.infinity ≠ 0
  · have hb : (decide (sval ni = 0) || (ai.infinity != 0)) = true := by
      rcases hskip with h | h <;> simp [h]
    rw [hb, ite_eq_left rfl]
    refine ⟨st, As, rfl, ?_⟩
    refine ⟨hI.lp, hI.la, hI.lps, hI.lA, hI.zv, hI.zm, hI.z0, hI.ok, hI.zok, hI.pt, hI.dig, hI.ane, hI.b0, hI.b1, ?_⟩
    rw [sum_range_succ', hI.sum, hag]
    rcases hskip with h | h
    · rw [h, zero_nsmul, add_zero]
    · rw [toPtJ_inf h, nsmul_zero, add_zero]
  have h0 : sval ni ≠ 0 := fun e => hskip (Or.inl e)
  have hi : ai.infinity = 0 := by by_contra e; exact hskip (Or.inr e)
  have hb : (decide (sval ni = 0) || (ai.infinity != 0)) = false := by simp [h0, hi]
  rw [hb, ite_eq_right Bool.false_ne_true]
  obtain ⟨w1, b1, wl, bl, ew, ⟨p1, q1, dd1, zz1⟩, ⟨pl, ql, ddl, zzl⟩, hsum⟩ := prep_wnaf_ok chk ni hn
  obtain ⟨m1, m2, m3⟩ := max_bits_ge st.bits b1
  obtain ⟨n1, n2, n3⟩ := max_bits_ge (max_bits st.bits b1) bl
  obtain ⟨tmp, etmp, htmp, ttmp, honT, ptT, zT⟩ : ∃ tmp, prep_tmp chk st ai = some tmp ∧ GejOK tmp ∧
      tmp.infinity = 0 ∧ JOn 7 tmp ∧ toPtJ 7 tmp = toPtJ 7 ai ∧
      toF tmp.z = toF ai.z * (if st.no = 0 then 1 else toF st.Z) := by
    unfold prep_tmp
    by_cases hno : st.no = 0
    · rw [ite_eq_right (by simp [hno])]
      exact ⟨ai, rfl, hai, hi, hon, rfl, by simp [hno]⟩
    · rw [ite_eq_left (by simp [hno])]
      obtain ⟨o, eo, ho, oi, oon, opt, -, -, oz⟩ := gej_rescale_spec chk 7 ai st.Z hai hI.zv
        (by have := hI.zm; omega) hI.z0 hon
      exact ⟨o, eo, ho, by rw [oi, hi], oon, opt, by rw [oz, ite_eq_right hno]⟩
  obtain ⟨pre, zr, z, eo, lp, lz, vz, mz, hz0, hok, hzr, hpt, hzrel⟩ := odd_table_spec2 chk tmp htmp honT ttmp
  obtain ⟨aux', eaux, la', hauxok, hzs, hprod⟩ : ∃ aux', prep_aux chk st ai zr = some aux' ∧ aux'.length = 8 ∧
      (∀ k, k < 8 → Valid (aux'.getD k default) ∧ (aux'.getD k default).magnitude ≤ 8) ∧
      (∀ j, j < 8 → zp aux' 8 j = zp zr 8 j) ∧
      toF z = (if st.no = 0 then toF ai.z else toF st.Z) * prodAll aux' 8 := by
    unfold prep_aux
    by_cases hno : st.no = 0
    · rw [ite_eq_right (by simp [hno])]
      refine ⟨zr, rfl, lz, hzr, fun j _ => rfl, ?_⟩
      rw [hzrel, zT, prodAll_eq _ _ (by omega), ite_eq_left hno, ite_eq_left hno]; ring
    · rw [ite_eq_left (by simp [hno])]
      obtain ⟨vz0, mz0⟩ := hzr 0 (by omega)
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, lget_getD zr 0 (by omega), obind]
      obtain ⟨x, ex, vx, mx, -, fx⟩ := fe_mul_F chk _ ai.z vz0 hai.z (by omega) (by have := hai.mz; omega)
      rw [ex, obind, lset_get zr 0 x (by omega)]
      refine ⟨zr.set 0 x, rfl, by simp [lz], fun k hk => ?_, fun j hj => zp_set0 zr 8 j x hj, ?_⟩
      · by_cases h0k : k = 0
        · subst h0k; rw [getD_set_self _ _ _ (by omega)]; exact ⟨vx, by omega⟩
        · rw [getD_set_other _ _ _ _ h0k]; exact hzr k hk
      · rw [hzrel, zT, prodAll_eq _ _ (by omega), getD_set_self _ _ _ (by omega), zp_set0 zr 8 0 x (by omega), fx]
        simp only [hno, ite_false]
        ring
  refine ⟨⟨st.no + 1, z, max_bits (max_bits st.bits b1) bl, st.ps ++ [⟨w1, wl, b1, bl⟩], st.pre ++ pre, st.aux ++ aux'⟩,
    As ++ [toPtJ 7 ai], ?_, ?_⟩
  · unfold prep_add
    rw [ew, obind]
    dsimp only
    rw [etmp, obind, show TABLE_SIZE WINDOW_A = 8 from rfl, eo, obind]
    dsimp only
    rw [eaux, obind]
    rfl
  · have hP : prodAll aux' 8 ≠ 0 := by
      intro e; apply hz0; rw [hprod, e, mul_zero]
    have hzs' : ∀ j, j < 8 → ptJ 7 (toF (pre.getD j default).x * zp aux' 8 j ^ 2) (toF (pre.getD j default).y *
        zp aux' 8 j ^ 3) (toF z) = (2 * j + 1) • toPtJ 7 ai := by
      intro j hj; rw [hzs j hj, hpt j hj, ptT]
    exact prepinv_add a na np st As hI ai hag ni rfl (toPtJ 7 ai) rfl (toPtJ_ne_zero hon hi) w1 b1 wl bl
      ⟨p1, q1, dd1, zz1⟩ ⟨pl, ql, ddl, zzl⟩ hsum pre aux' z lp la' hok hauxok vz (by omega) hz0 hzs'
      (fun hno => by rw [hprod, ite_eq_right hno]) hP

end MagGen
