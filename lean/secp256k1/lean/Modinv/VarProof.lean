import Modinv.VarLoop
import Modinv.VarLimbs
import Modinv.Proof

namespace Modinv

open Divsteps

theorem vrel_init (f0 g0 : UInt64) (eta : Int64) (F G : Int) (hF : F % 2 = 1) (hf : (2 : Int) ^ 62 ∣ (f0.toNat : Int) - F)
    (hg : (2 : Int) ^ 62 ∣ (g0.toNat : Int) - G) :
    VRel f0 g0 eta.toInt F G 0 ⟨eta, f0, g0, 1, 0, 0, 1, 62⟩ (vinit eta.toInt F G) 0 0 := by
  refine ⟨by omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hf, ?_, hF, Int.le_refl 0, by decide, by omega, Or.inl rfl, ?_,
    fun z _ => by rw [Nat.zero_add]; rfl, ?_, ?_⟩
  · simp only [vinit]; omega
  · unfold R64; simp only [vinit]; decide
  · unfold R64; simp only [vinit]; decide
  · unfold R64; simp only [vinit]; decide
  · unfold R64; simp only [vinit]; decide
  · simp only [vinit]; simpa using hg
  · simp
  · rw [show UInt64.ofNat (2 ^ 0) = 1 from rfl]; grind
  · rw [show UInt64.ofNat (2 ^ 0) = 1 from rfl]; grind

theorem absSum_bound {u v : Int} (h : AbsSum u v (2 ^ 62)) : u.natAbs + v.natAbs ≤ 2 ^ 62 := by
  obtain ⟨a, b, c, d⟩ := h
  omega

theorem det_ok (t : Trans) (hd : t.u.toInt * t.r.toInt - t.v.toInt * t.q.toInt = 2 ^ 62)
    (b1 : t.u.toInt.natAbs + t.v.toInt.natAbs ≤ 2 ^ 62) (b2 : t.q.toInt.natAbs + t.r.toInt.natAbs ≤ 2 ^ 62) :
    det_check_pow2 true t 62 = some true := by
  have p1 : (t.u.toInt * t.r.toInt).natAbs ≤ 2 ^ 124 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (show t.u.toInt.natAbs ≤ 2 ^ 62 by omega)
      (show t.r.toInt.natAbs ≤ 2 ^ 62 by omega)) (by decide)
  have p2 : (t.v.toInt * t.q.toInt).natAbs ≤ 2 ^ 124 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (show t.v.toInt.natAbs ≤ 2 ^ 62 by omega)
      (show t.q.toInt.natAbs ≤ 2 ^ 62 by omega)) (by decide)
  have q2 : -2 ^ 124 ≤ t.v.toInt * t.q.toInt ∧ t.v.toInt * t.q.toInt ≤ 2 ^ 124 := by omega
  have hA : t.u.toInt * t.r.toInt = t.v.toInt * t.q.toInt + 2 ^ 62 := by omega
  unfold det_check_pow2 i128_det
  simp only [bind_assoc]
  rw [hA]
  generalize t.v.toInt * t.q.toInt = B at *
  have hv : (if 0 ≤ B then decide (INT128_MIN + B ≤ B + 2 ^ 62) else decide (B + 2 ^ 62 ≤ INT128_MAX + B)) = true := by
    split <;> (apply decide_eq_true; simp only [INT128_MIN, INT128_MAX]; omega)
  rw [vcheck_bind _ hv, i128_bind _ (by omega), vcheck_bind _ (by decide)]
  rw [show B + 2 ^ 62 - B = 2 ^ 62 by omega]
  rfl

theorem divsteps_62_var_spec (chk : Bool) (eta : Int64) (f0 g0 : UInt64) (F G : Int)
    (he : -684 ≤ eta.toInt ∧ eta.toInt ≤ 684) (hF : F % 2 = 1)
    (hf : (2 : Int) ^ 62 ∣ (f0.toNat : Int) - F) (hg : (2 : Int) ^ 62 ∣ (g0.toNat : Int) - G) :
    ∃ eta' t, divsteps_62_var chk eta f0 g0 = some (eta', t) ∧
      (vstate eta.toInt F G 62).d = -2 * eta'.toInt ∧
      t.u.toInt = (vstate eta.toInt F G 62).u ∧ t.v.toInt = (vstate eta.toInt F G 62).v ∧
      t.q.toInt = (vstate eta.toInt F G 62).q ∧ t.r.toInt = (vstate eta.toInt F G 62).r ∧
      t.u.toInt * F + t.v.toInt * G = 2 ^ 62 * (vstate eta.toInt F G 62).f ∧
      t.q.toInt * F + t.r.toInt * G = 2 ^ 62 * (vstate eta.toInt F G 62).g ∧
      t.u.toInt.natAbs + t.v.toInt.natAbs ≤ 2 ^ 62 ∧ t.q.toInt.natAbs + t.r.toInt.natAbs ≤ 2 ^ 62 ∧
      (vstate eta.toInt F G 62).f % 2 = 1 := by
  obtain ⟨s, hs, hd, hu, hv, hq, hr⟩ := vloop_spec chk f0 g0 eta.toInt F G he 63 0 _ _ 0 0
    (vrel_init f0 g0 eta F G hF hf hg) (by simp)
  have hS := vsinv eta.toInt F G hF 62
  obtain ⟨fo, h1, h2, h3, huv, hqr⟩ := hS
  have b1 := absSum_bound huv
  have b2 := absSum_bound hqr
  generalize vstate eta.toInt F G 62 = T at *
  have tu := r64_toInt64 hu (by omega) (by omega)
  have tv := r64_toInt64 hv (by omega) (by omega)
  have tq := r64_toInt64 hq (by omega) (by omega)
  have tr := r64_toInt64 hr (by omega) (by omega)
  have hdt : (⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩ : Trans).u.toInt *
      (⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩ : Trans).r.toInt -
      (⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩ : Trans).v.toInt *
      (⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩ : Trans).q.toInt = 2 ^ 62 := by
    show s.u.toInt64.toInt * s.r.toInt64.toInt - s.v.toInt64.toInt * s.q.toInt64.toInt = _
    rw [tu, tv, tq, tr]; exact h3
  have c1 : s.u.toInt64.toInt.natAbs + s.v.toInt64.toInt.natAbs ≤ 2 ^ 62 := by rw [tu, tv]; exact b1
  have c2 : s.q.toInt64.toInt.natAbs + s.r.toInt64.toInt.natAbs ≤ 2 ^ 62 := by rw [tq, tr]; exact b2
  have c3 : s.u.toInt64.toInt * F + s.v.toInt64.toInt * G = 2 ^ 62 * T.f := by rw [tu, tv, h1]
  have c4 : s.q.toInt64.toInt * F + s.r.toInt64.toInt * G = 2 ^ 62 * T.g := by rw [tq, tr, h2]
  unfold divsteps_62_var
  rw [hs, obind_some']
  try simp only []
  cases chk
  · exact ⟨_, _, rfl, hd, tu, tv, tq, tr, c3, c4, c1, c2, fo⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), det_ok _ hdt c1 c2, obind_some', vcheck_bind _ rfl]
    exact ⟨_, _, rfl, hd, tu, tv, tq, tr, c3, c4, c1, c2, fo⟩

def TV (mi : ModInfo) (x : S62) (n : Nat) : Sp := vstate (-1) (val mi.modulus) (val x) n

structure VInv (mi : ModInfo) (x : S62) (j : Nat) (s : VDState) : Prop where
  eta : (TV mi x (62 * j)).d = -2 * s.eta.toInt
  fv : valL s.len s.f = (TV mi x (62 * j)).f
  gv : valL s.len s.g = (TV mi x (62 * j)).g
  len : 1 ≤ s.len ∧ s.len ≤ 5
  fl : LimbsC s.len s.f
  gl : LimbsC s.len s.g
  fb : -BL s.len ≤ valL s.len s.f ∧ valL s.len s.f ≤ BL s.len
  gb : -BL s.len ≤ valL s.len s.g ∧ valL s.len s.g ≤ BL s.len
  dl : Limbs s.d
  dlo : Low s.d
  el : Limbs s.e
  elo : Low s.e
  dr : -2 * val mi.modulus < val s.d ∧ val s.d < val mi.modulus
  er : -2 * val mi.modulus < val s.e ∧ val s.e < val mi.modulus
  dc : (val s.d * val x - valL s.len s.f) % val mi.modulus = 0
  ec : (val s.e * val x - valL s.len s.g) % val mi.modulus = 0
  dz : val x = 0 → val s.d = 0

theorem bl_pos (len : Int) : 0 < BL len := by unfold BL; exact Int.pow_pos (by decide)

theorem absum_bl {u v F G B : Int} (huv : u.natAbs + v.natAbs ≤ 2 ^ 62) (hB : 0 < B) (hF : -B ≤ F ∧ F ≤ B)
    (hG : -B ≤ G ∧ G ≤ B) : -(2 ^ 62 * B) ≤ u * F + v * G ∧ u * F + v * G ≤ 2 ^ 62 * B := by
  have := absum u v F G B.toNat huv (by omega) (by omega)
  rw [show ((B.toNat : Nat) : Int) = B by omega] at this
  exact this

theorem vcheck_true {chk b : Bool} (h : b = true) : vcheck chk b = some () := by
  subst h; cases chk <;> rfl

theorem opure_bind {α β : Type} (a : α) (f : α → Option β) : (pure a >>= f) = f a := rfl

theorem fgchecks_ok (chk : Bool) (mi : ModInfo) (len : Int) (f g : S62)
    (h1 : -val mi.modulus < valL len f ∧ valL len f ≤ val mi.modulus)
    (h2 : -val mi.modulus < valL len g ∧ valL len g < val mi.modulus) : fgchecks chk mi len f g = some () := by
  unfold fgchecks
  rw [vcheck_bind _ (decide_eq_true (by omega)), vcheck_bind _ (decide_eq_true (by omega)),
    vcheck_bind _ (decide_eq_true (by omega))]
  exact vcheck_true (decide_eq_true (by omega))

set_option maxHeartbeats 4000000 in
theorem vstep_spec (chk : Bool) (mi : ModInfo) (x : S62) (hmi : MI mi) (hx0 : 0 ≤ val x)
    (hx1 : val x < val mi.modulus) (j : Nat) (hj : j ≤ 11) (s : VDState) (hs : VInv mi x j s)
    (hcont : (TV mi x (62 * (j + 1))).g ≠ 0 → s.cnt + 1 < 12) :
    ∃ r, vstep chk mi s = some r ∧
      (match r with
       | .inr s' => VInv mi x (j + 1) s' ∧ NormL s'.len s'.f ∧ (TV mi x (62 * (j + 1))).g = 0
       | .inl s' => VInv mi x (j + 1) s' ∧ s'.cnt = s.cnt + 1 ∧ (TV mi x (62 * (j + 1))).g ≠ 0) := by
  have hM := M_odd hmi
  have hMpos := hmi.pos
  have hMlt := hmi.lt
  obtain ⟨hfo, hfr, hgr, -⟩ := hinv_allV (val mi.modulus) (val x) hM hx0 hx1 (62 * j)
  obtain ⟨hfo', hfr', hgr', -⟩ := hinv_allV (val mi.modulus) (val x) hM hx0 hx1 (62 * (j + 1))
  have hdb := vd_bound (-1) (val mi.modulus) (val x) (62 * j)
  have hb : -684 ≤ s.eta.toInt ∧ s.eta.toInt ≤ 684 := by
    have h1 := hs.eta
    simp only [TV] at h1
    omega
  obtain ⟨heta, hfv, hgv, hlen, hfl, hgl, hfb, hgb, hdl, hdlo, hel, helo, hdr, her, hdc, hec, hdz⟩ := hs
  rcases s with ⟨eta, d, e, f, g, len, cnt⟩
  simp only at *
  simp only [TV] at *
  generalize hT : vstate (-1) (val mi.modulus) (val x) (62 * j) = T at *
  generalize hT' : vstate (-1) (val mi.modulus) (val x) (62 * (j + 1)) = T' at *
  obtain ⟨eta', t, hdiv, hd', tu, tv, tq, tr, m1, m2, huv, hqr, -⟩ :=
    divsteps_62_var_spec chk eta f.v0.toUInt64 g.v0.toUInt64 (valL len f) (valL len g) hb (by rw [hfv]; exact hfo)
      (toU64_cong hlen f) (toU64_cong hlen g)
  obtain ⟨bd, bf, bg⟩ := batch_stateV (val mi.modulus) (val x) j eta.toInt (valL len f) (valL len g)
    (by rw [hT]; omega) (by rw [hfv, hT]) (by rw [hgv, hT])
  rw [hT'] at bd bf bg
  generalize vstate eta.toInt (valL len f) (valL len g) 62 = V at *
  obtain ⟨d', e', hde, ⟨md, hmd, hmd1, hmd2⟩, ⟨me, hme, -, -⟩, hd1, hd2, he1, he2, hdl', hel'⟩ :=
    update_de_62_spec chk d e t mi hmi hdl hdlo hel helo hdr.1 hdr.2 her.1 her.2 huv hqr
  obtain ⟨Rf, hRf⟩ := valL_v0 hlen f
  obtain ⟨Rg, hRg⟩ := valL_v0 hlen g
  have h0f : (t.u.toInt * f.v0.toInt + t.v.toInt * g.v0.toInt) % 2 ^ 62 = 0 := by
    have e1 : t.u.toInt * f.v0.toInt + t.v.toInt * g.v0.toInt =
        2 ^ 62 * (V.f - t.u.toInt * Rf - t.v.toInt * Rg) := by rw [hRf, hRg] at m1; grind
    rw [e1]; exact Int.mul_emod_right _ _
  have h0g : (t.q.toInt * f.v0.toInt + t.r.toInt * g.v0.toInt) % 2 ^ 62 = 0 := by
    have e1 : t.q.toInt * f.v0.toInt + t.r.toInt * g.v0.toInt =
        2 ^ 62 * (V.g - t.q.toInt * Rf - t.r.toInt * Rg) := by rw [hRf, hRg] at m2; grind
    rw [e1]; exact Int.mul_emod_right _ _
  obtain ⟨f', g', hfg, vf', vg', hnf, hng⟩ := update_fg_62_var_spec chk len hlen f g t hfl hgl huv hqr h0f h0g
  have vf : valL len f' = T'.f := by rw [← bf]; omega
  have vg : valL len g' = T'.g := by rw [← bg]; omega
  have hBp := bl_pos len
  have bF := absum_bl huv hBp hfb hgb
  have bG := absum_bl hqr hBp hfb hgb
  have hfb' : -BL len ≤ valL len f' ∧ valL len f' ≤ BL len := by omega
  have hgb' : -BL len ≤ valL len g' ∧ valL len g' ≤ BL len := by omega
  have hdc' : (val d' * val x - valL len f') % val mi.modulus = 0 :=
    cong_step _ _ _ _ _ _ _ _ _ _ _ hM hdc hec hmd (by omega)
  have hec' : (val e' * val x - valL len g') % val mi.modulus = 0 :=
    cong_step _ _ _ _ _ _ _ _ _ _ _ hM hdc hec hme (by omega)
  have hdz' : val x = 0 → val d' = 0 := by
    intro hx
    have hD := hdz hx
    obtain ⟨z1, z2⟩ := vstate_zero (val mi.modulus) (62 * j)
    obtain ⟨z3, z4⟩ := vstate_zero (val mi.modulus) (62 * (j + 1))
    have z1' : T.g = 0 := by rw [← hT, hx]; exact z1
    have z2' : T.f = val mi.modulus := by rw [← hT, hx]; exact z2
    have z4' : T'.f = val mi.modulus := by rw [← hT', hx]; exact z4
    have h3 := m1
    rw [hfv, hgv, bf, z1', z2', z4', Int.mul_zero, Int.add_zero] at h3
    have hu : t.u.toInt = 2 ^ 62 := Int.eq_of_mul_eq_mul_right (show val mi.modulus ≠ 0 by omega) h3
    have hv : t.v.toInt = 0 := by omega
    have h4 : 2 ^ 62 * val d' = val mi.modulus * md := by rw [hmd, hD, hv]; simp
    simp only [hD, hv, Int.lt_irrefl, ite_false, ite_self] at hmd1 hmd2
    have hdv : (2 : Int) ^ 62 ∣ md := pow_cancel hM 62 md ⟨val d', by omega⟩
    have : md = 0 := by omega
    rw [this, Int.mul_zero] at h4
    omega
  unfold vstep
  rw [hdiv, obind_some']
  try simp only []
  rw [hde, obind_some']
  try simp only []
  rw [fgchecks_ok chk mi len f g (by omega) (by omega), obind_some', hfg, obind_some']
  try simp only []
  obtain ⟨b, hb', hbv⟩ := done_spec hlen g' hng
  rw [hb', obind_some']
  have common : ∀ len'' f'' g'' (c'' : Nat), 1 ≤ len'' ∧ len'' ≤ 5 → valL len'' f'' = T'.f → valL len'' g'' = T'.g →
      LimbsC len'' f'' → LimbsC len'' g'' →
      (-BL len'' ≤ valL len'' f'' ∧ valL len'' f'' ≤ BL len'') →
      (-BL len'' ≤ valL len'' g'' ∧ valL len'' g'' ≤ BL len'') →
      VInv mi x (j + 1) ⟨eta', d', e', f'', g'', len'', c''⟩ := by
    intro len'' f'' g'' c'' hl hvf hvg hlf hlg hbf hbg
    refine ⟨?_, ?_, ?_, hl, hlf, hlg, hbf, hbg, limb4_all d' hdl' (by omega), hdl', limb4_all e' hel' (by omega),
      hel', ⟨hd1, hd2⟩, ⟨he1, he2⟩, ?_, ?_, hdz'⟩ <;> simp only [TV, hT']
    · omega
    · exact hvf
    · exact hvg
    · rw [hvf, ← vf]; exact hdc'
    · rw [hvg, ← vg]; exact hec'
  by_cases hg0 : T'.g = 0
  · have hbt : b = true := hbv.mpr (by rw [vg, hg0])
    subst hbt
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    refine ⟨_, rfl, common len f' g' _ hlen vf vg (limbsC_of_norm hlen f' hnf hfb') (limbsC_of_norm hlen g' hng hgb')
      hfb' hgb', hnf, by first | exact hg0 | (simp only [TV, hT']; exact hg0)⟩
  · have hbf : b = false := by
      cases b
      · rfl
      · exact absurd (hbv.mp rfl) (by rw [vg]; exact hg0)
    subst hbf
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    have hc := hcont (by first | exact hg0 | (simp only [TV, hT']; exact hg0))
    obtain ⟨fn, hfn, -, -⟩ := top_spec hlen f' hnf
    obtain ⟨gn, hgn, -, -⟩ := top_spec hlen g' hng
    rw [hfn, obind_some', hgn, obind_some']
    try simp only []
    by_cases hcond : (Int64.ofInt (len - 2) >>> 63 ||| (fn ^^^ (fn >>> 63)) ||| (gn ^^^ (gn >>> 63)) == 0) = true
    · obtain ⟨hl2, hfn', hgn'⟩ := (cond_spec hlen fn gn).mp hcond
      obtain ⟨a, f'', ha, hsf, hvf'', hlf'', -, hbf''⟩ := shrink_spec ⟨hl2, hlen.2⟩ f' hnf fn hfn hfn'
      obtain ⟨b, g'', hb2, hsg, hvg'', hlg'', -, hbg''⟩ := shrink_spec ⟨hl2, hlen.2⟩ g' hng gn hgn hgn'
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ha, obind_some', hsf, obind_some', hb2, obind_some', hsg,
        obind_some', opure_bind]
      try simp only []
      rw [vcheck_bind _ (decide_eq_true (by omega)), fgchecks_ok chk mi (len - 1) f'' g'' (by omega) (by omega), obind_some']
      exact ⟨_, rfl, common (len - 1) f'' g'' _ (by omega) (by omega) (by omega) hlf'' hlg'' hbf'' hbg'', rfl,
        by first | exact hg0 | (simp only [TV, hT']; exact hg0)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), opure_bind]
      try simp only []
      rw [vcheck_bind _ (decide_eq_true (by omega)), fgchecks_ok chk mi len f' g' (by omega) (by omega), obind_some']
      exact ⟨_, rfl, common len f' g' _ hlen vf vg (limbsC_of_norm hlen f' hnf hfb') (limbsC_of_norm hlen g' hng hgb')
        hfb' hgb', rfl, by first | exact hg0 | (simp only [TV, hT']; exact hg0)⟩

theorem vrun_spec (chk : Bool) (mi : ModInfo) (x : S62) (hmi : MI mi) (hx0 : 0 ≤ val x)
    (hx1 : val x < val mi.modulus) (h744 : (TV mi x 744).g = 0) :
    ∀ fuel j s, VInv mi x j s → s.cnt = j → j ≤ 11 → 12 ≤ j + fuel →
      ∃ s' J, vrun chk mi fuel s = some s' ∧ VInv mi x J s' ∧ NormL s'.len s'.f ∧ (TV mi x (62 * J)).g = 0 := by
  intro fuel
  induction fuel with
  | zero => intro j s _ _ hj hf; omega
  | succ fuel ih =>
    intro j s hs hc hj hf
    obtain ⟨r, hr, hP⟩ := vstep_spec chk mi x hmi hx0 hx1 j hj s hs (fun hne => by
      rcases (by omega : j + 1 < 12 ∨ j = 11) with h | h
      · omega
      · subst h; exact absurd h744 hne)
    unfold vrun
    rw [hr, obind_some']
    cases r with
    | inr s' => exact ⟨s', j + 1, rfl, hP⟩
    | inl s' =>
      obtain ⟨hV, hc', hne⟩ := hP
      have hj' : j + 1 ≤ 11 := by
        rcases (by omega : j + 1 ≤ 11 ∨ j = 11) with h | h
        · exact h
        · subst h; exact absurd h744 hne
      exact ih (j + 1) s' hV (by omega) hj' (by omega)

theorem vinv_init (mi : ModInfo) (x : S62) (hmi : MI mi) (hx : Limbs x) (hx0 : 0 ≤ val x)
    (hx1 : val x < val mi.modulus) : VInv mi x 0 ⟨-1, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, mi.modulus, x, 5, 0⟩ := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  have hm1 : (-1 : Int64).toInt = -1 := by decide
  have hM := hmi.pos
  have hMl := hmi.lt
  obtain ⟨cM, vM⟩ := limbsC_of_limbs mi.modulus hmi.lim
  obtain ⟨cx, vx⟩ := limbsC_of_limbs x hx
  refine ⟨?_, ?_, ?_, (by show 1 ≤ (5 : Int) ∧ (5 : Int) ≤ 5; decide), cM, cx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [TV, vstate, iter, vinit, vM, vx, val_mk, Limbs, Low, L62, N62, Int64.toInt_zero, h1, hm1, BL,
      Int.reduceToNat, Nat.reduceMul] <;> (try omega) <;> (try decide)
  all_goals first | exact Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩ | simp | (intro h; omega)

theorem modinv64_var_spec (chk : Bool) (fuel : Nat) (hfuel : 12 ≤ fuel) (x : S62) (mi : ModInfo) (hmi : MI mi)
    (hx : Limbs x) (hx0 : 0 ≤ val x) (hx1 : val x < val mi.modulus)
    (hconv : (vstate (-1) (val mi.modulus) (val x) 724).g = 0) (hgcd : Int.gcd (val x) (val mi.modulus) = 1) :
    ∃ r, modinv64_var chk fuel x mi = some r ∧ (val r * val x) % val mi.modulus = 1 ∧
      0 ≤ val r ∧ val r < val mi.modulus ∧ Low r ∧ N62 r.v4 := by
  have hM := M_odd hmi
  have hMpos := hmi.pos
  have h744 : (TV mi x 744).g = 0 := g_stays _ _ _ 724 hconv 20
  obtain ⟨s, J, hrun, hV, hn, hg⟩ := vrun_spec chk mi x hmi hx0 hx1 h744 fuel 0 _ (vinv_init mi x hmi hx hx0 hx1)
    rfl (by omega) (by omega)
  have hF := final_fV (val mi.modulus) (val x) (62 * J) hM hx0 hx1 hg hgcd
  have fv := hV.fv
  have gv := hV.gv
  simp only [TV] at fv gv hg
  rw [← fv] at hF
  rw [hg] at gv
  obtain ⟨a, ha, hsa, -⟩ := top_spec hV.len s.f hn
  unfold modinv64_var
  try simp only []
  rw [hrun, obind_some', vcheck_bind _ (by simp [gv]), vcheck_bind _ (by rcases hF with h | h <;> simp [h]), ha,
    obind_some']
  obtain ⟨r, hr, hv, hlow, h4⟩ := normalize_62_spec chk s.d a mi hmi hV.dl hV.dlo hV.dr.1 hV.dr.2
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hV.dc
  refine ⟨r, hr, ?_, ?_, ?_, hlow, h4⟩
  · rw [hv, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rcases hF with h | h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
        show val s.d * val x = 1 + val mi.modulus * k by omega, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Int.neg_mul, show -(val s.d * val x) = 1 + val mi.modulus * (-k) by
        rw [Int.mul_neg]; omega, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
  · rw [hv]; exact Int.emod_nonneg _ (by omega)
  · rw [hv]; exact Int.emod_lt_of_pos _ (by omega)

theorem modinv64_var_zero (chk : Bool) (fuel : Nat) (hfuel : 1 ≤ fuel) (x : S62) (mi : ModInfo) (hmi : MI mi)
    (hx : Limbs x) (hx0 : val x = 0) : modinv64_var chk fuel x mi = some ⟨0, 0, 0, 0, 0⟩ := by
  have hMpos := hmi.pos
  obtain ⟨z1, z2⟩ := vstate_zero (val mi.modulus) 62
  have z1' : (TV mi x (62 * (0 + 1))).g = 0 := by simp only [TV]; rw [hx0]; exact z1
  have z2' : (TV mi x (62 * (0 + 1))).f = val mi.modulus := by simp only [TV]; rw [hx0]; exact z2
  obtain ⟨r, hr, hP⟩ := vstep_spec chk mi x hmi (by omega) (by omega) 0 (by omega) _ (vinv_init mi x hmi hx (by omega)
    (by omega)) (fun h => absurd z1' h)
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by omega⟩
  cases r with
  | inl s' => exact absurd z1' hP.2.2
  | inr s =>
    obtain ⟨hV, hn, -⟩ := hP
    have fv := hV.fv
    have gv := hV.gv
    rw [z1'] at gv
    rw [z2'] at fv
    have dv := hV.dz hx0
    obtain ⟨a, ha, -, -⟩ := top_spec hV.len s.f hn
    unfold modinv64_var
    try simp only []
    unfold vrun
    rw [hr, obind_some']
    simp only []
    rw [opure_bind, vcheck_bind _ (by simp [gv]), vcheck_bind _ (by simp [fv, dv, hx0]), ha, obind_some']
    obtain ⟨r, hr, hv, hlow, h4⟩ := normalize_62_spec chk s.d a mi hmi hV.dl hV.dlo hV.dr.1 hV.dr.2
    rw [hr]
    rw [dv] at hv
    simp only [Int.neg_zero, ite_self, Int.zero_emod] at hv
    rcases r with ⟨r0, r1, r2, r3, r4⟩
    simp only [Low, N62, val] at hv hlow h4
    have e0 : r0 = 0 := Int64.toInt_inj.mp (by rw [Int64.toInt_zero]; omega)
    have e1 : r1 = 0 := Int64.toInt_inj.mp (by rw [Int64.toInt_zero]; omega)
    have e2 : r2 = 0 := Int64.toInt_inj.mp (by rw [Int64.toInt_zero]; omega)
    have e3 : r3 = 0 := Int64.toInt_inj.mp (by rw [Int64.toInt_zero]; omega)
    have e4 : r4 = 0 := Int64.toInt_inj.mp (by rw [Int64.toInt_zero]; omega)
    rw [e0, e1, e2, e3, e4]

end Modinv
