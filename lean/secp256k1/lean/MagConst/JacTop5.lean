import MagConst.JacTop4

namespace MagConst

open Divsteps Modinv

theorem jstep_spec (chk : Bool) (mi : ModInfo) (hmi : MI mi) (x : S62) (hx0 : 0 < val x) (hx1 : val x < val mi.modulus)
    (j : Nat) (hj : j ≤ 24) (s : JSt) (hs : JInv (val mi.modulus) (val x) j s) :
    ∃ r, jstep chk mi s = some r ∧
      (match r with
       | .inl res => res = sgn (TS (val mi.modulus) (val x) (j + 1)).j ∧ (TS (val mi.modulus) (val x) (j + 1)).s.f = 1
       | .inr s' => JInv (val mi.modulus) (val x) (j + 1) s') := by
  have hM := M_odd hmi
  have hM3 := hmi.pos
  set M := val mi.modulus with hMdef
  set X := val x with hXdef
  have hI : PInv (62 * j) M X M (TS M X j) := pinv_all (-1) M X M false hM (by omega) le_rfl hx0 hx1 (62 * j)
  have hI' : PInv (62 * (j + 1)) M X M (TS M X (j + 1)) := pinv_all (-1) M X M false hM (by omega) le_rfl hx0 hx1 (62 * (j + 1))
  have hdb : (TS M X j).s.d % 2 = 0 ∧ -(2 * ((-1 : Int).natAbs : Int) + 2 * ((62 * j : Nat) : Int)) ≤ (TS M X j).s.d ∧ (TS M X j).s.d ≤ 2 * ((-1 : Int).natAbs : Int) + 2 * ((62 * j : Nat) : Int) := pd_bound (-1) M X false (62 * j)
  have he : -1600 ≤ s.eta.toInt ∧ s.eta.toInt ≤ 1600 := by
    have := hs.eta; omega
  have hf := f0_cong hs.len s.f hs.f1 hs.f0
  have hg := f0_cong hs.len s.g hs.g1 hs.g0
  rw [hs.fv] at hf
  rw [hs.gv] at hg
  obtain ⟨eta', t, jac', hpd, hd', tu, tv, tq, tr, hjac'⟩ := posdivsteps_spec chk s.eta _ _ s.jac _ _ M _ he hI.fodd hf
    hg hs.jac hI.fpos hI.fle hI.gpos hI.glt
  obtain ⟨bd, bf, bg, bj⟩ := batch_eq M X j s.eta hs.eta
  have hIV := pinv_all s.eta.toInt _ _ M (TS M X j).j hI.fodd hI.fpos hI.fle hI.gpos hI.glt 62
  have hmax := pstate_max s.eta.toInt _ _ (TS M X j).j hI.fodd hI.fpos hI.gpos 62
  generalize pstate s.eta.toInt (TS M X j).s.f (TS M X j).s.g (TS M X j).j 62 = V at *
  obtain ⟨-, vfg, vgg, -, vu0, vv0, vq0, vr0, vuv, vqr, -, -, -, -⟩ := hIV
  have huv : t.u.toInt.natAbs + t.v.toInt.natAbs ≤ 2 ^ 62 := by rw [tu, tv]; omega
  have hqr : t.q.toInt.natAbs + t.r.toInt.natAbs ≤ 2 ^ 62 := by rw [tq, tr]; omega
  obtain ⟨Rf, hRf⟩ := valL_v0 hs.len s.f
  obtain ⟨Rg, hRg⟩ := valL_v0 hs.len s.g
  have hfv := hs.fv
  have hgv := hs.gv
  have h0f : (t.u.toInt * s.f.v0.toInt + t.v.toInt * s.g.v0.toInt) % 2 ^ 62 = 0 := by
    have e1 : t.u.toInt * s.f.v0.toInt + t.v.toInt * s.g.v0.toInt =
        2 ^ 62 * (V.s.f - t.u.toInt * Rf - t.v.toInt * Rg) := by
      rw [tu, tv]; rw [hRf] at hfv; rw [hRg] at hgv; rw [← hfv, ← hgv] at vfg; linear_combination vfg
    rw [e1]; exact Int.mul_emod_right _ _
  have h0g : (t.q.toInt * s.f.v0.toInt + t.r.toInt * s.g.v0.toInt) % 2 ^ 62 = 0 := by
    have e1 : t.q.toInt * s.f.v0.toInt + t.r.toInt * s.g.v0.toInt =
        2 ^ 62 * (V.s.g - t.q.toInt * Rf - t.r.toInt * Rg) := by
      rw [tq, tr]; rw [hRf] at hfv; rw [hRg] at hgv; rw [← hfv, ← hgv] at vgg; linear_combination vgg
    rw [e1]; exact Int.mul_emod_right _ _
  obtain ⟨f', g', hfg, vf', vg', hnf, hng⟩ := update_fg_62_var_spec chk s.len hs.len s.f s.g t hs.fl hs.gl huv hqr
    h0f h0g
  have ef' : valL s.len f' = (TS M X (j + 1)).s.f := by
    rw [← bf]; rw [tu, tv, hs.fv, hs.gv] at vf'
    exact Int.eq_of_mul_eq_mul_left (by norm_num : (2 : Int) ^ 62 ≠ 0) (vf'.trans vfg)
  have eg' : valL s.len g' = (TS M X (j + 1)).s.g := by
    rw [← bg]; rw [tq, tr, hs.fv, hs.gv] at vg'
    exact Int.eq_of_mul_eq_mul_left (by norm_num : (2 : Int) ^ 62 ≠ 0) (vg'.trans vgg)
  have hfb := hs.fb
  have hgb := hs.gb
  rw [hs.fv] at hfb
  rw [hs.gv] at hgb
  obtain ⟨r, hr, hrv⟩ := jstep_back chk mi s.len hs.len eta' f' g' jac' hnf hng
    (by rw [ef']; exact ⟨hI'.fpos, hI'.fle⟩) (by rw [eg']; exact ⟨hI'.gpos, hI'.glt⟩)
  refine ⟨r, ?_, ?_⟩
  · unfold jstep
    rw [hpd, obind_some']
    dsimp only
    rw [jchecks_ok chk mi s.len s.f s.g (by rw [hs.fv]; exact ⟨hI.fpos, hI.fle⟩)
      (by rw [hs.gv]; exact ⟨hI.gpos, hI.glt⟩), obind_some', hfg, obind_some']
    exact hr
  · cases r with
    | inl res =>
      obtain ⟨hres, h1⟩ := hrv
      refine ⟨?_, by rw [← ef']; exact h1⟩
      rw [hres, hjac', bj]
      unfold sgn jb
      cases (TS M X (j + 1)).j <;> rfl
    | inr s' =>
      obtain ⟨len', rfl, hl1, hl5, hvf, hvg, hcase⟩ := hrv
      have hfr : s.len = 1 → f'.v1 = s.f.v1 ∧ g'.v1 = s.g.v1 := by
        intro h1
        rw [h1] at hfg
        exact update_fg_frame1 chk s.f s.g t f' g' hfg
      exact jinv_next M X j s.len len' hs.len eta' s.f f' s.g g' jac' (by rw [← bd]; exact hd') ef' eg' hI'.fpos
        hI'.gpos (by rw [← bf]; omega) (by rw [← bg]; omega) hnf hng hfr hs.f1 hs.g1 (by rw [← bj]; exact hjac')
        ⟨hl1, hl5⟩ hvf hvg hcase

end MagConst
