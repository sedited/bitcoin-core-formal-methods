import Modinv.Norm
import Modinv.Abs

namespace Modinv

open Divsteps

theorem M_odd {mi : ModInfo} (h : MI mi) : val mi.modulus % 2 = 1 := by
  have h1 := h.inv
  have h2 : (val mi.modulus * (mi.modulus_inv62.toNat : Int)) % 2 = 1 := by
    rw [← Int.emod_emod_of_dvd _ (by decide : (2 : Int) ∣ 2 ^ 62), h1]; decide
  rw [Int.mul_emod] at h2
  rcases (by omega : val mi.modulus % 2 = 0 ∨ val mi.modulus % 2 = 1) with h0 | h0
  · rw [h0, Int.zero_mul] at h2; exact absurd h2 (by decide)
  · exact h0

theorem half_cancel {M z : Int} (hM : M % 2 = 1) (h : M ∣ 2 * z) : M ∣ z := by
  obtain ⟨c, hc⟩ := h
  have hc2 : c % 2 = 0 := by
    have : (M * c) % 2 = 0 := by rw [← hc]; omega
    rw [Int.mul_emod, hM, Int.one_mul, Int.emod_emod_of_dvd _ (Int.dvd_refl 2)] at this
    exact this
  refine ⟨c / 2, ?_⟩
  have e : c = 2 * (c / 2) := by omega
  rw [e, Int.mul_left_comm] at hc
  omega

theorem odd_cancel {M : Int} (hM : M % 2 = 1) : ∀ k : Nat, ∀ y : Int, M ∣ 2 ^ k * y → M ∣ y := by
  intro k
  induction k with
  | zero => intro y h; simpa using h
  | succ k ih =>
    intro y h
    apply ih
    apply half_cancel hM
    rw [← Int.mul_assoc, ← Int.pow_succ']
    exact h

theorem pow_cancel {M : Int} (hM : M % 2 = 1) : ∀ k : Nat, ∀ y : Int, (2 : Int) ^ k ∣ M * y → (2 : Int) ^ k ∣ y := by
  intro k
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y h
    have hy : y % 2 = 0 := by
      have h2 : (2 : Int) ∣ M * y := Int.dvd_trans (pow_dvd_pow' (Nat.succ_le_succ (Nat.zero_le k))) h
      have : (M * y) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
      rw [Int.mul_emod, hM, Int.one_mul, Int.emod_emod_of_dvd _ (Int.dvd_refl 2)] at this
      exact this
    have e : y = 2 * (y / 2) := by omega
    rw [e] at h ⊢
    rw [Int.pow_succ', Int.mul_left_comm] at h
    have := ih (y / 2) (Int.dvd_of_mul_dvd_mul_left (by decide) h)
    rw [Int.pow_succ']
    exact Int.mul_dvd_mul_left 2 this

theorem limb4 (x : S62) (hl : Low x) (h : -2 ^ 300 < val x ∧ val x < 2 ^ 300) : L62 x.v4 := by
  simp only [Low, N62, L62, val] at *
  omega

theorem limb4_all (x : S62) (hl : Low x) (h : -2 ^ 300 < val x ∧ val x < 2 ^ 300) : Limbs x := by
  have h4 := limb4 x hl h
  simp only [Low, N62, Limbs, L62] at *
  omega

theorem low_sign (x : S62) (hl : Low x) : x.v4.toInt < 0 ↔ val x < 0 := by
  simp only [Low, N62, val] at *
  omega

structure Inv (mi : ModInfo) (x : S62) (j : Nat) (s : DState) : Prop where
  zeta : -2 * s.zeta.toInt - 1 = (hstate (val mi.modulus) (val x) (59 * j)).d
  fv : val s.f = (hstate (val mi.modulus) (val x) (59 * j)).f
  gv : val s.g = (hstate (val mi.modulus) (val x) (59 * j)).g
  fl : Limbs s.f
  gl : Limbs s.g
  dl : Limbs s.d
  dlo : Low s.d
  el : Limbs s.e
  elo : Low s.e
  dr : -2 * val mi.modulus < val s.d ∧ val s.d < val mi.modulus
  er : -2 * val mi.modulus < val s.e ∧ val s.e < val mi.modulus
  dc : (val s.d * val x - val s.f) % val mi.modulus = 0
  ec : (val s.e * val x - val s.g) % val mi.modulus = 0
  fgl : 0 < j → Low s.f ∧ Low s.g
  dz : val x = 0 → val s.d = 0

def init0 (x : S62) (mi : ModInfo) : DState := ⟨-1, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, mi.modulus, x⟩

theorem inv_init (x : S62) (mi : ModInfo) (hmi : MI mi) (hx : Limbs x) : Inv mi x 0 (init0 x mi) := by
  have h1 : (1 : Int64).toInt = 1 := by decide
  have hm1 : (-1 : Int64).toInt = -1 := by decide
  have hM := hmi.pos
  refine ⟨?_, ?_, ?_, hmi.lim, hx, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [init0, hstate, hinit, iter, val_mk, Limbs, Low, L62, N62, Int64.toInt_zero, h1, hm1] <;>
    (try omega) <;> (try decide)
  all_goals first | exact Int.emod_eq_zero_of_dvd ⟨-1, by omega⟩ | simp | (intro h; omega)

theorem some_bind' {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem cong_step (M X D E F G D' F' u v md : Int) (hM : M % 2 = 1)
    (hdc : (D * X - F) % M = 0) (hec : (E * X - G) % M = 0)
    (hd : 2 ^ 62 * D' = u * D + v * E + M * md) (hf : 2 ^ 62 * F' = u * F + v * G) :
    (D' * X - F') % M = 0 := by
  obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hdc
  obtain ⟨b, hb⟩ := Int.dvd_of_emod_eq_zero hec
  apply Int.emod_eq_zero_of_dvd
  apply odd_cancel hM 62
  refine ⟨u * a + v * b + md * X, ?_⟩
  have e : (2 : Int) ^ 62 * (D' * X - F') = (2 ^ 62 * D') * X - 2 ^ 62 * F' := by grind
  rw [e, hd, hf]
  grind

theorem vcheck_some {b : Bool} {β : Type} {k : Unit → Option β} {r : β} (h : (vcheck true b >>= k) = some r) :
    b = true ∧ k () = some r := by
  cases b
  · simp [vcheck] at h
  · exact ⟨rfl, h⟩

theorem dstep_eq (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) (h : chk = false ∨ checksAt f0 g0 i s) :
    dstep chk f0 g0 i s = some (step s) := by
  rcases h with h | ⟨c1, c2, c3, c4, c5⟩
  · subst h; rfl
  · unfold dstep
    rw [vcheck_bind _ (by simp [c1]), vcheck_bind _ (by simp [c2]), vcheck_bind _ (by simp [c3])]
    simp only
    rw [vcheck_bind _ (by simp [c4, c5])]
    rfl

theorem dstep_checks (f0 g0 : UInt64) (i : Nat) (s r : St) (h : dstep true f0 g0 i s = some r) :
    checksAt f0 g0 i s ∧ r = step s := by
  unfold dstep at h
  obtain ⟨c1, h⟩ := vcheck_some h
  obtain ⟨c2, h⟩ := vcheck_some h
  obtain ⟨c3, h⟩ := vcheck_some h
  obtain ⟨c4, h⟩ := vcheck_some h
  simp only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at c1 c2 c3 c4
  exact ⟨⟨c1, c2, c3, c4.1, c4.2⟩, (Option.some.inj h).symm⟩

theorem loop_59_eq (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) (h : chk = false ∨ loopChecks f0 g0 i s) :
    loop_59 chk f0 g0 i s = some (Divsteps.loop i s) := by
  rw [loop_59, Divsteps.loop]
  by_cases hi : i < 62
  · rw [ite_eq_left hi, ite_eq_left hi]
    have hc : chk = false ∨ checksAt f0 g0 i s ∧ loopChecks f0 g0 (i + 1) (step s) := by
      rcases h with h | h
      · exact Or.inl h
      · rw [loopChecks, ite_eq_left hi] at h; exact Or.inr h
    rw [dstep_eq chk f0 g0 i s (hc.imp id (·.1)), Option.bind_some]
    exact loop_59_eq chk f0 g0 (i + 1) (step s) (hc.imp id (·.2))
  · rw [ite_eq_right hi, ite_eq_right hi]
termination_by 62 - i

theorem loop_59_checks (f0 g0 : UInt64) (i : Nat) (s r : St) (h : loop_59 true f0 g0 i s = some r) :
    loopChecks f0 g0 i s := by
  rw [loop_59] at h
  rw [loopChecks]
  by_cases hi : i < 62
  · rw [ite_eq_left hi] at h ⊢
    obtain ⟨s', hs, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hc, rfl⟩ := dstep_checks f0 g0 i s s' hs
    exact ⟨hc, loop_59_checks f0 g0 (i + 1) (step s) r h⟩
  · rw [ite_eq_right hi]; trivial
termination_by 62 - i

theorem det65_iff (t : Trans) : det_check_pow2 true t 65 = some true ↔ detCheck t := by
  have hb (x : Int64) : x.toInt.natAbs ≤ 2 ^ 63 := by
    have h1 := Int64.le_toInt x
    have h2 := Int64.toInt_lt x
    omega
  have p1 : (t.u.toInt * t.r.toInt).natAbs ≤ 2 ^ 126 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (hb t.u) (hb t.r)) (by decide)
  have p2 : (t.v.toInt * t.q.toInt).natAbs ≤ 2 ^ 126 := by
    rw [Int.natAbs_mul]; exact Nat.le_trans (Nat.mul_le_mul (hb t.v) (hb t.q)) (by decide)
  unfold det_check_pow2 i128_det detCheck
  simp only [bind_assoc]
  generalize t.u.toInt * t.r.toInt = A at *
  generalize t.v.toInt * t.q.toInt = B at *
  by_cases hc : (if 0 ≤ B then -2 ^ 127 + B ≤ A else A ≤ 2 ^ 127 - 1 + B)
  · have hv : (if 0 ≤ B then decide (INT128_MIN + B ≤ A) else decide (A ≤ INT128_MAX + B)) = true := by
      simp only [INT128_MIN, INT128_MAX]; split <;> simp_all
    rw [vcheck_bind _ hv, i128_bind _ (by split at hc <;> omega), vcheck_bind _ (by decide)]
    simp only [pure, Option.some.injEq, beq_iff_eq]
    exact ⟨fun h => ⟨hc, by omega⟩, fun h => by omega⟩
  · have hv : (if 0 ≤ B then decide (INT128_MIN + B ≤ A) else decide (A ≤ INT128_MAX + B)) = false := by
      simp only [INT128_MIN, INT128_MAX]
      split <;> rename_i hB <;> simp only [hB, ite_true, ite_false] at hc <;> (apply decide_eq_false; omega)
    rw [hv]
    constructor
    · intro h; cases h
    · intro h; exact absurd h.1 hc

theorem divsteps_59_eq (chk : Bool) (zeta : Int64) (f0 g0 : UInt64)
    (h : chk = false ∨ loopChecks f0 g0 3 (init zeta f0 g0) ∧ detCheck (Divsteps.divsteps_59 zeta f0 g0).2) :
    divsteps_59 chk zeta f0 g0 = some (Divsteps.divsteps_59 zeta f0 g0) := by
  unfold divsteps_59
  rw [loop_59_eq chk f0 g0 3 _ (h.imp id (·.1)), some_bind']
  rcases h with h | ⟨-, hd⟩
  · subst h; rfl
  · cases chk
    · rfl
    · simp only [Divsteps.divsteps_59] at hd
      simp only [ite_true]
      rw [(det65_iff _).mpr hd]
      rfl

theorem divsteps_59_false (zeta : Int64) (f0 g0 : UInt64) :
    divsteps_59 false zeta f0 g0 = some (Divsteps.divsteps_59 zeta f0 g0) :=
  divsteps_59_eq false zeta f0 g0 (Or.inl rfl)

theorem divsteps_59_true (zeta : Int64) (f0 g0 : UInt64) :
    (divsteps_59 true zeta f0 g0).isSome ↔
      loopChecks f0 g0 3 (init zeta f0 g0) ∧ detCheck (Divsteps.divsteps_59 zeta f0 g0).2 := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    unfold divsteps_59 at hp
    obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.mp hp
    have hl := loop_59_checks f0 g0 3 _ s hs
    refine ⟨hl, ?_⟩
    rw [loop_59_eq true f0 g0 3 _ (Or.inr hl)] at hs
    cases Option.some.inj hs
    simp only [ite_true] at hp
    simp only [Divsteps.divsteps_59]
    apply (det65_iff _).mp
    obtain ⟨ok, hok, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨c, -⟩ := vcheck_some hp
    rw [hok, c]
  · intro h
    rw [divsteps_59_eq true zeta f0 g0 (Or.inr h)]
    rfl

theorem divsteps_59_true_iff (zeta : Int64) (f0 g0 : UInt64) :
    (divsteps_59 true zeta f0 g0).isSome ↔
      f0 % 2 = 1 ∧ ∀ j, j < 59 → -591 ≤ (iter step (j + 1) (init zeta f0 g0)).zeta ∧
        (iter step (j + 1) (init zeta f0 g0)).zeta ≤ 591 := by
  rw [divsteps_59_true, ← loopChecks_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, detCheck_of_loopChecks zeta f0 g0 h⟩⟩

theorem divsteps_59_ok (chk : Bool) (zeta : Int64) (f0 g0 : UInt64) (hz1 : -532 ≤ zeta.toInt) (hz2 : zeta.toInt ≤ 592)
    (hf : f0 % 2 = 1) : divsteps_59 chk zeta f0 g0 = some (Divsteps.divsteps_59 zeta f0 g0) :=
  divsteps_59_eq chk zeta f0 g0 (Or.inr (verify_checks zeta f0 g0 hz1 hz2 hf))

set_option maxHeartbeats 4000000 in
theorem batch_spec (chk : Bool) (mi : ModInfo) (x : S62) (hmi : MI mi) (hx0 : 0 ≤ val x)
    (hx1 : val x < val mi.modulus) (j : Nat) (hj : j < 10) (s : DState) (hs : Inv mi x j s) :
    ∃ s', batch chk mi s = some s' ∧ Inv mi x (j + 1) s' ∧
      loopChecks s.f.v0.toUInt64 s.g.v0.toUInt64 3 (init s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64) ∧
      detCheck (Divsteps.divsteps_59 s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64).2 := by
  have hM := M_odd hmi
  have hMpos := hmi.pos
  have hMlt := hmi.lt
  obtain ⟨hfo, hfr, hgr, -⟩ := hinv_all (val mi.modulus) (val x) hM hx0 hx1 (59 * j)
  obtain ⟨hfo', hfr', hgr', -⟩ := hinv_all (val mi.modulus) (val x) hM hx0 hx1 (59 * (j + 1))
  have hdb : -(2 * ((59 * j : Nat) : Int) + 1) ≤ (hstate (val mi.modulus) (val x) (59 * j)).d ∧
      (hstate (val mi.modulus) (val x) (59 * j)).d ≤ 2 * ((59 * j : Nat) : Int) + 1 :=
    d_bound (hinit (val mi.modulus) (val x)) (59 * j) (by simp [hinit]) (by simp [hinit])
  have hzr : -532 ≤ s.zeta.toInt ∧ s.zeta.toInt ≤ 531 := by have := hs.zeta; omega
  have hF : val s.f % 2 = 1 := by rw [hs.fv]; exact hfo
  have cf : (2 : Int) ^ 59 ∣ (s.f.v0.toUInt64.toNat : Int) - val s.f := by
    rw [toNat_toUInt64]; simp only [val]; omega
  have cg : (2 : Int) ^ 59 ∣ (s.g.v0.toUInt64.toNat : Int) - val s.g := by
    rw [toNat_toUInt64]; simp only [val]; omega
  have f0odd : s.f.v0.toUInt64 % 2 = 1 := by
    rw [umod2]
    have := toNat_toUInt64 s.f.v0
    simp only [val] at hF
    omega
  have chks := verify_checks s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64 hzr.1 (by omega) f0odd
  obtain ⟨hz, -, -, -, -⟩ := divsteps_59_eq_spec s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64 (val s.f) (val s.g)
    (by omega) (by omega) hF cf cg
  obtain ⟨m1, m2, -, mb1, mb2, -⟩ := divsteps_59_matrix s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64 (val s.f) (val s.g)
    (by omega) (by omega) hF cf cg
  obtain ⟨bd, bf, bg⟩ := batch_state (val mi.modulus) (val x) j s.zeta.toInt (val s.f) (val s.g)
    (by have := hs.zeta; omega) hs.fv hs.gv
  have hds := divsteps_59_eq chk s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64 (Or.inr chks)
  generalize hdt : Divsteps.divsteps_59 s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64 = p at hz m1 m2 mb1 mb2 chks hds ⊢
  obtain ⟨z', t⟩ := p
  simp only at hz m1 m2 mb1 mb2 chks hds ⊢
  obtain ⟨d', e', hde, ⟨md, hmd, hmd1, hmd2⟩, ⟨me, hme, -, -⟩, hd1, hd2, he1, he2, hdl', hel'⟩ :=
    update_de_62_spec chk s.d s.e t mi hmi hs.dl hs.dlo hs.el hs.elo hs.dr.1 hs.dr.2 hs.er.1 hs.er.2 mb1 mb2
  have ef := expand5_val t.u.toInt t.v.toInt s.f s.g
  have eg := expand5_val t.q.toInt t.r.toInt s.f s.g
  obtain ⟨f', g', hfg, hf', hg', hfl', hgl'⟩ := update_fg_62_spec chk s.f s.g t hs.fl hs.gl mb1 mb2
    (by omega) (by omega)
  have vf : val f' = (hstate (val mi.modulus) (val x) (59 * (j + 1))).f := by rw [← bf]; omega
  have vg : val g' = (hstate (val mi.modulus) (val x) (59 * (j + 1))).g := by rw [← bg]; omega
  refine ⟨⟨z', d', e', f', g'⟩, ?_, ?_, chks.1, chks.2⟩
  · unfold batch
    rw [hds, some_bind']
    simp only
    rw [hde, some_bind']
    simp only
    rw [vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [hs.fv]; omega),
      vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [hs.fv]; omega),
      vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [hs.gv]; omega),
      vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [hs.gv]; omega)]
    rw [hfg, some_bind']
    simp only
    rw [vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [vf]; omega),
      vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [vf]; omega),
      vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [vg]; omega),
      vcheck_bind _ (by simp only [decide_eq_true_eq]; rw [vg]; omega)]
    rfl
  refine ⟨?_, vf, vg, limb4_all f' hfl' (by rw [vf]; omega), limb4_all g' hgl' (by rw [vg]; omega),
    limb4_all d' hdl' (by omega), hdl', limb4_all e' hel' (by omega), hel', ⟨hd1, hd2⟩, ⟨he1, he2⟩, ?_, ?_,
    fun _ => ⟨hfl', hgl'⟩, ?_⟩
  · simp only; rw [← bd]; omega
  · exact cong_step _ _ _ _ _ _ _ _ _ _ _ hM hs.dc hs.ec hmd (by omega)
  · exact cong_step _ _ _ _ _ _ _ _ _ _ _ hM hs.dc hs.ec hme (by omega)
  · intro hx
    have hD := hs.dz hx
    have hG : val s.g = 0 := by rw [hs.gv, hx, (hstate_zero _ _).1]
    have hFv : val s.f = val mi.modulus := by rw [hs.fv, hx, (hstate_zero _ _).2]
    have hF' : val f' = val mi.modulus := by rw [vf, hx, (hstate_zero _ _).2]
    have e1 : (spec s.zeta.toInt (val s.f) (val s.g)).f = val mi.modulus := by rw [bf, ← vf, hF']
    have h3 := m1
    rw [e1, hG, hFv, Int.mul_zero, Int.add_zero] at h3
    have hu : t.u.toInt = 2 ^ 62 := by
      exact Int.eq_of_mul_eq_mul_right (show val mi.modulus ≠ 0 by omega) h3
    have hv : t.v.toInt = 0 := by omega
    have h4 : 2 ^ 62 * val d' = val mi.modulus * md := by rw [hmd, hD, hv]; simp
    simp only [hD, hv, Int.lt_irrefl, ite_false, ite_self] at hmd1 hmd2
    have hdv : (2 : Int) ^ 62 ∣ md := pow_cancel hM 62 md ⟨val d', by omega⟩
    have : md = 0 := by omega
    rw [this, Int.mul_zero] at h4
    show val d' = 0
    omega

def runR (chk : Bool) (mi : ModInfo) : Nat → DState → Option DState
  | 0, s => some s
  | n + 1, s => (batch chk mi s).bind (runR chk mi n)

def states (chk : Bool) (mi : ModInfo) (x : S62) : Nat → Option DState
  | 0 => some (init0 x mi)
  | n + 1 => (states chk mi x n).bind (batch chk mi)

theorem runR_succ (chk : Bool) (mi : ModInfo) : ∀ n s, runR chk mi (n + 1) s = (runR chk mi n s).bind (batch chk mi) := by
  intro n
  induction n with
  | zero =>
    intro s
    show (batch chk mi s).bind (fun x => some x) = batch chk mi s
    cases batch chk mi s <;> rfl
  | succ n ih =>
    intro s
    show (batch chk mi s).bind (runR chk mi (n + 1)) = ((batch chk mi s).bind (runR chk mi n)).bind (batch chk mi)
    rw [Option.bind_assoc]
    congr 1
    funext s'
    exact ih s'

theorem states_eq (chk : Bool) (mi : ModInfo) (x : S62) : ∀ n, states chk mi x n = runR chk mi n (init0 x mi) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [states, ih, runR_succ]

theorem loop_eq (chk : Bool) (mi : ModInfo) : ∀ k i s, i + k = 10 → loop chk mi i s = runR chk mi k s := by
  intro k
  induction k with
  | zero => intro i s h; rw [loop]; simp only [show ¬ i < 10 by omega, ite_false]; rfl
  | succ k ih =>
    intro i s h
    rw [loop]
    simp only [show i < 10 by omega, ite_true]
    rw [show loop chk mi (i + 1) = runR chk mi k from funext (fun s' => ih (i + 1) s' (by omega))]
    rfl

theorem loop_states (chk : Bool) (mi : ModInfo) (x : S62) : loop chk mi 0 (init0 x mi) = states chk mi x 10 := by
  rw [loop_eq chk mi 10 0 _ rfl, states_eq]

theorem states_spec (chk : Bool) (mi : ModInfo) (x : S62) (hmi : MI mi) (hx : Limbs x) (hx0 : 0 ≤ val x)
    (hx1 : val x < val mi.modulus) : ∀ j, j ≤ 10 → ∃ s, states chk mi x j = some s ∧ Inv mi x j s := by
  intro j
  induction j with
  | zero => intro _; exact ⟨_, rfl, inv_init x mi hmi hx⟩
  | succ j ih =>
    intro hj
    obtain ⟨s, hs, hI⟩ := ih (by omega)
    obtain ⟨s', hb, hI', -, -⟩ := batch_spec chk mi x hmi hx0 hx1 j (by omega) s hI
    refine ⟨s', ?_, hI'⟩
    rw [states, hs]
    exact hb

theorem modinv64_divsteps_checks (chk : Bool) (x : S62) (mi : ModInfo) (hmi : MI mi) (hx : Limbs x)
    (hx0 : 0 ≤ val x) (hx1 : val x < val mi.modulus) :
    ∀ j, j < 10 → ∃ s, states chk mi x j = some s ∧
      loopChecks s.f.v0.toUInt64 s.g.v0.toUInt64 3 (init s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64) ∧
      detCheck (Divsteps.divsteps_59 s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64).2 := by
  intro j hj
  obtain ⟨s, hs, hI⟩ := states_spec chk mi x hmi hx hx0 hx1 j (by omega)
  obtain ⟨-, -, -, h1, h2⟩ := batch_spec chk mi x hmi hx0 hx1 j hj s hI
  exact ⟨s, hs, h1, h2⟩

theorem modinv64_loop (chk : Bool) (x : S62) (mi : ModInfo) :
    modinv64 chk x mi = (do
      let s ← states chk mi x 10
      vcheck chk (decide (val s.g = 0))
      vcheck chk (decide (val s.f = -1) || decide (val s.f = 1) ||
        (decide (val x = 0) && decide (val s.d = 0) && decide (val s.f = val mi.modulus)))
      normalize_62 chk s.d s.f.v4 mi) := by
  rw [← loop_states]
  rfl

theorem modinv64_spec (chk : Bool) (x : S62) (mi : ModInfo) (hmi : MI mi) (hx : Limbs x)
    (hx0 : 0 ≤ val x) (hx1 : val x < val mi.modulus)
    (hconv : (hstate (val mi.modulus) (val x) 590).g = 0) (hgcd : Int.gcd (val x) (val mi.modulus) = 1) :
    ∃ r, modinv64 chk x mi = some r ∧ (val r * val x) % val mi.modulus = 1 ∧
      0 ≤ val r ∧ val r < val mi.modulus ∧ Low r ∧ N62 r.v4 := by
  have hM := M_odd hmi
  have hMpos := hmi.pos
  obtain ⟨s, hs, hI⟩ := states_spec chk mi x hmi hx hx0 hx1 10 (Nat.le_refl 10)
  have fv := hI.fv
  have gv := hI.gv
  rw [show 59 * 10 = 590 from rfl] at fv gv
  have hF := final_f (val mi.modulus) (val x) hM hx0 hx1 hconv hgcd
  rw [← fv] at hF
  rw [hconv] at gv
  rw [modinv64_loop, hs, some_bind', vcheck_bind _ (by simp [gv]),
    vcheck_bind _ (by rcases hF with h | h <;> simp [h])]
  obtain ⟨r, hr, hv, hlow, h4⟩ := normalize_62_spec chk s.d s.f.v4 mi hmi hI.dl hI.dlo hI.dr.1 hI.dr.2
  have hsign := low_sign s.f (hI.fgl (by decide)).1
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hI.dc
  refine ⟨r, hr, ?_, ?_, ?_, hlow, h4⟩
  · rw [hv, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rcases hF with h | h
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), show val s.d * val x = 1 + val mi.modulus * k by omega, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega)), Int.neg_mul, show -(val s.d * val x) = 1 + val mi.modulus * (-k) by
        rw [Int.mul_neg]; omega, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
  · rw [hv]; exact Int.emod_nonneg _ (by omega)
  · rw [hv]; exact Int.emod_lt_of_pos _ (by omega)

theorem modinv64_zero (chk : Bool) (x : S62) (mi : ModInfo) (hmi : MI mi) (hx : Limbs x) (hx0 : val x = 0) :
    modinv64 chk x mi = some ⟨0, 0, 0, 0, 0⟩ := by
  have hMpos := hmi.pos
  obtain ⟨s, hs, hI⟩ := states_spec chk mi x hmi hx (by omega) (by omega) 10 (Nat.le_refl 10)
  have fv := hI.fv
  have gv := hI.gv
  rw [hx0, (hstate_zero _ _).2] at fv
  rw [hx0, (hstate_zero _ _).1] at gv
  have dv := hI.dz hx0
  rw [modinv64_loop, hs, some_bind', vcheck_bind _ (by simp [gv]), vcheck_bind _ (by simp [fv, dv, hx0])]
  obtain ⟨r, hr, hv, hlow, h4⟩ := normalize_62_spec chk s.d s.f.v4 mi hmi hI.dl hI.dlo hI.dr.1 hI.dr.2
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
