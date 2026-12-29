import MagConst.JacLoop2
import Modinv.VarProof

namespace MagConst

open Divsteps Modinv

theorem pinv_all (eta F G M : Int) (j0 : Bool) (hF : F % 2 = 1) (hFp : 0 < F) (hFM : F ≤ M) (hGp : 0 < G)
    (hGM : G < M) : ∀ k, PInv k F G M (pstate eta F G j0 k) := by
  intro k
  induction k with
  | zero =>
    simp only [pstate, iter, vinit]
    refine ⟨hF, ?_, ?_, Or.inl ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFp, hFM, hGp, hGM⟩ <;> simp
  | succ k ih => exact pinv_step ih

theorem prel_init (f0 g0 : UInt64) (eta : Int64) (F G : Int) (j0 : Bool) (jac : UInt32) (hF : F % 2 = 1)
    (hf : (2 : Int) ^ 64 ∣ (f0.toNat : Int) - F) (hg : (2 : Int) ^ 64 ∣ (g0.toNat : Int) - G)
    (hj : jac.toNat % 2 = jb j0) :
    PRel f0 g0 eta.toInt F G j0 0 ⟨eta, f0, g0, 1, 0, 0, 1, 62, jac⟩ (vinit eta.toInt F G) j0 0 0 := by
  refine ⟨by omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_, hf, ?_, hF, Int.le_refl 0, by decide, by omega, Or.inl rfl, ?_,
    fun z _ => by rw [Nat.zero_add]; rfl, hj, ?_, ?_⟩
  · simp only [vinit]; omega
  · unfold R64; simp only [vinit]; decide
  · unfold R64; simp only [vinit]; decide
  · unfold R64; simp only [vinit]; decide
  · unfold R64; simp only [vinit]; decide
  · simp only [vinit]; simpa using hg
  · simp
  · rw [show UInt64.ofNat (2 ^ 0) = 1 from rfl]; grind
  · rw [show UInt64.ofNat (2 ^ 0) = 1 from rfl]; grind

theorem det_abs_ok (t : Trans) (hd : t.u.toInt * t.r.toInt - t.v.toInt * t.q.toInt = 2 ^ 62 ∨
    t.u.toInt * t.r.toInt - t.v.toInt * t.q.toInt = -2 ^ 62)
    (b1 : 0 ≤ t.u.toInt ∧ t.u.toInt ≤ 2 ^ 62) (b2 : 0 ≤ t.v.toInt ∧ t.v.toInt ≤ 2 ^ 62)
    (b3 : 0 ≤ t.q.toInt ∧ t.q.toInt ≤ 2 ^ 62) (b4 : 0 ≤ t.r.toInt ∧ t.r.toInt ≤ 2 ^ 62) :
    det_check_pow2_abs true t 62 = some true := by
  have p1 : t.u.toInt * t.r.toInt ≤ 2 ^ 124 := by
    have := Int.mul_le_mul b1.2 b4.2 b4.1 (by norm_num); simpa using this
  have p1' : 0 ≤ t.u.toInt * t.r.toInt := Int.mul_nonneg b1.1 b4.1
  have p2 : t.v.toInt * t.q.toInt ≤ 2 ^ 124 := by
    have := Int.mul_le_mul b2.2 b3.2 b3.1 (by norm_num); simpa using this
  have p2' : 0 ≤ t.v.toInt * t.q.toInt := Int.mul_nonneg b2.1 b3.1
  unfold det_check_pow2_abs i128_det
  simp only [bind_assoc]
  rcases hd with e | e
  · have hA : t.u.toInt * t.r.toInt = t.v.toInt * t.q.toInt + 2 ^ 62 := by omega
    rw [hA]
    generalize t.v.toInt * t.q.toInt = B at *
    have hv : (if 0 ≤ B then decide (INT128_MIN + B ≤ B + 2 ^ 62) else decide (B + 2 ^ 62 ≤ INT128_MAX + B)) = true := by
      split <;> (apply decide_eq_true; simp only [INT128_MIN]; omega)
    rw [vcheck_bind _ hv, i128_bind _ (by omega), vcheck_bind _ (by decide)]
    rw [show B + 2 ^ 62 - B = 2 ^ 62 by omega]
    rfl
  · have hA : t.u.toInt * t.r.toInt = t.v.toInt * t.q.toInt - 2 ^ 62 := by omega
    rw [hA]
    generalize t.v.toInt * t.q.toInt = B at *
    have hv : (if 0 ≤ B then decide (INT128_MIN + B ≤ B - 2 ^ 62) else decide (B - 2 ^ 62 ≤ INT128_MAX + B)) = true := by
      split <;> (apply decide_eq_true; simp only [INT128_MIN]; omega)
    rw [vcheck_bind _ hv, i128_bind _ (by omega), vcheck_bind _ (by decide)]
    rw [show B - 2 ^ 62 - B = -2 ^ 62 by omega]
    simp only [show ((-2 ^ 62 : Int) == 2 ^ 62) = false from by decide, Bool.false_eq_true, ite_false]
    rw [vcheck_bind _ (by decide)]
    rfl

theorem posdivsteps_spec (chk : Bool) (eta : Int64) (f0 g0 : UInt64) (jac : UInt32) (F G M : Int) (j0 : Bool)
    (he : -1600 ≤ eta.toInt ∧ eta.toInt ≤ 1600) (hF : F % 2 = 1) (hf : (2 : Int) ^ 64 ∣ (f0.toNat : Int) - F)
    (hg : (2 : Int) ^ 64 ∣ (g0.toNat : Int) - G) (hj : jac.toNat % 2 = jb j0) (hFp : 0 < F) (hFM : F ≤ M)
    (hGp : 0 < G) (hGM : G < M) :
    ∃ eta' t jac', posdivsteps_62_var chk eta f0 g0 jac = some (eta', t, jac') ∧
      (pstate eta.toInt F G j0 62).s.d = -2 * eta'.toInt ∧
      t.u.toInt = (pstate eta.toInt F G j0 62).s.u ∧ t.v.toInt = (pstate eta.toInt F G j0 62).s.v ∧
      t.q.toInt = (pstate eta.toInt F G j0 62).s.q ∧ t.r.toInt = (pstate eta.toInt F G j0 62).s.r ∧
      jac'.toNat % 2 = jb (pstate eta.toInt F G j0 62).j := by
  obtain ⟨s, hs, hd, hu, hv, hq, hr, hjf⟩ := ploop_spec chk f0 g0 eta.toInt F G j0 he 63 0 _ _ _ 0 0
    (prel_init f0 g0 eta F G j0 jac hF hf hg hj) (by simp)
  have hI := pinv_all eta.toInt F G M j0 hF hFp hFM hGp hGM 62
  generalize pstate eta.toInt F G j0 62 = T at *
  obtain ⟨-, -, -, hdet, u0, v0, q0, r0, huv, hqr, -, -, -, -⟩ := hI
  have tu := r64_toInt64 hu (by omega) (by omega)
  have tv := r64_toInt64 hv (by omega) (by omega)
  have tq := r64_toInt64 hq (by omega) (by omega)
  have tr := r64_toInt64 hr (by omega) (by omega)
  unfold posdivsteps_62_var
  rw [hs, obind_some']
  simp only []
  cases chk
  · exact ⟨_, _, _, rfl, hd, tu, tv, tq, tr, hjf⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    rw [det_abs_ok _ (by simp only; rw [tu, tv, tq, tr]; exact hdet) (by simp only; rw [tu]; omega)
      (by simp only; rw [tv]; omega) (by simp only; rw [tq]; omega) (by simp only; rw [tr]; omega), obind_some',
      vcheck_bind _ rfl]
    exact ⟨_, _, _, rfl, hd, tu, tv, tq, tr, hjf⟩

end MagConst
