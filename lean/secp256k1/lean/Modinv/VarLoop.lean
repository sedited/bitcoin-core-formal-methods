import Modinv.VarDiv

namespace Modinv

open Divsteps

def VFin (eta0 F G : Int) (s : VSt) : Prop :=
  (vstate eta0 F G 62).d = -2 * s.eta.toInt ∧ R64 s.u (vstate eta0 F G 62).u ∧ R64 s.v (vstate eta0 F G 62).v ∧
    R64 s.q (vstate eta0 F G 62).q ∧ R64 s.r (vstate eta0 F G 62).r

theorem obind_some' {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem beq_of_eq {a b : UInt64} (h : a = b) : (a == b) = true := by rw [h]; exact beq_self_eq_true b

theorem m1_shift (u v f f0 g0 P Q : UInt64) (h : u * f0 + v * g0 = f * P) :
    u * Q * f0 + v * Q * g0 = f * (P * Q) := by grind

theorem m2_shift (g P Q : UInt64) : g * Q * P = g * (P * Q) := by grind

theorem vbody_spec (chk : Bool) (f0 g0 : UInt64) (eta0 F G : Int) (n : Nat) (s : VSt) (S : Sp) (w : Int) (k : Nat)
    (h : VRel f0 g0 eta0 F G n s S w k) (he0 : -684 ≤ eta0 ∧ eta0 ≤ 684) :
    ∃ r, vbody chk f0 g0 s = some r ∧
      (match r with
       | .inr s' => VFin eta0 F G s'
       | .inl s' => ∃ n' S' w' k', 1 ≤ k' ∧ (n < n' ∨ (n = n' ∧ k = 0)) ∧ VRel f0 g0 eta0 F G n' s' S' w' k') := by
  obtain ⟨hn, hi, heta, hdb, hu, hv, hq, hr, hf, hg, hfo, hw0, hw, hk, hkd, hgk, htrue, hm1, hm2⟩ := h
  rcases s with ⟨eta, sf, sg, su, sv, sq, sr, si⟩
  simp only at *
  subst hi
  unfold vbody
  simp only []
  rw [shl64_bind _ (by omega), Int.toNat_natCast]
  obtain ⟨hy0, hzi, hdz, hodd⟩ := ctz_sent sg (62 - n) (by omega) (by omega)
  rw [ctz_bind _ hy0]
  generalize ctzN 64 (sg ||| (0xFFFFFFFFFFFFFFFF : UInt64) <<< (62 - n).toUInt64).toNat = z at hzi hdz hodd ⊢
  have hkz : k ≤ z := by
    refine Nat.le_of_not_lt (fun hc => ?_)
    have h1 := hodd (by omega)
    have h2 : (2 : Int) ^ (z + 1) ∣ (sg.toNat : Int) := dvd_weaken' (by omega) hgk
    have h3 : 2 ^ (z + 1) ∣ sg.toNat := by exact_mod_cast h2
    obtain ⟨c, hc⟩ := h3
    rw [hc, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos z)] at h1
    omega
  rw [shr64_bind _ (by omega), shl64_bind _ (by omega), shl64_bind _ (by omega), Int.toNat_natCast]
  rw [i64_bind _ (by omega), i32_bind _ (by omega)]
  have hdzI : (2 : Int) ^ z ∣ (sg.toNat : Int) := by exact_mod_cast hdz
  have hsum : (2 : Int) ^ z ∣ S.g + w * S.f := by
    have := dvd_weaken' (show z ≤ 62 - n by omega) hg
    have e : S.g + w * S.f = (sg.toNat : Int) - ((sg.toNat : Int) - (S.g + w * S.f)) := by omega
    rw [e]; exact Int.dvd_sub hdzI this
  have hL := lazy_iter z k S w hw0 hw hkz hfo hkd hsum
  have hT := htrue z hkz
  rw [hL] at hT
  have he2 : (Int64.ofInt (eta.toInt - z)).toInt = eta.toInt - z := toInt_ofInt_of (by omega)
  obtain ⟨hgs, hSg⟩ := dvd_shr (m := 62 - n) (show z ≤ 62 - n by omega) (by omega) hg hdz
  have hm1' : su <<< z.toUInt64 * f0 + sv <<< z.toUInt64 * g0 = sf * UInt64.ofNat (2 ^ (n + z)) := by
    rw [shl_mul _ _ (by omega), shl_mul _ _ (by omega), ← ofNat_pow_mul]
    exact m1_shift _ _ _ _ _ _ _ hm1
  have hm2' : sq * f0 + sr * g0 = (sg >>> z.toUInt64) * UInt64.ofNat (2 ^ (n + z)) := by
    rw [← ofNat_pow_mul, hm2]
    conv => lhs; rw [← shr_mul sg z (by omega) hdz]
    exact m2_shift _ _ _
  by_cases hz0 : ((62 - n : Nat) : Int) - (z : Int) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz0)]
    refine ⟨_, rfl, ?_⟩
    simp only
    have e62 : n + z = 62 := by omega
    rw [e62] at hT
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hT] <;> simp only
    · rw [he2]; omega
    · exact r64_shl hu z (by omega)
    · exact r64_shl hv z (by omega)
    · exact hq
    · exact hr
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz0)]
    have hfo' : sf.toNat % 2 = 1 := by have := odd_of_dvd (by omega) hf hfo; omega
    have hgo : (sg >>> z.toUInt64).toNat % 2 = 1 := by rw [toNat_shr _ _ (by omega)]; exact hodd (by omega)
    have ei : (62 - (((62 - n : Nat) : Int) - (z : Int))).toNat = n + z := by omega
    rw [vcheck_bind _ (by rw [and1_eq]; exact decide_eq_true hfo'), vcheck_bind _ (by rw [and1_eq]; exact decide_eq_true hgo),
      ei, vcheck_bind _ (beq_of_eq (by rw [hm1', shl_mul _ _ (by omega)])),
      vcheck_bind _ (beq_of_eq (by rw [hm2', shl_mul _ _ (by omega)]))]
    have hdb' := vd_bound eta0 F G (n + z)
    rw [← hT] at hdb'
    simp only at hdb'
    rw [vcheck_bind _ (by simp only [he2, decide_eq_true_eq, Bool.and_eq_true, ge_iff_le]; omega)]
    have hM : MRel f0 g0 eta0 F G (n + z) (Int64.ofInt (eta.toInt - z)) sf (sg >>> z.toUInt64)
        (su <<< z.toUInt64) (sv <<< z.toUInt64) sq sr := by
      refine ⟨by omega, he0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgo, hm1', hm2'⟩ <;> rw [← hT] <;> simp only
      · rw [he2]; omega
      · exact r64_shl hu z (by omega)
      · exact r64_shl hv z (by omega)
      · exact hq
      · exact hr
      · exact dvd_weaken' (by omega) hf
      · rw [show 62 - (n + z) = 62 - n - z by omega]; exact hgs
      · exact hfo
    obtain ⟨s', hs', S', w', k', hk', hV⟩ := vcancel_spec chk f0 g0 eta0 F G (n + z) _ _ _ _ _ _ _ hM
    rw [show ((62 - n : Nat) : Int) - (z : Int) = ((62 - (n + z) : Nat) : Int) by omega, hs']
    refine ⟨_, rfl, n + z, S', w', k', hk', ?_, hV⟩
    omega

theorem vloop_spec (chk : Bool) (f0 g0 : UInt64) (eta0 F G : Int) (he0 : -684 ≤ eta0 ∧ eta0 ≤ 684) :
    ∀ fuel n s S w k, VRel f0 g0 eta0 F G n s S w k → 62 - n + (if k = 0 then 1 else 0) ≤ fuel →
      ∃ s', vloop chk f0 g0 fuel s = some s' ∧ VFin eta0 F G s' := by
  intro fuel
  induction fuel with
  | zero => intro n s S w k h hf; have := h.hn; omega
  | succ fuel ih =>
    intro n s S w k h hfu
    obtain ⟨r, hr, hP⟩ := vbody_spec chk f0 g0 eta0 F G n s S w k h he0
    unfold vloop
    rw [hr, obind_some']
    cases r with
    | inr s' => exact ⟨s', rfl, hP⟩
    | inl s' =>
      obtain ⟨n', S', w', k', hk', hprog, hV⟩ := hP
      have := hV.hn
      refine ih n' s' S' w' k' hV ?_
      split at hfu <;> split <;> omega

end Modinv
