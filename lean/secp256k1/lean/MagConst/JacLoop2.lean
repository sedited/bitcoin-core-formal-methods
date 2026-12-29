import MagConst.JacLoop
import Modinv.VarLoop

namespace MagConst

open Divsteps Modinv

def PFin (eta0 F G : Int) (j0 : Bool) (s : PSt) : Prop :=
  (pstate eta0 F G j0 62).s.d = -2 * s.eta.toInt ∧ R64 s.u (pstate eta0 F G j0 62).s.u ∧
    R64 s.v (pstate eta0 F G j0 62).s.v ∧ R64 s.q (pstate eta0 F G j0 62).s.q ∧
    R64 s.r (pstate eta0 F G j0 62).s.r ∧ s.jac.toNat % 2 = jb (pstate eta0 F G j0 62).j

theorem jac_shift_bit (sjac : UInt32) (sf : UInt64) (z : Nat) (hz : z < 64) (Sj : Bool) (Sf : Int) (hSf : Sf % 2 = 1)
    (hj : sjac.toNat % 2 = jb Sj) (hf : (2 : Int) ^ 3 ∣ (sf.toNat : Int) - Sf) :
    (sjac ^^^ (UInt64.ofInt (z : Int) &&& ((sf >>> 1) ^^^ (sf >>> 2))).toUInt32).toNat % 2 =
      jb (xor Sj (decide (z % 2 = 1) && b8 Sf)) := by
  rw [jac32_xor, hj, zeros_bit z hz, b8_bit sf Sf hSf hf, jb_xor]
  congr 1
  unfold jb
  rcases Nat.mod_two_eq_zero_or_one z with h | h <;> cases b8 Sf <;> simp [h]

theorem pbody_spec (chk : Bool) (f0 g0 : UInt64) (eta0 F G : Int) (j0 : Bool) (n : Nat) (s : PSt) (S : Sp) (Sj : Bool)
    (w : Int) (k : Nat) (h : PRel f0 g0 eta0 F G j0 n s S Sj w k) (he0 : -1600 ≤ eta0 ∧ eta0 ≤ 1600) :
    ∃ r, pbody chk f0 g0 s = some r ∧
      (match r with
       | .inr s' => PFin eta0 F G j0 s'
       | .inl s' => ∃ n' S' Sj' w' k', 1 ≤ k' ∧ (n < n' ∨ (n = n' ∧ k = 0)) ∧
          PRel f0 g0 eta0 F G j0 n' s' S' Sj' w' k') := by
  obtain ⟨hn, hi, heta, hdb, hu, hv, hq, hr, hf, hg, hfo, hw0, hw, hk, hkd, hgk, htrue, hj, hm1, hm2⟩ := h
  rcases s with ⟨eta, sf, sg, su, sv, sq, sr, si, sjac⟩
  simp only at *
  subst hi
  unfold pbody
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
    have := dvd_weaken' (show z ≤ 64 - n by omega) hg
    have e : S.g + w * S.f = (sg.toNat : Int) - ((sg.toNat : Int) - (S.g + w * S.f)) := by omega
    rw [e]; exact Int.dvd_sub hdzI this
  have hL := plazy z k S w Sj hw0 hw hkz hfo hkd hsum
  have hT := htrue z hkz
  rw [hL] at hT
  have he2 : (Int64.ofInt (eta.toInt - z)).toInt = eta.toInt - z := toInt_ofInt_of (by omega)
  obtain ⟨hgs, hSg⟩ := dvd_shr (m := 64 - n) (show z ≤ 64 - n by omega) (by omega) hg hdz
  have hm1' : su <<< z.toUInt64 * f0 + sv <<< z.toUInt64 * g0 = sf * UInt64.ofNat (2 ^ (n + z)) := by
    rw [shl_mul _ _ (by omega), shl_mul _ _ (by omega), ← ofNat_pow_mul]
    exact m1_shift _ _ _ _ _ _ _ hm1
  have hm2' : sq * f0 + sr * g0 = (sg >>> z.toUInt64) * UInt64.ofNat (2 ^ (n + z)) := by
    rw [← ofNat_pow_mul, hm2]
    conv => lhs; rw [← shr_mul sg z (by omega) hdz]
    exact m2_shift _ _ _
  have hjac := jac_shift_bit sjac sf z (by omega) Sj S.f hfo hj (dvd_weaken' (by omega) hf)
  by_cases hz0 : ((62 - n : Nat) : Int) - (z : Int) = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz0)]
    refine ⟨_, rfl, ?_⟩
    simp only
    have e62 : n + z = 62 := by omega
    rw [e62] at hT
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [← hT] <;> simp only
    · rw [he2]; omega
    · exact r64_shl hu z (by omega)
    · exact r64_shl hv z (by omega)
    · exact hq
    · exact hr
    · exact hjac
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz0)]
    have hfo' : sf.toNat % 2 = 1 := by have := odd_of_dvd (by omega) hf hfo; omega
    have hgo : (sg >>> z.toUInt64).toNat % 2 = 1 := by rw [toNat_shr _ _ (by omega)]; exact hodd (by omega)
    have ei : (62 - (((62 - n : Nat) : Int) - (z : Int))).toNat = n + z := by omega
    rw [vcheck_bind _ (by rw [and1_eq]; exact decide_eq_true hfo'), vcheck_bind _ (by rw [and1_eq]; exact decide_eq_true hgo),
      ei, vcheck_bind _ (Modinv.beq_of_eq (by rw [hm1', shl_mul _ _ (by omega)])),
      vcheck_bind _ (Modinv.beq_of_eq (by rw [hm2', shl_mul _ _ (by omega)]))]
    have hM : PMRel f0 g0 eta0 F G j0 (n + z) (Int64.ofInt (eta.toInt - z)) sf (sg >>> z.toUInt64)
        (su <<< z.toUInt64) (sv <<< z.toUInt64) sq sr
        (sjac ^^^ (UInt64.ofInt (z : Int) &&& ((sf >>> 1) ^^^ (sf >>> 2))).toUInt32) := by
      refine ⟨by omega, he0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hgo, ?_, hm1', hm2'⟩ <;> rw [← hT] <;> simp only
      · rw [he2]; omega
      · exact r64_shl hu z (by omega)
      · exact r64_shl hv z (by omega)
      · exact hq
      · exact hr
      · exact dvd_weaken' (by omega) hf
      · rw [show 64 - (n + z) = 64 - n - z by omega]; exact hgs
      · exact hfo
      · exact hjac
    obtain ⟨s', hs', S', Sj', w', k', hk', hV⟩ := pcancel_spec chk f0 g0 eta0 F G j0 (n + z) _ _ _ _ _ _ _ _ hM
    rw [show ((62 - n : Nat) : Int) - (z : Int) = ((62 - (n + z) : Nat) : Int) by omega, hs']
    refine ⟨_, rfl, n + z, S', Sj', w', k', hk', ?_, hV⟩
    omega

theorem ploop_spec (chk : Bool) (f0 g0 : UInt64) (eta0 F G : Int) (j0 : Bool) (he0 : -1600 ≤ eta0 ∧ eta0 ≤ 1600) :
    ∀ fuel n s S Sj w k, PRel f0 g0 eta0 F G j0 n s S Sj w k → 62 - n + (if k = 0 then 1 else 0) ≤ fuel →
      ∃ s', ploop chk f0 g0 fuel s = some s' ∧ PFin eta0 F G j0 s' := by
  intro fuel
  induction fuel with
  | zero => intro n s S Sj w k h hf; have := h.hn; omega
  | succ fuel ih =>
    intro n s S Sj w k h hfu
    obtain ⟨r, hr, hP⟩ := pbody_spec chk f0 g0 eta0 F G j0 n s S Sj w k h he0
    unfold ploop
    rw [hr, obind_some']
    cases r with
    | inr s' => exact ⟨s', rfl, hP⟩
    | inl s' =>
      obtain ⟨n', S', Sj', w', k', hk', hprog, hV⟩ := hP
      have := hV.hn
      refine ih n' s' S' Sj' w' k' hV ?_
      split at hfu <;> split <;> omega

end MagConst
