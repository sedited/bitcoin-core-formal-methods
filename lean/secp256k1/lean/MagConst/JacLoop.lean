import MagConst.JacBits

namespace MagConst

open Divsteps Modinv

structure PRel (f0 g0 : UInt64) (eta0 F G : Int) (j0 : Bool) (n : Nat) (s : PSt) (S : Sp) (Sj : Bool) (w : Int)
    (k : Nat) : Prop where
  hn : n < 62
  hi : s.i = ((62 - n : Nat) : Int)
  heta : S.d = -2 * s.eta.toInt
  hdb : -(2 * eta0.natAbs + 2 * n : Int) ≤ S.d ∧ S.d ≤ 2 * eta0.natAbs + 2 * n
  hu : R64 s.u S.u
  hv : R64 s.v S.v
  hq : R64 s.q (S.q + w * S.u)
  hr : R64 s.r (S.r + w * S.v)
  hf : (2 : Int) ^ (64 - n) ∣ (s.f.toNat : Int) - S.f
  hg : (2 : Int) ^ (64 - n) ∣ (s.g.toNat : Int) - (S.g + w * S.f)
  hfo : S.f % 2 = 1
  hw0 : 0 ≤ w
  hw : w < 2 ^ k
  hk : k ≤ 62 - n
  hkd : k = 0 ∨ S.d + 2 * k ≤ 2
  hgk : (2 : Int) ^ k ∣ (s.g.toNat : Int)
  htrue : ∀ z, k ≤ z → iter pjs z ⟨S, Sj⟩ = pstate eta0 F G j0 (n + z)
  hj : s.jac.toNat % 2 = jb Sj
  hm1 : s.u * f0 + s.v * g0 = s.f * UInt64.ofNat (2 ^ n)
  hm2 : s.q * f0 + s.r * g0 = s.g * UInt64.ofNat (2 ^ n)

structure PMRel (f0 g0 : UInt64) (eta0 F G : Int) (j0 : Bool) (n : Nat) (eta : Int64) (f g u v q r : UInt64)
    (jac : UInt32) : Prop where
  hn : n < 62
  he0 : -1600 ≤ eta0 ∧ eta0 ≤ 1600
  heta : (pstate eta0 F G j0 n).s.d = -2 * eta.toInt
  hu : R64 u (pstate eta0 F G j0 n).s.u
  hv : R64 v (pstate eta0 F G j0 n).s.v
  hq : R64 q (pstate eta0 F G j0 n).s.q
  hr : R64 r (pstate eta0 F G j0 n).s.r
  hf : (2 : Int) ^ (64 - n) ∣ (f.toNat : Int) - (pstate eta0 F G j0 n).s.f
  hg : (2 : Int) ^ (64 - n) ∣ (g.toNat : Int) - (pstate eta0 F G j0 n).s.g
  hfo : (pstate eta0 F G j0 n).s.f % 2 = 1
  hgo : g.toNat % 2 = 1
  hj : jac.toNat % 2 = jb (pstate eta0 F G j0 n).j
  hm1 : u * f0 + v * g0 = f * UInt64.ofNat (2 ^ n)
  hm2 : q * f0 + r * g0 = g * UInt64.ofNat (2 ^ n)

theorem pcancel_spec (chk : Bool) (f0 g0 : UInt64) (eta0 F G : Int) (j0 : Bool) (n : Nat) (eta : Int64)
    (f g u v q r : UInt64) (jac : UInt32) (h : PMRel f0 g0 eta0 F G j0 n eta f g u v q r jac) :
    ∃ s', pcancel chk eta f g u v q r ((62 - n : Nat) : Int) jac = some s' ∧
      ∃ S Sj w k, 1 ≤ k ∧ PRel f0 g0 eta0 F G j0 n s' S Sj w k := by
  obtain ⟨hn, he0, heta, hu, hv, hq, hr, hf, hg, hfo, hgo, hj, hm1, hm2⟩ := h
  have hdb := pd_bound eta0 F G j0 n
  generalize hTn : pstate eta0 F G j0 n = T at *
  have hb : -1700 ≤ eta.toInt ∧ eta.toInt ≤ 1700 := by omega
  have hgT : T.s.g % 2 = 1 := odd_of_dvd' (by omega) hg (by omega)
  have hm62 : (1 : Nat) ≤ 62 - n := by omega
  unfold pcancel
  by_cases hneg : eta.toInt < 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((neg64_lt eta).mpr hneg)), i64_bind _ (by omega)]
    have he2 : (Int64.ofInt (-eta.toInt)).toInt = -eta.toInt := toInt_ofInt_of (by omega)
    generalize Int64.ofInt (-eta.toInt) = eta2 at he2 ⊢
    simp only []
    rw [toI32_small _ (by omega) (by omega), he2, i32_bind _ (by omega)]
    obtain ⟨l1, l2, l3, l4⟩ := limit_facts (-eta.toInt + 1) ((62 - n : Nat) : Int) (by omega) (by omega) (by omega)
    generalize (if -eta.toInt + 1 > ((62 - n : Nat) : Int) then ((62 - n : Nat) : Int) else -eta.toInt + 1) = limit
      at l1 l2 l3 l4 ⊢
    rw [vcheck_bind _ (by simp; omega), shr64_bind _ (by omega)]
    have hmk := (mask_bits ⟨limit.toNat, by omega⟩ (by simp; omega)).1
    simp only at hmk
    rw [show (64 - limit).toNat = 64 - limit.toNat by omega]
    generalize ((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - limit.toNat).toUInt64 &&& 63) = m at hmk ⊢
    obtain ⟨hW, hdivW⟩ := w_swap g f m (min limit.toNat 6) (by omega) hmk hgo
    generalize (g * f * (g * g - 2) &&& m).toUInt32.toUInt64 = w at hW hdivW ⊢
    rw [vcheck_bind _ (mask_zero _ m _ hmk hdivW)]
    refine ⟨_, rfl, swapP T.s, xor T.j (b4 T.s.f T.s.g), w.toNat, min limit.toNat 6, by omega, ?_⟩
    refine ⟨hn, rfl, ?_, ?_, hq, hr, ?_, ?_, hg, ?_, hgT, by omega, by exact_mod_cast hW, by omega,
      Or.inr ?_, hdivW, ?_, ?_, hm2, ?_⟩
    · simp only [swapP]; omega
    · simp only [swapP]; omega
    · exact r64_eq_rhs (r64_add hu (r64_mul hq (r64_self w))) (by simp only [swapP]; grind)
    · exact r64_eq_rhs (r64_add hv (r64_mul hr (r64_self w))) (by simp only [swapP]; grind)
    · simp only [swapP]
      exact dvd_comb (by omega) (r64_add (r64_self f) (r64_mul (r64_self g) (r64_self w))) hf hg
    · simp only [swapP]; omega
    · intro z hz
      rw [pswap_iter T.s T.j (by omega) hfo hgT z (by omega)]
      have : (⟨T.s, T.j⟩ : PS) = T := rfl
      rw [this, ← hTn, pstate, pstate, iter_add']
    · rw [jac32_xor, hj, b4_bit g f T.s.g T.s.f hgT hfo (dvd_weaken' (by omega) hg) (dvd_weaken' (by omega) hf),
        b4_comm, jb_xor]
    · exact m2_keep _ _ _ _ _ _ _ _ _ _ hm2 hm1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hh => hneg ((neg64_lt eta).mp hh)))]
    simp only []
    rw [toI32_small _ (by omega) (by omega), i32_bind _ (by omega)]
    obtain ⟨l1, l2, l3, l4⟩ := limit_facts (eta.toInt + 1) ((62 - n : Nat) : Int) (by omega) (by omega) (by omega)
    generalize (if eta.toInt + 1 > ((62 - n : Nat) : Int) then ((62 - n : Nat) : Int) else eta.toInt + 1) = limit
      at l1 l2 l3 l4 ⊢
    rw [vcheck_bind _ (by simp; omega), shr64_bind _ (by omega)]
    have hmk := (mask_bits ⟨limit.toNat, by omega⟩ (by simp; omega)).2
    simp only at hmk
    rw [show (64 - limit).toNat = 64 - limit.toNat by omega]
    generalize ((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - limit.toNat).toUInt64 &&& 15) = m at hmk ⊢
    have hfo' : f.toNat % 2 = 1 := by have := odd_of_dvd (by omega) hf hfo; omega
    obtain ⟨hW, hdivW⟩ := w_nonswap f g m (min limit.toNat 4) (by omega) hmk hfo'
    generalize ((-(f + (((f + 1) &&& 4) <<< 1)).toUInt32).toUInt64 * g &&& m).toUInt32.toUInt64 = w at hW hdivW ⊢
    rw [vcheck_bind _ (mask_zero _ m _ hmk hdivW)]
    refine ⟨_, rfl, T.s, T.j, w.toNat, min limit.toNat 4, by omega, ?_⟩
    refine ⟨hn, rfl, heta, ?_, hu, hv, ?_, ?_, hf, ?_, hfo, by omega, by exact_mod_cast hW, by omega,
      Or.inr (by omega), hdivW, ?_, hj, hm1, ?_⟩
    · omega
    · exact r64_eq_rhs (r64_add hq (r64_mul hu (r64_self w))) (by grind)
    · exact r64_eq_rhs (r64_add hr (r64_mul hv (r64_self w))) (by grind)
    · exact dvd_comb (by omega) (r64_add (r64_self g) (r64_mul (r64_self f) (r64_self w))) hg hf
    · intro z _
      have : (⟨T.s, T.j⟩ : PS) = T := rfl
      rw [this, ← hTn, pstate, pstate, iter_add']
    · exact m2_keep _ _ _ _ _ _ _ _ _ _ hm1 hm2

end MagConst
