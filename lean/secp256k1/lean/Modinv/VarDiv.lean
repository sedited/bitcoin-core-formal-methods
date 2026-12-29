import Modinv.VarW
import Modinv.VarAbs

namespace Modinv

open Divsteps

theorem shl64_bind {x : UInt64} {n : Int} {β : Type} (k : UInt64 → Option β) (h : 0 ≤ n ∧ n < 64) :
    (shl64 x n >>= k) = k (x <<< n.toNat.toUInt64) := by
  unfold shl64; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl

theorem shr64_bind {x : UInt64} {n : Int} {β : Type} (k : UInt64 → Option β) (h : 0 ≤ n ∧ n < 64) :
    (shr64 x n >>= k) = k (x >>> n.toNat.toUInt64) := by
  unfold shr64; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl

theorem i32_bind {x : Int} {β : Type} (k : Int → Option β) (h : -2 ^ 31 ≤ x ∧ x < 2 ^ 31) :
    (i32 x >>= k) = k x := by
  unfold i32; rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl

theorem ctz_bind {chk : Bool} {x : UInt64} {β : Type} (k : Int → Option β) (h : x ≠ 0) :
    (ctz64_var chk x >>= k) = k (ctzN 64 x.toNat : Int) := by
  unfold ctz64_var
  rw [bind_assoc, vcheck_bind _ (by simp [h])]
  simp only [h, ite_false]
  rfl

theorem toI32_small (x : Int64) (h1 : -2 ^ 31 ≤ x.toInt) (h2 : x.toInt < 2 ^ 31) : toI32 x = x.toInt := by
  unfold toI32
  apply Int.bmod_eq_of_le <;> omega

theorem neg64_lt (x : Int64) : x < 0 ↔ x.toInt < 0 := by
  rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero]

theorem and1_eq (x : UInt64) : ((x &&& 1) == 1) = decide (x.toNat % 2 = 1) := by
  have e := and_mask_mod x 1 1 rfl
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, e]
  simp

theorem dvd_weaken' {a b : Nat} (h : a ≤ b) {x : Int} (hx : (2 : Int) ^ b ∣ x) : (2 : Int) ^ a ∣ x :=
  Int.dvd_trans (pow_dvd_pow_int h) hx

theorem odd_of_dvd' {m : Nat} (hm : 1 ≤ m) {a b : Int} (h : (2 : Int) ^ m ∣ a - b) (ha : a % 2 = 1) : b % 2 = 1 := by
  obtain ⟨c, hc⟩ := dvd_weaken' hm h
  simp at hc
  omega

theorem odd_of_dvd {m : Nat} (hm : 1 ≤ m) {a b : Int} (h : (2 : Int) ^ m ∣ a - b) (hb : b % 2 = 1) : a % 2 = 1 := by
  obtain ⟨c, hc⟩ := dvd_weaken' hm h
  simp at hc
  omega

structure VRel (f0 g0 : UInt64) (eta0 F G : Int) (n : Nat) (s : VSt) (S : Sp) (w : Int) (k : Nat) : Prop where
  hn : n < 62
  hi : s.i = ((62 - n : Nat) : Int)
  heta : S.d = -2 * s.eta.toInt
  hdb : -(2 * eta0.natAbs + 2 * n : Int) ≤ S.d ∧ S.d ≤ 2 * eta0.natAbs + 2 * n
  hu : R64 s.u S.u
  hv : R64 s.v S.v
  hq : R64 s.q (S.q + w * S.u)
  hr : R64 s.r (S.r + w * S.v)
  hf : (2 : Int) ^ (62 - n) ∣ (s.f.toNat : Int) - S.f
  hg : (2 : Int) ^ (62 - n) ∣ (s.g.toNat : Int) - (S.g + w * S.f)
  hfo : S.f % 2 = 1
  hw0 : 0 ≤ w
  hw : w < 2 ^ k
  hk : k ≤ 62 - n
  hkd : k = 0 ∨ S.d + 2 * k ≤ 2
  hgk : (2 : Int) ^ k ∣ (s.g.toNat : Int)
  htrue : ∀ z, k ≤ z → iter hddivstep z S = vstate eta0 F G (n + z)
  hm1 : s.u * f0 + s.v * g0 = s.f * UInt64.ofNat (2 ^ n)
  hm2 : s.q * f0 + s.r * g0 = s.g * UInt64.ofNat (2 ^ n)

structure MRel (f0 g0 : UInt64) (eta0 F G : Int) (n : Nat) (eta : Int64) (f g u v q r : UInt64) : Prop where
  hn : n < 62
  he0 : -684 ≤ eta0 ∧ eta0 ≤ 684
  heta : (vstate eta0 F G n).d = -2 * eta.toInt
  hu : R64 u (vstate eta0 F G n).u
  hv : R64 v (vstate eta0 F G n).v
  hq : R64 q (vstate eta0 F G n).q
  hr : R64 r (vstate eta0 F G n).r
  hf : (2 : Int) ^ (62 - n) ∣ (f.toNat : Int) - (vstate eta0 F G n).f
  hg : (2 : Int) ^ (62 - n) ∣ (g.toNat : Int) - (vstate eta0 F G n).g
  hfo : (vstate eta0 F G n).f % 2 = 1
  hgo : g.toNat % 2 = 1
  hm1 : u * f0 + v * g0 = f * UInt64.ofNat (2 ^ n)
  hm2 : q * f0 + r * g0 = g * UInt64.ofNat (2 ^ n)

theorem r64_eq_rhs {a : UInt64} {A B : Int} (h : R64 a A) (e : A = B) : R64 a B := e ▸ h

theorem dvd_comb {m : Nat} (hm : m ≤ 64) {x : UInt64} {F0 G0 Fs Gs W : Int} (hx : R64 x (F0 + G0 * W))
    (hf : (2 : Int) ^ m ∣ F0 - Fs) (hg : (2 : Int) ^ m ∣ G0 - Gs) :
    (2 : Int) ^ m ∣ (x.toNat : Int) - (Fs + W * Gs) := by
  have h1 := dvd_of_r64 hm hx
  have e : (x.toNat : Int) - (Fs + W * Gs) = ((x.toNat : Int) - (F0 + G0 * W)) + (F0 - Fs) + W * (G0 - Gs) := by grind
  rw [e]
  exact Int.dvd_add (Int.dvd_add h1 hf) (dvd_mul_of W hg)

theorem m2_swap (u v q r f g f0 g0 w P : UInt64) (h1 : u * f0 + v * g0 = f * P) (h2 : q * f0 + r * g0 = g * P) :
    (-u + q * w) * f0 + (-v + r * w) * g0 = (-f + g * w) * P := by grind

theorem m2_keep (u v q r f g f0 g0 w P : UInt64) (h1 : u * f0 + v * g0 = f * P) (h2 : q * f0 + r * g0 = g * P) :
    (q + u * w) * f0 + (r + v * w) * g0 = (g + f * w) * P := by grind

theorem limit_facts (l i : Int) (hl : 1 ≤ l) (hi1 : 1 ≤ i) (hi2 : i ≤ 62) :
    let limit := if l > i then i else l
    1 ≤ limit ∧ limit ≤ 62 ∧ limit ≤ i ∧ limit ≤ l := by
  simp only
  split <;> omega

theorem vcancel_spec (chk : Bool) (f0 g0 : UInt64) (eta0 F G : Int) (n : Nat) (eta : Int64) (f g u v q r : UInt64)
    (h : MRel f0 g0 eta0 F G n eta f g u v q r) :
    ∃ s', vcancel chk eta f g u v q r ((62 - n : Nat) : Int) = some s' ∧
      ∃ S w k, 1 ≤ k ∧ VRel f0 g0 eta0 F G n s' S w k := by
  obtain ⟨hn, he0, heta, hu, hv, hq, hr, hf, hg, hfo, hgo, hm1, hm2⟩ := h
  have hdb := vd_bound eta0 F G n
  generalize hTn : vstate eta0 F G n = T at *
  have hb : -745 ≤ eta.toInt ∧ eta.toInt ≤ 745 := by omega
  have hgT : T.g % 2 = 1 := odd_of_dvd' (by omega) hg (by omega)
  have hm62 : (1 : Nat) ≤ 62 - n := by omega
  unfold vcancel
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
    obtain ⟨hW, hdivW⟩ := w_swap g (-f) m (min limit.toNat 6) (by omega) hmk hgo
    generalize (g * -f * (g * g - 2) &&& m).toUInt32.toUInt64 = w at hW hdivW ⊢
    rw [vcheck_bind _ (mask_zero _ m _ hmk hdivW)]
    refine ⟨_, rfl, swapS T, w.toNat, min limit.toNat 6, by omega, ?_⟩
    refine ⟨hn, rfl, ?_, ?_, hq, hr, ?_, ?_, hg, ?_, hgT, by omega, by exact_mod_cast hW, by omega,
      Or.inr ?_, hdivW, ?_, hm2, ?_⟩
    · simp only [swapS]; omega
    · simp only [swapS]; omega
    · exact r64_eq_rhs (r64_add (r64_neg hu) (r64_mul hq (r64_self w))) (by simp only [swapS]; grind)
    · exact r64_eq_rhs (r64_add (r64_neg hv) (r64_mul hr (r64_self w))) (by simp only [swapS]; grind)
    · simp only [swapS]
      refine dvd_comb (by omega) (r64_add (r64_neg (r64_self f)) (r64_mul (r64_self g) (r64_self w))) ?_ hg
      rw [show -((f.toNat : Int)) - -T.f = -((f.toNat : Int) - T.f) by omega]
      exact Int.dvd_neg.mpr hf
    · simp only [swapS]; omega
    · intro z hz
      rw [swap_iter T (by omega) hfo hgT z (by omega), ← hTn, vstate, vstate, iter_add']
    · exact m2_swap _ _ _ _ _ _ _ _ _ _ hm1 hm2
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
    refine ⟨_, rfl, T, w.toNat, min limit.toNat 4, by omega, ?_⟩
    refine ⟨hn, rfl, heta, ?_, hu, hv, ?_, ?_, hf, ?_, hfo, by omega, by exact_mod_cast hW, by omega,
      Or.inr (by omega), hdivW, ?_, hm1, ?_⟩
    · omega
    · exact r64_eq_rhs (r64_add hq (r64_mul hu (r64_self w))) (by grind)
    · exact r64_eq_rhs (r64_add hr (r64_mul hv (r64_self w))) (by grind)
    · exact dvd_comb (by omega) (r64_add (r64_self g) (r64_mul (r64_self f) (r64_self w))) hg hf
    · intro z _
      rw [← hTn, vstate, vstate, iter_add']
    · exact m2_keep _ _ _ _ _ _ _ _ _ _ hm1 hm2

end Modinv
