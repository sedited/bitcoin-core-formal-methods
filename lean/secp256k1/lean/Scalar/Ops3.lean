import Scalar.Ops2

namespace Scalar

open Modinv Field

theorem cadd_bit_spec (chk : Bool) (r : Sc) (bit : UInt32) (flag : Int) (hr : sval r < N) (hb : bit.toNat < 256)
    (hf : flag = 0 ∨ flag = 1) (hov : sval r + (if flag = 1 then 2 ^ bit.toNat else 0) < N) :
    ∃ o, cadd_bit chk r bit flag = some o ∧ sval o = sval r + (if flag = 1 then 2 ^ bit.toNat else 0) := by
  have a0 := r.d0.toNat_lt; have a1 := r.d1.toNat_lt; have a2 := r.d2.toNat_lt; have a3 := r.d3.toNat_lt
  have hN := N_lt
  simp only [cadd_bit]
  rw [vbind _ (decide_eq_true hf), sv_bind chk r _ hr,
    vbind _ (by simp only [UInt32.lt_iff_toNat_lt, decide_eq_true_eq]; exact hb)]
  rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
  simp only [u128_accum_u64]
  rcases hf with rfl | rfl
  · have hm : (UInt32.ofInt 0 - 1) &&& 0x100 = 256 := by decide
    rw [hm]
    have hb2 : (bit + 256).toNat = bit.toNat + 256 := by rw [UInt32.toNat_add]; simp; omega
    have hlow : ((bit + 256) &&& 0x3F).toNat < 64 := by
      rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hq : ((bit + 256) >>> 6).toNat = (bit.toNat + 256) / 64 := by
      rw [UInt32.toNat_shiftRight, hb2]; simp [Nat.shiftRight_eq_div_pow]
    simp only [u32_beq, hq, b2u_shl _ _ hlow, UInt32.toNat_ofNat]
    simp only [show ¬ ((bit.toNat + 256) / 64 = 0 % 2 ^ 32) by omega,
      show ¬ ((bit.toNat + 256) / 64 = 1 % 2 ^ 32) by omega,
      show ¬ ((bit.toNat + 256) / 64 = 2 % 2 ^ 32) by omega, show ¬ ((bit.toNat + 256) / 64 = 3 % 2 ^ 32) by omega,
      decide_false, ite_false, Bool.false_eq_true]
    rw [sv_bind chk _ _ ?hlt]
    · rw [vbind _ ?hhi]
      · refine ⟨_, rfl, ?_⟩
        simp only [sval, to_u64_toNat, ite_eq_right (show ¬ (0 : Int) = 1 by decide), Nat.add_zero]
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        omega
      · simp only [u64_beq, u128_hi, UInt64.toNat_ofNat', UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, decide_eq_true_eq, Nat.add_zero]
        simp (disch := omega) only [Nat.mod_eq_of_lt]
        simp only [sval] at hr
        omega
    · simp only [sval, to_u64_toNat, Nat.add_zero] at hr ⊢
      simp (disch := omega) only [Nat.mod_eq_of_lt]
      omega
  · have hm : (UInt32.ofInt 1 - 1) &&& 0x100 = 0 := by decide
    rw [hm, UInt32.add_zero]
    have hlow : (bit &&& 0x3F).toNat < 64 := by
      rw [UInt32.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have hlv : (bit &&& 0x3F).toNat = bit.toNat % 64 := by
      rw [UInt32.toNat_and]; simp only [UInt32.toNat_ofNat]
      exact Nat.and_two_pow_sub_one_eq_mod bit.toNat 6
    have hq : (bit >>> 6).toNat = bit.toNat / 64 := by
      rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
    simp only [u32_beq, hq, b2u_shl _ _ hlow, hlv, UInt32.toNat_ofNat]
    simp only [ite_true] at hov ⊢
    have hp : 2 ^ bit.toNat = 2 ^ (64 * (bit.toNat / 64)) * 2 ^ (bit.toNat % 64) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hX : 1 ≤ 2 ^ (bit.toNat % 64) ∧ 2 ^ (bit.toNat % 64) ≤ 2 ^ 63 :=
      ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by decide) (by omega)⟩
    rw [hp] at hov ⊢
    generalize 2 ^ (bit.toNat % 64) = X at hov hX ⊢
    have hk : bit.toNat / 64 = 0 ∨ bit.toNat / 64 = 1 ∨ bit.toNat / 64 = 2 ∨ bit.toNat / 64 = 3 := by omega
    rcases hk with hk | hk | hk | hk <;> rw [hk] at hov ⊢ <;>
      simp only [Nat.reduceMod, Nat.reduceMul, Nat.reducePow, decide_true, decide_false, ite_true, ite_false,
        Bool.false_eq_true, Nat.one_mul, Nat.zero_ne_one, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide,
        show (3 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 1 by decide,
        show (3 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
        show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 3 by decide] at hov ⊢ <;>
      (rw [sv_bind chk _ _ ?_]
       · rw [vbind _ ?_]
         · refine ⟨_, rfl, ?_⟩
           simp only [sval, to_u64_toNat] at hov ⊢
           simp (disch := omega) only [Nat.mod_eq_of_lt]
           omega
         · simp only [u64_beq, u128_hi, UInt64.toNat_ofNat', UInt64.toNat_ofNat, Nat.shiftRight_eq_div_pow, decide_eq_true_eq, Nat.add_zero]
           simp only [sval] at hov
           simp (disch := omega) only [Nat.mod_eq_of_lt]
           omega
       · simp only [sval, to_u64_toNat] at hov ⊢
         simp (disch := omega) only [Nat.mod_eq_of_lt]
         omega)

theorem bits_lemma (d H j c : Nat) (hjc : j + c ≤ 64) : (d + 2 ^ 64 * H) / 2 ^ j % 2 ^ c = d / 2 ^ j % 2 ^ c := by
  have e : 2 ^ 64 = 2 ^ j * 2 ^ (64 - j) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  have e2 : 2 ^ (64 - j) = 2 ^ c * 2 ^ (64 - j - c) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e2, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem lowmask_all : ∀ c, c < 33 → (1 ≤ c → lowmask (UInt32.ofNat c) = some (UInt64.ofNat (2 ^ c - 1))) := by
  decide

theorem lowmask_spec (c : Nat) (h1 : 1 ≤ c) (h2 : c ≤ 32) : lowmask (UInt32.ofNat c) = some (UInt64.ofNat (2 ^ c - 1)) :=
  lowmask_all c (by omega) h1

theorem limb_split (a : Sc) (k : Nat) (hk : k < 4) :
    ∃ x H, getd a (UInt32.ofNat k) = some x ∧ sval a / 2 ^ (64 * k) = x.toNat + 2 ^ 64 * H := by
  have := a.d0.toNat_lt; have := a.d1.toNat_lt; have := a.d2.toNat_lt; have := a.d3.toNat_lt
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk' with rfl | rfl | rfl | rfl
  · exact ⟨a.d0, a.d1.toNat + 2 ^ 64 * a.d2.toNat + 2 ^ 128 * a.d3.toNat, rfl, by simp only [sval]; omega⟩
  · exact ⟨a.d1, a.d2.toNat + 2 ^ 64 * a.d3.toNat, rfl, by simp only [sval]; omega⟩
  · exact ⟨a.d2, a.d3.toNat, rfl, by simp only [sval]; omega⟩
  · exact ⟨a.d3, 0, rfl, by simp only [sval]; omega⟩

theorem u32_eta (x : UInt32) : UInt32.ofNat x.toNat = x := UInt32.ofNat_toNat

theorem shr6 (x : UInt32) : (x >>> 6).toNat = x.toNat / 64 := by
  rw [UInt32.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem and63 (x : UInt32) : (x &&& 0x3F).toNat = x.toNat % 64 := by
  rw [UInt32.toNat_and]; simp only [UInt32.toNat_ofNat]; exact Nat.and_two_pow_sub_one_eq_mod x.toNat 6

theorem get_bits_limb32_spec (chk : Bool) (a : Sc) (offset count : UInt32) (ha : sval a < N)
    (hc0 : 0 < count.toNat) (hc1 : count.toNat ≤ 32) (ho : offset.toNat + count.toNat ≤ 256)
    (hl : (offset.toNat + count.toNat - 1) / 32 = offset.toNat / 32) :
    ∃ v, get_bits_limb32 chk a offset count = some v ∧ v.toNat = sval a / 2 ^ offset.toNat % 2 ^ count.toNat := by
  have hle : count ≤ 256 := by rw [UInt32.le_iff_toNat_le]; simp; omega
  have hsub : (256 - count).toNat = 256 - count.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ hle]; rfl
  have hle2 : 1 ≤ offset + count := by rw [UInt32.le_iff_toNat_le, UInt32.toNat_add]; simp; omega
  have hoc : (offset + count - 1).toNat = offset.toNat + count.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ hle2, UInt32.toNat_add]; simp; omega
  have c1 : (count > 0 && count ≤ 32) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le]; simp; omega
  have c2 : decide (offset ≤ 256 - count) = true := by
    simp only [decide_eq_true_eq, UInt32.le_iff_toNat_le, hsub]; omega
  have c3 : ((offset + count - 1) >>> 5 == offset >>> 5) = true := by
    rw [u32_beq, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight, hoc]
    simp only [Nat.shiftRight_eq_div_pow, decide_eq_true_eq]; simp; omega
  simp only [get_bits_limb32]
  rw [sv_bind chk a _ ha, vbind _ c1, vbind _ c2, vbind _ c3]
  obtain ⟨x, H, hx, hv⟩ := limb_split a (offset.toNat / 64) (by omega)
  have hidx : offset >>> 6 = UInt32.ofNat (offset.toNat / 64) := by
    apply UInt32.toNat_inj.mp; rw [shr6]; simp; omega
  rw [hidx, hx, obind]
  have hm := lowmask_spec count.toNat hc0 hc1
  rw [u32_eta] at hm
  rw [hm, obind]
  refine ⟨_, rfl, ?_⟩
  have hj : ((offset &&& 0x3F).toUInt64).toNat = offset.toNat % 64 := by rw [UInt32.toNat_toUInt64, and63]
  have hpow : 2 ^ count.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hc1
  have hval : ((x >>> (offset &&& 0x3F).toUInt64) &&& UInt64.ofNat (2 ^ count.toNat - 1)).toNat =
      x.toNat / 2 ^ (offset.toNat % 64) % 2 ^ count.toNat := by
    have m1 : offset.toNat % 64 % 64 = offset.toNat % 64 := Nat.mod_mod _ _
    have m2 : (2 ^ count.toNat - 1) % 2 ^ 64 = 2 ^ count.toNat - 1 := Nat.mod_eq_of_lt (by omega)
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hj, m1, UInt64.toNat_ofNat', m2, Nat.shiftRight_eq_div_pow,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [UInt64.toNat_toUInt32, hval, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow)]
  have e : 2 ^ offset.toNat = 2 ^ (64 * (offset.toNat / 64)) * 2 ^ (offset.toNat % 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, hv, bits_lemma _ _ _ _ (by omega)]

end Scalar
