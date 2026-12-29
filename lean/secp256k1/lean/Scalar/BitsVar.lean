import Scalar.Ops3

namespace Scalar

open Modinv Field

theorem pow_split (a b : Nat) (h : a ≤ b) : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by
  rw [← Nat.pow_add]; congr 1; omega

theorem bits_cross (x y H j c : Nat) (hj : j ≤ 64) (hc : c ≤ 64) :
    (x + 2 ^ 64 * (y + 2 ^ 64 * H)) / 2 ^ j % 2 ^ c = (x / 2 ^ j + y * 2 ^ (64 - j) % 2 ^ 64) % 2 ^ c := by
  have e : 2 ^ 64 = 2 ^ j * 2 ^ (64 - j) := pow_split j 64 hj
  have hd : 2 ^ c ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hc
  rw [e, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), ← e]
  rw [Nat.mul_add, Nat.add_mod (x / 2 ^ j), Nat.add_mod (x / 2 ^ j), Nat.mod_mod_of_dvd _ hd]
  congr 2
  obtain ⟨q, hq⟩ := hd
  rw [hq, Nat.mul_assoc, Nat.mul_left_comm (2 ^ (64 - j)) (2 ^ c), Nat.add_mul_mod_self_left, Nat.mul_comm]

theorem limb_split2 (a : Sc) (k : Nat) (hk : k < 3) :
    ∃ x y H, getd a (UInt32.ofNat k) = some x ∧ getd a (UInt32.ofNat k + 1) = some y ∧
      sval a / 2 ^ (64 * k) = x.toNat + 2 ^ 64 * (y.toNat + 2 ^ 64 * H) := by
  have := a.d0.toNat_lt; have := a.d1.toNat_lt; have := a.d2.toNat_lt; have := a.d3.toNat_lt
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact ⟨a.d0, a.d1, a.d2.toNat + 2 ^ 64 * a.d3.toNat, rfl, rfl, by simp only [sval]; omega⟩
  · exact ⟨a.d1, a.d2, a.d3.toNat, rfl, rfl, by simp only [sval]; omega⟩
  · exact ⟨a.d2, a.d3, 0, rfl, rfl, by simp only [sval]; omega⟩

theorem get_bits_var_spec (chk : Bool) (a : Sc) (offset count : UInt32) (ha : sval a < N)
    (hc0 : 0 < count.toNat) (hc1 : count.toNat ≤ 32) (ho : offset.toNat + count.toNat ≤ 256) :
    ∃ v, get_bits_var chk a offset count = some v ∧ v.toNat = sval a / 2 ^ offset.toNat % 2 ^ count.toNat := by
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
  have hpow : 2 ^ count.toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hc1
  have hm := lowmask_spec count.toNat hc0 hc1
  rw [u32_eta] at hm
  have hj : ((offset &&& 0x3F).toUInt64).toNat = offset.toNat % 64 := by rw [UInt32.toNat_toUInt64, and63]
  have m1 : offset.toNat % 64 % 64 = offset.toNat % 64 := Nat.mod_mod _ _
  have m2 : (2 ^ count.toNat - 1) % 2 ^ 64 = 2 ^ count.toNat - 1 := Nat.mod_eq_of_lt (by omega)
  have e : 2 ^ offset.toNat = 2 ^ (64 * (offset.toNat / 64)) * 2 ^ (offset.toNat % 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hidx : offset >>> 6 = UInt32.ofNat (offset.toNat / 64) := by
    apply UInt32.toNat_inj.mp; rw [shr6]; simp; omega
  simp only [get_bits_var]
  rw [sv_bind chk a _ ha, vbind _ c1, vbind _ c2]
  by_cases hs : (offset.toNat + count.toNat - 1) / 64 = offset.toNat / 64
  · have c3 : ((offset + count - 1) >>> 6 == offset >>> 6) = true := by
      rw [u32_beq, shr6, shr6, hoc]; simp only [decide_eq_true_eq]; exact hs
    rw [ite_eq_left c3]
    obtain ⟨x, H, hx, hv⟩ := limb_split a (offset.toNat / 64) (by omega)
    rw [hidx, hx, obind, hm, obind]
    refine ⟨_, rfl, ?_⟩
    have hval : ((x >>> (offset &&& 0x3F).toUInt64) &&& UInt64.ofNat (2 ^ count.toNat - 1)).toNat =
        x.toNat / 2 ^ (offset.toNat % 64) % 2 ^ count.toNat := by
      rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hj, m1, UInt64.toNat_ofNat', m2, Nat.shiftRight_eq_div_pow,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [UInt64.toNat_toUInt32, hval, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow)]
    rw [e, ← Nat.div_div_eq_div_mul, hv, bits_lemma _ _ _ _ (by omega)]
  · have c3 : ((offset + count - 1) >>> 6 == offset >>> 6) = false := by
      rw [u32_beq, shr6, shr6, hoc]; simp only [decide_eq_false_iff_not]; exact hs
    rw [ite_eq_right (by rw [c3]; decide)]
    have hk : offset.toNat / 64 < 3 := by omega
    have hj0 : 0 < offset.toNat % 64 := by omega
    have c4 : decide ((offset >>> 6) + 1 < 4) = true := by
      simp only [decide_eq_true_eq, UInt32.lt_iff_toNat_lt, UInt32.toNat_add, shr6]; simp; omega
    have c5 : decide ((offset &&& 0x3F) > 0) = true := by
      simp only [decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt, and63]; simp; omega
    rw [vbind _ c4, vbind _ c5]
    obtain ⟨x, y, H, hx, hy, hv⟩ := limb_split2 a (offset.toNat / 64) hk
    have hsh : (64 - (offset &&& 0x3F)).toNat = 64 - offset.toNat % 64 := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, and63]; simp; omega), and63]; rfl
    rw [hidx, hx, obind, hy, obind, ite_eq_right (by simp only [ge_iff_le, UInt32.le_iff_toNat_le, hsh]; simp; omega), hm, obind]
    refine ⟨_, rfl, ?_⟩
    have hxl := x.toNat_lt
    have hyl := y.toNat_lt
    have hor : ((x >>> (offset &&& 0x3F).toUInt64) ||| (y <<< (64 - (offset &&& 0x3F)).toUInt64)).toNat =
        x.toNat / 2 ^ (offset.toNat % 64) + y.toNat * 2 ^ (64 - offset.toNat % 64) % 2 ^ 64 := by
      rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, hj, m1, UInt32.toNat_toUInt64, hsh,
        Nat.mod_eq_of_lt (show 64 - offset.toNat % 64 < 64 by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      apply or_low (64 - offset.toNat % 64)
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, show 64 - offset.toNat % 64 +
          offset.toNat % 64 = 64 by omega]; exact hxl
      · rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega))]; exact Nat.dvd_mul_left _ _
    have hval : (((x >>> (offset &&& 0x3F).toUInt64) ||| (y <<< (64 - (offset &&& 0x3F)).toUInt64)) &&&
        UInt64.ofNat (2 ^ count.toNat - 1)).toNat =
        (x.toNat / 2 ^ (offset.toNat % 64) + y.toNat * 2 ^ (64 - offset.toNat % 64) % 2 ^ 64) % 2 ^ count.toNat := by
      rw [UInt64.toNat_and, hor, UInt64.toNat_ofNat', m2, Nat.and_two_pow_sub_one_eq_mod]
    rw [UInt64.toNat_toUInt32, hval, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hpow)]
    rw [e, ← Nat.div_div_eq_div_mul, hv, bits_cross _ _ _ _ _ (by omega) (by omega)]

end Scalar
