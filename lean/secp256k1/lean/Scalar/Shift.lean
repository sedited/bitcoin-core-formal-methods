import Scalar.Reduce512
import Scalar.Ops3

namespace Scalar

open Modinv Field

theorem peel (x y H s : Nat) (hs : s ≤ 64) :
    (x + 2 ^ 64 * (y + 2 ^ 64 * H)) / 2 ^ s =
      (x / 2 ^ s + (y * 2 ^ (64 - s)) % 2 ^ 64) + 2 ^ 64 * ((y + 2 ^ 64 * H) / 2 ^ s) := by
  have hX : 0 < 2 ^ s := Nat.two_pow_pos s
  have hXY : 2 ^ 64 = 2 ^ s * 2 ^ (64 - s) := by rw [← Nat.pow_add]; congr 1; omega
  generalize 2 ^ s = X at hX hXY ⊢
  generalize 2 ^ (64 - s) = Y at hXY ⊢
  have hY : 0 < Y := by
    rcases Nat.eq_zero_or_pos Y with h | h
    · rw [h, Nat.mul_zero] at hXY; exact absurd hXY (by decide)
    · exact h
  rw [hXY]
  have hy := Nat.div_add_mod y X
  generalize y / X = q at hy ⊢
  generalize hr : y % X = r at hy ⊢
  have hrX : r < X := by rw [← hr]; exact Nat.mod_lt _ hX
  subst hy
  have e1 : (X * Y * q + r * Y) % (X * Y) = r * Y := by
    rw [show X * Y * q + r * Y = r * Y + X * Y * q by omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_right hrX hY)
  have e2 : (X * q + r) * Y = X * Y * q + r * Y := by grind
  rw [e2, e1]
  have e3 : x + X * Y * (X * q + r + X * Y * H) = x + X * (Y * r + X * Y * q + Y * (X * Y * H)) := by grind
  have e4 : X * q + r + X * Y * H = r + X * (q + Y * H) := by grind
  rw [e3, Nat.add_mul_div_left _ _ hX, e4, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt hrX]
  grind

def lv (P m : Nat) : Nat := P / 2 ^ (64 * m) % 2 ^ 64

theorem lv_split (P m : Nat) : P / 2 ^ (64 * m) = lv P m + 2 ^ 64 * (lv P (m + 1) + 2 ^ 64 * (P / 2 ^ (64 * (m + 2)))) := by
  have e1 : P / 2 ^ (64 * (m + 1)) = P / 2 ^ (64 * m) / 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2
  have e2 : P / 2 ^ (64 * (m + 2)) = P / 2 ^ (64 * (m + 1)) / 2 ^ 64 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]; congr 2
  simp only [lv]
  rw [e2, e1]
  generalize P / 2 ^ (64 * m) = Q
  omega

theorem word (P m s : Nat) (hs : s ≤ 64) :
    P / 2 ^ (64 * m) / 2 ^ s % 2 ^ 64 = (lv P m / 2 ^ s + (lv P (m + 1) * 2 ^ (64 - s)) % 2 ^ 64) % 2 ^ 64 := by
  rw [lv_split P m, peel _ _ _ _ hs, Nat.add_mul_mod_self_left]

def limbAt (l : W8) : Nat → UInt64
  | 0 => l.l0
  | 1 => l.l1
  | 2 => l.l2
  | 3 => l.l3
  | 4 => l.l4
  | 5 => l.l5
  | 6 => l.l6
  | 7 => l.l7
  | _ => 0

theorem getl_some (l : W8) (i : UInt32) (h : i.toNat < 8) : getl l i = some (limbAt l i.toNat) := by
  have hc : i.toNat = 0 ∨ i.toNat = 1 ∨ i.toNat = 2 ∨ i.toNat = 3 ∨ i.toNat = 4 ∨ i.toNat = 5 ∨ i.toNat = 6 ∨
      i.toNat = 7 := by omega
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc <;>
    (have hi : i = UInt32.ofNat i.toNat := UInt32.ofNat_toNat.symm
     rw [hc] at hi; subst hi; rfl)

theorem w8v_lt (l : W8) : w8v l < 2 ^ 512 := by
  have := l.l0.toNat_lt; have := l.l1.toNat_lt; have := l.l2.toNat_lt; have := l.l3.toNat_lt
  have := l.l4.toNat_lt; have := l.l5.toNat_lt; have := l.l6.toNat_lt; have := l.l7.toNat_lt
  simp only [w8v]; omega

theorem limb_lv (l : W8) (m : Nat) (hm : m < 8) : (limbAt l m).toNat = lv (w8v l) m := by
  have := l.l0.toNat_lt; have := l.l1.toNat_lt; have := l.l2.toNat_lt; have := l.l3.toNat_lt
  have := l.l4.toNat_lt; have := l.l5.toNat_lt; have := l.l6.toNat_lt; have := l.l7.toNat_lt
  have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [limbAt, lv, w8v, Nat.reduceMul, Nat.reducePow]; omega)

theorem lv_high (l : W8) (m : Nat) (hm : 8 ≤ m) : lv (w8v l) m = 0 := by
  have h := w8v_lt l
  have : 2 ^ 512 ≤ 2 ^ (64 * m) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [lv]
  rw [Nat.div_eq_of_lt (by omega)]

theorem shr_toNat (x : UInt64) (s : UInt32) (hs : s.toNat < 64) : (x >>> s.toUInt64).toNat = x.toNat / 2 ^ s.toNat := by
  rw [UInt64.toNat_shiftRight, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hs, Nat.shiftRight_eq_div_pow]

theorem shl_toNat (y : UInt64) (s : UInt32) (hs : s.toNat < 64) :
    (y <<< s.toUInt64).toNat = y.toNat * 2 ^ s.toNat % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt hs, Nat.shiftLeft_eq]

theorem shword_spec (l : W8) (shift k lim1 lim2 : UInt32) (j : Nat) (hj : j ≤ 2) (hk : k.toNat = j)
    (h1 : lim1.toNat = 512 - 64 * j) (h2 : lim2.toNat = 448 - 64 * j) (hs1 : shift.toNat ≤ 512) :
    ∃ w, shword l shift k lim1 lim2 = some w ∧
      w.toNat = w8v l / 2 ^ (64 * (shift.toNat / 64 + j)) / 2 ^ (shift.toNat % 64) % 2 ^ 64 := by
  have hsm : (shift &&& 0x3F).toNat = shift.toNat % 64 := and63 shift
  have hsh := shr6 shift
  rw [word _ _ _ (by omega)]
  simp only [shword]
  by_cases c1 : shift < lim1
  · have c1' : shift.toNat < 512 - 64 * j := by rw [← h1]; exact UInt32.lt_iff_toNat_lt.mp c1
    have hidx : (k + (shift >>> (6 : UInt32))).toNat = j + shift.toNat / 64 := by
      rw [UInt32.toNat_add, hk, hsh]; simp; omega
    rw [ite_eq_left c1, getl_some l _ (by rw [hidx]; omega), obind]
    rw [hidx]
    by_cases c2 : (shift < lim2 && (shift &&& 0x3F) != 0) = true
    · have c2' : shift.toNat < 448 - 64 * j ∧ shift.toNat % 64 ≠ 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at c2
        refine ⟨by rw [← h2]; exact UInt32.lt_iff_toNat_lt.mp c2.1, ?_⟩
        intro h; apply c2.2; apply UInt32.toNat_inj.mp; rw [hsm, h]; rfl
      have hidx2 : (k + 1 + (shift >>> (6 : UInt32))).toNat = j + 1 + shift.toNat / 64 := by
        rw [UInt32.toNat_add, UInt32.toNat_add, hk, hsh]; simp; omega
      rw [ite_eq_left c2, getl_some l _ (by rw [hidx2]; omega), obind, hidx2, obind_pure]
      refine ⟨_, rfl, ?_⟩
      have hsub : (64 - (shift &&& 0x3F)).toNat = 64 - shift.toNat % 64 := by
        rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, hsm]; simp; omega), hsm]; rfl
      have hx := (limbAt l (j + shift.toNat / 64)).toNat_lt
      have hor := (limbAt l (j + shift.toNat / 64) >>> (shift &&& 0x3F).toUInt64 |||
        limbAt l (j + 1 + shift.toNat / 64) <<< (64 - (shift &&& 0x3F)).toUInt64).toNat_lt
      have hdis : ∀ x y : UInt64, (x >>> (shift &&& 0x3F).toUInt64 ||| y <<< (64 - (shift &&& 0x3F)).toUInt64).toNat =
          x.toNat / 2 ^ (shift.toNat % 64) + y.toNat * 2 ^ (64 - shift.toNat % 64) % 2 ^ 64 := by
        intro x y
        have hxl := x.toNat_lt
        rw [UInt64.toNat_or, shr_toNat _ _ (by rw [hsm]; omega), shl_toNat _ _ (by rw [hsub]; omega), hsm, hsub]
        apply or_low (64 - shift.toNat % 64)
        · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
            show 64 - shift.toNat % 64 + shift.toNat % 64 = 64 by omega]; exact hxl
        · rw [Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega))]; exact Nat.dvd_mul_left _ _
      rw [hdis] at hor ⊢
      rw [limb_lv l _ (by omega), limb_lv l _ (by omega)] at hor ⊢
      rw [show shift.toNat / 64 + j = j + shift.toNat / 64 by omega, show j + 1 + shift.toNat / 64 =
        j + shift.toNat / 64 + 1 by omega] at *
      rw [Nat.mod_eq_of_lt hor]
    · rw [ite_eq_right c2, obind_pure]
      refine ⟨_, rfl, ?_⟩
      have hx := (limbAt l (j + shift.toNat / 64)).toNat_lt
      rw [UInt64.or_zero, shr_toNat _ _ (by rw [hsm]; omega), hsm, limb_lv l _ (by omega)]
      rw [limb_lv l _ (by omega)] at hx
      have hz : lv (w8v l) (shift.toNat / 64 + j + 1) * 2 ^ (64 - shift.toNat % 64) % 2 ^ 64 = 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not] at c2
        by_cases c3 : shift.toNat < 448 - 64 * j
        · have : shift &&& 0x3F = 0 := c2 (by rw [UInt32.lt_iff_toNat_lt, h2]; exact c3)
          have h0 : shift.toNat % 64 = 0 := by rw [← hsm, this]; rfl
          rw [h0, Nat.sub_zero, Nat.mul_mod_left]
        · rw [lv_high l _ (by omega), Nat.zero_mul, Nat.zero_mod]
      rw [show shift.toNat / 64 + j = j + shift.toNat / 64 by omega] at hz ⊢
      rw [hz, Nat.add_zero, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
  · rw [ite_eq_right c1]
    refine ⟨_, rfl, ?_⟩
    have c1' : 512 - 64 * j ≤ shift.toNat := by
      rw [← h1]; exact UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp c1)
    rw [lv_high l _ (by omega), lv_high l _ (by omega)]
    simp

theorem div_split (P k s j : Nat) : P / 2 ^ (64 * k + s) / 2 ^ (64 * j) = P / 2 ^ (64 * (k + j)) / 2 ^ s := by
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.pow_add]
  congr 2
  omega

theorem sval_words (F : Nat) (hF : F < 2 ^ 256) (d0 d1 d2 d3 : UInt64) (h0 : d0.toNat = F / 2 ^ (64 * 0) % 2 ^ 64)
    (h1 : d1.toNat = F / 2 ^ (64 * 1) % 2 ^ 64) (h2 : d2.toNat = F / 2 ^ (64 * 2) % 2 ^ 64)
    (h3 : d3.toNat = F / 2 ^ (64 * 3) % 2 ^ 64) : sval ⟨d0, d1, d2, d3⟩ = F := by
  simp only [sval, h0, h1, h2, h3, Nat.reduceMul, Nat.reducePow]
  omega

theorem nsq_bound : (N - 1) * (N - 1) / 2 ^ 256 + 1 < N := by decide

theorem mul_shift_var_spec (chk : Bool) (a b : Sc) (shift : UInt32) (ha : sval a < N) (hb : sval b < N)
    (hs0 : 256 ≤ shift.toNat) (hs1 : shift.toNat ≤ 512) :
    ∃ r, mul_shift_var chk a b shift = some r ∧
      sval r = sval a * sval b / 2 ^ shift.toNat + sval a * sval b / 2 ^ (shift.toNat - 1) % 2 := by
  obtain ⟨l, hl, el⟩ := mul_512_spec chk a b
  have hsm : (shift &&& 0x3F).toNat = shift.toNat % 64 := and63 shift
  have hsh := shr6 shift
  have hshift : shift.toNat = 64 * (shift.toNat / 64) + shift.toNat % 64 := by omega
  obtain ⟨d0, hd0, ed0⟩ := shword_spec l shift 0 512 448 0 (by omega) rfl rfl rfl hs1
  obtain ⟨d1, hd1, ed1⟩ := shword_spec l shift 1 448 384 1 (by omega) rfl rfl rfl hs1
  obtain ⟨d2, hd2, ed2⟩ := shword_spec l shift 2 384 320 2 (by omega) rfl rfl rfl hs1
  have hd3 : ∃ d3, (if shift < 320 then do
      let x ← getl l ((3 : UInt32) + (shift >>> (6 : UInt32)))
      pure (x >>> (shift &&& 0x3F).toUInt64)
    else pure 0 : Option UInt64) = some d3 ∧
      d3.toNat = w8v l / 2 ^ (64 * (shift.toNat / 64 + 3)) / 2 ^ (shift.toNat % 64) % 2 ^ 64 := by
    rw [word _ _ _ (by omega), lv_high l (shift.toNat / 64 + 3 + 1) (by omega), Nat.zero_mul, Nat.zero_mod,
      Nat.add_zero]
    by_cases c : shift < 320
    · have c' : shift.toNat < 320 := UInt32.lt_iff_toNat_lt.mp c
      have hidx : ((3 : UInt32) + (shift >>> (6 : UInt32))).toNat = shift.toNat / 64 + 3 := by
        rw [UInt32.toNat_add, hsh]; simp; omega
      rw [ite_eq_left c, getl_some l _ (by rw [hidx]; omega), obind, hidx]
      refine ⟨_, rfl, ?_⟩
      have hx := (limbAt l (shift.toNat / 64 + 3)).toNat_lt
      rw [shr_toNat _ _ (by rw [hsm]; omega), hsm, limb_lv l _ (by omega)]
      rw [limb_lv l _ (by omega)] at hx
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)]
    · rw [ite_eq_right c]
      refine ⟨_, rfl, ?_⟩
      have c' : 320 ≤ shift.toNat := UInt32.le_iff_toNat_le.mp (UInt32.not_lt.mp c)
      rw [lv_high l _ (by omega)]
      simp
  obtain ⟨d3, hd3, ed3⟩ := hd3
  have hF : w8v l / 2 ^ shift.toNat < 2 ^ 256 := by
    have hw := w8v_lt l
    have h1 : w8v l / 2 ^ shift.toNat ≤ w8v l / 2 ^ 256 := Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hs0)
      (Nat.two_pow_pos _)
    have h2 : w8v l / 2 ^ 256 < 2 ^ 256 := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]; exact hw
    omega
  have hsv : sval ⟨d0, d1, d2, d3⟩ = w8v l / 2 ^ shift.toNat := by
    apply sval_words _ hF
    · rw [ed0, ← div_split, ← hshift]
    · rw [ed1, ← div_split, ← hshift]
    · rw [ed2, ← div_split, ← hshift]
    · rw [ed3, ← div_split, ← hshift]
  have hm1 : ((shift - 1) >>> 6).toNat = (shift.toNat - 1) / 64 := by
    rw [shr6, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  have ht : ((shift - 1) &&& 0x3f).toNat = (shift.toNat - 1) % 64 := by
    rw [and63, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; simp; omega)]; simp
  have hbit : (((limbAt l ((shift.toNat - 1) / 64)) >>> ((shift - 1) &&& 0x3f).toUInt64) &&& 1).toNat =
      w8v l / 2 ^ (shift.toNat - 1) % 2 := by
    rw [UInt64.toNat_and, shr_toNat _ _ (by rw [ht]; omega), ht, limb_lv l _ (by omega)]
    simp only [UInt64.toNat_one]
    rw [land_one]
    have e : 2 ^ (shift.toNat - 1) = 2 ^ (64 * ((shift.toNat - 1) / 64)) * 2 ^ ((shift.toNat - 1) % 64) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [e, ← Nat.div_div_eq_div_mul, lv_split, bits_lemma _ _ _ 1 (by omega)]
  have hb01 : w8v l / 2 ^ (shift.toNat - 1) % 2 = 0 ∨ w8v l / 2 ^ (shift.toNat - 1) % 2 = 1 := by omega
  have hab : sval a * sval b ≤ (N - 1) * (N - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hFN : w8v l / 2 ^ shift.toNat + 1 < N := by
    have : w8v l / 2 ^ shift.toNat ≤ (N - 1) * (N - 1) / 2 ^ 256 :=
      Nat.le_trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hs0) (Nat.two_pow_pos _))
        (Nat.div_le_div_right (by rw [el]; exact hab))
    have := nsq_bound
    omega
  have hfl : ((w8v l / 2 ^ (shift.toNat - 1) % 2 : Nat) : Int) = 0 ∨ ((w8v l / 2 ^ (shift.toNat - 1) % 2 : Nat) : Int) = 1 := by
    omega
  obtain ⟨r, hr, er⟩ := cadd_bit_spec chk ⟨d0, d1, d2, d3⟩ 0 _ (by rw [hsv]; omega) (by decide) hfl
    (by rw [hsv]; split <;> simp <;> omega)
  have hrl : sval r < N := by rw [er, hsv]; split <;> simp <;> omega
  simp only [mul_shift_var]
  have hge : decide (shift ≥ 256) = true := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt32.le_iff_toNat_le]; simp; omega
  rw [sv_bind chk a _ ha, sv_bind chk b _ hb, vbind _ hge, hl, obind, hd0, obind, hd1, obind, hd2, obind, hd3, obind,
    getl_some l _ (by rw [hm1]; omega), obind, hm1]
  rw [UInt64.toNat_and] at hbit
  have hbit' : ((limbAt l ((shift.toNat - 1) / 64) >>> ((shift - 1) &&& 0x3f).toUInt64) &&& 1).toNat =
      w8v l / 2 ^ (shift.toNat - 1) % 2 := by rw [UInt64.toNat_and]; exact hbit
  rw [hbit', hr, obind, sv_bind chk r _ hrl]
  refine ⟨r, rfl, ?_⟩
  rw [er, hsv, ← el]
  rcases hb01 with h | h <;> simp [h]

end Scalar
