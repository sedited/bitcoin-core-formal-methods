import Wnaf.Loop
import Wnaf.Setup
import Scalar.Ops

namespace Wnaf

open Scalar Modinv

def sgnval (a : Sc) : Int := if 2 ^ 255 ≤ sval a then (sval a : Int) - N else sval a

def absval (a : Sc) : Nat := if 2 ^ 255 ≤ sval a then N - sval a else sval a

theorem hi_bit (a : Sc) (ha : sval a < N) : (sval a / 2 ^ 255 % 2 = 1 ↔ 2 ^ 255 ≤ sval a) := by
  have hN : N < 2 ^ 256 := by decide
  have hq : sval a / 2 ^ 255 < 2 := by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  constructor
  · intro h; have : 1 ≤ sval a / 2 ^ 255 := by omega
    exact (Nat.le_div_iff_mul_le (by decide)).mp this |> fun h => by omega
  · intro h; have : 1 ≤ sval a / 2 ^ 255 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    omega

def wtail (chk : Bool) (s : Sc) (st : WSt) : Option ((Nat → Int) × Int) := do
  if chk then do
    vcheck chk (st.carry == 0)
    verify_tail chk s (257 - st.bit.toNat) st.bit
  else pure ()
  let r ← i32 (st.last + 1)
  pure (st.wnaf, r)

theorem ecmult_wnaf_spec (chk : Bool) (wnaf0 : Nat → Int) (len w : Nat) (a : Sc) (ha : sval a < N)
    (hlen1 : 1 ≤ len) (hlen : len ≤ 256) (hw2 : 2 ≤ w) (hw30 : w ≤ 30)
    (hfit : absval a < 2 ^ (len - 1)) :
    ∃ d ret, ecmult_wnaf chk wnaf0 len a w = some (d, ret) ∧
      wsum d len = sgnval a ∧
      (∀ i : Nat, i < len → d i ≠ 0 → Digit w (d i)) ∧
      (∀ i j : Nat, i < j → j < len → d i ≠ 0 → d j ≠ 0 → i + w ≤ j) ∧
      0 ≤ ret ∧ ret ≤ len ∧ (∀ i : Nat, ret ≤ i → i < len → d i = 0) ∧
      (0 < ret → d (ret - 1).toNat ≠ 0) := by
  obtain ⟨z, hz, ez⟩ := init_zero len wnaf0 (by omega) (by omega)
  have hhi := hi_bit a ha
  have hu255 : (UInt32.ofInt 255).toNat = 255 := by decide
  obtain ⟨hb, hbx, ehb⟩ := get_bits_limb32_spec chk a (UInt32.ofInt 255) 1 ha (by decide) (by decide)
    (by rw [hu255]; decide) (by rw [hu255]; decide)
  rw [hu255] at ehb
  replace ehb : hb.toNat = sval a / 2 ^ 255 % 2 := by rw [ehb]; rfl
  have hpre : ∀ (s : Sc) (sign : Int) (v : Nat), sval s = v → (sign = 1 ∨ sign = -1) →
      sign * (v : Int) = sgnval a →
      ∃ d ret, (wloop chk len w s sign (len + 1) ⟨z, 0, 0, -1⟩ >>= wtail chk s) = some (d, ret) ∧
        wsum d len = sgnval a ∧
        (∀ i : Nat, i < len → d i ≠ 0 → Digit w (d i)) ∧
        (∀ i j : Nat, i < j → j < len → d i ≠ 0 → d j ≠ 0 → i + w ≤ j) ∧
        0 ≤ ret ∧ ret ≤ len ∧ (∀ i : Nat, ret ≤ i → i < len → d i = 0) ∧
        (0 < ret → d (ret - 1).toNat ≠ 0) := by
    intro s sign v hsv hsg hval
    have hvlt : v < 2 ^ (len - 1) := by
      simp only [absval, sgnval] at hfit hval
      split at hfit <;> split at hval <;> rcases hsg with h | h <;> rw [h] at hval <;> omega
    have hvN : v < N := by
      have : (2 : Nat) ^ (len - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by decide) (by omega)
      have : (2 : Nat) ^ 255 < N := by decide
      omega
    have C : Ctx len w v s := ⟨hsv, hvN, hlen1, hlen, hw2, hw30, hvlt⟩
    obtain ⟨st, hst, hI, hbit, hcar⟩ := loop_spec chk len w v s sign C (len + 1) ⟨z, 0, 0, -1⟩
      (init_inv len w v sign hsg z ez) (by simp; omega) (by intro h; rfl)
    have hss : sign * sign = 1 := by rcases hsg with h | h <;> rw [h] <;> decide
    refine ⟨st.wnaf, st.last + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [hst, Option.bind_eq_bind, Option.bind_some, wtail]
      have hvt : chk = true → verify_tail chk s (257 - st.bit.toNat) st.bit = some () := by
        intro _
        have hfit' : sval s < 2 ^ len := by
          rw [hsv]; exact Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) (by omega))
        have hb1 := hI.bitle
        exact verify_tail_ok chk s (hsv ▸ hvN) len hfit' _ _ (by omega) (by omega) (by omega)
      have hlast := hI.lastlt
      have hlastm := hI.lastm
      cases chk
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [i32_ok' _ (by omega) (by omega)]; rfl
      · simp only [↓reduceIte, vcheck, hcar, hvt rfl, Option.bind_some]
        rw [i32_ok' _ (by omega) (by omega)]; rfl
    · have hrec := hI.recon
      rw [hbit, hcar] at hrec
      simp only [Int.toNat_natCast, Int.zero_mul, Int.add_zero] at hrec
      have hvm : v % 2 ^ len = v := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hvm] at hrec
      rw [← hval, ← hrec]; grind
    · intro i hi hnz
      have hd := hI.digits i (by rw [hbit]; exact_mod_cast hi) hnz
      rcases hsg with h | h
      · rw [h, Int.one_mul] at hd; exact hd
      · rw [h] at hd; obtain ⟨h1, h2, h3⟩ := hd; exact ⟨by omega, by omega, by omega⟩
    · intro i j hij hj hi hjn
      exact hI.spaced i j hij (by rw [hbit]; exact_mod_cast hj) hi hjn
    · have := hI.lastm; omega
    · have := hI.lastlt; rw [hbit] at this; omega
    · intro i h1 h2
      exact hI.above i (by omega) (by exact_mod_cast h2)
    · intro h
      have hl0 : 0 ≤ st.last := by omega
      have := hI.lastnz hl0
      rwa [show (st.last + 1 - 1).toNat = st.last.toNat by omega]
  simp only [ecmult_wnaf, vcheck]
  have hlenc : (0 ≤ (len : Int) && (len : Int) ≤ 256) = true := by simp; omega
  have hwc : (2 ≤ (w : Int) && (w : Int) ≤ 31) = true := by simp; omega
  simp only [Int.toNat_natCast] at hz
  have h255 : UInt32.ofInt 255 = 255 := by decide
  rw [h255] at hbx
  simp only [hlenc, hwc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
    Option.bind_some, Int.toNat_natCast]
  rw [hz, Option.bind_some, hbx, Option.bind_some]
  by_cases hh : 2 ^ 255 ≤ sval a
  · have h1 : hb.toNat = 1 := by rw [ehb]; exact hhi.mpr hh
    simp only [h1, ite_true]
    obtain ⟨s, hs, es⟩ := negate_spec chk a ha
    rw [hs, Option.bind_some]
    have hapos : 0 < sval a := by omega
    have hsv : sval s = N - sval a := by rw [es]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨d, ret, h, rest⟩ := hpre s (-1) (N - sval a) hsv (Or.inr rfl)
      (by simp only [sgnval, hh, ite_true]; omega)
    exact ⟨d, ret, h, rest⟩
  · have h0 : hb.toNat ≠ 1 := by rw [ehb]; exact fun e => hh (hhi.mp e)
    simp only [h0, ite_false]
    obtain ⟨d, ret, h, rest⟩ := hpre a 1 (sval a) rfl (Or.inl rfl)
      (by simp only [sgnval, hh, ite_false]; omega)
    exact ⟨d, ret, h, rest⟩

end Wnaf
