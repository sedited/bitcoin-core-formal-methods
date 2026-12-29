import Scalar.Impl
import Field.Conv
import Prime.Cert

namespace Scalar

open Modinv Divsteps Field

def N : Nat := 115792089237316195423570985008687907852837564279074904382605163141518161494337

def sval (a : Sc) : Nat := a.d0.toNat + 2 ^ 64 * a.d1.toNat + 2 ^ 128 * a.d2.toNat + 2 ^ 192 * a.d3.toNat

theorem co_key : ∀ c1 c2 c3 c4 c5 c6 : Bool,
    (((0 : Int32) ||| (b2i c3 &&& ~~~((0 ||| b2i c1) ||| b2i c2))) |||
      (b2i c5 &&& ~~~(((0 ||| b2i c1) ||| b2i c2) ||| b2i c4))) |||
      (b2i c6 &&& ~~~(((0 ||| b2i c1) ||| b2i c2) ||| b2i c4)) =
    if (!c1 && !c2 && (c3 || (!c4 && (c5 || c6)))) = true then 1 else 0 := by
  decide

theorem check_overflow_eq (a : Sc) : check_overflow a = if N ≤ sval a then 1 else 0 := by
  simp only [check_overflow]
  rw [co_key]
  have := a.d0.toNat_lt
  have := a.d1.toNat_lt
  have := a.d2.toNat_lt
  have := a.d3.toNat_lt
  congr 1
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, N_0, N_1, N_2, N_3, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod, N, sval,
    gt_iff_lt, ge_iff_le]
  apply propext
  omega

theorem scalar_verify_ok (chk : Bool) (a : Sc) (h : sval a < N) : scalar_verify chk a = some () := by
  simp only [scalar_verify, check_overflow_eq]
  rw [ite_eq_right (by omega)]
  exact vcheck_ok rfl

theorem to_signed62_spec (chk : Bool) (a : Sc) (h : sval a < N) :
    ∃ s, to_signed62 chk a = some s ∧ Limbs s ∧ Modinv.val s = (sval a : Int) := by
  have := a.d0.toNat_lt
  have := a.d1.toNat_lt
  have := a.d2.toNat_lt
  have := a.d3.toNat_lt
  have e0 : (a.d0 &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat = a.d0.toNat % 2 ^ 62 := by
    msimp; simp only [land_m62]
  have e1 : ((a.d0 >>> 62 ||| a.d1 <<< 2) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.d0.toNat / 2 ^ 62 + (a.d1.toNat % 2 ^ 60) * 2 ^ 2 := by
    msimp
    rw [or_low 2 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e2 : ((a.d1 >>> 60 ||| a.d2 <<< 4) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.d1.toNat / 2 ^ 60 + (a.d2.toNat % 2 ^ 58) * 2 ^ 4 := by
    msimp
    rw [or_low 4 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e3 : ((a.d2 >>> 58 ||| a.d3 <<< 6) &&& (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toNat =
      a.d2.toNat / 2 ^ 58 + (a.d3.toNat % 2 ^ 56) * 2 ^ 6 := by
    msimp
    rw [or_low 6 (by omega) (by omega)]
    simp only [land_m62]
    omega
  have e4 : (a.d3 >>> 56).toNat = a.d3.toNat / 2 ^ 56 := by msimp
  simp only [Scalar.to_signed62]
  rw [scalar_verify_ok chk a h, obind]
  refine ⟨_, rfl, ?_⟩
  simp only [Limbs, L62, Modinv.val, sval]
  rw [u64_toInt _ (by rw [e0]; omega), u64_toInt _ (by rw [e1]; omega), u64_toInt _ (by rw [e2]; omega),
    u64_toInt _ (by rw [e3]; omega), u64_toInt _ (by rw [e4]; omega), e0, e1, e2, e3, e4]
  omega

theorem from_signed62_spec (chk : Bool) (s : S62) (hl : Low s) (h4 : N62 s.v4) (h0 : 0 ≤ Modinv.val s)
    (h1 : Modinv.val s < N) :
    ∃ o, Scalar.from_signed62 chk s = some o ∧ (sval o : Int) = Modinv.val s := by
  obtain ⟨⟨c0, d0⟩, ⟨c1, d1⟩, ⟨c2, d2⟩, ⟨c3, d3⟩⟩ := hl
  obtain ⟨c4, d4⟩ := h4
  have hN : (N : Int) < 2 ^ 256 := by decide
  have v4 : s.v4.toInt < 2 ^ 8 := by simp only [Modinv.val] at h1; omega
  have e0 := i64_toNat s.v0 c0
  have e1 := i64_toNat s.v1 c1
  have e2 := i64_toNat s.v2 c2
  have e3 := i64_toNat s.v3 c3
  have e4 := i64_toNat s.v4 c4
  have hv : sval ⟨s.v0.toUInt64 ||| s.v1.toUInt64 <<< 62, s.v1.toUInt64 >>> 2 ||| s.v2.toUInt64 <<< 60,
      s.v2.toUInt64 >>> 4 ||| s.v3.toUInt64 <<< 58, s.v3.toUInt64 >>> 6 ||| s.v4.toUInt64 <<< 56⟩ =
      (Modinv.val s).toNat := by
    simp only [sval, Modinv.val]
    msimp
    rw [e0, e1, e2, e3, e4]
    simp (disch := omega) only [or_low 62, or_low 60, or_low 58, or_low 56]
    omega
  simp only [Scalar.from_signed62]
  rw [vbind _ (by rw [u64_beq]; msimp; rw [e0]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e1]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e2]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e3]; simp only [decide_eq_true_eq]; omega),
    vbind _ (by rw [u64_beq]; msimp; rw [e4]; simp only [decide_eq_true_eq]; omega)]
  rw [scalar_verify_ok chk _ (by rw [hv]; omega), obind]
  exact ⟨_, rfl, by rw [hv]; omega⟩

theorem modinfo_scalar_ok : MI const_modinfo_scalar ∧ Modinv.val const_modinfo_scalar.modulus = (N : Int) := by
  refine ⟨⟨by simp only [Limbs, L62]; decide, by decide, by decide, by decide⟩, by decide⟩

theorem modulus_scalar_odd : Modinv.val const_modinfo_scalar.modulus % 2 = 1 := M_odd modinfo_scalar_ok.1

theorem gcd_one_N (y : Nat) (h0 : 0 < y) (h1 : y < N) : Int.gcd (y : Int) (N : Int) = 1 := by
  rw [Int.gcd_natCast_natCast]
  have hp := Prime.prime_n
  rcases hp.2 (Nat.gcd y N) (Nat.gcd_dvd_right _ _) with h | h
  · exact h
  · have := Nat.gcd_dvd_left y N
    rw [h] at this
    have := Nat.le_of_dvd h0 this
    simp only [N] at h1
    omega

theorem is_zero_ok (chk : Bool) (a : Sc) (h : sval a < N) : is_zero chk a = some (decide (sval a = 0)) := by
  simp only [is_zero]
  rw [scalar_verify_ok chk a h, obind]
  simp only [u64_beq, UInt64.toNat_or, Nat.or_eq_zero_iff, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  simp only [pure, Option.some.injEq, decide_eq_decide]
  simp only [sval]
  omega

theorem obind_pure {α β : Type} (a : α) (f : α → Option β) : (pure a >>= f) = f a := rfl

theorem inv_core (chk : Bool) (x : Sc) (hx : sval x < N) (s : S62) (hsv : Modinv.val s = (sval x : Int))
    (k : S62 → Option S62)
    (hk0 : Modinv.val s = 0 → k s = some ⟨0, 0, 0, 0, 0⟩)
    (hk1 : 0 < Modinv.val s → ∃ r, k s = some r ∧
      (Modinv.val r * Modinv.val s) % Modinv.val const_modinfo_scalar.modulus = 1 ∧
      0 ≤ Modinv.val r ∧ Modinv.val r < Modinv.val const_modinfo_scalar.modulus ∧ Low r ∧ N62 r.v4) :
    ∃ m r, k s = some m ∧ Scalar.from_signed62 chk m = some r ∧ sval r < N ∧
      (sval r * sval x) % N = (if sval x = 0 then 0 else 1) ∧ (sval r = 0 ↔ sval x = 0) := by
  obtain ⟨hmi, hM⟩ := modinfo_scalar_ok
  by_cases hz : sval x = 0
  · obtain ⟨o, ho, hov⟩ := from_signed62_spec chk ⟨0, 0, 0, 0, 0⟩ low_zero.1 low_zero.2 (by decide) (by decide)
    have : Modinv.val (⟨0, 0, 0, 0, 0⟩ : S62) = 0 := by decide
    refine ⟨_, o, hk0 (by rw [hsv, hz]; rfl), ho, by omega, ?_, by omega⟩
    rw [ite_eq_left hz, hz, Nat.mul_zero, Nat.zero_mod]
  · obtain ⟨r, hr, hinv, hr0, hr1, hlow, h4⟩ := hk1 (by rw [hsv]; omega)
    rw [hM] at hr1 hinv
    obtain ⟨o, ho, hov⟩ := from_signed62_spec chk r hlow h4 hr0 hr1
    rw [hsv, ← hov] at hinv
    have hn : (sval o * sval x) % N = 1 := by exact_mod_cast hinv
    refine ⟨r, o, hr, ho, by omega, by rw [ite_eq_right hz, hn], ?_⟩
    constructor
    · intro h; rw [h, Nat.zero_mul, Nat.zero_mod] at hn; exact absurd hn (by decide)
    · intro h; exact absurd h hz

theorem inverse_spec (chk : Bool) (x : Sc) (hx : sval x < N)
    (hconv : (hstate (N : Int) (sval x : Int) 590).g = 0) :
    ∃ r, inverse chk x = some r ∧ sval r < N ∧ (sval r * sval x) % N = (if sval x = 0 then 0 else 1) := by
  obtain ⟨hmi, hM⟩ := modinfo_scalar_ok
  obtain ⟨s, hs, hl, hsv⟩ := to_signed62_spec chk x hx
  obtain ⟨m, r, hm, hr, hrv, hrz, hiff⟩ := inv_core chk x hx s hsv (fun s => modinv64 chk s const_modinfo_scalar)
    (fun h0 => modinv64_zero chk _ _ hmi hl h0)
    (fun hpos => modinv64_spec chk _ _ hmi hl (by omega) (by rw [hM, hsv]; omega) (by rw [hM, hsv]; exact hconv)
      (by rw [hM, hsv]; exact gcd_one_N _ (by rw [hsv] at hpos; omega) hx))
  refine ⟨r, ?_, hrv, hrz⟩
  cases chk
  · simp only [inverse, Bool.false_eq_true, ↓reduceIte]
    rw [obind_pure, scalar_verify_ok false x hx, obind, hs, obind, hm, obind, hr, obind, scalar_verify_ok false r hrv,
      obind]
    rfl
  · simp only [inverse, ↓reduceIte]
    rw [is_zero_ok true x hx, obind, scalar_verify_ok true x hx, obind, hs, obind, hm, obind, hr, obind,
      scalar_verify_ok true r hrv, obind, is_zero_ok true r hrv, obind, vbind _ (by simp [hiff])]
    rfl

theorem inverse_var_spec (chk : Bool) (fuel : Nat) (hfuel : 12 ≤ fuel) (x : Sc) (hx : sval x < N)
    (hconv : (vstate (-1) (N : Int) (sval x : Int) 724).g = 0) :
    ∃ r, inverse_var chk fuel x = some r ∧ sval r < N ∧ (sval r * sval x) % N = (if sval x = 0 then 0 else 1) := by
  obtain ⟨hmi, hM⟩ := modinfo_scalar_ok
  obtain ⟨s, hs, hl, hsv⟩ := to_signed62_spec chk x hx
  obtain ⟨m, r, hm, hr, hrv, hrz, hiff⟩ := inv_core chk x hx s hsv (fun s => modinv64_var chk fuel s const_modinfo_scalar)
    (fun h0 => modinv64_var_zero chk fuel (by omega) _ _ hmi hl h0)
    (fun hpos => modinv64_var_spec chk fuel hfuel _ _ hmi hl (by omega) (by rw [hM, hsv]; omega)
      (by rw [hM, hsv]; exact hconv) (by rw [hM, hsv]; exact gcd_one_N _ (by rw [hsv] at hpos; omega) hx))
  refine ⟨r, ?_, hrv, hrz⟩
  cases chk
  · simp only [inverse_var, Bool.false_eq_true, ↓reduceIte]
    rw [obind_pure, scalar_verify_ok false x hx, obind, hs, obind, hm, obind, hr, obind, scalar_verify_ok false r hrv,
      obind]
    rfl
  · simp only [inverse_var, ↓reduceIte]
    rw [is_zero_ok true x hx, obind, scalar_verify_ok true x hx, obind, hs, obind, hm, obind, hr, obind,
      scalar_verify_ok true r hrv, obind, is_zero_ok true r hrv, obind, vbind _ (by simp [hiff])]
    rfl

end Scalar
