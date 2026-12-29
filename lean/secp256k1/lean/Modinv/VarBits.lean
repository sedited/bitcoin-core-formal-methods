import Modinv.VarImpl
import Modinv.Prim

namespace Modinv

def R64 (x : UInt64) (X : Int) : Prop := (x.toNat : Int) = X % 2 ^ 64

theorem r64_self (x : UInt64) : R64 x x.toNat := by
  unfold R64; have := x.toNat_lt; omega

theorem natCast_mod64 (n : Nat) : ((n % 2 ^ 64 : Nat) : Int) = (n : Int) % 2 ^ 64 := by omega

theorem r64_add {a b : UInt64} {A B : Int} (ha : R64 a A) (hb : R64 b B) : R64 (a + b) (A + B) := by
  unfold R64 at *
  rw [UInt64.toNat_add]
  omega

theorem r64_mul {a b : UInt64} {A B : Int} (ha : R64 a A) (hb : R64 b B) : R64 (a * b) (A * B) := by
  unfold R64 at *
  rw [UInt64.toNat_mul, natCast_mod64, Int.natCast_mul, ha, hb, ← Int.mul_emod]

theorem r64_sub {a b : UInt64} {A B : Int} (ha : R64 a A) (hb : R64 b B) : R64 (a - b) (A - B) := by
  unfold R64 at *
  rw [UInt64.toNat_sub]
  have := b.toNat_lt
  omega

theorem r64_neg {a : UInt64} {A : Int} (ha : R64 a A) : R64 (-a) (-A) := by
  unfold R64 at *
  rw [UInt64.toNat_neg]
  have := a.toNat_lt
  simp only [UInt64.size]
  omega

theorem r64_lit (n : Nat) : R64 (OfNat.ofNat n) n := by
  unfold R64; rw [UInt64.toNat_ofNat]; omega

theorem r64_ofNat (n : Nat) : R64 (UInt64.ofNat n) n := by
  unfold R64; rw [UInt64.toNat_ofNat']; omega

theorem r64_congr {a : UInt64} {A B : Int} (ha : R64 a A) (h : (2 : Int) ^ 64 ∣ A - B) : R64 a B := by
  unfold R64 at *
  rw [ha]
  obtain ⟨c, hc⟩ := h
  omega

theorem r64_dvd {a : UInt64} {A : Int} (ha : R64 a A) : (2 : Int) ^ 64 ∣ (a.toNat : Int) - A := by
  unfold R64 at ha
  exact ⟨-(A / 2 ^ 64), by omega⟩

theorem r64_toInt64 {a : UInt64} {A : Int} (ha : R64 a A) (h1 : -2 ^ 63 ≤ A) (h2 : A < 2 ^ 63) : a.toInt64.toInt = A := by
  unfold R64 at ha
  rw [toInt_toInt64]
  split <;> omega

theorem r64_eq {a b : UInt64} {A : Int} (ha : R64 a A) (hb : R64 b A) : a = b := by
  unfold R64 at *
  apply UInt64.toNat_inj.mp
  omega

theorem pow_dvd_pow_int {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ∣ 2 ^ b :=
  ⟨2 ^ (b - a), by rw [← Int.pow_add]; congr 1; omega⟩

theorem dvd_of_r64 {m : Nat} (hm : m ≤ 64) {a : UInt64} {A : Int} (ha : R64 a A) :
    (2 : Int) ^ m ∣ (a.toNat : Int) - A :=
  Int.dvd_trans (pow_dvd_pow_int hm) (r64_dvd ha)

theorem toNat_shl (x : UInt64) (z : Nat) (hz : z < 64) : (x <<< z.toUInt64).toNat = x.toNat * 2 ^ z % 2 ^ 64 := by
  rw [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq]
  congr 3
  simp [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

theorem toNat_shr (x : UInt64) (z : Nat) (hz : z < 64) : (x >>> z.toUInt64).toNat = x.toNat / 2 ^ z := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  congr 2
  simp [Nat.toUInt64, UInt64.toNat_ofNat']
  omega

theorem r64_shl {x : UInt64} {X : Int} (hx : R64 x X) (z : Nat) (hz : z < 64) : R64 (x <<< z.toUInt64) (2 ^ z * X) := by
  unfold R64 at *
  rw [toNat_shl x z hz, natCast_mod64, Int.natCast_mul, hx, Int.natCast_pow, Int.mul_comm, Int.mul_emod,
    Int.emod_emod, ← Int.mul_emod]
  rfl

theorem shl_mul (x : UInt64) (z : Nat) (hz : z < 64) : x <<< z.toUInt64 = x * UInt64.ofNat (2 ^ z) := by
  apply UInt64.toNat_inj.mp
  rw [toNat_shl x z hz, UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mul_mod_mod]

theorem shr_mul (x : UInt64) (z : Nat) (hz : z < 64) (h : 2 ^ z ∣ x.toNat) :
    (x >>> z.toUInt64) * UInt64.ofNat (2 ^ z) = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, toNat_shr x z hz, UInt64.toNat_ofNat', Nat.mul_mod_mod, Nat.div_mul_cancel h]
  exact Nat.mod_eq_of_lt x.toNat_lt

theorem ofNat_pow_mul (a b : Nat) : UInt64.ofNat (2 ^ a) * UInt64.ofNat (2 ^ b) = UInt64.ofNat (2 ^ (a + b)) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mul_mod,
    Nat.mul_mod_mod, ← Nat.pow_add]

theorem dvd_shr {m z : Nat} (hzm : z ≤ m) (hz : z < 64) {x : UInt64} {X : Int} (h : (2 : Int) ^ m ∣ (x.toNat : Int) - X)
    (hx : 2 ^ z ∣ x.toNat) : (2 : Int) ^ (m - z) ∣ ((x >>> z.toUInt64).toNat : Int) - X / 2 ^ z ∧
      (2 : Int) ^ z ∣ X := by
  rw [toNat_shr x z hz]
  obtain ⟨a, ha⟩ := hx
  obtain ⟨c, hc⟩ := h
  have hp : (2 : Int) ^ m = 2 ^ z * 2 ^ (m - z) := by rw [← Int.pow_add]; congr 1; omega
  have hP : (0 : Int) < 2 ^ z := Int.pow_pos (by decide)
  have hX : X = 2 ^ z * ((a : Int) - 2 ^ (m - z) * c) := by
    rw [ha] at hc; push_cast at hc; rw [hp] at hc; grind
  rw [ha, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (by simp))]
  refine ⟨⟨c, ?_⟩, ⟨_, hX⟩⟩
  rw [hX, Int.mul_ediv_cancel_left _ (by omega)]
  omega

theorem ctzN_spec : ∀ n y, 0 < y → y < 2 ^ n →
    2 ^ ctzN n y ∣ y ∧ (y / 2 ^ ctzN n y) % 2 = 1 ∧ ctzN n y < n := by
  intro n
  induction n with
  | zero => intro y h1 h2; simp at h2; omega
  | succ n ih =>
    intro y h1 h2
    unfold ctzN
    split
    · rename_i h; simp; omega
    · rename_i h
      have h3 : 0 < y / 2 := by omega
      have h4 : y / 2 < 2 ^ n := by rw [Nat.pow_succ] at h2; omega
      obtain ⟨a, b, c⟩ := ih (y / 2) h3 h4
      refine ⟨?_, ?_, by omega⟩
      · rw [Nat.pow_succ]
        obtain ⟨k, hk⟩ := a
        exact ⟨k, by rw [Nat.mul_assoc, Nat.mul_left_comm, ← hk]; omega⟩
      · rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
        exact b

theorem sentinel_bits : ∀ i : Fin 63, 1 ≤ i.val →
    (((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.val.toUInt64).toNat % 2 ^ i.val = 0 ∧
    (((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.val.toUInt64).toNat / 2 ^ i.val) % 2 = 1) := by decide

theorem mask_bits : ∀ l : Fin 63, 1 ≤ l.val →
    (((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - l.val).toUInt64) &&& 63).toNat = 2 ^ (min l.val 6) - 1 ∧
    (((0xFFFFFFFFFFFFFFFF : UInt64) >>> (64 - l.val).toUInt64) &&& 15).toNat = 2 ^ (min l.val 4) - 1 := by decide

theorem inv16 : ∀ r : Fin 16, r.val % 2 = 1 → (r.val * (r.val + 2 * (((r.val + 1) % 8) &&& 4))) % 16 = 1 := by
  decide

theorem or_odd (a : Nat) : (a ||| 1) % 2 = 1 := by
  have h := @Nat.or_mod_two_pow a 1 1
  simp only [Nat.pow_one] at h
  rw [h]
  rcases Nat.mod_two_eq_zero_or_one a with e | e <;> rw [e] <;> decide

theorem ctz_sent (g : UInt64) (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 62) :
    (g ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.toUInt64)) ≠ 0 ∧
    ctzN 64 (g ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.toUInt64)).toNat ≤ i ∧
    2 ^ ctzN 64 (g ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.toUInt64)).toNat ∣ g.toNat ∧
    (ctzN 64 (g ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.toUInt64)).toNat < i →
      (g.toNat / 2 ^ ctzN 64 (g ||| ((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.toUInt64)).toNat) % 2 = 1) := by
  obtain ⟨s1, s2⟩ := sentinel_bits ⟨i, by omega⟩ hi1
  simp only at s1 s2
  generalize ((0xFFFFFFFFFFFFFFFF : UInt64) <<< i.toUInt64) = s at *
  have hy1 : (g ||| s).toNat % 2 ^ i = g.toNat % 2 ^ i := by
    rw [UInt64.toNat_or, Nat.or_mod_two_pow, s1, Nat.or_zero]
  have hy2 : ((g ||| s).toNat / 2 ^ i) % 2 = 1 := by
    rw [UInt64.toNat_or, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib]
    have h := @Nat.or_mod_two_pow (g.toNat >>> i) (s.toNat >>> i) 1
    simp only [Nat.pow_one] at h
    rw [h, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, s2]
    rcases Nat.mod_two_eq_zero_or_one (g.toNat / 2 ^ i) with e | e <;> rw [e] <;> decide
  generalize (g ||| s) = y at *
  have hy0 : 0 < y.toNat := by
    rcases Nat.eq_zero_or_pos y.toNat with h | h
    · rw [h] at hy2; simp at hy2
    · exact h
  obtain ⟨c1, c2, c3⟩ := ctzN_spec 64 y.toNat hy0 y.toNat_lt
  generalize ctzN 64 y.toNat = z at *
  have hz : z ≤ i := by
    refine Nat.le_of_not_lt (fun hc => ?_)
    have : 2 ^ (i + 1) ∣ y.toNat := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) c1
    obtain ⟨k, hk⟩ := this
    rw [hk, Nat.pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (by simp))] at hy2
    omega
  have hzi : 2 ^ z ∣ 2 ^ i := Nat.pow_dvd_pow 2 hz
  refine ⟨fun h => by rw [h] at hy0; simp at hy0, hz, ?_, ?_⟩
  · have h1 : 2 ^ z ∣ y.toNat % 2 ^ i := (Nat.dvd_mod_iff hzi).mpr c1
    rw [hy1] at h1
    exact (Nat.dvd_mod_iff hzi).mp h1
  · intro hlt
    have hd : 2 ^ z * 2 ∣ 2 ^ i := by rw [← Nat.pow_succ]; exact Nat.pow_dvd_pow 2 (by omega)
    have e1 : y.toNat % (2 ^ z * 2) = g.toNat % (2 ^ z * 2) := by
      rw [← Nat.mod_mod_of_dvd y.toNat hd, ← Nat.mod_mod_of_dvd g.toNat hd, hy1]
    rw [← Nat.mod_mul_right_div_self, ← e1, Nat.mod_mul_right_div_self]
    exact c2

end Modinv
