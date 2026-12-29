import Modinv.VarBits

namespace Modinv

theorem sq_odd (F : Int) (h : F % 2 = 1) : (64 : Int) ∣ (F * F - 1) * (F * F - 1) := by
  obtain ⟨b, rfl⟩ : ∃ b, F = 2 * b + 1 := ⟨F / 2, by omega⟩
  have hb : (b * (b + 1)) % 2 = 0 := by
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with e | e
    · rw [Int.mul_emod, e]; simp
    · rw [Int.mul_emod, e, Int.add_emod, e]; decide
  obtain ⟨c, hc⟩ : ∃ c, b * (b + 1) = 2 * c := ⟨b * (b + 1) / 2, by omega⟩
  exact ⟨c * c, by grind⟩

theorem and_mask_mod (x m : UInt64) (kk : Nat) (hm : m.toNat = 2 ^ kk - 1) : (x &&& m).toNat = x.toNat % 2 ^ kk := by
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem mask_zero (x m : UInt64) (kk : Nat) (hm : m.toNat = 2 ^ kk - 1) (h : (2 : Int) ^ kk ∣ (x.toNat : Int)) :
    ((x &&& m) == 0) = true := by
  have e := and_mask_mod x m kk hm
  have h2 : x.toNat % 2 ^ kk = 0 := Nat.mod_eq_zero_of_dvd (by exact_mod_cast h)
  rw [beq_iff_eq]
  apply UInt64.toNat_inj.mp
  rw [e, h2]
  rfl

theorem dvd_sub_mod' (a k : Nat) : (2 : Int) ^ k ∣ (a : Int) - ((a % 2 ^ k : Nat) : Int) := by
  have h1 := Nat.dvd_sub_mod (n := 2 ^ k) a
  have h2 := Nat.mod_le a (2 ^ k)
  have h3 : ((a - a % 2 ^ k : Nat) : Int) = (a : Int) - ((a % 2 ^ k : Nat) : Int) := by omega
  rw [← h3]
  have := Int.natCast_dvd_natCast.mpr h1
  exact_mod_cast this

theorem dvd_mul_of {a b : Int} (c : Int) (h : a ∣ b) : a ∣ c * b := Int.dvd_trans h (Int.dvd_mul_left c b)

theorem w32_toNat (x : UInt64) (h : x.toNat < 2 ^ 32) : x.toUInt32.toUInt64.toNat = x.toNat := by
  rw [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.mod_eq_of_lt h

theorem dvd_r64_sum {kk : Nat} (hk : kk ≤ 64) {a : UInt64} {A : Int} (ha : R64 a A) (h : (2 : Int) ^ kk ∣ A) :
    (2 : Int) ^ kk ∣ (a.toNat : Int) := by
  have := dvd_of_r64 hk ha
  have e : (a.toNat : Int) = ((a.toNat : Int) - A) + A := by omega
  rw [e]
  exact Int.dvd_add this h

theorem w_swap (f g m : UInt64) (kk : Nat) (hk : kk ≤ 6) (hm : m.toNat = 2 ^ kk - 1) (hf : f.toNat % 2 = 1) :
    (((f * g * (f * f - 2)) &&& m).toUInt32.toUInt64.toNat < 2 ^ kk) ∧
    (2 : Int) ^ kk ∣ ((g + f * ((f * g * (f * f - 2)) &&& m).toUInt32.toUInt64).toNat : Int) := by
  have hpk : (2 : Nat) ^ kk ≤ 64 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    simpa using this
  have hw := and_mask_mod (f * g * (f * f - 2)) m kk hm
  have hlt : ((f * g * (f * f - 2)) &&& m).toNat < 2 ^ 32 := by
    rw [hw]; have := Nat.mod_lt (f * g * (f * f - 2)).toNat (Nat.two_pow_pos kk); omega
  have hW := w32_toNat _ hlt
  generalize hx : f * g * (f * f - 2) = x at hw hlt hW
  generalize ((x &&& m).toUInt32.toUInt64) = w at hW ⊢
  have rx : R64 x (f.toNat * g.toNat * (f.toNat * f.toNat - 2)) := by
    rw [← hx]
    exact r64_mul (r64_mul (r64_self f) (r64_self g)) (r64_sub (r64_mul (r64_self f) (r64_self f)) (r64_lit 2))
  have rg : R64 (g + f * w) (g.toNat + f.toNat * w.toNat) := r64_add (r64_self g) (r64_mul (r64_self f) (r64_self w))
  refine ⟨by rw [hW, hw]; exact Nat.mod_lt _ (Nat.two_pow_pos kk), ?_⟩
  apply dvd_r64_sum (by omega) rg
  generalize hF : (f.toNat : Int) = F at *
  generalize hG : (g.toNat : Int) = G at *
  have hFo : F % 2 = 1 := by omega
  have h64 : (2 : Int) ^ kk ∣ 64 := by
    have := pow_dvd_pow_int (a := kk) (b := 6) hk; simpa using this
  have h264 : (2 : Int) ^ kk ∣ 2 ^ 64 := pow_dvd_pow_int (by omega)
  have d1 : (2 : Int) ^ kk ∣ (x.toNat : Int) - w.toNat := by
    rw [hW, hw]; exact dvd_sub_mod' _ _
  have d2 : (2 : Int) ^ kk ∣ (x.toNat : Int) - F * G * (F * F - 2) := Int.dvd_trans h264 (r64_dvd rx)
  have d3 : (2 : Int) ^ kk ∣ (F * F - 1) * (F * F - 1) := Int.dvd_trans h64 (sq_odd F hFo)
  have e : G + F * (w.toNat : Int) = G * ((F * F - 1) * (F * F - 1)) - F * ((x.toNat : Int) - w.toNat) +
      F * ((x.toNat : Int) - F * G * (F * F - 2)) := by grind
  rw [e]
  exact Int.dvd_add (Int.dvd_sub (dvd_mul_of G d3) (dvd_mul_of F d1)) (dvd_mul_of F d2)

theorem and4 (a : Nat) : a &&& 4 = (a % 8) &&& 4 := by
  have h1 : (a &&& 4) % 2 ^ 3 = (a % 2 ^ 3) &&& (4 % 2 ^ 3) := Nat.and_mod_two_pow
  have h2 : a &&& 4 ≤ 4 := Nat.and_le_right
  rw [Nat.mod_eq_of_lt (show a &&& 4 < 2 ^ 3 by omega)] at h1
  exact h1

theorem w_nonswap (f g m : UInt64) (kk : Nat) (hk : kk ≤ 4) (hm : m.toNat = 2 ^ kk - 1) (hf : f.toNat % 2 = 1) :
    ((-(f + (((f + 1) &&& 4) <<< 1)).toUInt32).toUInt64 * g &&& m).toUInt32.toUInt64.toNat < 2 ^ kk ∧
    (2 : Int) ^ kk ∣ ((g + f * ((-(f + (((f + 1) &&& 4) <<< 1)).toUInt32).toUInt64 * g &&& m).toUInt32.toUInt64).toNat : Int) := by
  have hpk : (2 : Nat) ^ kk ≤ 16 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
    simpa using this
  have hA : ((f + 1) &&& 4).toNat = ((f.toNat + 1) % 8) &&& 4 := by
    have e1 : (1 : UInt64).toNat = 1 := rfl
    have e2 : (f.toNat + 1) % 2 ^ 64 % 8 = (f.toNat + 1) % 8 := Nat.mod_mod_of_dvd _ (by decide)
    have e4 : (4 : UInt64).toNat = 4 := rfl
    rw [UInt64.toNat_and, UInt64.toNat_add, e1, e4, and4 ((f.toNat + 1) % 2 ^ 64), e2]
  have hA4 : ((f.toNat + 1) % 8) &&& 4 ≤ 4 := Nat.and_le_right
  have hB : (((f + 1) &&& 4) <<< 1).toNat = 2 * (((f.toNat + 1) % 8) &&& 4) := by
    have e1 : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [UInt64.toNat_shiftLeft, hA, e1, Nat.shiftLeft_eq, Nat.pow_one]
    omega
  generalize hAv : ((f.toNat + 1) % 8) &&& 4 = A at hA4 hB
  have r0 : R64 (f + (((f + 1) &&& 4) <<< 1)) (f.toNat + 2 * A) := by
    have := r64_add (r64_self f) (r64_self (((f + 1) &&& 4) <<< 1))
    rw [hB] at this; push_cast at this; exact this
  generalize (f + (((f + 1) &&& 4) <<< 1)) = w0 at r0
  have hN : (((-w0.toUInt32).toUInt64.toNat : Nat) : Int) = -(w0.toNat % 2 ^ 32 : Nat) % 2 ^ 32 := by
    rw [UInt32.toNat_toUInt64, UInt32.toNat_neg, UInt64.toNat_toUInt32]
    simp only [UInt32.size]
    have := Nat.mod_lt w0.toNat (show 0 < 2 ^ 32 by decide)
    omega
  generalize ((-w0.toUInt32).toUInt64) = n at hN
  have hw := and_mask_mod (n * g) m kk hm
  have hlt : ((n * g) &&& m).toNat < 2 ^ 32 := by
    rw [hw]; have := Nat.mod_lt (n * g).toNat (Nat.two_pow_pos kk); omega
  have hW := w32_toNat _ hlt
  generalize (((n * g) &&& m).toUInt32.toUInt64) = w at hW ⊢
  have rp : R64 (n * g) (n.toNat * g.toNat) := r64_mul (r64_self n) (r64_self g)
  have rg : R64 (g + f * w) (g.toNat + f.toNat * w.toNat) := r64_add (r64_self g) (r64_mul (r64_self f) (r64_self w))
  refine ⟨by rw [hW, hw]; exact Nat.mod_lt _ (Nat.two_pow_pos kk), ?_⟩
  apply dvd_r64_sum (by omega) rg
  have h16 : (2 : Int) ^ kk ∣ 16 := by
    have := pow_dvd_pow_int (a := kk) (b := 4) hk; simpa using this
  have h232 : (2 : Int) ^ kk ∣ 2 ^ 32 := pow_dvd_pow_int (by omega)
  have h264 : (2 : Int) ^ kk ∣ 2 ^ 64 := pow_dvd_pow_int (by omega)
  have hinv : (16 : Int) ∣ (f.toNat : Int) * (f.toNat + 2 * A) - 1 := by
    have e1 := inv16 ⟨f.toNat % 16, Nat.mod_lt _ (by decide)⟩ (by simp; omega)
    simp only at e1
    have e2 : (f.toNat % 16 + 1) % 8 = (f.toNat + 1) % 8 := by omega
    rw [e2, hAv] at e1
    generalize hr0 : f.toNat % 16 = r0 at e1
    obtain ⟨c, hc⟩ : ∃ c, r0 * (r0 + 2 * A) = 16 * c + 1 := ⟨r0 * (r0 + 2 * A) / 16, by omega⟩
    have hc' : (r0 : Int) * (r0 + 2 * A) = 16 * c + 1 := by exact_mod_cast hc
    have hF : (f.toNat : Int) = r0 + 16 * ((f.toNat / 16 : Nat) : Int) := by omega
    generalize ((f.toNat / 16 : Nat) : Int) = t at hF
    rw [hF]
    exact ⟨c + 2 * t * r0 + 16 * t * t + 2 * t * A, by grind⟩
  generalize hF : (f.toNat : Int) = F at *
  generalize hG : (g.toNat : Int) = G at *
  have d1 : (2 : Int) ^ kk ∣ ((n * g).toNat : Int) - w.toNat := by
    rw [hW, hw]; exact dvd_sub_mod' _ _
  have d2 : (2 : Int) ^ kk ∣ ((n * g).toNat : Int) - n.toNat * G := Int.dvd_trans h264 (r64_dvd rp)
  have d3 : (2 : Int) ^ kk ∣ (n.toNat : Int) + (F + 2 * A) := by
    apply Int.dvd_trans h232
    unfold R64 at r0
    exact ⟨((n.toNat : Int) + (F + 2 * A)) / 2 ^ 32, by omega⟩
  have d4 : (2 : Int) ^ kk ∣ F * (F + 2 * A) - 1 := Int.dvd_trans h16 hinv
  have e : G + F * (w.toNat : Int) = -(G * (F * (F + 2 * A) - 1)) - F * (((n * g).toNat : Int) - w.toNat) +
      F * (((n * g).toNat : Int) - n.toNat * G) + F * G * ((n.toNat : Int) + (F + 2 * A)) := by grind
  rw [e]
  exact Int.dvd_add (Int.dvd_add (Int.dvd_sub (Int.dvd_neg.mpr (dvd_mul_of G d4))
    (dvd_mul_of F d1)) (dvd_mul_of F d2)) (dvd_mul_of (F * G) d3)

end Modinv
