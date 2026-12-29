import Spec.Curve
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

namespace MagConst

open Spec

theorem sq_zero : IsSquare (0 : F) := ⟨0, by simp⟩

theorem nonsq_mul (a b : F) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  have h2 : ringChar F ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; decide
  have ha0 : a ≠ 0 := fun e => ha (by rw [e]; exact sq_zero)
  have hb0 : b ≠ 0 := fun e => hb (by rw [e]; exact sq_zero)
  rw [← quadraticChar_one_iff_isSquare (mul_ne_zero ha0 hb0), map_mul,
    (quadraticChar_neg_one_iff_not_isSquare).mpr ha, (quadraticChar_neg_one_iff_not_isSquare).mpr hb]
  norm_num

theorem sq_div (a b : F) (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a / b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x / y, by ring⟩

theorem sq_mul (a b : F) (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a * b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x * y, by ring⟩

theorem swift_key (u s c1 : F) (hc : c1 ^ 2 + c1 + 1 = 0) :
    let g := u ^ 3 + 7
    let p := g + s
    let c2 := -(c1 + 1)
    let d := 3 * s * u ^ 2
    let n3 := d * u - p ^ 2
    let n2 := (c2 * g + c1 * s) * u
    let n1 := -(n2 + p * u)
    (p * n1 ^ 3 + 7 * p ^ 4) * (p * n2 ^ 3 + 7 * p ^ 4) * (3 * s * u ^ 2) = -(g ^ 2 * p ^ 2) * (d * n3 ^ 3 + 7 * d ^ 4) := by
  intro g p c2 d n3 n2 n1
  set α := c1 * s + c2 * g with hα
  set β := c2 * s + c1 * g with hβ
  set X := s ^ 2 + g ^ 2 - s * g with hX
  have h1 : n2 = α * u := by simp only [n2, hα]; ring
  have h2 : n1 = β * u := by simp only [n1, n2, hβ, c2, p]; ring
  have hab : α * β = X := by
    simp only [hα, hβ, hX, c2]
    linear_combination (2 * s * g - s ^ 2 - g ^ 2) * hc
  have hapb : α + β = -p := by simp only [hα, hβ, c2, p]; ring
  have e1 : (p * n1 ^ 3 + 7 * p ^ 4) * (p * n2 ^ 3 + 7 * p ^ 4) =
      p ^ 2 * u ^ 6 * (α * β) ^ 3 + 7 * p ^ 5 * u ^ 3 * ((α + β) ^ 3 - 3 * (α * β) * (α + β)) + 49 * p ^ 8 := by
    rw [h1, h2]; ring
  rw [e1, hab, hapb]
  simp only [X, d, n3, p, g]
  ring

theorem swift_valid (u s c1 : F) (hc : c1 ^ 2 + c1 + 1 = 0) (hu : u ≠ 0) (hs0 : s ≠ 0) (hs : IsSquare (-3 * s)) :
    let g := u ^ 3 + 7
    let p := g + s
    let c2 := -(c1 + 1)
    let d := 3 * s * u ^ 2
    let n3 := d * u - p ^ 2
    let n2 := (c2 * g + c1 * s) * u
    let n1 := -(n2 + p * u)
    ¬ IsSquare (d * n3 ^ 3 + 7 * d ^ 4) → ¬ IsSquare (p * n2 ^ 3 + 7 * p ^ 4) → IsSquare (p * n1 ^ 3 + 7 * p ^ 4) := by
  intro g p c2 d n3 n2 n1 h3 h2
  have key := swift_key u s c1 hc
  simp only [] at key
  set A1 := p * n1 ^ 3 + 7 * p ^ 4
  set A2 := p * n2 ^ 3 + 7 * p ^ 4
  set A3 := d * n3 ^ 3 + 7 * d ^ 4
  have hX := nonsq_mul A2 A3 h2 h3
  have hA2 : A2 ≠ 0 := fun e => h2 (by rw [e]; exact sq_zero)
  have hA3 : A3 ≠ 0 := fun e => h3 (by rw [e]; exact sq_zero)
  have h3s : (3 : F) * s * u ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero three_ne hs0) (pow_ne_zero 2 hu)
  have hprod : A1 * (A2 * A3) = (-3 * s) * (g * p * A3 / (3 * s * u)) ^ 2 := by
    have e : A1 * A2 * (3 * s * u ^ 2) = -(g ^ 2 * p ^ 2) * A3 := key
    have hu3 : (3 : F) * s * u ≠ 0 := mul_ne_zero (mul_ne_zero three_ne hs0) hu
    rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero 2 hu3)]
    linear_combination (3 * s * A3) * e
  have hsq : IsSquare (A1 * (A2 * A3)) := by
    rw [hprod]; exact sq_mul _ _ hs ⟨_, sq _⟩
  have := sq_div _ _ hsq hX
  rwa [mul_div_assoc, div_self (mul_ne_zero hA2 hA3), mul_one] at this

end MagConst
