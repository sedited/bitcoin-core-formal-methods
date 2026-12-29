import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Prime

namespace Spec

def p : ℕ := 2 ^ 256 - 2 ^ 32 - 977

def n : ℕ := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def Gx : ℕ := 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798

def Gy : ℕ := 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def beta : ℕ := 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

def lambda : ℕ := 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

theorem prime_of_isPrime {q : ℕ} (h : Prime.IsPrime q) : q.Prime := Nat.prime_def.mpr h

theorem p_prime : p.Prime := prime_of_isPrime (by rw [show p = _ from rfl]; exact Prime.prime_p)

theorem n_prime : n.Prime := prime_of_isPrime (by rw [show n = _ from rfl]; exact Prime.prime_n)

instance : Fact p.Prime := ⟨p_prime⟩

abbrev F := ZMod p

def Eb (b : F) : WeierstrassCurve F := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := b }

abbrev Pt (b : F) := (Eb b).toAffine.Point

theorem two_ne : (2 : F) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : F) = ((0 : ℕ) : F) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at this
  exact absurd this (by decide)

theorem three_ne : (3 : F) ≠ 0 := by
  intro h
  have : ((3 : ℕ) : F) = ((0 : ℕ) : F) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at this
  exact absurd this (by decide)

theorem seven_ne : (7 : F) ≠ 0 := by
  intro h
  have : ((7 : ℕ) : F) = ((0 : ℕ) : F) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at this
  exact absurd this (by decide)

theorem equation_iff (b x y : F) : (Eb b).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + b := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [Eb]

theorem nonsingular_iff (b x y : F) (hb : b ≠ 0) : (Eb b).toAffine.Nonsingular x y ↔ y ^ 2 = x ^ 3 + b := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, equation_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  by_contra hc
  simp only [Eb, zero_mul, mul_zero, add_zero, sub_zero, not_or, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  have hx : x = 0 := by
    have : (3 : F) * x ^ 2 = 0 := h1.symm
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h three_ne
    · exact pow_eq_zero_iff (n := 2) (by decide) |>.mp h
  have hy : y = 0 := by
    have : (2 : F) * y = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h two_ne
    · exact h
  subst hx hy
  apply hb
  simpa using h.symm

theorem nonsingular_of (b x y : F) (hb : b ≠ 0) (h : y ^ 2 = x ^ 3 + b) : (Eb b).toAffine.Nonsingular x y :=
  (nonsingular_iff b x y hb).mpr h

def mk (b : F) (hb : b ≠ 0) (x y : F) (h : y ^ 2 = x ^ 3 + b) : Pt b := .some x y (nonsingular_of b x y hb h)

theorem G_on : (Gy : F) ^ 2 = (Gx : F) ^ 3 + 7 := by
  have : ((Gy ^ 2 : ℕ) : F) = ((Gx ^ 3 + 7 : ℕ) : F) := by
    rw [ZMod.natCast_eq_natCast_iff']
    decide +kernel
  simpa using this

def G : Pt 7 := mk 7 seven_ne Gx Gy G_on

def xOf {b : F} : Pt b → Option F
  | .zero => none
  | .some x _ _ => some x

def yOf {b : F} : Pt b → Option F
  | .zero => none
  | .some _ y _ => some y

def beNat (l : List UInt8) : ℕ := l.foldl (fun a x => 256 * a + x.toNat) 0

def be32 (v : ℕ) : List UInt8 := (List.range 32).map fun i => (v / 256 ^ (31 - i) % 256).toUInt8

end Spec
