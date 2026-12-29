import Scalar.Acc

namespace Scalar

open Modinv Field

def w8v (l : W8) : Nat :=
  l.l0.toNat + 2 ^ 64 * l.l1.toNat + 2 ^ 128 * l.l2.toNat + 2 ^ 192 * l.l3.toNat + 2 ^ 256 * l.l4.toNat +
    2 ^ 320 * l.l5.toNat + 2 ^ 384 * l.l6.toNat + 2 ^ 448 * l.l7.toNat

theorem expand4 (a0 a1 a2 a3 b0 b1 b2 b3 : Nat) :
    (a0 + 2 ^ 64 * a1 + 2 ^ 128 * a2 + 2 ^ 192 * a3) * (b0 + 2 ^ 64 * b1 + 2 ^ 128 * b2 + 2 ^ 192 * b3) =
      a0 * b0 + 2 ^ 64 * (a0 * b1 + a1 * b0) + 2 ^ 128 * (a0 * b2 + a1 * b1 + a2 * b0) +
      2 ^ 192 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) + 2 ^ 256 * (a1 * b3 + a2 * b2 + a3 * b1) +
      2 ^ 320 * (a2 * b3 + a3 * b2) + 2 ^ 384 * (a3 * b3) := by
  grind

macro "aomega" : tactic => `(tactic| (simp only [av, UInt64.toNat_zero] at *; omega))

theorem mul_512_spec (chk : Bool) (a b : Sc) : ∃ l, mul_512 chk a b = some l ∧ w8v l = sval a * sval b := by
  have p00 := prod_le a.d0 b.d0; have p01 := prod_le a.d0 b.d1; have p02 := prod_le a.d0 b.d2
  have p03 := prod_le a.d0 b.d3; have p10 := prod_le a.d1 b.d0; have p11 := prod_le a.d1 b.d1
  have p12 := prod_le a.d1 b.d2; have p13 := prod_le a.d1 b.d3; have p20 := prod_le a.d2 b.d0
  have p21 := prod_le a.d2 b.d1; have p22 := prod_le a.d2 b.d2; have p23 := prod_le a.d2 b.d3
  have p30 := prod_le a.d3 b.d0; have p31 := prod_le a.d3 b.d1; have p32 := prod_le a.d3 b.d2
  have p33 := prod_le a.d3 b.d3
  obtain ⟨s1, h1, v1, z1⟩ := muladd_fast_spec chk ⟨0, 0, 0⟩ a.d0 b.d0 (by simp only [UInt64.toNat_zero]; omega)
  obtain ⟨l0, s2, h2, v2, z2, -⟩ := extract_fast_spec chk s1 (by rw [z1])
  obtain ⟨s3, h3, v3⟩ := muladd32_spec chk s2 a.d0 b.d1 (by aomega)
  obtain ⟨s4, h4, v4⟩ := muladd32_spec chk s3 a.d1 b.d0 (by aomega)
  obtain ⟨s5, h5, v5⟩ := muladd32_spec chk ⟨s4.c1, s4.c2, 0⟩ a.d0 b.d2 (by aomega)
  obtain ⟨s6, h6, v6⟩ := muladd32_spec chk s5 a.d1 b.d1 (by aomega)
  obtain ⟨s7, h7, v7⟩ := muladd32_spec chk s6 a.d2 b.d0 (by aomega)
  obtain ⟨s8, h8, v8⟩ := muladd32_spec chk ⟨s7.c1, s7.c2, 0⟩ a.d0 b.d3 (by aomega)
  obtain ⟨s9, h9, v9⟩ := muladd32_spec chk s8 a.d1 b.d2 (by aomega)
  obtain ⟨s10, h10, v10⟩ := muladd32_spec chk s9 a.d2 b.d1 (by aomega)
  obtain ⟨s11, h11, v11⟩ := muladd32_spec chk s10 a.d3 b.d0 (by aomega)
  obtain ⟨s12, h12, v12⟩ := muladd32_spec chk ⟨s11.c1, s11.c2, 0⟩ a.d1 b.d3 (by aomega)
  obtain ⟨s13, h13, v13⟩ := muladd32_spec chk s12 a.d2 b.d2 (by aomega)
  obtain ⟨s14, h14, v14⟩ := muladd32_spec chk s13 a.d3 b.d1 (by aomega)
  obtain ⟨s15, h15, v15⟩ := muladd32_spec chk ⟨s14.c1, s14.c2, 0⟩ a.d2 b.d3 (by aomega)
  obtain ⟨s16, h16, v16⟩ := muladd32_spec chk s15 a.d3 b.d2 (by aomega)
  obtain ⟨s17, h17, v17, z17⟩ := muladd_fast_spec chk ⟨s16.c1, s16.c2, 0⟩ a.d3 b.d3 (by aomega)
  obtain ⟨l6, s18, h18, v18, z18, c18⟩ := extract_fast_spec chk s17 (by rw [z17])
  have hs0 := s4.c0.toNat_lt; have hs1 := s7.c0.toNat_lt; have hs2 := s11.c0.toNat_lt
  have hs3 := s14.c0.toNat_lt; have hs4 := s16.c0.toNat_lt
  have hs5 := s4.c1.toNat_lt; have hs6 := s7.c1.toNat_lt; have hs7 := s11.c1.toNat_lt
  have hs8 := s14.c1.toNat_lt; have hs9 := s16.c1.toNat_lt
  simp only [mul_512, extract]
  rw [h1, obind, h2, obind, h3, obind, h4, obind, h5, obind, h6, obind, h7, obind, h8, obind, h9, obind, h10, obind,
    h11, obind, h12, obind, h13, obind, h14, obind, h15, obind, h16, obind, h17, obind, h18, obind,
    vbind _ (by simp [c18])]
  refine ⟨_, rfl, ?_⟩
  have e := expand4 a.d0.toNat a.d1.toNat a.d2.toNat a.d3.toNat b.d0.toNat b.d1.toNat b.d2.toNat b.d3.toNat
  simp only [w8v, sval, e]
  aomega

end Scalar
