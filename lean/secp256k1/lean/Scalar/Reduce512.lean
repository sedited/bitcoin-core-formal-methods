import Scalar.Mul512

namespace Scalar

open Modinv Field


theorem av_ext (s : A3) : av s = s.c0.toNat + 2 ^ 64 * av ⟨s.c1, s.c2, 0⟩ := by
  simp only [av, UInt64.toNat_zero]; omega

theorem av_zero (x : UInt64) : av ⟨x, 0, 0⟩ = x.toNat := by simp [av]

theorem av_c0 (s : A3) (h1 : s.c1 = 0) (h2 : s.c2 = 0) : av s = s.c0.toNat := by simp [av, h1, h2]

theorem av_ge (s : A3) : s.c0.toNat ≤ av s := by simp only [av]; omega

def MV (l : W8) : Nat := l.l0.toNat + 2 ^ 64 * l.l1.toNat + 2 ^ 128 * l.l2.toNat + 2 ^ 192 * l.l3.toNat +
  (l.l4.toNat + 2 ^ 64 * l.l5.toNat + 2 ^ 128 * l.l6.toNat + 2 ^ 192 * l.l7.toNat) * 432420386565659656852420866394968145599

theorem mv_lt (l : W8) : MV l < 2 ^ 385 := by
  have hl0 := l.l0.toNat_lt; have hl1 := l.l1.toNat_lt; have hl2 := l.l2.toNat_lt; have hl3 := l.l3.toNat_lt
  have hl4 := l.l4.toNat_lt; have hl5 := l.l5.toNat_lt; have hl6 := l.l6.toNat_lt; have hl7 := l.l7.toNat_lt
  simp only [MV]; omega

theorem hst_aux (m0 x5 x10 x15 x18 l0 l1 l2 l3 l4 l5 l6 l7 A15 R15 A17 A18 R18 : Nat)
    (I3 : m0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * A15 = l0 + 2 ^ 64 * l1 +
      l4 * 4624529908474429119 + 2 ^ 64 * (l5 * 4624529908474429119 +
      l4 * 4994812053365940164) + 2 ^ 128 * (l2 + l6 * 4624529908474429119 +
      l5 * 4994812053365940164 + l4) + 2 ^ 192 * (l3 + l7 * 4624529908474429119 +
      l6 * 4994812053365940164 + l5))
    (e15 : A15 = x15 + 2 ^ 64 * R15) (v17 : A17 = R15 + l7 * 4994812053365940164) (v18 : A18 = A17 + l6)
    (e18 : A18 = x18 + 2 ^ 64 * R18) :
    m0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * x15 + 2 ^ 256 * x18 + 2 ^ 320 * R18 + 2 ^ 320 * l7 =
      l0 + 2 ^ 64 * l1 + 2 ^ 128 * l2 + 2 ^ 192 * l3 +
      (l4 + 2 ^ 64 * l5 + 2 ^ 128 * l6 + 2 ^ 192 * l7) * 432420386565659656852420866394968145599 := by
  omega

theorem side_aux (m0 x5 x10 x15 x18 L R18 l7 : Nat)
    (hst : m0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * x15 + 2 ^ 256 * x18 + 2 ^ 320 * R18 + 2 ^ 320 * l7 = L)
    (hL : L < 2 ^ 385) : R18 + l7 < 2 ^ 128 := by
  omega

theorem fin_aux (m0 x5 x10 x15 x18 m5 c L R18 A20 A21 l7 : Nat)
    (hst : m0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * x15 + 2 ^ 256 * x18 + 2 ^ 320 * R18 + 2 ^ 320 * l7 = L)
    (hL : L < 2 ^ 385) (v20 : A20 = R18 + l7) (v21 : m5 + 2 ^ 64 * A21 = A20) (e21 : A21 = c) :
    m0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * x15 + 2 ^ 256 * x18 + 2 ^ 320 * m5 + 2 ^ 384 * c = L ∧ c ≤ 1 := by
  omega

theorem red385_spec (chk : Bool) (l : W8) : ∃ m0 m1 m2 m3 m4 m5 m6, red385 chk l = some (m0, m1, m2, m3, m4, m5, m6) ∧
    m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat + 2 ^ 192 * m3.toNat + 2 ^ 256 * m4.toNat +
      2 ^ 320 * m5.toNat + 2 ^ 384 * m6.toNat = MV l ∧ m6.toNat ≤ 1 := by
  have hmv := mv_lt l
  simp only [MV] at hmv
  have hl0 := l.l0.toNat_lt; have hl1 := l.l1.toNat_lt; have hl2 := l.l2.toNat_lt; have hl3 := l.l3.toNat_lt
  have hl4 := l.l4.toNat_lt; have hl5 := l.l5.toNat_lt; have hl6 := l.l6.toNat_lt; have hl7 := l.l7.toNat_lt
  obtain ⟨q1, h1, v1, z1⟩ := muladd_fast_spec chk ⟨l.l0, 0, 0⟩ l.l4 N_C_0 (by simp only [nc0]; simp; omega)
  rw [av_zero, nc0] at v1
  obtain ⟨m0, q2, h2, v2, z2, -⟩ := extract_fast_spec chk q1 (by rw [z1])
  obtain ⟨q3, h3, v3, z3⟩ := sumadd_fast_spec chk q2 l.l1 z2 (by omega)
  obtain ⟨q4, h4, v4⟩ := muladd_spec chk q3 l.l5 N_C_0 (by rw [nc0]; omega)
  rw [nc0] at v4
  obtain ⟨q5, h5, v5⟩ := muladd_spec chk q4 l.l4 N_C_1 (by rw [nc1]; omega)
  rw [nc1] at v5
  have hm0 := m0.toNat_lt
  have I1 : m0.toNat + 2 ^ 64 * av q5 = l.l0.toNat + 2 ^ 64 * l.l1.toNat + l.l4.toNat * 4624529908474429119 +
      2 ^ 64 * (l.l5.toNat * 4624529908474429119 + l.l4.toNat * 4994812053365940164) := by omega
  clear v1 v2 v3 v4 v5 z1 z2 z3
  have e5 := av_ext q5
  have hq5 := q5.c0.toNat_lt
  have v7 := sumadd_spec ⟨q5.c1, q5.c2, 0⟩ l.l2 (by omega)
  obtain ⟨q8, h8, v8⟩ := muladd_spec chk (sumadd ⟨q5.c1, q5.c2, 0⟩ l.l2) l.l6 N_C_0 (by rw [nc0]; omega)
  rw [nc0] at v8
  obtain ⟨q9, h9, v9⟩ := muladd_spec chk q8 l.l5 N_C_1 (by rw [nc1]; omega)
  rw [nc1] at v9
  have v10 := sumadd_spec q9 l.l4 (by omega)
  have I2 : m0.toNat + 2 ^ 64 * q5.c0.toNat + 2 ^ 128 * av (sumadd q9 l.l4) = l.l0.toNat + 2 ^ 64 * l.l1.toNat +
      l.l4.toNat * 4624529908474429119 + 2 ^ 64 * (l.l5.toNat * 4624529908474429119 +
      l.l4.toNat * 4994812053365940164) + 2 ^ 128 * (l.l2.toNat + l.l6.toNat * 4624529908474429119 +
      l.l5.toNat * 4994812053365940164 + l.l4.toNat) := by omega
  clear I1 e5 v7 v8 v9 v10
  have e10 := av_ext (sumadd q9 l.l4)
  have hq10 := (sumadd q9 l.l4).c0.toNat_lt
  have v12 := sumadd_spec ⟨(sumadd q9 l.l4).c1, (sumadd q9 l.l4).c2, 0⟩ l.l3 (by omega)
  obtain ⟨q13, h13, v13⟩ := muladd_spec chk (sumadd ⟨(sumadd q9 l.l4).c1, (sumadd q9 l.l4).c2, 0⟩ l.l3) l.l7 N_C_0
    (by rw [nc0]; omega)
  rw [nc0] at v13
  obtain ⟨q14, h14, v14⟩ := muladd_spec chk q13 l.l6 N_C_1 (by rw [nc1]; omega)
  rw [nc1] at v14
  have v15 := sumadd_spec q14 l.l5 (by omega)
  have I3 : m0.toNat + 2 ^ 64 * q5.c0.toNat + 2 ^ 128 * (sumadd q9 l.l4).c0.toNat +
      2 ^ 192 * av (sumadd q14 l.l5) = l.l0.toNat + 2 ^ 64 * l.l1.toNat +
      l.l4.toNat * 4624529908474429119 + 2 ^ 64 * (l.l5.toNat * 4624529908474429119 +
      l.l4.toNat * 4994812053365940164) + 2 ^ 128 * (l.l2.toNat + l.l6.toNat * 4624529908474429119 +
      l.l5.toNat * 4994812053365940164 + l.l4.toNat) + 2 ^ 192 * (l.l3.toNat + l.l7.toNat * 4624529908474429119 +
      l.l6.toNat * 4994812053365940164 + l.l5.toNat) := by omega
  clear I2 e10 v12 v13 v14 v15
  have e15 := av_ext (sumadd q14 l.l5)
  have hq15 := (sumadd q14 l.l5).c0.toNat_lt
  obtain ⟨q17, h17, v17⟩ := muladd_spec chk ⟨(sumadd q14 l.l5).c1, (sumadd q14 l.l5).c2, 0⟩ l.l7 N_C_1
    (by rw [nc1]; omega)
  rw [nc1] at v17
  have v18 := sumadd_spec q17 l.l6 (by omega)
  have e18 := av_ext (sumadd q17 l.l6)
  have hq18 := (sumadd q17 l.l6).c0.toNat_lt
  have hst := hst_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I3 e15 v17 v18 e18
  have hmv' := mv_lt l
  simp only [MV] at hmv'
  clear I3 e15 v17 v18 e18
  obtain ⟨q20, h20, v20, z20⟩ := sumadd_fast_spec chk ⟨(sumadd q17 l.l6).c1, (sumadd q17 l.l6).c2, 0⟩ l.l7 rfl
    (side_aux _ _ _ _ _ _ _ _ hst hmv')
  obtain ⟨m5, q21, h21, v21, z21, c21⟩ := extract_fast_spec chk q20 z20
  have e21 := av_c0 q21 c21 z21
  obtain ⟨fin, k22⟩ := fin_aux _ _ _ _ _ _ _ _ _ _ _ _ hst hmv' v20 v21 e21
  have e6 : q21.c0.toUInt32.toNat = q21.c0.toNat := by rw [UInt64.toNat_toUInt32]; omega
  rw [← e6] at fin
  simp only [red385, extract]
  rw [h1, obind, h2, obind, h3, obind, h4, obind, h5, obind, h8, obind, h9, obind, h13, obind, h14, obind, h17, obind,
    h20, obind, h21, obind, vbind _ (by simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]; exact k22)]
  exact ⟨_, _, _, _, _, _, _, rfl, fin, by rw [e6]; exact k22⟩

def PV (m0 m1 m2 m3 m4 m5 : UInt64) (m6 : UInt32) : Nat :=
  m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat + 2 ^ 192 * m3.toNat +
    (m4.toNat + 2 ^ 64 * m5.toNat + 2 ^ 128 * m6.toNat) * 432420386565659656852420866394968145599

theorem small_add32 (x y : UInt64) (h : x.toNat + y.toNat ≤ 2) : (x + y).toUInt32.toNat = x.toNat + y.toNat := by
  rw [UInt64.toNat_toUInt32, UInt64.toNat_add]; omega

theorem r258_aux (m0 m1 m2 m3 m4 m5 m6 p0 p3 x5 x10 c15 A1 A2 A3 A4 A5 R5 A7 A8 A9 A10 R10 A12 A13 A14 A15 : Nat)
    (_h6 : m6 ≤ 1) (_hm0 : m0 < 2 ^ 64) (_hm1 : m1 < 2 ^ 64) (_hm2 : m2 < 2 ^ 64) (_hm3 : m3 < 2 ^ 64)
    (_hm4 : m4 < 2 ^ 64) (_hm5 : m5 < 2 ^ 64) (_hp0 : p0 < 2 ^ 64) (_hp3 : p3 < 2 ^ 64) (_hx5 : x5 < 2 ^ 64)
    (_hx10 : x10 < 2 ^ 64)
    (w1 : A1 = m0 + m4 * 4624529908474429119) (w2 : p0 + 2 ^ 64 * A2 = A1) (w3 : A3 = A2 + m1)
    (w4 : A4 = A3 + m5 * 4624529908474429119) (w5 : A5 = A4 + m4 * 4994812053365940164)
    (e5 : A5 = x5 + 2 ^ 64 * R5) (w7 : A7 = R5 + m2) (w8 : A8 = A7 + m6 * 4624529908474429119)
    (w9 : A9 = A8 + m5 * 4994812053365940164) (w10 : A10 = A9 + m4) (e10 : A10 = x10 + 2 ^ 64 * R10)
    (w12 : A12 = R10 + m3) (w13 : A13 = A12 + m6 * 4994812053365940164) (w14 : A14 = A13 + m5)
    (w15 : p3 + 2 ^ 64 * A15 = A14) (e15 : A15 = c15) :
    p0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * p3 + 2 ^ 256 * (c15 + m6) =
      m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 +
        (m4 + 2 ^ 64 * m5 + 2 ^ 128 * m6) * 432420386565659656852420866394968145599 := by
  omega

theorem r258_bound (m0 m1 m2 m3 m4 m5 m6 p0 x5 x10 p3 c : Nat)
    (hm : m4 + 2 ^ 64 * m5 + 2 ^ 128 * m6 ≤ 432420386565659656852420866394968145599)
    (hm0 : m0 < 2 ^ 64) (hm1 : m1 < 2 ^ 64) (hm2 : m2 < 2 ^ 64) (hm3 : m3 < 2 ^ 64)
    (e : p0 + 2 ^ 64 * x5 + 2 ^ 128 * x10 + 2 ^ 192 * p3 + 2 ^ 256 * c =
      m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 +
        (m4 + 2 ^ 64 * m5 + 2 ^ 128 * m6) * 432420386565659656852420866394968145599) : c ≤ 2 := by
  have : (m4 + 2 ^ 64 * m5 + 2 ^ 128 * m6) * 432420386565659656852420866394968145599 ≤
      432420386565659656852420866394968145599 * 432420386565659656852420866394968145599 :=
    Nat.mul_le_mul_right _ hm
  omega

theorem red258_spec (chk : Bool) (m0 m1 m2 m3 m4 m5 : UInt64) (m6 : UInt32) (h6 : m6.toNat ≤ 1)
    (hm : m4.toNat + 2 ^ 64 * m5.toNat + 2 ^ 128 * m6.toNat ≤ 432420386565659656852420866394968145599) :
    ∃ p0 p1 p2 p3 p4, red258 chk m0 m1 m2 m3 m4 m5 m6 = some (p0, p1, p2, p3, p4) ∧
      p0.toNat + 2 ^ 64 * p1.toNat + 2 ^ 128 * p2.toNat + 2 ^ 192 * p3.toNat + 2 ^ 256 * p4.toNat =
        PV m0 m1 m2 m3 m4 m5 m6 ∧ p4.toNat ≤ 2 := by
  have hm0 := m0.toNat_lt; have hm1 := m1.toNat_lt; have hm2 := m2.toNat_lt; have hm3 := m3.toNat_lt
  have hm4 := m4.toNat_lt; have hm5 := m5.toNat_lt
  have e6 : m6.toUInt64.toNat = m6.toNat := UInt32.toNat_toUInt64 _
  obtain ⟨u1, g1, w1, y1⟩ := muladd_fast_spec chk ⟨m0, 0, 0⟩ m4 N_C_0 (by simp only [nc0]; simp; omega)
  rw [av_zero, nc0] at w1
  obtain ⟨p0, u2, g2, w2, y2, -⟩ := extract_fast_spec chk u1 (by rw [y1])
  obtain ⟨u3, g3, w3, y3⟩ := sumadd_fast_spec chk u2 m1 y2 (by omega)
  obtain ⟨u4, g4, w4⟩ := muladd_spec chk u3 m5 N_C_0 (by rw [nc0]; omega)
  rw [nc0] at w4
  obtain ⟨u5, g5, w5⟩ := muladd_spec chk u4 m4 N_C_1 (by rw [nc1]; omega)
  rw [nc1] at w5
  have e5 := av_ext u5
  have hp0 := p0.toNat_lt
  have hx5 := u5.c0.toNat_lt
  have b5 : av ⟨u5.c1, u5.c2, 0⟩ < 2 ^ 66 := by omega
  have w7 := sumadd_spec ⟨u5.c1, u5.c2, 0⟩ m2 (by omega)
  obtain ⟨u8, g8, w8⟩ := muladd_spec chk (sumadd ⟨u5.c1, u5.c2, 0⟩ m2) m6.toUInt64 N_C_0 (by rw [nc0, e6]; omega)
  rw [nc0, e6] at w8
  obtain ⟨u9, g9, w9⟩ := muladd_spec chk u8 m5 N_C_1 (by rw [nc1]; omega)
  rw [nc1] at w9
  have w10 := sumadd_spec u9 m4 (by omega)
  have e10 := av_ext (sumadd u9 m4)
  have hx10 := (sumadd u9 m4).c0.toNat_lt
  have b10 : av ⟨(sumadd u9 m4).c1, (sumadd u9 m4).c2, 0⟩ < 2 ^ 68 := by omega
  obtain ⟨u12, g12, w12, y12⟩ := sumadd_fast_spec chk ⟨(sumadd u9 m4).c1, (sumadd u9 m4).c2, 0⟩ m3 rfl (by omega)
  obtain ⟨u13, g13, w13, y13⟩ := muladd_fast_spec chk u12 m6.toUInt64 N_C_1 (by
    rw [nc1, e6]; have := av_ge u12; simp only [av, y12, UInt64.toNat_zero] at w12 b10 this ⊢; omega)
  rw [nc1, e6] at w13
  obtain ⟨u14, g14, w14, y14⟩ := sumadd_fast_spec chk u13 m5 (by rw [y13, y12]) (by omega)
  obtain ⟨p3, u15, g15, w15, y15, c15⟩ := extract_fast_spec chk u14 y14
  have e15 := av_c0 u15 c15 y15
  have hp3 := p3.toNat_lt
  have fin := r258_aux _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h6 hm0 hm1 hm2 hm3 hm4 hm5
    hp0 hp3 hx5 hx10 w1 w2 w3 w4 w5 e5 w7 w8 w9 w10 e10 w12 w13 w14 w15 e15
  have k4 := r258_bound _ _ _ _ _ _ _ _ _ _ _ _ hm hm0 hm1 hm2 hm3 fin
  have hp4 : (u15.c0 + m6.toUInt64).toUInt32.toNat = u15.c0.toNat + m6.toNat := by
    rw [← e6]; exact small_add32 _ _ (by rw [e6]; exact k4)
  simp only [red258, extract]
  rw [g1, obind, g2, obind, g3, obind, g4, obind, g5, obind, g8, obind, g9, obind, g12, obind, g13, obind, g14, obind,
    g15, obind, vbind _ (by simp only [decide_eq_true_eq, UInt32.le_iff_toNat_le, hp4]; exact k4)]
  refine ⟨_, _, _, _, _, rfl, ?_, by rw [hp4]; exact k4⟩
  rw [hp4]; simp only [PV]; exact fin

theorem co_toNat (cc : UInt64) (r : Sc) (h : cc.toNat ≤ 1) :
    (cc + UInt64.ofInt (check_overflow r).toInt).toUInt32.toNat = cc.toNat + (if N ≤ sval r then 1 else 0) := by
  rw [co_int]
  split
  · rw [UInt64.toNat_toUInt32, UInt64.toNat_add, show (UInt64.ofInt (1 : Int)).toNat = 1 from rfl]; omega
  · rw [UInt64.toNat_toUInt32, UInt64.toNat_add, show (UInt64.ofInt (0 : Int)).toNat = 0 from rfl]; omega

theorem r256_fin (S cc R P co p4 : Nat) (hS : S < 2 ^ 256) (hR : S + 2 ^ 256 * cc = R)
    (hRP : R + p4 * N = P)
    (_hp4 : p4 ≤ 2) (hco : co = if N ≤ S then 1 else 0)
    (hR2 : R < 2 ^ 256 + 3 * 432420386565659656852420866394968145599) :
    cc + co ≤ 1 ∧ (S + (cc + co) * 432420386565659656852420866394968145599) % 2 ^ 256 <
      N ∧
      (S + (cc + co) * 432420386565659656852420866394968145599) % 2 ^ 256 =
        P % N := by
  simp only [N] at hRP ⊢
  have hcc : cc = 0 ∨ cc = 1 := by omega
  rw [← hRP, ← hR, Nat.add_mul_mod_self_right]
  rcases hcc with rfl | rfl
  · by_cases hc : N ≤ S
    · rw [ite_eq_left hc] at hco
      simp only [N] at hc
      subst hco
      have e : (S + (0 + 1) * 432420386565659656852420866394968145599) % 2 ^ 256 =
          S - 115792089237316195423570985008687907852837564279074904382605163141518161494337 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      have e2 : (S + 2 ^ 256 * 0) % 115792089237316195423570985008687907852837564279074904382605163141518161494337 =
          S - 115792089237316195423570985008687907852837564279074904382605163141518161494337 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; simp
      rw [e, e2]
      clear e e2 hRP hR hR2
      exact ⟨Nat.le_refl _, by omega, rfl⟩
    · rw [ite_eq_right hc] at hco
      simp only [N] at hc
      subst hco
      have e : (S + (0 + 0) * 432420386565659656852420866394968145599) % 2 ^ 256 = S := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have e2 : (S + 2 ^ 256 * 0) % 115792089237316195423570985008687907852837564279074904382605163141518161494337 = S := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [e, e2]
      clear e e2 hRP hR hR2
      exact ⟨by decide, by omega, rfl⟩
  · have hs : S < 3 * 432420386565659656852420866394968145599 := by omega
    rw [ite_eq_right (by simp only [N]; omega)] at hco
    subst hco
    have e : (S + (1 + 0) * 432420386565659656852420866394968145599) % 2 ^ 256 =
        S + 432420386565659656852420866394968145599 := by
      rw [Nat.mod_eq_of_lt (by omega)]
    have e2 : (S + 2 ^ 256 * 1) % 115792089237316195423570985008687907852837564279074904382605163141518161494337 =
        S + 432420386565659656852420866394968145599 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [e, e2]
    clear e e2 hRP hR hR2
    exact ⟨Nat.le_refl _, by omega, rfl⟩

theorem red256_spec (chk : Bool) (p0 p1 p2 p3 : UInt64) (p4 : UInt32) (hp4 : p4.toNat ≤ 2) :
    ∃ r, red256 chk p0 p1 p2 p3 p4 = some r ∧
      sval r = (p0.toNat + 2 ^ 64 * p1.toNat + 2 ^ 128 * p2.toNat + 2 ^ 192 * p3.toNat + 2 ^ 256 * p4.toNat) % N := by
  have h0 := p0.toNat_lt; have h1 := p1.toNat_lt; have h2 := p2.toNat_lt; have h3 := p3.toNat_lt
  have e4 : p4.toUInt64.toNat = p4.toNat := UInt32.toNat_toUInt64 _
  simp only [red256]
  rw [rshift_bind _ _ (by decide), rshift_bind _ _ (by decide), rshift_bind _ _ (by decide)]
  simp only [u128_accum_u64, u128_accum_mul, e4, nc0, nc1]
  generalize hS : (⟨_, _, _, _⟩ : Sc) = S
  generalize hC : u128_hi _ = cc
  have hR : sval S + 2 ^ 256 * cc.toNat = p0.toNat + 2 ^ 64 * p1.toNat + 2 ^ 128 * p2.toNat + 2 ^ 192 * p3.toNat +
      p4.toNat * 432420386565659656852420866394968145599 := by
    rw [← hS, ← hC]; simp only [sval, to_u64_toNat, u128_hi, UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    simp (disch := omega) only [Nat.mod_eq_of_lt]; omega
  have hSl := sval_lt S
  have hcc : cc.toNat ≤ 1 := by omega
  obtain ⟨k1, k2, k3⟩ := r256_fin (sval S) cc.toNat _ _ _ p4.toNat hSl hR rfl hp4 rfl (by omega)
  have hov := co_toNat cc S hcc
  obtain ⟨r, hr, hrv⟩ := reduce_spec chk S _ (by rw [hov]; exact k1) (by rw [hov, NC_eq]; exact k2)
  rw [hr]
  refine ⟨r, rfl, ?_⟩
  rw [hrv, hov, NC_eq, k3]
  congr 1
  simp only [N]
  omega

theorem mhi_le (m0 m1 m2 m3 m4 m5 m6 L : Nat) (hm0 : m0 < 2 ^ 64) (hm1 : m1 < 2 ^ 64) (hm2 : m2 < 2 ^ 64)
    (hm3 : m3 < 2 ^ 64)
    (e : m0 + 2 ^ 64 * m1 + 2 ^ 128 * m2 + 2 ^ 192 * m3 + 2 ^ 256 * m4 + 2 ^ 320 * m5 + 2 ^ 384 * m6 = L)
    (hL : L < 2 ^ 256 * 432420386565659656852420866394968145600) :
    m4 + 2 ^ 64 * m5 + 2 ^ 128 * m6 ≤ 432420386565659656852420866394968145599 := by
  omega

theorem mv_le (l : W8) : MV l < 2 ^ 256 * 432420386565659656852420866394968145600 := by
  have hl0 := l.l0.toNat_lt; have hl1 := l.l1.toNat_lt; have hl2 := l.l2.toNat_lt; have hl3 := l.l3.toNat_lt
  have hl4 := l.l4.toNat_lt; have hl5 := l.l5.toNat_lt; have hl6 := l.l6.toNat_lt; have hl7 := l.l7.toNat_lt
  simp only [MV]; omega

theorem mv_mod (l : W8) : MV l % N = w8v l % N := by
  simp only [MV, w8v, N]; omega

theorem pv_mod (m0 m1 m2 m3 m4 m5 : UInt64) (m6 : UInt32) :
    PV m0 m1 m2 m3 m4 m5 m6 % N = (m0.toNat + 2 ^ 64 * m1.toNat + 2 ^ 128 * m2.toNat + 2 ^ 192 * m3.toNat +
      2 ^ 256 * m4.toNat + 2 ^ 320 * m5.toNat + 2 ^ 384 * m6.toNat) % N := by
  simp only [PV, N]; omega

theorem reduce_512_spec (chk : Bool) (l : W8) : ∃ r, reduce_512 chk l = some r ∧ sval r = w8v l % N := by
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, hm, em, h6⟩ := red385_spec chk l
  have hb := mhi_le _ _ _ _ m4.toNat m5.toNat m6.toNat _ m0.toNat_lt m1.toNat_lt m2.toNat_lt m3.toNat_lt em (mv_le l)
  obtain ⟨p0, p1, p2, p3, p4, hp, ep, h4⟩ := red258_spec chk m0 m1 m2 m3 m4 m5 m6 h6 hb
  obtain ⟨r, hr, er⟩ := red256_spec chk p0 p1 p2 p3 p4 h4
  simp only [reduce_512]
  rw [hm, obind, hp, obind, hr]
  refine ⟨r, rfl, ?_⟩
  rw [er, ep, pv_mod, em, mv_mod]

theorem mul_spec (chk : Bool) (a b : Sc) (ha : sval a < N) (hb : sval b < N) :
    ∃ r, mul chk a b = some r ∧ sval r = (sval a * sval b) % N := by
  obtain ⟨l, hl, el⟩ := mul_512_spec chk a b
  obtain ⟨r, hr, er⟩ := reduce_512_spec chk l
  have hrl : sval r < N := by rw [er]; exact Nat.mod_lt _ (by decide)
  simp only [mul]
  rw [sv_bind chk a _ ha, sv_bind chk b _ hb, hl, obind, hr, obind, sv_bind chk r _ hrl]
  exact ⟨r, rfl, by rw [er, el]⟩

end Scalar
