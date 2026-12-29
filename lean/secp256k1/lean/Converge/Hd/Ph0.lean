import Converge.Hd.Pre1

namespace Converge.Hd

open Converge

theorem t0_0_0 : tchk F.r F.a F.b U0 U1 0 0 = true := by decide +kernel

theorem t0_1_0 : tchk F.r F.a F.b U0 U3 1 0 = true := by decide +kernel

theorem t0_1_1 : tchk F.r F.a F.b U0 U3 1 1 = true := by decide +kernel

theorem t0_2_0 : tchk F.r F.a F.b U0 U5 2 0 = true := by decide +kernel

theorem t0_2_3 : tchk F.r F.a F.b U0 U5 2 3 = true := by decide +kernel

theorem t0_3_0 : tchk F.r F.a F.b O0 I7 3 0 = true := by decide +kernel

theorem t0_3_7 : tchk F.r F.a F.b O0 I7 3 7 = true := by decide +kernel

theorem t0_4_0 : tchk F.r F.a F.b O0 I9 4 0 = true := by decide +kernel

theorem t0_4_15 : tchk F.r F.a F.b O0 I9 4 15 = true := by decide +kernel

theorem t0_5_0 : tchk F.r F.a F.b O0 I11 5 0 = true := by decide +kernel

theorem t0_5_31 : tchk F.r F.a F.b O0 I11 5 31 = true := by decide +kernel

theorem t0_6_0 : tchk F.r F.a F.b O0 I13 6 0 = true := by decide +kernel

theorem t0_6_63 : tchk F.r F.a F.b O0 I13 6 63 = true := by decide +kernel

theorem t0_7_0 : tchk F.r F.a F.b O0 I15 7 0 = true := by decide +kernel

theorem t0_7_127 : tchk F.r F.a F.b O0 I15 7 127 = true := by decide +kernel

theorem t0_8_0 : tchk F.r F.a F.b O0 I17 8 0 = true := by decide +kernel

theorem t0_8_255 : tchk F.r F.a F.b O0 I17 8 255 = true := by decide +kernel

theorem t0_9_0 : tchk F.r F.a F.b O0 I19 9 0 = true := by decide +kernel

theorem t0_9_511 : tchk F.r F.a F.b O0 I19 9 511 = true := by decide +kernel

theorem t0_10_0 : tchk F.r F.a F.b O0 I21 10 0 = true := by decide +kernel

theorem t0_10_1023 : tchk F.r F.a F.b O0 I21 10 1023 = true := by decide +kernel

theorem t0_11_0 : tchk F.r F.a F.b O0 I23 11 0 = true := by decide +kernel

theorem t0_11_2047 : tchk F.r F.a F.b O0 I23 11 2047 = true := by decide +kernel

theorem t0_12_0 : tchk F.r F.a F.b O0 I25 12 0 = true := by decide +kernel

theorem t0_12_4095 : tchk F.r F.a F.b O0 I25 12 4095 = true := by decide +kernel

theorem ph0 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 0 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 0) % F.per) = U1 := by rw [show (0 + F.L 0) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e0) hq t0_0_0)
      (Fam.trans_of_tchk (e0) hq t0_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 1) % F.per) = U3 := by rw [show (0 + F.L 1) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e0) hq t0_1_0)
      (Fam.trans_of_tchk (e0) hq t0_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 2) % F.per) = U5 := by rw [show (0 + F.L 2) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e0) hq t0_2_0)
      (Fam.trans_of_tchk (e0) hq t0_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 3) % F.per) = U7 := by rw [show (0 + F.L 3) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu7) t0_3_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu7) t0_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 4) % F.per) = U9 := by rw [show (0 + F.L 4) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu9) t0_4_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu9) t0_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 5) % F.per) = U11 := by rw [show (0 + F.L 5) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu11) t0_5_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu11) t0_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 6) % F.per) = U13 := by rw [show (0 + F.L 6) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu13) t0_6_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu13) t0_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 7) % F.per) = U15 := by rw [show (0 + F.L 7) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu15) t0_7_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu15) t0_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 8) % F.per) = U17 := by rw [show (0 + F.L 8) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu17) t0_8_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu17) t0_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 9) % F.per) = U19 := by rw [show (0 + F.L 9) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu19) t0_9_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu19) t0_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 10) % F.per) = U21 := by rw [show (0 + F.L 10) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu21) t0_10_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu21) t0_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 11) % F.per) = U23 := by rw [show (0 + F.L 11) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu23) t0_11_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu23) t0_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((0 + F.L 12) % F.per) = U25 := by rw [show (0 + F.L 12) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu25) t0_12_0)
      (Fam.trans_coarse (by decide) (e0) hq (ichk_sound uo0) (ichk_sound iu25) t0_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 0) _ _ _ _ _ _ _; rw [e0]; exact ichk_sound bo0) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t1_0_0 : tchk F.r F.a F.b U1 U2 0 0 = true := by decide +kernel

theorem t1_1_0 : tchk F.r F.a F.b U1 U4 1 0 = true := by decide +kernel

theorem t1_1_1 : tchk F.r F.a F.b U1 U4 1 1 = true := by decide +kernel

theorem t1_2_0 : tchk F.r F.a F.b U1 U6 2 0 = true := by decide +kernel

theorem t1_2_3 : tchk F.r F.a F.b U1 U6 2 3 = true := by decide +kernel

theorem t1_3_0 : tchk F.r F.a F.b O1 I8 3 0 = true := by decide +kernel

theorem t1_3_7 : tchk F.r F.a F.b O1 I8 3 7 = true := by decide +kernel

theorem t1_4_0 : tchk F.r F.a F.b O1 I10 4 0 = true := by decide +kernel

theorem t1_4_15 : tchk F.r F.a F.b O1 I10 4 15 = true := by decide +kernel

theorem t1_5_0 : tchk F.r F.a F.b O1 I12 5 0 = true := by decide +kernel

theorem t1_5_31 : tchk F.r F.a F.b O1 I12 5 31 = true := by decide +kernel

theorem t1_6_0 : tchk F.r F.a F.b O1 I14 6 0 = true := by decide +kernel

theorem t1_6_63 : tchk F.r F.a F.b O1 I14 6 63 = true := by decide +kernel

theorem t1_7_0 : tchk F.r F.a F.b O1 I16 7 0 = true := by decide +kernel

theorem t1_7_127 : tchk F.r F.a F.b O1 I16 7 127 = true := by decide +kernel

theorem t1_8_0 : tchk F.r F.a F.b O1 I18 8 0 = true := by decide +kernel

theorem t1_8_255 : tchk F.r F.a F.b O1 I18 8 255 = true := by decide +kernel

theorem t1_9_0 : tchk F.r F.a F.b O1 I20 9 0 = true := by decide +kernel

theorem t1_9_511 : tchk F.r F.a F.b O1 I20 9 511 = true := by decide +kernel

theorem t1_10_0 : tchk F.r F.a F.b O1 I22 10 0 = true := by decide +kernel

theorem t1_10_1023 : tchk F.r F.a F.b O1 I22 10 1023 = true := by decide +kernel

theorem t1_11_0 : tchk F.r F.a F.b O1 I24 11 0 = true := by decide +kernel

theorem t1_11_2047 : tchk F.r F.a F.b O1 I24 11 2047 = true := by decide +kernel

theorem t1_12_0 : tchk F.r F.a F.b O1 I26 12 0 = true := by decide +kernel

theorem t1_12_4095 : tchk F.r F.a F.b O1 I26 12 4095 = true := by decide +kernel

theorem ph1 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 1 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 0) % F.per) = U2 := by rw [show (1 + F.L 0) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e1) hq t1_0_0)
      (Fam.trans_of_tchk (e1) hq t1_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 1) % F.per) = U4 := by rw [show (1 + F.L 1) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e1) hq t1_1_0)
      (Fam.trans_of_tchk (e1) hq t1_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 2) % F.per) = U6 := by rw [show (1 + F.L 2) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e1) hq t1_2_0)
      (Fam.trans_of_tchk (e1) hq t1_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 3) % F.per) = U8 := by rw [show (1 + F.L 3) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu8) t1_3_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu8) t1_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 4) % F.per) = U10 := by rw [show (1 + F.L 4) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu10) t1_4_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu10) t1_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 5) % F.per) = U12 := by rw [show (1 + F.L 5) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu12) t1_5_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu12) t1_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 6) % F.per) = U14 := by rw [show (1 + F.L 6) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu14) t1_6_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu14) t1_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 7) % F.per) = U16 := by rw [show (1 + F.L 7) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu16) t1_7_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu16) t1_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 8) % F.per) = U18 := by rw [show (1 + F.L 8) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu18) t1_8_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu18) t1_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 9) % F.per) = U20 := by rw [show (1 + F.L 9) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu20) t1_9_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu20) t1_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 10) % F.per) = U22 := by rw [show (1 + F.L 10) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu22) t1_10_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu22) t1_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 11) % F.per) = U24 := by rw [show (1 + F.L 11) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu24) t1_11_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu24) t1_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((1 + F.L 12) % F.per) = U26 := by rw [show (1 + F.L 12) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu26) t1_12_0)
      (Fam.trans_coarse (by decide) (e1) hq (ichk_sound uo1) (ichk_sound iu26) t1_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 1) _ _ _ _ _ _ _; rw [e1]; exact ichk_sound bo1) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t2_0_0 : tchk F.r F.a F.b U2 U3 0 0 = true := by decide +kernel

theorem t2_1_0 : tchk F.r F.a F.b U2 U5 1 0 = true := by decide +kernel

theorem t2_1_1 : tchk F.r F.a F.b U2 U5 1 1 = true := by decide +kernel

theorem t2_2_0 : tchk F.r F.a F.b U2 U7 2 0 = true := by decide +kernel

theorem t2_2_3 : tchk F.r F.a F.b U2 U7 2 3 = true := by decide +kernel

theorem t2_3_0 : tchk F.r F.a F.b O2 I9 3 0 = true := by decide +kernel

theorem t2_3_7 : tchk F.r F.a F.b O2 I9 3 7 = true := by decide +kernel

theorem t2_4_0 : tchk F.r F.a F.b O2 I11 4 0 = true := by decide +kernel

theorem t2_4_15 : tchk F.r F.a F.b O2 I11 4 15 = true := by decide +kernel

theorem t2_5_0 : tchk F.r F.a F.b O2 I13 5 0 = true := by decide +kernel

theorem t2_5_31 : tchk F.r F.a F.b O2 I13 5 31 = true := by decide +kernel

theorem t2_6_0 : tchk F.r F.a F.b O2 I15 6 0 = true := by decide +kernel

theorem t2_6_63 : tchk F.r F.a F.b O2 I15 6 63 = true := by decide +kernel

theorem t2_7_0 : tchk F.r F.a F.b O2 I17 7 0 = true := by decide +kernel

theorem t2_7_127 : tchk F.r F.a F.b O2 I17 7 127 = true := by decide +kernel

theorem t2_8_0 : tchk F.r F.a F.b O2 I19 8 0 = true := by decide +kernel

theorem t2_8_255 : tchk F.r F.a F.b O2 I19 8 255 = true := by decide +kernel

theorem t2_9_0 : tchk F.r F.a F.b O2 I21 9 0 = true := by decide +kernel

theorem t2_9_511 : tchk F.r F.a F.b O2 I21 9 511 = true := by decide +kernel

theorem t2_10_0 : tchk F.r F.a F.b O2 I23 10 0 = true := by decide +kernel

theorem t2_10_1023 : tchk F.r F.a F.b O2 I23 10 1023 = true := by decide +kernel

theorem t2_11_0 : tchk F.r F.a F.b O2 I25 11 0 = true := by decide +kernel

theorem t2_11_2047 : tchk F.r F.a F.b O2 I25 11 2047 = true := by decide +kernel

theorem t2_12_0 : tchk F.r F.a F.b O2 I27 12 0 = true := by decide +kernel

theorem t2_12_4095 : tchk F.r F.a F.b O2 I27 12 4095 = true := by decide +kernel

theorem ph2 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 2 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 0) % F.per) = U3 := by rw [show (2 + F.L 0) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e2) hq t2_0_0)
      (Fam.trans_of_tchk (e2) hq t2_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 1) % F.per) = U5 := by rw [show (2 + F.L 1) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e2) hq t2_1_0)
      (Fam.trans_of_tchk (e2) hq t2_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 2) % F.per) = U7 := by rw [show (2 + F.L 2) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e2) hq t2_2_0)
      (Fam.trans_of_tchk (e2) hq t2_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 3) % F.per) = U9 := by rw [show (2 + F.L 3) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu9) t2_3_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu9) t2_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 4) % F.per) = U11 := by rw [show (2 + F.L 4) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu11) t2_4_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu11) t2_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 5) % F.per) = U13 := by rw [show (2 + F.L 5) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu13) t2_5_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu13) t2_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 6) % F.per) = U15 := by rw [show (2 + F.L 6) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu15) t2_6_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu15) t2_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 7) % F.per) = U17 := by rw [show (2 + F.L 7) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu17) t2_7_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu17) t2_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 8) % F.per) = U19 := by rw [show (2 + F.L 8) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu19) t2_8_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu19) t2_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 9) % F.per) = U21 := by rw [show (2 + F.L 9) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu21) t2_9_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu21) t2_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 10) % F.per) = U23 := by rw [show (2 + F.L 10) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu23) t2_10_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu23) t2_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 11) % F.per) = U25 := by rw [show (2 + F.L 11) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu25) t2_11_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu25) t2_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((2 + F.L 12) % F.per) = U27 := by rw [show (2 + F.L 12) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu27) t2_12_0)
      (Fam.trans_coarse (by decide) (e2) hq (ichk_sound uo2) (ichk_sound iu27) t2_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 2) _ _ _ _ _ _ _; rw [e2]; exact ichk_sound bo2) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t3_0_0 : tchk F.r F.a F.b U3 U4 0 0 = true := by decide +kernel

theorem t3_1_0 : tchk F.r F.a F.b U3 U6 1 0 = true := by decide +kernel

theorem t3_1_1 : tchk F.r F.a F.b U3 U6 1 1 = true := by decide +kernel

theorem t3_2_0 : tchk F.r F.a F.b U3 U8 2 0 = true := by decide +kernel

theorem t3_2_3 : tchk F.r F.a F.b U3 U8 2 3 = true := by decide +kernel

theorem t3_3_0 : tchk F.r F.a F.b O3 I10 3 0 = true := by decide +kernel

theorem t3_3_7 : tchk F.r F.a F.b O3 I10 3 7 = true := by decide +kernel

theorem t3_4_0 : tchk F.r F.a F.b O3 I12 4 0 = true := by decide +kernel

theorem t3_4_15 : tchk F.r F.a F.b O3 I12 4 15 = true := by decide +kernel

theorem t3_5_0 : tchk F.r F.a F.b O3 I14 5 0 = true := by decide +kernel

theorem t3_5_31 : tchk F.r F.a F.b O3 I14 5 31 = true := by decide +kernel

theorem t3_6_0 : tchk F.r F.a F.b O3 I16 6 0 = true := by decide +kernel

theorem t3_6_63 : tchk F.r F.a F.b O3 I16 6 63 = true := by decide +kernel

theorem t3_7_0 : tchk F.r F.a F.b O3 I18 7 0 = true := by decide +kernel

theorem t3_7_127 : tchk F.r F.a F.b O3 I18 7 127 = true := by decide +kernel

theorem t3_8_0 : tchk F.r F.a F.b O3 I20 8 0 = true := by decide +kernel

theorem t3_8_255 : tchk F.r F.a F.b O3 I20 8 255 = true := by decide +kernel

theorem t3_9_0 : tchk F.r F.a F.b O3 I22 9 0 = true := by decide +kernel

theorem t3_9_511 : tchk F.r F.a F.b O3 I22 9 511 = true := by decide +kernel

theorem t3_10_0 : tchk F.r F.a F.b O3 I24 10 0 = true := by decide +kernel

theorem t3_10_1023 : tchk F.r F.a F.b O3 I24 10 1023 = true := by decide +kernel

theorem t3_11_0 : tchk F.r F.a F.b O3 I26 11 0 = true := by decide +kernel

theorem t3_11_2047 : tchk F.r F.a F.b O3 I26 11 2047 = true := by decide +kernel

theorem t3_12_0 : tchk F.r F.a F.b O3 I28 12 0 = true := by decide +kernel

theorem t3_12_4095 : tchk F.r F.a F.b O3 I28 12 4095 = true := by decide +kernel

theorem ph3 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 3 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 0) % F.per) = U4 := by rw [show (3 + F.L 0) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e3) hq t3_0_0)
      (Fam.trans_of_tchk (e3) hq t3_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 1) % F.per) = U6 := by rw [show (3 + F.L 1) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e3) hq t3_1_0)
      (Fam.trans_of_tchk (e3) hq t3_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 2) % F.per) = U8 := by rw [show (3 + F.L 2) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e3) hq t3_2_0)
      (Fam.trans_of_tchk (e3) hq t3_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 3) % F.per) = U10 := by rw [show (3 + F.L 3) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu10) t3_3_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu10) t3_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 4) % F.per) = U12 := by rw [show (3 + F.L 4) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu12) t3_4_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu12) t3_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 5) % F.per) = U14 := by rw [show (3 + F.L 5) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu14) t3_5_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu14) t3_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 6) % F.per) = U16 := by rw [show (3 + F.L 6) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu16) t3_6_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu16) t3_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 7) % F.per) = U18 := by rw [show (3 + F.L 7) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu18) t3_7_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu18) t3_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 8) % F.per) = U20 := by rw [show (3 + F.L 8) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu20) t3_8_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu20) t3_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 9) % F.per) = U22 := by rw [show (3 + F.L 9) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu22) t3_9_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu22) t3_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 10) % F.per) = U24 := by rw [show (3 + F.L 10) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu24) t3_10_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu24) t3_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 11) % F.per) = U26 := by rw [show (3 + F.L 11) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu26) t3_11_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu26) t3_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((3 + F.L 12) % F.per) = U28 := by rw [show (3 + F.L 12) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu28) t3_12_0)
      (Fam.trans_coarse (by decide) (e3) hq (ichk_sound uo3) (ichk_sound iu28) t3_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 3) _ _ _ _ _ _ _; rw [e3]; exact ichk_sound bo3) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t4_0_0 : tchk F.r F.a F.b U4 U5 0 0 = true := by decide +kernel

theorem t4_1_0 : tchk F.r F.a F.b U4 U7 1 0 = true := by decide +kernel

theorem t4_1_1 : tchk F.r F.a F.b U4 U7 1 1 = true := by decide +kernel

theorem t4_2_0 : tchk F.r F.a F.b U4 U9 2 0 = true := by decide +kernel

theorem t4_2_3 : tchk F.r F.a F.b U4 U9 2 3 = true := by decide +kernel

theorem t4_3_0 : tchk F.r F.a F.b O4 I11 3 0 = true := by decide +kernel

theorem t4_3_7 : tchk F.r F.a F.b O4 I11 3 7 = true := by decide +kernel

theorem t4_4_0 : tchk F.r F.a F.b O4 I13 4 0 = true := by decide +kernel

theorem t4_4_15 : tchk F.r F.a F.b O4 I13 4 15 = true := by decide +kernel

theorem t4_5_0 : tchk F.r F.a F.b O4 I15 5 0 = true := by decide +kernel

theorem t4_5_31 : tchk F.r F.a F.b O4 I15 5 31 = true := by decide +kernel

theorem t4_6_0 : tchk F.r F.a F.b O4 I17 6 0 = true := by decide +kernel

theorem t4_6_63 : tchk F.r F.a F.b O4 I17 6 63 = true := by decide +kernel

theorem t4_7_0 : tchk F.r F.a F.b O4 I19 7 0 = true := by decide +kernel

theorem t4_7_127 : tchk F.r F.a F.b O4 I19 7 127 = true := by decide +kernel

theorem t4_8_0 : tchk F.r F.a F.b O4 I21 8 0 = true := by decide +kernel

theorem t4_8_255 : tchk F.r F.a F.b O4 I21 8 255 = true := by decide +kernel

theorem t4_9_0 : tchk F.r F.a F.b O4 I23 9 0 = true := by decide +kernel

theorem t4_9_511 : tchk F.r F.a F.b O4 I23 9 511 = true := by decide +kernel

theorem t4_10_0 : tchk F.r F.a F.b O4 I25 10 0 = true := by decide +kernel

theorem t4_10_1023 : tchk F.r F.a F.b O4 I25 10 1023 = true := by decide +kernel

theorem t4_11_0 : tchk F.r F.a F.b O4 I27 11 0 = true := by decide +kernel

theorem t4_11_2047 : tchk F.r F.a F.b O4 I27 11 2047 = true := by decide +kernel

theorem t4_12_0 : tchk F.r F.a F.b O4 I29 12 0 = true := by decide +kernel

theorem t4_12_4095 : tchk F.r F.a F.b O4 I29 12 4095 = true := by decide +kernel

theorem ph4 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 4 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 0) % F.per) = U5 := by rw [show (4 + F.L 0) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e4) hq t4_0_0)
      (Fam.trans_of_tchk (e4) hq t4_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 1) % F.per) = U7 := by rw [show (4 + F.L 1) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e4) hq t4_1_0)
      (Fam.trans_of_tchk (e4) hq t4_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 2) % F.per) = U9 := by rw [show (4 + F.L 2) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e4) hq t4_2_0)
      (Fam.trans_of_tchk (e4) hq t4_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 3) % F.per) = U11 := by rw [show (4 + F.L 3) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu11) t4_3_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu11) t4_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 4) % F.per) = U13 := by rw [show (4 + F.L 4) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu13) t4_4_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu13) t4_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 5) % F.per) = U15 := by rw [show (4 + F.L 5) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu15) t4_5_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu15) t4_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 6) % F.per) = U17 := by rw [show (4 + F.L 6) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu17) t4_6_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu17) t4_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 7) % F.per) = U19 := by rw [show (4 + F.L 7) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu19) t4_7_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu19) t4_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 8) % F.per) = U21 := by rw [show (4 + F.L 8) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu21) t4_8_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu21) t4_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 9) % F.per) = U23 := by rw [show (4 + F.L 9) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu23) t4_9_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu23) t4_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 10) % F.per) = U25 := by rw [show (4 + F.L 10) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu25) t4_10_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu25) t4_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 11) % F.per) = U27 := by rw [show (4 + F.L 11) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu27) t4_11_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu27) t4_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((4 + F.L 12) % F.per) = U29 := by rw [show (4 + F.L 12) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu29) t4_12_0)
      (Fam.trans_coarse (by decide) (e4) hq (ichk_sound uo4) (ichk_sound iu29) t4_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 4) _ _ _ _ _ _ _; rw [e4]; exact ichk_sound bo4) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t5_0_0 : tchk F.r F.a F.b U5 U6 0 0 = true := by decide +kernel

theorem t5_1_0 : tchk F.r F.a F.b U5 U8 1 0 = true := by decide +kernel

theorem t5_1_1 : tchk F.r F.a F.b U5 U8 1 1 = true := by decide +kernel

theorem t5_2_0 : tchk F.r F.a F.b U5 U10 2 0 = true := by decide +kernel

theorem t5_2_3 : tchk F.r F.a F.b U5 U10 2 3 = true := by decide +kernel

theorem t5_3_0 : tchk F.r F.a F.b O5 I12 3 0 = true := by decide +kernel

theorem t5_3_7 : tchk F.r F.a F.b O5 I12 3 7 = true := by decide +kernel

theorem t5_4_0 : tchk F.r F.a F.b O5 I14 4 0 = true := by decide +kernel

theorem t5_4_15 : tchk F.r F.a F.b O5 I14 4 15 = true := by decide +kernel

theorem t5_5_0 : tchk F.r F.a F.b O5 I16 5 0 = true := by decide +kernel

theorem t5_5_31 : tchk F.r F.a F.b O5 I16 5 31 = true := by decide +kernel

theorem t5_6_0 : tchk F.r F.a F.b O5 I18 6 0 = true := by decide +kernel

theorem t5_6_63 : tchk F.r F.a F.b O5 I18 6 63 = true := by decide +kernel

theorem t5_7_0 : tchk F.r F.a F.b O5 I20 7 0 = true := by decide +kernel

theorem t5_7_127 : tchk F.r F.a F.b O5 I20 7 127 = true := by decide +kernel

theorem t5_8_0 : tchk F.r F.a F.b O5 I22 8 0 = true := by decide +kernel

theorem t5_8_255 : tchk F.r F.a F.b O5 I22 8 255 = true := by decide +kernel

theorem t5_9_0 : tchk F.r F.a F.b O5 I24 9 0 = true := by decide +kernel

theorem t5_9_511 : tchk F.r F.a F.b O5 I24 9 511 = true := by decide +kernel

theorem t5_10_0 : tchk F.r F.a F.b O5 I26 10 0 = true := by decide +kernel

theorem t5_10_1023 : tchk F.r F.a F.b O5 I26 10 1023 = true := by decide +kernel

theorem t5_11_0 : tchk F.r F.a F.b O5 I28 11 0 = true := by decide +kernel

theorem t5_11_2047 : tchk F.r F.a F.b O5 I28 11 2047 = true := by decide +kernel

theorem t5_12_0 : tchk F.r F.a F.b O5 I30 12 0 = true := by decide +kernel

theorem t5_12_4095 : tchk F.r F.a F.b O5 I30 12 4095 = true := by decide +kernel

theorem ph5 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 5 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 0) % F.per) = U6 := by rw [show (5 + F.L 0) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e5) hq t5_0_0)
      (Fam.trans_of_tchk (e5) hq t5_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 1) % F.per) = U8 := by rw [show (5 + F.L 1) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e5) hq t5_1_0)
      (Fam.trans_of_tchk (e5) hq t5_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 2) % F.per) = U10 := by rw [show (5 + F.L 2) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e5) hq t5_2_0)
      (Fam.trans_of_tchk (e5) hq t5_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 3) % F.per) = U12 := by rw [show (5 + F.L 3) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu12) t5_3_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu12) t5_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 4) % F.per) = U14 := by rw [show (5 + F.L 4) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu14) t5_4_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu14) t5_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 5) % F.per) = U16 := by rw [show (5 + F.L 5) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu16) t5_5_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu16) t5_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 6) % F.per) = U18 := by rw [show (5 + F.L 6) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu18) t5_6_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu18) t5_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 7) % F.per) = U20 := by rw [show (5 + F.L 7) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu20) t5_7_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu20) t5_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 8) % F.per) = U22 := by rw [show (5 + F.L 8) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu22) t5_8_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu22) t5_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 9) % F.per) = U24 := by rw [show (5 + F.L 9) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu24) t5_9_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu24) t5_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 10) % F.per) = U26 := by rw [show (5 + F.L 10) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu26) t5_10_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu26) t5_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 11) % F.per) = U28 := by rw [show (5 + F.L 11) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu28) t5_11_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu28) t5_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((5 + F.L 12) % F.per) = U30 := by rw [show (5 + F.L 12) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu30) t5_12_0)
      (Fam.trans_coarse (by decide) (e5) hq (ichk_sound uo5) (ichk_sound iu30) t5_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 5) _ _ _ _ _ _ _; rw [e5]; exact ichk_sound bo5) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t6_0_0 : tchk F.r F.a F.b U6 U7 0 0 = true := by decide +kernel

theorem t6_1_0 : tchk F.r F.a F.b U6 U9 1 0 = true := by decide +kernel

theorem t6_1_1 : tchk F.r F.a F.b U6 U9 1 1 = true := by decide +kernel

theorem t6_2_0 : tchk F.r F.a F.b U6 U11 2 0 = true := by decide +kernel

theorem t6_2_3 : tchk F.r F.a F.b U6 U11 2 3 = true := by decide +kernel

theorem t6_3_0 : tchk F.r F.a F.b O6 I13 3 0 = true := by decide +kernel

theorem t6_3_7 : tchk F.r F.a F.b O6 I13 3 7 = true := by decide +kernel

theorem t6_4_0 : tchk F.r F.a F.b O6 I15 4 0 = true := by decide +kernel

theorem t6_4_15 : tchk F.r F.a F.b O6 I15 4 15 = true := by decide +kernel

theorem t6_5_0 : tchk F.r F.a F.b O6 I17 5 0 = true := by decide +kernel

theorem t6_5_31 : tchk F.r F.a F.b O6 I17 5 31 = true := by decide +kernel

theorem t6_6_0 : tchk F.r F.a F.b O6 I19 6 0 = true := by decide +kernel

theorem t6_6_63 : tchk F.r F.a F.b O6 I19 6 63 = true := by decide +kernel

theorem t6_7_0 : tchk F.r F.a F.b O6 I21 7 0 = true := by decide +kernel

theorem t6_7_127 : tchk F.r F.a F.b O6 I21 7 127 = true := by decide +kernel

theorem t6_8_0 : tchk F.r F.a F.b O6 I23 8 0 = true := by decide +kernel

theorem t6_8_255 : tchk F.r F.a F.b O6 I23 8 255 = true := by decide +kernel

theorem t6_9_0 : tchk F.r F.a F.b O6 I25 9 0 = true := by decide +kernel

theorem t6_9_511 : tchk F.r F.a F.b O6 I25 9 511 = true := by decide +kernel

theorem t6_10_0 : tchk F.r F.a F.b O6 I27 10 0 = true := by decide +kernel

theorem t6_10_1023 : tchk F.r F.a F.b O6 I27 10 1023 = true := by decide +kernel

theorem t6_11_0 : tchk F.r F.a F.b O6 I29 11 0 = true := by decide +kernel

theorem t6_11_2047 : tchk F.r F.a F.b O6 I29 11 2047 = true := by decide +kernel

theorem t6_12_0 : tchk F.r F.a F.b O6 I31 12 0 = true := by decide +kernel

theorem t6_12_4095 : tchk F.r F.a F.b O6 I31 12 4095 = true := by decide +kernel

theorem ph6 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 6 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 0) % F.per) = U7 := by rw [show (6 + F.L 0) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e6) hq t6_0_0)
      (Fam.trans_of_tchk (e6) hq t6_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 1) % F.per) = U9 := by rw [show (6 + F.L 1) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e6) hq t6_1_0)
      (Fam.trans_of_tchk (e6) hq t6_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 2) % F.per) = U11 := by rw [show (6 + F.L 2) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e6) hq t6_2_0)
      (Fam.trans_of_tchk (e6) hq t6_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 3) % F.per) = U13 := by rw [show (6 + F.L 3) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu13) t6_3_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu13) t6_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 4) % F.per) = U15 := by rw [show (6 + F.L 4) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu15) t6_4_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu15) t6_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 5) % F.per) = U17 := by rw [show (6 + F.L 5) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu17) t6_5_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu17) t6_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 6) % F.per) = U19 := by rw [show (6 + F.L 6) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu19) t6_6_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu19) t6_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 7) % F.per) = U21 := by rw [show (6 + F.L 7) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu21) t6_7_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu21) t6_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 8) % F.per) = U23 := by rw [show (6 + F.L 8) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu23) t6_8_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu23) t6_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 9) % F.per) = U25 := by rw [show (6 + F.L 9) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu25) t6_9_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu25) t6_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 10) % F.per) = U27 := by rw [show (6 + F.L 10) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu27) t6_10_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu27) t6_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 11) % F.per) = U29 := by rw [show (6 + F.L 11) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu29) t6_11_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu29) t6_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((6 + F.L 12) % F.per) = U31 := by rw [show (6 + F.L 12) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu31) t6_12_0)
      (Fam.trans_coarse (by decide) (e6) hq (ichk_sound uo6) (ichk_sound iu31) t6_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 6) _ _ _ _ _ _ _; rw [e6]; exact ichk_sound bo6) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t7_0_0 : tchk F.r F.a F.b U7 U8 0 0 = true := by decide +kernel

theorem t7_1_0 : tchk F.r F.a F.b U7 U10 1 0 = true := by decide +kernel

theorem t7_1_1 : tchk F.r F.a F.b U7 U10 1 1 = true := by decide +kernel

theorem t7_2_0 : tchk F.r F.a F.b U7 U12 2 0 = true := by decide +kernel

theorem t7_2_3 : tchk F.r F.a F.b U7 U12 2 3 = true := by decide +kernel

theorem t7_3_0 : tchk F.r F.a F.b O7 I14 3 0 = true := by decide +kernel

theorem t7_3_7 : tchk F.r F.a F.b O7 I14 3 7 = true := by decide +kernel

theorem t7_4_0 : tchk F.r F.a F.b O7 I16 4 0 = true := by decide +kernel

theorem t7_4_15 : tchk F.r F.a F.b O7 I16 4 15 = true := by decide +kernel

theorem t7_5_0 : tchk F.r F.a F.b O7 I18 5 0 = true := by decide +kernel

theorem t7_5_31 : tchk F.r F.a F.b O7 I18 5 31 = true := by decide +kernel

theorem t7_6_0 : tchk F.r F.a F.b O7 I20 6 0 = true := by decide +kernel

theorem t7_6_63 : tchk F.r F.a F.b O7 I20 6 63 = true := by decide +kernel

theorem t7_7_0 : tchk F.r F.a F.b O7 I22 7 0 = true := by decide +kernel

theorem t7_7_127 : tchk F.r F.a F.b O7 I22 7 127 = true := by decide +kernel

theorem t7_8_0 : tchk F.r F.a F.b O7 I24 8 0 = true := by decide +kernel

theorem t7_8_255 : tchk F.r F.a F.b O7 I24 8 255 = true := by decide +kernel

theorem t7_9_0 : tchk F.r F.a F.b O7 I26 9 0 = true := by decide +kernel

theorem t7_9_511 : tchk F.r F.a F.b O7 I26 9 511 = true := by decide +kernel

theorem t7_10_0 : tchk F.r F.a F.b O7 I28 10 0 = true := by decide +kernel

theorem t7_10_1023 : tchk F.r F.a F.b O7 I28 10 1023 = true := by decide +kernel

theorem t7_11_0 : tchk F.r F.a F.b O7 I30 11 0 = true := by decide +kernel

theorem t7_11_2047 : tchk F.r F.a F.b O7 I30 11 2047 = true := by decide +kernel

theorem t7_12_0 : tchk F.r F.a F.b O7 I32 12 0 = true := by decide +kernel

theorem t7_12_4095 : tchk F.r F.a F.b O7 I32 12 4095 = true := by decide +kernel

theorem ph7 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 7 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 0) % F.per) = U8 := by rw [show (7 + F.L 0) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e7) hq t7_0_0)
      (Fam.trans_of_tchk (e7) hq t7_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 1) % F.per) = U10 := by rw [show (7 + F.L 1) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e7) hq t7_1_0)
      (Fam.trans_of_tchk (e7) hq t7_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 2) % F.per) = U12 := by rw [show (7 + F.L 2) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e7) hq t7_2_0)
      (Fam.trans_of_tchk (e7) hq t7_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 3) % F.per) = U14 := by rw [show (7 + F.L 3) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu14) t7_3_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu14) t7_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 4) % F.per) = U16 := by rw [show (7 + F.L 4) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu16) t7_4_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu16) t7_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 5) % F.per) = U18 := by rw [show (7 + F.L 5) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu18) t7_5_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu18) t7_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 6) % F.per) = U20 := by rw [show (7 + F.L 6) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu20) t7_6_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu20) t7_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 7) % F.per) = U22 := by rw [show (7 + F.L 7) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu22) t7_7_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu22) t7_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 8) % F.per) = U24 := by rw [show (7 + F.L 8) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu24) t7_8_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu24) t7_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 9) % F.per) = U26 := by rw [show (7 + F.L 9) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu26) t7_9_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu26) t7_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 10) % F.per) = U28 := by rw [show (7 + F.L 10) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu28) t7_10_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu28) t7_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 11) % F.per) = U30 := by rw [show (7 + F.L 11) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu30) t7_11_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu30) t7_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((7 + F.L 12) % F.per) = U32 := by rw [show (7 + F.L 12) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu32) t7_12_0)
      (Fam.trans_coarse (by decide) (e7) hq (ichk_sound uo7) (ichk_sound iu32) t7_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 7) _ _ _ _ _ _ _; rw [e7]; exact ichk_sound bo7) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t8_0_0 : tchk F.r F.a F.b U8 U9 0 0 = true := by decide +kernel

theorem t8_1_0 : tchk F.r F.a F.b U8 U11 1 0 = true := by decide +kernel

theorem t8_1_1 : tchk F.r F.a F.b U8 U11 1 1 = true := by decide +kernel

theorem t8_2_0 : tchk F.r F.a F.b U8 U13 2 0 = true := by decide +kernel

theorem t8_2_3 : tchk F.r F.a F.b U8 U13 2 3 = true := by decide +kernel

theorem t8_3_0 : tchk F.r F.a F.b O8 I15 3 0 = true := by decide +kernel

theorem t8_3_7 : tchk F.r F.a F.b O8 I15 3 7 = true := by decide +kernel

theorem t8_4_0 : tchk F.r F.a F.b O8 I17 4 0 = true := by decide +kernel

theorem t8_4_15 : tchk F.r F.a F.b O8 I17 4 15 = true := by decide +kernel

theorem t8_5_0 : tchk F.r F.a F.b O8 I19 5 0 = true := by decide +kernel

theorem t8_5_31 : tchk F.r F.a F.b O8 I19 5 31 = true := by decide +kernel

theorem t8_6_0 : tchk F.r F.a F.b O8 I21 6 0 = true := by decide +kernel

theorem t8_6_63 : tchk F.r F.a F.b O8 I21 6 63 = true := by decide +kernel

theorem t8_7_0 : tchk F.r F.a F.b O8 I23 7 0 = true := by decide +kernel

theorem t8_7_127 : tchk F.r F.a F.b O8 I23 7 127 = true := by decide +kernel

theorem t8_8_0 : tchk F.r F.a F.b O8 I25 8 0 = true := by decide +kernel

theorem t8_8_255 : tchk F.r F.a F.b O8 I25 8 255 = true := by decide +kernel

theorem t8_9_0 : tchk F.r F.a F.b O8 I27 9 0 = true := by decide +kernel

theorem t8_9_511 : tchk F.r F.a F.b O8 I27 9 511 = true := by decide +kernel

theorem t8_10_0 : tchk F.r F.a F.b O8 I29 10 0 = true := by decide +kernel

theorem t8_10_1023 : tchk F.r F.a F.b O8 I29 10 1023 = true := by decide +kernel

theorem t8_11_0 : tchk F.r F.a F.b O8 I31 11 0 = true := by decide +kernel

theorem t8_11_2047 : tchk F.r F.a F.b O8 I31 11 2047 = true := by decide +kernel

theorem t8_12_0 : tchk F.r F.a F.b O8 I33 12 0 = true := by decide +kernel

theorem t8_12_4095 : tchk F.r F.a F.b O8 I33 12 4095 = true := by decide +kernel

theorem ph8 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 8 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 0) % F.per) = U9 := by rw [show (8 + F.L 0) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e8) hq t8_0_0)
      (Fam.trans_of_tchk (e8) hq t8_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 1) % F.per) = U11 := by rw [show (8 + F.L 1) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e8) hq t8_1_0)
      (Fam.trans_of_tchk (e8) hq t8_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 2) % F.per) = U13 := by rw [show (8 + F.L 2) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e8) hq t8_2_0)
      (Fam.trans_of_tchk (e8) hq t8_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 3) % F.per) = U15 := by rw [show (8 + F.L 3) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu15) t8_3_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu15) t8_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 4) % F.per) = U17 := by rw [show (8 + F.L 4) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu17) t8_4_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu17) t8_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 5) % F.per) = U19 := by rw [show (8 + F.L 5) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu19) t8_5_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu19) t8_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 6) % F.per) = U21 := by rw [show (8 + F.L 6) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu21) t8_6_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu21) t8_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 7) % F.per) = U23 := by rw [show (8 + F.L 7) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu23) t8_7_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu23) t8_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 8) % F.per) = U25 := by rw [show (8 + F.L 8) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu25) t8_8_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu25) t8_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 9) % F.per) = U27 := by rw [show (8 + F.L 9) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu27) t8_9_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu27) t8_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 10) % F.per) = U29 := by rw [show (8 + F.L 10) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu29) t8_10_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu29) t8_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 11) % F.per) = U31 := by rw [show (8 + F.L 11) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu31) t8_11_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu31) t8_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((8 + F.L 12) % F.per) = U33 := by rw [show (8 + F.L 12) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu33) t8_12_0)
      (Fam.trans_coarse (by decide) (e8) hq (ichk_sound uo8) (ichk_sound iu33) t8_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 8) _ _ _ _ _ _ _; rw [e8]; exact ichk_sound bo8) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

end Converge.Hd
