import Converge.Hd.Pre1

namespace Converge.Hd

open Converge

theorem t45_0_0 : tchk F.r F.a F.b U45 U46 0 0 = true := by decide +kernel

theorem t45_1_0 : tchk F.r F.a F.b U45 U48 1 0 = true := by decide +kernel

theorem t45_1_1 : tchk F.r F.a F.b U45 U48 1 1 = true := by decide +kernel

theorem t45_2_0 : tchk F.r F.a F.b U45 U50 2 0 = true := by decide +kernel

theorem t45_2_3 : tchk F.r F.a F.b U45 U50 2 3 = true := by decide +kernel

theorem t45_3_0 : tchk F.r F.a F.b O45 I52 3 0 = true := by decide +kernel

theorem t45_3_7 : tchk F.r F.a F.b O45 I52 3 7 = true := by decide +kernel

theorem t45_4_0 : tchk F.r F.a F.b O45 I0 4 0 = true := by decide +kernel

theorem t45_4_15 : tchk F.r F.a F.b O45 I0 4 15 = true := by decide +kernel

theorem t45_5_0 : tchk F.r F.a F.b O45 I2 5 0 = true := by decide +kernel

theorem t45_5_31 : tchk F.r F.a F.b O45 I2 5 31 = true := by decide +kernel

theorem t45_6_0 : tchk F.r F.a F.b O45 I4 6 0 = true := by decide +kernel

theorem t45_6_63 : tchk F.r F.a F.b O45 I4 6 63 = true := by decide +kernel

theorem t45_7_0 : tchk F.r F.a F.b O45 I6 7 0 = true := by decide +kernel

theorem t45_7_127 : tchk F.r F.a F.b O45 I6 7 127 = true := by decide +kernel

theorem t45_8_0 : tchk F.r F.a F.b O45 I8 8 0 = true := by decide +kernel

theorem t45_8_255 : tchk F.r F.a F.b O45 I8 8 255 = true := by decide +kernel

theorem t45_9_0 : tchk F.r F.a F.b O45 I10 9 0 = true := by decide +kernel

theorem t45_9_511 : tchk F.r F.a F.b O45 I10 9 511 = true := by decide +kernel

theorem t45_10_0 : tchk F.r F.a F.b O45 I12 10 0 = true := by decide +kernel

theorem t45_10_1023 : tchk F.r F.a F.b O45 I12 10 1023 = true := by decide +kernel

theorem t45_11_0 : tchk F.r F.a F.b O45 I14 11 0 = true := by decide +kernel

theorem t45_11_2047 : tchk F.r F.a F.b O45 I14 11 2047 = true := by decide +kernel

theorem t45_12_0 : tchk F.r F.a F.b O45 I16 12 0 = true := by decide +kernel

theorem t45_12_4095 : tchk F.r F.a F.b O45 I16 12 4095 = true := by decide +kernel

theorem ph45 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 45 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 0) % F.per) = U46 := by rw [show (45 + F.L 0) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e45) hq t45_0_0)
      (Fam.trans_of_tchk (e45) hq t45_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 1) % F.per) = U48 := by rw [show (45 + F.L 1) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e45) hq t45_1_0)
      (Fam.trans_of_tchk (e45) hq t45_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 2) % F.per) = U50 := by rw [show (45 + F.L 2) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e45) hq t45_2_0)
      (Fam.trans_of_tchk (e45) hq t45_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 3) % F.per) = U52 := by rw [show (45 + F.L 3) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu52) t45_3_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu52) t45_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 4) % F.per) = U0 := by rw [show (45 + F.L 4) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu0) t45_4_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu0) t45_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 5) % F.per) = U2 := by rw [show (45 + F.L 5) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu2) t45_5_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu2) t45_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 6) % F.per) = U4 := by rw [show (45 + F.L 6) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu4) t45_6_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu4) t45_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 7) % F.per) = U6 := by rw [show (45 + F.L 7) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu6) t45_7_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu6) t45_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 8) % F.per) = U8 := by rw [show (45 + F.L 8) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu8) t45_8_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu8) t45_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 9) % F.per) = U10 := by rw [show (45 + F.L 9) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu10) t45_9_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu10) t45_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 10) % F.per) = U12 := by rw [show (45 + F.L 10) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu12) t45_10_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu12) t45_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 11) % F.per) = U14 := by rw [show (45 + F.L 11) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu14) t45_11_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu14) t45_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((45 + F.L 12) % F.per) = U16 := by rw [show (45 + F.L 12) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu16) t45_12_0)
      (Fam.trans_coarse (by decide) (e45) hq (ichk_sound uo45) (ichk_sound iu16) t45_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 45) _ _ _ _ _ _ _; rw [e45]; exact ichk_sound bo45) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t46_0_0 : tchk F.r F.a F.b U46 U47 0 0 = true := by decide +kernel

theorem t46_1_0 : tchk F.r F.a F.b U46 U49 1 0 = true := by decide +kernel

theorem t46_1_1 : tchk F.r F.a F.b U46 U49 1 1 = true := by decide +kernel

theorem t46_2_0 : tchk F.r F.a F.b U46 U51 2 0 = true := by decide +kernel

theorem t46_2_3 : tchk F.r F.a F.b U46 U51 2 3 = true := by decide +kernel

theorem t46_3_0 : tchk F.r F.a F.b O46 I53 3 0 = true := by decide +kernel

theorem t46_3_7 : tchk F.r F.a F.b O46 I53 3 7 = true := by decide +kernel

theorem t46_4_0 : tchk F.r F.a F.b O46 I1 4 0 = true := by decide +kernel

theorem t46_4_15 : tchk F.r F.a F.b O46 I1 4 15 = true := by decide +kernel

theorem t46_5_0 : tchk F.r F.a F.b O46 I3 5 0 = true := by decide +kernel

theorem t46_5_31 : tchk F.r F.a F.b O46 I3 5 31 = true := by decide +kernel

theorem t46_6_0 : tchk F.r F.a F.b O46 I5 6 0 = true := by decide +kernel

theorem t46_6_63 : tchk F.r F.a F.b O46 I5 6 63 = true := by decide +kernel

theorem t46_7_0 : tchk F.r F.a F.b O46 I7 7 0 = true := by decide +kernel

theorem t46_7_127 : tchk F.r F.a F.b O46 I7 7 127 = true := by decide +kernel

theorem t46_8_0 : tchk F.r F.a F.b O46 I9 8 0 = true := by decide +kernel

theorem t46_8_255 : tchk F.r F.a F.b O46 I9 8 255 = true := by decide +kernel

theorem t46_9_0 : tchk F.r F.a F.b O46 I11 9 0 = true := by decide +kernel

theorem t46_9_511 : tchk F.r F.a F.b O46 I11 9 511 = true := by decide +kernel

theorem t46_10_0 : tchk F.r F.a F.b O46 I13 10 0 = true := by decide +kernel

theorem t46_10_1023 : tchk F.r F.a F.b O46 I13 10 1023 = true := by decide +kernel

theorem t46_11_0 : tchk F.r F.a F.b O46 I15 11 0 = true := by decide +kernel

theorem t46_11_2047 : tchk F.r F.a F.b O46 I15 11 2047 = true := by decide +kernel

theorem t46_12_0 : tchk F.r F.a F.b O46 I17 12 0 = true := by decide +kernel

theorem t46_12_4095 : tchk F.r F.a F.b O46 I17 12 4095 = true := by decide +kernel

theorem ph46 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 46 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 0) % F.per) = U47 := by rw [show (46 + F.L 0) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e46) hq t46_0_0)
      (Fam.trans_of_tchk (e46) hq t46_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 1) % F.per) = U49 := by rw [show (46 + F.L 1) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e46) hq t46_1_0)
      (Fam.trans_of_tchk (e46) hq t46_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 2) % F.per) = U51 := by rw [show (46 + F.L 2) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e46) hq t46_2_0)
      (Fam.trans_of_tchk (e46) hq t46_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 3) % F.per) = U53 := by rw [show (46 + F.L 3) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu53) t46_3_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu53) t46_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 4) % F.per) = U1 := by rw [show (46 + F.L 4) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu1) t46_4_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu1) t46_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 5) % F.per) = U3 := by rw [show (46 + F.L 5) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu3) t46_5_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu3) t46_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 6) % F.per) = U5 := by rw [show (46 + F.L 6) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu5) t46_6_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu5) t46_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 7) % F.per) = U7 := by rw [show (46 + F.L 7) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu7) t46_7_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu7) t46_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 8) % F.per) = U9 := by rw [show (46 + F.L 8) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu9) t46_8_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu9) t46_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 9) % F.per) = U11 := by rw [show (46 + F.L 9) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu11) t46_9_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu11) t46_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 10) % F.per) = U13 := by rw [show (46 + F.L 10) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu13) t46_10_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu13) t46_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 11) % F.per) = U15 := by rw [show (46 + F.L 11) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu15) t46_11_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu15) t46_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((46 + F.L 12) % F.per) = U17 := by rw [show (46 + F.L 12) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu17) t46_12_0)
      (Fam.trans_coarse (by decide) (e46) hq (ichk_sound uo46) (ichk_sound iu17) t46_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 46) _ _ _ _ _ _ _; rw [e46]; exact ichk_sound bo46) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t47_0_0 : tchk F.r F.a F.b U47 U48 0 0 = true := by decide +kernel

theorem t47_1_0 : tchk F.r F.a F.b U47 U50 1 0 = true := by decide +kernel

theorem t47_1_1 : tchk F.r F.a F.b U47 U50 1 1 = true := by decide +kernel

theorem t47_2_0 : tchk F.r F.a F.b U47 U52 2 0 = true := by decide +kernel

theorem t47_2_3 : tchk F.r F.a F.b U47 U52 2 3 = true := by decide +kernel

theorem t47_3_0 : tchk F.r F.a F.b O47 I0 3 0 = true := by decide +kernel

theorem t47_3_7 : tchk F.r F.a F.b O47 I0 3 7 = true := by decide +kernel

theorem t47_4_0 : tchk F.r F.a F.b O47 I2 4 0 = true := by decide +kernel

theorem t47_4_15 : tchk F.r F.a F.b O47 I2 4 15 = true := by decide +kernel

theorem t47_5_0 : tchk F.r F.a F.b O47 I4 5 0 = true := by decide +kernel

theorem t47_5_31 : tchk F.r F.a F.b O47 I4 5 31 = true := by decide +kernel

theorem t47_6_0 : tchk F.r F.a F.b O47 I6 6 0 = true := by decide +kernel

theorem t47_6_63 : tchk F.r F.a F.b O47 I6 6 63 = true := by decide +kernel

theorem t47_7_0 : tchk F.r F.a F.b O47 I8 7 0 = true := by decide +kernel

theorem t47_7_127 : tchk F.r F.a F.b O47 I8 7 127 = true := by decide +kernel

theorem t47_8_0 : tchk F.r F.a F.b O47 I10 8 0 = true := by decide +kernel

theorem t47_8_255 : tchk F.r F.a F.b O47 I10 8 255 = true := by decide +kernel

theorem t47_9_0 : tchk F.r F.a F.b O47 I12 9 0 = true := by decide +kernel

theorem t47_9_511 : tchk F.r F.a F.b O47 I12 9 511 = true := by decide +kernel

theorem t47_10_0 : tchk F.r F.a F.b O47 I14 10 0 = true := by decide +kernel

theorem t47_10_1023 : tchk F.r F.a F.b O47 I14 10 1023 = true := by decide +kernel

theorem t47_11_0 : tchk F.r F.a F.b O47 I16 11 0 = true := by decide +kernel

theorem t47_11_2047 : tchk F.r F.a F.b O47 I16 11 2047 = true := by decide +kernel

theorem t47_12_0 : tchk F.r F.a F.b O47 I18 12 0 = true := by decide +kernel

theorem t47_12_4095 : tchk F.r F.a F.b O47 I18 12 4095 = true := by decide +kernel

theorem ph47 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 47 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 0) % F.per) = U48 := by rw [show (47 + F.L 0) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e47) hq t47_0_0)
      (Fam.trans_of_tchk (e47) hq t47_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 1) % F.per) = U50 := by rw [show (47 + F.L 1) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e47) hq t47_1_0)
      (Fam.trans_of_tchk (e47) hq t47_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 2) % F.per) = U52 := by rw [show (47 + F.L 2) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e47) hq t47_2_0)
      (Fam.trans_of_tchk (e47) hq t47_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 3) % F.per) = U0 := by rw [show (47 + F.L 3) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu0) t47_3_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu0) t47_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 4) % F.per) = U2 := by rw [show (47 + F.L 4) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu2) t47_4_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu2) t47_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 5) % F.per) = U4 := by rw [show (47 + F.L 5) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu4) t47_5_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu4) t47_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 6) % F.per) = U6 := by rw [show (47 + F.L 6) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu6) t47_6_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu6) t47_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 7) % F.per) = U8 := by rw [show (47 + F.L 7) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu8) t47_7_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu8) t47_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 8) % F.per) = U10 := by rw [show (47 + F.L 8) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu10) t47_8_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu10) t47_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 9) % F.per) = U12 := by rw [show (47 + F.L 9) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu12) t47_9_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu12) t47_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 10) % F.per) = U14 := by rw [show (47 + F.L 10) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu14) t47_10_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu14) t47_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 11) % F.per) = U16 := by rw [show (47 + F.L 11) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu16) t47_11_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu16) t47_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((47 + F.L 12) % F.per) = U18 := by rw [show (47 + F.L 12) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu18) t47_12_0)
      (Fam.trans_coarse (by decide) (e47) hq (ichk_sound uo47) (ichk_sound iu18) t47_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 47) _ _ _ _ _ _ _; rw [e47]; exact ichk_sound bo47) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t48_0_0 : tchk F.r F.a F.b U48 U49 0 0 = true := by decide +kernel

theorem t48_1_0 : tchk F.r F.a F.b U48 U51 1 0 = true := by decide +kernel

theorem t48_1_1 : tchk F.r F.a F.b U48 U51 1 1 = true := by decide +kernel

theorem t48_2_0 : tchk F.r F.a F.b U48 U53 2 0 = true := by decide +kernel

theorem t48_2_3 : tchk F.r F.a F.b U48 U53 2 3 = true := by decide +kernel

theorem t48_3_0 : tchk F.r F.a F.b O48 I1 3 0 = true := by decide +kernel

theorem t48_3_7 : tchk F.r F.a F.b O48 I1 3 7 = true := by decide +kernel

theorem t48_4_0 : tchk F.r F.a F.b O48 I3 4 0 = true := by decide +kernel

theorem t48_4_15 : tchk F.r F.a F.b O48 I3 4 15 = true := by decide +kernel

theorem t48_5_0 : tchk F.r F.a F.b O48 I5 5 0 = true := by decide +kernel

theorem t48_5_31 : tchk F.r F.a F.b O48 I5 5 31 = true := by decide +kernel

theorem t48_6_0 : tchk F.r F.a F.b O48 I7 6 0 = true := by decide +kernel

theorem t48_6_63 : tchk F.r F.a F.b O48 I7 6 63 = true := by decide +kernel

theorem t48_7_0 : tchk F.r F.a F.b O48 I9 7 0 = true := by decide +kernel

theorem t48_7_127 : tchk F.r F.a F.b O48 I9 7 127 = true := by decide +kernel

theorem t48_8_0 : tchk F.r F.a F.b O48 I11 8 0 = true := by decide +kernel

theorem t48_8_255 : tchk F.r F.a F.b O48 I11 8 255 = true := by decide +kernel

theorem t48_9_0 : tchk F.r F.a F.b O48 I13 9 0 = true := by decide +kernel

theorem t48_9_511 : tchk F.r F.a F.b O48 I13 9 511 = true := by decide +kernel

theorem t48_10_0 : tchk F.r F.a F.b O48 I15 10 0 = true := by decide +kernel

theorem t48_10_1023 : tchk F.r F.a F.b O48 I15 10 1023 = true := by decide +kernel

theorem t48_11_0 : tchk F.r F.a F.b O48 I17 11 0 = true := by decide +kernel

theorem t48_11_2047 : tchk F.r F.a F.b O48 I17 11 2047 = true := by decide +kernel

theorem t48_12_0 : tchk F.r F.a F.b O48 I19 12 0 = true := by decide +kernel

theorem t48_12_4095 : tchk F.r F.a F.b O48 I19 12 4095 = true := by decide +kernel

theorem ph48 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 48 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 0) % F.per) = U49 := by rw [show (48 + F.L 0) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e48) hq t48_0_0)
      (Fam.trans_of_tchk (e48) hq t48_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 1) % F.per) = U51 := by rw [show (48 + F.L 1) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e48) hq t48_1_0)
      (Fam.trans_of_tchk (e48) hq t48_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 2) % F.per) = U53 := by rw [show (48 + F.L 2) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e48) hq t48_2_0)
      (Fam.trans_of_tchk (e48) hq t48_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 3) % F.per) = U1 := by rw [show (48 + F.L 3) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu1) t48_3_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu1) t48_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 4) % F.per) = U3 := by rw [show (48 + F.L 4) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu3) t48_4_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu3) t48_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 5) % F.per) = U5 := by rw [show (48 + F.L 5) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu5) t48_5_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu5) t48_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 6) % F.per) = U7 := by rw [show (48 + F.L 6) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu7) t48_6_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu7) t48_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 7) % F.per) = U9 := by rw [show (48 + F.L 7) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu9) t48_7_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu9) t48_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 8) % F.per) = U11 := by rw [show (48 + F.L 8) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu11) t48_8_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu11) t48_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 9) % F.per) = U13 := by rw [show (48 + F.L 9) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu13) t48_9_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu13) t48_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 10) % F.per) = U15 := by rw [show (48 + F.L 10) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu15) t48_10_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu15) t48_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 11) % F.per) = U17 := by rw [show (48 + F.L 11) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu17) t48_11_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu17) t48_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((48 + F.L 12) % F.per) = U19 := by rw [show (48 + F.L 12) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu19) t48_12_0)
      (Fam.trans_coarse (by decide) (e48) hq (ichk_sound uo48) (ichk_sound iu19) t48_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 48) _ _ _ _ _ _ _; rw [e48]; exact ichk_sound bo48) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t49_0_0 : tchk F.r F.a F.b U49 U50 0 0 = true := by decide +kernel

theorem t49_1_0 : tchk F.r F.a F.b U49 U52 1 0 = true := by decide +kernel

theorem t49_1_1 : tchk F.r F.a F.b U49 U52 1 1 = true := by decide +kernel

theorem t49_2_0 : tchk F.r F.a F.b U49 U0 2 0 = true := by decide +kernel

theorem t49_2_3 : tchk F.r F.a F.b U49 U0 2 3 = true := by decide +kernel

theorem t49_3_0 : tchk F.r F.a F.b O49 I2 3 0 = true := by decide +kernel

theorem t49_3_7 : tchk F.r F.a F.b O49 I2 3 7 = true := by decide +kernel

theorem t49_4_0 : tchk F.r F.a F.b O49 I4 4 0 = true := by decide +kernel

theorem t49_4_15 : tchk F.r F.a F.b O49 I4 4 15 = true := by decide +kernel

theorem t49_5_0 : tchk F.r F.a F.b O49 I6 5 0 = true := by decide +kernel

theorem t49_5_31 : tchk F.r F.a F.b O49 I6 5 31 = true := by decide +kernel

theorem t49_6_0 : tchk F.r F.a F.b O49 I8 6 0 = true := by decide +kernel

theorem t49_6_63 : tchk F.r F.a F.b O49 I8 6 63 = true := by decide +kernel

theorem t49_7_0 : tchk F.r F.a F.b O49 I10 7 0 = true := by decide +kernel

theorem t49_7_127 : tchk F.r F.a F.b O49 I10 7 127 = true := by decide +kernel

theorem t49_8_0 : tchk F.r F.a F.b O49 I12 8 0 = true := by decide +kernel

theorem t49_8_255 : tchk F.r F.a F.b O49 I12 8 255 = true := by decide +kernel

theorem t49_9_0 : tchk F.r F.a F.b O49 I14 9 0 = true := by decide +kernel

theorem t49_9_511 : tchk F.r F.a F.b O49 I14 9 511 = true := by decide +kernel

theorem t49_10_0 : tchk F.r F.a F.b O49 I16 10 0 = true := by decide +kernel

theorem t49_10_1023 : tchk F.r F.a F.b O49 I16 10 1023 = true := by decide +kernel

theorem t49_11_0 : tchk F.r F.a F.b O49 I18 11 0 = true := by decide +kernel

theorem t49_11_2047 : tchk F.r F.a F.b O49 I18 11 2047 = true := by decide +kernel

theorem t49_12_0 : tchk F.r F.a F.b O49 I20 12 0 = true := by decide +kernel

theorem t49_12_4095 : tchk F.r F.a F.b O49 I20 12 4095 = true := by decide +kernel

theorem ph49 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 49 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 0) % F.per) = U50 := by rw [show (49 + F.L 0) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e49) hq t49_0_0)
      (Fam.trans_of_tchk (e49) hq t49_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 1) % F.per) = U52 := by rw [show (49 + F.L 1) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e49) hq t49_1_0)
      (Fam.trans_of_tchk (e49) hq t49_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 2) % F.per) = U0 := by rw [show (49 + F.L 2) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e49) hq t49_2_0)
      (Fam.trans_of_tchk (e49) hq t49_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 3) % F.per) = U2 := by rw [show (49 + F.L 3) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu2) t49_3_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu2) t49_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 4) % F.per) = U4 := by rw [show (49 + F.L 4) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu4) t49_4_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu4) t49_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 5) % F.per) = U6 := by rw [show (49 + F.L 5) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu6) t49_5_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu6) t49_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 6) % F.per) = U8 := by rw [show (49 + F.L 6) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu8) t49_6_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu8) t49_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 7) % F.per) = U10 := by rw [show (49 + F.L 7) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu10) t49_7_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu10) t49_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 8) % F.per) = U12 := by rw [show (49 + F.L 8) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu12) t49_8_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu12) t49_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 9) % F.per) = U14 := by rw [show (49 + F.L 9) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu14) t49_9_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu14) t49_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 10) % F.per) = U16 := by rw [show (49 + F.L 10) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu16) t49_10_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu16) t49_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 11) % F.per) = U18 := by rw [show (49 + F.L 11) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu18) t49_11_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu18) t49_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((49 + F.L 12) % F.per) = U20 := by rw [show (49 + F.L 12) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu20) t49_12_0)
      (Fam.trans_coarse (by decide) (e49) hq (ichk_sound uo49) (ichk_sound iu20) t49_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 49) _ _ _ _ _ _ _; rw [e49]; exact ichk_sound bo49) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t50_0_0 : tchk F.r F.a F.b U50 U51 0 0 = true := by decide +kernel

theorem t50_1_0 : tchk F.r F.a F.b U50 U53 1 0 = true := by decide +kernel

theorem t50_1_1 : tchk F.r F.a F.b U50 U53 1 1 = true := by decide +kernel

theorem t50_2_0 : tchk F.r F.a F.b U50 U1 2 0 = true := by decide +kernel

theorem t50_2_3 : tchk F.r F.a F.b U50 U1 2 3 = true := by decide +kernel

theorem t50_3_0 : tchk F.r F.a F.b O50 I3 3 0 = true := by decide +kernel

theorem t50_3_7 : tchk F.r F.a F.b O50 I3 3 7 = true := by decide +kernel

theorem t50_4_0 : tchk F.r F.a F.b O50 I5 4 0 = true := by decide +kernel

theorem t50_4_15 : tchk F.r F.a F.b O50 I5 4 15 = true := by decide +kernel

theorem t50_5_0 : tchk F.r F.a F.b O50 I7 5 0 = true := by decide +kernel

theorem t50_5_31 : tchk F.r F.a F.b O50 I7 5 31 = true := by decide +kernel

theorem t50_6_0 : tchk F.r F.a F.b O50 I9 6 0 = true := by decide +kernel

theorem t50_6_63 : tchk F.r F.a F.b O50 I9 6 63 = true := by decide +kernel

theorem t50_7_0 : tchk F.r F.a F.b O50 I11 7 0 = true := by decide +kernel

theorem t50_7_127 : tchk F.r F.a F.b O50 I11 7 127 = true := by decide +kernel

theorem t50_8_0 : tchk F.r F.a F.b O50 I13 8 0 = true := by decide +kernel

theorem t50_8_255 : tchk F.r F.a F.b O50 I13 8 255 = true := by decide +kernel

theorem t50_9_0 : tchk F.r F.a F.b O50 I15 9 0 = true := by decide +kernel

theorem t50_9_511 : tchk F.r F.a F.b O50 I15 9 511 = true := by decide +kernel

theorem t50_10_0 : tchk F.r F.a F.b O50 I17 10 0 = true := by decide +kernel

theorem t50_10_1023 : tchk F.r F.a F.b O50 I17 10 1023 = true := by decide +kernel

theorem t50_11_0 : tchk F.r F.a F.b O50 I19 11 0 = true := by decide +kernel

theorem t50_11_2047 : tchk F.r F.a F.b O50 I19 11 2047 = true := by decide +kernel

theorem t50_12_0 : tchk F.r F.a F.b O50 I21 12 0 = true := by decide +kernel

theorem t50_12_4095 : tchk F.r F.a F.b O50 I21 12 4095 = true := by decide +kernel

theorem ph50 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 50 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 0) % F.per) = U51 := by rw [show (50 + F.L 0) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e50) hq t50_0_0)
      (Fam.trans_of_tchk (e50) hq t50_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 1) % F.per) = U53 := by rw [show (50 + F.L 1) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e50) hq t50_1_0)
      (Fam.trans_of_tchk (e50) hq t50_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 2) % F.per) = U1 := by rw [show (50 + F.L 2) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e50) hq t50_2_0)
      (Fam.trans_of_tchk (e50) hq t50_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 3) % F.per) = U3 := by rw [show (50 + F.L 3) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu3) t50_3_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu3) t50_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 4) % F.per) = U5 := by rw [show (50 + F.L 4) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu5) t50_4_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu5) t50_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 5) % F.per) = U7 := by rw [show (50 + F.L 5) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu7) t50_5_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu7) t50_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 6) % F.per) = U9 := by rw [show (50 + F.L 6) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu9) t50_6_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu9) t50_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 7) % F.per) = U11 := by rw [show (50 + F.L 7) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu11) t50_7_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu11) t50_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 8) % F.per) = U13 := by rw [show (50 + F.L 8) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu13) t50_8_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu13) t50_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 9) % F.per) = U15 := by rw [show (50 + F.L 9) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu15) t50_9_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu15) t50_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 10) % F.per) = U17 := by rw [show (50 + F.L 10) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu17) t50_10_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu17) t50_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 11) % F.per) = U19 := by rw [show (50 + F.L 11) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu19) t50_11_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu19) t50_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((50 + F.L 12) % F.per) = U21 := by rw [show (50 + F.L 12) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu21) t50_12_0)
      (Fam.trans_coarse (by decide) (e50) hq (ichk_sound uo50) (ichk_sound iu21) t50_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 50) _ _ _ _ _ _ _; rw [e50]; exact ichk_sound bo50) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t51_0_0 : tchk F.r F.a F.b U51 U52 0 0 = true := by decide +kernel

theorem t51_1_0 : tchk F.r F.a F.b U51 U0 1 0 = true := by decide +kernel

theorem t51_1_1 : tchk F.r F.a F.b U51 U0 1 1 = true := by decide +kernel

theorem t51_2_0 : tchk F.r F.a F.b U51 U2 2 0 = true := by decide +kernel

theorem t51_2_3 : tchk F.r F.a F.b U51 U2 2 3 = true := by decide +kernel

theorem t51_3_0 : tchk F.r F.a F.b O51 I4 3 0 = true := by decide +kernel

theorem t51_3_7 : tchk F.r F.a F.b O51 I4 3 7 = true := by decide +kernel

theorem t51_4_0 : tchk F.r F.a F.b O51 I6 4 0 = true := by decide +kernel

theorem t51_4_15 : tchk F.r F.a F.b O51 I6 4 15 = true := by decide +kernel

theorem t51_5_0 : tchk F.r F.a F.b O51 I8 5 0 = true := by decide +kernel

theorem t51_5_31 : tchk F.r F.a F.b O51 I8 5 31 = true := by decide +kernel

theorem t51_6_0 : tchk F.r F.a F.b O51 I10 6 0 = true := by decide +kernel

theorem t51_6_63 : tchk F.r F.a F.b O51 I10 6 63 = true := by decide +kernel

theorem t51_7_0 : tchk F.r F.a F.b O51 I12 7 0 = true := by decide +kernel

theorem t51_7_127 : tchk F.r F.a F.b O51 I12 7 127 = true := by decide +kernel

theorem t51_8_0 : tchk F.r F.a F.b O51 I14 8 0 = true := by decide +kernel

theorem t51_8_255 : tchk F.r F.a F.b O51 I14 8 255 = true := by decide +kernel

theorem t51_9_0 : tchk F.r F.a F.b O51 I16 9 0 = true := by decide +kernel

theorem t51_9_511 : tchk F.r F.a F.b O51 I16 9 511 = true := by decide +kernel

theorem t51_10_0 : tchk F.r F.a F.b O51 I18 10 0 = true := by decide +kernel

theorem t51_10_1023 : tchk F.r F.a F.b O51 I18 10 1023 = true := by decide +kernel

theorem t51_11_0 : tchk F.r F.a F.b O51 I20 11 0 = true := by decide +kernel

theorem t51_11_2047 : tchk F.r F.a F.b O51 I20 11 2047 = true := by decide +kernel

theorem t51_12_0 : tchk F.r F.a F.b O51 I22 12 0 = true := by decide +kernel

theorem t51_12_4095 : tchk F.r F.a F.b O51 I22 12 4095 = true := by decide +kernel

theorem ph51 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 51 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 0) % F.per) = U52 := by rw [show (51 + F.L 0) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e51) hq t51_0_0)
      (Fam.trans_of_tchk (e51) hq t51_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 1) % F.per) = U0 := by rw [show (51 + F.L 1) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e51) hq t51_1_0)
      (Fam.trans_of_tchk (e51) hq t51_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 2) % F.per) = U2 := by rw [show (51 + F.L 2) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e51) hq t51_2_0)
      (Fam.trans_of_tchk (e51) hq t51_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 3) % F.per) = U4 := by rw [show (51 + F.L 3) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu4) t51_3_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu4) t51_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 4) % F.per) = U6 := by rw [show (51 + F.L 4) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu6) t51_4_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu6) t51_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 5) % F.per) = U8 := by rw [show (51 + F.L 5) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu8) t51_5_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu8) t51_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 6) % F.per) = U10 := by rw [show (51 + F.L 6) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu10) t51_6_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu10) t51_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 7) % F.per) = U12 := by rw [show (51 + F.L 7) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu12) t51_7_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu12) t51_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 8) % F.per) = U14 := by rw [show (51 + F.L 8) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu14) t51_8_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu14) t51_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 9) % F.per) = U16 := by rw [show (51 + F.L 9) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu16) t51_9_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu16) t51_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 10) % F.per) = U18 := by rw [show (51 + F.L 10) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu18) t51_10_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu18) t51_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 11) % F.per) = U20 := by rw [show (51 + F.L 11) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu20) t51_11_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu20) t51_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((51 + F.L 12) % F.per) = U22 := by rw [show (51 + F.L 12) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu22) t51_12_0)
      (Fam.trans_coarse (by decide) (e51) hq (ichk_sound uo51) (ichk_sound iu22) t51_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 51) _ _ _ _ _ _ _; rw [e51]; exact ichk_sound bo51) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t52_0_0 : tchk F.r F.a F.b U52 U53 0 0 = true := by decide +kernel

theorem t52_1_0 : tchk F.r F.a F.b U52 U1 1 0 = true := by decide +kernel

theorem t52_1_1 : tchk F.r F.a F.b U52 U1 1 1 = true := by decide +kernel

theorem t52_2_0 : tchk F.r F.a F.b U52 U3 2 0 = true := by decide +kernel

theorem t52_2_3 : tchk F.r F.a F.b U52 U3 2 3 = true := by decide +kernel

theorem t52_3_0 : tchk F.r F.a F.b O52 I5 3 0 = true := by decide +kernel

theorem t52_3_7 : tchk F.r F.a F.b O52 I5 3 7 = true := by decide +kernel

theorem t52_4_0 : tchk F.r F.a F.b O52 I7 4 0 = true := by decide +kernel

theorem t52_4_15 : tchk F.r F.a F.b O52 I7 4 15 = true := by decide +kernel

theorem t52_5_0 : tchk F.r F.a F.b O52 I9 5 0 = true := by decide +kernel

theorem t52_5_31 : tchk F.r F.a F.b O52 I9 5 31 = true := by decide +kernel

theorem t52_6_0 : tchk F.r F.a F.b O52 I11 6 0 = true := by decide +kernel

theorem t52_6_63 : tchk F.r F.a F.b O52 I11 6 63 = true := by decide +kernel

theorem t52_7_0 : tchk F.r F.a F.b O52 I13 7 0 = true := by decide +kernel

theorem t52_7_127 : tchk F.r F.a F.b O52 I13 7 127 = true := by decide +kernel

theorem t52_8_0 : tchk F.r F.a F.b O52 I15 8 0 = true := by decide +kernel

theorem t52_8_255 : tchk F.r F.a F.b O52 I15 8 255 = true := by decide +kernel

theorem t52_9_0 : tchk F.r F.a F.b O52 I17 9 0 = true := by decide +kernel

theorem t52_9_511 : tchk F.r F.a F.b O52 I17 9 511 = true := by decide +kernel

theorem t52_10_0 : tchk F.r F.a F.b O52 I19 10 0 = true := by decide +kernel

theorem t52_10_1023 : tchk F.r F.a F.b O52 I19 10 1023 = true := by decide +kernel

theorem t52_11_0 : tchk F.r F.a F.b O52 I21 11 0 = true := by decide +kernel

theorem t52_11_2047 : tchk F.r F.a F.b O52 I21 11 2047 = true := by decide +kernel

theorem t52_12_0 : tchk F.r F.a F.b O52 I23 12 0 = true := by decide +kernel

theorem t52_12_4095 : tchk F.r F.a F.b O52 I23 12 4095 = true := by decide +kernel

theorem ph52 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 52 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 0) % F.per) = U53 := by rw [show (52 + F.L 0) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e52) hq t52_0_0)
      (Fam.trans_of_tchk (e52) hq t52_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 1) % F.per) = U1 := by rw [show (52 + F.L 1) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e52) hq t52_1_0)
      (Fam.trans_of_tchk (e52) hq t52_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 2) % F.per) = U3 := by rw [show (52 + F.L 2) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e52) hq t52_2_0)
      (Fam.trans_of_tchk (e52) hq t52_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 3) % F.per) = U5 := by rw [show (52 + F.L 3) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu5) t52_3_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu5) t52_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 4) % F.per) = U7 := by rw [show (52 + F.L 4) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu7) t52_4_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu7) t52_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 5) % F.per) = U9 := by rw [show (52 + F.L 5) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu9) t52_5_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu9) t52_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 6) % F.per) = U11 := by rw [show (52 + F.L 6) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu11) t52_6_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu11) t52_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 7) % F.per) = U13 := by rw [show (52 + F.L 7) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu13) t52_7_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu13) t52_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 8) % F.per) = U15 := by rw [show (52 + F.L 8) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu15) t52_8_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu15) t52_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 9) % F.per) = U17 := by rw [show (52 + F.L 9) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu17) t52_9_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu17) t52_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 10) % F.per) = U19 := by rw [show (52 + F.L 10) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu19) t52_10_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu19) t52_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 11) % F.per) = U21 := by rw [show (52 + F.L 11) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu21) t52_11_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu21) t52_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((52 + F.L 12) % F.per) = U23 := by rw [show (52 + F.L 12) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu23) t52_12_0)
      (Fam.trans_coarse (by decide) (e52) hq (ichk_sound uo52) (ichk_sound iu23) t52_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 52) _ _ _ _ _ _ _; rw [e52]; exact ichk_sound bo52) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t53_0_0 : tchk F.r F.a F.b U53 U0 0 0 = true := by decide +kernel

theorem t53_1_0 : tchk F.r F.a F.b U53 U2 1 0 = true := by decide +kernel

theorem t53_1_1 : tchk F.r F.a F.b U53 U2 1 1 = true := by decide +kernel

theorem t53_2_0 : tchk F.r F.a F.b U53 U4 2 0 = true := by decide +kernel

theorem t53_2_3 : tchk F.r F.a F.b U53 U4 2 3 = true := by decide +kernel

theorem t53_3_0 : tchk F.r F.a F.b O53 I6 3 0 = true := by decide +kernel

theorem t53_3_7 : tchk F.r F.a F.b O53 I6 3 7 = true := by decide +kernel

theorem t53_4_0 : tchk F.r F.a F.b O53 I8 4 0 = true := by decide +kernel

theorem t53_4_15 : tchk F.r F.a F.b O53 I8 4 15 = true := by decide +kernel

theorem t53_5_0 : tchk F.r F.a F.b O53 I10 5 0 = true := by decide +kernel

theorem t53_5_31 : tchk F.r F.a F.b O53 I10 5 31 = true := by decide +kernel

theorem t53_6_0 : tchk F.r F.a F.b O53 I12 6 0 = true := by decide +kernel

theorem t53_6_63 : tchk F.r F.a F.b O53 I12 6 63 = true := by decide +kernel

theorem t53_7_0 : tchk F.r F.a F.b O53 I14 7 0 = true := by decide +kernel

theorem t53_7_127 : tchk F.r F.a F.b O53 I14 7 127 = true := by decide +kernel

theorem t53_8_0 : tchk F.r F.a F.b O53 I16 8 0 = true := by decide +kernel

theorem t53_8_255 : tchk F.r F.a F.b O53 I16 8 255 = true := by decide +kernel

theorem t53_9_0 : tchk F.r F.a F.b O53 I18 9 0 = true := by decide +kernel

theorem t53_9_511 : tchk F.r F.a F.b O53 I18 9 511 = true := by decide +kernel

theorem t53_10_0 : tchk F.r F.a F.b O53 I20 10 0 = true := by decide +kernel

theorem t53_10_1023 : tchk F.r F.a F.b O53 I20 10 1023 = true := by decide +kernel

theorem t53_11_0 : tchk F.r F.a F.b O53 I22 11 0 = true := by decide +kernel

theorem t53_11_2047 : tchk F.r F.a F.b O53 I22 11 2047 = true := by decide +kernel

theorem t53_12_0 : tchk F.r F.a F.b O53 I24 12 0 = true := by decide +kernel

theorem t53_12_4095 : tchk F.r F.a F.b O53 I24 12 4095 = true := by decide +kernel

theorem ph53 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 53 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 0) % F.per) = U0 := by rw [show (53 + F.L 0) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e53) hq t53_0_0)
      (Fam.trans_of_tchk (e53) hq t53_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 1) % F.per) = U2 := by rw [show (53 + F.L 1) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e53) hq t53_1_0)
      (Fam.trans_of_tchk (e53) hq t53_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 2) % F.per) = U4 := by rw [show (53 + F.L 2) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e53) hq t53_2_0)
      (Fam.trans_of_tchk (e53) hq t53_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 3) % F.per) = U6 := by rw [show (53 + F.L 3) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu6) t53_3_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu6) t53_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 4) % F.per) = U8 := by rw [show (53 + F.L 4) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu8) t53_4_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu8) t53_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 5) % F.per) = U10 := by rw [show (53 + F.L 5) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu10) t53_5_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu10) t53_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 6) % F.per) = U12 := by rw [show (53 + F.L 6) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu12) t53_6_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu12) t53_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 7) % F.per) = U14 := by rw [show (53 + F.L 7) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu14) t53_7_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu14) t53_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 8) % F.per) = U16 := by rw [show (53 + F.L 8) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu16) t53_8_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu16) t53_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 9) % F.per) = U18 := by rw [show (53 + F.L 9) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu18) t53_9_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu18) t53_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 10) % F.per) = U20 := by rw [show (53 + F.L 10) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu20) t53_10_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu20) t53_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 11) % F.per) = U22 := by rw [show (53 + F.L 11) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu22) t53_11_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu22) t53_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((53 + F.L 12) % F.per) = U24 := by rw [show (53 + F.L 12) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu24) t53_12_0)
      (Fam.trans_coarse (by decide) (e53) hq (ichk_sound uo53) (ichk_sound iu24) t53_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 53) _ _ _ _ _ _ _; rw [e53]; exact ichk_sound bo53) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

end Converge.Hd
