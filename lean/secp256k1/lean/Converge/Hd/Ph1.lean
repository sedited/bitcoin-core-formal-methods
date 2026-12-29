import Converge.Hd.Pre1

namespace Converge.Hd

open Converge

theorem t9_0_0 : tchk F.r F.a F.b U9 U10 0 0 = true := by decide +kernel

theorem t9_1_0 : tchk F.r F.a F.b U9 U12 1 0 = true := by decide +kernel

theorem t9_1_1 : tchk F.r F.a F.b U9 U12 1 1 = true := by decide +kernel

theorem t9_2_0 : tchk F.r F.a F.b U9 U14 2 0 = true := by decide +kernel

theorem t9_2_3 : tchk F.r F.a F.b U9 U14 2 3 = true := by decide +kernel

theorem t9_3_0 : tchk F.r F.a F.b O9 I16 3 0 = true := by decide +kernel

theorem t9_3_7 : tchk F.r F.a F.b O9 I16 3 7 = true := by decide +kernel

theorem t9_4_0 : tchk F.r F.a F.b O9 I18 4 0 = true := by decide +kernel

theorem t9_4_15 : tchk F.r F.a F.b O9 I18 4 15 = true := by decide +kernel

theorem t9_5_0 : tchk F.r F.a F.b O9 I20 5 0 = true := by decide +kernel

theorem t9_5_31 : tchk F.r F.a F.b O9 I20 5 31 = true := by decide +kernel

theorem t9_6_0 : tchk F.r F.a F.b O9 I22 6 0 = true := by decide +kernel

theorem t9_6_63 : tchk F.r F.a F.b O9 I22 6 63 = true := by decide +kernel

theorem t9_7_0 : tchk F.r F.a F.b O9 I24 7 0 = true := by decide +kernel

theorem t9_7_127 : tchk F.r F.a F.b O9 I24 7 127 = true := by decide +kernel

theorem t9_8_0 : tchk F.r F.a F.b O9 I26 8 0 = true := by decide +kernel

theorem t9_8_255 : tchk F.r F.a F.b O9 I26 8 255 = true := by decide +kernel

theorem t9_9_0 : tchk F.r F.a F.b O9 I28 9 0 = true := by decide +kernel

theorem t9_9_511 : tchk F.r F.a F.b O9 I28 9 511 = true := by decide +kernel

theorem t9_10_0 : tchk F.r F.a F.b O9 I30 10 0 = true := by decide +kernel

theorem t9_10_1023 : tchk F.r F.a F.b O9 I30 10 1023 = true := by decide +kernel

theorem t9_11_0 : tchk F.r F.a F.b O9 I32 11 0 = true := by decide +kernel

theorem t9_11_2047 : tchk F.r F.a F.b O9 I32 11 2047 = true := by decide +kernel

theorem t9_12_0 : tchk F.r F.a F.b O9 I34 12 0 = true := by decide +kernel

theorem t9_12_4095 : tchk F.r F.a F.b O9 I34 12 4095 = true := by decide +kernel

theorem ph9 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 9 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 0) % F.per) = U10 := by rw [show (9 + F.L 0) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e9) hq t9_0_0)
      (Fam.trans_of_tchk (e9) hq t9_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 1) % F.per) = U12 := by rw [show (9 + F.L 1) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e9) hq t9_1_0)
      (Fam.trans_of_tchk (e9) hq t9_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 2) % F.per) = U14 := by rw [show (9 + F.L 2) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e9) hq t9_2_0)
      (Fam.trans_of_tchk (e9) hq t9_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 3) % F.per) = U16 := by rw [show (9 + F.L 3) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu16) t9_3_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu16) t9_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 4) % F.per) = U18 := by rw [show (9 + F.L 4) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu18) t9_4_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu18) t9_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 5) % F.per) = U20 := by rw [show (9 + F.L 5) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu20) t9_5_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu20) t9_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 6) % F.per) = U22 := by rw [show (9 + F.L 6) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu22) t9_6_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu22) t9_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 7) % F.per) = U24 := by rw [show (9 + F.L 7) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu24) t9_7_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu24) t9_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 8) % F.per) = U26 := by rw [show (9 + F.L 8) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu26) t9_8_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu26) t9_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 9) % F.per) = U28 := by rw [show (9 + F.L 9) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu28) t9_9_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu28) t9_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 10) % F.per) = U30 := by rw [show (9 + F.L 10) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu30) t9_10_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu30) t9_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 11) % F.per) = U32 := by rw [show (9 + F.L 11) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu32) t9_11_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu32) t9_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((9 + F.L 12) % F.per) = U34 := by rw [show (9 + F.L 12) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu34) t9_12_0)
      (Fam.trans_coarse (by decide) (e9) hq (ichk_sound uo9) (ichk_sound iu34) t9_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 9) _ _ _ _ _ _ _; rw [e9]; exact ichk_sound bo9) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t10_0_0 : tchk F.r F.a F.b U10 U11 0 0 = true := by decide +kernel

theorem t10_1_0 : tchk F.r F.a F.b U10 U13 1 0 = true := by decide +kernel

theorem t10_1_1 : tchk F.r F.a F.b U10 U13 1 1 = true := by decide +kernel

theorem t10_2_0 : tchk F.r F.a F.b U10 U15 2 0 = true := by decide +kernel

theorem t10_2_3 : tchk F.r F.a F.b U10 U15 2 3 = true := by decide +kernel

theorem t10_3_0 : tchk F.r F.a F.b O10 I17 3 0 = true := by decide +kernel

theorem t10_3_7 : tchk F.r F.a F.b O10 I17 3 7 = true := by decide +kernel

theorem t10_4_0 : tchk F.r F.a F.b O10 I19 4 0 = true := by decide +kernel

theorem t10_4_15 : tchk F.r F.a F.b O10 I19 4 15 = true := by decide +kernel

theorem t10_5_0 : tchk F.r F.a F.b O10 I21 5 0 = true := by decide +kernel

theorem t10_5_31 : tchk F.r F.a F.b O10 I21 5 31 = true := by decide +kernel

theorem t10_6_0 : tchk F.r F.a F.b O10 I23 6 0 = true := by decide +kernel

theorem t10_6_63 : tchk F.r F.a F.b O10 I23 6 63 = true := by decide +kernel

theorem t10_7_0 : tchk F.r F.a F.b O10 I25 7 0 = true := by decide +kernel

theorem t10_7_127 : tchk F.r F.a F.b O10 I25 7 127 = true := by decide +kernel

theorem t10_8_0 : tchk F.r F.a F.b O10 I27 8 0 = true := by decide +kernel

theorem t10_8_255 : tchk F.r F.a F.b O10 I27 8 255 = true := by decide +kernel

theorem t10_9_0 : tchk F.r F.a F.b O10 I29 9 0 = true := by decide +kernel

theorem t10_9_511 : tchk F.r F.a F.b O10 I29 9 511 = true := by decide +kernel

theorem t10_10_0 : tchk F.r F.a F.b O10 I31 10 0 = true := by decide +kernel

theorem t10_10_1023 : tchk F.r F.a F.b O10 I31 10 1023 = true := by decide +kernel

theorem t10_11_0 : tchk F.r F.a F.b O10 I33 11 0 = true := by decide +kernel

theorem t10_11_2047 : tchk F.r F.a F.b O10 I33 11 2047 = true := by decide +kernel

theorem t10_12_0 : tchk F.r F.a F.b O10 I35 12 0 = true := by decide +kernel

theorem t10_12_4095 : tchk F.r F.a F.b O10 I35 12 4095 = true := by decide +kernel

theorem ph10 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 10 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 0) % F.per) = U11 := by rw [show (10 + F.L 0) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e10) hq t10_0_0)
      (Fam.trans_of_tchk (e10) hq t10_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 1) % F.per) = U13 := by rw [show (10 + F.L 1) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e10) hq t10_1_0)
      (Fam.trans_of_tchk (e10) hq t10_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 2) % F.per) = U15 := by rw [show (10 + F.L 2) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e10) hq t10_2_0)
      (Fam.trans_of_tchk (e10) hq t10_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 3) % F.per) = U17 := by rw [show (10 + F.L 3) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu17) t10_3_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu17) t10_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 4) % F.per) = U19 := by rw [show (10 + F.L 4) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu19) t10_4_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu19) t10_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 5) % F.per) = U21 := by rw [show (10 + F.L 5) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu21) t10_5_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu21) t10_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 6) % F.per) = U23 := by rw [show (10 + F.L 6) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu23) t10_6_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu23) t10_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 7) % F.per) = U25 := by rw [show (10 + F.L 7) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu25) t10_7_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu25) t10_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 8) % F.per) = U27 := by rw [show (10 + F.L 8) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu27) t10_8_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu27) t10_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 9) % F.per) = U29 := by rw [show (10 + F.L 9) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu29) t10_9_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu29) t10_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 10) % F.per) = U31 := by rw [show (10 + F.L 10) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu31) t10_10_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu31) t10_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 11) % F.per) = U33 := by rw [show (10 + F.L 11) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu33) t10_11_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu33) t10_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((10 + F.L 12) % F.per) = U35 := by rw [show (10 + F.L 12) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu35) t10_12_0)
      (Fam.trans_coarse (by decide) (e10) hq (ichk_sound uo10) (ichk_sound iu35) t10_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 10) _ _ _ _ _ _ _; rw [e10]; exact ichk_sound bo10) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t11_0_0 : tchk F.r F.a F.b U11 U12 0 0 = true := by decide +kernel

theorem t11_1_0 : tchk F.r F.a F.b U11 U14 1 0 = true := by decide +kernel

theorem t11_1_1 : tchk F.r F.a F.b U11 U14 1 1 = true := by decide +kernel

theorem t11_2_0 : tchk F.r F.a F.b U11 U16 2 0 = true := by decide +kernel

theorem t11_2_3 : tchk F.r F.a F.b U11 U16 2 3 = true := by decide +kernel

theorem t11_3_0 : tchk F.r F.a F.b O11 I18 3 0 = true := by decide +kernel

theorem t11_3_7 : tchk F.r F.a F.b O11 I18 3 7 = true := by decide +kernel

theorem t11_4_0 : tchk F.r F.a F.b O11 I20 4 0 = true := by decide +kernel

theorem t11_4_15 : tchk F.r F.a F.b O11 I20 4 15 = true := by decide +kernel

theorem t11_5_0 : tchk F.r F.a F.b O11 I22 5 0 = true := by decide +kernel

theorem t11_5_31 : tchk F.r F.a F.b O11 I22 5 31 = true := by decide +kernel

theorem t11_6_0 : tchk F.r F.a F.b O11 I24 6 0 = true := by decide +kernel

theorem t11_6_63 : tchk F.r F.a F.b O11 I24 6 63 = true := by decide +kernel

theorem t11_7_0 : tchk F.r F.a F.b O11 I26 7 0 = true := by decide +kernel

theorem t11_7_127 : tchk F.r F.a F.b O11 I26 7 127 = true := by decide +kernel

theorem t11_8_0 : tchk F.r F.a F.b O11 I28 8 0 = true := by decide +kernel

theorem t11_8_255 : tchk F.r F.a F.b O11 I28 8 255 = true := by decide +kernel

theorem t11_9_0 : tchk F.r F.a F.b O11 I30 9 0 = true := by decide +kernel

theorem t11_9_511 : tchk F.r F.a F.b O11 I30 9 511 = true := by decide +kernel

theorem t11_10_0 : tchk F.r F.a F.b O11 I32 10 0 = true := by decide +kernel

theorem t11_10_1023 : tchk F.r F.a F.b O11 I32 10 1023 = true := by decide +kernel

theorem t11_11_0 : tchk F.r F.a F.b O11 I34 11 0 = true := by decide +kernel

theorem t11_11_2047 : tchk F.r F.a F.b O11 I34 11 2047 = true := by decide +kernel

theorem t11_12_0 : tchk F.r F.a F.b O11 I36 12 0 = true := by decide +kernel

theorem t11_12_4095 : tchk F.r F.a F.b O11 I36 12 4095 = true := by decide +kernel

theorem ph11 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 11 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 0) % F.per) = U12 := by rw [show (11 + F.L 0) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e11) hq t11_0_0)
      (Fam.trans_of_tchk (e11) hq t11_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 1) % F.per) = U14 := by rw [show (11 + F.L 1) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e11) hq t11_1_0)
      (Fam.trans_of_tchk (e11) hq t11_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 2) % F.per) = U16 := by rw [show (11 + F.L 2) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e11) hq t11_2_0)
      (Fam.trans_of_tchk (e11) hq t11_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 3) % F.per) = U18 := by rw [show (11 + F.L 3) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu18) t11_3_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu18) t11_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 4) % F.per) = U20 := by rw [show (11 + F.L 4) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu20) t11_4_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu20) t11_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 5) % F.per) = U22 := by rw [show (11 + F.L 5) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu22) t11_5_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu22) t11_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 6) % F.per) = U24 := by rw [show (11 + F.L 6) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu24) t11_6_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu24) t11_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 7) % F.per) = U26 := by rw [show (11 + F.L 7) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu26) t11_7_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu26) t11_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 8) % F.per) = U28 := by rw [show (11 + F.L 8) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu28) t11_8_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu28) t11_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 9) % F.per) = U30 := by rw [show (11 + F.L 9) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu30) t11_9_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu30) t11_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 10) % F.per) = U32 := by rw [show (11 + F.L 10) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu32) t11_10_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu32) t11_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 11) % F.per) = U34 := by rw [show (11 + F.L 11) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu34) t11_11_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu34) t11_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((11 + F.L 12) % F.per) = U36 := by rw [show (11 + F.L 12) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu36) t11_12_0)
      (Fam.trans_coarse (by decide) (e11) hq (ichk_sound uo11) (ichk_sound iu36) t11_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 11) _ _ _ _ _ _ _; rw [e11]; exact ichk_sound bo11) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t12_0_0 : tchk F.r F.a F.b U12 U13 0 0 = true := by decide +kernel

theorem t12_1_0 : tchk F.r F.a F.b U12 U15 1 0 = true := by decide +kernel

theorem t12_1_1 : tchk F.r F.a F.b U12 U15 1 1 = true := by decide +kernel

theorem t12_2_0 : tchk F.r F.a F.b U12 U17 2 0 = true := by decide +kernel

theorem t12_2_3 : tchk F.r F.a F.b U12 U17 2 3 = true := by decide +kernel

theorem t12_3_0 : tchk F.r F.a F.b O12 I19 3 0 = true := by decide +kernel

theorem t12_3_7 : tchk F.r F.a F.b O12 I19 3 7 = true := by decide +kernel

theorem t12_4_0 : tchk F.r F.a F.b O12 I21 4 0 = true := by decide +kernel

theorem t12_4_15 : tchk F.r F.a F.b O12 I21 4 15 = true := by decide +kernel

theorem t12_5_0 : tchk F.r F.a F.b O12 I23 5 0 = true := by decide +kernel

theorem t12_5_31 : tchk F.r F.a F.b O12 I23 5 31 = true := by decide +kernel

theorem t12_6_0 : tchk F.r F.a F.b O12 I25 6 0 = true := by decide +kernel

theorem t12_6_63 : tchk F.r F.a F.b O12 I25 6 63 = true := by decide +kernel

theorem t12_7_0 : tchk F.r F.a F.b O12 I27 7 0 = true := by decide +kernel

theorem t12_7_127 : tchk F.r F.a F.b O12 I27 7 127 = true := by decide +kernel

theorem t12_8_0 : tchk F.r F.a F.b O12 I29 8 0 = true := by decide +kernel

theorem t12_8_255 : tchk F.r F.a F.b O12 I29 8 255 = true := by decide +kernel

theorem t12_9_0 : tchk F.r F.a F.b O12 I31 9 0 = true := by decide +kernel

theorem t12_9_511 : tchk F.r F.a F.b O12 I31 9 511 = true := by decide +kernel

theorem t12_10_0 : tchk F.r F.a F.b O12 I33 10 0 = true := by decide +kernel

theorem t12_10_1023 : tchk F.r F.a F.b O12 I33 10 1023 = true := by decide +kernel

theorem t12_11_0 : tchk F.r F.a F.b O12 I35 11 0 = true := by decide +kernel

theorem t12_11_2047 : tchk F.r F.a F.b O12 I35 11 2047 = true := by decide +kernel

theorem t12_12_0 : tchk F.r F.a F.b O12 I37 12 0 = true := by decide +kernel

theorem t12_12_4095 : tchk F.r F.a F.b O12 I37 12 4095 = true := by decide +kernel

theorem ph12 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 12 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 0) % F.per) = U13 := by rw [show (12 + F.L 0) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e12) hq t12_0_0)
      (Fam.trans_of_tchk (e12) hq t12_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 1) % F.per) = U15 := by rw [show (12 + F.L 1) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e12) hq t12_1_0)
      (Fam.trans_of_tchk (e12) hq t12_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 2) % F.per) = U17 := by rw [show (12 + F.L 2) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e12) hq t12_2_0)
      (Fam.trans_of_tchk (e12) hq t12_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 3) % F.per) = U19 := by rw [show (12 + F.L 3) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu19) t12_3_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu19) t12_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 4) % F.per) = U21 := by rw [show (12 + F.L 4) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu21) t12_4_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu21) t12_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 5) % F.per) = U23 := by rw [show (12 + F.L 5) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu23) t12_5_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu23) t12_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 6) % F.per) = U25 := by rw [show (12 + F.L 6) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu25) t12_6_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu25) t12_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 7) % F.per) = U27 := by rw [show (12 + F.L 7) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu27) t12_7_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu27) t12_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 8) % F.per) = U29 := by rw [show (12 + F.L 8) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu29) t12_8_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu29) t12_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 9) % F.per) = U31 := by rw [show (12 + F.L 9) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu31) t12_9_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu31) t12_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 10) % F.per) = U33 := by rw [show (12 + F.L 10) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu33) t12_10_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu33) t12_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 11) % F.per) = U35 := by rw [show (12 + F.L 11) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu35) t12_11_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu35) t12_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((12 + F.L 12) % F.per) = U37 := by rw [show (12 + F.L 12) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu37) t12_12_0)
      (Fam.trans_coarse (by decide) (e12) hq (ichk_sound uo12) (ichk_sound iu37) t12_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 12) _ _ _ _ _ _ _; rw [e12]; exact ichk_sound bo12) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t13_0_0 : tchk F.r F.a F.b U13 U14 0 0 = true := by decide +kernel

theorem t13_1_0 : tchk F.r F.a F.b U13 U16 1 0 = true := by decide +kernel

theorem t13_1_1 : tchk F.r F.a F.b U13 U16 1 1 = true := by decide +kernel

theorem t13_2_0 : tchk F.r F.a F.b U13 U18 2 0 = true := by decide +kernel

theorem t13_2_3 : tchk F.r F.a F.b U13 U18 2 3 = true := by decide +kernel

theorem t13_3_0 : tchk F.r F.a F.b O13 I20 3 0 = true := by decide +kernel

theorem t13_3_7 : tchk F.r F.a F.b O13 I20 3 7 = true := by decide +kernel

theorem t13_4_0 : tchk F.r F.a F.b O13 I22 4 0 = true := by decide +kernel

theorem t13_4_15 : tchk F.r F.a F.b O13 I22 4 15 = true := by decide +kernel

theorem t13_5_0 : tchk F.r F.a F.b O13 I24 5 0 = true := by decide +kernel

theorem t13_5_31 : tchk F.r F.a F.b O13 I24 5 31 = true := by decide +kernel

theorem t13_6_0 : tchk F.r F.a F.b O13 I26 6 0 = true := by decide +kernel

theorem t13_6_63 : tchk F.r F.a F.b O13 I26 6 63 = true := by decide +kernel

theorem t13_7_0 : tchk F.r F.a F.b O13 I28 7 0 = true := by decide +kernel

theorem t13_7_127 : tchk F.r F.a F.b O13 I28 7 127 = true := by decide +kernel

theorem t13_8_0 : tchk F.r F.a F.b O13 I30 8 0 = true := by decide +kernel

theorem t13_8_255 : tchk F.r F.a F.b O13 I30 8 255 = true := by decide +kernel

theorem t13_9_0 : tchk F.r F.a F.b O13 I32 9 0 = true := by decide +kernel

theorem t13_9_511 : tchk F.r F.a F.b O13 I32 9 511 = true := by decide +kernel

theorem t13_10_0 : tchk F.r F.a F.b O13 I34 10 0 = true := by decide +kernel

theorem t13_10_1023 : tchk F.r F.a F.b O13 I34 10 1023 = true := by decide +kernel

theorem t13_11_0 : tchk F.r F.a F.b O13 I36 11 0 = true := by decide +kernel

theorem t13_11_2047 : tchk F.r F.a F.b O13 I36 11 2047 = true := by decide +kernel

theorem t13_12_0 : tchk F.r F.a F.b O13 I38 12 0 = true := by decide +kernel

theorem t13_12_4095 : tchk F.r F.a F.b O13 I38 12 4095 = true := by decide +kernel

theorem ph13 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 13 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 0) % F.per) = U14 := by rw [show (13 + F.L 0) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e13) hq t13_0_0)
      (Fam.trans_of_tchk (e13) hq t13_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 1) % F.per) = U16 := by rw [show (13 + F.L 1) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e13) hq t13_1_0)
      (Fam.trans_of_tchk (e13) hq t13_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 2) % F.per) = U18 := by rw [show (13 + F.L 2) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e13) hq t13_2_0)
      (Fam.trans_of_tchk (e13) hq t13_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 3) % F.per) = U20 := by rw [show (13 + F.L 3) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu20) t13_3_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu20) t13_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 4) % F.per) = U22 := by rw [show (13 + F.L 4) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu22) t13_4_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu22) t13_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 5) % F.per) = U24 := by rw [show (13 + F.L 5) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu24) t13_5_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu24) t13_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 6) % F.per) = U26 := by rw [show (13 + F.L 6) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu26) t13_6_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu26) t13_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 7) % F.per) = U28 := by rw [show (13 + F.L 7) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu28) t13_7_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu28) t13_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 8) % F.per) = U30 := by rw [show (13 + F.L 8) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu30) t13_8_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu30) t13_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 9) % F.per) = U32 := by rw [show (13 + F.L 9) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu32) t13_9_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu32) t13_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 10) % F.per) = U34 := by rw [show (13 + F.L 10) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu34) t13_10_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu34) t13_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 11) % F.per) = U36 := by rw [show (13 + F.L 11) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu36) t13_11_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu36) t13_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((13 + F.L 12) % F.per) = U38 := by rw [show (13 + F.L 12) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu38) t13_12_0)
      (Fam.trans_coarse (by decide) (e13) hq (ichk_sound uo13) (ichk_sound iu38) t13_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 13) _ _ _ _ _ _ _; rw [e13]; exact ichk_sound bo13) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t14_0_0 : tchk F.r F.a F.b U14 U15 0 0 = true := by decide +kernel

theorem t14_1_0 : tchk F.r F.a F.b U14 U17 1 0 = true := by decide +kernel

theorem t14_1_1 : tchk F.r F.a F.b U14 U17 1 1 = true := by decide +kernel

theorem t14_2_0 : tchk F.r F.a F.b U14 U19 2 0 = true := by decide +kernel

theorem t14_2_3 : tchk F.r F.a F.b U14 U19 2 3 = true := by decide +kernel

theorem t14_3_0 : tchk F.r F.a F.b O14 I21 3 0 = true := by decide +kernel

theorem t14_3_7 : tchk F.r F.a F.b O14 I21 3 7 = true := by decide +kernel

theorem t14_4_0 : tchk F.r F.a F.b O14 I23 4 0 = true := by decide +kernel

theorem t14_4_15 : tchk F.r F.a F.b O14 I23 4 15 = true := by decide +kernel

theorem t14_5_0 : tchk F.r F.a F.b O14 I25 5 0 = true := by decide +kernel

theorem t14_5_31 : tchk F.r F.a F.b O14 I25 5 31 = true := by decide +kernel

theorem t14_6_0 : tchk F.r F.a F.b O14 I27 6 0 = true := by decide +kernel

theorem t14_6_63 : tchk F.r F.a F.b O14 I27 6 63 = true := by decide +kernel

theorem t14_7_0 : tchk F.r F.a F.b O14 I29 7 0 = true := by decide +kernel

theorem t14_7_127 : tchk F.r F.a F.b O14 I29 7 127 = true := by decide +kernel

theorem t14_8_0 : tchk F.r F.a F.b O14 I31 8 0 = true := by decide +kernel

theorem t14_8_255 : tchk F.r F.a F.b O14 I31 8 255 = true := by decide +kernel

theorem t14_9_0 : tchk F.r F.a F.b O14 I33 9 0 = true := by decide +kernel

theorem t14_9_511 : tchk F.r F.a F.b O14 I33 9 511 = true := by decide +kernel

theorem t14_10_0 : tchk F.r F.a F.b O14 I35 10 0 = true := by decide +kernel

theorem t14_10_1023 : tchk F.r F.a F.b O14 I35 10 1023 = true := by decide +kernel

theorem t14_11_0 : tchk F.r F.a F.b O14 I37 11 0 = true := by decide +kernel

theorem t14_11_2047 : tchk F.r F.a F.b O14 I37 11 2047 = true := by decide +kernel

theorem t14_12_0 : tchk F.r F.a F.b O14 I39 12 0 = true := by decide +kernel

theorem t14_12_4095 : tchk F.r F.a F.b O14 I39 12 4095 = true := by decide +kernel

theorem ph14 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 14 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 0) % F.per) = U15 := by rw [show (14 + F.L 0) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e14) hq t14_0_0)
      (Fam.trans_of_tchk (e14) hq t14_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 1) % F.per) = U17 := by rw [show (14 + F.L 1) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e14) hq t14_1_0)
      (Fam.trans_of_tchk (e14) hq t14_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 2) % F.per) = U19 := by rw [show (14 + F.L 2) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e14) hq t14_2_0)
      (Fam.trans_of_tchk (e14) hq t14_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 3) % F.per) = U21 := by rw [show (14 + F.L 3) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu21) t14_3_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu21) t14_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 4) % F.per) = U23 := by rw [show (14 + F.L 4) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu23) t14_4_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu23) t14_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 5) % F.per) = U25 := by rw [show (14 + F.L 5) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu25) t14_5_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu25) t14_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 6) % F.per) = U27 := by rw [show (14 + F.L 6) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu27) t14_6_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu27) t14_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 7) % F.per) = U29 := by rw [show (14 + F.L 7) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu29) t14_7_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu29) t14_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 8) % F.per) = U31 := by rw [show (14 + F.L 8) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu31) t14_8_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu31) t14_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 9) % F.per) = U33 := by rw [show (14 + F.L 9) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu33) t14_9_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu33) t14_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 10) % F.per) = U35 := by rw [show (14 + F.L 10) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu35) t14_10_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu35) t14_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 11) % F.per) = U37 := by rw [show (14 + F.L 11) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu37) t14_11_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu37) t14_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((14 + F.L 12) % F.per) = U39 := by rw [show (14 + F.L 12) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu39) t14_12_0)
      (Fam.trans_coarse (by decide) (e14) hq (ichk_sound uo14) (ichk_sound iu39) t14_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 14) _ _ _ _ _ _ _; rw [e14]; exact ichk_sound bo14) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t15_0_0 : tchk F.r F.a F.b U15 U16 0 0 = true := by decide +kernel

theorem t15_1_0 : tchk F.r F.a F.b U15 U18 1 0 = true := by decide +kernel

theorem t15_1_1 : tchk F.r F.a F.b U15 U18 1 1 = true := by decide +kernel

theorem t15_2_0 : tchk F.r F.a F.b U15 U20 2 0 = true := by decide +kernel

theorem t15_2_3 : tchk F.r F.a F.b U15 U20 2 3 = true := by decide +kernel

theorem t15_3_0 : tchk F.r F.a F.b O15 I22 3 0 = true := by decide +kernel

theorem t15_3_7 : tchk F.r F.a F.b O15 I22 3 7 = true := by decide +kernel

theorem t15_4_0 : tchk F.r F.a F.b O15 I24 4 0 = true := by decide +kernel

theorem t15_4_15 : tchk F.r F.a F.b O15 I24 4 15 = true := by decide +kernel

theorem t15_5_0 : tchk F.r F.a F.b O15 I26 5 0 = true := by decide +kernel

theorem t15_5_31 : tchk F.r F.a F.b O15 I26 5 31 = true := by decide +kernel

theorem t15_6_0 : tchk F.r F.a F.b O15 I28 6 0 = true := by decide +kernel

theorem t15_6_63 : tchk F.r F.a F.b O15 I28 6 63 = true := by decide +kernel

theorem t15_7_0 : tchk F.r F.a F.b O15 I30 7 0 = true := by decide +kernel

theorem t15_7_127 : tchk F.r F.a F.b O15 I30 7 127 = true := by decide +kernel

theorem t15_8_0 : tchk F.r F.a F.b O15 I32 8 0 = true := by decide +kernel

theorem t15_8_255 : tchk F.r F.a F.b O15 I32 8 255 = true := by decide +kernel

theorem t15_9_0 : tchk F.r F.a F.b O15 I34 9 0 = true := by decide +kernel

theorem t15_9_511 : tchk F.r F.a F.b O15 I34 9 511 = true := by decide +kernel

theorem t15_10_0 : tchk F.r F.a F.b O15 I36 10 0 = true := by decide +kernel

theorem t15_10_1023 : tchk F.r F.a F.b O15 I36 10 1023 = true := by decide +kernel

theorem t15_11_0 : tchk F.r F.a F.b O15 I38 11 0 = true := by decide +kernel

theorem t15_11_2047 : tchk F.r F.a F.b O15 I38 11 2047 = true := by decide +kernel

theorem t15_12_0 : tchk F.r F.a F.b O15 I40 12 0 = true := by decide +kernel

theorem t15_12_4095 : tchk F.r F.a F.b O15 I40 12 4095 = true := by decide +kernel

theorem ph15 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 15 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 0) % F.per) = U16 := by rw [show (15 + F.L 0) % F.per = 16 from rfl]; exact e16
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e15) hq t15_0_0)
      (Fam.trans_of_tchk (e15) hq t15_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 1) % F.per) = U18 := by rw [show (15 + F.L 1) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e15) hq t15_1_0)
      (Fam.trans_of_tchk (e15) hq t15_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 2) % F.per) = U20 := by rw [show (15 + F.L 2) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e15) hq t15_2_0)
      (Fam.trans_of_tchk (e15) hq t15_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 3) % F.per) = U22 := by rw [show (15 + F.L 3) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu22) t15_3_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu22) t15_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 4) % F.per) = U24 := by rw [show (15 + F.L 4) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu24) t15_4_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu24) t15_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 5) % F.per) = U26 := by rw [show (15 + F.L 5) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu26) t15_5_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu26) t15_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 6) % F.per) = U28 := by rw [show (15 + F.L 6) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu28) t15_6_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu28) t15_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 7) % F.per) = U30 := by rw [show (15 + F.L 7) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu30) t15_7_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu30) t15_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 8) % F.per) = U32 := by rw [show (15 + F.L 8) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu32) t15_8_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu32) t15_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 9) % F.per) = U34 := by rw [show (15 + F.L 9) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu34) t15_9_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu34) t15_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 10) % F.per) = U36 := by rw [show (15 + F.L 10) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu36) t15_10_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu36) t15_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 11) % F.per) = U38 := by rw [show (15 + F.L 11) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu38) t15_11_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu38) t15_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((15 + F.L 12) % F.per) = U40 := by rw [show (15 + F.L 12) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu40) t15_12_0)
      (Fam.trans_coarse (by decide) (e15) hq (ichk_sound uo15) (ichk_sound iu40) t15_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 15) _ _ _ _ _ _ _; rw [e15]; exact ichk_sound bo15) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t16_0_0 : tchk F.r F.a F.b U16 U17 0 0 = true := by decide +kernel

theorem t16_1_0 : tchk F.r F.a F.b U16 U19 1 0 = true := by decide +kernel

theorem t16_1_1 : tchk F.r F.a F.b U16 U19 1 1 = true := by decide +kernel

theorem t16_2_0 : tchk F.r F.a F.b U16 U21 2 0 = true := by decide +kernel

theorem t16_2_3 : tchk F.r F.a F.b U16 U21 2 3 = true := by decide +kernel

theorem t16_3_0 : tchk F.r F.a F.b O16 I23 3 0 = true := by decide +kernel

theorem t16_3_7 : tchk F.r F.a F.b O16 I23 3 7 = true := by decide +kernel

theorem t16_4_0 : tchk F.r F.a F.b O16 I25 4 0 = true := by decide +kernel

theorem t16_4_15 : tchk F.r F.a F.b O16 I25 4 15 = true := by decide +kernel

theorem t16_5_0 : tchk F.r F.a F.b O16 I27 5 0 = true := by decide +kernel

theorem t16_5_31 : tchk F.r F.a F.b O16 I27 5 31 = true := by decide +kernel

theorem t16_6_0 : tchk F.r F.a F.b O16 I29 6 0 = true := by decide +kernel

theorem t16_6_63 : tchk F.r F.a F.b O16 I29 6 63 = true := by decide +kernel

theorem t16_7_0 : tchk F.r F.a F.b O16 I31 7 0 = true := by decide +kernel

theorem t16_7_127 : tchk F.r F.a F.b O16 I31 7 127 = true := by decide +kernel

theorem t16_8_0 : tchk F.r F.a F.b O16 I33 8 0 = true := by decide +kernel

theorem t16_8_255 : tchk F.r F.a F.b O16 I33 8 255 = true := by decide +kernel

theorem t16_9_0 : tchk F.r F.a F.b O16 I35 9 0 = true := by decide +kernel

theorem t16_9_511 : tchk F.r F.a F.b O16 I35 9 511 = true := by decide +kernel

theorem t16_10_0 : tchk F.r F.a F.b O16 I37 10 0 = true := by decide +kernel

theorem t16_10_1023 : tchk F.r F.a F.b O16 I37 10 1023 = true := by decide +kernel

theorem t16_11_0 : tchk F.r F.a F.b O16 I39 11 0 = true := by decide +kernel

theorem t16_11_2047 : tchk F.r F.a F.b O16 I39 11 2047 = true := by decide +kernel

theorem t16_12_0 : tchk F.r F.a F.b O16 I41 12 0 = true := by decide +kernel

theorem t16_12_4095 : tchk F.r F.a F.b O16 I41 12 4095 = true := by decide +kernel

theorem ph16 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 16 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 0) % F.per) = U17 := by rw [show (16 + F.L 0) % F.per = 17 from rfl]; exact e17
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e16) hq t16_0_0)
      (Fam.trans_of_tchk (e16) hq t16_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 1) % F.per) = U19 := by rw [show (16 + F.L 1) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e16) hq t16_1_0)
      (Fam.trans_of_tchk (e16) hq t16_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 2) % F.per) = U21 := by rw [show (16 + F.L 2) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e16) hq t16_2_0)
      (Fam.trans_of_tchk (e16) hq t16_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 3) % F.per) = U23 := by rw [show (16 + F.L 3) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu23) t16_3_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu23) t16_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 4) % F.per) = U25 := by rw [show (16 + F.L 4) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu25) t16_4_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu25) t16_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 5) % F.per) = U27 := by rw [show (16 + F.L 5) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu27) t16_5_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu27) t16_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 6) % F.per) = U29 := by rw [show (16 + F.L 6) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu29) t16_6_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu29) t16_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 7) % F.per) = U31 := by rw [show (16 + F.L 7) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu31) t16_7_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu31) t16_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 8) % F.per) = U33 := by rw [show (16 + F.L 8) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu33) t16_8_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu33) t16_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 9) % F.per) = U35 := by rw [show (16 + F.L 9) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu35) t16_9_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu35) t16_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 10) % F.per) = U37 := by rw [show (16 + F.L 10) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu37) t16_10_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu37) t16_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 11) % F.per) = U39 := by rw [show (16 + F.L 11) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu39) t16_11_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu39) t16_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((16 + F.L 12) % F.per) = U41 := by rw [show (16 + F.L 12) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu41) t16_12_0)
      (Fam.trans_coarse (by decide) (e16) hq (ichk_sound uo16) (ichk_sound iu41) t16_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 16) _ _ _ _ _ _ _; rw [e16]; exact ichk_sound bo16) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t17_0_0 : tchk F.r F.a F.b U17 U18 0 0 = true := by decide +kernel

theorem t17_1_0 : tchk F.r F.a F.b U17 U20 1 0 = true := by decide +kernel

theorem t17_1_1 : tchk F.r F.a F.b U17 U20 1 1 = true := by decide +kernel

theorem t17_2_0 : tchk F.r F.a F.b U17 U22 2 0 = true := by decide +kernel

theorem t17_2_3 : tchk F.r F.a F.b U17 U22 2 3 = true := by decide +kernel

theorem t17_3_0 : tchk F.r F.a F.b O17 I24 3 0 = true := by decide +kernel

theorem t17_3_7 : tchk F.r F.a F.b O17 I24 3 7 = true := by decide +kernel

theorem t17_4_0 : tchk F.r F.a F.b O17 I26 4 0 = true := by decide +kernel

theorem t17_4_15 : tchk F.r F.a F.b O17 I26 4 15 = true := by decide +kernel

theorem t17_5_0 : tchk F.r F.a F.b O17 I28 5 0 = true := by decide +kernel

theorem t17_5_31 : tchk F.r F.a F.b O17 I28 5 31 = true := by decide +kernel

theorem t17_6_0 : tchk F.r F.a F.b O17 I30 6 0 = true := by decide +kernel

theorem t17_6_63 : tchk F.r F.a F.b O17 I30 6 63 = true := by decide +kernel

theorem t17_7_0 : tchk F.r F.a F.b O17 I32 7 0 = true := by decide +kernel

theorem t17_7_127 : tchk F.r F.a F.b O17 I32 7 127 = true := by decide +kernel

theorem t17_8_0 : tchk F.r F.a F.b O17 I34 8 0 = true := by decide +kernel

theorem t17_8_255 : tchk F.r F.a F.b O17 I34 8 255 = true := by decide +kernel

theorem t17_9_0 : tchk F.r F.a F.b O17 I36 9 0 = true := by decide +kernel

theorem t17_9_511 : tchk F.r F.a F.b O17 I36 9 511 = true := by decide +kernel

theorem t17_10_0 : tchk F.r F.a F.b O17 I38 10 0 = true := by decide +kernel

theorem t17_10_1023 : tchk F.r F.a F.b O17 I38 10 1023 = true := by decide +kernel

theorem t17_11_0 : tchk F.r F.a F.b O17 I40 11 0 = true := by decide +kernel

theorem t17_11_2047 : tchk F.r F.a F.b O17 I40 11 2047 = true := by decide +kernel

theorem t17_12_0 : tchk F.r F.a F.b O17 I42 12 0 = true := by decide +kernel

theorem t17_12_4095 : tchk F.r F.a F.b O17 I42 12 4095 = true := by decide +kernel

theorem ph17 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 17 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 0) % F.per) = U18 := by rw [show (17 + F.L 0) % F.per = 18 from rfl]; exact e18
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e17) hq t17_0_0)
      (Fam.trans_of_tchk (e17) hq t17_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 1) % F.per) = U20 := by rw [show (17 + F.L 1) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e17) hq t17_1_0)
      (Fam.trans_of_tchk (e17) hq t17_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 2) % F.per) = U22 := by rw [show (17 + F.L 2) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e17) hq t17_2_0)
      (Fam.trans_of_tchk (e17) hq t17_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 3) % F.per) = U24 := by rw [show (17 + F.L 3) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu24) t17_3_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu24) t17_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 4) % F.per) = U26 := by rw [show (17 + F.L 4) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu26) t17_4_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu26) t17_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 5) % F.per) = U28 := by rw [show (17 + F.L 5) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu28) t17_5_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu28) t17_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 6) % F.per) = U30 := by rw [show (17 + F.L 6) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu30) t17_6_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu30) t17_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 7) % F.per) = U32 := by rw [show (17 + F.L 7) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu32) t17_7_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu32) t17_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 8) % F.per) = U34 := by rw [show (17 + F.L 8) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu34) t17_8_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu34) t17_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 9) % F.per) = U36 := by rw [show (17 + F.L 9) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu36) t17_9_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu36) t17_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 10) % F.per) = U38 := by rw [show (17 + F.L 10) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu38) t17_10_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu38) t17_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 11) % F.per) = U40 := by rw [show (17 + F.L 11) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu40) t17_11_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu40) t17_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((17 + F.L 12) % F.per) = U42 := by rw [show (17 + F.L 12) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu42) t17_12_0)
      (Fam.trans_coarse (by decide) (e17) hq (ichk_sound uo17) (ichk_sound iu42) t17_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 17) _ _ _ _ _ _ _; rw [e17]; exact ichk_sound bo17) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

end Converge.Hd
