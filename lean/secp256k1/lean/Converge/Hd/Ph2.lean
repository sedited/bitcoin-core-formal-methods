import Converge.Hd.Pre1

namespace Converge.Hd

open Converge

theorem t18_0_0 : tchk F.r F.a F.b U18 U19 0 0 = true := by decide +kernel

theorem t18_1_0 : tchk F.r F.a F.b U18 U21 1 0 = true := by decide +kernel

theorem t18_1_1 : tchk F.r F.a F.b U18 U21 1 1 = true := by decide +kernel

theorem t18_2_0 : tchk F.r F.a F.b U18 U23 2 0 = true := by decide +kernel

theorem t18_2_3 : tchk F.r F.a F.b U18 U23 2 3 = true := by decide +kernel

theorem t18_3_0 : tchk F.r F.a F.b O18 I25 3 0 = true := by decide +kernel

theorem t18_3_7 : tchk F.r F.a F.b O18 I25 3 7 = true := by decide +kernel

theorem t18_4_0 : tchk F.r F.a F.b O18 I27 4 0 = true := by decide +kernel

theorem t18_4_15 : tchk F.r F.a F.b O18 I27 4 15 = true := by decide +kernel

theorem t18_5_0 : tchk F.r F.a F.b O18 I29 5 0 = true := by decide +kernel

theorem t18_5_31 : tchk F.r F.a F.b O18 I29 5 31 = true := by decide +kernel

theorem t18_6_0 : tchk F.r F.a F.b O18 I31 6 0 = true := by decide +kernel

theorem t18_6_63 : tchk F.r F.a F.b O18 I31 6 63 = true := by decide +kernel

theorem t18_7_0 : tchk F.r F.a F.b O18 I33 7 0 = true := by decide +kernel

theorem t18_7_127 : tchk F.r F.a F.b O18 I33 7 127 = true := by decide +kernel

theorem t18_8_0 : tchk F.r F.a F.b O18 I35 8 0 = true := by decide +kernel

theorem t18_8_255 : tchk F.r F.a F.b O18 I35 8 255 = true := by decide +kernel

theorem t18_9_0 : tchk F.r F.a F.b O18 I37 9 0 = true := by decide +kernel

theorem t18_9_511 : tchk F.r F.a F.b O18 I37 9 511 = true := by decide +kernel

theorem t18_10_0 : tchk F.r F.a F.b O18 I39 10 0 = true := by decide +kernel

theorem t18_10_1023 : tchk F.r F.a F.b O18 I39 10 1023 = true := by decide +kernel

theorem t18_11_0 : tchk F.r F.a F.b O18 I41 11 0 = true := by decide +kernel

theorem t18_11_2047 : tchk F.r F.a F.b O18 I41 11 2047 = true := by decide +kernel

theorem t18_12_0 : tchk F.r F.a F.b O18 I43 12 0 = true := by decide +kernel

theorem t18_12_4095 : tchk F.r F.a F.b O18 I43 12 4095 = true := by decide +kernel

theorem ph18 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 18 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 0) % F.per) = U19 := by rw [show (18 + F.L 0) % F.per = 19 from rfl]; exact e19
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e18) hq t18_0_0)
      (Fam.trans_of_tchk (e18) hq t18_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 1) % F.per) = U21 := by rw [show (18 + F.L 1) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e18) hq t18_1_0)
      (Fam.trans_of_tchk (e18) hq t18_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 2) % F.per) = U23 := by rw [show (18 + F.L 2) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e18) hq t18_2_0)
      (Fam.trans_of_tchk (e18) hq t18_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 3) % F.per) = U25 := by rw [show (18 + F.L 3) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu25) t18_3_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu25) t18_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 4) % F.per) = U27 := by rw [show (18 + F.L 4) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu27) t18_4_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu27) t18_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 5) % F.per) = U29 := by rw [show (18 + F.L 5) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu29) t18_5_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu29) t18_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 6) % F.per) = U31 := by rw [show (18 + F.L 6) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu31) t18_6_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu31) t18_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 7) % F.per) = U33 := by rw [show (18 + F.L 7) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu33) t18_7_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu33) t18_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 8) % F.per) = U35 := by rw [show (18 + F.L 8) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu35) t18_8_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu35) t18_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 9) % F.per) = U37 := by rw [show (18 + F.L 9) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu37) t18_9_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu37) t18_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 10) % F.per) = U39 := by rw [show (18 + F.L 10) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu39) t18_10_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu39) t18_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 11) % F.per) = U41 := by rw [show (18 + F.L 11) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu41) t18_11_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu41) t18_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((18 + F.L 12) % F.per) = U43 := by rw [show (18 + F.L 12) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu43) t18_12_0)
      (Fam.trans_coarse (by decide) (e18) hq (ichk_sound uo18) (ichk_sound iu43) t18_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 18) _ _ _ _ _ _ _; rw [e18]; exact ichk_sound bo18) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t19_0_0 : tchk F.r F.a F.b U19 U20 0 0 = true := by decide +kernel

theorem t19_1_0 : tchk F.r F.a F.b U19 U22 1 0 = true := by decide +kernel

theorem t19_1_1 : tchk F.r F.a F.b U19 U22 1 1 = true := by decide +kernel

theorem t19_2_0 : tchk F.r F.a F.b U19 U24 2 0 = true := by decide +kernel

theorem t19_2_3 : tchk F.r F.a F.b U19 U24 2 3 = true := by decide +kernel

theorem t19_3_0 : tchk F.r F.a F.b O19 I26 3 0 = true := by decide +kernel

theorem t19_3_7 : tchk F.r F.a F.b O19 I26 3 7 = true := by decide +kernel

theorem t19_4_0 : tchk F.r F.a F.b O19 I28 4 0 = true := by decide +kernel

theorem t19_4_15 : tchk F.r F.a F.b O19 I28 4 15 = true := by decide +kernel

theorem t19_5_0 : tchk F.r F.a F.b O19 I30 5 0 = true := by decide +kernel

theorem t19_5_31 : tchk F.r F.a F.b O19 I30 5 31 = true := by decide +kernel

theorem t19_6_0 : tchk F.r F.a F.b O19 I32 6 0 = true := by decide +kernel

theorem t19_6_63 : tchk F.r F.a F.b O19 I32 6 63 = true := by decide +kernel

theorem t19_7_0 : tchk F.r F.a F.b O19 I34 7 0 = true := by decide +kernel

theorem t19_7_127 : tchk F.r F.a F.b O19 I34 7 127 = true := by decide +kernel

theorem t19_8_0 : tchk F.r F.a F.b O19 I36 8 0 = true := by decide +kernel

theorem t19_8_255 : tchk F.r F.a F.b O19 I36 8 255 = true := by decide +kernel

theorem t19_9_0 : tchk F.r F.a F.b O19 I38 9 0 = true := by decide +kernel

theorem t19_9_511 : tchk F.r F.a F.b O19 I38 9 511 = true := by decide +kernel

theorem t19_10_0 : tchk F.r F.a F.b O19 I40 10 0 = true := by decide +kernel

theorem t19_10_1023 : tchk F.r F.a F.b O19 I40 10 1023 = true := by decide +kernel

theorem t19_11_0 : tchk F.r F.a F.b O19 I42 11 0 = true := by decide +kernel

theorem t19_11_2047 : tchk F.r F.a F.b O19 I42 11 2047 = true := by decide +kernel

theorem t19_12_0 : tchk F.r F.a F.b O19 I44 12 0 = true := by decide +kernel

theorem t19_12_4095 : tchk F.r F.a F.b O19 I44 12 4095 = true := by decide +kernel

theorem ph19 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 19 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 0) % F.per) = U20 := by rw [show (19 + F.L 0) % F.per = 20 from rfl]; exact e20
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e19) hq t19_0_0)
      (Fam.trans_of_tchk (e19) hq t19_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 1) % F.per) = U22 := by rw [show (19 + F.L 1) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e19) hq t19_1_0)
      (Fam.trans_of_tchk (e19) hq t19_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 2) % F.per) = U24 := by rw [show (19 + F.L 2) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e19) hq t19_2_0)
      (Fam.trans_of_tchk (e19) hq t19_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 3) % F.per) = U26 := by rw [show (19 + F.L 3) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu26) t19_3_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu26) t19_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 4) % F.per) = U28 := by rw [show (19 + F.L 4) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu28) t19_4_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu28) t19_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 5) % F.per) = U30 := by rw [show (19 + F.L 5) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu30) t19_5_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu30) t19_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 6) % F.per) = U32 := by rw [show (19 + F.L 6) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu32) t19_6_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu32) t19_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 7) % F.per) = U34 := by rw [show (19 + F.L 7) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu34) t19_7_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu34) t19_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 8) % F.per) = U36 := by rw [show (19 + F.L 8) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu36) t19_8_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu36) t19_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 9) % F.per) = U38 := by rw [show (19 + F.L 9) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu38) t19_9_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu38) t19_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 10) % F.per) = U40 := by rw [show (19 + F.L 10) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu40) t19_10_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu40) t19_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 11) % F.per) = U42 := by rw [show (19 + F.L 11) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu42) t19_11_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu42) t19_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((19 + F.L 12) % F.per) = U44 := by rw [show (19 + F.L 12) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu44) t19_12_0)
      (Fam.trans_coarse (by decide) (e19) hq (ichk_sound uo19) (ichk_sound iu44) t19_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 19) _ _ _ _ _ _ _; rw [e19]; exact ichk_sound bo19) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t20_0_0 : tchk F.r F.a F.b U20 U21 0 0 = true := by decide +kernel

theorem t20_1_0 : tchk F.r F.a F.b U20 U23 1 0 = true := by decide +kernel

theorem t20_1_1 : tchk F.r F.a F.b U20 U23 1 1 = true := by decide +kernel

theorem t20_2_0 : tchk F.r F.a F.b U20 U25 2 0 = true := by decide +kernel

theorem t20_2_3 : tchk F.r F.a F.b U20 U25 2 3 = true := by decide +kernel

theorem t20_3_0 : tchk F.r F.a F.b O20 I27 3 0 = true := by decide +kernel

theorem t20_3_7 : tchk F.r F.a F.b O20 I27 3 7 = true := by decide +kernel

theorem t20_4_0 : tchk F.r F.a F.b O20 I29 4 0 = true := by decide +kernel

theorem t20_4_15 : tchk F.r F.a F.b O20 I29 4 15 = true := by decide +kernel

theorem t20_5_0 : tchk F.r F.a F.b O20 I31 5 0 = true := by decide +kernel

theorem t20_5_31 : tchk F.r F.a F.b O20 I31 5 31 = true := by decide +kernel

theorem t20_6_0 : tchk F.r F.a F.b O20 I33 6 0 = true := by decide +kernel

theorem t20_6_63 : tchk F.r F.a F.b O20 I33 6 63 = true := by decide +kernel

theorem t20_7_0 : tchk F.r F.a F.b O20 I35 7 0 = true := by decide +kernel

theorem t20_7_127 : tchk F.r F.a F.b O20 I35 7 127 = true := by decide +kernel

theorem t20_8_0 : tchk F.r F.a F.b O20 I37 8 0 = true := by decide +kernel

theorem t20_8_255 : tchk F.r F.a F.b O20 I37 8 255 = true := by decide +kernel

theorem t20_9_0 : tchk F.r F.a F.b O20 I39 9 0 = true := by decide +kernel

theorem t20_9_511 : tchk F.r F.a F.b O20 I39 9 511 = true := by decide +kernel

theorem t20_10_0 : tchk F.r F.a F.b O20 I41 10 0 = true := by decide +kernel

theorem t20_10_1023 : tchk F.r F.a F.b O20 I41 10 1023 = true := by decide +kernel

theorem t20_11_0 : tchk F.r F.a F.b O20 I43 11 0 = true := by decide +kernel

theorem t20_11_2047 : tchk F.r F.a F.b O20 I43 11 2047 = true := by decide +kernel

theorem t20_12_0 : tchk F.r F.a F.b O20 I45 12 0 = true := by decide +kernel

theorem t20_12_4095 : tchk F.r F.a F.b O20 I45 12 4095 = true := by decide +kernel

theorem ph20 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 20 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 0) % F.per) = U21 := by rw [show (20 + F.L 0) % F.per = 21 from rfl]; exact e21
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e20) hq t20_0_0)
      (Fam.trans_of_tchk (e20) hq t20_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 1) % F.per) = U23 := by rw [show (20 + F.L 1) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e20) hq t20_1_0)
      (Fam.trans_of_tchk (e20) hq t20_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 2) % F.per) = U25 := by rw [show (20 + F.L 2) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e20) hq t20_2_0)
      (Fam.trans_of_tchk (e20) hq t20_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 3) % F.per) = U27 := by rw [show (20 + F.L 3) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu27) t20_3_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu27) t20_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 4) % F.per) = U29 := by rw [show (20 + F.L 4) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu29) t20_4_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu29) t20_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 5) % F.per) = U31 := by rw [show (20 + F.L 5) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu31) t20_5_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu31) t20_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 6) % F.per) = U33 := by rw [show (20 + F.L 6) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu33) t20_6_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu33) t20_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 7) % F.per) = U35 := by rw [show (20 + F.L 7) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu35) t20_7_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu35) t20_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 8) % F.per) = U37 := by rw [show (20 + F.L 8) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu37) t20_8_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu37) t20_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 9) % F.per) = U39 := by rw [show (20 + F.L 9) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu39) t20_9_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu39) t20_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 10) % F.per) = U41 := by rw [show (20 + F.L 10) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu41) t20_10_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu41) t20_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 11) % F.per) = U43 := by rw [show (20 + F.L 11) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu43) t20_11_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu43) t20_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((20 + F.L 12) % F.per) = U45 := by rw [show (20 + F.L 12) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu45) t20_12_0)
      (Fam.trans_coarse (by decide) (e20) hq (ichk_sound uo20) (ichk_sound iu45) t20_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 20) _ _ _ _ _ _ _; rw [e20]; exact ichk_sound bo20) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t21_0_0 : tchk F.r F.a F.b U21 U22 0 0 = true := by decide +kernel

theorem t21_1_0 : tchk F.r F.a F.b U21 U24 1 0 = true := by decide +kernel

theorem t21_1_1 : tchk F.r F.a F.b U21 U24 1 1 = true := by decide +kernel

theorem t21_2_0 : tchk F.r F.a F.b U21 U26 2 0 = true := by decide +kernel

theorem t21_2_3 : tchk F.r F.a F.b U21 U26 2 3 = true := by decide +kernel

theorem t21_3_0 : tchk F.r F.a F.b O21 I28 3 0 = true := by decide +kernel

theorem t21_3_7 : tchk F.r F.a F.b O21 I28 3 7 = true := by decide +kernel

theorem t21_4_0 : tchk F.r F.a F.b O21 I30 4 0 = true := by decide +kernel

theorem t21_4_15 : tchk F.r F.a F.b O21 I30 4 15 = true := by decide +kernel

theorem t21_5_0 : tchk F.r F.a F.b O21 I32 5 0 = true := by decide +kernel

theorem t21_5_31 : tchk F.r F.a F.b O21 I32 5 31 = true := by decide +kernel

theorem t21_6_0 : tchk F.r F.a F.b O21 I34 6 0 = true := by decide +kernel

theorem t21_6_63 : tchk F.r F.a F.b O21 I34 6 63 = true := by decide +kernel

theorem t21_7_0 : tchk F.r F.a F.b O21 I36 7 0 = true := by decide +kernel

theorem t21_7_127 : tchk F.r F.a F.b O21 I36 7 127 = true := by decide +kernel

theorem t21_8_0 : tchk F.r F.a F.b O21 I38 8 0 = true := by decide +kernel

theorem t21_8_255 : tchk F.r F.a F.b O21 I38 8 255 = true := by decide +kernel

theorem t21_9_0 : tchk F.r F.a F.b O21 I40 9 0 = true := by decide +kernel

theorem t21_9_511 : tchk F.r F.a F.b O21 I40 9 511 = true := by decide +kernel

theorem t21_10_0 : tchk F.r F.a F.b O21 I42 10 0 = true := by decide +kernel

theorem t21_10_1023 : tchk F.r F.a F.b O21 I42 10 1023 = true := by decide +kernel

theorem t21_11_0 : tchk F.r F.a F.b O21 I44 11 0 = true := by decide +kernel

theorem t21_11_2047 : tchk F.r F.a F.b O21 I44 11 2047 = true := by decide +kernel

theorem t21_12_0 : tchk F.r F.a F.b O21 I46 12 0 = true := by decide +kernel

theorem t21_12_4095 : tchk F.r F.a F.b O21 I46 12 4095 = true := by decide +kernel

theorem ph21 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 21 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 0) % F.per) = U22 := by rw [show (21 + F.L 0) % F.per = 22 from rfl]; exact e22
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e21) hq t21_0_0)
      (Fam.trans_of_tchk (e21) hq t21_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 1) % F.per) = U24 := by rw [show (21 + F.L 1) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e21) hq t21_1_0)
      (Fam.trans_of_tchk (e21) hq t21_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 2) % F.per) = U26 := by rw [show (21 + F.L 2) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e21) hq t21_2_0)
      (Fam.trans_of_tchk (e21) hq t21_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 3) % F.per) = U28 := by rw [show (21 + F.L 3) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu28) t21_3_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu28) t21_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 4) % F.per) = U30 := by rw [show (21 + F.L 4) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu30) t21_4_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu30) t21_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 5) % F.per) = U32 := by rw [show (21 + F.L 5) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu32) t21_5_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu32) t21_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 6) % F.per) = U34 := by rw [show (21 + F.L 6) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu34) t21_6_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu34) t21_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 7) % F.per) = U36 := by rw [show (21 + F.L 7) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu36) t21_7_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu36) t21_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 8) % F.per) = U38 := by rw [show (21 + F.L 8) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu38) t21_8_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu38) t21_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 9) % F.per) = U40 := by rw [show (21 + F.L 9) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu40) t21_9_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu40) t21_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 10) % F.per) = U42 := by rw [show (21 + F.L 10) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu42) t21_10_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu42) t21_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 11) % F.per) = U44 := by rw [show (21 + F.L 11) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu44) t21_11_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu44) t21_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((21 + F.L 12) % F.per) = U46 := by rw [show (21 + F.L 12) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu46) t21_12_0)
      (Fam.trans_coarse (by decide) (e21) hq (ichk_sound uo21) (ichk_sound iu46) t21_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 21) _ _ _ _ _ _ _; rw [e21]; exact ichk_sound bo21) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t22_0_0 : tchk F.r F.a F.b U22 U23 0 0 = true := by decide +kernel

theorem t22_1_0 : tchk F.r F.a F.b U22 U25 1 0 = true := by decide +kernel

theorem t22_1_1 : tchk F.r F.a F.b U22 U25 1 1 = true := by decide +kernel

theorem t22_2_0 : tchk F.r F.a F.b U22 U27 2 0 = true := by decide +kernel

theorem t22_2_3 : tchk F.r F.a F.b U22 U27 2 3 = true := by decide +kernel

theorem t22_3_0 : tchk F.r F.a F.b O22 I29 3 0 = true := by decide +kernel

theorem t22_3_7 : tchk F.r F.a F.b O22 I29 3 7 = true := by decide +kernel

theorem t22_4_0 : tchk F.r F.a F.b O22 I31 4 0 = true := by decide +kernel

theorem t22_4_15 : tchk F.r F.a F.b O22 I31 4 15 = true := by decide +kernel

theorem t22_5_0 : tchk F.r F.a F.b O22 I33 5 0 = true := by decide +kernel

theorem t22_5_31 : tchk F.r F.a F.b O22 I33 5 31 = true := by decide +kernel

theorem t22_6_0 : tchk F.r F.a F.b O22 I35 6 0 = true := by decide +kernel

theorem t22_6_63 : tchk F.r F.a F.b O22 I35 6 63 = true := by decide +kernel

theorem t22_7_0 : tchk F.r F.a F.b O22 I37 7 0 = true := by decide +kernel

theorem t22_7_127 : tchk F.r F.a F.b O22 I37 7 127 = true := by decide +kernel

theorem t22_8_0 : tchk F.r F.a F.b O22 I39 8 0 = true := by decide +kernel

theorem t22_8_255 : tchk F.r F.a F.b O22 I39 8 255 = true := by decide +kernel

theorem t22_9_0 : tchk F.r F.a F.b O22 I41 9 0 = true := by decide +kernel

theorem t22_9_511 : tchk F.r F.a F.b O22 I41 9 511 = true := by decide +kernel

theorem t22_10_0 : tchk F.r F.a F.b O22 I43 10 0 = true := by decide +kernel

theorem t22_10_1023 : tchk F.r F.a F.b O22 I43 10 1023 = true := by decide +kernel

theorem t22_11_0 : tchk F.r F.a F.b O22 I45 11 0 = true := by decide +kernel

theorem t22_11_2047 : tchk F.r F.a F.b O22 I45 11 2047 = true := by decide +kernel

theorem t22_12_0 : tchk F.r F.a F.b O22 I47 12 0 = true := by decide +kernel

theorem t22_12_4095 : tchk F.r F.a F.b O22 I47 12 4095 = true := by decide +kernel

theorem ph22 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 22 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 0) % F.per) = U23 := by rw [show (22 + F.L 0) % F.per = 23 from rfl]; exact e23
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e22) hq t22_0_0)
      (Fam.trans_of_tchk (e22) hq t22_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 1) % F.per) = U25 := by rw [show (22 + F.L 1) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e22) hq t22_1_0)
      (Fam.trans_of_tchk (e22) hq t22_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 2) % F.per) = U27 := by rw [show (22 + F.L 2) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e22) hq t22_2_0)
      (Fam.trans_of_tchk (e22) hq t22_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 3) % F.per) = U29 := by rw [show (22 + F.L 3) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu29) t22_3_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu29) t22_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 4) % F.per) = U31 := by rw [show (22 + F.L 4) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu31) t22_4_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu31) t22_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 5) % F.per) = U33 := by rw [show (22 + F.L 5) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu33) t22_5_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu33) t22_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 6) % F.per) = U35 := by rw [show (22 + F.L 6) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu35) t22_6_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu35) t22_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 7) % F.per) = U37 := by rw [show (22 + F.L 7) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu37) t22_7_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu37) t22_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 8) % F.per) = U39 := by rw [show (22 + F.L 8) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu39) t22_8_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu39) t22_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 9) % F.per) = U41 := by rw [show (22 + F.L 9) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu41) t22_9_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu41) t22_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 10) % F.per) = U43 := by rw [show (22 + F.L 10) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu43) t22_10_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu43) t22_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 11) % F.per) = U45 := by rw [show (22 + F.L 11) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu45) t22_11_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu45) t22_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((22 + F.L 12) % F.per) = U47 := by rw [show (22 + F.L 12) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu47) t22_12_0)
      (Fam.trans_coarse (by decide) (e22) hq (ichk_sound uo22) (ichk_sound iu47) t22_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 22) _ _ _ _ _ _ _; rw [e22]; exact ichk_sound bo22) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t23_0_0 : tchk F.r F.a F.b U23 U24 0 0 = true := by decide +kernel

theorem t23_1_0 : tchk F.r F.a F.b U23 U26 1 0 = true := by decide +kernel

theorem t23_1_1 : tchk F.r F.a F.b U23 U26 1 1 = true := by decide +kernel

theorem t23_2_0 : tchk F.r F.a F.b U23 U28 2 0 = true := by decide +kernel

theorem t23_2_3 : tchk F.r F.a F.b U23 U28 2 3 = true := by decide +kernel

theorem t23_3_0 : tchk F.r F.a F.b O23 I30 3 0 = true := by decide +kernel

theorem t23_3_7 : tchk F.r F.a F.b O23 I30 3 7 = true := by decide +kernel

theorem t23_4_0 : tchk F.r F.a F.b O23 I32 4 0 = true := by decide +kernel

theorem t23_4_15 : tchk F.r F.a F.b O23 I32 4 15 = true := by decide +kernel

theorem t23_5_0 : tchk F.r F.a F.b O23 I34 5 0 = true := by decide +kernel

theorem t23_5_31 : tchk F.r F.a F.b O23 I34 5 31 = true := by decide +kernel

theorem t23_6_0 : tchk F.r F.a F.b O23 I36 6 0 = true := by decide +kernel

theorem t23_6_63 : tchk F.r F.a F.b O23 I36 6 63 = true := by decide +kernel

theorem t23_7_0 : tchk F.r F.a F.b O23 I38 7 0 = true := by decide +kernel

theorem t23_7_127 : tchk F.r F.a F.b O23 I38 7 127 = true := by decide +kernel

theorem t23_8_0 : tchk F.r F.a F.b O23 I40 8 0 = true := by decide +kernel

theorem t23_8_255 : tchk F.r F.a F.b O23 I40 8 255 = true := by decide +kernel

theorem t23_9_0 : tchk F.r F.a F.b O23 I42 9 0 = true := by decide +kernel

theorem t23_9_511 : tchk F.r F.a F.b O23 I42 9 511 = true := by decide +kernel

theorem t23_10_0 : tchk F.r F.a F.b O23 I44 10 0 = true := by decide +kernel

theorem t23_10_1023 : tchk F.r F.a F.b O23 I44 10 1023 = true := by decide +kernel

theorem t23_11_0 : tchk F.r F.a F.b O23 I46 11 0 = true := by decide +kernel

theorem t23_11_2047 : tchk F.r F.a F.b O23 I46 11 2047 = true := by decide +kernel

theorem t23_12_0 : tchk F.r F.a F.b O23 I48 12 0 = true := by decide +kernel

theorem t23_12_4095 : tchk F.r F.a F.b O23 I48 12 4095 = true := by decide +kernel

theorem ph23 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 23 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 0) % F.per) = U24 := by rw [show (23 + F.L 0) % F.per = 24 from rfl]; exact e24
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e23) hq t23_0_0)
      (Fam.trans_of_tchk (e23) hq t23_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 1) % F.per) = U26 := by rw [show (23 + F.L 1) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e23) hq t23_1_0)
      (Fam.trans_of_tchk (e23) hq t23_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 2) % F.per) = U28 := by rw [show (23 + F.L 2) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e23) hq t23_2_0)
      (Fam.trans_of_tchk (e23) hq t23_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 3) % F.per) = U30 := by rw [show (23 + F.L 3) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu30) t23_3_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu30) t23_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 4) % F.per) = U32 := by rw [show (23 + F.L 4) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu32) t23_4_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu32) t23_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 5) % F.per) = U34 := by rw [show (23 + F.L 5) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu34) t23_5_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu34) t23_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 6) % F.per) = U36 := by rw [show (23 + F.L 6) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu36) t23_6_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu36) t23_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 7) % F.per) = U38 := by rw [show (23 + F.L 7) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu38) t23_7_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu38) t23_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 8) % F.per) = U40 := by rw [show (23 + F.L 8) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu40) t23_8_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu40) t23_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 9) % F.per) = U42 := by rw [show (23 + F.L 9) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu42) t23_9_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu42) t23_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 10) % F.per) = U44 := by rw [show (23 + F.L 10) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu44) t23_10_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu44) t23_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 11) % F.per) = U46 := by rw [show (23 + F.L 11) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu46) t23_11_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu46) t23_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((23 + F.L 12) % F.per) = U48 := by rw [show (23 + F.L 12) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu48) t23_12_0)
      (Fam.trans_coarse (by decide) (e23) hq (ichk_sound uo23) (ichk_sound iu48) t23_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 23) _ _ _ _ _ _ _; rw [e23]; exact ichk_sound bo23) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t24_0_0 : tchk F.r F.a F.b U24 U25 0 0 = true := by decide +kernel

theorem t24_1_0 : tchk F.r F.a F.b U24 U27 1 0 = true := by decide +kernel

theorem t24_1_1 : tchk F.r F.a F.b U24 U27 1 1 = true := by decide +kernel

theorem t24_2_0 : tchk F.r F.a F.b U24 U29 2 0 = true := by decide +kernel

theorem t24_2_3 : tchk F.r F.a F.b U24 U29 2 3 = true := by decide +kernel

theorem t24_3_0 : tchk F.r F.a F.b O24 I31 3 0 = true := by decide +kernel

theorem t24_3_7 : tchk F.r F.a F.b O24 I31 3 7 = true := by decide +kernel

theorem t24_4_0 : tchk F.r F.a F.b O24 I33 4 0 = true := by decide +kernel

theorem t24_4_15 : tchk F.r F.a F.b O24 I33 4 15 = true := by decide +kernel

theorem t24_5_0 : tchk F.r F.a F.b O24 I35 5 0 = true := by decide +kernel

theorem t24_5_31 : tchk F.r F.a F.b O24 I35 5 31 = true := by decide +kernel

theorem t24_6_0 : tchk F.r F.a F.b O24 I37 6 0 = true := by decide +kernel

theorem t24_6_63 : tchk F.r F.a F.b O24 I37 6 63 = true := by decide +kernel

theorem t24_7_0 : tchk F.r F.a F.b O24 I39 7 0 = true := by decide +kernel

theorem t24_7_127 : tchk F.r F.a F.b O24 I39 7 127 = true := by decide +kernel

theorem t24_8_0 : tchk F.r F.a F.b O24 I41 8 0 = true := by decide +kernel

theorem t24_8_255 : tchk F.r F.a F.b O24 I41 8 255 = true := by decide +kernel

theorem t24_9_0 : tchk F.r F.a F.b O24 I43 9 0 = true := by decide +kernel

theorem t24_9_511 : tchk F.r F.a F.b O24 I43 9 511 = true := by decide +kernel

theorem t24_10_0 : tchk F.r F.a F.b O24 I45 10 0 = true := by decide +kernel

theorem t24_10_1023 : tchk F.r F.a F.b O24 I45 10 1023 = true := by decide +kernel

theorem t24_11_0 : tchk F.r F.a F.b O24 I47 11 0 = true := by decide +kernel

theorem t24_11_2047 : tchk F.r F.a F.b O24 I47 11 2047 = true := by decide +kernel

theorem t24_12_0 : tchk F.r F.a F.b O24 I49 12 0 = true := by decide +kernel

theorem t24_12_4095 : tchk F.r F.a F.b O24 I49 12 4095 = true := by decide +kernel

theorem ph24 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 24 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 0) % F.per) = U25 := by rw [show (24 + F.L 0) % F.per = 25 from rfl]; exact e25
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e24) hq t24_0_0)
      (Fam.trans_of_tchk (e24) hq t24_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 1) % F.per) = U27 := by rw [show (24 + F.L 1) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e24) hq t24_1_0)
      (Fam.trans_of_tchk (e24) hq t24_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 2) % F.per) = U29 := by rw [show (24 + F.L 2) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e24) hq t24_2_0)
      (Fam.trans_of_tchk (e24) hq t24_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 3) % F.per) = U31 := by rw [show (24 + F.L 3) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu31) t24_3_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu31) t24_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 4) % F.per) = U33 := by rw [show (24 + F.L 4) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu33) t24_4_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu33) t24_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 5) % F.per) = U35 := by rw [show (24 + F.L 5) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu35) t24_5_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu35) t24_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 6) % F.per) = U37 := by rw [show (24 + F.L 6) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu37) t24_6_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu37) t24_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 7) % F.per) = U39 := by rw [show (24 + F.L 7) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu39) t24_7_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu39) t24_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 8) % F.per) = U41 := by rw [show (24 + F.L 8) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu41) t24_8_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu41) t24_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 9) % F.per) = U43 := by rw [show (24 + F.L 9) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu43) t24_9_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu43) t24_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 10) % F.per) = U45 := by rw [show (24 + F.L 10) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu45) t24_10_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu45) t24_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 11) % F.per) = U47 := by rw [show (24 + F.L 11) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu47) t24_11_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu47) t24_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((24 + F.L 12) % F.per) = U49 := by rw [show (24 + F.L 12) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu49) t24_12_0)
      (Fam.trans_coarse (by decide) (e24) hq (ichk_sound uo24) (ichk_sound iu49) t24_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 24) _ _ _ _ _ _ _; rw [e24]; exact ichk_sound bo24) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t25_0_0 : tchk F.r F.a F.b U25 U26 0 0 = true := by decide +kernel

theorem t25_1_0 : tchk F.r F.a F.b U25 U28 1 0 = true := by decide +kernel

theorem t25_1_1 : tchk F.r F.a F.b U25 U28 1 1 = true := by decide +kernel

theorem t25_2_0 : tchk F.r F.a F.b U25 U30 2 0 = true := by decide +kernel

theorem t25_2_3 : tchk F.r F.a F.b U25 U30 2 3 = true := by decide +kernel

theorem t25_3_0 : tchk F.r F.a F.b O25 I32 3 0 = true := by decide +kernel

theorem t25_3_7 : tchk F.r F.a F.b O25 I32 3 7 = true := by decide +kernel

theorem t25_4_0 : tchk F.r F.a F.b O25 I34 4 0 = true := by decide +kernel

theorem t25_4_15 : tchk F.r F.a F.b O25 I34 4 15 = true := by decide +kernel

theorem t25_5_0 : tchk F.r F.a F.b O25 I36 5 0 = true := by decide +kernel

theorem t25_5_31 : tchk F.r F.a F.b O25 I36 5 31 = true := by decide +kernel

theorem t25_6_0 : tchk F.r F.a F.b O25 I38 6 0 = true := by decide +kernel

theorem t25_6_63 : tchk F.r F.a F.b O25 I38 6 63 = true := by decide +kernel

theorem t25_7_0 : tchk F.r F.a F.b O25 I40 7 0 = true := by decide +kernel

theorem t25_7_127 : tchk F.r F.a F.b O25 I40 7 127 = true := by decide +kernel

theorem t25_8_0 : tchk F.r F.a F.b O25 I42 8 0 = true := by decide +kernel

theorem t25_8_255 : tchk F.r F.a F.b O25 I42 8 255 = true := by decide +kernel

theorem t25_9_0 : tchk F.r F.a F.b O25 I44 9 0 = true := by decide +kernel

theorem t25_9_511 : tchk F.r F.a F.b O25 I44 9 511 = true := by decide +kernel

theorem t25_10_0 : tchk F.r F.a F.b O25 I46 10 0 = true := by decide +kernel

theorem t25_10_1023 : tchk F.r F.a F.b O25 I46 10 1023 = true := by decide +kernel

theorem t25_11_0 : tchk F.r F.a F.b O25 I48 11 0 = true := by decide +kernel

theorem t25_11_2047 : tchk F.r F.a F.b O25 I48 11 2047 = true := by decide +kernel

theorem t25_12_0 : tchk F.r F.a F.b O25 I50 12 0 = true := by decide +kernel

theorem t25_12_4095 : tchk F.r F.a F.b O25 I50 12 4095 = true := by decide +kernel

theorem ph25 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 25 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 0) % F.per) = U26 := by rw [show (25 + F.L 0) % F.per = 26 from rfl]; exact e26
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e25) hq t25_0_0)
      (Fam.trans_of_tchk (e25) hq t25_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 1) % F.per) = U28 := by rw [show (25 + F.L 1) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e25) hq t25_1_0)
      (Fam.trans_of_tchk (e25) hq t25_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 2) % F.per) = U30 := by rw [show (25 + F.L 2) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e25) hq t25_2_0)
      (Fam.trans_of_tchk (e25) hq t25_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 3) % F.per) = U32 := by rw [show (25 + F.L 3) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu32) t25_3_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu32) t25_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 4) % F.per) = U34 := by rw [show (25 + F.L 4) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu34) t25_4_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu34) t25_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 5) % F.per) = U36 := by rw [show (25 + F.L 5) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu36) t25_5_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu36) t25_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 6) % F.per) = U38 := by rw [show (25 + F.L 6) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu38) t25_6_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu38) t25_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 7) % F.per) = U40 := by rw [show (25 + F.L 7) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu40) t25_7_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu40) t25_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 8) % F.per) = U42 := by rw [show (25 + F.L 8) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu42) t25_8_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu42) t25_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 9) % F.per) = U44 := by rw [show (25 + F.L 9) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu44) t25_9_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu44) t25_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 10) % F.per) = U46 := by rw [show (25 + F.L 10) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu46) t25_10_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu46) t25_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 11) % F.per) = U48 := by rw [show (25 + F.L 11) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu48) t25_11_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu48) t25_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((25 + F.L 12) % F.per) = U50 := by rw [show (25 + F.L 12) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu50) t25_12_0)
      (Fam.trans_coarse (by decide) (e25) hq (ichk_sound uo25) (ichk_sound iu50) t25_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 25) _ _ _ _ _ _ _; rw [e25]; exact ichk_sound bo25) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t26_0_0 : tchk F.r F.a F.b U26 U27 0 0 = true := by decide +kernel

theorem t26_1_0 : tchk F.r F.a F.b U26 U29 1 0 = true := by decide +kernel

theorem t26_1_1 : tchk F.r F.a F.b U26 U29 1 1 = true := by decide +kernel

theorem t26_2_0 : tchk F.r F.a F.b U26 U31 2 0 = true := by decide +kernel

theorem t26_2_3 : tchk F.r F.a F.b U26 U31 2 3 = true := by decide +kernel

theorem t26_3_0 : tchk F.r F.a F.b O26 I33 3 0 = true := by decide +kernel

theorem t26_3_7 : tchk F.r F.a F.b O26 I33 3 7 = true := by decide +kernel

theorem t26_4_0 : tchk F.r F.a F.b O26 I35 4 0 = true := by decide +kernel

theorem t26_4_15 : tchk F.r F.a F.b O26 I35 4 15 = true := by decide +kernel

theorem t26_5_0 : tchk F.r F.a F.b O26 I37 5 0 = true := by decide +kernel

theorem t26_5_31 : tchk F.r F.a F.b O26 I37 5 31 = true := by decide +kernel

theorem t26_6_0 : tchk F.r F.a F.b O26 I39 6 0 = true := by decide +kernel

theorem t26_6_63 : tchk F.r F.a F.b O26 I39 6 63 = true := by decide +kernel

theorem t26_7_0 : tchk F.r F.a F.b O26 I41 7 0 = true := by decide +kernel

theorem t26_7_127 : tchk F.r F.a F.b O26 I41 7 127 = true := by decide +kernel

theorem t26_8_0 : tchk F.r F.a F.b O26 I43 8 0 = true := by decide +kernel

theorem t26_8_255 : tchk F.r F.a F.b O26 I43 8 255 = true := by decide +kernel

theorem t26_9_0 : tchk F.r F.a F.b O26 I45 9 0 = true := by decide +kernel

theorem t26_9_511 : tchk F.r F.a F.b O26 I45 9 511 = true := by decide +kernel

theorem t26_10_0 : tchk F.r F.a F.b O26 I47 10 0 = true := by decide +kernel

theorem t26_10_1023 : tchk F.r F.a F.b O26 I47 10 1023 = true := by decide +kernel

theorem t26_11_0 : tchk F.r F.a F.b O26 I49 11 0 = true := by decide +kernel

theorem t26_11_2047 : tchk F.r F.a F.b O26 I49 11 2047 = true := by decide +kernel

theorem t26_12_0 : tchk F.r F.a F.b O26 I51 12 0 = true := by decide +kernel

theorem t26_12_4095 : tchk F.r F.a F.b O26 I51 12 4095 = true := by decide +kernel

theorem ph26 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 26 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 0) % F.per) = U27 := by rw [show (26 + F.L 0) % F.per = 27 from rfl]; exact e27
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e26) hq t26_0_0)
      (Fam.trans_of_tchk (e26) hq t26_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 1) % F.per) = U29 := by rw [show (26 + F.L 1) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e26) hq t26_1_0)
      (Fam.trans_of_tchk (e26) hq t26_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 2) % F.per) = U31 := by rw [show (26 + F.L 2) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e26) hq t26_2_0)
      (Fam.trans_of_tchk (e26) hq t26_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 3) % F.per) = U33 := by rw [show (26 + F.L 3) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu33) t26_3_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu33) t26_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 4) % F.per) = U35 := by rw [show (26 + F.L 4) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu35) t26_4_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu35) t26_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 5) % F.per) = U37 := by rw [show (26 + F.L 5) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu37) t26_5_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu37) t26_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 6) % F.per) = U39 := by rw [show (26 + F.L 6) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu39) t26_6_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu39) t26_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 7) % F.per) = U41 := by rw [show (26 + F.L 7) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu41) t26_7_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu41) t26_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 8) % F.per) = U43 := by rw [show (26 + F.L 8) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu43) t26_8_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu43) t26_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 9) % F.per) = U45 := by rw [show (26 + F.L 9) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu45) t26_9_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu45) t26_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 10) % F.per) = U47 := by rw [show (26 + F.L 10) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu47) t26_10_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu47) t26_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 11) % F.per) = U49 := by rw [show (26 + F.L 11) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu49) t26_11_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu49) t26_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((26 + F.L 12) % F.per) = U51 := by rw [show (26 + F.L 12) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu51) t26_12_0)
      (Fam.trans_coarse (by decide) (e26) hq (ichk_sound uo26) (ichk_sound iu51) t26_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 26) _ _ _ _ _ _ _; rw [e26]; exact ichk_sound bo26) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

end Converge.Hd
