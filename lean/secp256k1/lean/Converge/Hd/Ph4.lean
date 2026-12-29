import Converge.Hd.Pre1

namespace Converge.Hd

open Converge

theorem t36_0_0 : tchk F.r F.a F.b U36 U37 0 0 = true := by decide +kernel

theorem t36_1_0 : tchk F.r F.a F.b U36 U39 1 0 = true := by decide +kernel

theorem t36_1_1 : tchk F.r F.a F.b U36 U39 1 1 = true := by decide +kernel

theorem t36_2_0 : tchk F.r F.a F.b U36 U41 2 0 = true := by decide +kernel

theorem t36_2_3 : tchk F.r F.a F.b U36 U41 2 3 = true := by decide +kernel

theorem t36_3_0 : tchk F.r F.a F.b O36 I43 3 0 = true := by decide +kernel

theorem t36_3_7 : tchk F.r F.a F.b O36 I43 3 7 = true := by decide +kernel

theorem t36_4_0 : tchk F.r F.a F.b O36 I45 4 0 = true := by decide +kernel

theorem t36_4_15 : tchk F.r F.a F.b O36 I45 4 15 = true := by decide +kernel

theorem t36_5_0 : tchk F.r F.a F.b O36 I47 5 0 = true := by decide +kernel

theorem t36_5_31 : tchk F.r F.a F.b O36 I47 5 31 = true := by decide +kernel

theorem t36_6_0 : tchk F.r F.a F.b O36 I49 6 0 = true := by decide +kernel

theorem t36_6_63 : tchk F.r F.a F.b O36 I49 6 63 = true := by decide +kernel

theorem t36_7_0 : tchk F.r F.a F.b O36 I51 7 0 = true := by decide +kernel

theorem t36_7_127 : tchk F.r F.a F.b O36 I51 7 127 = true := by decide +kernel

theorem t36_8_0 : tchk F.r F.a F.b O36 I53 8 0 = true := by decide +kernel

theorem t36_8_255 : tchk F.r F.a F.b O36 I53 8 255 = true := by decide +kernel

theorem t36_9_0 : tchk F.r F.a F.b O36 I1 9 0 = true := by decide +kernel

theorem t36_9_511 : tchk F.r F.a F.b O36 I1 9 511 = true := by decide +kernel

theorem t36_10_0 : tchk F.r F.a F.b O36 I3 10 0 = true := by decide +kernel

theorem t36_10_1023 : tchk F.r F.a F.b O36 I3 10 1023 = true := by decide +kernel

theorem t36_11_0 : tchk F.r F.a F.b O36 I5 11 0 = true := by decide +kernel

theorem t36_11_2047 : tchk F.r F.a F.b O36 I5 11 2047 = true := by decide +kernel

theorem t36_12_0 : tchk F.r F.a F.b O36 I7 12 0 = true := by decide +kernel

theorem t36_12_4095 : tchk F.r F.a F.b O36 I7 12 4095 = true := by decide +kernel

theorem ph36 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 36 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 0) % F.per) = U37 := by rw [show (36 + F.L 0) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e36) hq t36_0_0)
      (Fam.trans_of_tchk (e36) hq t36_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 1) % F.per) = U39 := by rw [show (36 + F.L 1) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e36) hq t36_1_0)
      (Fam.trans_of_tchk (e36) hq t36_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 2) % F.per) = U41 := by rw [show (36 + F.L 2) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e36) hq t36_2_0)
      (Fam.trans_of_tchk (e36) hq t36_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 3) % F.per) = U43 := by rw [show (36 + F.L 3) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu43) t36_3_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu43) t36_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 4) % F.per) = U45 := by rw [show (36 + F.L 4) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu45) t36_4_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu45) t36_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 5) % F.per) = U47 := by rw [show (36 + F.L 5) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu47) t36_5_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu47) t36_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 6) % F.per) = U49 := by rw [show (36 + F.L 6) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu49) t36_6_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu49) t36_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 7) % F.per) = U51 := by rw [show (36 + F.L 7) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu51) t36_7_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu51) t36_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 8) % F.per) = U53 := by rw [show (36 + F.L 8) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu53) t36_8_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu53) t36_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 9) % F.per) = U1 := by rw [show (36 + F.L 9) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu1) t36_9_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu1) t36_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 10) % F.per) = U3 := by rw [show (36 + F.L 10) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu3) t36_10_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu3) t36_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 11) % F.per) = U5 := by rw [show (36 + F.L 11) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu5) t36_11_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu5) t36_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((36 + F.L 12) % F.per) = U7 := by rw [show (36 + F.L 12) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu7) t36_12_0)
      (Fam.trans_coarse (by decide) (e36) hq (ichk_sound uo36) (ichk_sound iu7) t36_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 36) _ _ _ _ _ _ _; rw [e36]; exact ichk_sound bo36) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t37_0_0 : tchk F.r F.a F.b U37 U38 0 0 = true := by decide +kernel

theorem t37_1_0 : tchk F.r F.a F.b U37 U40 1 0 = true := by decide +kernel

theorem t37_1_1 : tchk F.r F.a F.b U37 U40 1 1 = true := by decide +kernel

theorem t37_2_0 : tchk F.r F.a F.b U37 U42 2 0 = true := by decide +kernel

theorem t37_2_3 : tchk F.r F.a F.b U37 U42 2 3 = true := by decide +kernel

theorem t37_3_0 : tchk F.r F.a F.b O37 I44 3 0 = true := by decide +kernel

theorem t37_3_7 : tchk F.r F.a F.b O37 I44 3 7 = true := by decide +kernel

theorem t37_4_0 : tchk F.r F.a F.b O37 I46 4 0 = true := by decide +kernel

theorem t37_4_15 : tchk F.r F.a F.b O37 I46 4 15 = true := by decide +kernel

theorem t37_5_0 : tchk F.r F.a F.b O37 I48 5 0 = true := by decide +kernel

theorem t37_5_31 : tchk F.r F.a F.b O37 I48 5 31 = true := by decide +kernel

theorem t37_6_0 : tchk F.r F.a F.b O37 I50 6 0 = true := by decide +kernel

theorem t37_6_63 : tchk F.r F.a F.b O37 I50 6 63 = true := by decide +kernel

theorem t37_7_0 : tchk F.r F.a F.b O37 I52 7 0 = true := by decide +kernel

theorem t37_7_127 : tchk F.r F.a F.b O37 I52 7 127 = true := by decide +kernel

theorem t37_8_0 : tchk F.r F.a F.b O37 I0 8 0 = true := by decide +kernel

theorem t37_8_255 : tchk F.r F.a F.b O37 I0 8 255 = true := by decide +kernel

theorem t37_9_0 : tchk F.r F.a F.b O37 I2 9 0 = true := by decide +kernel

theorem t37_9_511 : tchk F.r F.a F.b O37 I2 9 511 = true := by decide +kernel

theorem t37_10_0 : tchk F.r F.a F.b O37 I4 10 0 = true := by decide +kernel

theorem t37_10_1023 : tchk F.r F.a F.b O37 I4 10 1023 = true := by decide +kernel

theorem t37_11_0 : tchk F.r F.a F.b O37 I6 11 0 = true := by decide +kernel

theorem t37_11_2047 : tchk F.r F.a F.b O37 I6 11 2047 = true := by decide +kernel

theorem t37_12_0 : tchk F.r F.a F.b O37 I8 12 0 = true := by decide +kernel

theorem t37_12_4095 : tchk F.r F.a F.b O37 I8 12 4095 = true := by decide +kernel

theorem ph37 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 37 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 0) % F.per) = U38 := by rw [show (37 + F.L 0) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e37) hq t37_0_0)
      (Fam.trans_of_tchk (e37) hq t37_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 1) % F.per) = U40 := by rw [show (37 + F.L 1) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e37) hq t37_1_0)
      (Fam.trans_of_tchk (e37) hq t37_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 2) % F.per) = U42 := by rw [show (37 + F.L 2) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e37) hq t37_2_0)
      (Fam.trans_of_tchk (e37) hq t37_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 3) % F.per) = U44 := by rw [show (37 + F.L 3) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu44) t37_3_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu44) t37_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 4) % F.per) = U46 := by rw [show (37 + F.L 4) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu46) t37_4_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu46) t37_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 5) % F.per) = U48 := by rw [show (37 + F.L 5) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu48) t37_5_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu48) t37_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 6) % F.per) = U50 := by rw [show (37 + F.L 6) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu50) t37_6_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu50) t37_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 7) % F.per) = U52 := by rw [show (37 + F.L 7) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu52) t37_7_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu52) t37_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 8) % F.per) = U0 := by rw [show (37 + F.L 8) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu0) t37_8_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu0) t37_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 9) % F.per) = U2 := by rw [show (37 + F.L 9) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu2) t37_9_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu2) t37_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 10) % F.per) = U4 := by rw [show (37 + F.L 10) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu4) t37_10_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu4) t37_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 11) % F.per) = U6 := by rw [show (37 + F.L 11) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu6) t37_11_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu6) t37_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((37 + F.L 12) % F.per) = U8 := by rw [show (37 + F.L 12) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu8) t37_12_0)
      (Fam.trans_coarse (by decide) (e37) hq (ichk_sound uo37) (ichk_sound iu8) t37_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 37) _ _ _ _ _ _ _; rw [e37]; exact ichk_sound bo37) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t38_0_0 : tchk F.r F.a F.b U38 U39 0 0 = true := by decide +kernel

theorem t38_1_0 : tchk F.r F.a F.b U38 U41 1 0 = true := by decide +kernel

theorem t38_1_1 : tchk F.r F.a F.b U38 U41 1 1 = true := by decide +kernel

theorem t38_2_0 : tchk F.r F.a F.b U38 U43 2 0 = true := by decide +kernel

theorem t38_2_3 : tchk F.r F.a F.b U38 U43 2 3 = true := by decide +kernel

theorem t38_3_0 : tchk F.r F.a F.b O38 I45 3 0 = true := by decide +kernel

theorem t38_3_7 : tchk F.r F.a F.b O38 I45 3 7 = true := by decide +kernel

theorem t38_4_0 : tchk F.r F.a F.b O38 I47 4 0 = true := by decide +kernel

theorem t38_4_15 : tchk F.r F.a F.b O38 I47 4 15 = true := by decide +kernel

theorem t38_5_0 : tchk F.r F.a F.b O38 I49 5 0 = true := by decide +kernel

theorem t38_5_31 : tchk F.r F.a F.b O38 I49 5 31 = true := by decide +kernel

theorem t38_6_0 : tchk F.r F.a F.b O38 I51 6 0 = true := by decide +kernel

theorem t38_6_63 : tchk F.r F.a F.b O38 I51 6 63 = true := by decide +kernel

theorem t38_7_0 : tchk F.r F.a F.b O38 I53 7 0 = true := by decide +kernel

theorem t38_7_127 : tchk F.r F.a F.b O38 I53 7 127 = true := by decide +kernel

theorem t38_8_0 : tchk F.r F.a F.b O38 I1 8 0 = true := by decide +kernel

theorem t38_8_255 : tchk F.r F.a F.b O38 I1 8 255 = true := by decide +kernel

theorem t38_9_0 : tchk F.r F.a F.b O38 I3 9 0 = true := by decide +kernel

theorem t38_9_511 : tchk F.r F.a F.b O38 I3 9 511 = true := by decide +kernel

theorem t38_10_0 : tchk F.r F.a F.b O38 I5 10 0 = true := by decide +kernel

theorem t38_10_1023 : tchk F.r F.a F.b O38 I5 10 1023 = true := by decide +kernel

theorem t38_11_0 : tchk F.r F.a F.b O38 I7 11 0 = true := by decide +kernel

theorem t38_11_2047 : tchk F.r F.a F.b O38 I7 11 2047 = true := by decide +kernel

theorem t38_12_0 : tchk F.r F.a F.b O38 I9 12 0 = true := by decide +kernel

theorem t38_12_4095 : tchk F.r F.a F.b O38 I9 12 4095 = true := by decide +kernel

theorem ph38 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 38 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 0) % F.per) = U39 := by rw [show (38 + F.L 0) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e38) hq t38_0_0)
      (Fam.trans_of_tchk (e38) hq t38_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 1) % F.per) = U41 := by rw [show (38 + F.L 1) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e38) hq t38_1_0)
      (Fam.trans_of_tchk (e38) hq t38_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 2) % F.per) = U43 := by rw [show (38 + F.L 2) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e38) hq t38_2_0)
      (Fam.trans_of_tchk (e38) hq t38_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 3) % F.per) = U45 := by rw [show (38 + F.L 3) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu45) t38_3_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu45) t38_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 4) % F.per) = U47 := by rw [show (38 + F.L 4) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu47) t38_4_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu47) t38_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 5) % F.per) = U49 := by rw [show (38 + F.L 5) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu49) t38_5_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu49) t38_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 6) % F.per) = U51 := by rw [show (38 + F.L 6) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu51) t38_6_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu51) t38_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 7) % F.per) = U53 := by rw [show (38 + F.L 7) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu53) t38_7_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu53) t38_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 8) % F.per) = U1 := by rw [show (38 + F.L 8) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu1) t38_8_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu1) t38_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 9) % F.per) = U3 := by rw [show (38 + F.L 9) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu3) t38_9_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu3) t38_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 10) % F.per) = U5 := by rw [show (38 + F.L 10) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu5) t38_10_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu5) t38_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 11) % F.per) = U7 := by rw [show (38 + F.L 11) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu7) t38_11_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu7) t38_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((38 + F.L 12) % F.per) = U9 := by rw [show (38 + F.L 12) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu9) t38_12_0)
      (Fam.trans_coarse (by decide) (e38) hq (ichk_sound uo38) (ichk_sound iu9) t38_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 38) _ _ _ _ _ _ _; rw [e38]; exact ichk_sound bo38) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t39_0_0 : tchk F.r F.a F.b U39 U40 0 0 = true := by decide +kernel

theorem t39_1_0 : tchk F.r F.a F.b U39 U42 1 0 = true := by decide +kernel

theorem t39_1_1 : tchk F.r F.a F.b U39 U42 1 1 = true := by decide +kernel

theorem t39_2_0 : tchk F.r F.a F.b U39 U44 2 0 = true := by decide +kernel

theorem t39_2_3 : tchk F.r F.a F.b U39 U44 2 3 = true := by decide +kernel

theorem t39_3_0 : tchk F.r F.a F.b O39 I46 3 0 = true := by decide +kernel

theorem t39_3_7 : tchk F.r F.a F.b O39 I46 3 7 = true := by decide +kernel

theorem t39_4_0 : tchk F.r F.a F.b O39 I48 4 0 = true := by decide +kernel

theorem t39_4_15 : tchk F.r F.a F.b O39 I48 4 15 = true := by decide +kernel

theorem t39_5_0 : tchk F.r F.a F.b O39 I50 5 0 = true := by decide +kernel

theorem t39_5_31 : tchk F.r F.a F.b O39 I50 5 31 = true := by decide +kernel

theorem t39_6_0 : tchk F.r F.a F.b O39 I52 6 0 = true := by decide +kernel

theorem t39_6_63 : tchk F.r F.a F.b O39 I52 6 63 = true := by decide +kernel

theorem t39_7_0 : tchk F.r F.a F.b O39 I0 7 0 = true := by decide +kernel

theorem t39_7_127 : tchk F.r F.a F.b O39 I0 7 127 = true := by decide +kernel

theorem t39_8_0 : tchk F.r F.a F.b O39 I2 8 0 = true := by decide +kernel

theorem t39_8_255 : tchk F.r F.a F.b O39 I2 8 255 = true := by decide +kernel

theorem t39_9_0 : tchk F.r F.a F.b O39 I4 9 0 = true := by decide +kernel

theorem t39_9_511 : tchk F.r F.a F.b O39 I4 9 511 = true := by decide +kernel

theorem t39_10_0 : tchk F.r F.a F.b O39 I6 10 0 = true := by decide +kernel

theorem t39_10_1023 : tchk F.r F.a F.b O39 I6 10 1023 = true := by decide +kernel

theorem t39_11_0 : tchk F.r F.a F.b O39 I8 11 0 = true := by decide +kernel

theorem t39_11_2047 : tchk F.r F.a F.b O39 I8 11 2047 = true := by decide +kernel

theorem t39_12_0 : tchk F.r F.a F.b O39 I10 12 0 = true := by decide +kernel

theorem t39_12_4095 : tchk F.r F.a F.b O39 I10 12 4095 = true := by decide +kernel

theorem ph39 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 39 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 0) % F.per) = U40 := by rw [show (39 + F.L 0) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e39) hq t39_0_0)
      (Fam.trans_of_tchk (e39) hq t39_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 1) % F.per) = U42 := by rw [show (39 + F.L 1) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e39) hq t39_1_0)
      (Fam.trans_of_tchk (e39) hq t39_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 2) % F.per) = U44 := by rw [show (39 + F.L 2) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e39) hq t39_2_0)
      (Fam.trans_of_tchk (e39) hq t39_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 3) % F.per) = U46 := by rw [show (39 + F.L 3) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu46) t39_3_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu46) t39_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 4) % F.per) = U48 := by rw [show (39 + F.L 4) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu48) t39_4_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu48) t39_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 5) % F.per) = U50 := by rw [show (39 + F.L 5) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu50) t39_5_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu50) t39_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 6) % F.per) = U52 := by rw [show (39 + F.L 6) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu52) t39_6_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu52) t39_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 7) % F.per) = U0 := by rw [show (39 + F.L 7) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu0) t39_7_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu0) t39_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 8) % F.per) = U2 := by rw [show (39 + F.L 8) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu2) t39_8_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu2) t39_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 9) % F.per) = U4 := by rw [show (39 + F.L 9) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu4) t39_9_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu4) t39_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 10) % F.per) = U6 := by rw [show (39 + F.L 10) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu6) t39_10_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu6) t39_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 11) % F.per) = U8 := by rw [show (39 + F.L 11) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu8) t39_11_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu8) t39_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((39 + F.L 12) % F.per) = U10 := by rw [show (39 + F.L 12) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu10) t39_12_0)
      (Fam.trans_coarse (by decide) (e39) hq (ichk_sound uo39) (ichk_sound iu10) t39_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 39) _ _ _ _ _ _ _; rw [e39]; exact ichk_sound bo39) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t40_0_0 : tchk F.r F.a F.b U40 U41 0 0 = true := by decide +kernel

theorem t40_1_0 : tchk F.r F.a F.b U40 U43 1 0 = true := by decide +kernel

theorem t40_1_1 : tchk F.r F.a F.b U40 U43 1 1 = true := by decide +kernel

theorem t40_2_0 : tchk F.r F.a F.b U40 U45 2 0 = true := by decide +kernel

theorem t40_2_3 : tchk F.r F.a F.b U40 U45 2 3 = true := by decide +kernel

theorem t40_3_0 : tchk F.r F.a F.b O40 I47 3 0 = true := by decide +kernel

theorem t40_3_7 : tchk F.r F.a F.b O40 I47 3 7 = true := by decide +kernel

theorem t40_4_0 : tchk F.r F.a F.b O40 I49 4 0 = true := by decide +kernel

theorem t40_4_15 : tchk F.r F.a F.b O40 I49 4 15 = true := by decide +kernel

theorem t40_5_0 : tchk F.r F.a F.b O40 I51 5 0 = true := by decide +kernel

theorem t40_5_31 : tchk F.r F.a F.b O40 I51 5 31 = true := by decide +kernel

theorem t40_6_0 : tchk F.r F.a F.b O40 I53 6 0 = true := by decide +kernel

theorem t40_6_63 : tchk F.r F.a F.b O40 I53 6 63 = true := by decide +kernel

theorem t40_7_0 : tchk F.r F.a F.b O40 I1 7 0 = true := by decide +kernel

theorem t40_7_127 : tchk F.r F.a F.b O40 I1 7 127 = true := by decide +kernel

theorem t40_8_0 : tchk F.r F.a F.b O40 I3 8 0 = true := by decide +kernel

theorem t40_8_255 : tchk F.r F.a F.b O40 I3 8 255 = true := by decide +kernel

theorem t40_9_0 : tchk F.r F.a F.b O40 I5 9 0 = true := by decide +kernel

theorem t40_9_511 : tchk F.r F.a F.b O40 I5 9 511 = true := by decide +kernel

theorem t40_10_0 : tchk F.r F.a F.b O40 I7 10 0 = true := by decide +kernel

theorem t40_10_1023 : tchk F.r F.a F.b O40 I7 10 1023 = true := by decide +kernel

theorem t40_11_0 : tchk F.r F.a F.b O40 I9 11 0 = true := by decide +kernel

theorem t40_11_2047 : tchk F.r F.a F.b O40 I9 11 2047 = true := by decide +kernel

theorem t40_12_0 : tchk F.r F.a F.b O40 I11 12 0 = true := by decide +kernel

theorem t40_12_4095 : tchk F.r F.a F.b O40 I11 12 4095 = true := by decide +kernel

theorem ph40 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 40 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 0) % F.per) = U41 := by rw [show (40 + F.L 0) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e40) hq t40_0_0)
      (Fam.trans_of_tchk (e40) hq t40_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 1) % F.per) = U43 := by rw [show (40 + F.L 1) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e40) hq t40_1_0)
      (Fam.trans_of_tchk (e40) hq t40_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 2) % F.per) = U45 := by rw [show (40 + F.L 2) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e40) hq t40_2_0)
      (Fam.trans_of_tchk (e40) hq t40_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 3) % F.per) = U47 := by rw [show (40 + F.L 3) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu47) t40_3_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu47) t40_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 4) % F.per) = U49 := by rw [show (40 + F.L 4) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu49) t40_4_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu49) t40_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 5) % F.per) = U51 := by rw [show (40 + F.L 5) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu51) t40_5_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu51) t40_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 6) % F.per) = U53 := by rw [show (40 + F.L 6) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu53) t40_6_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu53) t40_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 7) % F.per) = U1 := by rw [show (40 + F.L 7) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu1) t40_7_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu1) t40_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 8) % F.per) = U3 := by rw [show (40 + F.L 8) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu3) t40_8_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu3) t40_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 9) % F.per) = U5 := by rw [show (40 + F.L 9) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu5) t40_9_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu5) t40_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 10) % F.per) = U7 := by rw [show (40 + F.L 10) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu7) t40_10_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu7) t40_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 11) % F.per) = U9 := by rw [show (40 + F.L 11) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu9) t40_11_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu9) t40_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((40 + F.L 12) % F.per) = U11 := by rw [show (40 + F.L 12) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu11) t40_12_0)
      (Fam.trans_coarse (by decide) (e40) hq (ichk_sound uo40) (ichk_sound iu11) t40_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 40) _ _ _ _ _ _ _; rw [e40]; exact ichk_sound bo40) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t41_0_0 : tchk F.r F.a F.b U41 U42 0 0 = true := by decide +kernel

theorem t41_1_0 : tchk F.r F.a F.b U41 U44 1 0 = true := by decide +kernel

theorem t41_1_1 : tchk F.r F.a F.b U41 U44 1 1 = true := by decide +kernel

theorem t41_2_0 : tchk F.r F.a F.b U41 U46 2 0 = true := by decide +kernel

theorem t41_2_3 : tchk F.r F.a F.b U41 U46 2 3 = true := by decide +kernel

theorem t41_3_0 : tchk F.r F.a F.b O41 I48 3 0 = true := by decide +kernel

theorem t41_3_7 : tchk F.r F.a F.b O41 I48 3 7 = true := by decide +kernel

theorem t41_4_0 : tchk F.r F.a F.b O41 I50 4 0 = true := by decide +kernel

theorem t41_4_15 : tchk F.r F.a F.b O41 I50 4 15 = true := by decide +kernel

theorem t41_5_0 : tchk F.r F.a F.b O41 I52 5 0 = true := by decide +kernel

theorem t41_5_31 : tchk F.r F.a F.b O41 I52 5 31 = true := by decide +kernel

theorem t41_6_0 : tchk F.r F.a F.b O41 I0 6 0 = true := by decide +kernel

theorem t41_6_63 : tchk F.r F.a F.b O41 I0 6 63 = true := by decide +kernel

theorem t41_7_0 : tchk F.r F.a F.b O41 I2 7 0 = true := by decide +kernel

theorem t41_7_127 : tchk F.r F.a F.b O41 I2 7 127 = true := by decide +kernel

theorem t41_8_0 : tchk F.r F.a F.b O41 I4 8 0 = true := by decide +kernel

theorem t41_8_255 : tchk F.r F.a F.b O41 I4 8 255 = true := by decide +kernel

theorem t41_9_0 : tchk F.r F.a F.b O41 I6 9 0 = true := by decide +kernel

theorem t41_9_511 : tchk F.r F.a F.b O41 I6 9 511 = true := by decide +kernel

theorem t41_10_0 : tchk F.r F.a F.b O41 I8 10 0 = true := by decide +kernel

theorem t41_10_1023 : tchk F.r F.a F.b O41 I8 10 1023 = true := by decide +kernel

theorem t41_11_0 : tchk F.r F.a F.b O41 I10 11 0 = true := by decide +kernel

theorem t41_11_2047 : tchk F.r F.a F.b O41 I10 11 2047 = true := by decide +kernel

theorem t41_12_0 : tchk F.r F.a F.b O41 I12 12 0 = true := by decide +kernel

theorem t41_12_4095 : tchk F.r F.a F.b O41 I12 12 4095 = true := by decide +kernel

theorem ph41 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 41 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 0) % F.per) = U42 := by rw [show (41 + F.L 0) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e41) hq t41_0_0)
      (Fam.trans_of_tchk (e41) hq t41_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 1) % F.per) = U44 := by rw [show (41 + F.L 1) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e41) hq t41_1_0)
      (Fam.trans_of_tchk (e41) hq t41_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 2) % F.per) = U46 := by rw [show (41 + F.L 2) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e41) hq t41_2_0)
      (Fam.trans_of_tchk (e41) hq t41_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 3) % F.per) = U48 := by rw [show (41 + F.L 3) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu48) t41_3_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu48) t41_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 4) % F.per) = U50 := by rw [show (41 + F.L 4) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu50) t41_4_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu50) t41_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 5) % F.per) = U52 := by rw [show (41 + F.L 5) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu52) t41_5_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu52) t41_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 6) % F.per) = U0 := by rw [show (41 + F.L 6) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu0) t41_6_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu0) t41_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 7) % F.per) = U2 := by rw [show (41 + F.L 7) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu2) t41_7_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu2) t41_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 8) % F.per) = U4 := by rw [show (41 + F.L 8) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu4) t41_8_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu4) t41_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 9) % F.per) = U6 := by rw [show (41 + F.L 9) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu6) t41_9_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu6) t41_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 10) % F.per) = U8 := by rw [show (41 + F.L 10) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu8) t41_10_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu8) t41_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 11) % F.per) = U10 := by rw [show (41 + F.L 11) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu10) t41_11_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu10) t41_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((41 + F.L 12) % F.per) = U12 := by rw [show (41 + F.L 12) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu12) t41_12_0)
      (Fam.trans_coarse (by decide) (e41) hq (ichk_sound uo41) (ichk_sound iu12) t41_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 41) _ _ _ _ _ _ _; rw [e41]; exact ichk_sound bo41) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t42_0_0 : tchk F.r F.a F.b U42 U43 0 0 = true := by decide +kernel

theorem t42_1_0 : tchk F.r F.a F.b U42 U45 1 0 = true := by decide +kernel

theorem t42_1_1 : tchk F.r F.a F.b U42 U45 1 1 = true := by decide +kernel

theorem t42_2_0 : tchk F.r F.a F.b U42 U47 2 0 = true := by decide +kernel

theorem t42_2_3 : tchk F.r F.a F.b U42 U47 2 3 = true := by decide +kernel

theorem t42_3_0 : tchk F.r F.a F.b O42 I49 3 0 = true := by decide +kernel

theorem t42_3_7 : tchk F.r F.a F.b O42 I49 3 7 = true := by decide +kernel

theorem t42_4_0 : tchk F.r F.a F.b O42 I51 4 0 = true := by decide +kernel

theorem t42_4_15 : tchk F.r F.a F.b O42 I51 4 15 = true := by decide +kernel

theorem t42_5_0 : tchk F.r F.a F.b O42 I53 5 0 = true := by decide +kernel

theorem t42_5_31 : tchk F.r F.a F.b O42 I53 5 31 = true := by decide +kernel

theorem t42_6_0 : tchk F.r F.a F.b O42 I1 6 0 = true := by decide +kernel

theorem t42_6_63 : tchk F.r F.a F.b O42 I1 6 63 = true := by decide +kernel

theorem t42_7_0 : tchk F.r F.a F.b O42 I3 7 0 = true := by decide +kernel

theorem t42_7_127 : tchk F.r F.a F.b O42 I3 7 127 = true := by decide +kernel

theorem t42_8_0 : tchk F.r F.a F.b O42 I5 8 0 = true := by decide +kernel

theorem t42_8_255 : tchk F.r F.a F.b O42 I5 8 255 = true := by decide +kernel

theorem t42_9_0 : tchk F.r F.a F.b O42 I7 9 0 = true := by decide +kernel

theorem t42_9_511 : tchk F.r F.a F.b O42 I7 9 511 = true := by decide +kernel

theorem t42_10_0 : tchk F.r F.a F.b O42 I9 10 0 = true := by decide +kernel

theorem t42_10_1023 : tchk F.r F.a F.b O42 I9 10 1023 = true := by decide +kernel

theorem t42_11_0 : tchk F.r F.a F.b O42 I11 11 0 = true := by decide +kernel

theorem t42_11_2047 : tchk F.r F.a F.b O42 I11 11 2047 = true := by decide +kernel

theorem t42_12_0 : tchk F.r F.a F.b O42 I13 12 0 = true := by decide +kernel

theorem t42_12_4095 : tchk F.r F.a F.b O42 I13 12 4095 = true := by decide +kernel

theorem ph42 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 42 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 0) % F.per) = U43 := by rw [show (42 + F.L 0) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e42) hq t42_0_0)
      (Fam.trans_of_tchk (e42) hq t42_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 1) % F.per) = U45 := by rw [show (42 + F.L 1) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e42) hq t42_1_0)
      (Fam.trans_of_tchk (e42) hq t42_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 2) % F.per) = U47 := by rw [show (42 + F.L 2) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e42) hq t42_2_0)
      (Fam.trans_of_tchk (e42) hq t42_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 3) % F.per) = U49 := by rw [show (42 + F.L 3) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu49) t42_3_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu49) t42_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 4) % F.per) = U51 := by rw [show (42 + F.L 4) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu51) t42_4_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu51) t42_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 5) % F.per) = U53 := by rw [show (42 + F.L 5) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu53) t42_5_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu53) t42_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 6) % F.per) = U1 := by rw [show (42 + F.L 6) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu1) t42_6_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu1) t42_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 7) % F.per) = U3 := by rw [show (42 + F.L 7) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu3) t42_7_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu3) t42_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 8) % F.per) = U5 := by rw [show (42 + F.L 8) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu5) t42_8_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu5) t42_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 9) % F.per) = U7 := by rw [show (42 + F.L 9) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu7) t42_9_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu7) t42_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 10) % F.per) = U9 := by rw [show (42 + F.L 10) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu9) t42_10_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu9) t42_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 11) % F.per) = U11 := by rw [show (42 + F.L 11) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu11) t42_11_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu11) t42_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((42 + F.L 12) % F.per) = U13 := by rw [show (42 + F.L 12) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu13) t42_12_0)
      (Fam.trans_coarse (by decide) (e42) hq (ichk_sound uo42) (ichk_sound iu13) t42_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 42) _ _ _ _ _ _ _; rw [e42]; exact ichk_sound bo42) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t43_0_0 : tchk F.r F.a F.b U43 U44 0 0 = true := by decide +kernel

theorem t43_1_0 : tchk F.r F.a F.b U43 U46 1 0 = true := by decide +kernel

theorem t43_1_1 : tchk F.r F.a F.b U43 U46 1 1 = true := by decide +kernel

theorem t43_2_0 : tchk F.r F.a F.b U43 U48 2 0 = true := by decide +kernel

theorem t43_2_3 : tchk F.r F.a F.b U43 U48 2 3 = true := by decide +kernel

theorem t43_3_0 : tchk F.r F.a F.b O43 I50 3 0 = true := by decide +kernel

theorem t43_3_7 : tchk F.r F.a F.b O43 I50 3 7 = true := by decide +kernel

theorem t43_4_0 : tchk F.r F.a F.b O43 I52 4 0 = true := by decide +kernel

theorem t43_4_15 : tchk F.r F.a F.b O43 I52 4 15 = true := by decide +kernel

theorem t43_5_0 : tchk F.r F.a F.b O43 I0 5 0 = true := by decide +kernel

theorem t43_5_31 : tchk F.r F.a F.b O43 I0 5 31 = true := by decide +kernel

theorem t43_6_0 : tchk F.r F.a F.b O43 I2 6 0 = true := by decide +kernel

theorem t43_6_63 : tchk F.r F.a F.b O43 I2 6 63 = true := by decide +kernel

theorem t43_7_0 : tchk F.r F.a F.b O43 I4 7 0 = true := by decide +kernel

theorem t43_7_127 : tchk F.r F.a F.b O43 I4 7 127 = true := by decide +kernel

theorem t43_8_0 : tchk F.r F.a F.b O43 I6 8 0 = true := by decide +kernel

theorem t43_8_255 : tchk F.r F.a F.b O43 I6 8 255 = true := by decide +kernel

theorem t43_9_0 : tchk F.r F.a F.b O43 I8 9 0 = true := by decide +kernel

theorem t43_9_511 : tchk F.r F.a F.b O43 I8 9 511 = true := by decide +kernel

theorem t43_10_0 : tchk F.r F.a F.b O43 I10 10 0 = true := by decide +kernel

theorem t43_10_1023 : tchk F.r F.a F.b O43 I10 10 1023 = true := by decide +kernel

theorem t43_11_0 : tchk F.r F.a F.b O43 I12 11 0 = true := by decide +kernel

theorem t43_11_2047 : tchk F.r F.a F.b O43 I12 11 2047 = true := by decide +kernel

theorem t43_12_0 : tchk F.r F.a F.b O43 I14 12 0 = true := by decide +kernel

theorem t43_12_4095 : tchk F.r F.a F.b O43 I14 12 4095 = true := by decide +kernel

theorem ph43 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 43 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 0) % F.per) = U44 := by rw [show (43 + F.L 0) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e43) hq t43_0_0)
      (Fam.trans_of_tchk (e43) hq t43_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 1) % F.per) = U46 := by rw [show (43 + F.L 1) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e43) hq t43_1_0)
      (Fam.trans_of_tchk (e43) hq t43_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 2) % F.per) = U48 := by rw [show (43 + F.L 2) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e43) hq t43_2_0)
      (Fam.trans_of_tchk (e43) hq t43_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 3) % F.per) = U50 := by rw [show (43 + F.L 3) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu50) t43_3_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu50) t43_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 4) % F.per) = U52 := by rw [show (43 + F.L 4) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu52) t43_4_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu52) t43_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 5) % F.per) = U0 := by rw [show (43 + F.L 5) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu0) t43_5_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu0) t43_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 6) % F.per) = U2 := by rw [show (43 + F.L 6) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu2) t43_6_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu2) t43_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 7) % F.per) = U4 := by rw [show (43 + F.L 7) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu4) t43_7_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu4) t43_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 8) % F.per) = U6 := by rw [show (43 + F.L 8) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu6) t43_8_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu6) t43_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 9) % F.per) = U8 := by rw [show (43 + F.L 9) % F.per = 8 from rfl]; exact e8
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu8) t43_9_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu8) t43_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 10) % F.per) = U10 := by rw [show (43 + F.L 10) % F.per = 10 from rfl]; exact e10
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu10) t43_10_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu10) t43_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 11) % F.per) = U12 := by rw [show (43 + F.L 11) % F.per = 12 from rfl]; exact e12
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu12) t43_11_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu12) t43_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((43 + F.L 12) % F.per) = U14 := by rw [show (43 + F.L 12) % F.per = 14 from rfl]; exact e14
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu14) t43_12_0)
      (Fam.trans_coarse (by decide) (e43) hq (ichk_sound uo43) (ichk_sound iu14) t43_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 43) _ _ _ _ _ _ _; rw [e43]; exact ichk_sound bo43) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t44_0_0 : tchk F.r F.a F.b U44 U45 0 0 = true := by decide +kernel

theorem t44_1_0 : tchk F.r F.a F.b U44 U47 1 0 = true := by decide +kernel

theorem t44_1_1 : tchk F.r F.a F.b U44 U47 1 1 = true := by decide +kernel

theorem t44_2_0 : tchk F.r F.a F.b U44 U49 2 0 = true := by decide +kernel

theorem t44_2_3 : tchk F.r F.a F.b U44 U49 2 3 = true := by decide +kernel

theorem t44_3_0 : tchk F.r F.a F.b O44 I51 3 0 = true := by decide +kernel

theorem t44_3_7 : tchk F.r F.a F.b O44 I51 3 7 = true := by decide +kernel

theorem t44_4_0 : tchk F.r F.a F.b O44 I53 4 0 = true := by decide +kernel

theorem t44_4_15 : tchk F.r F.a F.b O44 I53 4 15 = true := by decide +kernel

theorem t44_5_0 : tchk F.r F.a F.b O44 I1 5 0 = true := by decide +kernel

theorem t44_5_31 : tchk F.r F.a F.b O44 I1 5 31 = true := by decide +kernel

theorem t44_6_0 : tchk F.r F.a F.b O44 I3 6 0 = true := by decide +kernel

theorem t44_6_63 : tchk F.r F.a F.b O44 I3 6 63 = true := by decide +kernel

theorem t44_7_0 : tchk F.r F.a F.b O44 I5 7 0 = true := by decide +kernel

theorem t44_7_127 : tchk F.r F.a F.b O44 I5 7 127 = true := by decide +kernel

theorem t44_8_0 : tchk F.r F.a F.b O44 I7 8 0 = true := by decide +kernel

theorem t44_8_255 : tchk F.r F.a F.b O44 I7 8 255 = true := by decide +kernel

theorem t44_9_0 : tchk F.r F.a F.b O44 I9 9 0 = true := by decide +kernel

theorem t44_9_511 : tchk F.r F.a F.b O44 I9 9 511 = true := by decide +kernel

theorem t44_10_0 : tchk F.r F.a F.b O44 I11 10 0 = true := by decide +kernel

theorem t44_10_1023 : tchk F.r F.a F.b O44 I11 10 1023 = true := by decide +kernel

theorem t44_11_0 : tchk F.r F.a F.b O44 I13 11 0 = true := by decide +kernel

theorem t44_11_2047 : tchk F.r F.a F.b O44 I13 11 2047 = true := by decide +kernel

theorem t44_12_0 : tchk F.r F.a F.b O44 I15 12 0 = true := by decide +kernel

theorem t44_12_4095 : tchk F.r F.a F.b O44 I15 12 4095 = true := by decide +kernel

theorem ph44 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 44 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 0) % F.per) = U45 := by rw [show (44 + F.L 0) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e44) hq t44_0_0)
      (Fam.trans_of_tchk (e44) hq t44_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 1) % F.per) = U47 := by rw [show (44 + F.L 1) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e44) hq t44_1_0)
      (Fam.trans_of_tchk (e44) hq t44_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 2) % F.per) = U49 := by rw [show (44 + F.L 2) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e44) hq t44_2_0)
      (Fam.trans_of_tchk (e44) hq t44_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 3) % F.per) = U51 := by rw [show (44 + F.L 3) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu51) t44_3_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu51) t44_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 4) % F.per) = U53 := by rw [show (44 + F.L 4) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu53) t44_4_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu53) t44_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 5) % F.per) = U1 := by rw [show (44 + F.L 5) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu1) t44_5_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu1) t44_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 6) % F.per) = U3 := by rw [show (44 + F.L 6) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu3) t44_6_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu3) t44_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 7) % F.per) = U5 := by rw [show (44 + F.L 7) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu5) t44_7_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu5) t44_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 8) % F.per) = U7 := by rw [show (44 + F.L 8) % F.per = 7 from rfl]; exact e7
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu7) t44_8_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu7) t44_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 9) % F.per) = U9 := by rw [show (44 + F.L 9) % F.per = 9 from rfl]; exact e9
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu9) t44_9_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu9) t44_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 10) % F.per) = U11 := by rw [show (44 + F.L 10) % F.per = 11 from rfl]; exact e11
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu11) t44_10_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu11) t44_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 11) % F.per) = U13 := by rw [show (44 + F.L 11) % F.per = 13 from rfl]; exact e13
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu13) t44_11_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu13) t44_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((44 + F.L 12) % F.per) = U15 := by rw [show (44 + F.L 12) % F.per = 15 from rfl]; exact e15
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu15) t44_12_0)
      (Fam.trans_coarse (by decide) (e44) hq (ichk_sound uo44) (ichk_sound iu15) t44_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 44) _ _ _ _ _ _ _; rw [e44]; exact ichk_sound bo44) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

end Converge.Hd
