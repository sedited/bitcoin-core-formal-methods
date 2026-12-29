import Converge.Hd.Pre1

namespace Converge.Hd

open Converge

theorem t27_0_0 : tchk F.r F.a F.b U27 U28 0 0 = true := by decide +kernel

theorem t27_1_0 : tchk F.r F.a F.b U27 U30 1 0 = true := by decide +kernel

theorem t27_1_1 : tchk F.r F.a F.b U27 U30 1 1 = true := by decide +kernel

theorem t27_2_0 : tchk F.r F.a F.b U27 U32 2 0 = true := by decide +kernel

theorem t27_2_3 : tchk F.r F.a F.b U27 U32 2 3 = true := by decide +kernel

theorem t27_3_0 : tchk F.r F.a F.b O27 I34 3 0 = true := by decide +kernel

theorem t27_3_7 : tchk F.r F.a F.b O27 I34 3 7 = true := by decide +kernel

theorem t27_4_0 : tchk F.r F.a F.b O27 I36 4 0 = true := by decide +kernel

theorem t27_4_15 : tchk F.r F.a F.b O27 I36 4 15 = true := by decide +kernel

theorem t27_5_0 : tchk F.r F.a F.b O27 I38 5 0 = true := by decide +kernel

theorem t27_5_31 : tchk F.r F.a F.b O27 I38 5 31 = true := by decide +kernel

theorem t27_6_0 : tchk F.r F.a F.b O27 I40 6 0 = true := by decide +kernel

theorem t27_6_63 : tchk F.r F.a F.b O27 I40 6 63 = true := by decide +kernel

theorem t27_7_0 : tchk F.r F.a F.b O27 I42 7 0 = true := by decide +kernel

theorem t27_7_127 : tchk F.r F.a F.b O27 I42 7 127 = true := by decide +kernel

theorem t27_8_0 : tchk F.r F.a F.b O27 I44 8 0 = true := by decide +kernel

theorem t27_8_255 : tchk F.r F.a F.b O27 I44 8 255 = true := by decide +kernel

theorem t27_9_0 : tchk F.r F.a F.b O27 I46 9 0 = true := by decide +kernel

theorem t27_9_511 : tchk F.r F.a F.b O27 I46 9 511 = true := by decide +kernel

theorem t27_10_0 : tchk F.r F.a F.b O27 I48 10 0 = true := by decide +kernel

theorem t27_10_1023 : tchk F.r F.a F.b O27 I48 10 1023 = true := by decide +kernel

theorem t27_11_0 : tchk F.r F.a F.b O27 I50 11 0 = true := by decide +kernel

theorem t27_11_2047 : tchk F.r F.a F.b O27 I50 11 2047 = true := by decide +kernel

theorem t27_12_0 : tchk F.r F.a F.b O27 I52 12 0 = true := by decide +kernel

theorem t27_12_4095 : tchk F.r F.a F.b O27 I52 12 4095 = true := by decide +kernel

theorem ph27 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 27 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 0) % F.per) = U28 := by rw [show (27 + F.L 0) % F.per = 28 from rfl]; exact e28
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e27) hq t27_0_0)
      (Fam.trans_of_tchk (e27) hq t27_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 1) % F.per) = U30 := by rw [show (27 + F.L 1) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e27) hq t27_1_0)
      (Fam.trans_of_tchk (e27) hq t27_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 2) % F.per) = U32 := by rw [show (27 + F.L 2) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e27) hq t27_2_0)
      (Fam.trans_of_tchk (e27) hq t27_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 3) % F.per) = U34 := by rw [show (27 + F.L 3) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu34) t27_3_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu34) t27_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 4) % F.per) = U36 := by rw [show (27 + F.L 4) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu36) t27_4_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu36) t27_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 5) % F.per) = U38 := by rw [show (27 + F.L 5) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu38) t27_5_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu38) t27_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 6) % F.per) = U40 := by rw [show (27 + F.L 6) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu40) t27_6_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu40) t27_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 7) % F.per) = U42 := by rw [show (27 + F.L 7) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu42) t27_7_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu42) t27_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 8) % F.per) = U44 := by rw [show (27 + F.L 8) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu44) t27_8_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu44) t27_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 9) % F.per) = U46 := by rw [show (27 + F.L 9) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu46) t27_9_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu46) t27_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 10) % F.per) = U48 := by rw [show (27 + F.L 10) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu48) t27_10_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu48) t27_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 11) % F.per) = U50 := by rw [show (27 + F.L 11) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu50) t27_11_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu50) t27_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((27 + F.L 12) % F.per) = U52 := by rw [show (27 + F.L 12) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu52) t27_12_0)
      (Fam.trans_coarse (by decide) (e27) hq (ichk_sound uo27) (ichk_sound iu52) t27_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 27) _ _ _ _ _ _ _; rw [e27]; exact ichk_sound bo27) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t28_0_0 : tchk F.r F.a F.b U28 U29 0 0 = true := by decide +kernel

theorem t28_1_0 : tchk F.r F.a F.b U28 U31 1 0 = true := by decide +kernel

theorem t28_1_1 : tchk F.r F.a F.b U28 U31 1 1 = true := by decide +kernel

theorem t28_2_0 : tchk F.r F.a F.b U28 U33 2 0 = true := by decide +kernel

theorem t28_2_3 : tchk F.r F.a F.b U28 U33 2 3 = true := by decide +kernel

theorem t28_3_0 : tchk F.r F.a F.b O28 I35 3 0 = true := by decide +kernel

theorem t28_3_7 : tchk F.r F.a F.b O28 I35 3 7 = true := by decide +kernel

theorem t28_4_0 : tchk F.r F.a F.b O28 I37 4 0 = true := by decide +kernel

theorem t28_4_15 : tchk F.r F.a F.b O28 I37 4 15 = true := by decide +kernel

theorem t28_5_0 : tchk F.r F.a F.b O28 I39 5 0 = true := by decide +kernel

theorem t28_5_31 : tchk F.r F.a F.b O28 I39 5 31 = true := by decide +kernel

theorem t28_6_0 : tchk F.r F.a F.b O28 I41 6 0 = true := by decide +kernel

theorem t28_6_63 : tchk F.r F.a F.b O28 I41 6 63 = true := by decide +kernel

theorem t28_7_0 : tchk F.r F.a F.b O28 I43 7 0 = true := by decide +kernel

theorem t28_7_127 : tchk F.r F.a F.b O28 I43 7 127 = true := by decide +kernel

theorem t28_8_0 : tchk F.r F.a F.b O28 I45 8 0 = true := by decide +kernel

theorem t28_8_255 : tchk F.r F.a F.b O28 I45 8 255 = true := by decide +kernel

theorem t28_9_0 : tchk F.r F.a F.b O28 I47 9 0 = true := by decide +kernel

theorem t28_9_511 : tchk F.r F.a F.b O28 I47 9 511 = true := by decide +kernel

theorem t28_10_0 : tchk F.r F.a F.b O28 I49 10 0 = true := by decide +kernel

theorem t28_10_1023 : tchk F.r F.a F.b O28 I49 10 1023 = true := by decide +kernel

theorem t28_11_0 : tchk F.r F.a F.b O28 I51 11 0 = true := by decide +kernel

theorem t28_11_2047 : tchk F.r F.a F.b O28 I51 11 2047 = true := by decide +kernel

theorem t28_12_0 : tchk F.r F.a F.b O28 I53 12 0 = true := by decide +kernel

theorem t28_12_4095 : tchk F.r F.a F.b O28 I53 12 4095 = true := by decide +kernel

theorem ph28 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 28 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 0) % F.per) = U29 := by rw [show (28 + F.L 0) % F.per = 29 from rfl]; exact e29
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e28) hq t28_0_0)
      (Fam.trans_of_tchk (e28) hq t28_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 1) % F.per) = U31 := by rw [show (28 + F.L 1) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e28) hq t28_1_0)
      (Fam.trans_of_tchk (e28) hq t28_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 2) % F.per) = U33 := by rw [show (28 + F.L 2) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e28) hq t28_2_0)
      (Fam.trans_of_tchk (e28) hq t28_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 3) % F.per) = U35 := by rw [show (28 + F.L 3) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu35) t28_3_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu35) t28_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 4) % F.per) = U37 := by rw [show (28 + F.L 4) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu37) t28_4_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu37) t28_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 5) % F.per) = U39 := by rw [show (28 + F.L 5) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu39) t28_5_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu39) t28_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 6) % F.per) = U41 := by rw [show (28 + F.L 6) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu41) t28_6_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu41) t28_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 7) % F.per) = U43 := by rw [show (28 + F.L 7) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu43) t28_7_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu43) t28_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 8) % F.per) = U45 := by rw [show (28 + F.L 8) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu45) t28_8_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu45) t28_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 9) % F.per) = U47 := by rw [show (28 + F.L 9) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu47) t28_9_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu47) t28_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 10) % F.per) = U49 := by rw [show (28 + F.L 10) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu49) t28_10_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu49) t28_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 11) % F.per) = U51 := by rw [show (28 + F.L 11) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu51) t28_11_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu51) t28_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((28 + F.L 12) % F.per) = U53 := by rw [show (28 + F.L 12) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu53) t28_12_0)
      (Fam.trans_coarse (by decide) (e28) hq (ichk_sound uo28) (ichk_sound iu53) t28_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 28) _ _ _ _ _ _ _; rw [e28]; exact ichk_sound bo28) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t29_0_0 : tchk F.r F.a F.b U29 U30 0 0 = true := by decide +kernel

theorem t29_1_0 : tchk F.r F.a F.b U29 U32 1 0 = true := by decide +kernel

theorem t29_1_1 : tchk F.r F.a F.b U29 U32 1 1 = true := by decide +kernel

theorem t29_2_0 : tchk F.r F.a F.b U29 U34 2 0 = true := by decide +kernel

theorem t29_2_3 : tchk F.r F.a F.b U29 U34 2 3 = true := by decide +kernel

theorem t29_3_0 : tchk F.r F.a F.b O29 I36 3 0 = true := by decide +kernel

theorem t29_3_7 : tchk F.r F.a F.b O29 I36 3 7 = true := by decide +kernel

theorem t29_4_0 : tchk F.r F.a F.b O29 I38 4 0 = true := by decide +kernel

theorem t29_4_15 : tchk F.r F.a F.b O29 I38 4 15 = true := by decide +kernel

theorem t29_5_0 : tchk F.r F.a F.b O29 I40 5 0 = true := by decide +kernel

theorem t29_5_31 : tchk F.r F.a F.b O29 I40 5 31 = true := by decide +kernel

theorem t29_6_0 : tchk F.r F.a F.b O29 I42 6 0 = true := by decide +kernel

theorem t29_6_63 : tchk F.r F.a F.b O29 I42 6 63 = true := by decide +kernel

theorem t29_7_0 : tchk F.r F.a F.b O29 I44 7 0 = true := by decide +kernel

theorem t29_7_127 : tchk F.r F.a F.b O29 I44 7 127 = true := by decide +kernel

theorem t29_8_0 : tchk F.r F.a F.b O29 I46 8 0 = true := by decide +kernel

theorem t29_8_255 : tchk F.r F.a F.b O29 I46 8 255 = true := by decide +kernel

theorem t29_9_0 : tchk F.r F.a F.b O29 I48 9 0 = true := by decide +kernel

theorem t29_9_511 : tchk F.r F.a F.b O29 I48 9 511 = true := by decide +kernel

theorem t29_10_0 : tchk F.r F.a F.b O29 I50 10 0 = true := by decide +kernel

theorem t29_10_1023 : tchk F.r F.a F.b O29 I50 10 1023 = true := by decide +kernel

theorem t29_11_0 : tchk F.r F.a F.b O29 I52 11 0 = true := by decide +kernel

theorem t29_11_2047 : tchk F.r F.a F.b O29 I52 11 2047 = true := by decide +kernel

theorem t29_12_0 : tchk F.r F.a F.b O29 I0 12 0 = true := by decide +kernel

theorem t29_12_4095 : tchk F.r F.a F.b O29 I0 12 4095 = true := by decide +kernel

theorem ph29 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 29 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 0) % F.per) = U30 := by rw [show (29 + F.L 0) % F.per = 30 from rfl]; exact e30
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e29) hq t29_0_0)
      (Fam.trans_of_tchk (e29) hq t29_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 1) % F.per) = U32 := by rw [show (29 + F.L 1) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e29) hq t29_1_0)
      (Fam.trans_of_tchk (e29) hq t29_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 2) % F.per) = U34 := by rw [show (29 + F.L 2) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e29) hq t29_2_0)
      (Fam.trans_of_tchk (e29) hq t29_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 3) % F.per) = U36 := by rw [show (29 + F.L 3) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu36) t29_3_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu36) t29_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 4) % F.per) = U38 := by rw [show (29 + F.L 4) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu38) t29_4_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu38) t29_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 5) % F.per) = U40 := by rw [show (29 + F.L 5) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu40) t29_5_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu40) t29_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 6) % F.per) = U42 := by rw [show (29 + F.L 6) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu42) t29_6_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu42) t29_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 7) % F.per) = U44 := by rw [show (29 + F.L 7) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu44) t29_7_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu44) t29_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 8) % F.per) = U46 := by rw [show (29 + F.L 8) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu46) t29_8_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu46) t29_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 9) % F.per) = U48 := by rw [show (29 + F.L 9) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu48) t29_9_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu48) t29_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 10) % F.per) = U50 := by rw [show (29 + F.L 10) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu50) t29_10_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu50) t29_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 11) % F.per) = U52 := by rw [show (29 + F.L 11) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu52) t29_11_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu52) t29_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((29 + F.L 12) % F.per) = U0 := by rw [show (29 + F.L 12) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu0) t29_12_0)
      (Fam.trans_coarse (by decide) (e29) hq (ichk_sound uo29) (ichk_sound iu0) t29_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 29) _ _ _ _ _ _ _; rw [e29]; exact ichk_sound bo29) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t30_0_0 : tchk F.r F.a F.b U30 U31 0 0 = true := by decide +kernel

theorem t30_1_0 : tchk F.r F.a F.b U30 U33 1 0 = true := by decide +kernel

theorem t30_1_1 : tchk F.r F.a F.b U30 U33 1 1 = true := by decide +kernel

theorem t30_2_0 : tchk F.r F.a F.b U30 U35 2 0 = true := by decide +kernel

theorem t30_2_3 : tchk F.r F.a F.b U30 U35 2 3 = true := by decide +kernel

theorem t30_3_0 : tchk F.r F.a F.b O30 I37 3 0 = true := by decide +kernel

theorem t30_3_7 : tchk F.r F.a F.b O30 I37 3 7 = true := by decide +kernel

theorem t30_4_0 : tchk F.r F.a F.b O30 I39 4 0 = true := by decide +kernel

theorem t30_4_15 : tchk F.r F.a F.b O30 I39 4 15 = true := by decide +kernel

theorem t30_5_0 : tchk F.r F.a F.b O30 I41 5 0 = true := by decide +kernel

theorem t30_5_31 : tchk F.r F.a F.b O30 I41 5 31 = true := by decide +kernel

theorem t30_6_0 : tchk F.r F.a F.b O30 I43 6 0 = true := by decide +kernel

theorem t30_6_63 : tchk F.r F.a F.b O30 I43 6 63 = true := by decide +kernel

theorem t30_7_0 : tchk F.r F.a F.b O30 I45 7 0 = true := by decide +kernel

theorem t30_7_127 : tchk F.r F.a F.b O30 I45 7 127 = true := by decide +kernel

theorem t30_8_0 : tchk F.r F.a F.b O30 I47 8 0 = true := by decide +kernel

theorem t30_8_255 : tchk F.r F.a F.b O30 I47 8 255 = true := by decide +kernel

theorem t30_9_0 : tchk F.r F.a F.b O30 I49 9 0 = true := by decide +kernel

theorem t30_9_511 : tchk F.r F.a F.b O30 I49 9 511 = true := by decide +kernel

theorem t30_10_0 : tchk F.r F.a F.b O30 I51 10 0 = true := by decide +kernel

theorem t30_10_1023 : tchk F.r F.a F.b O30 I51 10 1023 = true := by decide +kernel

theorem t30_11_0 : tchk F.r F.a F.b O30 I53 11 0 = true := by decide +kernel

theorem t30_11_2047 : tchk F.r F.a F.b O30 I53 11 2047 = true := by decide +kernel

theorem t30_12_0 : tchk F.r F.a F.b O30 I1 12 0 = true := by decide +kernel

theorem t30_12_4095 : tchk F.r F.a F.b O30 I1 12 4095 = true := by decide +kernel

theorem ph30 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 30 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 0) % F.per) = U31 := by rw [show (30 + F.L 0) % F.per = 31 from rfl]; exact e31
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e30) hq t30_0_0)
      (Fam.trans_of_tchk (e30) hq t30_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 1) % F.per) = U33 := by rw [show (30 + F.L 1) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e30) hq t30_1_0)
      (Fam.trans_of_tchk (e30) hq t30_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 2) % F.per) = U35 := by rw [show (30 + F.L 2) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e30) hq t30_2_0)
      (Fam.trans_of_tchk (e30) hq t30_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 3) % F.per) = U37 := by rw [show (30 + F.L 3) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu37) t30_3_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu37) t30_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 4) % F.per) = U39 := by rw [show (30 + F.L 4) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu39) t30_4_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu39) t30_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 5) % F.per) = U41 := by rw [show (30 + F.L 5) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu41) t30_5_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu41) t30_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 6) % F.per) = U43 := by rw [show (30 + F.L 6) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu43) t30_6_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu43) t30_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 7) % F.per) = U45 := by rw [show (30 + F.L 7) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu45) t30_7_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu45) t30_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 8) % F.per) = U47 := by rw [show (30 + F.L 8) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu47) t30_8_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu47) t30_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 9) % F.per) = U49 := by rw [show (30 + F.L 9) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu49) t30_9_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu49) t30_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 10) % F.per) = U51 := by rw [show (30 + F.L 10) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu51) t30_10_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu51) t30_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 11) % F.per) = U53 := by rw [show (30 + F.L 11) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu53) t30_11_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu53) t30_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((30 + F.L 12) % F.per) = U1 := by rw [show (30 + F.L 12) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu1) t30_12_0)
      (Fam.trans_coarse (by decide) (e30) hq (ichk_sound uo30) (ichk_sound iu1) t30_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 30) _ _ _ _ _ _ _; rw [e30]; exact ichk_sound bo30) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t31_0_0 : tchk F.r F.a F.b U31 U32 0 0 = true := by decide +kernel

theorem t31_1_0 : tchk F.r F.a F.b U31 U34 1 0 = true := by decide +kernel

theorem t31_1_1 : tchk F.r F.a F.b U31 U34 1 1 = true := by decide +kernel

theorem t31_2_0 : tchk F.r F.a F.b U31 U36 2 0 = true := by decide +kernel

theorem t31_2_3 : tchk F.r F.a F.b U31 U36 2 3 = true := by decide +kernel

theorem t31_3_0 : tchk F.r F.a F.b O31 I38 3 0 = true := by decide +kernel

theorem t31_3_7 : tchk F.r F.a F.b O31 I38 3 7 = true := by decide +kernel

theorem t31_4_0 : tchk F.r F.a F.b O31 I40 4 0 = true := by decide +kernel

theorem t31_4_15 : tchk F.r F.a F.b O31 I40 4 15 = true := by decide +kernel

theorem t31_5_0 : tchk F.r F.a F.b O31 I42 5 0 = true := by decide +kernel

theorem t31_5_31 : tchk F.r F.a F.b O31 I42 5 31 = true := by decide +kernel

theorem t31_6_0 : tchk F.r F.a F.b O31 I44 6 0 = true := by decide +kernel

theorem t31_6_63 : tchk F.r F.a F.b O31 I44 6 63 = true := by decide +kernel

theorem t31_7_0 : tchk F.r F.a F.b O31 I46 7 0 = true := by decide +kernel

theorem t31_7_127 : tchk F.r F.a F.b O31 I46 7 127 = true := by decide +kernel

theorem t31_8_0 : tchk F.r F.a F.b O31 I48 8 0 = true := by decide +kernel

theorem t31_8_255 : tchk F.r F.a F.b O31 I48 8 255 = true := by decide +kernel

theorem t31_9_0 : tchk F.r F.a F.b O31 I50 9 0 = true := by decide +kernel

theorem t31_9_511 : tchk F.r F.a F.b O31 I50 9 511 = true := by decide +kernel

theorem t31_10_0 : tchk F.r F.a F.b O31 I52 10 0 = true := by decide +kernel

theorem t31_10_1023 : tchk F.r F.a F.b O31 I52 10 1023 = true := by decide +kernel

theorem t31_11_0 : tchk F.r F.a F.b O31 I0 11 0 = true := by decide +kernel

theorem t31_11_2047 : tchk F.r F.a F.b O31 I0 11 2047 = true := by decide +kernel

theorem t31_12_0 : tchk F.r F.a F.b O31 I2 12 0 = true := by decide +kernel

theorem t31_12_4095 : tchk F.r F.a F.b O31 I2 12 4095 = true := by decide +kernel

theorem ph31 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 31 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 0) % F.per) = U32 := by rw [show (31 + F.L 0) % F.per = 32 from rfl]; exact e32
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e31) hq t31_0_0)
      (Fam.trans_of_tchk (e31) hq t31_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 1) % F.per) = U34 := by rw [show (31 + F.L 1) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e31) hq t31_1_0)
      (Fam.trans_of_tchk (e31) hq t31_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 2) % F.per) = U36 := by rw [show (31 + F.L 2) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e31) hq t31_2_0)
      (Fam.trans_of_tchk (e31) hq t31_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 3) % F.per) = U38 := by rw [show (31 + F.L 3) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu38) t31_3_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu38) t31_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 4) % F.per) = U40 := by rw [show (31 + F.L 4) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu40) t31_4_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu40) t31_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 5) % F.per) = U42 := by rw [show (31 + F.L 5) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu42) t31_5_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu42) t31_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 6) % F.per) = U44 := by rw [show (31 + F.L 6) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu44) t31_6_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu44) t31_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 7) % F.per) = U46 := by rw [show (31 + F.L 7) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu46) t31_7_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu46) t31_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 8) % F.per) = U48 := by rw [show (31 + F.L 8) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu48) t31_8_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu48) t31_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 9) % F.per) = U50 := by rw [show (31 + F.L 9) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu50) t31_9_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu50) t31_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 10) % F.per) = U52 := by rw [show (31 + F.L 10) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu52) t31_10_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu52) t31_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 11) % F.per) = U0 := by rw [show (31 + F.L 11) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu0) t31_11_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu0) t31_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((31 + F.L 12) % F.per) = U2 := by rw [show (31 + F.L 12) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu2) t31_12_0)
      (Fam.trans_coarse (by decide) (e31) hq (ichk_sound uo31) (ichk_sound iu2) t31_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 31) _ _ _ _ _ _ _; rw [e31]; exact ichk_sound bo31) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t32_0_0 : tchk F.r F.a F.b U32 U33 0 0 = true := by decide +kernel

theorem t32_1_0 : tchk F.r F.a F.b U32 U35 1 0 = true := by decide +kernel

theorem t32_1_1 : tchk F.r F.a F.b U32 U35 1 1 = true := by decide +kernel

theorem t32_2_0 : tchk F.r F.a F.b U32 U37 2 0 = true := by decide +kernel

theorem t32_2_3 : tchk F.r F.a F.b U32 U37 2 3 = true := by decide +kernel

theorem t32_3_0 : tchk F.r F.a F.b O32 I39 3 0 = true := by decide +kernel

theorem t32_3_7 : tchk F.r F.a F.b O32 I39 3 7 = true := by decide +kernel

theorem t32_4_0 : tchk F.r F.a F.b O32 I41 4 0 = true := by decide +kernel

theorem t32_4_15 : tchk F.r F.a F.b O32 I41 4 15 = true := by decide +kernel

theorem t32_5_0 : tchk F.r F.a F.b O32 I43 5 0 = true := by decide +kernel

theorem t32_5_31 : tchk F.r F.a F.b O32 I43 5 31 = true := by decide +kernel

theorem t32_6_0 : tchk F.r F.a F.b O32 I45 6 0 = true := by decide +kernel

theorem t32_6_63 : tchk F.r F.a F.b O32 I45 6 63 = true := by decide +kernel

theorem t32_7_0 : tchk F.r F.a F.b O32 I47 7 0 = true := by decide +kernel

theorem t32_7_127 : tchk F.r F.a F.b O32 I47 7 127 = true := by decide +kernel

theorem t32_8_0 : tchk F.r F.a F.b O32 I49 8 0 = true := by decide +kernel

theorem t32_8_255 : tchk F.r F.a F.b O32 I49 8 255 = true := by decide +kernel

theorem t32_9_0 : tchk F.r F.a F.b O32 I51 9 0 = true := by decide +kernel

theorem t32_9_511 : tchk F.r F.a F.b O32 I51 9 511 = true := by decide +kernel

theorem t32_10_0 : tchk F.r F.a F.b O32 I53 10 0 = true := by decide +kernel

theorem t32_10_1023 : tchk F.r F.a F.b O32 I53 10 1023 = true := by decide +kernel

theorem t32_11_0 : tchk F.r F.a F.b O32 I1 11 0 = true := by decide +kernel

theorem t32_11_2047 : tchk F.r F.a F.b O32 I1 11 2047 = true := by decide +kernel

theorem t32_12_0 : tchk F.r F.a F.b O32 I3 12 0 = true := by decide +kernel

theorem t32_12_4095 : tchk F.r F.a F.b O32 I3 12 4095 = true := by decide +kernel

theorem ph32 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 32 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 0) % F.per) = U33 := by rw [show (32 + F.L 0) % F.per = 33 from rfl]; exact e33
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e32) hq t32_0_0)
      (Fam.trans_of_tchk (e32) hq t32_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 1) % F.per) = U35 := by rw [show (32 + F.L 1) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e32) hq t32_1_0)
      (Fam.trans_of_tchk (e32) hq t32_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 2) % F.per) = U37 := by rw [show (32 + F.L 2) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e32) hq t32_2_0)
      (Fam.trans_of_tchk (e32) hq t32_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 3) % F.per) = U39 := by rw [show (32 + F.L 3) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu39) t32_3_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu39) t32_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 4) % F.per) = U41 := by rw [show (32 + F.L 4) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu41) t32_4_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu41) t32_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 5) % F.per) = U43 := by rw [show (32 + F.L 5) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu43) t32_5_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu43) t32_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 6) % F.per) = U45 := by rw [show (32 + F.L 6) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu45) t32_6_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu45) t32_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 7) % F.per) = U47 := by rw [show (32 + F.L 7) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu47) t32_7_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu47) t32_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 8) % F.per) = U49 := by rw [show (32 + F.L 8) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu49) t32_8_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu49) t32_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 9) % F.per) = U51 := by rw [show (32 + F.L 9) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu51) t32_9_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu51) t32_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 10) % F.per) = U53 := by rw [show (32 + F.L 10) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu53) t32_10_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu53) t32_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 11) % F.per) = U1 := by rw [show (32 + F.L 11) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu1) t32_11_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu1) t32_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((32 + F.L 12) % F.per) = U3 := by rw [show (32 + F.L 12) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu3) t32_12_0)
      (Fam.trans_coarse (by decide) (e32) hq (ichk_sound uo32) (ichk_sound iu3) t32_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 32) _ _ _ _ _ _ _; rw [e32]; exact ichk_sound bo32) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t33_0_0 : tchk F.r F.a F.b U33 U34 0 0 = true := by decide +kernel

theorem t33_1_0 : tchk F.r F.a F.b U33 U36 1 0 = true := by decide +kernel

theorem t33_1_1 : tchk F.r F.a F.b U33 U36 1 1 = true := by decide +kernel

theorem t33_2_0 : tchk F.r F.a F.b U33 U38 2 0 = true := by decide +kernel

theorem t33_2_3 : tchk F.r F.a F.b U33 U38 2 3 = true := by decide +kernel

theorem t33_3_0 : tchk F.r F.a F.b O33 I40 3 0 = true := by decide +kernel

theorem t33_3_7 : tchk F.r F.a F.b O33 I40 3 7 = true := by decide +kernel

theorem t33_4_0 : tchk F.r F.a F.b O33 I42 4 0 = true := by decide +kernel

theorem t33_4_15 : tchk F.r F.a F.b O33 I42 4 15 = true := by decide +kernel

theorem t33_5_0 : tchk F.r F.a F.b O33 I44 5 0 = true := by decide +kernel

theorem t33_5_31 : tchk F.r F.a F.b O33 I44 5 31 = true := by decide +kernel

theorem t33_6_0 : tchk F.r F.a F.b O33 I46 6 0 = true := by decide +kernel

theorem t33_6_63 : tchk F.r F.a F.b O33 I46 6 63 = true := by decide +kernel

theorem t33_7_0 : tchk F.r F.a F.b O33 I48 7 0 = true := by decide +kernel

theorem t33_7_127 : tchk F.r F.a F.b O33 I48 7 127 = true := by decide +kernel

theorem t33_8_0 : tchk F.r F.a F.b O33 I50 8 0 = true := by decide +kernel

theorem t33_8_255 : tchk F.r F.a F.b O33 I50 8 255 = true := by decide +kernel

theorem t33_9_0 : tchk F.r F.a F.b O33 I52 9 0 = true := by decide +kernel

theorem t33_9_511 : tchk F.r F.a F.b O33 I52 9 511 = true := by decide +kernel

theorem t33_10_0 : tchk F.r F.a F.b O33 I0 10 0 = true := by decide +kernel

theorem t33_10_1023 : tchk F.r F.a F.b O33 I0 10 1023 = true := by decide +kernel

theorem t33_11_0 : tchk F.r F.a F.b O33 I2 11 0 = true := by decide +kernel

theorem t33_11_2047 : tchk F.r F.a F.b O33 I2 11 2047 = true := by decide +kernel

theorem t33_12_0 : tchk F.r F.a F.b O33 I4 12 0 = true := by decide +kernel

theorem t33_12_4095 : tchk F.r F.a F.b O33 I4 12 4095 = true := by decide +kernel

theorem ph33 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 33 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 0) % F.per) = U34 := by rw [show (33 + F.L 0) % F.per = 34 from rfl]; exact e34
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e33) hq t33_0_0)
      (Fam.trans_of_tchk (e33) hq t33_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 1) % F.per) = U36 := by rw [show (33 + F.L 1) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e33) hq t33_1_0)
      (Fam.trans_of_tchk (e33) hq t33_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 2) % F.per) = U38 := by rw [show (33 + F.L 2) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e33) hq t33_2_0)
      (Fam.trans_of_tchk (e33) hq t33_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 3) % F.per) = U40 := by rw [show (33 + F.L 3) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu40) t33_3_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu40) t33_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 4) % F.per) = U42 := by rw [show (33 + F.L 4) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu42) t33_4_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu42) t33_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 5) % F.per) = U44 := by rw [show (33 + F.L 5) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu44) t33_5_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu44) t33_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 6) % F.per) = U46 := by rw [show (33 + F.L 6) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu46) t33_6_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu46) t33_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 7) % F.per) = U48 := by rw [show (33 + F.L 7) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu48) t33_7_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu48) t33_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 8) % F.per) = U50 := by rw [show (33 + F.L 8) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu50) t33_8_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu50) t33_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 9) % F.per) = U52 := by rw [show (33 + F.L 9) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu52) t33_9_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu52) t33_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 10) % F.per) = U0 := by rw [show (33 + F.L 10) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu0) t33_10_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu0) t33_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 11) % F.per) = U2 := by rw [show (33 + F.L 11) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu2) t33_11_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu2) t33_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((33 + F.L 12) % F.per) = U4 := by rw [show (33 + F.L 12) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu4) t33_12_0)
      (Fam.trans_coarse (by decide) (e33) hq (ichk_sound uo33) (ichk_sound iu4) t33_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 33) _ _ _ _ _ _ _; rw [e33]; exact ichk_sound bo33) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t34_0_0 : tchk F.r F.a F.b U34 U35 0 0 = true := by decide +kernel

theorem t34_1_0 : tchk F.r F.a F.b U34 U37 1 0 = true := by decide +kernel

theorem t34_1_1 : tchk F.r F.a F.b U34 U37 1 1 = true := by decide +kernel

theorem t34_2_0 : tchk F.r F.a F.b U34 U39 2 0 = true := by decide +kernel

theorem t34_2_3 : tchk F.r F.a F.b U34 U39 2 3 = true := by decide +kernel

theorem t34_3_0 : tchk F.r F.a F.b O34 I41 3 0 = true := by decide +kernel

theorem t34_3_7 : tchk F.r F.a F.b O34 I41 3 7 = true := by decide +kernel

theorem t34_4_0 : tchk F.r F.a F.b O34 I43 4 0 = true := by decide +kernel

theorem t34_4_15 : tchk F.r F.a F.b O34 I43 4 15 = true := by decide +kernel

theorem t34_5_0 : tchk F.r F.a F.b O34 I45 5 0 = true := by decide +kernel

theorem t34_5_31 : tchk F.r F.a F.b O34 I45 5 31 = true := by decide +kernel

theorem t34_6_0 : tchk F.r F.a F.b O34 I47 6 0 = true := by decide +kernel

theorem t34_6_63 : tchk F.r F.a F.b O34 I47 6 63 = true := by decide +kernel

theorem t34_7_0 : tchk F.r F.a F.b O34 I49 7 0 = true := by decide +kernel

theorem t34_7_127 : tchk F.r F.a F.b O34 I49 7 127 = true := by decide +kernel

theorem t34_8_0 : tchk F.r F.a F.b O34 I51 8 0 = true := by decide +kernel

theorem t34_8_255 : tchk F.r F.a F.b O34 I51 8 255 = true := by decide +kernel

theorem t34_9_0 : tchk F.r F.a F.b O34 I53 9 0 = true := by decide +kernel

theorem t34_9_511 : tchk F.r F.a F.b O34 I53 9 511 = true := by decide +kernel

theorem t34_10_0 : tchk F.r F.a F.b O34 I1 10 0 = true := by decide +kernel

theorem t34_10_1023 : tchk F.r F.a F.b O34 I1 10 1023 = true := by decide +kernel

theorem t34_11_0 : tchk F.r F.a F.b O34 I3 11 0 = true := by decide +kernel

theorem t34_11_2047 : tchk F.r F.a F.b O34 I3 11 2047 = true := by decide +kernel

theorem t34_12_0 : tchk F.r F.a F.b O34 I5 12 0 = true := by decide +kernel

theorem t34_12_4095 : tchk F.r F.a F.b O34 I5 12 4095 = true := by decide +kernel

theorem ph34 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 34 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 0) % F.per) = U35 := by rw [show (34 + F.L 0) % F.per = 35 from rfl]; exact e35
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e34) hq t34_0_0)
      (Fam.trans_of_tchk (e34) hq t34_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 1) % F.per) = U37 := by rw [show (34 + F.L 1) % F.per = 37 from rfl]; exact e37
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e34) hq t34_1_0)
      (Fam.trans_of_tchk (e34) hq t34_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 2) % F.per) = U39 := by rw [show (34 + F.L 2) % F.per = 39 from rfl]; exact e39
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e34) hq t34_2_0)
      (Fam.trans_of_tchk (e34) hq t34_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 3) % F.per) = U41 := by rw [show (34 + F.L 3) % F.per = 41 from rfl]; exact e41
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu41) t34_3_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu41) t34_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 4) % F.per) = U43 := by rw [show (34 + F.L 4) % F.per = 43 from rfl]; exact e43
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu43) t34_4_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu43) t34_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 5) % F.per) = U45 := by rw [show (34 + F.L 5) % F.per = 45 from rfl]; exact e45
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu45) t34_5_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu45) t34_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 6) % F.per) = U47 := by rw [show (34 + F.L 6) % F.per = 47 from rfl]; exact e47
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu47) t34_6_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu47) t34_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 7) % F.per) = U49 := by rw [show (34 + F.L 7) % F.per = 49 from rfl]; exact e49
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu49) t34_7_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu49) t34_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 8) % F.per) = U51 := by rw [show (34 + F.L 8) % F.per = 51 from rfl]; exact e51
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu51) t34_8_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu51) t34_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 9) % F.per) = U53 := by rw [show (34 + F.L 9) % F.per = 53 from rfl]; exact e53
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu53) t34_9_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu53) t34_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 10) % F.per) = U1 := by rw [show (34 + F.L 10) % F.per = 1 from rfl]; exact e1
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu1) t34_10_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu1) t34_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 11) % F.per) = U3 := by rw [show (34 + F.L 11) % F.per = 3 from rfl]; exact e3
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu3) t34_11_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu3) t34_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((34 + F.L 12) % F.per) = U5 := by rw [show (34 + F.L 12) % F.per = 5 from rfl]; exact e5
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu5) t34_12_0)
      (Fam.trans_coarse (by decide) (e34) hq (ichk_sound uo34) (ichk_sound iu5) t34_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 34) _ _ _ _ _ _ _; rw [e34]; exact ichk_sound bo34) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

theorem t35_0_0 : tchk F.r F.a F.b U35 U36 0 0 = true := by decide +kernel

theorem t35_1_0 : tchk F.r F.a F.b U35 U38 1 0 = true := by decide +kernel

theorem t35_1_1 : tchk F.r F.a F.b U35 U38 1 1 = true := by decide +kernel

theorem t35_2_0 : tchk F.r F.a F.b U35 U40 2 0 = true := by decide +kernel

theorem t35_2_3 : tchk F.r F.a F.b U35 U40 2 3 = true := by decide +kernel

theorem t35_3_0 : tchk F.r F.a F.b O35 I42 3 0 = true := by decide +kernel

theorem t35_3_7 : tchk F.r F.a F.b O35 I42 3 7 = true := by decide +kernel

theorem t35_4_0 : tchk F.r F.a F.b O35 I44 4 0 = true := by decide +kernel

theorem t35_4_15 : tchk F.r F.a F.b O35 I44 4 15 = true := by decide +kernel

theorem t35_5_0 : tchk F.r F.a F.b O35 I46 5 0 = true := by decide +kernel

theorem t35_5_31 : tchk F.r F.a F.b O35 I46 5 31 = true := by decide +kernel

theorem t35_6_0 : tchk F.r F.a F.b O35 I48 6 0 = true := by decide +kernel

theorem t35_6_63 : tchk F.r F.a F.b O35 I48 6 63 = true := by decide +kernel

theorem t35_7_0 : tchk F.r F.a F.b O35 I50 7 0 = true := by decide +kernel

theorem t35_7_127 : tchk F.r F.a F.b O35 I50 7 127 = true := by decide +kernel

theorem t35_8_0 : tchk F.r F.a F.b O35 I52 8 0 = true := by decide +kernel

theorem t35_8_255 : tchk F.r F.a F.b O35 I52 8 255 = true := by decide +kernel

theorem t35_9_0 : tchk F.r F.a F.b O35 I0 9 0 = true := by decide +kernel

theorem t35_9_511 : tchk F.r F.a F.b O35 I0 9 511 = true := by decide +kernel

theorem t35_10_0 : tchk F.r F.a F.b O35 I2 10 0 = true := by decide +kernel

theorem t35_10_1023 : tchk F.r F.a F.b O35 I2 10 1023 = true := by decide +kernel

theorem t35_11_0 : tchk F.r F.a F.b O35 I4 11 0 = true := by decide +kernel

theorem t35_11_2047 : tchk F.r F.a F.b O35 I4 11 2047 = true := by decide +kernel

theorem t35_12_0 : tchk F.r F.a F.b O35 I6 12 0 = true := by decide +kernel

theorem t35_12_4095 : tchk F.r F.a F.b O35 I6 12 4095 = true := by decide +kernel

theorem ph35 (j : Nat) (c : Int) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) : F.TransOK 35 j c := by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ 13 ≤ j) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · have hC : (2 : Int) ^ F.m 0 = 1 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 0) % F.per) = U36 := by rw [show (35 + F.L 0) % F.per = 36 from rfl]; exact e36
    exact Fam.trans_affine (C := 0) (Fam.trans_of_tchk (e35) hq t35_0_0)
      (Fam.trans_of_tchk (e35) hq t35_0_0) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 1 = 2 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 1) % F.per) = U38 := by rw [show (35 + F.L 1) % F.per = 38 from rfl]; exact e38
    exact Fam.trans_affine (C := 1) (Fam.trans_of_tchk (e35) hq t35_1_0)
      (Fam.trans_of_tchk (e35) hq t35_1_1) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 2 = 4 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 2) % F.per) = U40 := by rw [show (35 + F.L 2) % F.per = 40 from rfl]; exact e40
    exact Fam.trans_affine (C := 3) (Fam.trans_of_tchk (e35) hq t35_2_0)
      (Fam.trans_of_tchk (e35) hq t35_2_3) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 3 = 8 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 3) % F.per) = U42 := by rw [show (35 + F.L 3) % F.per = 42 from rfl]; exact e42
    exact Fam.trans_affine (C := 7)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu42) t35_3_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu42) t35_3_7) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 4 = 16 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 4) % F.per) = U44 := by rw [show (35 + F.L 4) % F.per = 44 from rfl]; exact e44
    exact Fam.trans_affine (C := 15)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu44) t35_4_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu44) t35_4_15) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 5 = 32 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 5) % F.per) = U46 := by rw [show (35 + F.L 5) % F.per = 46 from rfl]; exact e46
    exact Fam.trans_affine (C := 31)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu46) t35_5_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu46) t35_5_31) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 6 = 64 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 6) % F.per) = U48 := by rw [show (35 + F.L 6) % F.per = 48 from rfl]; exact e48
    exact Fam.trans_affine (C := 63)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu48) t35_6_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu48) t35_6_63) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 7 = 128 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 7) % F.per) = U50 := by rw [show (35 + F.L 7) % F.per = 50 from rfl]; exact e50
    exact Fam.trans_affine (C := 127)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu50) t35_7_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu50) t35_7_127) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 8 = 256 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 8) % F.per) = U52 := by rw [show (35 + F.L 8) % F.per = 52 from rfl]; exact e52
    exact Fam.trans_affine (C := 255)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu52) t35_8_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu52) t35_8_255) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 9 = 512 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 9) % F.per) = U0 := by rw [show (35 + F.L 9) % F.per = 0 from rfl]; exact e0
    exact Fam.trans_affine (C := 511)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu0) t35_9_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu0) t35_9_511) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 10 = 1024 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 10) % F.per) = U2 := by rw [show (35 + F.L 10) % F.per = 2 from rfl]; exact e2
    exact Fam.trans_affine (C := 1023)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu2) t35_10_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu2) t35_10_1023) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 11 = 2048 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 11) % F.per) = U4 := by rw [show (35 + F.L 11) % F.per = 4 from rfl]; exact e4
    exact Fam.trans_affine (C := 2047)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu4) t35_11_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu4) t35_11_2047) hc0 (by omega)
  · have hC : (2 : Int) ^ F.m 12 = 4096 := by decide +kernel
    rw [hC] at hc1
    have hq : F.E ((35 + F.L 12) % F.per) = U6 := by rw [show (35 + F.L 12) % F.per = 6 from rfl]; exact e6
    exact Fam.trans_affine (C := 4095)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu6) t35_12_0)
      (Fam.trans_coarse (by decide) (e35) hq (ichk_sound uo35) (ichk_sound iu6) t35_12_4095) hc0 (by omega)
  · exact Fam.trans_tail tail hj (by show Incl (E 35) _ _ _ _ _ _ _; rw [e35]; exact ichk_sound bo35) (inner_all _ (Nat.mod_lt _ (by decide))) hc0 hc1

end Converge.Hd
