import Sha256.CoreD64Consts

namespace CoreSha

open Sha256 (St)

theorem d64_w16 (x1 x0 : UInt32) :
    Sha256.sigma1 0x00000000 + 0x00000000 + Sha256.sigma0 x1 + x0 = x0 + (sigma0 x1) := by
  d64_close

theorem d64_w17 (x2 x1 : UInt32) :
    Sha256.sigma1 0x00000100 + 0x00000000 + Sha256.sigma0 x2 + x1 = x1 + (0xa00000 + sigma0 x2) := by
  d64_close

theorem d64_w18 (w16 x3 x2 : UInt32) :
    Sha256.sigma1 w16 + 0x00000000 + Sha256.sigma0 x3 + x2 = x2 + (sigma1 w16 + sigma0 x3) := by
  d64_close

theorem d64_w19 (w17 x4 x3 : UInt32) :
    Sha256.sigma1 w17 + 0x00000000 + Sha256.sigma0 x4 + x3 = x3 + (sigma1 w17 + sigma0 x4) := by
  d64_close

theorem d64_w20 (w18 x5 x4 : UInt32) :
    Sha256.sigma1 w18 + 0x00000000 + Sha256.sigma0 x5 + x4 = x4 + (sigma1 w18 + sigma0 x5) := by
  d64_close

theorem d64_w21 (w19 x6 x5 : UInt32) :
    Sha256.sigma1 w19 + 0x00000000 + Sha256.sigma0 x6 + x5 = x5 + (sigma1 w19 + sigma0 x6) := by
  d64_close

theorem d64_w22 (w20 x7 x6 : UInt32) :
    Sha256.sigma1 w20 + 0x00000100 + Sha256.sigma0 x7 + x6 = x6 + (sigma1 w20 + 0x100 + sigma0 x7) := by
  d64_close

theorem d64_w23 (w21 w16 x7 : UInt32) :
    Sha256.sigma1 w21 + w16 + Sha256.sigma0 0x80000000 + x7 = x7 + (sigma1 w21 + w16 + 0x11002000) := by
  d64_close

theorem d64_w24 (w22 w17 : UInt32) :
    Sha256.sigma1 w22 + w17 + Sha256.sigma0 0x00000000 + 0x80000000 = 0x80000000 + sigma1 w22 + w17 := by
  d64_close

theorem d64_w25 (w23 w18 : UInt32) :
    Sha256.sigma1 w23 + w18 + Sha256.sigma0 0x00000000 + 0x00000000 = sigma1 w23 + w18 := by
  d64_close

theorem d64_w26 (w24 w19 : UInt32) :
    Sha256.sigma1 w24 + w19 + Sha256.sigma0 0x00000000 + 0x00000000 = sigma1 w24 + w19 := by
  d64_close

theorem d64_w27 (w25 w20 : UInt32) :
    Sha256.sigma1 w25 + w20 + Sha256.sigma0 0x00000000 + 0x00000000 = sigma1 w25 + w20 := by
  d64_close

theorem d64_w28 (w26 w21 : UInt32) :
    Sha256.sigma1 w26 + w21 + Sha256.sigma0 0x00000000 + 0x00000000 = sigma1 w26 + w21 := by
  d64_close

theorem d64_w29 (w27 w22 : UInt32) :
    Sha256.sigma1 w27 + w22 + Sha256.sigma0 0x00000000 + 0x00000000 = sigma1 w27 + w22 := by
  d64_close

theorem d64_w30 (w28 w23 : UInt32) :
    Sha256.sigma1 w28 + w23 + Sha256.sigma0 0x00000100 + 0x00000000 = sigma1 w28 + w23 + 0x400022 := by
  d64_close

theorem d64_w31 (w29 w24 w16 : UInt32) :
    Sha256.sigma1 w29 + w24 + Sha256.sigma0 w16 + 0x00000100 = 0x100 + sigma1 w29 + w24 + sigma0 w16 := by
  d64_close

theorem td64_t3_eq (x : St) : td64_t3 x = Sha256.digest (Sha256.compress Sha256.IV (blk3 x)) := by
  have hp : 64 ≤ (blk3 x).length := by rw [blk3_length x]; exact Nat.le_refl _
  have e : Sha256.compress Sha256.IV (blk3 x) = Sha256.compress Sha256.IV ((blk3 x).take 64) := by
    rw [List.take_of_length_le (by rw [blk3_length x]; exact Nat.le_refl _)]
  rw [e]
  unfold td64_t3
  extract_lets X0 X1 X2 X3 X4 X5 X6 X7 va vb vc vd ve vf vg vh R0 D0 H0 R1 D1 H1 R2 D2 H2 R3 D3 H3 R4 D4 H4 R5 D5 H5 R6 D6 H6 R7 D7 H7 R8 D8 H8 R9 D9 H9 R10 D10 H10 R11 D11 H11 R12 D12 H12 R13 D13 H13 R14 D14 H14 R15 D15 H15 W16 R16 D16 H16 W17 R17 D17 H17 W18 R18 D18 H18 W19 R19 D19 H19 W20 R20 D20 H20 W21 R21 D21 H21 W22 R22 D22 H22 W23 R23 D23 H23 W24 R24 D24 H24 W25 R25 D25 H25 W26 R26 D26 H26 W27 R27 D27 H27 W28 R28 D28 H28 W29 R29 D29 H29 W30 R30 D30 H30 W31 R31 D31 H31 W32 R32 D32 H32 W33 R33 D33 H33 W34 R34 D34 H34 W35 R35 D35 H35 W36 R36 D36 H36 W37 R37 D37 H37 W38 R38 D38 H38 W39 R39 D39 H39 W40 R40 D40 H40 W41 R41 D41 H41 W42 R42 D42 H42 W43 R43 D43 H43 W44 R44 D44 H44 W45 R45 D45 H45 W46 R46 D46 H46 W47 R47 D47 H47 W48 R48 D48 H48 W49 R49 D49 H49 W50 R50 D50 H50 W51 R51 D51 H51 W52 R52 D52 H52 W53 R53 D53 H53 W54 R54 D54 H54 W55 R55 D55 H55 W56 R56 D56 H56 W57 R57 D57 H57 W58 R58 D58 H58 W59 R59 D59 H59 W60 R60 D60 H60 W61 R61 D61 H61 R62 D62 H62 R63 D63 H63
  have w0 : (Sha256.S (blk3 x)).getD 0 0 = X0 := by rw [Sha256.S_lo _ hp 0 (by decide)]; exact be32_out32 _
  have w1 : (Sha256.S (blk3 x)).getD 1 0 = X1 := by rw [Sha256.S_lo _ hp 1 (by decide)]; exact be32_out32 _
  have w2 : (Sha256.S (blk3 x)).getD 2 0 = X2 := by rw [Sha256.S_lo _ hp 2 (by decide)]; exact be32_out32 _
  have w3 : (Sha256.S (blk3 x)).getD 3 0 = X3 := by rw [Sha256.S_lo _ hp 3 (by decide)]; exact be32_out32 _
  have w4 : (Sha256.S (blk3 x)).getD 4 0 = X4 := by rw [Sha256.S_lo _ hp 4 (by decide)]; exact be32_out32 _
  have w5 : (Sha256.S (blk3 x)).getD 5 0 = X5 := by rw [Sha256.S_lo _ hp 5 (by decide)]; exact be32_out32 _
  have w6 : (Sha256.S (blk3 x)).getD 6 0 = X6 := by rw [Sha256.S_lo _ hp 6 (by decide)]; exact be32_out32 _
  have w7 : (Sha256.S (blk3 x)).getD 7 0 = X7 := by rw [Sha256.S_lo _ hp 7 (by decide)]; exact be32_out32 _
  have w8 : (Sha256.S (blk3 x)).getD 8 0 = 0x80000000 := by
    rw [Sha256.S_lo _ hp 8 (by decide), blk3_hi x (4 * 8) (by decide), blk3_hi x (4 * 8 + 1) (by decide), blk3_hi x (4 * 8 + 2) (by decide), blk3_hi x (4 * 8 + 3) (by decide)]; decide
  have k8 : Sha256.K.getD 8 0 + (Sha256.S (blk3 x)).getD 8 0 = 0x5807aa98 := by rw [w8]; decide
  have w9 : (Sha256.S (blk3 x)).getD 9 0 = 0x00000000 := by
    rw [Sha256.S_lo _ hp 9 (by decide), blk3_hi x (4 * 9) (by decide), blk3_hi x (4 * 9 + 1) (by decide), blk3_hi x (4 * 9 + 2) (by decide), blk3_hi x (4 * 9 + 3) (by decide)]; decide
  have k9 : Sha256.K.getD 9 0 + (Sha256.S (blk3 x)).getD 9 0 = 0x12835b01 := by rw [w9]; decide
  have w10 : (Sha256.S (blk3 x)).getD 10 0 = 0x00000000 := by
    rw [Sha256.S_lo _ hp 10 (by decide), blk3_hi x (4 * 10) (by decide), blk3_hi x (4 * 10 + 1) (by decide), blk3_hi x (4 * 10 + 2) (by decide), blk3_hi x (4 * 10 + 3) (by decide)]; decide
  have k10 : Sha256.K.getD 10 0 + (Sha256.S (blk3 x)).getD 10 0 = 0x243185be := by rw [w10]; decide
  have w11 : (Sha256.S (blk3 x)).getD 11 0 = 0x00000000 := by
    rw [Sha256.S_lo _ hp 11 (by decide), blk3_hi x (4 * 11) (by decide), blk3_hi x (4 * 11 + 1) (by decide), blk3_hi x (4 * 11 + 2) (by decide), blk3_hi x (4 * 11 + 3) (by decide)]; decide
  have k11 : Sha256.K.getD 11 0 + (Sha256.S (blk3 x)).getD 11 0 = 0x550c7dc3 := by rw [w11]; decide
  have w12 : (Sha256.S (blk3 x)).getD 12 0 = 0x00000000 := by
    rw [Sha256.S_lo _ hp 12 (by decide), blk3_hi x (4 * 12) (by decide), blk3_hi x (4 * 12 + 1) (by decide), blk3_hi x (4 * 12 + 2) (by decide), blk3_hi x (4 * 12 + 3) (by decide)]; decide
  have k12 : Sha256.K.getD 12 0 + (Sha256.S (blk3 x)).getD 12 0 = 0x72be5d74 := by rw [w12]; decide
  have w13 : (Sha256.S (blk3 x)).getD 13 0 = 0x00000000 := by
    rw [Sha256.S_lo _ hp 13 (by decide), blk3_hi x (4 * 13) (by decide), blk3_hi x (4 * 13 + 1) (by decide), blk3_hi x (4 * 13 + 2) (by decide), blk3_hi x (4 * 13 + 3) (by decide)]; decide
  have k13 : Sha256.K.getD 13 0 + (Sha256.S (blk3 x)).getD 13 0 = 0x80deb1fe := by rw [w13]; decide
  have w14 : (Sha256.S (blk3 x)).getD 14 0 = 0x00000000 := by
    rw [Sha256.S_lo _ hp 14 (by decide), blk3_hi x (4 * 14) (by decide), blk3_hi x (4 * 14 + 1) (by decide), blk3_hi x (4 * 14 + 2) (by decide), blk3_hi x (4 * 14 + 3) (by decide)]; decide
  have k14 : Sha256.K.getD 14 0 + (Sha256.S (blk3 x)).getD 14 0 = 0x9bdc06a7 := by rw [w14]; decide
  have w15 : (Sha256.S (blk3 x)).getD 15 0 = 0x00000100 := by
    rw [Sha256.S_lo _ hp 15 (by decide), blk3_hi x (4 * 15) (by decide), blk3_hi x (4 * 15 + 1) (by decide), blk3_hi x (4 * 15 + 2) (by decide), blk3_hi x (4 * 15 + 3) (by decide)]; decide
  have k15 : Sha256.K.getD 15 0 + (Sha256.S (blk3 x)).getD 15 0 = 0xc19bf274 := by rw [w15]; decide
  have w16 : (Sha256.S (blk3 x)).getD 16 0 = W16 := by
    rw [show (Sha256.S (blk3 x)).getD 16 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 14 0) + (Sha256.S (blk3 x)).getD 9 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 1 0) + (Sha256.S (blk3 x)).getD 0 0 from Sha256.S_rec (blk3 x) hp 0 (by decide), w14, w9, w1, w0]
    exact d64_w16 _ _
  have w17 : (Sha256.S (blk3 x)).getD 17 0 = W17 := by
    rw [show (Sha256.S (blk3 x)).getD 17 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 15 0) + (Sha256.S (blk3 x)).getD 10 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 2 0) + (Sha256.S (blk3 x)).getD 1 0 from Sha256.S_rec (blk3 x) hp 1 (by decide), w15, w10, w2, w1]
    exact d64_w17 _ _
  have w18 : (Sha256.S (blk3 x)).getD 18 0 = W18 := by
    rw [show (Sha256.S (blk3 x)).getD 18 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 16 0) + (Sha256.S (blk3 x)).getD 11 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 3 0) + (Sha256.S (blk3 x)).getD 2 0 from Sha256.S_rec (blk3 x) hp 2 (by decide), w16, w11, w3, w2]
    exact d64_w18 _ _ _
  have w19 : (Sha256.S (blk3 x)).getD 19 0 = W19 := by
    rw [show (Sha256.S (blk3 x)).getD 19 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 17 0) + (Sha256.S (blk3 x)).getD 12 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 4 0) + (Sha256.S (blk3 x)).getD 3 0 from Sha256.S_rec (blk3 x) hp 3 (by decide), w17, w12, w4, w3]
    exact d64_w19 _ _ _
  have w20 : (Sha256.S (blk3 x)).getD 20 0 = W20 := by
    rw [show (Sha256.S (blk3 x)).getD 20 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 18 0) + (Sha256.S (blk3 x)).getD 13 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 5 0) + (Sha256.S (blk3 x)).getD 4 0 from Sha256.S_rec (blk3 x) hp 4 (by decide), w18, w13, w5, w4]
    exact d64_w20 _ _ _
  have w21 : (Sha256.S (blk3 x)).getD 21 0 = W21 := by
    rw [show (Sha256.S (blk3 x)).getD 21 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 19 0) + (Sha256.S (blk3 x)).getD 14 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 6 0) + (Sha256.S (blk3 x)).getD 5 0 from Sha256.S_rec (blk3 x) hp 5 (by decide), w19, w14, w6, w5]
    exact d64_w21 _ _ _
  have w22 : (Sha256.S (blk3 x)).getD 22 0 = W22 := by
    rw [show (Sha256.S (blk3 x)).getD 22 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 20 0) + (Sha256.S (blk3 x)).getD 15 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 7 0) + (Sha256.S (blk3 x)).getD 6 0 from Sha256.S_rec (blk3 x) hp 6 (by decide), w20, w15, w7, w6]
    exact d64_w22 _ _ _
  have w23 : (Sha256.S (blk3 x)).getD 23 0 = W23 := by
    rw [show (Sha256.S (blk3 x)).getD 23 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 21 0) + (Sha256.S (blk3 x)).getD 16 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 8 0) + (Sha256.S (blk3 x)).getD 7 0 from Sha256.S_rec (blk3 x) hp 7 (by decide), w21, w16, w8, w7]
    exact d64_w23 _ _ _
  have w24 : (Sha256.S (blk3 x)).getD 24 0 = W24 := by
    rw [show (Sha256.S (blk3 x)).getD 24 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 22 0) + (Sha256.S (blk3 x)).getD 17 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 9 0) + (Sha256.S (blk3 x)).getD 8 0 from Sha256.S_rec (blk3 x) hp 8 (by decide), w22, w17, w9, w8]
    exact d64_w24 _ _
  have w25 : (Sha256.S (blk3 x)).getD 25 0 = W25 := by
    rw [show (Sha256.S (blk3 x)).getD 25 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 23 0) + (Sha256.S (blk3 x)).getD 18 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 10 0) + (Sha256.S (blk3 x)).getD 9 0 from Sha256.S_rec (blk3 x) hp 9 (by decide), w23, w18, w10, w9]
    exact d64_w25 _ _
  have w26 : (Sha256.S (blk3 x)).getD 26 0 = W26 := by
    rw [show (Sha256.S (blk3 x)).getD 26 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 24 0) + (Sha256.S (blk3 x)).getD 19 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 11 0) + (Sha256.S (blk3 x)).getD 10 0 from Sha256.S_rec (blk3 x) hp 10 (by decide), w24, w19, w11, w10]
    exact d64_w26 _ _
  have w27 : (Sha256.S (blk3 x)).getD 27 0 = W27 := by
    rw [show (Sha256.S (blk3 x)).getD 27 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 25 0) + (Sha256.S (blk3 x)).getD 20 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 12 0) + (Sha256.S (blk3 x)).getD 11 0 from Sha256.S_rec (blk3 x) hp 11 (by decide), w25, w20, w12, w11]
    exact d64_w27 _ _
  have w28 : (Sha256.S (blk3 x)).getD 28 0 = W28 := by
    rw [show (Sha256.S (blk3 x)).getD 28 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 26 0) + (Sha256.S (blk3 x)).getD 21 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 13 0) + (Sha256.S (blk3 x)).getD 12 0 from Sha256.S_rec (blk3 x) hp 12 (by decide), w26, w21, w13, w12]
    exact d64_w28 _ _
  have w29 : (Sha256.S (blk3 x)).getD 29 0 = W29 := by
    rw [show (Sha256.S (blk3 x)).getD 29 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 27 0) + (Sha256.S (blk3 x)).getD 22 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 14 0) + (Sha256.S (blk3 x)).getD 13 0 from Sha256.S_rec (blk3 x) hp 13 (by decide), w27, w22, w14, w13]
    exact d64_w29 _ _
  have w30 : (Sha256.S (blk3 x)).getD 30 0 = W30 := by
    rw [show (Sha256.S (blk3 x)).getD 30 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 28 0) + (Sha256.S (blk3 x)).getD 23 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 15 0) + (Sha256.S (blk3 x)).getD 14 0 from Sha256.S_rec (blk3 x) hp 14 (by decide), w28, w23, w15, w14]
    exact d64_w30 _ _
  have w31 : (Sha256.S (blk3 x)).getD 31 0 = W31 := by
    rw [show (Sha256.S (blk3 x)).getD 31 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 29 0) + (Sha256.S (blk3 x)).getD 24 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 16 0) + (Sha256.S (blk3 x)).getD 15 0 from Sha256.S_rec (blk3 x) hp 15 (by decide), w29, w24, w16, w15]
    exact d64_w31 _ _ _
  have w32 : (Sha256.S (blk3 x)).getD 32 0 = W32 := by
    rw [show (Sha256.S (blk3 x)).getD 32 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 30 0) + (Sha256.S (blk3 x)).getD 25 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 17 0) + (Sha256.S (blk3 x)).getD 16 0 from Sha256.S_rec (blk3 x) hp 16 (by decide), w30, w25, w17, w16]; exact sched_c _ _ _ _
  have w33 : (Sha256.S (blk3 x)).getD 33 0 = W33 := by
    rw [show (Sha256.S (blk3 x)).getD 33 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 31 0) + (Sha256.S (blk3 x)).getD 26 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 18 0) + (Sha256.S (blk3 x)).getD 17 0 from Sha256.S_rec (blk3 x) hp 17 (by decide), w31, w26, w18, w17]; exact sched_c _ _ _ _
  have w34 : (Sha256.S (blk3 x)).getD 34 0 = W34 := by
    rw [show (Sha256.S (blk3 x)).getD 34 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 32 0) + (Sha256.S (blk3 x)).getD 27 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 19 0) + (Sha256.S (blk3 x)).getD 18 0 from Sha256.S_rec (blk3 x) hp 18 (by decide), w32, w27, w19, w18]; exact sched_c _ _ _ _
  have w35 : (Sha256.S (blk3 x)).getD 35 0 = W35 := by
    rw [show (Sha256.S (blk3 x)).getD 35 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 33 0) + (Sha256.S (blk3 x)).getD 28 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 20 0) + (Sha256.S (blk3 x)).getD 19 0 from Sha256.S_rec (blk3 x) hp 19 (by decide), w33, w28, w20, w19]; exact sched_c _ _ _ _
  have w36 : (Sha256.S (blk3 x)).getD 36 0 = W36 := by
    rw [show (Sha256.S (blk3 x)).getD 36 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 34 0) + (Sha256.S (blk3 x)).getD 29 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 21 0) + (Sha256.S (blk3 x)).getD 20 0 from Sha256.S_rec (blk3 x) hp 20 (by decide), w34, w29, w21, w20]; exact sched_c _ _ _ _
  have w37 : (Sha256.S (blk3 x)).getD 37 0 = W37 := by
    rw [show (Sha256.S (blk3 x)).getD 37 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 35 0) + (Sha256.S (blk3 x)).getD 30 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 22 0) + (Sha256.S (blk3 x)).getD 21 0 from Sha256.S_rec (blk3 x) hp 21 (by decide), w35, w30, w22, w21]; exact sched_c _ _ _ _
  have w38 : (Sha256.S (blk3 x)).getD 38 0 = W38 := by
    rw [show (Sha256.S (blk3 x)).getD 38 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 36 0) + (Sha256.S (blk3 x)).getD 31 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 23 0) + (Sha256.S (blk3 x)).getD 22 0 from Sha256.S_rec (blk3 x) hp 22 (by decide), w36, w31, w23, w22]; exact sched_c _ _ _ _
  have w39 : (Sha256.S (blk3 x)).getD 39 0 = W39 := by
    rw [show (Sha256.S (blk3 x)).getD 39 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 37 0) + (Sha256.S (blk3 x)).getD 32 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 24 0) + (Sha256.S (blk3 x)).getD 23 0 from Sha256.S_rec (blk3 x) hp 23 (by decide), w37, w32, w24, w23]; exact sched_c _ _ _ _
  have w40 : (Sha256.S (blk3 x)).getD 40 0 = W40 := by
    rw [show (Sha256.S (blk3 x)).getD 40 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 38 0) + (Sha256.S (blk3 x)).getD 33 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 25 0) + (Sha256.S (blk3 x)).getD 24 0 from Sha256.S_rec (blk3 x) hp 24 (by decide), w38, w33, w25, w24]; exact sched_c _ _ _ _
  have w41 : (Sha256.S (blk3 x)).getD 41 0 = W41 := by
    rw [show (Sha256.S (blk3 x)).getD 41 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 39 0) + (Sha256.S (blk3 x)).getD 34 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 26 0) + (Sha256.S (blk3 x)).getD 25 0 from Sha256.S_rec (blk3 x) hp 25 (by decide), w39, w34, w26, w25]; exact sched_c _ _ _ _
  have w42 : (Sha256.S (blk3 x)).getD 42 0 = W42 := by
    rw [show (Sha256.S (blk3 x)).getD 42 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 40 0) + (Sha256.S (blk3 x)).getD 35 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 27 0) + (Sha256.S (blk3 x)).getD 26 0 from Sha256.S_rec (blk3 x) hp 26 (by decide), w40, w35, w27, w26]; exact sched_c _ _ _ _
  have w43 : (Sha256.S (blk3 x)).getD 43 0 = W43 := by
    rw [show (Sha256.S (blk3 x)).getD 43 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 41 0) + (Sha256.S (blk3 x)).getD 36 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 28 0) + (Sha256.S (blk3 x)).getD 27 0 from Sha256.S_rec (blk3 x) hp 27 (by decide), w41, w36, w28, w27]; exact sched_c _ _ _ _
  have w44 : (Sha256.S (blk3 x)).getD 44 0 = W44 := by
    rw [show (Sha256.S (blk3 x)).getD 44 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 42 0) + (Sha256.S (blk3 x)).getD 37 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 29 0) + (Sha256.S (blk3 x)).getD 28 0 from Sha256.S_rec (blk3 x) hp 28 (by decide), w42, w37, w29, w28]; exact sched_c _ _ _ _
  have w45 : (Sha256.S (blk3 x)).getD 45 0 = W45 := by
    rw [show (Sha256.S (blk3 x)).getD 45 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 43 0) + (Sha256.S (blk3 x)).getD 38 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 30 0) + (Sha256.S (blk3 x)).getD 29 0 from Sha256.S_rec (blk3 x) hp 29 (by decide), w43, w38, w30, w29]; exact sched_c _ _ _ _
  have w46 : (Sha256.S (blk3 x)).getD 46 0 = W46 := by
    rw [show (Sha256.S (blk3 x)).getD 46 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 44 0) + (Sha256.S (blk3 x)).getD 39 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 31 0) + (Sha256.S (blk3 x)).getD 30 0 from Sha256.S_rec (blk3 x) hp 30 (by decide), w44, w39, w31, w30]; exact sched_c _ _ _ _
  have w47 : (Sha256.S (blk3 x)).getD 47 0 = W47 := by
    rw [show (Sha256.S (blk3 x)).getD 47 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 45 0) + (Sha256.S (blk3 x)).getD 40 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 32 0) + (Sha256.S (blk3 x)).getD 31 0 from Sha256.S_rec (blk3 x) hp 31 (by decide), w45, w40, w32, w31]; exact sched_c _ _ _ _
  have w48 : (Sha256.S (blk3 x)).getD 48 0 = W48 := by
    rw [show (Sha256.S (blk3 x)).getD 48 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 46 0) + (Sha256.S (blk3 x)).getD 41 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 33 0) + (Sha256.S (blk3 x)).getD 32 0 from Sha256.S_rec (blk3 x) hp 32 (by decide), w46, w41, w33, w32]; exact sched_c _ _ _ _
  have w49 : (Sha256.S (blk3 x)).getD 49 0 = W49 := by
    rw [show (Sha256.S (blk3 x)).getD 49 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 47 0) + (Sha256.S (blk3 x)).getD 42 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 34 0) + (Sha256.S (blk3 x)).getD 33 0 from Sha256.S_rec (blk3 x) hp 33 (by decide), w47, w42, w34, w33]; exact sched_c _ _ _ _
  have w50 : (Sha256.S (blk3 x)).getD 50 0 = W50 := by
    rw [show (Sha256.S (blk3 x)).getD 50 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 48 0) + (Sha256.S (blk3 x)).getD 43 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 35 0) + (Sha256.S (blk3 x)).getD 34 0 from Sha256.S_rec (blk3 x) hp 34 (by decide), w48, w43, w35, w34]; exact sched_c _ _ _ _
  have w51 : (Sha256.S (blk3 x)).getD 51 0 = W51 := by
    rw [show (Sha256.S (blk3 x)).getD 51 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 49 0) + (Sha256.S (blk3 x)).getD 44 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 36 0) + (Sha256.S (blk3 x)).getD 35 0 from Sha256.S_rec (blk3 x) hp 35 (by decide), w49, w44, w36, w35]; exact sched_c _ _ _ _
  have w52 : (Sha256.S (blk3 x)).getD 52 0 = W52 := by
    rw [show (Sha256.S (blk3 x)).getD 52 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 50 0) + (Sha256.S (blk3 x)).getD 45 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 37 0) + (Sha256.S (blk3 x)).getD 36 0 from Sha256.S_rec (blk3 x) hp 36 (by decide), w50, w45, w37, w36]; exact sched_c _ _ _ _
  have w53 : (Sha256.S (blk3 x)).getD 53 0 = W53 := by
    rw [show (Sha256.S (blk3 x)).getD 53 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 51 0) + (Sha256.S (blk3 x)).getD 46 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 38 0) + (Sha256.S (blk3 x)).getD 37 0 from Sha256.S_rec (blk3 x) hp 37 (by decide), w51, w46, w38, w37]; exact sched_c _ _ _ _
  have w54 : (Sha256.S (blk3 x)).getD 54 0 = W54 := by
    rw [show (Sha256.S (blk3 x)).getD 54 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 52 0) + (Sha256.S (blk3 x)).getD 47 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 39 0) + (Sha256.S (blk3 x)).getD 38 0 from Sha256.S_rec (blk3 x) hp 38 (by decide), w52, w47, w39, w38]; exact sched_c _ _ _ _
  have w55 : (Sha256.S (blk3 x)).getD 55 0 = W55 := by
    rw [show (Sha256.S (blk3 x)).getD 55 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 53 0) + (Sha256.S (blk3 x)).getD 48 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 40 0) + (Sha256.S (blk3 x)).getD 39 0 from Sha256.S_rec (blk3 x) hp 39 (by decide), w53, w48, w40, w39]; exact sched_c _ _ _ _
  have w56 : (Sha256.S (blk3 x)).getD 56 0 = W56 := by
    rw [show (Sha256.S (blk3 x)).getD 56 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 54 0) + (Sha256.S (blk3 x)).getD 49 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 41 0) + (Sha256.S (blk3 x)).getD 40 0 from Sha256.S_rec (blk3 x) hp 40 (by decide), w54, w49, w41, w40]; exact sched_c _ _ _ _
  have w57 : (Sha256.S (blk3 x)).getD 57 0 = W57 := by
    rw [show (Sha256.S (blk3 x)).getD 57 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 55 0) + (Sha256.S (blk3 x)).getD 50 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 42 0) + (Sha256.S (blk3 x)).getD 41 0 from Sha256.S_rec (blk3 x) hp 41 (by decide), w55, w50, w42, w41]; exact sched_c _ _ _ _
  have w58 : (Sha256.S (blk3 x)).getD 58 0 = W58 := by
    rw [show (Sha256.S (blk3 x)).getD 58 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 56 0) + (Sha256.S (blk3 x)).getD 51 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 43 0) + (Sha256.S (blk3 x)).getD 42 0 from Sha256.S_rec (blk3 x) hp 42 (by decide), w56, w51, w43, w42]; exact sched_c _ _ _ _
  have w59 : (Sha256.S (blk3 x)).getD 59 0 = W59 := by
    rw [show (Sha256.S (blk3 x)).getD 59 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 57 0) + (Sha256.S (blk3 x)).getD 52 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 44 0) + (Sha256.S (blk3 x)).getD 43 0 from Sha256.S_rec (blk3 x) hp 43 (by decide), w57, w52, w44, w43]; exact sched_c _ _ _ _
  have w60 : (Sha256.S (blk3 x)).getD 60 0 = W60 := by
    rw [show (Sha256.S (blk3 x)).getD 60 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 58 0) + (Sha256.S (blk3 x)).getD 53 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 45 0) + (Sha256.S (blk3 x)).getD 44 0 from Sha256.S_rec (blk3 x) hp 44 (by decide), w58, w53, w45, w44]; exact sched_c _ _ _ _
  have w61 : (Sha256.S (blk3 x)).getD 61 0 = W61 := by
    rw [show (Sha256.S (blk3 x)).getD 61 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 59 0) + (Sha256.S (blk3 x)).getD 54 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 46 0) + (Sha256.S (blk3 x)).getD 45 0 from Sha256.S_rec (blk3 x) hp 45 (by decide), w59, w54, w46, w45]; exact sched_c _ _ _ _
  have w62 : (Sha256.S (blk3 x)).getD 62 0 = W46 + sigma1 W60 + W55 + sigma0 W47 := by
    rw [show (Sha256.S (blk3 x)).getD 62 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 60 0) + (Sha256.S (blk3 x)).getD 55 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 47 0) + (Sha256.S (blk3 x)).getD 46 0 from Sha256.S_rec (blk3 x) hp 46 (by decide), w60, w55, w47, w46]; exact sched_c2 _ _ _ _
  have w63 : (Sha256.S (blk3 x)).getD 63 0 = W47 + sigma1 W61 + W56 + sigma0 W48 := by
    rw [show (Sha256.S (blk3 x)).getD 63 0 = Sha256.sigma1 ((Sha256.S (blk3 x)).getD 61 0) + (Sha256.S (blk3 x)).getD 56 0 + Sha256.sigma0 ((Sha256.S (blk3 x)).getD 48 0) + (Sha256.S (blk3 x)).getD 47 0 from Sha256.S_rec (blk3 x) hp 47 (by decide), w61, w56, w48, w47]; exact sched_c2 _ _ _ _
  have s0 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 0) = ⟨va, vb, vc, vd, ve, vf, vg, vh⟩ := rfl
  have s1 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 1) = ⟨H0, va, vb, vc, D0, ve, vf, vg⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 0 (by rw [Sha256.P_length _ hp]; decide), s0, Sha256.P_getD _ hp 0 (by decide), w0, shaRound_eq] <;> rfl
  have s2 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 2) = ⟨H1, H0, va, vb, D1, D0, ve, vf⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 1 (by rw [Sha256.P_length _ hp]; decide), s1, Sha256.P_getD _ hp 1 (by decide), w1, shaRound_eq] <;> rfl
  have s3 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 3) = ⟨H2, H1, H0, va, D2, D1, D0, ve⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 2 (by rw [Sha256.P_length _ hp]; decide), s2, Sha256.P_getD _ hp 2 (by decide), w2, shaRound_eq] <;> rfl
  have s4 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 4) = ⟨H3, H2, H1, H0, D3, D2, D1, D0⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 3 (by rw [Sha256.P_length _ hp]; decide), s3, Sha256.P_getD _ hp 3 (by decide), w3, shaRound_eq] <;> rfl
  have s5 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 5) = ⟨H4, H3, H2, H1, D4, D3, D2, D1⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 4 (by rw [Sha256.P_length _ hp]; decide), s4, Sha256.P_getD _ hp 4 (by decide), w4, shaRound_eq] <;> rfl
  have s6 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 6) = ⟨H5, H4, H3, H2, D5, D4, D3, D2⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 5 (by rw [Sha256.P_length _ hp]; decide), s5, Sha256.P_getD _ hp 5 (by decide), w5, shaRound_eq] <;> rfl
  have s7 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 7) = ⟨H6, H5, H4, H3, D6, D5, D4, D3⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 6 (by rw [Sha256.P_length _ hp]; decide), s6, Sha256.P_getD _ hp 6 (by decide), w6, shaRound_eq] <;> rfl
  have s8 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 8) = ⟨H7, H6, H5, H4, D7, D6, D5, D4⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 7 (by rw [Sha256.P_length _ hp]; decide), s7, Sha256.P_getD _ hp 7 (by decide), w7, shaRound_eq] <;> rfl
  have s9 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 9) = ⟨H8, H7, H6, H5, D8, D7, D6, D5⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 8 (by rw [Sha256.P_length _ hp]; decide), s8, Sha256.P_getD _ hp 8 (by decide), shaRound_eq, k8] <;> rfl
  have s10 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 10) = ⟨H9, H8, H7, H6, D9, D8, D7, D6⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 9 (by rw [Sha256.P_length _ hp]; decide), s9, Sha256.P_getD _ hp 9 (by decide), shaRound_eq, k9] <;> rfl
  have s11 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 11) = ⟨H10, H9, H8, H7, D10, D9, D8, D7⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 10 (by rw [Sha256.P_length _ hp]; decide), s10, Sha256.P_getD _ hp 10 (by decide), shaRound_eq, k10] <;> rfl
  have s12 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 12) = ⟨H11, H10, H9, H8, D11, D10, D9, D8⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 11 (by rw [Sha256.P_length _ hp]; decide), s11, Sha256.P_getD _ hp 11 (by decide), shaRound_eq, k11] <;> rfl
  have s13 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 13) = ⟨H12, H11, H10, H9, D12, D11, D10, D9⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 12 (by rw [Sha256.P_length _ hp]; decide), s12, Sha256.P_getD _ hp 12 (by decide), shaRound_eq, k12] <;> rfl
  have s14 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 14) = ⟨H13, H12, H11, H10, D13, D12, D11, D10⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 13 (by rw [Sha256.P_length _ hp]; decide), s13, Sha256.P_getD _ hp 13 (by decide), shaRound_eq, k13] <;> rfl
  have s15 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 15) = ⟨H14, H13, H12, H11, D14, D13, D12, D11⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 14 (by rw [Sha256.P_length _ hp]; decide), s14, Sha256.P_getD _ hp 14 (by decide), shaRound_eq, k14] <;> rfl
  have s16 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 16) = ⟨H15, H14, H13, H12, D15, D14, D13, D12⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 15 (by rw [Sha256.P_length _ hp]; decide), s15, Sha256.P_getD _ hp 15 (by decide), shaRound_eq, k15] <;> rfl
  have s17 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 17) = ⟨H16, H15, H14, H13, D16, D15, D14, D13⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 16 (by rw [Sha256.P_length _ hp]; decide), s16, Sha256.P_getD _ hp 16 (by decide), w16, shaRound_eq] <;> rfl
  have s18 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 18) = ⟨H17, H16, H15, H14, D17, D16, D15, D14⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 17 (by rw [Sha256.P_length _ hp]; decide), s17, Sha256.P_getD _ hp 17 (by decide), w17, shaRound_eq] <;> rfl
  have s19 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 19) = ⟨H18, H17, H16, H15, D18, D17, D16, D15⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 18 (by rw [Sha256.P_length _ hp]; decide), s18, Sha256.P_getD _ hp 18 (by decide), w18, shaRound_eq] <;> rfl
  have s20 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 20) = ⟨H19, H18, H17, H16, D19, D18, D17, D16⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 19 (by rw [Sha256.P_length _ hp]; decide), s19, Sha256.P_getD _ hp 19 (by decide), w19, shaRound_eq] <;> rfl
  have s21 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 21) = ⟨H20, H19, H18, H17, D20, D19, D18, D17⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 20 (by rw [Sha256.P_length _ hp]; decide), s20, Sha256.P_getD _ hp 20 (by decide), w20, shaRound_eq] <;> rfl
  have s22 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 22) = ⟨H21, H20, H19, H18, D21, D20, D19, D18⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 21 (by rw [Sha256.P_length _ hp]; decide), s21, Sha256.P_getD _ hp 21 (by decide), w21, shaRound_eq] <;> rfl
  have s23 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 23) = ⟨H22, H21, H20, H19, D22, D21, D20, D19⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 22 (by rw [Sha256.P_length _ hp]; decide), s22, Sha256.P_getD _ hp 22 (by decide), w22, shaRound_eq] <;> rfl
  have s24 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 24) = ⟨H23, H22, H21, H20, D23, D22, D21, D20⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 23 (by rw [Sha256.P_length _ hp]; decide), s23, Sha256.P_getD _ hp 23 (by decide), w23, shaRound_eq] <;> rfl
  have s25 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 25) = ⟨H24, H23, H22, H21, D24, D23, D22, D21⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 24 (by rw [Sha256.P_length _ hp]; decide), s24, Sha256.P_getD _ hp 24 (by decide), w24, shaRound_eq] <;> rfl
  have s26 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 26) = ⟨H25, H24, H23, H22, D25, D24, D23, D22⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 25 (by rw [Sha256.P_length _ hp]; decide), s25, Sha256.P_getD _ hp 25 (by decide), w25, shaRound_eq] <;> rfl
  have s27 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 27) = ⟨H26, H25, H24, H23, D26, D25, D24, D23⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 26 (by rw [Sha256.P_length _ hp]; decide), s26, Sha256.P_getD _ hp 26 (by decide), w26, shaRound_eq] <;> rfl
  have s28 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 28) = ⟨H27, H26, H25, H24, D27, D26, D25, D24⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 27 (by rw [Sha256.P_length _ hp]; decide), s27, Sha256.P_getD _ hp 27 (by decide), w27, shaRound_eq] <;> rfl
  have s29 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 29) = ⟨H28, H27, H26, H25, D28, D27, D26, D25⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 28 (by rw [Sha256.P_length _ hp]; decide), s28, Sha256.P_getD _ hp 28 (by decide), w28, shaRound_eq] <;> rfl
  have s30 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 30) = ⟨H29, H28, H27, H26, D29, D28, D27, D26⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 29 (by rw [Sha256.P_length _ hp]; decide), s29, Sha256.P_getD _ hp 29 (by decide), w29, shaRound_eq] <;> rfl
  have s31 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 31) = ⟨H30, H29, H28, H27, D30, D29, D28, D27⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 30 (by rw [Sha256.P_length _ hp]; decide), s30, Sha256.P_getD _ hp 30 (by decide), w30, shaRound_eq] <;> rfl
  have s32 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 32) = ⟨H31, H30, H29, H28, D31, D30, D29, D28⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 31 (by rw [Sha256.P_length _ hp]; decide), s31, Sha256.P_getD _ hp 31 (by decide), w31, shaRound_eq] <;> rfl
  have s33 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 33) = ⟨H32, H31, H30, H29, D32, D31, D30, D29⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 32 (by rw [Sha256.P_length _ hp]; decide), s32, Sha256.P_getD _ hp 32 (by decide), w32, shaRound_eq] <;> rfl
  have s34 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 34) = ⟨H33, H32, H31, H30, D33, D32, D31, D30⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 33 (by rw [Sha256.P_length _ hp]; decide), s33, Sha256.P_getD _ hp 33 (by decide), w33, shaRound_eq] <;> rfl
  have s35 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 35) = ⟨H34, H33, H32, H31, D34, D33, D32, D31⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 34 (by rw [Sha256.P_length _ hp]; decide), s34, Sha256.P_getD _ hp 34 (by decide), w34, shaRound_eq] <;> rfl
  have s36 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 36) = ⟨H35, H34, H33, H32, D35, D34, D33, D32⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 35 (by rw [Sha256.P_length _ hp]; decide), s35, Sha256.P_getD _ hp 35 (by decide), w35, shaRound_eq] <;> rfl
  have s37 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 37) = ⟨H36, H35, H34, H33, D36, D35, D34, D33⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 36 (by rw [Sha256.P_length _ hp]; decide), s36, Sha256.P_getD _ hp 36 (by decide), w36, shaRound_eq] <;> rfl
  have s38 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 38) = ⟨H37, H36, H35, H34, D37, D36, D35, D34⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 37 (by rw [Sha256.P_length _ hp]; decide), s37, Sha256.P_getD _ hp 37 (by decide), w37, shaRound_eq] <;> rfl
  have s39 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 39) = ⟨H38, H37, H36, H35, D38, D37, D36, D35⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 38 (by rw [Sha256.P_length _ hp]; decide), s38, Sha256.P_getD _ hp 38 (by decide), w38, shaRound_eq] <;> rfl
  have s40 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 40) = ⟨H39, H38, H37, H36, D39, D38, D37, D36⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 39 (by rw [Sha256.P_length _ hp]; decide), s39, Sha256.P_getD _ hp 39 (by decide), w39, shaRound_eq] <;> rfl
  have s41 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 41) = ⟨H40, H39, H38, H37, D40, D39, D38, D37⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 40 (by rw [Sha256.P_length _ hp]; decide), s40, Sha256.P_getD _ hp 40 (by decide), w40, shaRound_eq] <;> rfl
  have s42 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 42) = ⟨H41, H40, H39, H38, D41, D40, D39, D38⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 41 (by rw [Sha256.P_length _ hp]; decide), s41, Sha256.P_getD _ hp 41 (by decide), w41, shaRound_eq] <;> rfl
  have s43 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 43) = ⟨H42, H41, H40, H39, D42, D41, D40, D39⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 42 (by rw [Sha256.P_length _ hp]; decide), s42, Sha256.P_getD _ hp 42 (by decide), w42, shaRound_eq] <;> rfl
  have s44 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 44) = ⟨H43, H42, H41, H40, D43, D42, D41, D40⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 43 (by rw [Sha256.P_length _ hp]; decide), s43, Sha256.P_getD _ hp 43 (by decide), w43, shaRound_eq] <;> rfl
  have s45 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 45) = ⟨H44, H43, H42, H41, D44, D43, D42, D41⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 44 (by rw [Sha256.P_length _ hp]; decide), s44, Sha256.P_getD _ hp 44 (by decide), w44, shaRound_eq] <;> rfl
  have s46 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 46) = ⟨H45, H44, H43, H42, D45, D44, D43, D42⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 45 (by rw [Sha256.P_length _ hp]; decide), s45, Sha256.P_getD _ hp 45 (by decide), w45, shaRound_eq] <;> rfl
  have s47 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 47) = ⟨H46, H45, H44, H43, D46, D45, D44, D43⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 46 (by rw [Sha256.P_length _ hp]; decide), s46, Sha256.P_getD _ hp 46 (by decide), w46, shaRound_eq] <;> rfl
  have s48 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 48) = ⟨H47, H46, H45, H44, D47, D46, D45, D44⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 47 (by rw [Sha256.P_length _ hp]; decide), s47, Sha256.P_getD _ hp 47 (by decide), w47, shaRound_eq] <;> rfl
  have s49 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 49) = ⟨H48, H47, H46, H45, D48, D47, D46, D45⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 48 (by rw [Sha256.P_length _ hp]; decide), s48, Sha256.P_getD _ hp 48 (by decide), w48, shaRound_eq] <;> rfl
  have s50 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 50) = ⟨H49, H48, H47, H46, D49, D48, D47, D46⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 49 (by rw [Sha256.P_length _ hp]; decide), s49, Sha256.P_getD _ hp 49 (by decide), w49, shaRound_eq] <;> rfl
  have s51 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 51) = ⟨H50, H49, H48, H47, D50, D49, D48, D47⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 50 (by rw [Sha256.P_length _ hp]; decide), s50, Sha256.P_getD _ hp 50 (by decide), w50, shaRound_eq] <;> rfl
  have s52 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 52) = ⟨H51, H50, H49, H48, D51, D50, D49, D48⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 51 (by rw [Sha256.P_length _ hp]; decide), s51, Sha256.P_getD _ hp 51 (by decide), w51, shaRound_eq] <;> rfl
  have s53 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 53) = ⟨H52, H51, H50, H49, D52, D51, D50, D49⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 52 (by rw [Sha256.P_length _ hp]; decide), s52, Sha256.P_getD _ hp 52 (by decide), w52, shaRound_eq] <;> rfl
  have s54 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 54) = ⟨H53, H52, H51, H50, D53, D52, D51, D50⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 53 (by rw [Sha256.P_length _ hp]; decide), s53, Sha256.P_getD _ hp 53 (by decide), w53, shaRound_eq] <;> rfl
  have s55 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 55) = ⟨H54, H53, H52, H51, D54, D53, D52, D51⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 54 (by rw [Sha256.P_length _ hp]; decide), s54, Sha256.P_getD _ hp 54 (by decide), w54, shaRound_eq] <;> rfl
  have s56 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 56) = ⟨H55, H54, H53, H52, D55, D54, D53, D52⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 55 (by rw [Sha256.P_length _ hp]; decide), s55, Sha256.P_getD _ hp 55 (by decide), w55, shaRound_eq] <;> rfl
  have s57 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 57) = ⟨H56, H55, H54, H53, D56, D55, D54, D53⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 56 (by rw [Sha256.P_length _ hp]; decide), s56, Sha256.P_getD _ hp 56 (by decide), w56, shaRound_eq] <;> rfl
  have s58 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 58) = ⟨H57, H56, H55, H54, D57, D56, D55, D54⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 57 (by rw [Sha256.P_length _ hp]; decide), s57, Sha256.P_getD _ hp 57 (by decide), w57, shaRound_eq] <;> rfl
  have s59 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 59) = ⟨H58, H57, H56, H55, D58, D57, D56, D55⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 58 (by rw [Sha256.P_length _ hp]; decide), s58, Sha256.P_getD _ hp 58 (by decide), w58, shaRound_eq] <;> rfl
  have s60 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 60) = ⟨H59, H58, H57, H56, D59, D58, D57, D56⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 59 (by rw [Sha256.P_length _ hp]; decide), s59, Sha256.P_getD _ hp 59 (by decide), w59, shaRound_eq] <;> rfl
  have s61 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 61) = ⟨H60, H59, H58, H57, D60, D59, D58, D57⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 60 (by rw [Sha256.P_length _ hp]; decide), s60, Sha256.P_getD _ hp 60 (by decide), w60, shaRound_eq] <;> rfl
  have s62 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 62) = ⟨H61, H60, H59, H58, D61, D60, D59, D58⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 61 (by rw [Sha256.P_length _ hp]; decide), s61, Sha256.P_getD _ hp 61 (by decide), w61, shaRound_eq] <;> rfl
  have s63 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 63) = ⟨H62, H61, H60, H59, D62, D61, D60, D59⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 62 (by rw [Sha256.P_length _ hp]; decide), s62, Sha256.P_getD _ hp 62 (by decide), w62, shaRound_eq] <;> rfl
  have s64 : List.foldl Sha256.shaRound Sha256.IV ((Sha256.P (blk3 x)).take 64) = ⟨H63, H62, H61, H60, D63, D62, D61, D60⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 63 (by rw [Sha256.P_length _ hp]; decide), s63, Sha256.P_getD _ hp 63 (by decide), w63, shaRound_eq] <;> rfl
  rw [List.take_of_length_le (by rw [Sha256.P_length _ hp]; exact Nat.le_refl _)] at s64
  rw [Sha256.compress_P, s64]
  rfl

end CoreSha
