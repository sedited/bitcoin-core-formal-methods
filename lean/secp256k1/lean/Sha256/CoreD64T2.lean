import Sha256.CoreD64Consts

namespace CoreSha

open Sha256 (St)

theorem td64_t2_eq (t : St) : td64_t2 t = Sha256.compress t (Sha256.padTail 64) := by
  have hp : 64 ≤ (Sha256.padTail 64).length := by decide
  have e : Sha256.compress t (Sha256.padTail 64) = Sha256.compress t ((Sha256.padTail 64).take 64) := by
    rw [List.take_of_length_le (by decide)]
  rw [e]
  unfold td64_t2
  extract_lets va vb vc vd ve vf vg vh R0 D0 H0 R1 D1 H1 R2 D2 H2 R3 D3 H3 R4 D4 H4 R5 D5 H5 R6 D6 H6 R7 D7 H7 R8 D8 H8 R9 D9 H9 R10 D10 H10 R11 D11 H11 R12 D12 H12 R13 D13 H13 R14 D14 H14 R15 D15 H15 R16 D16 H16 R17 D17 H17 R18 D18 H18 R19 D19 H19 R20 D20 H20 R21 D21 H21 R22 D22 H22 R23 D23 H23 R24 D24 H24 R25 D25 H25 R26 D26 H26 R27 D27 H27 R28 D28 H28 R29 D29 H29 R30 D30 H30 R31 D31 H31 R32 D32 H32 R33 D33 H33 R34 D34 H34 R35 D35 H35 R36 D36 H36 R37 D37 H37 R38 D38 H38 R39 D39 H39 R40 D40 H40 R41 D41 H41 R42 D42 H42 R43 D43 H43 R44 D44 H44 R45 D45 H45 R46 D46 H46 R47 D47 H47 R48 D48 H48 R49 D49 H49 R50 D50 H50 R51 D51 H51 R52 D52 H52 R53 D53 H53 R54 D54 H54 R55 D55 H55 R56 D56 H56 R57 D57 H57 R58 D58 H58 R59 D59 H59 R60 D60 H60 R61 D61 H61 R62 D62 H62 R63 D63 H63
  have k0 : Sha256.K.getD 0 0 + (Sha256.S (Sha256.padTail 64)).getD 0 0 = 0xc28a2f98 := kw_get _ _ kw_pad64 0 (by decide)
  have k1 : Sha256.K.getD 1 0 + (Sha256.S (Sha256.padTail 64)).getD 1 0 = 0x71374491 := kw_get _ _ kw_pad64 1 (by decide)
  have k2 : Sha256.K.getD 2 0 + (Sha256.S (Sha256.padTail 64)).getD 2 0 = 0xb5c0fbcf := kw_get _ _ kw_pad64 2 (by decide)
  have k3 : Sha256.K.getD 3 0 + (Sha256.S (Sha256.padTail 64)).getD 3 0 = 0xe9b5dba5 := kw_get _ _ kw_pad64 3 (by decide)
  have k4 : Sha256.K.getD 4 0 + (Sha256.S (Sha256.padTail 64)).getD 4 0 = 0x3956c25b := kw_get _ _ kw_pad64 4 (by decide)
  have k5 : Sha256.K.getD 5 0 + (Sha256.S (Sha256.padTail 64)).getD 5 0 = 0x59f111f1 := kw_get _ _ kw_pad64 5 (by decide)
  have k6 : Sha256.K.getD 6 0 + (Sha256.S (Sha256.padTail 64)).getD 6 0 = 0x923f82a4 := kw_get _ _ kw_pad64 6 (by decide)
  have k7 : Sha256.K.getD 7 0 + (Sha256.S (Sha256.padTail 64)).getD 7 0 = 0xab1c5ed5 := kw_get _ _ kw_pad64 7 (by decide)
  have k8 : Sha256.K.getD 8 0 + (Sha256.S (Sha256.padTail 64)).getD 8 0 = 0xd807aa98 := kw_get _ _ kw_pad64 8 (by decide)
  have k9 : Sha256.K.getD 9 0 + (Sha256.S (Sha256.padTail 64)).getD 9 0 = 0x12835b01 := kw_get _ _ kw_pad64 9 (by decide)
  have k10 : Sha256.K.getD 10 0 + (Sha256.S (Sha256.padTail 64)).getD 10 0 = 0x243185be := kw_get _ _ kw_pad64 10 (by decide)
  have k11 : Sha256.K.getD 11 0 + (Sha256.S (Sha256.padTail 64)).getD 11 0 = 0x550c7dc3 := kw_get _ _ kw_pad64 11 (by decide)
  have k12 : Sha256.K.getD 12 0 + (Sha256.S (Sha256.padTail 64)).getD 12 0 = 0x72be5d74 := kw_get _ _ kw_pad64 12 (by decide)
  have k13 : Sha256.K.getD 13 0 + (Sha256.S (Sha256.padTail 64)).getD 13 0 = 0x80deb1fe := kw_get _ _ kw_pad64 13 (by decide)
  have k14 : Sha256.K.getD 14 0 + (Sha256.S (Sha256.padTail 64)).getD 14 0 = 0x9bdc06a7 := kw_get _ _ kw_pad64 14 (by decide)
  have k15 : Sha256.K.getD 15 0 + (Sha256.S (Sha256.padTail 64)).getD 15 0 = 0xc19bf374 := kw_get _ _ kw_pad64 15 (by decide)
  have k16 : Sha256.K.getD 16 0 + (Sha256.S (Sha256.padTail 64)).getD 16 0 = 0x649b69c1 := kw_get _ _ kw_pad64 16 (by decide)
  have k17 : Sha256.K.getD 17 0 + (Sha256.S (Sha256.padTail 64)).getD 17 0 = 0xf0fe4786 := kw_get _ _ kw_pad64 17 (by decide)
  have k18 : Sha256.K.getD 18 0 + (Sha256.S (Sha256.padTail 64)).getD 18 0 = 0x0fe1edc6 := kw_get _ _ kw_pad64 18 (by decide)
  have k19 : Sha256.K.getD 19 0 + (Sha256.S (Sha256.padTail 64)).getD 19 0 = 0x240cf254 := kw_get _ _ kw_pad64 19 (by decide)
  have k20 : Sha256.K.getD 20 0 + (Sha256.S (Sha256.padTail 64)).getD 20 0 = 0x4fe9346f := kw_get _ _ kw_pad64 20 (by decide)
  have k21 : Sha256.K.getD 21 0 + (Sha256.S (Sha256.padTail 64)).getD 21 0 = 0x6cc984be := kw_get _ _ kw_pad64 21 (by decide)
  have k22 : Sha256.K.getD 22 0 + (Sha256.S (Sha256.padTail 64)).getD 22 0 = 0x61b9411e := kw_get _ _ kw_pad64 22 (by decide)
  have k23 : Sha256.K.getD 23 0 + (Sha256.S (Sha256.padTail 64)).getD 23 0 = 0x16f988fa := kw_get _ _ kw_pad64 23 (by decide)
  have k24 : Sha256.K.getD 24 0 + (Sha256.S (Sha256.padTail 64)).getD 24 0 = 0xf2c65152 := kw_get _ _ kw_pad64 24 (by decide)
  have k25 : Sha256.K.getD 25 0 + (Sha256.S (Sha256.padTail 64)).getD 25 0 = 0xa88e5a6d := kw_get _ _ kw_pad64 25 (by decide)
  have k26 : Sha256.K.getD 26 0 + (Sha256.S (Sha256.padTail 64)).getD 26 0 = 0xb019fc65 := kw_get _ _ kw_pad64 26 (by decide)
  have k27 : Sha256.K.getD 27 0 + (Sha256.S (Sha256.padTail 64)).getD 27 0 = 0xb9d99ec7 := kw_get _ _ kw_pad64 27 (by decide)
  have k28 : Sha256.K.getD 28 0 + (Sha256.S (Sha256.padTail 64)).getD 28 0 = 0x9a1231c3 := kw_get _ _ kw_pad64 28 (by decide)
  have k29 : Sha256.K.getD 29 0 + (Sha256.S (Sha256.padTail 64)).getD 29 0 = 0xe70eeaa0 := kw_get _ _ kw_pad64 29 (by decide)
  have k30 : Sha256.K.getD 30 0 + (Sha256.S (Sha256.padTail 64)).getD 30 0 = 0xfdb1232b := kw_get _ _ kw_pad64 30 (by decide)
  have k31 : Sha256.K.getD 31 0 + (Sha256.S (Sha256.padTail 64)).getD 31 0 = 0xc7353eb0 := kw_get _ _ kw_pad64 31 (by decide)
  have k32 : Sha256.K.getD 32 0 + (Sha256.S (Sha256.padTail 64)).getD 32 0 = 0x3069bad5 := kw_get _ _ kw_pad64 32 (by decide)
  have k33 : Sha256.K.getD 33 0 + (Sha256.S (Sha256.padTail 64)).getD 33 0 = 0xcb976d5f := kw_get _ _ kw_pad64 33 (by decide)
  have k34 : Sha256.K.getD 34 0 + (Sha256.S (Sha256.padTail 64)).getD 34 0 = 0x5a0f118f := kw_get _ _ kw_pad64 34 (by decide)
  have k35 : Sha256.K.getD 35 0 + (Sha256.S (Sha256.padTail 64)).getD 35 0 = 0xdc1eeefd := kw_get _ _ kw_pad64 35 (by decide)
  have k36 : Sha256.K.getD 36 0 + (Sha256.S (Sha256.padTail 64)).getD 36 0 = 0x0a35b689 := kw_get _ _ kw_pad64 36 (by decide)
  have k37 : Sha256.K.getD 37 0 + (Sha256.S (Sha256.padTail 64)).getD 37 0 = 0xde0b7a04 := kw_get _ _ kw_pad64 37 (by decide)
  have k38 : Sha256.K.getD 38 0 + (Sha256.S (Sha256.padTail 64)).getD 38 0 = 0x58f4ca9d := kw_get _ _ kw_pad64 38 (by decide)
  have k39 : Sha256.K.getD 39 0 + (Sha256.S (Sha256.padTail 64)).getD 39 0 = 0xe15d5b16 := kw_get _ _ kw_pad64 39 (by decide)
  have k40 : Sha256.K.getD 40 0 + (Sha256.S (Sha256.padTail 64)).getD 40 0 = 0x007f3e86 := kw_get _ _ kw_pad64 40 (by decide)
  have k41 : Sha256.K.getD 41 0 + (Sha256.S (Sha256.padTail 64)).getD 41 0 = 0x37088980 := kw_get _ _ kw_pad64 41 (by decide)
  have k42 : Sha256.K.getD 42 0 + (Sha256.S (Sha256.padTail 64)).getD 42 0 = 0xa507ea32 := kw_get _ _ kw_pad64 42 (by decide)
  have k43 : Sha256.K.getD 43 0 + (Sha256.S (Sha256.padTail 64)).getD 43 0 = 0x6fab9537 := kw_get _ _ kw_pad64 43 (by decide)
  have k44 : Sha256.K.getD 44 0 + (Sha256.S (Sha256.padTail 64)).getD 44 0 = 0x17406110 := kw_get _ _ kw_pad64 44 (by decide)
  have k45 : Sha256.K.getD 45 0 + (Sha256.S (Sha256.padTail 64)).getD 45 0 = 0x0d8cd6f1 := kw_get _ _ kw_pad64 45 (by decide)
  have k46 : Sha256.K.getD 46 0 + (Sha256.S (Sha256.padTail 64)).getD 46 0 = 0xcdaa3b6d := kw_get _ _ kw_pad64 46 (by decide)
  have k47 : Sha256.K.getD 47 0 + (Sha256.S (Sha256.padTail 64)).getD 47 0 = 0xc0bbbe37 := kw_get _ _ kw_pad64 47 (by decide)
  have k48 : Sha256.K.getD 48 0 + (Sha256.S (Sha256.padTail 64)).getD 48 0 = 0x83613bda := kw_get _ _ kw_pad64 48 (by decide)
  have k49 : Sha256.K.getD 49 0 + (Sha256.S (Sha256.padTail 64)).getD 49 0 = 0xdb48a363 := kw_get _ _ kw_pad64 49 (by decide)
  have k50 : Sha256.K.getD 50 0 + (Sha256.S (Sha256.padTail 64)).getD 50 0 = 0x0b02e931 := kw_get _ _ kw_pad64 50 (by decide)
  have k51 : Sha256.K.getD 51 0 + (Sha256.S (Sha256.padTail 64)).getD 51 0 = 0x6fd15ca7 := kw_get _ _ kw_pad64 51 (by decide)
  have k52 : Sha256.K.getD 52 0 + (Sha256.S (Sha256.padTail 64)).getD 52 0 = 0x521afaca := kw_get _ _ kw_pad64 52 (by decide)
  have k53 : Sha256.K.getD 53 0 + (Sha256.S (Sha256.padTail 64)).getD 53 0 = 0x31338431 := kw_get _ _ kw_pad64 53 (by decide)
  have k54 : Sha256.K.getD 54 0 + (Sha256.S (Sha256.padTail 64)).getD 54 0 = 0x6ed41a95 := kw_get _ _ kw_pad64 54 (by decide)
  have k55 : Sha256.K.getD 55 0 + (Sha256.S (Sha256.padTail 64)).getD 55 0 = 0x6d437890 := kw_get _ _ kw_pad64 55 (by decide)
  have k56 : Sha256.K.getD 56 0 + (Sha256.S (Sha256.padTail 64)).getD 56 0 = 0xc39c91f2 := kw_get _ _ kw_pad64 56 (by decide)
  have k57 : Sha256.K.getD 57 0 + (Sha256.S (Sha256.padTail 64)).getD 57 0 = 0x9eccabbd := kw_get _ _ kw_pad64 57 (by decide)
  have k58 : Sha256.K.getD 58 0 + (Sha256.S (Sha256.padTail 64)).getD 58 0 = 0xb5c9a0e6 := kw_get _ _ kw_pad64 58 (by decide)
  have k59 : Sha256.K.getD 59 0 + (Sha256.S (Sha256.padTail 64)).getD 59 0 = 0x532fb63c := kw_get _ _ kw_pad64 59 (by decide)
  have k60 : Sha256.K.getD 60 0 + (Sha256.S (Sha256.padTail 64)).getD 60 0 = 0xd2c741c6 := kw_get _ _ kw_pad64 60 (by decide)
  have k61 : Sha256.K.getD 61 0 + (Sha256.S (Sha256.padTail 64)).getD 61 0 = 0x07237ea3 := kw_get _ _ kw_pad64 61 (by decide)
  have k62 : Sha256.K.getD 62 0 + (Sha256.S (Sha256.padTail 64)).getD 62 0 = 0xa4954b68 := kw_get _ _ kw_pad64 62 (by decide)
  have k63 : Sha256.K.getD 63 0 + (Sha256.S (Sha256.padTail 64)).getD 63 0 = 0x4c191d76 := kw_get _ _ kw_pad64 63 (by decide)
  have s0 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 0) = ⟨va, vb, vc, vd, ve, vf, vg, vh⟩ := rfl
  have s1 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 1) = ⟨H0, va, vb, vc, D0, ve, vf, vg⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 0 (by rw [Sha256.P_length _ hp]; decide), s0, Sha256.P_getD _ hp 0 (by decide), shaRound_eq, k0] <;> rfl
  have s2 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 2) = ⟨H1, H0, va, vb, D1, D0, ve, vf⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 1 (by rw [Sha256.P_length _ hp]; decide), s1, Sha256.P_getD _ hp 1 (by decide), shaRound_eq, k1] <;> rfl
  have s3 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 3) = ⟨H2, H1, H0, va, D2, D1, D0, ve⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 2 (by rw [Sha256.P_length _ hp]; decide), s2, Sha256.P_getD _ hp 2 (by decide), shaRound_eq, k2] <;> rfl
  have s4 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 4) = ⟨H3, H2, H1, H0, D3, D2, D1, D0⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 3 (by rw [Sha256.P_length _ hp]; decide), s3, Sha256.P_getD _ hp 3 (by decide), shaRound_eq, k3] <;> rfl
  have s5 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 5) = ⟨H4, H3, H2, H1, D4, D3, D2, D1⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 4 (by rw [Sha256.P_length _ hp]; decide), s4, Sha256.P_getD _ hp 4 (by decide), shaRound_eq, k4] <;> rfl
  have s6 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 6) = ⟨H5, H4, H3, H2, D5, D4, D3, D2⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 5 (by rw [Sha256.P_length _ hp]; decide), s5, Sha256.P_getD _ hp 5 (by decide), shaRound_eq, k5] <;> rfl
  have s7 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 7) = ⟨H6, H5, H4, H3, D6, D5, D4, D3⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 6 (by rw [Sha256.P_length _ hp]; decide), s6, Sha256.P_getD _ hp 6 (by decide), shaRound_eq, k6] <;> rfl
  have s8 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 8) = ⟨H7, H6, H5, H4, D7, D6, D5, D4⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 7 (by rw [Sha256.P_length _ hp]; decide), s7, Sha256.P_getD _ hp 7 (by decide), shaRound_eq, k7] <;> rfl
  have s9 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 9) = ⟨H8, H7, H6, H5, D8, D7, D6, D5⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 8 (by rw [Sha256.P_length _ hp]; decide), s8, Sha256.P_getD _ hp 8 (by decide), shaRound_eq, k8] <;> rfl
  have s10 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 10) = ⟨H9, H8, H7, H6, D9, D8, D7, D6⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 9 (by rw [Sha256.P_length _ hp]; decide), s9, Sha256.P_getD _ hp 9 (by decide), shaRound_eq, k9] <;> rfl
  have s11 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 11) = ⟨H10, H9, H8, H7, D10, D9, D8, D7⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 10 (by rw [Sha256.P_length _ hp]; decide), s10, Sha256.P_getD _ hp 10 (by decide), shaRound_eq, k10] <;> rfl
  have s12 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 12) = ⟨H11, H10, H9, H8, D11, D10, D9, D8⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 11 (by rw [Sha256.P_length _ hp]; decide), s11, Sha256.P_getD _ hp 11 (by decide), shaRound_eq, k11] <;> rfl
  have s13 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 13) = ⟨H12, H11, H10, H9, D12, D11, D10, D9⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 12 (by rw [Sha256.P_length _ hp]; decide), s12, Sha256.P_getD _ hp 12 (by decide), shaRound_eq, k12] <;> rfl
  have s14 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 14) = ⟨H13, H12, H11, H10, D13, D12, D11, D10⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 13 (by rw [Sha256.P_length _ hp]; decide), s13, Sha256.P_getD _ hp 13 (by decide), shaRound_eq, k13] <;> rfl
  have s15 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 15) = ⟨H14, H13, H12, H11, D14, D13, D12, D11⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 14 (by rw [Sha256.P_length _ hp]; decide), s14, Sha256.P_getD _ hp 14 (by decide), shaRound_eq, k14] <;> rfl
  have s16 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 16) = ⟨H15, H14, H13, H12, D15, D14, D13, D12⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 15 (by rw [Sha256.P_length _ hp]; decide), s15, Sha256.P_getD _ hp 15 (by decide), shaRound_eq, k15] <;> rfl
  have s17 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 17) = ⟨H16, H15, H14, H13, D16, D15, D14, D13⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 16 (by rw [Sha256.P_length _ hp]; decide), s16, Sha256.P_getD _ hp 16 (by decide), shaRound_eq, k16] <;> rfl
  have s18 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 18) = ⟨H17, H16, H15, H14, D17, D16, D15, D14⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 17 (by rw [Sha256.P_length _ hp]; decide), s17, Sha256.P_getD _ hp 17 (by decide), shaRound_eq, k17] <;> rfl
  have s19 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 19) = ⟨H18, H17, H16, H15, D18, D17, D16, D15⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 18 (by rw [Sha256.P_length _ hp]; decide), s18, Sha256.P_getD _ hp 18 (by decide), shaRound_eq, k18] <;> rfl
  have s20 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 20) = ⟨H19, H18, H17, H16, D19, D18, D17, D16⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 19 (by rw [Sha256.P_length _ hp]; decide), s19, Sha256.P_getD _ hp 19 (by decide), shaRound_eq, k19] <;> rfl
  have s21 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 21) = ⟨H20, H19, H18, H17, D20, D19, D18, D17⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 20 (by rw [Sha256.P_length _ hp]; decide), s20, Sha256.P_getD _ hp 20 (by decide), shaRound_eq, k20] <;> rfl
  have s22 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 22) = ⟨H21, H20, H19, H18, D21, D20, D19, D18⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 21 (by rw [Sha256.P_length _ hp]; decide), s21, Sha256.P_getD _ hp 21 (by decide), shaRound_eq, k21] <;> rfl
  have s23 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 23) = ⟨H22, H21, H20, H19, D22, D21, D20, D19⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 22 (by rw [Sha256.P_length _ hp]; decide), s22, Sha256.P_getD _ hp 22 (by decide), shaRound_eq, k22] <;> rfl
  have s24 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 24) = ⟨H23, H22, H21, H20, D23, D22, D21, D20⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 23 (by rw [Sha256.P_length _ hp]; decide), s23, Sha256.P_getD _ hp 23 (by decide), shaRound_eq, k23] <;> rfl
  have s25 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 25) = ⟨H24, H23, H22, H21, D24, D23, D22, D21⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 24 (by rw [Sha256.P_length _ hp]; decide), s24, Sha256.P_getD _ hp 24 (by decide), shaRound_eq, k24] <;> rfl
  have s26 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 26) = ⟨H25, H24, H23, H22, D25, D24, D23, D22⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 25 (by rw [Sha256.P_length _ hp]; decide), s25, Sha256.P_getD _ hp 25 (by decide), shaRound_eq, k25] <;> rfl
  have s27 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 27) = ⟨H26, H25, H24, H23, D26, D25, D24, D23⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 26 (by rw [Sha256.P_length _ hp]; decide), s26, Sha256.P_getD _ hp 26 (by decide), shaRound_eq, k26] <;> rfl
  have s28 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 28) = ⟨H27, H26, H25, H24, D27, D26, D25, D24⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 27 (by rw [Sha256.P_length _ hp]; decide), s27, Sha256.P_getD _ hp 27 (by decide), shaRound_eq, k27] <;> rfl
  have s29 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 29) = ⟨H28, H27, H26, H25, D28, D27, D26, D25⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 28 (by rw [Sha256.P_length _ hp]; decide), s28, Sha256.P_getD _ hp 28 (by decide), shaRound_eq, k28] <;> rfl
  have s30 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 30) = ⟨H29, H28, H27, H26, D29, D28, D27, D26⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 29 (by rw [Sha256.P_length _ hp]; decide), s29, Sha256.P_getD _ hp 29 (by decide), shaRound_eq, k29] <;> rfl
  have s31 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 31) = ⟨H30, H29, H28, H27, D30, D29, D28, D27⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 30 (by rw [Sha256.P_length _ hp]; decide), s30, Sha256.P_getD _ hp 30 (by decide), shaRound_eq, k30] <;> rfl
  have s32 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 32) = ⟨H31, H30, H29, H28, D31, D30, D29, D28⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 31 (by rw [Sha256.P_length _ hp]; decide), s31, Sha256.P_getD _ hp 31 (by decide), shaRound_eq, k31] <;> rfl
  have s33 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 33) = ⟨H32, H31, H30, H29, D32, D31, D30, D29⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 32 (by rw [Sha256.P_length _ hp]; decide), s32, Sha256.P_getD _ hp 32 (by decide), shaRound_eq, k32] <;> rfl
  have s34 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 34) = ⟨H33, H32, H31, H30, D33, D32, D31, D30⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 33 (by rw [Sha256.P_length _ hp]; decide), s33, Sha256.P_getD _ hp 33 (by decide), shaRound_eq, k33] <;> rfl
  have s35 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 35) = ⟨H34, H33, H32, H31, D34, D33, D32, D31⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 34 (by rw [Sha256.P_length _ hp]; decide), s34, Sha256.P_getD _ hp 34 (by decide), shaRound_eq, k34] <;> rfl
  have s36 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 36) = ⟨H35, H34, H33, H32, D35, D34, D33, D32⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 35 (by rw [Sha256.P_length _ hp]; decide), s35, Sha256.P_getD _ hp 35 (by decide), shaRound_eq, k35] <;> rfl
  have s37 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 37) = ⟨H36, H35, H34, H33, D36, D35, D34, D33⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 36 (by rw [Sha256.P_length _ hp]; decide), s36, Sha256.P_getD _ hp 36 (by decide), shaRound_eq, k36] <;> rfl
  have s38 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 38) = ⟨H37, H36, H35, H34, D37, D36, D35, D34⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 37 (by rw [Sha256.P_length _ hp]; decide), s37, Sha256.P_getD _ hp 37 (by decide), shaRound_eq, k37] <;> rfl
  have s39 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 39) = ⟨H38, H37, H36, H35, D38, D37, D36, D35⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 38 (by rw [Sha256.P_length _ hp]; decide), s38, Sha256.P_getD _ hp 38 (by decide), shaRound_eq, k38] <;> rfl
  have s40 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 40) = ⟨H39, H38, H37, H36, D39, D38, D37, D36⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 39 (by rw [Sha256.P_length _ hp]; decide), s39, Sha256.P_getD _ hp 39 (by decide), shaRound_eq, k39] <;> rfl
  have s41 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 41) = ⟨H40, H39, H38, H37, D40, D39, D38, D37⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 40 (by rw [Sha256.P_length _ hp]; decide), s40, Sha256.P_getD _ hp 40 (by decide), shaRound_eq, k40] <;> rfl
  have s42 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 42) = ⟨H41, H40, H39, H38, D41, D40, D39, D38⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 41 (by rw [Sha256.P_length _ hp]; decide), s41, Sha256.P_getD _ hp 41 (by decide), shaRound_eq, k41] <;> rfl
  have s43 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 43) = ⟨H42, H41, H40, H39, D42, D41, D40, D39⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 42 (by rw [Sha256.P_length _ hp]; decide), s42, Sha256.P_getD _ hp 42 (by decide), shaRound_eq, k42] <;> rfl
  have s44 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 44) = ⟨H43, H42, H41, H40, D43, D42, D41, D40⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 43 (by rw [Sha256.P_length _ hp]; decide), s43, Sha256.P_getD _ hp 43 (by decide), shaRound_eq, k43] <;> rfl
  have s45 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 45) = ⟨H44, H43, H42, H41, D44, D43, D42, D41⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 44 (by rw [Sha256.P_length _ hp]; decide), s44, Sha256.P_getD _ hp 44 (by decide), shaRound_eq, k44] <;> rfl
  have s46 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 46) = ⟨H45, H44, H43, H42, D45, D44, D43, D42⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 45 (by rw [Sha256.P_length _ hp]; decide), s45, Sha256.P_getD _ hp 45 (by decide), shaRound_eq, k45] <;> rfl
  have s47 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 47) = ⟨H46, H45, H44, H43, D46, D45, D44, D43⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 46 (by rw [Sha256.P_length _ hp]; decide), s46, Sha256.P_getD _ hp 46 (by decide), shaRound_eq, k46] <;> rfl
  have s48 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 48) = ⟨H47, H46, H45, H44, D47, D46, D45, D44⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 47 (by rw [Sha256.P_length _ hp]; decide), s47, Sha256.P_getD _ hp 47 (by decide), shaRound_eq, k47] <;> rfl
  have s49 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 49) = ⟨H48, H47, H46, H45, D48, D47, D46, D45⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 48 (by rw [Sha256.P_length _ hp]; decide), s48, Sha256.P_getD _ hp 48 (by decide), shaRound_eq, k48] <;> rfl
  have s50 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 50) = ⟨H49, H48, H47, H46, D49, D48, D47, D46⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 49 (by rw [Sha256.P_length _ hp]; decide), s49, Sha256.P_getD _ hp 49 (by decide), shaRound_eq, k49] <;> rfl
  have s51 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 51) = ⟨H50, H49, H48, H47, D50, D49, D48, D47⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 50 (by rw [Sha256.P_length _ hp]; decide), s50, Sha256.P_getD _ hp 50 (by decide), shaRound_eq, k50] <;> rfl
  have s52 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 52) = ⟨H51, H50, H49, H48, D51, D50, D49, D48⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 51 (by rw [Sha256.P_length _ hp]; decide), s51, Sha256.P_getD _ hp 51 (by decide), shaRound_eq, k51] <;> rfl
  have s53 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 53) = ⟨H52, H51, H50, H49, D52, D51, D50, D49⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 52 (by rw [Sha256.P_length _ hp]; decide), s52, Sha256.P_getD _ hp 52 (by decide), shaRound_eq, k52] <;> rfl
  have s54 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 54) = ⟨H53, H52, H51, H50, D53, D52, D51, D50⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 53 (by rw [Sha256.P_length _ hp]; decide), s53, Sha256.P_getD _ hp 53 (by decide), shaRound_eq, k53] <;> rfl
  have s55 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 55) = ⟨H54, H53, H52, H51, D54, D53, D52, D51⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 54 (by rw [Sha256.P_length _ hp]; decide), s54, Sha256.P_getD _ hp 54 (by decide), shaRound_eq, k54] <;> rfl
  have s56 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 56) = ⟨H55, H54, H53, H52, D55, D54, D53, D52⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 55 (by rw [Sha256.P_length _ hp]; decide), s55, Sha256.P_getD _ hp 55 (by decide), shaRound_eq, k55] <;> rfl
  have s57 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 57) = ⟨H56, H55, H54, H53, D56, D55, D54, D53⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 56 (by rw [Sha256.P_length _ hp]; decide), s56, Sha256.P_getD _ hp 56 (by decide), shaRound_eq, k56] <;> rfl
  have s58 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 58) = ⟨H57, H56, H55, H54, D57, D56, D55, D54⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 57 (by rw [Sha256.P_length _ hp]; decide), s57, Sha256.P_getD _ hp 57 (by decide), shaRound_eq, k57] <;> rfl
  have s59 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 59) = ⟨H58, H57, H56, H55, D58, D57, D56, D55⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 58 (by rw [Sha256.P_length _ hp]; decide), s58, Sha256.P_getD _ hp 58 (by decide), shaRound_eq, k58] <;> rfl
  have s60 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 60) = ⟨H59, H58, H57, H56, D59, D58, D57, D56⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 59 (by rw [Sha256.P_length _ hp]; decide), s59, Sha256.P_getD _ hp 59 (by decide), shaRound_eq, k59] <;> rfl
  have s61 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 61) = ⟨H60, H59, H58, H57, D60, D59, D58, D57⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 60 (by rw [Sha256.P_length _ hp]; decide), s60, Sha256.P_getD _ hp 60 (by decide), shaRound_eq, k60] <;> rfl
  have s62 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 62) = ⟨H61, H60, H59, H58, D61, D60, D59, D58⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 61 (by rw [Sha256.P_length _ hp]; decide), s61, Sha256.P_getD _ hp 61 (by decide), shaRound_eq, k61] <;> rfl
  have s63 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 63) = ⟨H62, H61, H60, H59, D62, D61, D60, D59⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 62 (by rw [Sha256.P_length _ hp]; decide), s62, Sha256.P_getD _ hp 62 (by decide), shaRound_eq, k62] <;> rfl
  have s64 : List.foldl Sha256.shaRound t ((Sha256.P (Sha256.padTail 64)).take 64) = ⟨H63, H62, H61, H60, D63, D62, D61, D60⟩ := by
    rw [Sha256.foldl_take_succ _ _ _ 63 (by rw [Sha256.P_length _ hp]; decide), s63, Sha256.P_getD _ hp 63 (by decide), shaRound_eq, k63] <;> rfl
  rw [List.take_of_length_le (by rw [Sha256.P_length _ hp]; exact Nat.le_refl _)] at s64
  rw [Sha256.compress_P, s64]
  unfold Sha256.fin
  rw [UInt32.add_comm t.a H63, UInt32.add_comm t.b H62, UInt32.add_comm t.c H61, UInt32.add_comm t.d H60,
    UInt32.add_comm t.e D63, UInt32.add_comm t.f D62, UInt32.add_comm t.g D61, UInt32.add_comm t.h D60]

end CoreSha
