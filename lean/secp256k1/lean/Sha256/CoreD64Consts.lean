import Sha256.CoreD64Impl
import Sha256.CoreTransformEq

namespace CoreSha

open Sha256 (St)

def kwList (p : List UInt8) : List UInt32 := (List.range 64).map fun i => Sha256.K.getD i 0 + (Sha256.S p).getD i 0

theorem kw_pad64 : kwList (Sha256.padTail 64) =
    [0xc28a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
     0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf374,
     0x649b69c1, 0xf0fe4786, 0x0fe1edc6, 0x240cf254, 0x4fe9346f, 0x6cc984be, 0x61b9411e, 0x16f988fa,
     0xf2c65152, 0xa88e5a6d, 0xb019fc65, 0xb9d99ec7, 0x9a1231c3, 0xe70eeaa0, 0xfdb1232b, 0xc7353eb0,
     0x3069bad5, 0xcb976d5f, 0x5a0f118f, 0xdc1eeefd, 0x0a35b689, 0xde0b7a04, 0x58f4ca9d, 0xe15d5b16,
     0x007f3e86, 0x37088980, 0xa507ea32, 0x6fab9537, 0x17406110, 0x0d8cd6f1, 0xcdaa3b6d, 0xc0bbbe37,
     0x83613bda, 0xdb48a363, 0x0b02e931, 0x6fd15ca7, 0x521afaca, 0x31338431, 0x6ed41a95, 0x6d437890,
     0xc39c91f2, 0x9eccabbd, 0xb5c9a0e6, 0x532fb63c, 0xd2c741c6, 0x07237ea3, 0xa4954b68, 0x4c191d76] := by
  decide

theorem kw_get (p : List UInt8) (L : List UInt32) (h : kwList p = L) (i : Nat) (hi : i < 64) :
    Sha256.K.getD i 0 + (Sha256.S p).getD i 0 = L.getD i 0 := by
  subst h
  unfold kwList
  conv => rhs; rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

def blk3 (x : St) : List UInt8 := Sha256.digest x ++ Sha256.padTail 32

theorem blk3_length (x : St) : (blk3 x).length = 64 := by
  simp [blk3, Sha256.digest, Sha256.out32, Sha256.padTail, Sha256.be64]

theorem blk3_hi (x : St) (j : Nat) (h : 32 ≤ j) :
    (blk3 x).getD j 0 = (Sha256.padTail 32).getD (j - 32) 0 := by
  have hl : (Sha256.digest x).length = 32 := by simp [Sha256.digest, Sha256.out32]
  rw [blk3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]

theorem u8mask (x : UInt32) : x.toUInt8.toUInt32 = x &&& 255 := by
  apply UInt32.toNat_inj.mp
  simp only [UInt8.toNat_toUInt32, UInt32.toNat_toUInt8, UInt32.toNat_and]
  rw [show (255 : UInt32).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem g255 (j : Nat) : (255#32).getLsbD j = decide (j < 8) := by
  rw [BitVec.getLsbD_ofNat, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : j < 8
  · simp [h, show j < 32 by omega]
  · simp [h]

theorem be32_out32 (v : UInt32) :
    Sha256.be32 (v >>> 24).toUInt8 (v >>> 16).toUInt8 (v >>> 8).toUInt8 v.toUInt8 = v := by
  simp only [Sha256.be32, u8mask]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  simp [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, g255]
  by_cases h24 : i < 24
  · by_cases h16 : i < 16
    · by_cases h8 : i < 8
      · simp [h8, h16, h24, hi]
      · simp [h8, h16, h24, hi, show 8 + (i - 8) = i by omega, show i - 8 < 8 by omega]
    · simp [h16, h24, hi, show 16 + (i - 16) = i by omega, show i - 16 < 8 by omega, show ¬ i < 8 by omega,
      show 8 + (i - 8) = i by omega, show ¬ i - 8 < 8 by omega]
  · simp [h24, hi, show 24 + (i - 24) = i by omega, show i - 24 < 8 by omega, show ¬ i < 8 by omega,
      show ¬ i < 16 by omega, show 8 + (i - 8) = i by omega, show ¬ i - 8 < 8 by omega,
      show 16 + (i - 16) = i by omega, show ¬ i - 16 < 8 by omega]

theorem sig1_0 : sigma1 0 = 0 := by decide
theorem sig0_0 : sigma0 0 = 0 := by decide
theorem sig1_100 : sigma1 0x100 = 0xa00000 := by decide
theorem sig0_100 : sigma0 0x100 = 0x400022 := by decide
theorem sig0_80 : sigma0 0x80000000 = 0x11002000 := by decide
theorem sig0_c (x : UInt32) : Sha256.sigma0 x = sigma0 x := by rw [sigma0_eq]
theorem sig1_c (x : UInt32) : Sha256.sigma1 x = sigma1 x := by rw [sigma1_eq]

theorem u32_add_left_comm (a b c : UInt32) : a + (b + c) = b + (a + c) := by
  rw [← UInt32.add_assoc, UInt32.add_comm a b, UInt32.add_assoc]

macro "d64_close" : tactic =>
  `(tactic| (simp only [sig1_0, sig0_0, sig1_100, sig0_100, sig0_80, sig0_c, sig1_c, UInt32.add_zero,
    UInt32.zero_add] <;> simp only [UInt32.add_comm, UInt32.add_assoc, u32_add_left_comm]))

end CoreSha
