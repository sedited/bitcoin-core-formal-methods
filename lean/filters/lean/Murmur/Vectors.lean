import Murmur.Spec
import Common.Bytes

namespace MurmurSpec

open Bytes

def verifHashes : Nat → List UInt8
  | 0 => []
  | i + 1 => verifHashes i ++ le32bytes (MurmurHash3_x86_32 (iota i) (UInt32.ofNat (256 - i)))

def verification : UInt32 := MurmurHash3_x86_32 (verifHashes 256) 0

theorem smhasher_verification : verification = 0xB0F57EE3 := by
  decide +kernel

theorem core_vectors :
    MurmurHash3_x86_32 [] 0 = 0x00000000 ∧ MurmurHash3_x86_32 [] 0xFBA4C795 = 0x6a396f08 ∧
    MurmurHash3_x86_32 [] 0xffffffff = 0x81f16f39 ∧ MurmurHash3_x86_32 [0x00] 0 = 0x514e28b7 ∧
    MurmurHash3_x86_32 [0x00] 0xFBA4C795 = 0xea3f0b17 ∧ MurmurHash3_x86_32 [0xff] 0 = 0xfd6cf10d ∧
    MurmurHash3_x86_32 [0x00, 0x11] 0 = 0x16c6b7ab ∧ MurmurHash3_x86_32 [0x00, 0x11, 0x22] 0 = 0x8eb51c3d ∧
    MurmurHash3_x86_32 [0x00, 0x11, 0x22, 0x33] 0 = 0xb4471bf8 ∧
    MurmurHash3_x86_32 [0x00, 0x11, 0x22, 0x33, 0x44] 0 = 0xe2301fa8 ∧
    MurmurHash3_x86_32 [0x00, 0x11, 0x22, 0x33, 0x44, 0x55] 0 = 0xfc2e4a15 ∧
    MurmurHash3_x86_32 [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66] 0 = 0xb074502c ∧
    MurmurHash3_x86_32 [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77] 0 = 0x8034d2a0 ∧
    MurmurHash3_x86_32 [0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88] 0 = 0xb4698def := by
  decide +kernel

end MurmurSpec
