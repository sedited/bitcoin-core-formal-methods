import Sign.Impl
import Sign.Spec
import Bip340.LibsecpImpl
import Top.ShaEq

namespace Sign

open Sha256

def nonceTag : List UInt8 := "BIP0340/nonce".toUTF8.toList

def auxTag : List UInt8 := "BIP0340/aux".toUTF8.toList

def tagPrefix (t : List UInt8) : List UInt8 := sha256 t ++ sha256 t

theorem nonce_mid : hashBlocks IV (tagPrefix nonceTag) = nonce_midstate := by decide +kernel

theorem aux_mid : hashBlocks IV (tagPrefix auxTag) = aux_midstate := by decide +kernel

theorem tagPrefix_len (t : List UInt8) : (tagPrefix t).length = 64 := by
  simp [tagPrefix, sha256_len]

theorem zero_mask : ZERO_MASK = Spec.taggedHash "BIP0340/aux" zeros32 := by decide +kernel

end Sign
