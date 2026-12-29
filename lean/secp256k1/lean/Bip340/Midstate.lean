import Bip340.Impl

namespace Bip340

open Sha256

def challengeTag : List UInt8 := ascii "BIP0340/challenge"

def challengePrefix : List UInt8 := sha256 challengeTag ++ sha256 challengeTag

theorem challengePrefix_length : challengePrefix.length = 64 := by decide +kernel

theorem midstate_compress : compress IV challengePrefix = schnorrsig_midstate := by decide +kernel

theorem midstate_spec :
    hashBlocks IV challengePrefix = schnorrsig_midstate ∧ UInt64.ofNat challengePrefix.length = 64 := by
  decide +kernel

end Bip340
