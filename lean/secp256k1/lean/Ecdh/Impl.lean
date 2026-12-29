import MagConst.Impl
import Sign.Impl

namespace Ecdh

open Field Group Scalar MagGen Top Sign Libsecp

abbrev HashFp := List UInt8 → List UInt8 → Option (Int × List UInt8)

def ecdh_hash_function_sha256 (chk : Bool) (x32 y32 : List UInt8) : Option (Int × List UInt8) := do
  let version : UInt8 := (y32.getD 31 0 &&& 0x01) ||| 0x02
  let sha := sha256_initialize freshSha
  let sha ← sha256_write chk sha256_transform sha [version]
  let sha ← sha256_write chk sha256_transform sha (x32.take 32)
  let (out, _) ← sha256_finalize chk sha256_transform sha
  pure (1, out)

inductive HashFpArg where
  | null : HashFpArg
  | sha256 : HashFpArg
  | custom : HashFp → HashFpArg

def ecdh_hash_function_default : HashFpArg := .sha256

def ecdh (chk : Bool) (point scalar : List UInt8) (hashfp : HashFpArg) : Option (Int × List UInt8) := do
  let pt ← pubkey_load chk point
  let (s, valid) ← set_b32_seckey chk (at32 scalar 0)
  let s ← scalar_cmov chk s MagGen.scalar_one (if valid then 0 else 1)
  let pt ← MagConst.ecmult_const_ge chk pt s
  let x ← fe_normalize chk pt.x
  let y ← fe_normalize chk pt.y
  let xb ← fe_get_b32 chk x
  let yb ← fe_get_b32 chk y
  let (ret, out) ← match hashfp with
    | .null | .sha256 => ecdh_hash_function_sha256 chk xb yb
    | .custom f => f xb yb
  pure (if ret != 0 && valid then 1 else 0, out)

end Ecdh
