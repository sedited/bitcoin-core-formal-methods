import Ffi.Common
import Ecdh.Impl

namespace SecpArea.H_all

open Ecdh

def hashX : HashFp := fun x y => some (1, (x.take 32).set 0 (x.getD 0 0 ^^^ y.getD 31 0))

def hashFail : HashFp := fun _ _ => some (0, List.replicate 32 0xAA)

def hashArg : UInt8 → HashFpArg
  | 0 => .null
  | 1 => .sha256
  | 2 => ecdh_hash_function_default
  | 3 => .custom hashX
  | _ => .custom hashFail

def step (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let (r, d) ← ecdh chk (slice b 0 64) (slice b 64 32) (hashArg (b.get! 96))
  pure (putBytes (putInt (putFill (ByteArray.empty.push 1) 7 0) r) d)

@[export lean_secp_area_ecdh]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.chk q.body)

end SecpArea.H_all
