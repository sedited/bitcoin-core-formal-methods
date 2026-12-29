import Ffi.Common
import Ell.Impl

namespace SecpArea.W_xdh

open Ell

def hashOf : UInt8 → XdhHash
  | 1 => .custom (fun x32 _ _ => some (1, x32))
  | 2 => .custom (fun _ _ _ => some (0, List.replicate 32 0))
  | _ => .bip324

def step (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let (r, d) ← ellswift_xdh chk (slice b 0 64) (slice b 64 64) (slice b 128 32) (b.get! 160).toNat (hashOf (b.get! 161))
  pure (putBytes (putInt ByteArray.empty r) d)

@[export lean_secp_area_ell_xdh]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.chk q.body)

end SecpArea.W_xdh
