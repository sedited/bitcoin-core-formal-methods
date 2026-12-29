import Ffi.Common
import Sign.Impl

namespace SecpArea.S_keys

open Sign

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let f := if sub == 0 then ec_pubkey_create else keypair_create
  let (r, d) ← f chk (getCtx b 0) (slice b 216 32)
  pure (putBytes (putInt ByteArray.empty r) d)

@[export lean_secp_area_sign_keys]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.S_keys
