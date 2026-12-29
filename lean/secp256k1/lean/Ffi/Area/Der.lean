import Ffi.Common
import Core.DerImpl
import Core.StrictImpl
import CoreVerify.Impl

namespace SecpArea.L_der

def step (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let len := (getU64 b 0).toNat
  let bytes := slice b 8 len
  let I : Core.Input := ⟨fun i => if i < len then b.get! (8 + i) else 0, UInt64.ofNat len⟩
  let (ret, r, s) ← Core.parse_der_lax chk I
  let strict ← Core.is_valid_sig_encoding bytes
  let low ← CoreVerify.CPubKey.CheckLowS chk bytes
  pure (putU64 (putU64 (putSc (putSc (putInt ByteArray.empty ret) r) s) (if strict then 1 else 0)) (if low then 1 else 0))

@[export lean_secp_area_der]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.chk q.body)

end SecpArea.L_der
