import Ffi.Common
import Ell.Impl

namespace SecpArea.W_inv

open Field

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putU64 (putU64 b 0) 0

def inv (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let x ← fe_set_b32_mod chk (Sign.bget (slice b 0 32))
  let u ← fe_set_b32_mod chk (Sign.bget (slice b 32 32))
  match ← MagConst.xswiftec_inv_var chk x u (getInt b 64) with
  | some t => pure (putFe chk (putInt ByteArray.empty 1) t)
  | none => pure (putFill (putInt ByteArray.empty 0) 56 0)

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let o ← inv chk b
  pure (if sub == 1 then o.push 1 else o)

@[export lean_secp_area_ell_inv]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.W_inv
