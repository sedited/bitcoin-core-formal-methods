import Ffi.Common
import Ell.Impl

namespace SecpArea.W_create

open Field MagGen Ell

def fuel : Nat := 1024

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putU64 (putU64 b 0) 0

def xell (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let x ← fe_set_b32_mod chk (Sign.bget (slice b 0 32))
  let x ← fe_normalize_var chk x
  let h := Libsecp.sha256_initialize freshSha
  let h ← Libsecp.sha256_write chk Libsecp.sha256_transform h (slice b 33 (b.get! 32).toNat)
  let (u32, t) ← xelligatorswift_var chk fuel x h
  pure (putFe chk (putBytes ByteArray.empty u32) t)

def create (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let aux := if b.get! 248 != 0 then some (slice b 249 32) else none
  let (r, d) ← ellswift_create chk (getCtx b 0) fuel (slice b 216 32) aux
  pure (putBytes (putInt ByteArray.empty r) d)

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  if sub == 0 then xell chk b else create chk b

@[export lean_secp_area_ell_create]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.W_create
