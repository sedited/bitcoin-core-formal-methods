import Ffi.Common
import Ecmult.Impl

namespace SecpArea.E_all

open Field Group Scalar Ecmult

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putFill b 16 0

def getGej (b : ByteArray) (o : Nat) : Gej := ⟨getFe b o, getFe b (o + 56), getFe b (o + 112), getInt b (o + 168)⟩

def putGej (chk : Bool) (b : ByteArray) (g : Gej) : ByteArray :=
  putInt (putFe chk (putFe chk (putFe chk b g.x) g.y) g.z) g.infinity

def step (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let r ← ecmult chk (getGej b 0) (getSc b 176) (getSc b 208)
  pure (putGej chk ByteArray.empty r)

@[export lean_secp_area_ecmult]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.chk q.body)

end SecpArea.E_all
