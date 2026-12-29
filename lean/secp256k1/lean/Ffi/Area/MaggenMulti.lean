import Ffi.Area.MaggenGen
import MagGen.StraussImpl

namespace SecpArea.MG_multi

open Field Group Scalar Ecmult MagGen SecpArea.Maggen

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let g := if getU64 b 0 != 0 then some (getSc b 8) else none
  let n := (getU64 b 40).toNat
  let pts := (List.range n).map (fun i => (getSc b (48 + 152 * i), getGe b (48 + 152 * i + 32)))
  let r ← if sub == 0 then ecmult_multi_var_null chk g pts else strauss_batch chk g pts
  pure (putGej chk ok r)

@[export lean_secp_area_maggen_multi]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.MG_multi
