import Ffi.Area.MaggenGen
import MagGen.MusigImpl

namespace SecpArea.MG_group

open Field Group Scalar Ecmult MagGen SecpArea.Maggen

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => do
    let r ← gej_add_ge chk (getGej b 0) (getGe b 176)
    pure (putGej chk ok r)
  | 1 => do
    let r ← gej_add_var chk (getGej b 0) (getGej b 176)
    pure (putGej chk ok r)
  | 2 => do
    let var := getU64 b 0 != 0
    let n := (getU64 b 8).toNat
    let a := (List.range n).map (fun i => getGej b (16 + 176 * i))
    let l ← if var then ge_set_all_gej_var chk 64 a else ge_set_all_gej chk a
    pure (putFill (l.foldl (fun acc g => putGe chk acc g) ok) (120 * (8 - l.length)) 0)
  | _ => do
    let n := (getU64 b 0).toNat
    let pubnonces ← (List.range n).mapM fun i =>
      musig_pubnonce_save chk (getGe b (8 + 240 * i)) (getGe b (8 + 240 * i + 120))
    let (r, agg) ← musig_nonce_agg chk 64 pubnonces
    pure (putBytes (putInt ByteArray.empty r) agg)

@[export lean_secp_area_maggen_group]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.MG_group
