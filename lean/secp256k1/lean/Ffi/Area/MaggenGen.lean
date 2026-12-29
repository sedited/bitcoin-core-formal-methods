import Ffi.Common
import MagGen.ImplRng
import MagGen.GenTab

namespace SecpArea.Maggen

open Field Group Scalar Ecmult MagGen

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putU64 (putU64 b 0) 0

def putGe (chk : Bool) (b : ByteArray) (g : Ge) : ByteArray := putInt (putFe chk (putFe chk b g.x) g.y) g.infinity

def getGej (b : ByteArray) (o : Nat) : Gej := ⟨getFe b o, getFe b (o + 56), getFe b (o + 112), getInt b (o + 168)⟩

def putGej (chk : Bool) (b : ByteArray) (g : Gej) : ByteArray :=
  putInt (putFe chk (putFe chk (putFe chk b g.x) g.y) g.z) g.infinity

def putCtx (chk : Bool) (b : ByteArray) (c : GenCtx) : ByteArray :=
  putInt (putFe chk (putGe chk (putSc b c.scalar_offset) c.ge_offset) c.proj_blind) c.built

def prec : List (List GeSt) := genTab.map (fun l => l.map geStOf)

def ok : ByteArray := putU64 ByteArray.empty 0

end SecpArea.Maggen

namespace SecpArea.MG_gen

open Field Group Scalar Ecmult MagGen SecpArea.Maggen

def putNat (b : ByteArray) (x : Nat) : ByteArray :=
  (List.range 4).foldl (fun a k => putU64 a (UInt64.ofNat (x >>> (64 * k)))) b

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => do
    let seed := if getU64 b 216 != 0 then some (slice b 224 32) else none
    let (r, c) ← context_randomize chk prec (getCtx b 0) seed
    pure (putCtx chk (putInt ByteArray.empty r) c)
  | 1 => do
    let seed := if getU64 b 216 != 0 then some (slice b 224 32) else none
    let c ← ecmult_gen_blind_full chk prec (getCtx b 0) seed
    pure (putCtx chk ok c)
  | 2 => do
    let ctx := getCtx b 0
    let gn := getSc b 216
    let r ← ecmult_gen_gej chk prec ctx gn
    let g ← ecmult_gen_ge chk prec ctx gn
    pure (putGe chk (putGej chk ok r) g)
  | _ =>
    let (x, y) := (genTab.getD (getU64 b 0).toNat []).getD (getU64 b 8).toNat (0, 0)
    some (putNat (putNat ByteArray.empty x) y)

@[export lean_secp_area_maggen_gen]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.MG_gen
