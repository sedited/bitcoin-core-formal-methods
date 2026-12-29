import Ffi.Common
import MagConst.Impl
import Ecmult.Impl
import Ell.Impl

namespace SecpArea.M_all

open Field Group Scalar Ecmult MagConst

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putU64 (putU64 b 0) 0

def getGej (b : ByteArray) (o : Nat) : Gej := ⟨getFe b o, getFe b (o + 56), getFe b (o + 112), getInt b (o + 168)⟩

def putGej (chk : Bool) (b : ByteArray) (g : Gej) : ByteArray :=
  putInt (putFe chk (putFe chk (putFe chk b g.x) g.y) g.z) g.infinity

def e : ByteArray := ByteArray.empty

def step (m : Nat) (chk : Bool) (r : ByteArray) : Option ByteArray :=
  match m with
  | 0 => (scalar_half chk (getSc r 0)).map fun s => putSc e s
  | 1 => (scalar_cmov chk (getSc r 0) (getSc r 32) (getInt r 64)).map fun s => putSc e s
  | 2 => (gej_add_ge chk (getGej r 0) (getGe r 176)).map fun g => putGej chk e g
  | 3 => (ecmult_const_gej chk (getGe r 0) (getSc r 120)).map fun g => putGej chk e g
  | 4 =>
    let d := if getU64 r 112 != 0 then none else some (getFe r 56)
    (ecmult_const_xonly chk (getFe r 0) d (getSc r 120) (getU64 r 152 != 0)).map fun
      | some x => putFe chk (putInt e 1) x
      | none => putFill (putInt e 0) 56 0
  | 5 => (xswiftec_frac_var chk (getFe r 0) (getFe r 56)).map fun (xn, xd) => putFe chk (putFe chk e xn) xd
  | 6 => (ellswift_decode chk (slice r 0 64)).bind fun (ret, d) =>
      if ret == 1 then some (putBytes e d) else none
  | 7 => (Ell.ellswift_xdh chk (slice r 0 64) (slice r 64 64) (slice r 128 32) (getInt r 160)
      (.custom fun x32 _ _ => some (1, x32))).map fun (ret, d) => putInt (putBytes e d) ret
  | 8 => (ecdsa_recover chk ecmult (slice r 0 65) (slice r 65 32)).map fun (ret, d) => putBytes (putInt e ret) d
  | 9 => (recoverable_signature_parse_compact chk (slice r 0 64) (getInt r 64)).map fun (ret, d) =>
      putBytes (putInt e ret) d
  | _ => (xswiftec_inv_var chk (getFe r 0) (getFe r 56) (getInt r 112)).map fun
      | some t => putFe chk (putInt e 1) t
      | none => putFill (putInt e 0) 56 0

@[export lean_secp_area_magconst]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  let m := if q.sub == 16 then 10 else q.sub % 11
  reply (step m q.chk q.body)

end SecpArea.M_all
