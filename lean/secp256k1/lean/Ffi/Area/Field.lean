import Ffi.Common
import Field.Impl

namespace SecpArea.L_field

open Field

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putU64 (putU64 b 0) 0

def putBool (b : ByteArray) (x : Bool) : ByteArray := putU64 b (if x then 1 else 0)

def getSt (b : ByteArray) (o : Nat) : St := ⟨getU64 b o, getU64 b (o + 8), getU64 b (o + 16), getU64 b (o + 24)⟩

def putSt (b : ByteArray) (x : St) : ByteArray := putU64 (putU64 (putU64 (putU64 b x.s0) x.s1) x.s2) x.s3

def e : ByteArray := ByteArray.empty

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  let fe := putFe chk e
  let at_ (o : Nat) : Nat → UInt8 := fun i => b.get! (o + i)
  match sub with
  | 0 => (fe_mul chk (getFe b 0) (getFe b 56)).map fe
  | 1 => (fe_sqr chk (getFe b 0)).map fe
  | 2 => (fe_normalize chk (getFe b 0)).map fe
  | 3 => (fe_normalize_weak chk (getFe b 0)).map fe
  | 4 => (fe_normalize_var chk (getFe b 0)).map fe
  | 5 => (fe_normalizes_to_zero chk (getFe b 0)).map (putBool e)
  | 6 => (fe_normalizes_to_zero_var chk (getFe b 0)).map (putBool e)
  | 7 => (fe_add chk (getFe b 0) (getFe b 56)).map fe
  | 8 => (fe_add_int chk (getFe b 0) (getInt b 56)).map fe
  | 9 => (fe_negate_unchecked chk (getFe b 0) (getInt b 56)).map fe
  | 10 => (fe_mul_int_unchecked chk (getFe b 0) (getInt b 56)).map fe
  | 11 => (fe_set_b32_mod chk (at_ 0)).map fe
  | 12 => (fe_set_b32_limit chk (getFe b 0) (at_ 56)).map fun (x, ok) => putBool (fe x) ok
  | 13 => (fe_get_b32 chk (getFe b 0)).map (putBytes e)
  | 14 => (fe_half chk (getFe b 0)).map fe
  | 15 => (fe_inv chk (getFe b 0)).map fe
  | 16 => (fe_inv_var chk 64 (getFe b 0)).map fe
  | 17 => (fe_sqrt chk (getFe b 0)).map fun (x, r) => putBool (fe x) r
  | 18 => (fe_is_square_var chk (getFe b 0)).map (putBool e)
  | 19 => (fe_equal chk (getFe b 0) (getFe b 56)).map (putBool e)
  | 20 => (fe_cmov chk (getFe b 0) (getFe b 56) (getInt b 112)).map fe
  | 21 => (fe_to_storage chk (getFe b 0)).map (putSt e)
  | 22 => (fe_from_storage chk (getSt b 0)).map fe
  | 23 => (storage_cmov chk (getSt b 0) (getSt b 32) (getInt b 64)).map (putSt e)
  | 24 => (fe_set_int chk (getInt b 0)).map fe
  | 25 => (fe_is_zero chk (getFe b 0)).map (putBool e)
  | 26 => (fe_is_odd chk (getFe b 0)).map (putU64 e)
  | 27 => (fe_cmp_var chk (getFe b 0) (getFe b 56)).map (putInt e)
  | _ => none

@[export lean_secp_area_field]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.L_field
