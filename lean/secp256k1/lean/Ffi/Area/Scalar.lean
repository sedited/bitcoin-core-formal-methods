import Ffi.Common
import Scalar.Impl
import Scalar.Arith
import Scalar.MulImpl
import Wnaf.Impl

namespace SecpArea.L_scalar

def e : ByteArray := ByteArray.empty

def putBool (b : ByteArray) (x : Bool) : ByteArray := putU64 b (if x then 1 else 0)

def putI32 (b : ByteArray) (x : Int) : ByteArray :=
  let u := (x % 2 ^ 32).toNat
  (((b.push (UInt8.ofNat u)).push (UInt8.ofNat (u / 256))).push (UInt8.ofNat (u / 65536))).push
    (UInt8.ofNat (u / 16777216))

def putWnaf (x : (Nat → Int) × Int) : ByteArray :=
  (List.range 256).foldl (fun b i => putI32 b (x.1 i)) (putInt e x.2)

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  let at_ : Nat → UInt8 := fun i => b.get! i
  let sc2 : Scalar.Sc × Scalar.Sc → ByteArray := fun (x, y) => putSc (putSc e x) y
  match sub with
  | 0 => (Scalar.set_b32 chk at_).map fun (x, v) => putInt (putSc e x) v
  | 1 => (Scalar.set_b32_seckey chk at_).map fun (x, v) => putBool (putSc e x) v
  | 2 => (Scalar.get_b32 chk (getSc b 0)).map (putBytes e)
  | 3 => (Scalar.set_int chk (getU64 b 0).toUInt32).map (putSc e)
  | 4 => (Scalar.add chk (getSc b 0) (getSc b 32)).map fun (x, v) => putInt (putSc e x) v
  | 5 => (Scalar.cadd_bit chk (getSc b 0) (getU64 b 32).toUInt32 (getInt b 40)).map (putSc e)
  | 6 => (Scalar.negate chk (getSc b 0)).map (putSc e)
  | 7 => (Scalar.cond_negate chk (getSc b 0) (getInt b 32)).map fun (x, v) => putInt (putSc e x) v
  | 8 => (Scalar.mul chk (getSc b 0) (getSc b 32)).map (putSc e)
  | 9 => (Scalar.get_bits_limb32 chk (getSc b 0) (getU64 b 32).toUInt32 (getU64 b 40).toUInt32).map
      fun x => putU64 e x.toUInt64
  | 10 => (Scalar.get_bits_var chk (getSc b 0) (getU64 b 32).toUInt32 (getU64 b 40).toUInt32).map
      fun x => putU64 e x.toUInt64
  | 11 => (Scalar.is_high chk (getSc b 0)).map fun x => putInt e x.toInt
  | 12 => (Scalar.eq chk (getSc b 0) (getSc b 32)).map (putBool e)
  | 13 => (Scalar.mul_shift_var chk (getSc b 0) (getSc b 32) (getU64 b 64).toUInt32).map (putSc e)
  | 14 => (Scalar.split_128 chk (getSc b 0)).map sc2
  | 15 => (Scalar.split_lambda chk (getSc b 0)).map sc2
  | 16 => (Scalar.inverse chk (getSc b 0)).map (putSc e)
  | 17 => (Scalar.inverse_var chk 64 (getSc b 0)).map (putSc e)
  | 18 => (Wnaf.ecmult_wnaf chk (fun _ => 0x5A5A5A5A) (getInt b 40) (getSc b 0) (getInt b 32)).map putWnaf
  | 19 => (Wnaf.ecmult_wnaf_small chk (fun _ => 90) (getInt b 40) (getSc b 0) (getInt b 32)).map putWnaf
  | _ => none

@[export lean_secp_area_scalar]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.L_scalar
