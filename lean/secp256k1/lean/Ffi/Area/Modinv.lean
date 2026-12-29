import Ffi.Common
import Divsteps.Impl
import Modinv.Impl
import Modinv.VarImpl
import Modinv.Jacobi

namespace SecpArea.L_modinv

open Divsteps Modinv

def e : ByteArray := ByteArray.empty

def getS62 (b : ByteArray) (o : Nat) : S62 :=
  ⟨(getU64 b o).toInt64, (getU64 b (o + 8)).toInt64, (getU64 b (o + 16)).toInt64,
    (getU64 b (o + 24)).toInt64, (getU64 b (o + 32)).toInt64⟩

def putS62 (b : ByteArray) (x : S62) : ByteArray :=
  putU64 (putU64 (putU64 (putU64 (putU64 b x.v0.toUInt64) x.v1.toUInt64) x.v2.toUInt64) x.v3.toUInt64) x.v4.toUInt64

def getTrans (b : ByteArray) (o : Nat) : Trans :=
  ⟨(getU64 b o).toInt64, (getU64 b (o + 8)).toInt64, (getU64 b (o + 16)).toInt64, (getU64 b (o + 24)).toInt64⟩

def putTrans (b : ByteArray) (t : Trans) : ByteArray :=
  putU64 (putU64 (putU64 (putU64 b t.u.toUInt64) t.v.toUInt64) t.q.toUInt64) t.r.toUInt64

def getMI (b : ByteArray) (o : Nat) : ModInfo := ⟨getS62 b o, getU64 b (o + 40)⟩

def putPair (x : S62 × S62) : ByteArray := putS62 (putS62 e x.1) x.2

def putZT (x : Int64 × Trans) : ByteArray := putTrans (putU64 e x.1.toUInt64) x.2

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => (divsteps_59 chk (getU64 b 0).toInt64 (getU64 b 8) (getU64 b 16)).map putZT
  | 1 => (update_fg_62 chk (getS62 b 0) (getS62 b 40) (getTrans b 80)).map putPair
  | 2 => (update_de_62 chk (getS62 b 0) (getS62 b 40) (getTrans b 80) (getMI b 112)).map putPair
  | 3 => (normalize_62 chk (getS62 b 0) (getU64 b 40).toInt64 (getMI b 48)).map (putS62 e)
  | 4 => (modinv64 chk (getS62 b 0) (getMI b 40)).map (putS62 e)
  | 5 => (divsteps_62_var chk (getU64 b 0).toInt64 (getU64 b 8) (getU64 b 16)).map putZT
  | 6 => (update_fg_62_var chk (getInt b 0) (getS62 b 8) (getS62 b 48) (getTrans b 88)).map putPair
  | 7 => (modinv64_var chk 64 (getS62 b 0) (getMI b 40)).map (putS62 e)
  | 8 => (posdivsteps_62_var chk (getU64 b 0).toInt64 (getU64 b 8) (getU64 b 16) (getU64 b 24).toUInt32).map
      fun (z, t, j) => putU64 (putTrans (putU64 e z.toUInt64) t) j.toUInt64
  | 9 => (jacobi64_maybe_var chk (getS62 b 0) (getMI b 40)).map (putInt e)
  | _ => none

@[export lean_secp_area_modinv]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.L_modinv
