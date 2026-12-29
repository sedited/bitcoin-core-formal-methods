import Ffi.Common
import Group.Impl

namespace SecpArea.G_all

open Field Group

def putFe (chk : Bool) (b : ByteArray) (x : Fe) : ByteArray :=
  let b := putU64 (putU64 (putU64 (putU64 (putU64 b x.n.n0) x.n.n1) x.n.n2) x.n.n3) x.n.n4
  if chk then putInt (putInt b x.magnitude) x.normalized else putU64 (putU64 b 0) 0

def zeroFe : Fe := ⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩

def putGe (chk : Bool) (b : ByteArray) (g : Ge) : ByteArray := putInt (putFe chk (putFe chk b g.x) g.y) g.infinity

def zeroGe : Ge := ⟨zeroFe, zeroFe, 0⟩

def getGej (b : ByteArray) (o : Nat) : Gej := ⟨getFe b o, getFe b (o + 56), getFe b (o + 112), getInt b (o + 168)⟩

def putGej (chk : Bool) (b : ByteArray) (g : Gej) : ByteArray :=
  putInt (putFe chk (putFe chk (putFe chk b g.x) g.y) g.z) g.infinity

def getSt (b : ByteArray) (o : Nat) : St := ⟨getU64 b o, getU64 b (o + 8), getU64 b (o + 16), getU64 b (o + 24)⟩

def putSt (b : ByteArray) (s : St) : ByteArray := putU64 (putU64 (putU64 (putU64 b s.s0) s.s1) s.s2) s.s3

def e : ByteArray := ByteArray.empty

def rzrIn (b : ByteArray) (o : Nat) : Option Fe := if getU64 b o == 0 then none else some (getFe b (o + 8))

def outRzr (chk : Bool) (rz0 : Fe) : Gej × Option Fe → ByteArray
  | (g, z) => putFe chk (putGej chk e g) (z.getD rz0)

def outTable (chk : Bool) (l : List Ge) : ByteArray :=
  (l ++ List.replicate (8 - l.length) zeroGe).foldl (putGe chk) e

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => putGe chk e <$> ge_set_gej_zinv chk (getGej b 0) (getFe b 176)
  | 1 => putGe chk e <$> ge_set_ge_zinv chk (getGe b 0) (getFe b 120)
  | 2 => putGe chk e <$> ge_set_xy chk (getFe b 0) (getFe b 56)
  | 3 => putInt e <$> ge_is_infinity chk (getGe b 0)
  | 4 => putGe chk e <$> ge_neg chk (getGe b 0)
  | 5 => putGe chk e <$> ge_set_infinity chk
  | 6 => putGej chk e <$> gej_set_infinity chk
  | 7 => (fun (g, j) => putGej chk (putGe chk e g) j) <$> ge_set_gej chk (getGej b 0)
  | 8 => (fun (g, j) => putGej chk (putGe chk e g) j) <$> ge_set_gej_var chk 64 (getGej b 0)
  | 9 => (fun (g, x) => putInt (putGe chk e g) x) <$> ge_set_xo_var chk (getFe b 0) (getInt b 56)
  | 10 => putGej chk e <$> gej_set_ge chk (getGe b 0)
  | 11 => (fun x => putInt e (if x then 1 else 0)) <$> gej_eq_x_var chk (getFe b 0) (getGej b 56)
  | 12 => putGej chk e <$> gej_neg chk (getGej b 0)
  | 13 => putInt e <$> gej_is_infinity chk (getGej b 0)
  | 14 => (fun x => putInt e (if x then 1 else 0)) <$> ge_is_valid_var chk (getGe b 0)
  | 15 => putGej chk e <$> gej_double chk (getGej b 0)
  | 16 => outRzr chk (getFe b 184) <$> gej_double_var chk (getGej b 0) (rzrIn b 176)
  | 17 => outRzr chk (getFe b 304) <$> gej_add_ge_var chk (getGej b 0) (getGe b 176) (rzrIn b 296)
  | 18 => putGej chk e <$> gej_add_zinv_var chk (getGej b 0) (getGe b 176) (getFe b 296)
  | 19 => putGej chk e <$> gej_rescale chk (getGej b 0) (getFe b 176)
  | 20 =>
    let len := (getU64 b 0).toNat
    let a := (List.range len).map fun i => getGe b (8 + 120 * i)
    let zr := (List.range len).map fun i => getFe b (968 + 56 * i)
    outTable chk <$> ge_table_set_globalz chk a zr
  | 21 => putGe chk e <$> ge_mul_lambda chk (getGe b 0)
  | 22 => (fun s => putSt (putSt e s.x) s.y) <$> ge_to_storage chk (getGe b 0)
  | 23 => putGe chk e <$> ge_from_storage chk ⟨getSt b 0, getSt b 32⟩
  | _ => none

@[export lean_secp_area_group]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.G_all
