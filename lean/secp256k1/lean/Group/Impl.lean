import Field.Impl

namespace Group

open Field
open Modinv

structure Ge where
  x : Fe
  y : Fe
  infinity : Int

structure Gej where
  x : Fe
  y : Fe
  z : Fe
  infinity : Int

structure GeSt where
  x : St
  y : St

instance : Inhabited Fe := ⟨⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩⟩

instance : Inhabited Ge := ⟨⟨default, default, 0⟩⟩

def feConst (v : Nat) : Fe :=
  ⟨⟨UInt64.ofNat (v % 2 ^ 52), UInt64.ofNat (v / 2 ^ 52 % 2 ^ 52), UInt64.ofNat (v / 2 ^ 104 % 2 ^ 52),
    UInt64.ofNat (v / 2 ^ 156 % 2 ^ 52), UInt64.ofNat (v / 2 ^ 208)⟩, if v = 0 then 0 else 1, 1⟩

def const_beta : Fe := feConst 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

def GE_X_MAX : Int := 4
def GE_Y_MAX : Int := 3
def GEJ_X_MAX : Int := 4
def GEJ_Y_MAX : Int := 4
def GEJ_Z_MAX : Int := 1
def B : Int := 7

def ge_verify (chk : Bool) (a : Ge) : Option Unit := do
  fe_verify chk a.x
  fe_verify chk a.y
  verify_magnitude chk a.x GE_X_MAX
  verify_magnitude chk a.y GE_Y_MAX
  vcheck chk (a.infinity == 0 || a.infinity == 1)

def gej_verify (chk : Bool) (a : Gej) : Option Unit := do
  fe_verify chk a.x
  fe_verify chk a.y
  fe_verify chk a.z
  verify_magnitude chk a.x GEJ_X_MAX
  verify_magnitude chk a.y GEJ_Y_MAX
  verify_magnitude chk a.z GEJ_Z_MAX
  vcheck chk (a.infinity == 0 || a.infinity == 1)

def ge_set_gej_zinv (chk : Bool) (a : Gej) (zi : Fe) : Option Ge := do
  gej_verify chk a
  fe_verify chk zi
  vcheck chk (a.infinity == 0)
  let zi2 ← fe_sqr chk zi
  let zi3 ← fe_mul chk zi2 zi
  let rx ← fe_mul chk a.x zi2
  let ry ← fe_mul chk a.y zi3
  let r : Ge := ⟨rx, ry, 0⟩
  ge_verify chk r
  pure r

def ge_set_ge_zinv (chk : Bool) (a : Ge) (zi : Fe) : Option Ge := do
  ge_verify chk a
  fe_verify chk zi
  vcheck chk (a.infinity == 0)
  let zi2 ← fe_sqr chk zi
  let zi3 ← fe_mul chk zi2 zi
  let rx ← fe_mul chk a.x zi2
  let ry ← fe_mul chk a.y zi3
  let r : Ge := ⟨rx, ry, 0⟩
  ge_verify chk r
  pure r

def ge_set_xy (chk : Bool) (x y : Fe) : Option Ge := do
  fe_verify chk x
  fe_verify chk y
  let r : Ge := ⟨x, y, 0⟩
  ge_verify chk r
  pure r

def ge_is_infinity (chk : Bool) (a : Ge) : Option Int := do
  ge_verify chk a
  pure a.infinity

def ge_neg (chk : Bool) (a : Ge) : Option Ge := do
  ge_verify chk a
  let y ← fe_normalize_weak chk a.y
  let y ← fe_negate_unchecked chk y 1
  let r : Ge := ⟨a.x, y, a.infinity⟩
  ge_verify chk r
  pure r

def gej_is_infinity (chk : Bool) (a : Gej) : Option Int := do
  gej_verify chk a
  pure a.infinity

def ge_set_infinity (chk : Bool) : Option Ge := do
  let x ← fe_set_int chk 0
  let y ← fe_set_int chk 0
  let r : Ge := ⟨x, y, 1⟩
  ge_verify chk r
  pure r

def gej_set_infinity (chk : Bool) : Option Gej := do
  let x ← fe_set_int chk 0
  let y ← fe_set_int chk 0
  let z ← fe_set_int chk 0
  let r : Gej := ⟨x, y, z, 1⟩
  gej_verify chk r
  pure r

def ge_set_gej (chk : Bool) (a : Gej) : Option (Ge × Gej) := do
  gej_verify chk a
  let rinf := a.infinity
  let az ← fe_inv chk a.z
  let z2 ← fe_sqr chk az
  let z3 ← fe_mul chk az z2
  let ax ← fe_mul chk a.x z2
  let ay ← fe_mul chk a.y z3
  let az ← fe_set_int chk 1
  let a : Gej := ⟨ax, ay, az, a.infinity⟩
  let r : Ge := ⟨ax, ay, rinf⟩
  gej_verify chk a
  ge_verify chk r
  pure (r, a)

def ge_set_gej_var (chk : Bool) (fuel : Nat) (a : Gej) : Option (Ge × Gej) := do
  gej_verify chk a
  let inf ← gej_is_infinity chk a
  let (r, a) ← if inf != 0 then do
      let r ← ge_set_infinity chk
      pure (r, a)
    else do
      let az ← fe_inv_var chk fuel a.z
      let z2 ← fe_sqr chk az
      let z3 ← fe_mul chk az z2
      let ax ← fe_mul chk a.x z2
      let ay ← fe_mul chk a.y z3
      let az ← fe_set_int chk 1
      let a : Gej := ⟨ax, ay, az, a.infinity⟩
      let r ← ge_set_xy chk ax ay
      pure (r, a)
  gej_verify chk a
  ge_verify chk r
  pure (r, a)

def ge_set_xo_var (chk : Bool) (x : Fe) (odd : Int) : Option (Ge × Int) := do
  fe_verify chk x
  let x2 ← fe_sqr chk x
  let x3 ← fe_mul chk x x2
  let x3 ← fe_add_int chk x3 B
  let (ry, ret) ← fe_sqrt chk x3
  let ry ← fe_normalize_var chk ry
  let o ← fe_is_odd chk ry
  let ry ← if (o.toNat : Int) != odd then fe_negate_unchecked chk ry 1 else pure ry
  let r : Ge := ⟨x, ry, 0⟩
  ge_verify chk r
  pure (r, if ret then 1 else 0)

def gej_set_ge (chk : Bool) (a : Ge) : Option Gej := do
  ge_verify chk a
  let z ← fe_set_int chk 1
  let r : Gej := ⟨a.x, a.y, z, a.infinity⟩
  gej_verify chk r
  pure r

def gej_eq_x_var (chk : Bool) (x : Fe) (a : Gej) : Option Bool := do
  fe_verify chk x
  gej_verify chk a
  vcheck chk (a.infinity == 0)
  let r ← fe_sqr chk a.z
  let r ← fe_mul chk r x
  fe_equal chk r a.x

def gej_neg (chk : Bool) (a : Gej) : Option Gej := do
  gej_verify chk a
  let y ← fe_normalize_weak chk a.y
  let y ← fe_negate_unchecked chk y 1
  let r : Gej := ⟨a.x, y, a.z, a.infinity⟩
  gej_verify chk r
  pure r

def ge_is_valid_var (chk : Bool) (a : Ge) : Option Bool := do
  ge_verify chk a
  if a.infinity != 0 then pure false
  else do
    let y2 ← fe_sqr chk a.y
    let x3 ← fe_sqr chk a.x
    let x3 ← fe_mul chk x3 a.x
    let x3 ← fe_add_int chk x3 B
    fe_equal chk y2 x3

def gej_double_impl (chk : Bool) (a : Gej) : Option Gej := do
  let rz ← fe_mul chk a.z a.y
  let s ← fe_sqr chk a.y
  let l ← fe_sqr chk a.x
  let l ← fe_mul_int_unchecked chk l 3
  let l ← fe_half chk l
  let t ← fe_negate_unchecked chk s 1
  let t ← fe_mul chk t a.x
  let rx ← fe_sqr chk l
  let rx ← fe_add chk rx t
  let rx ← fe_add chk rx t
  let s ← fe_sqr chk s
  let t ← fe_add chk t rx
  let ry ← fe_mul chk t l
  let ry ← fe_add chk ry s
  let ry ← fe_negate_unchecked chk ry 2
  pure ⟨rx, ry, rz, a.infinity⟩

def gej_double (chk : Bool) (a : Gej) : Option Gej := do
  gej_verify chk a
  let r ← gej_double_impl chk a
  gej_verify chk r
  pure r

def rzr_verify (chk : Bool) : Option Fe → Option Unit
  | some z => fe_verify chk z
  | none => pure ()

def rzr_set_int (chk : Bool) (rzr : Option Fe) (v : Int) : Option (Option Fe) :=
  match rzr with
  | some _ => do
    let z ← fe_set_int chk v
    pure (some z)
  | none => pure none

def gej_double_var (chk : Bool) (a : Gej) (rzr : Option Fe) : Option (Gej × Option Fe) := do
  gej_verify chk a
  let (r, rzr) ← if a.infinity != 0 then do
      let r ← gej_set_infinity chk
      let rzr ← rzr_set_int chk rzr 1
      pure (r, rzr)
    else do
      let rzr ← match rzr with
        | some _ => do
          let z ← fe_normalize_weak chk a.y
          pure (some z)
        | none => pure none
      let r ← gej_double chk a
      pure (r, rzr)
  gej_verify chk r
  rzr_verify chk rzr
  pure (r, rzr)

def gej_add_ge_var_impl (chk : Bool) (a : Gej) (b : Ge) (rzr : Option Fe) : Option (Gej × Option Fe) := do
  if a.infinity != 0 then do
    vcheck chk rzr.isNone
    let r ← gej_set_ge chk b
    return (r, rzr)
  if b.infinity != 0 then do
    let rzr ← rzr_set_int chk rzr 1
    return (a, rzr)
  let z12 ← fe_sqr chk a.z
  let u1 := a.x
  let u2 ← fe_mul chk b.x z12
  let s1 := a.y
  let s2 ← fe_mul chk b.y z12
  let s2 ← fe_mul chk s2 a.z
  let h ← fe_negate_unchecked chk u1 GEJ_X_MAX
  let h ← fe_add chk h u2
  let i ← fe_negate_unchecked chk s2 1
  let i ← fe_add chk i s1
  let hz ← fe_normalizes_to_zero_var chk h
  if hz then do
    let iz ← fe_normalizes_to_zero_var chk i
    if iz then gej_double_var chk a rzr
    else do
      let rzr ← rzr_set_int chk rzr 0
      let r ← gej_set_infinity chk
      return (r, rzr)
  else do
    let rzr := rzr.map fun _ => h
    let rz ← fe_mul chk a.z h
    let h2 ← fe_sqr chk h
    let h2 ← fe_negate_unchecked chk h2 1
    let h3 ← fe_mul chk h2 h
    let t ← fe_mul chk u1 h2
    let rx ← fe_sqr chk i
    let rx ← fe_add chk rx h3
    let rx ← fe_add chk rx t
    let rx ← fe_add chk rx t
    let t ← fe_add chk t rx
    let ry ← fe_mul chk t i
    let h3 ← fe_mul chk h3 s1
    let ry ← fe_add chk ry h3
    return (⟨rx, ry, rz, 0⟩, rzr)

def gej_add_ge_var (chk : Bool) (a : Gej) (b : Ge) (rzr : Option Fe) : Option (Gej × Option Fe) := do
  gej_verify chk a
  ge_verify chk b
  let (r, rzr) ← gej_add_ge_var_impl chk a b rzr
  gej_verify chk r
  rzr_verify chk rzr
  pure (r, rzr)

def gej_add_zinv_var_impl (chk : Bool) (a : Gej) (b : Ge) (bzinv : Fe) : Option Gej := do
  if a.infinity != 0 then do
    let bzinv2 ← fe_sqr chk bzinv
    let bzinv3 ← fe_mul chk bzinv2 bzinv
    let rx ← fe_mul chk b.x bzinv2
    let ry ← fe_mul chk b.y bzinv3
    let rz ← fe_set_int chk 1
    return ⟨rx, ry, rz, b.infinity⟩
  if b.infinity != 0 then return a
  let az ← fe_mul chk a.z bzinv
  let z12 ← fe_sqr chk az
  let u1 := a.x
  let u2 ← fe_mul chk b.x z12
  let s1 := a.y
  let s2 ← fe_mul chk b.y z12
  let s2 ← fe_mul chk s2 az
  let h ← fe_negate_unchecked chk u1 GEJ_X_MAX
  let h ← fe_add chk h u2
  let i ← fe_negate_unchecked chk s2 1
  let i ← fe_add chk i s1
  let hz ← fe_normalizes_to_zero_var chk h
  if hz then do
    let iz ← fe_normalizes_to_zero_var chk i
    if iz then do
      let (r, _) ← gej_double_var chk a none
      return r
    else gej_set_infinity chk
  else do
    let rz ← fe_mul chk a.z h
    let h2 ← fe_sqr chk h
    let h2 ← fe_negate_unchecked chk h2 1
    let h3 ← fe_mul chk h2 h
    let t ← fe_mul chk u1 h2
    let rx ← fe_sqr chk i
    let rx ← fe_add chk rx h3
    let rx ← fe_add chk rx t
    let rx ← fe_add chk rx t
    let t ← fe_add chk t rx
    let ry ← fe_mul chk t i
    let h3 ← fe_mul chk h3 s1
    let ry ← fe_add chk ry h3
    return ⟨rx, ry, rz, 0⟩

def gej_add_zinv_var (chk : Bool) (a : Gej) (b : Ge) (bzinv : Fe) : Option Gej := do
  gej_verify chk a
  ge_verify chk b
  fe_verify chk bzinv
  let r ← gej_add_zinv_var_impl chk a b bzinv
  gej_verify chk r
  pure r

def gej_rescale (chk : Bool) (r : Gej) (s : Fe) : Option Gej := do
  gej_verify chk r
  fe_verify chk s
  if chk then do
    let z ← fe_normalizes_to_zero_var chk s
    vcheck chk !z
  let zz ← fe_sqr chk s
  let rx ← fe_mul chk r.x zz
  let ry ← fe_mul chk r.y zz
  let ry ← fe_mul chk ry s
  let rz ← fe_mul chk r.z s
  let r : Gej := ⟨rx, ry, rz, r.infinity⟩
  gej_verify chk r
  pure r

def globalz_loop (chk : Bool) (len : Nat) (zr : List Fe) : Nat → Nat → Fe → List Ge → Option (List Ge)
  | 0, _, _, a => pure a
  | fuel + 1, i, zs, a =>
    if i > 0 then do
      let zs ← if i != len - 1 then fe_mul chk zs (zr.getD i default) else pure zs
      let i := i - 1
      let g ← ge_set_ge_zinv chk (a.getD i default) zs
      globalz_loop chk len zr fuel i zs (a.set i g)
    else pure a

def ge_table_set_globalz (chk : Bool) (a : List Ge) (zr : List Fe) : Option (List Ge) := do
  let len := a.length
  for g in a do
    ge_verify chk g
  for z in zr.take len do
    fe_verify chk z
  let a ← if len > 0 then do
      let i := len - 1
      let g := a.getD i default
      let y ← fe_normalize_weak chk g.y
      let a := a.set i { g with y := y }
      globalz_loop chk len zr len i (zr.getD i default) a
    else pure a
  for g in a do
    ge_verify chk g
  pure a

def ge_mul_lambda (chk : Bool) (a : Ge) : Option Ge := do
  ge_verify chk a
  let x ← fe_mul chk a.x const_beta
  let r : Ge := ⟨x, a.y, a.infinity⟩
  ge_verify chk r
  pure r

def ge_to_storage (chk : Bool) (a : Ge) : Option GeSt := do
  ge_verify chk a
  vcheck chk (a.infinity == 0)
  let x ← fe_normalize chk a.x
  let y ← fe_normalize chk a.y
  let sx ← fe_to_storage chk x
  let sy ← fe_to_storage chk y
  pure ⟨sx, sy⟩

def ge_from_storage (chk : Bool) (a : GeSt) : Option Ge := do
  let x ← fe_from_storage chk a.x
  let y ← fe_from_storage chk a.y
  let r : Ge := ⟨x, y, 0⟩
  ge_verify chk r
  pure r

end Group
