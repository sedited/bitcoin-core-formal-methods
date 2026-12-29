import Group.Impl
import Wnaf.Impl
import Scalar.MulImpl
import GTable.Data

namespace Ecmult

open Field Modinv Group Scalar Wnaf

def WINDOW_A : Nat := 5

def WINDOW_G : Nat := 15

def TABLE_SIZE (w : Nat) : Nat := 2 ^ (w - 2)

def lget {α : Type} (l : List α) (i : Int) : Option α := if 0 ≤ i then l[i.toNat]? else none

def lset {α : Type} (l : List α) (i : Nat) (v : α) : Option (List α) :=
  if i < l.length then some (l.set i v) else none

def aget (len : Nat) (a : Nat → Int) (i : Int) : Option Int :=
  if 0 ≤ i ∧ i < len then some (a i.toNat) else none

def stOf (v : Nat) : St :=
  ⟨UInt64.ofNat (v % 2 ^ 64), UInt64.ofNat (v / 2 ^ 64 % 2 ^ 64), UInt64.ofNat (v / 2 ^ 128 % 2 ^ 64),
    UInt64.ofNat (v / 2 ^ 192 % 2 ^ 64)⟩

def geStOf (q : Nat × Nat) : GeSt := ⟨stOf q.1, stOf q.2⟩

def pre_g : List GeSt := GTable.table1.map geStOf

def pre_g_128 : List GeSt := GTable.table2.map geStOf

def odd_loop (chk : Bool) (n : Nat) (d_ge : Ge) : Nat → Nat → Gej → List Ge → List Fe →
    Option (Gej × List Ge × List Fe)
  | 0, _, ai, pre_a, zr => pure (ai, pre_a, zr)
  | fuel + 1, i, ai, pre_a, zr =>
    if i < n then do
      let (ai, rz) ← gej_add_ge_var chk ai d_ge (some default)
      let z ← rz
      let zr ← lset zr i z
      let g ← ge_set_xy chk ai.x ai.y
      let pre_a ← lset pre_a i g
      odd_loop chk n d_ge fuel (i + 1) ai pre_a zr
    else pure (ai, pre_a, zr)

def odd_multiples_table (chk : Bool) (n : Nat) (pre_a : List Ge) (zr : List Fe) (a : Gej) :
    Option (List Ge × List Fe × Fe) := do
  let inf ← gej_is_infinity chk a
  vcheck chk (inf == 0)
  let (d, _) ← gej_double_var chk a none
  let d_ge ← ge_set_xy chk d.x d.y
  let g0 ← ge_set_gej_zinv chk a d.z
  let pre_a ← lset pre_a 0 g0
  let p0 ← lget pre_a 0
  let ai ← gej_set_ge chk p0
  let ai : Gej := { ai with z := a.z }
  let zr ← lset zr 0 d.z
  let (ai, pre_a, zr) ← odd_loop chk n d_ge (n - 1) 1 ai pre_a zr
  let z ← fe_mul chk ai.z d.z
  pure (pre_a, zr, z)

def table_verify (chk : Bool) (n : Int) (w : Nat) : Option Unit := do
  vcheck chk (n % 2 == 1)
  vcheck chk (decide (n ≥ -((2 : Int) ^ (w - 1) - 1)))
  vcheck chk (decide (n ≤ (2 : Int) ^ (w - 1) - 1))

def table_get_ge (chk : Bool) (pre : List Ge) (n : Int) (w : Nat) : Option Ge := do
  table_verify chk n w
  if n > 0 then lget pre ((n - 1).tdiv 2)
  else do
    let r ← lget pre ((-n - 1).tdiv 2)
    let y ← fe_negate_unchecked chk r.y 1
    pure { r with y := y }

def table_get_ge_lambda (chk : Bool) (pre : List Ge) (x : List Fe) (n : Int) (w : Nat) : Option Ge := do
  table_verify chk n w
  if n > 0 then do
    let xi ← lget x ((n - 1).tdiv 2)
    let p ← lget pre ((n - 1).tdiv 2)
    ge_set_xy chk xi p.y
  else do
    let xi ← lget x ((-n - 1).tdiv 2)
    let p ← lget pre ((-n - 1).tdiv 2)
    let r ← ge_set_xy chk xi p.y
    let y ← fe_negate_unchecked chk r.y 1
    pure { r with y := y }

def table_get_ge_storage (chk : Bool) (pre : List GeSt) (n : Int) (w : Nat) : Option Ge := do
  table_verify chk n w
  if n > 0 then do
    let s ← lget pre ((n - 1).tdiv 2)
    ge_from_storage chk s
  else do
    let s ← lget pre ((-n - 1).tdiv 2)
    let r ← ge_from_storage chk s
    let y ← fe_negate_unchecked chk r.y 1
    pure { r with y := y }

structure PointState where
  wnaf_na_1 : Nat → Int
  wnaf_na_lam : Nat → Int
  bits_na_1 : Int
  bits_na_lam : Int

structure LoopCtx where
  no : Nat
  pre_a : List Ge
  aux : List Fe
  ps : PointState
  wnaf_ng_1 : Nat → Int
  wnaf_ng_128 : Nat → Int
  bits_ng_1 : Int
  bits_ng_128 : Int
  Z : Fe

def add_a1 (chk : Bool) (c : LoopCtx) (i : Int) (r : Gej) : Option Gej :=
  if i < c.ps.bits_na_1 then do
    let n ← aget 129 c.ps.wnaf_na_1 i
    if n != 0 then do
      let tmpa ← table_get_ge chk c.pre_a n WINDOW_A
      let (r, _) ← gej_add_ge_var chk r tmpa none
      pure r
    else pure r
  else pure r

def add_al (chk : Bool) (c : LoopCtx) (i : Int) (r : Gej) : Option Gej :=
  if i < c.ps.bits_na_lam then do
    let n ← aget 129 c.ps.wnaf_na_lam i
    if n != 0 then do
      let tmpa ← table_get_ge_lambda chk c.pre_a c.aux n WINDOW_A
      let (r, _) ← gej_add_ge_var chk r tmpa none
      pure r
    else pure r
  else pure r

def add_g1 (chk : Bool) (c : LoopCtx) (i : Int) (r : Gej) : Option Gej :=
  if i < c.bits_ng_1 then do
    let n ← aget 129 c.wnaf_ng_1 i
    if n != 0 then do
      let tmpa ← table_get_ge_storage chk pre_g n WINDOW_G
      gej_add_zinv_var chk r tmpa c.Z
    else pure r
  else pure r

def add_g128 (chk : Bool) (c : LoopCtx) (i : Int) (r : Gej) : Option Gej :=
  if i < c.bits_ng_128 then do
    let n ← aget 129 c.wnaf_ng_128 i
    if n != 0 then do
      let tmpa ← table_get_ge_storage chk pre_g_128 n WINDOW_G
      gej_add_zinv_var chk r tmpa c.Z
    else pure r
  else pure r

def strauss_step (chk : Bool) (c : LoopCtx) (i : Int) (r : Gej) : Option Gej := do
  let (r, _) ← gej_double_var chk r none
  let r ← if 0 < c.no then do
      let r ← add_a1 chk c i r
      add_al chk c i r
    else pure r
  let r ← add_g1 chk c i r
  add_g128 chk c i r

def strauss_loop (chk : Bool) (c : LoopCtx) : Nat → Gej → Option Gej
  | 0, r => pure r
  | k + 1, r => do
    let r ← strauss_step chk c k r
    strauss_loop chk c k r

def beta_loop (chk : Bool) (pre_a : List Ge) : Nat → Nat → List Fe → Option (List Fe)
  | 0, _, aux => pure aux
  | fuel + 1, j, aux =>
    if j < TABLE_SIZE WINDOW_A then do
      let p ← lget pre_a j
      let x ← fe_mul chk p.x const_beta
      let aux ← lset aux j x
      beta_loop chk pre_a fuel (j + 1) aux
    else pure aux

def max_bits (b x : Int) : Int := if x > b then x else b

def prep_a (chk : Bool) (pre_a0 : List Ge) (aux0 : List Fe) (ps0 : PointState) (a : Gej) (na : Sc) :
    Option (Nat × PointState × List Ge × List Fe × Fe × Int) := do
  let (na_1, na_lam) ← split_lambda chk na
  let (w1, b1) ← ecmult_wnaf_small chk ps0.wnaf_na_1 129 na_1 WINDOW_A
  let (wl, bl) ← ecmult_wnaf_small chk ps0.wnaf_na_lam 129 na_lam WINDOW_A
  vcheck chk (decide (b1 ≤ 129))
  vcheck chk (decide (bl ≤ 129))
  let bits := max_bits (max_bits 0 b1) bl
  let (pre_a, aux, Z) ← odd_multiples_table chk (TABLE_SIZE WINDOW_A) pre_a0 aux0 a
  pure (1, (⟨w1, wl, b1, bl⟩ : PointState), pre_a, aux, Z, bits)

def strauss_tables (chk : Bool) (no : Nat) (pre_a : List Ge) (aux : List Fe) : Option (List Ge × List Fe) := do
  let pre_a ← if no != 0 then ge_table_set_globalz chk pre_a aux else pure pre_a
  let aux ← if 0 < no then beta_loop chk pre_a (TABLE_SIZE WINDOW_A) 0 aux else pure aux
  pure (pre_a, aux)

def strauss_g (chk : Bool) (no : Nat) (ps : PointState) (pre_a : List Ge) (aux : List Fe) (Z : Fe) (bits : Int)
    (ng : Sc) : Option Gej := do
  let (ng_1, ng_128) ← split_128 chk ng
  let (wg1, bg1) ← ecmult_wnaf chk (fun _ => 0) 129 ng_1 WINDOW_G
  let (wg128, bg128) ← ecmult_wnaf chk (fun _ => 0) 129 ng_128 WINDOW_G
  let bits := max_bits (max_bits bits bg1) bg128
  let r ← gej_set_infinity chk
  let r ← strauss_loop chk ⟨no, pre_a, aux, ps, wg1, wg128, bg1, bg128, Z⟩ bits.toNat r
  let inf ← gej_is_infinity chk r
  if inf == 0 then do
    let z ← fe_mul chk r.z Z
    pure { r with z := z }
  else pure r

def strauss_wnaf (chk : Bool) (pre_a0 : List Ge) (aux0 : List Fe) (ps0 : PointState) (a : Gej) (na ng : Sc) :
    Option Gej := do
  let Z ← fe_set_int chk 1
  let nz ← is_zero chk na
  let skip ← if nz then pure true else do
      let inf ← gej_is_infinity chk a
      pure (inf != 0)
  let (no, ps, pre_a, aux, Z, bits) ← if skip then pure (0, ps0, pre_a0, aux0, Z, (0 : Int))
    else prep_a chk pre_a0 aux0 ps0 a na
  let (pre_a, aux) ← strauss_tables chk no pre_a aux
  strauss_g chk no ps pre_a aux Z bits ng

def ecmult (chk : Bool) (a : Gej) (na ng : Sc) : Option Gej :=
  strauss_wnaf chk (List.replicate (TABLE_SIZE WINDOW_A) default) (List.replicate (TABLE_SIZE WINDOW_A) default)
    ⟨fun _ => 0, fun _ => 0, 0, 0⟩ a na ng

end Ecmult
