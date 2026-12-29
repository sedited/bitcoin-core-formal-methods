import Group.Impl
import Group.ConstTime
import Scalar.ConstTime
import Ecmult.Impl
import Scalar.Arith

namespace MagGen

open Field Modinv Group Scalar Ecmult

def gejDefault : Gej := ⟨default, default, default, 0⟩

def ge_const_g : Ge :=
  ⟨feConst 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    feConst 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8, 0⟩

def gej_add_var_impl (chk : Bool) (a b : Gej) : Option Gej := do
  if a.infinity != 0 then return b
  if b.infinity != 0 then return a
  let z22 ← fe_sqr chk b.z
  let z12 ← fe_sqr chk a.z
  let u1 ← fe_mul chk a.x z22
  let u2 ← fe_mul chk b.x z12
  let s1 ← fe_mul chk a.y z22
  let s1 ← fe_mul chk s1 b.z
  let s2 ← fe_mul chk b.y z12
  let s2 ← fe_mul chk s2 a.z
  let h ← fe_negate_unchecked chk u1 1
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
    let t ← fe_mul chk h b.z
    let rz ← fe_mul chk a.z t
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

def gej_add_var (chk : Bool) (a b : Gej) : Option Gej := do
  gej_verify chk a
  gej_verify chk b
  let r ← gej_add_var_impl chk a b
  gej_verify chk r
  pure r

def ge_storage_cmov (chk : Bool) (r a : GeSt) (flag : Int) : Option GeSt := do
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  let x ← storage_cmov chk r.x a.x flag
  let y ← storage_cmov chk r.y a.y flag
  pure ⟨x, y⟩

def scalar_one : Sc := ⟨1, 0, 0, 0⟩

def COMB_BLOCKS : Nat := 43
def COMB_TEETH : Nat := 6
def COMB_RANGE : Nat := 256
def COMB_SPACING : Nat := (COMB_RANGE + COMB_BLOCKS * COMB_TEETH - 1) / (COMB_BLOCKS * COMB_TEETH)
def COMB_BITS : Nat := COMB_BLOCKS * COMB_TEETH * COMB_SPACING
def COMB_POINTS : Nat := 2 ^ (COMB_TEETH - 1)

structure GenCtx where
  built : Int
  scalar_offset : Sc
  ge_offset : Ge
  proj_blind : Fe

def scalar_diff_loop (chk : Bool) : Nat → Sc → Option Sc
  | 0, d => pure d
  | k + 1, d => do
    let (d, _) ← add chk d d
    scalar_diff_loop chk k d

def scalar_diff (chk : Bool) : Option Sc := do
  let neghalf ← scalar_half chk scalar_one
  let neghalf ← negate chk neghalf
  let diff ← scalar_diff_loop chk (COMB_BITS - 1) scalar_one
  let (diff, _) ← add chk diff neghalf
  pure diff

def rotr32 (x by_ : UInt32) : UInt32 := (x >>> (by_ &&& 31)) ||| (x <<< ((0 - by_) &&& 31))

def recode_loop (chk : Bool) (d : Sc) : Nat → Nat → List UInt32 → Option (List UInt32)
  | 0, _, rec => pure rec
  | k + 1, i, rec =>
    if i < 8 ∧ i < (COMB_BITS + 31) / 32 then do
      let v ← get_bits_limb32 chk d (UInt32.ofNat (32 * i)) 32
      let rec ← lset rec i v
      recode_loop chk d k (i + 1) rec
    else pure rec

def tooth_loop (recoded : List UInt32) : Nat → UInt32 → UInt32 → UInt32 → Option (UInt32 × UInt32)
  | 0, _, bits, bit_pos => pure (bits, bit_pos)
  | k + 1, tooth, bits, bit_pos =>
    if tooth < COMB_TEETH.toUInt32 then do
      let w ← lget recoded ((bit_pos >>> 5).toNat : Int)
      let bitdata := rotr32 w (bit_pos &&& 0x1f)
      if tooth.toNat < 31 then do
        let vmask : UInt32 := ~~~((1 : UInt32) <<< tooth)
        let bits := bits &&& vmask
        let bits := bits ^^^ (bitdata <<< tooth)
        tooth_loop recoded k (tooth + 1) bits (bit_pos + COMB_SPACING.toUInt32)
      else none
    else pure (bits, bit_pos)

def cmov_loop (chk : Bool) (tab : List GeSt) (abs : UInt32) : Nat → Nat → GeSt → Option GeSt
  | 0, _, adds => pure adds
  | k + 1, index, adds =>
    if index < COMB_POINTS then do
      let e ← lget tab (index : Int)
      let adds ← ge_storage_cmov chk adds e (if index.toUInt32 == abs then 1 else 0)
      cmov_loop chk tab abs k (index + 1) adds
    else pure adds

structure CombSt where
  first : Bool
  r : Gej
  adds : GeSt

def comb_block (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) (block : Nat)
    (st : CombSt) (bit_pos : UInt32) : Option (CombSt × UInt32) := do
  let (bits, bit_pos) ← tooth_loop recoded COMB_TEETH 0 0 bit_pos
  let sign := (bits >>> (COMB_TEETH - 1).toUInt32) &&& 1
  let abs := (bits ^^^ (0 - sign)) &&& (COMB_POINTS - 1).toUInt32
  vcheck chk (sign == 0 || sign == 1)
  vcheck chk (decide (abs.toNat < COMB_POINTS))
  let tab ← prec[block]?
  let adds ← cmov_loop chk tab abs COMB_POINTS 0 st.adds
  let add ← ge_from_storage chk adds
  let neg ← fe_negate_unchecked chk add.y 1
  let y ← fe_cmov chk add.y neg (sign.toNat : Int)
  let add := { add with y := y }
  if st.first then do
    let r ← gej_set_ge chk add
    let r ← gej_rescale chk r ctx.proj_blind
    pure (⟨false, r, adds⟩, bit_pos)
  else do
    let r ← gej_add_ge chk st.r add
    pure (⟨false, r, adds⟩, bit_pos)

def block_loop (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    Nat → Nat → CombSt → UInt32 → Option CombSt
  | 0, _, st, _ => pure st
  | k + 1, block, st, bit_pos =>
    if block < COMB_BLOCKS then do
      let (st, bit_pos) ← comb_block chk prec ctx recoded block st bit_pos
      block_loop chk prec ctx recoded k (block + 1) st bit_pos
    else pure st

def comb_loop (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    Nat → UInt32 → CombSt → Option CombSt
  | 0, _, st => pure st
  | k + 1, comb_off, st => do
    let st ← block_loop chk prec ctx recoded COMB_BLOCKS 0 st comb_off
    if comb_off == 0 then pure st
    else do
      let r ← gej_double chk st.r
      comb_loop chk prec ctx recoded k (comb_off - 1) { st with r := r }

def zero_st : St := ⟨0, 0, 0, 0⟩

def ecmult_gen_gej (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (gn : Sc) : Option Gej := do
  let (d, _) ← add chk ctx.scalar_offset gn
  let recoded ← recode_loop chk d 8 0 (List.replicate ((COMB_BITS + 31) / 32) 0)
  let st ← comb_loop chk prec ctx recoded COMB_SPACING (COMB_SPACING - 1).toUInt32
    ⟨true, gejDefault, ⟨zero_st, zero_st⟩⟩
  gej_add_ge chk st.r ctx.ge_offset

def ecmult_gen_ge (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (a : Sc) : Option Ge := do
  let rj ← ecmult_gen_gej chk prec ctx a
  let (r, _) ← ge_set_gej chk rj
  pure r

def ecmult_gen_blind (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx)
    (seed : Option ((Nat → UInt8) × (Nat → UInt8))) : Option GenCtx := do
  let diff ← scalar_diff chk
  match seed with
  | none => do
    let geo ← ge_neg chk ge_const_g
    let (so, _) ← add chk scalar_one diff
    pure { ctx with ge_offset := geo, scalar_offset := so, proj_blind := fe_one }
  | some (n1, n2) => do
    let _ ← get_b32 chk ctx.scalar_offset
    let f ← fe_set_b32_mod chk n1
    let z ← fe_normalizes_to_zero chk f
    let f ← fe_cmov chk f fe_one (if z then 1 else 0)
    let ctx := { ctx with proj_blind := f }
    let (b, _) ← set_b32 chk n2
    let bz ← is_zero chk b
    let b ← scalar_cmov chk b scalar_one (if bz then 1 else 0)
    let geo ← ecmult_gen_ge chk prec ctx b
    let ctx := { ctx with ge_offset := geo }
    let b ← negate chk b
    let (so, _) ← add chk b diff
    pure { ctx with scalar_offset := so }

def ecmult_gen_context_build (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) : Option GenCtx := do
  let ctx ← ecmult_gen_blind chk prec ctx none
  pure { ctx with built := 1 }

def all_verify (chk : Bool) (a : List Gej) : Option Unit := do
  for g in a do
    gej_verify chk g
    let inf ← gej_is_infinity chk g
    vcheck chk (inf == 0)

def all_verify_var (chk : Bool) (a : List Gej) : Option Unit := do
  for g in a do
    gej_verify chk g

def ge_all_verify (chk : Bool) (r : List Ge) : Option Unit := do
  for g in r do
    ge_verify chk g

def prod_loop (chk : Bool) (a : List Gej) : Nat → Nat → List Fe → Option (List Fe)
  | 0, _, xs => pure xs
  | k + 1, i, xs =>
    if i < a.length then do
      let p ← lget xs ((i - 1 : Nat) : Int)
      let ai ← lget a (i : Int)
      let v ← fe_mul chk p ai.z
      let xs ← lset xs i v
      prod_loop chk a k (i + 1) xs
    else pure xs

def back_loop (chk : Bool) (a : List Gej) : Nat → Nat → Fe → List Fe → Option (Fe × List Fe)
  | 0, _, u, xs => pure (u, xs)
  | k + 1, i, u, xs =>
    if i > 0 then do
      let p ← lget xs ((i - 1 : Nat) : Int)
      let v ← fe_mul chk p u
      let xs ← lset xs i v
      let ai ← lget a (i : Int)
      let u ← fe_mul chk u ai.z
      back_loop chk a k (i - 1) u xs
    else pure (u, xs)

def zinv_loop (chk : Bool) (a : List Gej) (xs : List Fe) : Nat → Nat → List Ge → Option (List Ge)
  | 0, _, r => pure r
  | k + 1, i, r =>
    if i < a.length then do
      let ai ← lget a (i : Int)
      let zi ← lget xs (i : Int)
      let g ← ge_set_gej_zinv chk ai zi
      let r ← lset r i g
      zinv_loop chk a xs k (i + 1) r
    else pure r

def ge_set_all_gej_impl (chk : Bool) (a : List Gej) : Option (List Ge) := do
  let len := a.length
  if len == 0 then return []
  let a0 ← lget a 0
  let xs := (List.replicate len (default : Fe)).set 0 a0.z
  let xs ← prod_loop chk a len 1 xs
  let last ← lget xs ((len - 1 : Nat) : Int)
  let u ← fe_inv chk last
  let (u, xs) ← back_loop chk a len (len - 1) u xs
  let xs ← lset xs 0 u
  zinv_loop chk a xs len 0 (List.replicate len default)

def ge_set_all_gej (chk : Bool) (a : List Gej) : Option (List Ge) := do
  if chk then all_verify chk a
  let r ← ge_set_all_gej_impl chk a
  if chk then ge_all_verify chk r
  pure r

def var_prod_loop (chk : Bool) (a : List Gej) : Nat → Nat → Option Nat → List Ge → Option (Option Nat × List Ge)
  | 0, _, last, r => pure (last, r)
  | k + 1, i, last, r =>
    if i < a.length then do
      let ai ← lget a (i : Int)
      if ai.infinity != 0 then do
        let g ← ge_set_infinity chk
        let r ← lset r i g
        var_prod_loop chk a k (i + 1) last r
      else do
        let x ← match last with
          | none => pure ai.z
          | some l => do
            let rl ← lget r (l : Int)
            fe_mul chk rl.x ai.z
        let ri ← lget r (i : Int)
        let r ← lset r i { ri with x := x }
        var_prod_loop chk a k (i + 1) (some i) r
    else pure (last, r)

def var_back_loop (chk : Bool) (a : List Gej) : Nat → Nat → Nat → Fe → List Ge → Option (Nat × Fe × List Ge)
  | 0, _, last, u, r => pure (last, u, r)
  | k + 1, i, last, u, r =>
    if i > 0 then do
      let i := i - 1
      let ai ← lget a (i : Int)
      if ai.infinity == 0 then do
        let ri ← lget r (i : Int)
        let v ← fe_mul chk ri.x u
        let rl ← lget r (last : Int)
        let r ← lset r last { rl with x := v }
        let al ← lget a (last : Int)
        let u ← fe_mul chk u al.z
        var_back_loop chk a k i i u r
      else var_back_loop chk a k i last u r
    else pure (last, u, r)

def var_zinv_loop (chk : Bool) (a : List Gej) : Nat → Nat → List Ge → Option (List Ge)
  | 0, _, r => pure r
  | k + 1, i, r =>
    if i < a.length then do
      let ai ← lget a (i : Int)
      if ai.infinity == 0 then do
        let ri ← lget r (i : Int)
        let g ← ge_set_gej_zinv chk ai ri.x
        let r ← lset r i g
        var_zinv_loop chk a k (i + 1) r
      else var_zinv_loop chk a k (i + 1) r
    else pure r

def ge_set_all_gej_var_impl (chk : Bool) (fuel : Nat) (a : List Gej) : Option (List Ge) := do
  let len := a.length
  let (last, r) ← var_prod_loop chk a len 0 none (List.replicate len default)
  match last with
  | none => pure r
  | some l => do
    let rl ← lget r (l : Int)
    let u ← fe_inv_var chk fuel rl.x
    let (l, u, r) ← var_back_loop chk a l l l u r
    let al ← lget a (l : Int)
    vcheck chk (al.infinity == 0)
    let rl ← lget r (l : Int)
    let r ← lset r l { rl with x := u }
    var_zinv_loop chk a len 0 r

def ge_set_all_gej_var (chk : Bool) (fuel : Nat) (a : List Gej) : Option (List Ge) := do
  if chk then all_verify_var chk a
  let r ← ge_set_all_gej_var_impl chk fuel a
  if chk then ge_all_verify chk r
  pure r

def strauss_g_null (chk : Bool) (no : Nat) (ps : PointState) (pre_a : List Ge) (aux : List Fe) (Z : Fe)
    (bits : Int) : Option Gej := do
  let r ← gej_set_infinity chk
  let r ← strauss_loop chk ⟨no, pre_a, aux, ps, fun _ => 0, fun _ => 0, 0, 0, Z⟩ bits.toNat r
  let inf ← gej_is_infinity chk r
  if inf == 0 then do
    let z ← fe_mul chk r.z Z
    pure { r with z := z }
  else pure r

def ecmult_ng_null (chk : Bool) (a : Gej) (na : Sc) : Option Gej := do
  let pre_a0 : List Ge := List.replicate (TABLE_SIZE WINDOW_A) default
  let aux0 : List Fe := List.replicate (TABLE_SIZE WINDOW_A) default
  let ps0 : PointState := ⟨fun _ => 0, fun _ => 0, 0, 0⟩
  let Z ← fe_set_int chk 1
  let nz ← is_zero chk na
  let skip ← if nz then pure true else do
      let inf ← gej_is_infinity chk a
      pure (inf != 0)
  let (no, ps, pre_a, aux, Z, bits) ← if skip then pure (0, ps0, pre_a0, aux0, Z, (0 : Int))
    else prep_a chk pre_a0 aux0 ps0 a na
  let (pre_a, aux) ← strauss_tables chk no pre_a aux
  strauss_g_null chk no ps pre_a aux Z bits

def ecmult_opt (chk : Bool) (a : Gej) (na : Sc) : Option Sc → Option Gej
  | some ng => ecmult chk a na ng
  | none => ecmult_ng_null chk a na

def scalar_zero : Sc := ⟨0, 0, 0, 0⟩

def multi_loop (chk : Bool) (pts : List (Sc × Ge)) : Nat → Nat → Gej → Option Gej
  | 0, _, r => pure r
  | k + 1, i, r =>
    if i < pts.length then do
      let (sc, pt) ← pts[i]?
      let pointj ← gej_set_ge chk pt
      let tmpj ← ecmult_ng_null chk pointj sc
      let r ← gej_add_var chk r tmpj
      multi_loop chk pts k (i + 1) r
    else pure r

def ecmult_multi_simple_var (chk : Bool) (inp_g_sc : Option Sc) (pts : List (Sc × Ge)) : Option Gej := do
  let _ ← gej_set_infinity chk
  let tmpj ← gej_set_infinity chk
  let r ← ecmult_opt chk tmpj scalar_zero inp_g_sc
  multi_loop chk pts pts.length 0 r

def ecmult_multi_var_null (chk : Bool) (inp_g_sc : Option Sc) (pts : List (Sc × Ge)) : Option Gej := do
  let r ← gej_set_infinity chk
  match inp_g_sc, pts.length with
  | none, 0 => pure r
  | some g, 0 => ecmult chk r scalar_zero g
  | _, _ => ecmult_multi_simple_var chk inp_g_sc pts

def musig_effective_nonce (chk : Bool) (n0 n1 : Ge) (b : Sc) : Option Gej := do
  let tmp ← gej_set_ge chk n1
  let out ← ecmult_ng_null chk tmp b
  let (out, _) ← gej_add_ge_var chk out n0 none
  pure out

def musig_nonce_pts (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (k0 k1 : Sc) : Option (List Ge) := do
  let z0 ← is_zero chk k0
  vcheck chk !z0
  let z1 ← is_zero chk k1
  vcheck chk !z1
  let p0 ← ecmult_gen_gej chk prec ctx k0
  let p1 ← ecmult_gen_gej chk prec ctx k1
  ge_set_all_gej chk [p0, p1]

def sum_loop (chk : Bool) (nonces : List (Ge × Ge)) : Nat → Nat → Gej × Gej → Option (Gej × Gej)
  | 0, _, s => pure s
  | k + 1, i, (s0, s1) =>
    if i < nonces.length then do
      let (p0, p1) ← nonces[i]?
      let (s0, _) ← gej_add_ge_var chk s0 p0 none
      let (s1, _) ← gej_add_ge_var chk s1 p1 none
      sum_loop chk nonces k (i + 1) (s0, s1)
    else pure (s0, s1)

def musig_nonce_agg_pts (chk : Bool) (fuel : Nat) (nonces : List (Ge × Ge)) : Option (List Ge) := do
  let s0 ← gej_set_infinity chk
  let s1 ← gej_set_infinity chk
  let (s0, s1) ← sum_loop chk nonces nonces.length 0 (s0, s1)
  ge_set_all_gej_var chk fuel [s0, s1]

end MagGen
