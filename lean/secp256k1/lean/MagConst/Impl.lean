import Ecmult.Impl
import Group.ConstTime
import Scalar.ConstTime
import Top.Impl

namespace MagConst

open Field Modinv Group Scalar Ecmult

def GROUP_SIZE : Nat := 5

def CTABLE : Nat := 16

def CGROUPS : Nat := 26

def const_K : Sc := ⟨0xb5c2c1dcde9798d9, 0x589ae84826ba29e4, 0xc2bdd6bf7c118d6b, 0xa4e88a7dcb13034e⟩

def S_OFFSET : Sc := ⟨0, 0, 1, 0⟩

def cmov_loop (chk : Bool) (pre : List Ge) (index : UInt32) : Nat → Nat → Ge → Option Ge
  | 0, _, r => pure r
  | fuel + 1, m, r =>
    if m < CTABLE then do
      let p ← lget pre m
      let flag : Int := if UInt32.ofNat m == index then 1 else 0
      let x ← fe_cmov chk r.x p.x flag
      let y ← fe_cmov chk r.y p.y flag
      cmov_loop chk pre index fuel (m + 1) { r with x := x, y := y }
    else pure r

def table_get_ge_const (chk : Bool) (pre : List Ge) (n : UInt32) : Option Ge := do
  let negative : UInt32 := (n >>> 4) ^^^ 1
  let index : UInt32 := ((0 - negative) ^^^ n) &&& 15
  vcheck chk (n < 32)
  vcheck chk (index < 16)
  let p0 ← lget pre 0
  let r ← ge_set_xy chk p0.x p0.y
  let r ← cmov_loop chk pre index (CTABLE - 1) 1 r
  let neg_y ← fe_negate_unchecked chk r.y 1
  let y ← fe_cmov chk r.y neg_y negative.toNat
  pure { r with y := y }

def dbl_n (chk : Bool) : Nat → Gej → Option Gej
  | 0, r => pure r
  | k + 1, r => do
    let r ← gej_double chk r
    dbl_n chk k r

def const_step (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) (group : Nat) (r : Gej) : Option Gej := do
  let bits1 ← get_bits_var chk v1 (UInt32.ofNat (group * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE)
  let bits2 ← get_bits_var chk v2 (UInt32.ofNat (group * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE)
  let t ← table_get_ge_const chk pre_a bits1
  let r ← if group == CGROUPS - 1 then gej_set_ge chk t else do
      let r ← dbl_n chk GROUP_SIZE r
      gej_add_ge chk r t
  let t ← table_get_ge_const chk pre_l bits2
  gej_add_ge chk r t

def const_loop (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) : Nat → Gej → Option Gej
  | 0, r => pure r
  | k + 1, r => do
    let r ← const_step chk pre_a pre_l v1 v2 k r
    const_loop chk pre_a pre_l v1 v2 k r

def range_check (chk : Bool) (v : Sc) : Nat → Nat → Option Unit
  | 0, _ => pure ()
  | fuel + 1, i =>
    if i < 256 then do
      let b ← get_bits_limb32 chk v (UInt32.ofNat i) 1
      vcheck chk (b == 0)
      range_check chk v fuel (i + 1)
    else pure ()

def odd_multiples_table_globalz (chk : Bool) (a : Gej) : Option (List Ge × Fe) := do
  let (pre, zr, globalz) ← odd_multiples_table chk CTABLE (List.replicate CTABLE default)
    (List.replicate CTABLE default) a
  let pre ← ge_table_set_globalz chk pre zr
  pure (pre, globalz)

def ecmult_const_gej (chk : Bool) (a : Ge) (q : Sc) : Option Gej := do
  let inf ← ge_is_infinity chk a
  if inf != 0 then gej_set_infinity chk
  else do
    let (s, _) ← Scalar.add chk q const_K
    let s ← scalar_half chk s
    let (v1, v2) ← split_lambda chk s
    let (v1, _) ← Scalar.add chk v1 S_OFFSET
    let (v2, _) ← Scalar.add chk v2 S_OFFSET
    if chk then do
      range_check chk v1 127 129
      range_check chk v2 127 129
    let r ← gej_set_ge chk a
    let (pre_a, global_z) ← odd_multiples_table_globalz chk r
    let pre_l ← pre_a.mapM (ge_mul_lambda chk)
    let r ← const_loop chk pre_a pre_l v1 v2 CGROUPS r
    let z ← fe_mul chk r.z global_z
    pure { r with z := z }

def ecmult_const_ge (chk : Bool) (a : Ge) (q : Sc) : Option Ge := do
  let rj ← ecmult_const_gej chk a q
  let (r, _) ← ge_set_gej chk rj
  pure r

def xonly_g (chk : Bool) (n : Fe) (d : Option Fe) (known : Bool) : Option (Option Fe) := do
  let g ← fe_sqr chk n
  let g ← fe_mul chk g n
  match d with
  | some d => do
    if chk then do
      let z ← fe_normalizes_to_zero chk d
      vcheck chk !z
    let b ← fe_sqr chk d
    vcheck chk (decide (B ≤ 8))
    let b ← fe_mul_int_unchecked chk b B
    let b ← fe_mul chk b d
    let g ← fe_add chk g b
    if known then pure (some g) else do
      let c ← fe_mul chk g d
      let sq ← fe_is_square_var chk c
      pure (if sq then some g else none)
  | none => do
    let g ← fe_add_int chk g B
    if known then pure (some g) else do
      let sq ← fe_is_square_var chk g
      pure (if sq then some g else none)

def ecmult_const_xonly (chk : Bool) (n : Fe) (d : Option Fe) (q : Sc) (known : Bool) : Option (Option Fe) := do
  let og ← xonly_g chk n d known
  match og with
  | none => pure none
  | some g => do
    verify_magnitude chk g 2
    let x ← fe_mul chk g n
    let y ← fe_sqr chk g
    let p ← ge_set_xy chk x y
    if chk then do
      let z ← Scalar.is_zero chk q
      vcheck chk !z
    let rj ← ecmult_const_gej chk p q
    if chk then do
      let inf ← gej_is_infinity chk rj
      vcheck chk (inf == 0)
    let i ← fe_sqr chk rj.z
    let i ← fe_mul chk i g
    let i ← match d with
      | some d => fe_mul chk i d
      | none => pure i
    let i ← fe_inv chk i
    let r ← fe_mul chk rj.x i
    pure (some r)

def ge_x_on_curve_var (chk : Bool) (x : Fe) : Option Bool := do
  fe_verify chk x
  let c ← fe_sqr chk x
  let c ← fe_mul chk c x
  let c ← fe_add_int chk c B
  fe_is_square_var chk c

def ge_x_frac_on_curve_var (chk : Bool) (xn xd : Fe) : Option Bool := do
  fe_verify chk xn
  fe_verify chk xd
  if chk then do
    let z ← fe_normalizes_to_zero_var chk xd
    vcheck chk !z
  let r ← fe_mul chk xd xn
  let t ← fe_sqr chk xn
  let r ← fe_mul chk r t
  let t ← fe_sqr chk xd
  let t ← fe_sqr chk t
  vcheck chk (decide (B ≤ 31))
  let t ← fe_mul_int_unchecked chk t B
  let r ← fe_add chk r t
  fe_is_square_var chk r

def ellswift_c1 : Fe := feConst 0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa40

def ellswift_c2 : Fe := feConst 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee

def ellswift_c3 : Fe := feConst 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ef

def ellswift_c4 : Fe := feConst 0x851695d49a83f8ef919bb86153cbcb16630fb68aed0a766a3ec693d68e6afa41

def frac_x2 (chk : Bool) (u1 s g p : Fe) : Option (Fe × Fe) := do
  let l ← fe_mul chk ellswift_c1 s
  let n ← fe_mul chk ellswift_c2 g
  let n ← fe_add chk n l
  let n ← fe_mul chk n u1
  let ok ← ge_x_frac_on_curve_var chk n p
  if ok then pure (n, p) else do
    let l ← fe_mul chk p u1
    let n ← fe_add chk n l
    let xn ← fe_negate_unchecked chk n 2
    if chk then do
      let v ← ge_x_frac_on_curve_var chk xn p
      vcheck chk v
    pure (xn, p)

def frac_tail (chk : Bool) (u1 l g s p : Fe) : Option (Fe × Fe) := do
  let d ← fe_mul chk s l
  let d ← fe_mul_int_unchecked chk d 3
  let l ← fe_sqr chk p
  let l ← fe_negate_unchecked chk l 1
  let n ← fe_mul chk d u1
  let n ← fe_add chk n l
  let ok ← ge_x_frac_on_curve_var chk n d
  if ok then pure (n, d) else frac_x2 chk u1 s g p

def xswiftec_frac_var (chk : Bool) (u t : Fe) : Option (Fe × Fe) := do
  let zu ← fe_normalizes_to_zero_var chk u
  let u1 := if zu then fe_one else u
  let s ← fe_sqr chk t
  let zt ← fe_normalizes_to_zero_var chk t
  let s := if zt then fe_one else s
  let l ← fe_sqr chk u1
  let g ← fe_mul chk l u1
  let g ← fe_add_int chk g B
  let p ← fe_add chk g s
  let zp ← fe_normalizes_to_zero_var chk p
  if zp then do
      let s ← fe_mul_int_unchecked chk s 4
      let p ← fe_add chk g s
      frac_tail chk u1 l g s p
  else frac_tail chk u1 l g s p

def xswiftec_var (chk : Bool) (u t : Fe) : Option Fe := do
  let (xn, xd) ← xswiftec_frac_var chk u t
  let xd ← fe_inv_var chk Top.fuel xd
  fe_mul chk xn xd

def swiftec_var (chk : Bool) (u t : Fe) : Option Ge := do
  let x ← xswiftec_var chk u t
  let o ← fe_is_odd chk t
  let (p, _) ← ge_set_xo_var chk x (o.toNat : Int)
  pure p

def ellswift_decode (chk : Bool) (ell64 : List UInt8) : Option (Int × List UInt8) := do
  let u ← fe_set_b32_mod chk (Top.at32 ell64 0)
  let t ← fe_set_b32_mod chk (Top.at32 ell64 32)
  let t ← fe_normalize_var chk t
  let p ← swiftec_var chk u t
  let d ← Top.pubkey_save chk p
  pure (1, d)

def inv_tail (chk : Bool) (s v u : Fe) (c : Int) : Option (Option Fe) := do
  let (m, ret) ← fe_sqrt chk s
  if chk then vcheck chk ret
  let m ← if c % 8 % 2 = c % 8 / 4 % 2 then fe_negate_unchecked chk m 1 else pure m
  let u ← fe_mul chk u (if c % 2 == 1 then ellswift_c4 else ellswift_c3)
  let u ← fe_add chk u v
  let t ← fe_mul chk m u
  pure (some t)

def xswiftec_inv_var (chk : Bool) (x_in u_in : Fe) (c : Int) : Option (Option Fe) := do
  let x ← fe_normalize_weak chk x_in
  let u ← fe_normalize_weak chk u_in
  vcheck chk (decide (c ≥ 0 ∧ c < 8))
  if chk then do
    let on ← ge_x_on_curve_var chk x
    vcheck chk on
  if c % 4 / 2 == 0 then do
    let m ← fe_add chk x u
    let m ← fe_negate_unchecked chk m 2
    let on ← ge_x_on_curve_var chk m
    if on then return none
    let s ← fe_sqr chk m
    let s ← fe_negate_unchecked chk s 1
    let m ← fe_mul chk u x
    let s ← fe_add chk s m
    if chk then do
      let z ← fe_normalizes_to_zero_var chk s
      vcheck chk !z
    let g ← fe_sqr chk u
    let g ← fe_mul chk g u
    let g ← fe_add_int chk g B
    let m ← fe_mul chk s g
    let sq ← fe_is_square_var chk m
    if !sq then return none
    let s ← fe_inv_var chk Top.fuel s
    let s ← fe_mul chk s g
    inv_tail chk s x u c
  else do
    let m ← fe_negate_unchecked chk u 1
    let s ← fe_add chk m x
    let sq ← fe_is_square_var chk s
    if !sq then return none
    let g ← fe_sqr chk u
    let q ← fe_mul chk s g
    let q ← fe_mul_int_unchecked chk q 3
    let g ← fe_mul chk g u
    let g ← fe_mul_int_unchecked chk g 4
    let g ← fe_add_int chk g (4 * B)
    let q ← fe_add chk q g
    let q ← fe_mul chk q s
    let q ← fe_negate_unchecked chk q 1
    let sq ← fe_is_square_var chk q
    if !sq then return none
    let (r, ret) ← fe_sqrt chk q
    if chk then vcheck chk ret
    let rz ← if c % 2 == 1 then fe_normalizes_to_zero_var chk r else pure false
    if rz then return none
    let sz ← fe_normalizes_to_zero_var chk s
    if sz then return none
    let v ← fe_inv_var chk Top.fuel s
    let v ← fe_mul chk v r
    let v ← fe_add chk v m
    let v ← fe_half chk v
    inv_tail chk s v u c

def xelligatorswift_loop (chk : Bool) (x : Fe) : List (Int × (Nat → UInt8)) → Option (Option (Fe × Fe))
  | [] => pure none
  | (branch, u32) :: rest => do
    let u ← fe_set_b32_mod chk u32
    if chk then do
      let z ← fe_normalizes_to_zero_var chk u
      vcheck chk !z
    let r ← xswiftec_inv_var chk x u branch
    match r with
    | some t => pure (some (u, t))
    | none => xelligatorswift_loop chk x rest

def elligatorswift_var (chk : Bool) (p : Ge) (cands : List (Int × (Nat → UInt8))) : Option (Option (Fe × Fe)) := do
  let r ← xelligatorswift_loop chk p.x cands
  match r with
  | none => pure none
  | some (u, t) => do
    let t ← fe_normalize_var chk t
    let ot ← fe_is_odd chk t
    let oy ← fe_is_odd chk p.y
    if ot != oy then do
      let t ← fe_negate_unchecked chk t 1
      let t ← fe_normalize_var chk t
      pure (some (u, t))
    else pure (some (u, t))

def ellswift_xdh_x (chk : Bool) (ell_a64 ell_b64 seckey32 : List UInt8) (party : Int) :
    Option (List UInt8 × Bool) := do
  let theirs := if party != 0 then ell_a64 else ell_b64
  let u ← fe_set_b32_mod chk (Top.at32 theirs 0)
  let t ← fe_set_b32_mod chk (Top.at32 theirs 32)
  let (xn, xd) ← xswiftec_frac_var chk u t
  let (s, valid) ← Scalar.set_b32_seckey chk (Top.at32 seckey32 0)
  let s ← scalar_cmov chk s Top.scalar_one (if valid then 0 else 1)
  let r ← ecmult_const_xonly chk xn (some xd) s true
  let px ← r
  let px ← fe_normalize chk px
  let sx ← fe_get_b32 chk px
  pure (sx, valid)

def recover_tail (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (sigr sigs message : Sc) (recid : Int)
    (fx : Fe) : Option (Option Ge) := do
  let (x, ok) ← ge_set_xo_var chk fx (recid % 2)
  if ok == 0 then return none
  let xj ← gej_set_ge chk x
  let rn ← Scalar.inverse_var chk Top.fuel sigr
  let u1 ← Scalar.mul chk rn message
  let u1 ← Scalar.negate chk u1
  let u2 ← Scalar.mul chk rn sigs
  let qj ← ecm chk xj u2 u1
  let (pk, qj) ← ge_set_gej_var chk Top.fuel qj
  let inf ← gej_is_infinity chk qj
  pure (if inf != 0 then none else some pk)

def ecdsa_sig_recover (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (sigr sigs message : Sc)
    (recid : Int) : Option (Option Ge) := do
  let zr ← Scalar.is_zero chk sigr
  if zr then return none
  let zs ← Scalar.is_zero chk sigs
  if zs then return none
  let brx ← Scalar.get_b32 chk sigr
  let (fx, r) ← fe_set_b32_limit chk Top.feU (Top.at32 brx 0)
  vcheck chk r
  if recid % 4 / 2 != 0 then do
    let c ← fe_cmp_var chk fx Top.const_p_minus_order
    if c ≥ 0 then return none
    let fx ← fe_add chk fx Top.const_order_as_fe
    recover_tail chk ecm sigr sigs message recid fx
  else recover_tail chk ecm sigr sigs message recid fx

def zeros65 : List UInt8 := List.replicate 65 0

def recoverable_signature_parse_compact (chk : Bool) (input64 : List UInt8) (recid : Int) :
    Option (Int × List UInt8) := do
  if !(decide (0 ≤ recid ∧ recid ≤ 3)) then none
  let (r, o1) ← Scalar.set_b32 chk (Top.at32 input64 0)
  let (s, o2) ← Scalar.set_b32 chk (Top.at32 input64 32)
  if o1 == 0 && o2 == 0 then pure (1, Top.signature_save r s ++ [UInt8.ofNat recid.toNat])
  else pure (0, zeros65)

def ecdsa_recover (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej) (sig msghash32 : List UInt8) :
    Option (Int × List UInt8) := do
  let (r, s) := Top.signature_load sig
  let recid : Int := (sig.getD 64 0).toNat
  vcheck chk (decide (0 ≤ recid ∧ recid < 4))
  let (m, _) ← Scalar.set_b32 chk (Top.at32 msghash32 0)
  let q ← ecdsa_sig_recover chk ecm r s m recid
  match q with
  | some q => do
    let d ← Top.pubkey_save chk q
    pure (1, d)
  | none => pure (0, Top.zeros64)

end MagConst
