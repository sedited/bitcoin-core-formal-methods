import Divsteps.Impl

namespace Modinv

open Divsteps

structure S62 where
  v0 : Int64
  v1 : Int64
  v2 : Int64
  v3 : Int64
  v4 : Int64

structure ModInfo where
  modulus : S62
  modulus_inv62 : UInt64

def val (x : S62) : Int :=
  x.v0.toInt + 2 ^ 62 * x.v1.toInt + 2 ^ 124 * x.v2.toInt + 2 ^ 186 * x.v3.toInt + 2 ^ 248 * x.v4.toInt

def vcheck (chk b : Bool) : Option Unit :=
  if chk && !b then none else some ()

def INT128_MIN : Int := -2 ^ 127
def INT128_MAX : Int := 2 ^ 127 - 1

def i128 (x : Int) : Option Int :=
  if INT128_MIN ≤ x ∧ x ≤ INT128_MAX then some x else none

def i64 (x : Int) : Option Int64 :=
  if -2 ^ 63 ≤ x ∧ x < 2 ^ 63 then some (Int64.ofInt x) else none

def add64 (a b : Int64) : Option Int64 := i64 (a.toInt + b.toInt)

def sub64 (a b : Int64) : Option Int64 := i64 (a.toInt - b.toInt)

def i128_mul (a b : Int64) : Option Int :=
  i128 (a.toInt * b.toInt)

def i128_accum_mul (chk : Bool) (r : Int) (a b : Int64) : Option Int := do
  let ab ← i128 (a.toInt * b.toInt)
  vcheck chk (if 0 ≤ ab then r ≤ INT128_MAX - ab else INT128_MIN - ab ≤ r)
  i128 (r + ab)

def i128_rshift (chk : Bool) (r : Int) (n : Nat) : Option Int := do
  vcheck chk (n < 128)
  pure (r >>> n)

def i128_to_u64 (a : Int) : UInt64 := UInt64.ofInt a

def i128_to_i64 (chk : Bool) (a : Int) : Option Int64 := do
  vcheck chk (-2 ^ 63 ≤ a && a ≤ 2 ^ 63 - 1)
  pure (Int64.ofInt a)

def abs64 (chk : Bool) (v : Int64) : Option Int64 := do
  vcheck chk (decide (v.toInt > -2 ^ 63))
  if v < 0 then sub64 0 v else pure v

def i128_det (chk : Bool) (a b c d : Int64) : Option Int := do
  let ad := a.toInt * d.toInt
  let bc := b.toInt * c.toInt
  vcheck chk (if 0 ≤ bc then INT128_MIN + bc ≤ ad else ad ≤ INT128_MAX + bc)
  i128 (ad - bc)

def det_check_pow2 (chk : Bool) (t : Trans) (n : Nat) : Option Bool := do
  let a ← i128_det chk t.u t.v t.q t.r
  vcheck chk (n < 127)
  pure (a == 2 ^ n)

def update_fg_62 (chk : Bool) (f g : S62) (t : Trans) : Option (S62 × S62) := do
  let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
  let f0 := f.v0
  let f1 := f.v1
  let f2 := f.v2
  let f3 := f.v3
  let f4 := f.v4
  let g0 := g.v0
  let g1 := g.v1
  let g2 := g.v2
  let g3 := g.v3
  let g4 := g.v4
  let u := t.u
  let v := t.v
  let q := t.q
  let r := t.r
  let cf ← i128_mul u f0
  let cf ← i128_accum_mul chk cf v g0
  let cg ← i128_mul q f0
  let cg ← i128_accum_mul chk cg r g0
  vcheck chk ((i128_to_u64 cf &&& M62) == 0)
  let cf ← i128_rshift chk cf 62
  vcheck chk ((i128_to_u64 cg &&& M62) == 0)
  let cg ← i128_rshift chk cg 62
  let cf ← i128_accum_mul chk cf u f1
  let cf ← i128_accum_mul chk cf v g1
  let cg ← i128_accum_mul chk cg q f1
  let cg ← i128_accum_mul chk cg r g1
  let fv0 := (i128_to_u64 cf &&& M62).toInt64
  let cf ← i128_rshift chk cf 62
  let gv0 := (i128_to_u64 cg &&& M62).toInt64
  let cg ← i128_rshift chk cg 62
  let cf ← i128_accum_mul chk cf u f2
  let cf ← i128_accum_mul chk cf v g2
  let cg ← i128_accum_mul chk cg q f2
  let cg ← i128_accum_mul chk cg r g2
  let fv1 := (i128_to_u64 cf &&& M62).toInt64
  let cf ← i128_rshift chk cf 62
  let gv1 := (i128_to_u64 cg &&& M62).toInt64
  let cg ← i128_rshift chk cg 62
  let cf ← i128_accum_mul chk cf u f3
  let cf ← i128_accum_mul chk cf v g3
  let cg ← i128_accum_mul chk cg q f3
  let cg ← i128_accum_mul chk cg r g3
  let fv2 := (i128_to_u64 cf &&& M62).toInt64
  let cf ← i128_rshift chk cf 62
  let gv2 := (i128_to_u64 cg &&& M62).toInt64
  let cg ← i128_rshift chk cg 62
  let cf ← i128_accum_mul chk cf u f4
  let cf ← i128_accum_mul chk cf v g4
  let cg ← i128_accum_mul chk cg q f4
  let cg ← i128_accum_mul chk cg r g4
  let fv3 := (i128_to_u64 cf &&& M62).toInt64
  let cf ← i128_rshift chk cf 62
  let gv3 := (i128_to_u64 cg &&& M62).toInt64
  let cg ← i128_rshift chk cg 62
  let fv4 ← i128_to_i64 chk cf
  let gv4 ← i128_to_i64 chk cg
  pure (⟨fv0, fv1, fv2, fv3, fv4⟩, ⟨gv0, gv1, gv2, gv3, gv4⟩)

def update_de_62 (chk : Bool) (d e : S62) (t : Trans) (mi : ModInfo) : Option (S62 × S62) := do
  let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
  let d0 := d.v0
  let d1 := d.v1
  let d2 := d.v2
  let d3 := d.v3
  let d4 := d.v4
  let e0 := e.v0
  let e1 := e.v1
  let e2 := e.v2
  let e3 := e.v3
  let e4 := e.v4
  let u := t.u
  let v := t.v
  let q := t.q
  let r := t.r
  vcheck chk (decide (val d > -2 * val mi.modulus))
  vcheck chk (decide (val d < val mi.modulus))
  vcheck chk (decide (val e > -2 * val mi.modulus))
  vcheck chk (decide (val e < val mi.modulus))
  let au ← abs64 chk u
  let av ← abs64 chk v
  let bu ← sub64 ((1 : Int64) <<< 62) av
  vcheck chk (au ≤ bu)
  let aq ← abs64 chk q
  let ar ← abs64 chk r
  let bq ← sub64 ((1 : Int64) <<< 62) ar
  vcheck chk (aq ≤ bq)
  let sd := d4 >>> 63
  let se := e4 >>> 63
  let md ← add64 (u &&& sd) (v &&& se)
  let me ← add64 (q &&& sd) (r &&& se)
  let cd ← i128_mul u d0
  let cd ← i128_accum_mul chk cd v e0
  let ce ← i128_mul q d0
  let ce ← i128_accum_mul chk ce r e0
  let md := (md.toUInt64 - ((mi.modulus_inv62 * i128_to_u64 cd + md.toUInt64) &&& M62)).toInt64
  let me := (me.toUInt64 - ((mi.modulus_inv62 * i128_to_u64 ce + me.toUInt64) &&& M62)).toInt64
  let cd ← i128_accum_mul chk cd mi.modulus.v0 md
  let ce ← i128_accum_mul chk ce mi.modulus.v0 me
  vcheck chk ((i128_to_u64 cd &&& M62) == 0)
  let cd ← i128_rshift chk cd 62
  vcheck chk ((i128_to_u64 ce &&& M62) == 0)
  let ce ← i128_rshift chk ce 62
  let cd ← i128_accum_mul chk cd u d1
  let cd ← i128_accum_mul chk cd v e1
  let ce ← i128_accum_mul chk ce q d1
  let ce ← i128_accum_mul chk ce r e1
  let (cd, ce) ← (if mi.modulus.v1 != 0 then do
      let cd ← i128_accum_mul chk cd mi.modulus.v1 md
      let ce ← i128_accum_mul chk ce mi.modulus.v1 me
      pure (cd, ce)
    else pure (cd, ce) : Option (Int × Int))
  let dv0 := (i128_to_u64 cd &&& M62).toInt64
  let cd ← i128_rshift chk cd 62
  let ev0 := (i128_to_u64 ce &&& M62).toInt64
  let ce ← i128_rshift chk ce 62
  let cd ← i128_accum_mul chk cd u d2
  let cd ← i128_accum_mul chk cd v e2
  let ce ← i128_accum_mul chk ce q d2
  let ce ← i128_accum_mul chk ce r e2
  let (cd, ce) ← (if mi.modulus.v2 != 0 then do
      let cd ← i128_accum_mul chk cd mi.modulus.v2 md
      let ce ← i128_accum_mul chk ce mi.modulus.v2 me
      pure (cd, ce)
    else pure (cd, ce) : Option (Int × Int))
  let dv1 := (i128_to_u64 cd &&& M62).toInt64
  let cd ← i128_rshift chk cd 62
  let ev1 := (i128_to_u64 ce &&& M62).toInt64
  let ce ← i128_rshift chk ce 62
  let cd ← i128_accum_mul chk cd u d3
  let cd ← i128_accum_mul chk cd v e3
  let ce ← i128_accum_mul chk ce q d3
  let ce ← i128_accum_mul chk ce r e3
  let (cd, ce) ← (if mi.modulus.v3 != 0 then do
      let cd ← i128_accum_mul chk cd mi.modulus.v3 md
      let ce ← i128_accum_mul chk ce mi.modulus.v3 me
      pure (cd, ce)
    else pure (cd, ce) : Option (Int × Int))
  let dv2 := (i128_to_u64 cd &&& M62).toInt64
  let cd ← i128_rshift chk cd 62
  let ev2 := (i128_to_u64 ce &&& M62).toInt64
  let ce ← i128_rshift chk ce 62
  let cd ← i128_accum_mul chk cd u d4
  let cd ← i128_accum_mul chk cd v e4
  let ce ← i128_accum_mul chk ce q d4
  let ce ← i128_accum_mul chk ce r e4
  let cd ← i128_accum_mul chk cd mi.modulus.v4 md
  let ce ← i128_accum_mul chk ce mi.modulus.v4 me
  let dv3 := (i128_to_u64 cd &&& M62).toInt64
  let cd ← i128_rshift chk cd 62
  let ev3 := (i128_to_u64 ce &&& M62).toInt64
  let ce ← i128_rshift chk ce 62
  let dv4 ← i128_to_i64 chk cd
  let ev4 ← i128_to_i64 chk ce
  let d' : S62 := ⟨dv0, dv1, dv2, dv3, dv4⟩
  let e' : S62 := ⟨ev0, ev1, ev2, ev3, ev4⟩
  vcheck chk (decide (val d' > -2 * val mi.modulus))
  vcheck chk (decide (val d' < val mi.modulus))
  vcheck chk (decide (val e' > -2 * val mi.modulus))
  vcheck chk (decide (val e' < val mi.modulus))
  pure (d', e')

def normalize_62 (chk : Bool) (r : S62) (sign : Int64) (mi : ModInfo) : Option S62 := do
  let M62 : Int64 := ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64
  let r0 := r.v0
  let r1 := r.v1
  let r2 := r.v2
  let r3 := r.v3
  let r4 := r.v4
  vcheck chk (decide (r.v0 ≥ -M62))
  vcheck chk (decide (r.v0 ≤ M62))
  vcheck chk (decide (r.v1 ≥ -M62))
  vcheck chk (decide (r.v1 ≤ M62))
  vcheck chk (decide (r.v2 ≥ -M62))
  vcheck chk (decide (r.v2 ≤ M62))
  vcheck chk (decide (r.v3 ≥ -M62))
  vcheck chk (decide (r.v3 ≤ M62))
  vcheck chk (decide (r.v4 ≥ -M62))
  vcheck chk (decide (r.v4 ≤ M62))
  vcheck chk (decide (val r > -2 * val mi.modulus))
  vcheck chk (decide (val r < val mi.modulus))
  let vcond_add := r4 >>> 63
  let r0 ← add64 r0 (mi.modulus.v0 &&& vcond_add)
  let r1 ← add64 r1 (mi.modulus.v1 &&& vcond_add)
  let r2 ← add64 r2 (mi.modulus.v2 &&& vcond_add)
  let r3 ← add64 r3 (mi.modulus.v3 &&& vcond_add)
  let r4 ← add64 r4 (mi.modulus.v4 &&& vcond_add)
  let vcond_negate := sign >>> 63
  let cond_negate := vcond_negate
  let r0 ← sub64 (r0 ^^^ cond_negate) cond_negate
  let r1 ← sub64 (r1 ^^^ cond_negate) cond_negate
  let r2 ← sub64 (r2 ^^^ cond_negate) cond_negate
  let r3 ← sub64 (r3 ^^^ cond_negate) cond_negate
  let r4 ← sub64 (r4 ^^^ cond_negate) cond_negate
  let r1 ← add64 r1 (r0 >>> 62)
  let r0 := r0 &&& M62
  let r2 ← add64 r2 (r1 >>> 62)
  let r1 := r1 &&& M62
  let r3 ← add64 r3 (r2 >>> 62)
  let r2 := r2 &&& M62
  let r4 ← add64 r4 (r3 >>> 62)
  let r3 := r3 &&& M62
  let vcond_add := r4 >>> 63
  let r0 ← add64 r0 (mi.modulus.v0 &&& vcond_add)
  let r1 ← add64 r1 (mi.modulus.v1 &&& vcond_add)
  let r2 ← add64 r2 (mi.modulus.v2 &&& vcond_add)
  let r3 ← add64 r3 (mi.modulus.v3 &&& vcond_add)
  let r4 ← add64 r4 (mi.modulus.v4 &&& vcond_add)
  let r1 ← add64 r1 (r0 >>> 62)
  let r0 := r0 &&& M62
  let r2 ← add64 r2 (r1 >>> 62)
  let r1 := r1 &&& M62
  let r3 ← add64 r3 (r2 >>> 62)
  let r2 := r2 &&& M62
  let r4 ← add64 r4 (r3 >>> 62)
  let r3 := r3 &&& M62
  let r' : S62 := ⟨r0, r1, r2, r3, r4⟩
  vcheck chk (r0 >>> 62 == 0)
  vcheck chk (r1 >>> 62 == 0)
  vcheck chk (r2 >>> 62 == 0)
  vcheck chk (r3 >>> 62 == 0)
  vcheck chk (r4 >>> 62 == 0)
  vcheck chk (decide (val r' ≥ 0))
  vcheck chk (decide (val r' < val mi.modulus))
  pure r'

def dstep (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) : Option St := do
  vcheck chk (s.f &&& 1 == 1)
  vcheck chk (s.u * f0 + s.v * g0 == s.f <<< UInt64.ofNat i)
  vcheck chk (s.q * f0 + s.r * g0 == s.g <<< UInt64.ofNat i)
  let s := step s
  vcheck chk (decide (-591 ≤ s.zeta) && decide (s.zeta ≤ 591))
  pure s

def loop_59 (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) : Option St :=
  if i < 62 then (dstep chk f0 g0 i s).bind (loop_59 chk f0 g0 (i + 1)) else some s
termination_by 62 - i

def divsteps_59 (chk : Bool) (zeta : Int64) (f0 g0 : UInt64) : Option (Int64 × Trans) := do
  let s ← loop_59 chk f0 g0 3 (init zeta f0 g0)
  let t : Trans := ⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩
  if chk then
    let ok ← det_check_pow2 chk t 65
    vcheck chk ok
  pure (s.zeta, t)

structure DState where
  zeta : Int64
  d : S62
  e : S62
  f : S62
  g : S62

def batch (chk : Bool) (mi : ModInfo) (s : DState) : Option DState := do
  let (zeta, t) ← divsteps_59 chk s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64
  let (d, e) ← update_de_62 chk s.d s.e t mi
  vcheck chk (decide (val s.f > -val mi.modulus))
  vcheck chk (decide (val s.f ≤ val mi.modulus))
  vcheck chk (decide (val s.g > -val mi.modulus))
  vcheck chk (decide (val s.g < val mi.modulus))
  let (f, g) ← update_fg_62 chk s.f s.g t
  vcheck chk (decide (val f > -val mi.modulus))
  vcheck chk (decide (val f ≤ val mi.modulus))
  vcheck chk (decide (val g > -val mi.modulus))
  vcheck chk (decide (val g < val mi.modulus))
  pure ⟨zeta, d, e, f, g⟩

def loop (chk : Bool) (mi : ModInfo) (i : Nat) (s : DState) : Option DState :=
  if i < 10 then (batch chk mi s).bind (loop chk mi (i + 1)) else some s
termination_by 10 - i

def modinv64 (chk : Bool) (x : S62) (mi : ModInfo) : Option S62 := do
  let d : S62 := ⟨0, 0, 0, 0, 0⟩
  let e : S62 := ⟨1, 0, 0, 0, 0⟩
  let f := mi.modulus
  let g := x
  let zeta : Int64 := -1
  let s ← loop chk mi 0 ⟨zeta, d, e, f, g⟩
  vcheck chk (decide (val s.g = 0))
  vcheck chk (decide (val s.f = -1) || decide (val s.f = 1) ||
    (decide (val x = 0) && decide (val s.d = 0) && decide (val s.f = val mi.modulus)))
  normalize_62 chk s.d s.f.v4 mi

end Modinv
