import Modinv.Impl

namespace Modinv

open Divsteps

def ctzN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 1 then 0 else ctzN n (x / 2) + 1

def ctz64_var (chk : Bool) (x : UInt64) : Option Int := do
  vcheck chk (x != 0)
  if x = 0 then none else pure (ctzN 64 x.toNat : Int)

def i32 (x : Int) : Option Int :=
  if -2 ^ 31 ≤ x ∧ x < 2 ^ 31 then some x else none

def toI32 (x : Int64) : Int := x.toInt.bmod (2 ^ 32)

def shl64 (x : UInt64) (n : Int) : Option UInt64 :=
  if 0 ≤ n ∧ n < 64 then some (x <<< n.toNat.toUInt64) else none

def shr64 (x : UInt64) (n : Int) : Option UInt64 :=
  if 0 ≤ n ∧ n < 64 then some (x >>> n.toNat.toUInt64) else none

structure VSt where
  eta : Int64
  f : UInt64
  g : UInt64
  u : UInt64
  v : UInt64
  q : UInt64
  r : UInt64
  i : Int

def vcancel (chk : Bool) (eta : Int64) (f g u v q r : UInt64) (i : Int) : Option VSt := do
  if eta < 0 then
    let eta ← i64 (-eta.toInt)
    let tmp := f
    let f := g
    let g := -tmp
    let tmp := u
    let u := q
    let q := -tmp
    let tmp := v
    let v := r
    let r := -tmp
    let l ← i32 (toI32 eta + 1)
    let limit := if l > i then i else l
    vcheck chk (decide (limit > 0) && decide (limit ≤ 62))
    let m ← shr64 0xFFFFFFFFFFFFFFFF (64 - limit)
    let m := m &&& 63
    let w : UInt32 := ((f * g * (f * f - 2)) &&& m).toUInt32
    let g := g + f * w.toUInt64
    let q := q + u * w.toUInt64
    let r := r + v * w.toUInt64
    vcheck chk ((g &&& m) == 0)
    pure ⟨eta, f, g, u, v, q, r, i⟩
  else
    let l ← i32 (toI32 eta + 1)
    let limit := if l > i then i else l
    vcheck chk (decide (limit > 0) && decide (limit ≤ 62))
    let m ← shr64 0xFFFFFFFFFFFFFFFF (64 - limit)
    let m := m &&& 15
    let w : UInt32 := (f + (((f + 1) &&& 4) <<< 1)).toUInt32
    let w : UInt32 := ((-w).toUInt64 * g &&& m).toUInt32
    let g := g + f * w.toUInt64
    let q := q + u * w.toUInt64
    let r := r + v * w.toUInt64
    vcheck chk ((g &&& m) == 0)
    pure ⟨eta, f, g, u, v, q, r, i⟩

def vbody (chk : Bool) (f0 g0 : UInt64) (s : VSt) : Option (VSt ⊕ VSt) := do
  let sentinel ← shl64 0xFFFFFFFFFFFFFFFF s.i
  let zeros ← ctz64_var chk (s.g ||| sentinel)
  let g ← shr64 s.g zeros
  let u ← shl64 s.u zeros
  let v ← shl64 s.v zeros
  let eta ← i64 (s.eta.toInt - zeros)
  let i ← i32 (s.i - zeros)
  if i = 0 then
    return .inr ⟨eta, s.f, g, u, v, s.q, s.r, i⟩
  vcheck chk ((s.f &&& 1) == 1)
  vcheck chk ((g &&& 1) == 1)
  vcheck chk (u * f0 + v * g0 == s.f <<< (62 - i).toNat.toUInt64)
  vcheck chk (s.q * f0 + s.r * g0 == g <<< (62 - i).toNat.toUInt64)
  vcheck chk (decide (eta.toInt ≥ -745) && decide (eta.toInt ≤ 745))
  let s' ← vcancel chk eta s.f g u v s.q s.r i
  return .inl s'

def vloop (chk : Bool) (f0 g0 : UInt64) : Nat → VSt → Option VSt
  | 0, _ => none
  | n + 1, s => do
    match ← vbody chk f0 g0 s with
    | .inl s' => vloop chk f0 g0 n s'
    | .inr s' => pure s'

def divsteps_62_var (chk : Bool) (eta : Int64) (f0 g0 : UInt64) : Option (Int64 × Trans) := do
  let s ← vloop chk f0 g0 63 ⟨eta, f0, g0, 1, 0, 0, 1, 62⟩
  let t : Trans := ⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩
  if chk then
    let ok ← det_check_pow2 chk t 62
    vcheck chk ok
  pure (s.eta, t)

def getv (x : S62) (i : Int) : Option Int64 :=
  if i = 0 then some x.v0 else if i = 1 then some x.v1 else if i = 2 then some x.v2
  else if i = 3 then some x.v3 else if i = 4 then some x.v4 else none

def setv (x : S62) (i : Int) (a : Int64) : Option S62 :=
  if i = 0 then some { x with v0 := a } else if i = 1 then some { x with v1 := a }
  else if i = 2 then some { x with v2 := a } else if i = 3 then some { x with v3 := a }
  else if i = 4 then some { x with v4 := a } else none

def fg_loop (chk : Bool) (len : Int) (u v q r : Int64) (i : Nat) (cf cg : Int) (f g : S62) :
    Option (Int × Int × S62 × S62) :=
  if (i : Int) < len then do
    let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
    let fi ← getv f i
    let gi ← getv g i
    let cf ← i128_accum_mul chk cf u fi
    let cf ← i128_accum_mul chk cf v gi
    let cg ← i128_accum_mul chk cg q fi
    let cg ← i128_accum_mul chk cg r gi
    let f ← setv f (i - 1) (i128_to_u64 cf &&& M62).toInt64
    let cf ← i128_rshift chk cf 62
    let g ← setv g (i - 1) (i128_to_u64 cg &&& M62).toInt64
    let cg ← i128_rshift chk cg 62
    fg_loop chk len u v q r (i + 1) cf cg f g
  else pure (cf, cg, f, g)
termination_by (len - i).toNat
decreasing_by omega

def update_fg_62_var (chk : Bool) (len : Int) (f g : S62) (t : Trans) : Option (S62 × S62) := do
  let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
  let u := t.u
  let v := t.v
  let q := t.q
  let r := t.r
  vcheck chk (decide (len > 0))
  let fi ← getv f 0
  let gi ← getv g 0
  let cf ← i128_mul u fi
  let cf ← i128_accum_mul chk cf v gi
  let cg ← i128_mul q fi
  let cg ← i128_accum_mul chk cg r gi
  vcheck chk ((i128_to_u64 cf &&& M62) == 0)
  let cf ← i128_rshift chk cf 62
  vcheck chk ((i128_to_u64 cg &&& M62) == 0)
  let cg ← i128_rshift chk cg 62
  let (cf, cg, f, g) ← fg_loop chk len u v q r 1 cf cg f g
  let fl ← i128_to_i64 chk cf
  let f ← setv f (len - 1) fl
  let gl ← i128_to_i64 chk cg
  let g ← setv g (len - 1) gl
  pure (f, g)

def valL (len : Int) (x : S62) : Int :=
  (if 0 < len then x.v0.toInt else 0) + (if 1 < len then 2 ^ 62 * x.v1.toInt else 0) +
    (if 2 < len then 2 ^ 124 * x.v2.toInt else 0) + (if 3 < len then 2 ^ 186 * x.v3.toInt else 0) +
    (if 4 < len then 2 ^ 248 * x.v4.toInt else 0)

def or_loop (g : S62) (len : Int) (j : Nat) (c : Int64) : Option Int64 :=
  if (j : Int) < len then do
    let gj ← getv g j
    or_loop g len (j + 1) (c ||| gj)
  else pure c
termination_by (len - j).toNat
decreasing_by omega

structure VDState where
  eta : Int64
  d : S62
  e : S62
  f : S62
  g : S62
  len : Int
  cnt : Nat

def fgchecks (chk : Bool) (mi : ModInfo) (len : Int) (f g : S62) : Option Unit := do
  vcheck chk (decide (valL len f > -val mi.modulus))
  vcheck chk (decide (valL len f ≤ val mi.modulus))
  vcheck chk (decide (valL len g > -val mi.modulus))
  vcheck chk (decide (valL len g < val mi.modulus))

def vstep (chk : Bool) (mi : ModInfo) (s : VDState) : Option (VDState ⊕ VDState) := do
  let (eta, t) ← divsteps_62_var chk s.eta s.f.v0.toUInt64 s.g.v0.toUInt64
  let (d, e) ← update_de_62 chk s.d s.e t mi
  fgchecks chk mi s.len s.f s.g
  let (f, g) ← update_fg_62_var chk s.len s.f s.g t
  let len := s.len
  let done ← (if g.v0 == 0 then do
      let cond ← or_loop g len 1 0
      pure (cond == 0)
    else pure false : Option Bool)
  if done then
    return .inr ⟨eta, d, e, f, g, len, s.cnt⟩
  let fn ← getv f (len - 1)
  let gn ← getv g (len - 1)
  let cond := (Int64.ofInt (len - 2) >>> 63) ||| (fn ^^^ (fn >>> 63)) ||| (gn ^^^ (gn >>> 63))
  let (f, g, len) ← (if cond == 0 then do
      let a ← getv f (len - 2)
      let f ← setv f (len - 2) (a.toUInt64 ||| (fn.toUInt64 <<< 62)).toInt64
      let b ← getv g (len - 2)
      let g ← setv g (len - 2) (b.toUInt64 ||| (gn.toUInt64 <<< 62)).toInt64
      pure (f, g, len - 1)
    else pure (f, g, len) : Option (S62 × S62 × Int))
  vcheck chk (decide (s.cnt + 1 < 12))
  fgchecks chk mi len f g
  return .inl ⟨eta, d, e, f, g, len, s.cnt + 1⟩

def vrun (chk : Bool) (mi : ModInfo) : Nat → VDState → Option VDState
  | 0, _ => none
  | n + 1, s => do
    match ← vstep chk mi s with
    | .inl s' => vrun chk mi n s'
    | .inr s' => pure s'

def modinv64_var (chk : Bool) (fuel : Nat) (x : S62) (mi : ModInfo) : Option S62 := do
  let d : S62 := ⟨0, 0, 0, 0, 0⟩
  let e : S62 := ⟨1, 0, 0, 0, 0⟩
  let f := mi.modulus
  let g := x
  let eta : Int64 := -1
  let s ← vrun chk mi fuel ⟨eta, d, e, f, g, 5, 0⟩
  vcheck chk (decide (valL s.len s.g = 0))
  vcheck chk (decide (valL s.len s.f = -1) || decide (valL s.len s.f = 1) ||
    (decide (val x = 0) && decide (val s.d = 0) && decide (valL s.len s.f = val mi.modulus)))
  let sign ← getv s.f (s.len - 1)
  normalize_62 chk s.d sign mi

end Modinv
