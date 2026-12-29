import Modinv.VarImpl

namespace Modinv

open Divsteps

structure PSt where
  eta : Int64
  f : UInt64
  g : UInt64
  u : UInt64
  v : UInt64
  q : UInt64
  r : UInt64
  i : Int
  jac : UInt32

def pcancel (chk : Bool) (eta : Int64) (f g u v q r : UInt64) (i : Int) (jac : UInt32) : Option PSt := do
  if eta < 0 then
    let eta ← i64 (-eta.toInt)
    let tmp := f
    let f := g
    let g := tmp
    let tmp := u
    let u := q
    let q := tmp
    let tmp := v
    let v := r
    let r := tmp
    let jac := jac ^^^ ((f &&& g) >>> 1).toUInt32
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
    pure ⟨eta, f, g, u, v, q, r, i, jac⟩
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
    pure ⟨eta, f, g, u, v, q, r, i, jac⟩

def pbody (chk : Bool) (f0 g0 : UInt64) (s : PSt) : Option (PSt ⊕ PSt) := do
  let sentinel ← shl64 0xFFFFFFFFFFFFFFFF s.i
  let zeros ← ctz64_var chk (s.g ||| sentinel)
  let g ← shr64 s.g zeros
  let u ← shl64 s.u zeros
  let v ← shl64 s.v zeros
  let eta ← i64 (s.eta.toInt - zeros)
  let i ← i32 (s.i - zeros)
  let jac := s.jac ^^^ (UInt64.ofInt zeros &&& ((s.f >>> 1) ^^^ (s.f >>> 2))).toUInt32
  if i = 0 then
    return .inr ⟨eta, s.f, g, u, v, s.q, s.r, i, jac⟩
  vcheck chk ((s.f &&& 1) == 1)
  vcheck chk ((g &&& 1) == 1)
  vcheck chk (u * f0 + v * g0 == s.f <<< (62 - i).toNat.toUInt64)
  vcheck chk (s.q * f0 + s.r * g0 == g <<< (62 - i).toNat.toUInt64)
  let s' ← pcancel chk eta s.f g u v s.q s.r i jac
  return .inl s'

def ploop (chk : Bool) (f0 g0 : UInt64) : Nat → PSt → Option PSt
  | 0, _ => none
  | n + 1, s => do
    match ← pbody chk f0 g0 s with
    | .inl s' => ploop chk f0 g0 n s'
    | .inr s' => pure s'

def det_check_pow2_abs (chk : Bool) (t : Trans) (n : Nat) : Option Bool := do
  let a ← i128_det chk t.u t.v t.q t.r
  vcheck chk (n < 127)
  if a == 2 ^ n then pure true
  else do
    vcheck chk (n < 127)
    pure (a == -2 ^ n)

def posdivsteps_62_var (chk : Bool) (eta : Int64) (f0 g0 : UInt64) (jac : UInt32) :
    Option (Int64 × Trans × UInt32) := do
  let s ← ploop chk f0 g0 63 ⟨eta, f0, g0, 1, 0, 0, 1, 62, jac⟩
  let t : Trans := ⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩
  if chk then
    let ok ← det_check_pow2_abs chk t 62
    vcheck chk ok
  pure (s.eta, t, s.jac)

structure JSt where
  eta : Int64
  f : S62
  g : S62
  len : Int
  jac : UInt32

def jchecks (chk : Bool) (mi : ModInfo) (len : Int) (f g : S62) : Option Unit := do
  vcheck chk (decide (valL len f > 0))
  vcheck chk (decide (valL len f ≤ val mi.modulus))
  vcheck chk (decide (valL len g > 0))
  vcheck chk (decide (valL len g < val mi.modulus))

def jstep (chk : Bool) (mi : ModInfo) (s : JSt) : Option (Int ⊕ JSt) := do
  let (eta, t, jac) ← posdivsteps_62_var chk s.eta (s.f.v0.toUInt64 ||| (s.f.v1.toUInt64 <<< 62))
    (s.g.v0.toUInt64 ||| (s.g.v1.toUInt64 <<< 62)) s.jac
  jchecks chk mi s.len s.f s.g
  let (f, g) ← update_fg_62_var chk s.len s.f s.g t
  let done ← (if f.v0 == 1 then do
      let cond ← or_loop f s.len 1 0
      pure (cond == 0)
    else pure false : Option Bool)
  if done then
    return .inl (1 - 2 * ((jac &&& 1).toNat : Int))
  let fn ← getv f (s.len - 1)
  let gn ← getv g (s.len - 1)
  let cond := (Int64.ofInt (s.len - 2) >>> 63) ||| fn ||| gn
  let len := if cond == 0 then s.len - 1 else s.len
  jchecks chk mi len f g
  return .inr ⟨eta, f, g, len, jac⟩

def jloop (chk : Bool) (mi : ModInfo) : Nat → JSt → Option Int
  | 0, _ => pure 0
  | n + 1, s => do
    match ← jstep chk mi s with
    | .inl r => pure r
    | .inr s' => jloop chk mi n s'

def jacobi64_maybe_var (chk : Bool) (x : S62) (mi : ModInfo) : Option Int := do
  vcheck chk (decide (0 ≤ x.v0.toInt) && decide (0 ≤ x.v1.toInt) && decide (0 ≤ x.v2.toInt) &&
    decide (0 ≤ x.v3.toInt) && decide (0 ≤ x.v4.toInt))
  vcheck chk ((x.v0 ||| x.v1 ||| x.v2 ||| x.v3 ||| x.v4) != 0)
  jloop chk mi (if chk then 12 else 25) ⟨-1, mi.modulus, x, 5, 0⟩

end Modinv
