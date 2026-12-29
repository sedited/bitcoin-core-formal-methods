import Scalar.Arith

namespace Core

open Scalar Modinv

structure Input where
  b : Nat → UInt8
  len : UInt64

def rd (I : Input) (k : UInt64) : Option UInt8 :=
  if k.toNat < I.len.toNat then some (I.b k.toNat) else none

def zsc : Sc := ⟨0, 0, 0, 0⟩

def zero : Nat → UInt8 := fun _ => 0

def parse_compact (chk : Bool) (t : Nat → UInt8) : Option (Int × Sc × Sc) := do
  let (r, o1) ← set_b32 chk t
  let (s, o2) ← set_b32 chk (fun i => t (i + 32))
  if o1 = 0 ∧ o2 = 0 then pure (1, r, s) else pure (0, zsc, zsc)

def skip_zeros (I : Input) : Nat → UInt64 → UInt64 → Option (UInt64 × UInt64)
  | 0, _, _ => none
  | fuel + 1, lb, pos =>
    if lb > 0 then do
      let c ← rd I pos
      if c = 0 then skip_zeros I fuel (lb - 1) (pos + 1) else pure (lb, pos)
    else pure (lb, pos)

def read_len (I : Input) : Nat → UInt64 → UInt64 → UInt64 → Option (UInt64 × UInt64)
  | 0, _, _, _ => none
  | fuel + 1, lb, pos, acc =>
    if lb > 0 then do
      let c ← rd I pos
      read_len I fuel (lb - 1) (pos + 1) ((acc <<< 8) + c.toUInt64)
    else pure (acc, pos)

def int_len (I : Input) (pos : UInt64) : Option (Option (UInt64 × UInt64)) := do
  if pos = I.len then return none
  let lb0 ← rd I pos
  let pos := pos + 1
  let lb := lb0.toUInt64
  if lb &&& 0x80 ≠ 0 then
    let lb := lb - 0x80
    if lb > I.len - pos then return none
    let (lb, pos) ← skip_zeros I (lb.toNat + 1) lb pos
    if lb ≥ 4 then return none
    let (l, pos) ← read_len I (lb.toNat + 1) lb pos 0
    return some (l, pos)
  return some (lb, pos)

def seq_hdr (I : Input) : Option (Option UInt64) := do
  let pos : UInt64 := 0
  if pos = I.len then return none
  let c ← rd I pos
  if c ≠ 0x30 then return none
  let pos := pos + 1
  if pos = I.len then return none
  let lb0 ← rd I pos
  let pos := pos + 1
  let lb := lb0.toUInt64
  if lb &&& 0x80 ≠ 0 then
    let lb := lb - 0x80
    if lb > I.len - pos then return none
    return some (pos + lb)
  return some pos

def int_elem (I : Input) (pos : UInt64) : Option (Option (UInt64 × UInt64)) := do
  if pos = I.len then return none
  let c ← rd I pos
  if c ≠ 0x02 then return none
  let pos := pos + 1
  let some (l, pos) ← int_len I pos | return none
  if l > I.len - pos then return none
  return some (pos, l)

def strip (I : Input) : Nat → UInt64 → UInt64 → Option (UInt64 × UInt64)
  | 0, _, _ => none
  | fuel + 1, l, p =>
    if l > 0 then do
      let c ← rd I p
      if c = 0 then strip I fuel (l - 1) (p + 1) else pure (l, p)
    else pure (l, p)

def copy (I : Input) (dst : Nat → UInt8) (doff : Nat) (src : UInt64) : Nat → Option (Nat → UInt8)
  | 0 => pure dst
  | n + 1 => do
    let c ← rd I (src + UInt64.ofNat n)
    copy I (fun i => if i = doff + n then c else dst i) doff src n

def fill (I : Input) (rpos rlen spos slen : UInt64) : Option (Bool × (Nat → UInt8)) := do
  let (rlen, rpos) ← strip I (rlen.toNat + 1) rlen rpos
  let (overflow, tmp) ← if rlen > 32 then pure (true, zero) else do
      let t ← copy I zero (32 - rlen.toNat) rpos rlen.toNat
      pure (false, t)
  let (slen, spos) ← strip I (slen.toNat + 1) slen spos
  if slen > 32 then return (true, tmp)
  let t ← copy I tmp (64 - slen.toNat) spos slen.toNat
  return (overflow, t)

def finish (chk : Bool) (overflow : Bool) (tmp : Nat → UInt8) : Option (Int × Sc × Sc) := do
  if overflow then do
    let (_, r, s) ← parse_compact chk zero
    return (1, r, s)
  let (ok, r, s) ← parse_compact chk tmp
  if ok = 1 then return (1, r, s)
  let (_, r, s) ← parse_compact chk zero
  return (1, r, s)

def parse_der_lax (chk : Bool) (I : Input) : Option (Int × Sc × Sc) := do
  let (_, r0, s0) ← parse_compact chk zero
  let some pos ← seq_hdr I | return (0, r0, s0)
  let some (rpos, rlen) ← int_elem I pos | return (0, r0, s0)
  let some (spos, slen) ← int_elem I (rpos + rlen) | return (0, r0, s0)
  let (overflow, tmp) ← fill I rpos rlen spos slen
  finish chk overflow tmp

end Core
