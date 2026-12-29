import Scalar.Arith
import Modinv.VarImpl

namespace Wnaf

open Scalar Modinv

structure WSt where
  wnaf : Nat → Int
  bit : Int
  carry : Int
  last : Int

def wset (len : Int) (a : Nat → Int) (i : Int) (v : Int) : Option (Nat → Int) :=
  if 0 ≤ i ∧ i < len then some (fun j => if j = i.toNat then v else a j) else none

def init_loop (len : Int) (a : Nat → Int) : Nat → Int → Option (Nat → Int)
  | 0, _ => none
  | fuel + 1, bit =>
    if bit < len then do
      let a' ← wset len a bit 0
      let b ← i32 (bit + 1)
      init_loop len a' fuel b
    else some a

def wbody (chk : Bool) (len w : Int) (s : Sc) (sign : Int) (st : WSt) : Option WSt := do
  let b0 ← get_bits_limb32 chk s (UInt32.ofInt st.bit) 1
  if (b0.toNat : Int) = st.carry then do
    let b ← i32 (st.bit + 1)
    pure { st with bit := b }
  else do
    let now := if w > len - st.bit then len - st.bit else w
    let g ← get_bits_var chk s (UInt32.ofInt st.bit) (UInt32.ofInt now)
    let word ← i32 (g.toNat + st.carry)
    let carry := (word / 2 ^ (w - 1).toNat) % 2
    let sh ← i32 (carry * 2 ^ w.toNat)
    let word ← i32 (word - sh)
    let d ← i32 (sign * word)
    let a ← wset len st.wnaf st.bit d
    let b ← i32 (st.bit + now)
    pure { wnaf := a, bit := b, carry := carry, last := st.bit }

def wloop (chk : Bool) (len w : Int) (s : Sc) (sign : Int) : Nat → WSt → Option WSt
  | 0, _ => none
  | fuel + 1, st =>
    if st.bit < len then do
      let st' ← wbody chk len w s sign st
      wloop chk len w s sign fuel st'
    else some st

def verify_tail (chk : Bool) (s : Sc) : Nat → Int → Option Unit
  | 0, _ => none
  | fuel + 1, vb =>
    if vb < 256 then do
      let b ← get_bits_limb32 chk s (UInt32.ofInt vb) 1
      vcheck chk (b == 0)
      verify_tail chk s fuel (vb + 1)
    else some ()

def ecmult_wnaf (chk : Bool) (wnaf0 : Nat → Int) (len : Int) (a : Sc) (w : Int) : Option ((Nat → Int) × Int) := do
  vcheck chk (0 ≤ len && len ≤ 256)
  vcheck chk (2 ≤ w && w ≤ 31)
  let wnaf ← init_loop len wnaf0 (len.toNat + 1) 0
  let hi ← get_bits_limb32 chk a 255 1
  let (s, sign) ← if hi.toNat = 1 then do
      let s ← Scalar.negate chk a
      pure (s, (-1 : Int))
    else pure (a, (1 : Int))
  let st ← wloop chk len w s sign (len.toNat + 1) ⟨wnaf, 0, 0, -1⟩
  if chk then do
    vcheck chk (st.carry == 0)
    verify_tail chk s (257 - st.bit.toNat) st.bit
  else pure ()
  let r ← i32 (st.last + 1)
  pure (st.wnaf, r)

def i8 (x : Int) : Int := x.bmod (2 ^ 8)

def ecmult_wnaf_small (chk : Bool) (wnaf0 : Nat → Int) (len : Int) (a : Sc) (w : Int) : Option ((Nat → Int) × Int) := do
  vcheck chk (2 ≤ w && w ≤ 8)
  let (tmp, ret) ← ecmult_wnaf chk wnaf0 len a w
  pure (fun i => if (i : Int) < len then i8 (tmp i) else wnaf0 i, ret)

end Wnaf
