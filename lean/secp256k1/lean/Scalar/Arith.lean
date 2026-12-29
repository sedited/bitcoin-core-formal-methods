import Scalar.Impl
import Field.Impl

namespace Scalar

open Modinv

def N_C_0 : UInt64 := ~~~N_0 + 1
def N_C_1 : UInt64 := ~~~N_1
def N_C_2 : Int32 := 1

def N_H_0 : UInt64 := 0xDFE92F46681B20A0
def N_H_1 : UInt64 := 0x5D576E7357A4501D
def N_H_2 : UInt64 := 0xFFFFFFFFFFFFFFFF
def N_H_3 : UInt64 := 0x7FFFFFFFFFFFFFFF

def u128_hi (a : Nat) : UInt64 := UInt64.ofNat (a >>> 64)

def set_int (chk : Bool) (v : UInt32) : Option Sc := do
  let r : Sc := ⟨v.toUInt64, 0, 0, 0⟩
  scalar_verify chk r
  pure r

def reduce (chk : Bool) (r : Sc) (overflow : UInt32) : Option (Sc × UInt32) := do
  vcheck chk (overflow ≤ 1)
  let t := r.d0.toNat
  let t := Field.u128_accum_u64 t (overflow.toUInt64 * N_C_0)
  let d0 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t r.d1
  let t := Field.u128_accum_u64 t (overflow.toUInt64 * N_C_1)
  let d1 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t r.d2
  let t := Field.u128_accum_u64 t (overflow * N_C_2.toUInt32).toUInt64
  let d2 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t r.d3
  let d3 := Field.u128_to_u64 t
  let r : Sc := ⟨d0, d1, d2, d3⟩
  scalar_verify chk r
  pure (r, overflow)

def add (chk : Bool) (a b : Sc) : Option (Sc × Int) := do
  scalar_verify chk a
  scalar_verify chk b
  let t := a.d0.toNat
  let t := Field.u128_accum_u64 t b.d0
  let d0 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t a.d1
  let t := Field.u128_accum_u64 t b.d1
  let d1 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t a.d2
  let t := Field.u128_accum_u64 t b.d2
  let d2 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t a.d3
  let t := Field.u128_accum_u64 t b.d3
  let d3 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let r : Sc := ⟨d0, d1, d2, d3⟩
  let overflow : Int := ((Field.u128_to_u64 t).toNat : Int) + (check_overflow r).toInt
  vcheck chk (overflow == 0 || overflow == 1)
  let (r, _) ← reduce chk r (UInt32.ofInt overflow)
  scalar_verify chk r
  pure (r, overflow)

def cadd_bit (chk : Bool) (r : Sc) (bit : UInt32) (flag : Int) : Option Sc := do
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  scalar_verify chk r
  vcheck chk (bit < 256)
  let bit := bit + ((UInt32.ofInt flag - 1) &&& 0x100)
  let t := r.d0.toNat
  let t := Field.u128_accum_u64 t (Field.b2u ((bit >>> 6) == 0) <<< (bit &&& 0x3F).toUInt64)
  let d0 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t r.d1
  let t := Field.u128_accum_u64 t (Field.b2u ((bit >>> 6) == 1) <<< (bit &&& 0x3F).toUInt64)
  let d1 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t r.d2
  let t := Field.u128_accum_u64 t (Field.b2u ((bit >>> 6) == 2) <<< (bit &&& 0x3F).toUInt64)
  let d2 := Field.u128_to_u64 t
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t r.d3
  let t := Field.u128_accum_u64 t (Field.b2u ((bit >>> 6) == 3) <<< (bit &&& 0x3F).toUInt64)
  let d3 := Field.u128_to_u64 t
  let r : Sc := ⟨d0, d1, d2, d3⟩
  scalar_verify chk r
  vcheck chk (u128_hi t == 0)
  pure r

def read_be64 (a : Nat → UInt8) (o : Nat) : UInt64 :=
  (a o).toUInt64 <<< 56 ||| (a (o + 1)).toUInt64 <<< 48 ||| (a (o + 2)).toUInt64 <<< 40 |||
    (a (o + 3)).toUInt64 <<< 32 ||| (a (o + 4)).toUInt64 <<< 24 ||| (a (o + 5)).toUInt64 <<< 16 |||
    (a (o + 6)).toUInt64 <<< 8 ||| (a (o + 7)).toUInt64

def set_b32 (chk : Bool) (b : Nat → UInt8) : Option (Sc × Int) := do
  let r : Sc := ⟨read_be64 b 24, read_be64 b 16, read_be64 b 8, read_be64 b 0⟩
  let (r, over) ← reduce chk r (check_overflow r).toUInt32
  scalar_verify chk r
  pure (r, (over.toNat : Int))

def set_b32_seckey (chk : Bool) (b : Nat → UInt8) : Option (Sc × Bool) := do
  let (r, overflow) ← set_b32 chk b
  scalar_verify chk r
  let z ← is_zero chk r
  pure (r, overflow == 0 && !z)

def get_b32 (chk : Bool) (a : Sc) : Option (List UInt8) := do
  scalar_verify chk a
  pure (Field.write_be64 a.d3 ++ Field.write_be64 a.d2 ++ Field.write_be64 a.d1 ++ Field.write_be64 a.d0)

def negate (chk : Bool) (a : Sc) : Option Sc := do
  let z ← is_zero chk a
  let nonzero : UInt64 := 0xFFFFFFFFFFFFFFFF * Field.b2u (z == false)
  scalar_verify chk a
  let t := (~~~a.d0).toNat
  let t := Field.u128_accum_u64 t (N_0 + 1)
  let d0 := Field.u128_to_u64 t &&& nonzero
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t (~~~a.d1)
  let t := Field.u128_accum_u64 t N_1
  let d1 := Field.u128_to_u64 t &&& nonzero
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t (~~~a.d2)
  let t := Field.u128_accum_u64 t N_2
  let d2 := Field.u128_to_u64 t &&& nonzero
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t (~~~a.d3)
  let t := Field.u128_accum_u64 t N_3
  let d3 := Field.u128_to_u64 t &&& nonzero
  let r : Sc := ⟨d0, d1, d2, d3⟩
  scalar_verify chk r
  pure r

def is_high (chk : Bool) (a : Sc) : Option Int32 := do
  scalar_verify chk a
  let yes : Int32 := 0
  let no : Int32 := 0
  let no := no ||| b2i (a.d3 < N_H_3)
  let yes := yes ||| (b2i (a.d3 > N_H_3) &&& ~~~no)
  let no := no ||| (b2i (a.d2 < N_H_2) &&& ~~~yes)
  let no := no ||| (b2i (a.d1 < N_H_1) &&& ~~~yes)
  let yes := yes ||| (b2i (a.d1 > N_H_1) &&& ~~~no)
  let yes := yes ||| (b2i (a.d0 > N_H_0) &&& ~~~no)
  pure yes

def cond_negate (chk : Bool) (r : Sc) (flag : Int) : Option (Sc × Int) := do
  let nf ← Field.i32 (-flag)
  let mask : UInt64 := UInt64.ofInt nf
  let z ← is_zero chk r
  let nonzero : UInt64 := UInt64.ofInt ((if z then 1 else 0) - 1)
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  scalar_verify chk r
  let t := (r.d0 ^^^ mask).toNat
  let t := Field.u128_accum_u64 t ((N_0 + 1) &&& mask)
  let d0 := Field.u128_to_u64 t &&& nonzero
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t (r.d1 ^^^ mask)
  let t := Field.u128_accum_u64 t (N_1 &&& mask)
  let d1 := Field.u128_to_u64 t &&& nonzero
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t (r.d2 ^^^ mask)
  let t := Field.u128_accum_u64 t (N_2 &&& mask)
  let d2 := Field.u128_to_u64 t &&& nonzero
  let t ← Field.u128_rshift chk t 64
  let t := Field.u128_accum_u64 t (r.d3 ^^^ mask)
  let t := Field.u128_accum_u64 t (N_3 &&& mask)
  let d3 := Field.u128_to_u64 t &&& nonzero
  let r : Sc := ⟨d0, d1, d2, d3⟩
  scalar_verify chk r
  pure (r, 2 * (if mask == 0 then 1 else 0) - 1)

def eq (chk : Bool) (a b : Sc) : Option Bool := do
  scalar_verify chk a
  scalar_verify chk b
  pure (((a.d0 ^^^ b.d0) ||| (a.d1 ^^^ b.d1) ||| (a.d2 ^^^ b.d2) ||| (a.d3 ^^^ b.d3)) == 0)

def getd (a : Sc) (i : UInt32) : Option UInt64 :=
  if i = 0 then some a.d0 else if i = 1 then some a.d1 else if i = 2 then some a.d2
  else if i = 3 then some a.d3 else none

def lowmask (count : UInt32) : Option UInt64 :=
  if 32 - count < 32 then some ((0xFFFFFFFF : UInt32) >>> (32 - count)).toUInt64 else none

def get_bits_limb32 (chk : Bool) (a : Sc) (offset count : UInt32) : Option UInt32 := do
  scalar_verify chk a
  vcheck chk (count > 0 && count ≤ 32)
  vcheck chk (offset ≤ 256 - count)
  vcheck chk ((offset + count - 1) >>> 5 == offset >>> 5)
  let x ← getd a (offset >>> 6)
  let m ← lowmask count
  pure ((x >>> (offset &&& 0x3F).toUInt64) &&& m).toUInt32

def get_bits_var (chk : Bool) (a : Sc) (offset count : UInt32) : Option UInt32 := do
  scalar_verify chk a
  vcheck chk (count > 0 && count ≤ 32)
  vcheck chk (offset ≤ 256 - count)
  if (offset + count - 1) >>> 6 == offset >>> 6 then do
    let x ← getd a (offset >>> 6)
    let m ← lowmask count
    pure ((x >>> (offset &&& 0x3F).toUInt64) &&& m).toUInt32
  else do
    vcheck chk ((offset >>> 6) + 1 < 4)
    vcheck chk ((offset &&& 0x3F) > 0)
    let x ← getd a (offset >>> 6)
    let y ← getd a ((offset >>> 6) + 1)
    let sh := 64 - (offset &&& 0x3F)
    if sh ≥ 64 then none
    let m ← lowmask count
    pure (((x >>> (offset &&& 0x3F).toUInt64) ||| (y <<< sh.toUInt64)) &&& m).toUInt32

def split_128 (chk : Bool) (k : Sc) : Option (Sc × Sc) := do
  scalar_verify chk k
  let r1 : Sc := ⟨k.d0, k.d1, 0, 0⟩
  let r2 : Sc := ⟨k.d2, k.d3, 0, 0⟩
  scalar_verify chk r1
  scalar_verify chk r2
  pure (r1, r2)

end Scalar
