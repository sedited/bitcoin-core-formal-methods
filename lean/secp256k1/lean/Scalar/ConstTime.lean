import Scalar.Arith

namespace Scalar

open Field Modinv

def scalar_half (chk : Bool) (a : Sc) : Option Sc := do
  let mask : UInt64 := 0 - (a.d0 &&& 1)
  scalar_verify chk a
  let t := ((a.d0 >>> 1) ||| (a.d1 <<< 63)).toNat
  let t := u128_accum_u64 t ((N_H_0 + 1) &&& mask)
  let d0 := u128_to_u64 t
  let t ← u128_rshift chk t 64
  let t := u128_accum_u64 t ((a.d1 >>> 1) ||| (a.d2 <<< 63))
  let t := u128_accum_u64 t (N_H_1 &&& mask)
  let d1 := u128_to_u64 t
  let t ← u128_rshift chk t 64
  let t := u128_accum_u64 t ((a.d2 >>> 1) ||| (a.d3 <<< 63))
  let t := u128_accum_u64 t (N_H_2 &&& mask)
  let d2 := u128_to_u64 t
  let t ← u128_rshift chk t 64
  let d3 := u128_to_u64 t + (a.d3 >>> 1) + (N_H_3 &&& mask)
  let r : Sc := ⟨d0, d1, d2, d3⟩
  if chk then do
    let t := u128_accum_u64 t (a.d3 >>> 1)
    let t := u128_accum_u64 t (N_H_3 &&& mask)
    let t ← u128_rshift chk t 64
    vcheck chk (u128_to_u64 t == 0)
    scalar_verify chk r
  pure r

def scalar_cmov (chk : Bool) (r a : Sc) (flag : Int) : Option Sc := do
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  scalar_verify chk a
  let mask0 := UInt64.ofInt flag + ~~~(0 : UInt64)
  let mask1 := ~~~mask0
  let o : Sc := ⟨(r.d0 &&& mask0) ||| (a.d0 &&& mask1), (r.d1 &&& mask0) ||| (a.d1 &&& mask1),
    (r.d2 &&& mask0) ||| (a.d2 &&& mask1), (r.d3 &&& mask0) ||| (a.d3 &&& mask1)⟩
  scalar_verify chk o
  pure o

end Scalar
