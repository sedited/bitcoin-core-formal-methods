import Modinv.Impl
import Modinv.VarImpl
import Modinv.Jacobi

namespace Field

open Modinv

structure L5 where
  n0 : UInt64
  n1 : UInt64
  n2 : UInt64
  n3 : UInt64
  n4 : UInt64

structure Fe where
  n : L5
  magnitude : Int
  normalized : Int

def b2u (b : Bool) : UInt64 := if b then 1 else 0

def u128_mul (a b : UInt64) : Nat := a.toNat * b.toNat % 2 ^ 128

def u128_accum_mul (r : Nat) (a b : UInt64) : Nat := (r + a.toNat * b.toNat) % 2 ^ 128

def u128_accum_u64 (r : Nat) (a : UInt64) : Nat := (r + a.toNat) % 2 ^ 128

def u128_rshift (chk : Bool) (r : Nat) (n : Nat) : Option Nat := do
  vcheck chk (decide (n < 128))
  pure (r >>> n)

def u128_to_u64 (a : Nat) : UInt64 := UInt64.ofNat a

def u128_check_bits (chk : Bool) (r : Nat) (n : Nat) : Option Bool := do
  vcheck chk (decide (n < 128))
  pure (r >>> n == 0)

def verify_bits (chk : Bool) (x : UInt64) (n : UInt64) : Option Unit :=
  vcheck chk (x >>> n == 0)

def verify_bits_128 (chk : Bool) (r : Nat) (n : Nat) : Option Unit :=
  if chk then do
    let b ← u128_check_bits chk r n
    vcheck chk b
  else pure ()

def mul_inner (chk : Bool) (a b : L5) : Option L5 := do
  let a0 := a.n0
  let a1 := a.n1
  let a2 := a.n2
  let a3 := a.n3
  let a4 := a.n4
  let M : UInt64 := 0xFFFFFFFFFFFFF
  let R : UInt64 := 0x1000003D10
  verify_bits chk a.n0 56
  verify_bits chk a.n1 56
  verify_bits chk a.n2 56
  verify_bits chk a.n3 56
  verify_bits chk a.n4 52
  verify_bits chk b.n0 56
  verify_bits chk b.n1 56
  verify_bits chk b.n2 56
  verify_bits chk b.n3 56
  verify_bits chk b.n4 52
  let d := u128_mul a0 b.n3
  let d := u128_accum_mul d a1 b.n2
  let d := u128_accum_mul d a2 b.n1
  let d := u128_accum_mul d a3 b.n0
  verify_bits_128 chk d 114
  let c := u128_mul a4 b.n4
  verify_bits_128 chk c 112
  let d := u128_accum_mul d R (u128_to_u64 c)
  let c ← u128_rshift chk c 64
  verify_bits_128 chk d 115
  verify_bits_128 chk c 48
  let t3 := u128_to_u64 d &&& M
  let d ← u128_rshift chk d 52
  verify_bits chk t3 52
  verify_bits_128 chk d 63
  let d := u128_accum_mul d a0 b.n4
  let d := u128_accum_mul d a1 b.n3
  let d := u128_accum_mul d a2 b.n2
  let d := u128_accum_mul d a3 b.n1
  let d := u128_accum_mul d a4 b.n0
  verify_bits_128 chk d 115
  let d := u128_accum_mul d (R <<< 12) (u128_to_u64 c)
  verify_bits_128 chk d 116
  let t4 := u128_to_u64 d &&& M
  let d ← u128_rshift chk d 52
  verify_bits chk t4 52
  verify_bits_128 chk d 64
  let tx := t4 >>> 48
  let t4 := t4 &&& (M >>> 4)
  verify_bits chk tx 4
  verify_bits chk t4 48
  let c := u128_mul a0 b.n0
  verify_bits_128 chk c 112
  let d := u128_accum_mul d a1 b.n4
  let d := u128_accum_mul d a2 b.n3
  let d := u128_accum_mul d a3 b.n2
  let d := u128_accum_mul d a4 b.n1
  verify_bits_128 chk d 114
  let u0 := u128_to_u64 d &&& M
  let d ← u128_rshift chk d 52
  verify_bits chk u0 52
  verify_bits_128 chk d 62
  let u0 := (u0 <<< 4) ||| tx
  verify_bits chk u0 56
  let c := u128_accum_mul c u0 (R >>> 4)
  verify_bits_128 chk c 113
  let r0 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r0 52
  verify_bits_128 chk c 61
  let c := u128_accum_mul c a0 b.n1
  let c := u128_accum_mul c a1 b.n0
  verify_bits_128 chk c 114
  let d := u128_accum_mul d a2 b.n4
  let d := u128_accum_mul d a3 b.n3
  let d := u128_accum_mul d a4 b.n2
  verify_bits_128 chk d 114
  let c := u128_accum_mul c (u128_to_u64 d &&& M) R
  let d ← u128_rshift chk d 52
  verify_bits_128 chk c 115
  verify_bits_128 chk d 62
  let r1 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r1 52
  verify_bits_128 chk c 63
  let c := u128_accum_mul c a0 b.n2
  let c := u128_accum_mul c a1 b.n1
  let c := u128_accum_mul c a2 b.n0
  verify_bits_128 chk c 114
  let d := u128_accum_mul d a3 b.n4
  let d := u128_accum_mul d a4 b.n3
  verify_bits_128 chk d 114
  let c := u128_accum_mul c R (u128_to_u64 d)
  let d ← u128_rshift chk d 64
  verify_bits_128 chk c 115
  verify_bits_128 chk d 50
  let r2 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r2 52
  verify_bits_128 chk c 63
  let c := u128_accum_mul c (R <<< 12) (u128_to_u64 d)
  let c := u128_accum_u64 c t3
  verify_bits_128 chk c 100
  let r3 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r3 52
  verify_bits_128 chk c 48
  let r4 := u128_to_u64 c + t4
  verify_bits chk r4 49
  pure ⟨r0, r1, r2, r3, r4⟩

def sqr_inner (chk : Bool) (a : L5) : Option L5 := do
  let a0 := a.n0
  let a1 := a.n1
  let a2 := a.n2
  let a3 := a.n3
  let a4 := a.n4
  let M : UInt64 := 0xFFFFFFFFFFFFF
  let R : UInt64 := 0x1000003D10
  verify_bits chk a.n0 56
  verify_bits chk a.n1 56
  verify_bits chk a.n2 56
  verify_bits chk a.n3 56
  verify_bits chk a.n4 52
  let d := u128_mul (a0 * 2) a3
  let d := u128_accum_mul d (a1 * 2) a2
  verify_bits_128 chk d 114
  let c := u128_mul a4 a4
  verify_bits_128 chk c 112
  let d := u128_accum_mul d R (u128_to_u64 c)
  let c ← u128_rshift chk c 64
  verify_bits_128 chk d 115
  verify_bits_128 chk c 48
  let t3 := u128_to_u64 d &&& M
  let d ← u128_rshift chk d 52
  verify_bits chk t3 52
  verify_bits_128 chk d 63
  let a4 := a4 * 2
  let d := u128_accum_mul d a0 a4
  let d := u128_accum_mul d (a1 * 2) a3
  let d := u128_accum_mul d a2 a2
  verify_bits_128 chk d 115
  let d := u128_accum_mul d (R <<< 12) (u128_to_u64 c)
  verify_bits_128 chk d 116
  let t4 := u128_to_u64 d &&& M
  let d ← u128_rshift chk d 52
  verify_bits chk t4 52
  verify_bits_128 chk d 64
  let tx := t4 >>> 48
  let t4 := t4 &&& (M >>> 4)
  verify_bits chk tx 4
  verify_bits chk t4 48
  let c := u128_mul a0 a0
  verify_bits_128 chk c 112
  let d := u128_accum_mul d a1 a4
  let d := u128_accum_mul d (a2 * 2) a3
  verify_bits_128 chk d 114
  let u0 := u128_to_u64 d &&& M
  let d ← u128_rshift chk d 52
  verify_bits chk u0 52
  verify_bits_128 chk d 62
  let u0 := (u0 <<< 4) ||| tx
  verify_bits chk u0 56
  let c := u128_accum_mul c u0 (R >>> 4)
  verify_bits_128 chk c 113
  let r0 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r0 52
  verify_bits_128 chk c 61
  let a0 := a0 * 2
  let c := u128_accum_mul c a0 a1
  verify_bits_128 chk c 114
  let d := u128_accum_mul d a2 a4
  let d := u128_accum_mul d a3 a3
  verify_bits_128 chk d 114
  let c := u128_accum_mul c (u128_to_u64 d &&& M) R
  let d ← u128_rshift chk d 52
  verify_bits_128 chk c 115
  verify_bits_128 chk d 62
  let r1 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r1 52
  verify_bits_128 chk c 63
  let c := u128_accum_mul c a0 a2
  let c := u128_accum_mul c a1 a1
  verify_bits_128 chk c 114
  let d := u128_accum_mul d a3 a4
  verify_bits_128 chk d 114
  let c := u128_accum_mul c R (u128_to_u64 d)
  let d ← u128_rshift chk d 64
  verify_bits_128 chk c 115
  verify_bits_128 chk d 50
  let r2 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r2 52
  verify_bits_128 chk c 63
  let c := u128_accum_mul c (R <<< 12) (u128_to_u64 d)
  let c := u128_accum_u64 c t3
  verify_bits_128 chk c 100
  let r3 := u128_to_u64 c &&& M
  let c ← u128_rshift chk c 52
  verify_bits chk r3 52
  verify_bits_128 chk c 48
  let r4 := u128_to_u64 c + t4
  verify_bits chk r4 49
  pure ⟨r0, r1, r2, r3, r4⟩

def impl_verify (chk : Bool) (a : Fe) : Option Unit := do
  let d := a.n
  let m : Int := if a.normalized != 0 then 1 else 2 * a.magnitude
  vcheck chk (d.n0 ≤ 0xFFFFFFFFFFFFF * UInt64.ofInt m)
  vcheck chk (d.n1 ≤ 0xFFFFFFFFFFFFF * UInt64.ofInt m)
  vcheck chk (d.n2 ≤ 0xFFFFFFFFFFFFF * UInt64.ofInt m)
  vcheck chk (d.n3 ≤ 0xFFFFFFFFFFFFF * UInt64.ofInt m)
  vcheck chk (d.n4 ≤ 0x0FFFFFFFFFFFF * UInt64.ofInt m)
  if a.normalized != 0 then
    if d.n4 == 0x0FFFFFFFFFFFF && (d.n3 &&& d.n2 &&& d.n1) == 0xFFFFFFFFFFFFF then
      vcheck chk (d.n0 < 0xFFFFEFFFFFC2F)
    else pure ()
  else pure ()

def verify_magnitude (chk : Bool) (a : Fe) (m : Int) : Option Unit := do
  vcheck chk (decide (m ≥ 0))
  vcheck chk (decide (m ≤ 32))
  vcheck chk (decide (a.magnitude ≤ m))

def fe_verify (chk : Bool) (a : Fe) : Option Unit := do
  verify_magnitude chk a 32
  vcheck chk (a.normalized == 0 || a.normalized == 1)
  if a.normalized != 0 then verify_magnitude chk a 1 else pure ()
  impl_verify chk a

def impl_normalize (chk : Bool) (r : L5) : Option L5 := do
  let t0 := r.n0
  let t1 := r.n1
  let t2 := r.n2
  let t3 := r.n3
  let t4 := r.n4
  let x := t4 >>> 48
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let m := t1
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let m := m &&& t2
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  let m := m &&& t3
  vcheck chk (t4 >>> 49 == 0)
  let x := (t4 >>> 48) ||| (b2u (t4 == 0x0FFFFFFFFFFFF) &&& b2u (m == 0xFFFFFFFFFFFFF) &&& b2u (t0 ≥ 0xFFFFEFFFFFC2F))
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  vcheck chk (t4 >>> 48 == x)
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  pure ⟨t0, t1, t2, t3, t4⟩

def impl_normalize_weak (chk : Bool) (r : L5) : Option L5 := do
  let t0 := r.n0
  let t1 := r.n1
  let t2 := r.n2
  let t3 := r.n3
  let t4 := r.n4
  let x := t4 >>> 48
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  vcheck chk (t4 >>> 49 == 0)
  pure ⟨t0, t1, t2, t3, t4⟩

def impl_normalize_var (chk : Bool) (r : L5) : Option L5 := do
  let t0 := r.n0
  let t1 := r.n1
  let t2 := r.n2
  let t3 := r.n3
  let t4 := r.n4
  let x := t4 >>> 48
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let m := t1
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let m := m &&& t2
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  let m := m &&& t3
  vcheck chk (t4 >>> 49 == 0)
  let x := (t4 >>> 48) ||| (b2u (t4 == 0x0FFFFFFFFFFFF) &&& b2u (m == 0xFFFFFFFFFFFFF) &&& b2u (t0 ≥ 0xFFFFEFFFFFC2F))
  if x != 0 then do
    let t0 := t0 + 0x1000003D1
    let t1 := t1 + (t0 >>> 52)
    let t0 := t0 &&& 0xFFFFFFFFFFFFF
    let t2 := t2 + (t1 >>> 52)
    let t1 := t1 &&& 0xFFFFFFFFFFFFF
    let t3 := t3 + (t2 >>> 52)
    let t2 := t2 &&& 0xFFFFFFFFFFFFF
    let t4 := t4 + (t3 >>> 52)
    let t3 := t3 &&& 0xFFFFFFFFFFFFF
    vcheck chk (t4 >>> 48 == x)
    let t4 := t4 &&& 0x0FFFFFFFFFFFF
    pure ⟨t0, t1, t2, t3, t4⟩
  else
    pure ⟨t0, t1, t2, t3, t4⟩

def impl_normalizes_to_zero (chk : Bool) (r : L5) : Option Bool := do
  let t0 := r.n0
  let t1 := r.n1
  let t2 := r.n2
  let t3 := r.n3
  let t4 := r.n4
  let x := t4 >>> 48
  let t4 := t4 &&& 0x0FFFFFFFFFFFF
  let t0 := t0 + x * 0x1000003D1
  let t1 := t1 + (t0 >>> 52)
  let t0 := t0 &&& 0xFFFFFFFFFFFFF
  let z0 := t0
  let z1 := t0 ^^^ 0x1000003D0
  let t2 := t2 + (t1 >>> 52)
  let t1 := t1 &&& 0xFFFFFFFFFFFFF
  let z0 := z0 ||| t1
  let z1 := z1 &&& t1
  let t3 := t3 + (t2 >>> 52)
  let t2 := t2 &&& 0xFFFFFFFFFFFFF
  let z0 := z0 ||| t2
  let z1 := z1 &&& t2
  let t4 := t4 + (t3 >>> 52)
  let t3 := t3 &&& 0xFFFFFFFFFFFFF
  let z0 := z0 ||| t3
  let z1 := z1 &&& t3
  let z0 := z0 ||| t4
  let z1 := z1 &&& (t4 ^^^ 0xF000000000000)
  vcheck chk (t4 >>> 49 == 0)
  pure (z0 == 0 || z1 == 0xFFFFFFFFFFFFF)

def impl_normalizes_to_zero_var (chk : Bool) (r : L5) : Option Bool := do
  let t0 := r.n0
  let t4 := r.n4
  let x := t4 >>> 48
  let t0 := t0 + x * 0x1000003D1
  let z0 := t0 &&& 0xFFFFFFFFFFFFF
  let z1 := z0 ^^^ 0x1000003D0
  if z0 != 0 && z1 != 0xFFFFFFFFFFFFF then
    pure false
  else do
    let t1 := r.n1
    let t2 := r.n2
    let t3 := r.n3
    let t4 := t4 &&& 0x0FFFFFFFFFFFF
    let t1 := t1 + (t0 >>> 52)
    let t2 := t2 + (t1 >>> 52)
    let t1 := t1 &&& 0xFFFFFFFFFFFFF
    let z0 := z0 ||| t1
    let z1 := z1 &&& t1
    let t3 := t3 + (t2 >>> 52)
    let t2 := t2 &&& 0xFFFFFFFFFFFFF
    let z0 := z0 ||| t2
    let z1 := z1 &&& t2
    let t4 := t4 + (t3 >>> 52)
    let t3 := t3 &&& 0xFFFFFFFFFFFFF
    let z0 := z0 ||| t3
    let z1 := z1 &&& t3
    let z0 := z0 ||| t4
    let z1 := z1 &&& (t4 ^^^ 0xF000000000000)
    vcheck chk (t4 >>> 49 == 0)
    pure (z0 == 0 || z1 == 0xFFFFFFFFFFFFF)

def i32 (x : Int) : Option Int :=
  if -2 ^ 31 ≤ x ∧ x < 2 ^ 31 then some x else none

def vle32 (chk : Bool) (x : Int) : Option Unit :=
  if chk then do
    let s ← i32 x
    vcheck chk (decide (s ≤ 32))
  else pure ()

def bk (chk : Bool) (x : Int) : Option Int := if chk then i32 x else pure x

def impl_set_b32_mod (a : Nat → UInt8) : L5 :=
  ⟨(a 31).toUInt64
      ||| ((a 30).toUInt64 <<< 8)
      ||| ((a 29).toUInt64 <<< 16)
      ||| ((a 28).toUInt64 <<< 24)
      ||| ((a 27).toUInt64 <<< 32)
      ||| ((a 26).toUInt64 <<< 40)
      ||| (((a 25) &&& 0xF).toUInt64 <<< 48),
    (((a 25) >>> 4) &&& 0xF).toUInt64
      ||| ((a 24).toUInt64 <<< 4)
      ||| ((a 23).toUInt64 <<< 12)
      ||| ((a 22).toUInt64 <<< 20)
      ||| ((a 21).toUInt64 <<< 28)
      ||| ((a 20).toUInt64 <<< 36)
      ||| ((a 19).toUInt64 <<< 44),
    (a 18).toUInt64
      ||| ((a 17).toUInt64 <<< 8)
      ||| ((a 16).toUInt64 <<< 16)
      ||| ((a 15).toUInt64 <<< 24)
      ||| ((a 14).toUInt64 <<< 32)
      ||| ((a 13).toUInt64 <<< 40)
      ||| (((a 12) &&& 0xF).toUInt64 <<< 48),
    (((a 12) >>> 4) &&& 0xF).toUInt64
      ||| ((a 11).toUInt64 <<< 4)
      ||| ((a 10).toUInt64 <<< 12)
      ||| ((a 9).toUInt64 <<< 20)
      ||| ((a 8).toUInt64 <<< 28)
      ||| ((a 7).toUInt64 <<< 36)
      ||| ((a 6).toUInt64 <<< 44),
    (a 5).toUInt64
      ||| ((a 4).toUInt64 <<< 8)
      ||| ((a 3).toUInt64 <<< 16)
      ||| ((a 2).toUInt64 <<< 24)
      ||| ((a 1).toUInt64 <<< 32)
      ||| ((a 0).toUInt64 <<< 40)⟩

def impl_set_b32_limit (a : Nat → UInt8) : L5 × Bool :=
  let r := impl_set_b32_mod a
  (r, !(r.n4 == 0x0FFFFFFFFFFFF && (r.n3 &&& r.n2 &&& r.n1) == 0xFFFFFFFFFFFFF && r.n0 ≥ 0xFFFFEFFFFFC2F))

def write_be64 (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def impl_get_b32 (a : L5) : List UInt8 :=
  write_be64 ((a.n4 <<< 16) ||| (a.n3 >>> 36)) ++
  write_be64 ((a.n3 <<< 28) ||| (a.n2 >>> 24)) ++
  write_be64 ((a.n2 <<< 40) ||| (a.n1 >>> 12)) ++
  write_be64 ((a.n1 <<< 52) ||| a.n0)

def impl_negate_unchecked (chk : Bool) (a : L5) (m : Int) : Option L5 := do
  let m1 ← i32 (m + 1)
  vcheck chk ((0xFFFFEFFFFFC2F : UInt64) * 2 * UInt64.ofInt m1 ≥ (0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m)
  vcheck chk ((0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m1 ≥ (0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m)
  vcheck chk ((0x0FFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m1 ≥ (0x0FFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m)
  pure ⟨(0xFFFFEFFFFFC2F : UInt64) * 2 * UInt64.ofInt m1 - a.n0,
    (0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m1 - a.n1,
    (0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m1 - a.n2,
    (0xFFFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m1 - a.n3,
    (0x0FFFFFFFFFFFF : UInt64) * 2 * UInt64.ofInt m1 - a.n4⟩

def impl_mul_int_unchecked (r : L5) (a : Int) : L5 :=
  ⟨r.n0 * UInt64.ofInt a, r.n1 * UInt64.ofInt a, r.n2 * UInt64.ofInt a, r.n3 * UInt64.ofInt a, r.n4 * UInt64.ofInt a⟩

def impl_add_int (r : L5) (a : Int) : L5 := { r with n0 := r.n0 + UInt64.ofInt a }

def impl_add (r a : L5) : L5 := ⟨r.n0 + a.n0, r.n1 + a.n1, r.n2 + a.n2, r.n3 + a.n3, r.n4 + a.n4⟩

def impl_half (chk : Bool) (r : L5) : Option L5 := do
  let t0 := r.n0
  let t1 := r.n1
  let t2 := r.n2
  let t3 := r.n3
  let t4 := r.n4
  let one : UInt64 := 1
  let mask := (-(t0 &&& one)) >>> 12
  let t0 := t0 + (0xFFFFEFFFFFC2F &&& mask)
  let t1 := t1 + mask
  let t2 := t2 + mask
  let t3 := t3 + mask
  let t4 := t4 + (mask >>> 4)
  vcheck chk ((t0 &&& one) == 0)
  pure ⟨(t0 >>> 1) + ((t1 &&& one) <<< 51), (t1 >>> 1) + ((t2 &&& one) <<< 51), (t2 >>> 1) + ((t3 &&& one) <<< 51),
    (t3 >>> 1) + ((t4 &&& one) <<< 51), t4 >>> 1⟩

def from_signed62 (chk : Bool) (a : S62) : Option L5 := do
  let M52 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 12
  let a0 := a.v0.toUInt64
  let a1 := a.v1.toUInt64
  let a2 := a.v2.toUInt64
  let a3 := a.v3.toUInt64
  let a4 := a.v4.toUInt64
  vcheck chk (a0 >>> 62 == 0)
  vcheck chk (a1 >>> 62 == 0)
  vcheck chk (a2 >>> 62 == 0)
  vcheck chk (a3 >>> 62 == 0)
  vcheck chk (a4 >>> 8 == 0)
  pure ⟨a0 &&& M52, (a0 >>> 52 ||| a1 <<< 10) &&& M52, (a1 >>> 42 ||| a2 <<< 20) &&& M52,
    (a2 >>> 32 ||| a3 <<< 30) &&& M52, a3 >>> 22 ||| a4 <<< 40⟩

def to_signed62 (a : L5) : S62 :=
  let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
  let a0 := a.n0
  let a1 := a.n1
  let a2 := a.n2
  let a3 := a.n3
  let a4 := a.n4
  ⟨((a0 ||| a1 <<< 52) &&& M62).toInt64, ((a1 >>> 10 ||| a2 <<< 42) &&& M62).toInt64,
    ((a2 >>> 20 ||| a3 <<< 32) &&& M62).toInt64, ((a3 >>> 30 ||| a4 <<< 22) &&& M62).toInt64, (a4 >>> 40).toInt64⟩

def const_modinfo_fe : ModInfo := ⟨⟨-0x1000003D1, 0, 0, 0, 256⟩, 0x27C7F6E22DDACACF⟩

def fe_normalize (chk : Bool) (r : Fe) : Option Fe := do
  fe_verify chk r
  let n ← impl_normalize chk r.n
  let r : Fe := ⟨n, 1, 1⟩
  fe_verify chk r
  pure r

def fe_normalize_weak (chk : Bool) (r : Fe) : Option Fe := do
  fe_verify chk r
  let n ← impl_normalize_weak chk r.n
  let r : Fe := ⟨n, 1, r.normalized⟩
  fe_verify chk r
  pure r

def fe_normalize_var (chk : Bool) (r : Fe) : Option Fe := do
  fe_verify chk r
  let n ← impl_normalize_var chk r.n
  let r : Fe := ⟨n, 1, 1⟩
  fe_verify chk r
  pure r

def fe_normalizes_to_zero (chk : Bool) (r : Fe) : Option Bool := do
  fe_verify chk r
  impl_normalizes_to_zero chk r.n

def fe_normalizes_to_zero_var (chk : Bool) (r : Fe) : Option Bool := do
  fe_verify chk r
  impl_normalizes_to_zero_var chk r.n

def fe_add_int (chk : Bool) (r : Fe) (a : Int) : Option Fe := do
  vcheck chk (decide (0 ≤ a ∧ a ≤ 0x7FFF))
  fe_verify chk r
  let mag ← bk chk (r.magnitude + 1)
  let r : Fe := ⟨impl_add_int r.n a, mag, 0⟩
  fe_verify chk r
  pure r

def fe_set_b32_mod (chk : Bool) (a : Nat → UInt8) : Option Fe := do
  let r : Fe := ⟨impl_set_b32_mod a, 1, 0⟩
  fe_verify chk r
  pure r

def fe_set_b32_limit (chk : Bool) (r : Fe) (a : Nat → UInt8) : Option (Fe × Bool) := do
  let (n, ok) := impl_set_b32_limit a
  if ok then do
    let r : Fe := ⟨n, 1, 1⟩
    fe_verify chk r
    pure (r, true)
  else
    pure (⟨n, -1, r.normalized⟩, false)

def fe_get_b32 (chk : Bool) (a : Fe) : Option (List UInt8) := do
  fe_verify chk a
  vcheck chk (a.normalized != 0)
  pure (impl_get_b32 a.n)

def fe_negate_unchecked (chk : Bool) (a : Fe) (m : Int) : Option Fe := do
  fe_verify chk a
  vcheck chk (decide (m ≥ 0 ∧ m ≤ 31))
  verify_magnitude chk a m
  let n ← impl_negate_unchecked chk a.n m
  let r : Fe := ⟨n, m + 1, 0⟩
  fe_verify chk r
  pure r

def fe_mul_int_unchecked (chk : Bool) (r : Fe) (a : Int) : Option Fe := do
  fe_verify chk r
  vcheck chk (decide (a ≥ 0 ∧ a ≤ 32))
  vle32 chk (a * r.magnitude)
  let mag ← bk chk (r.magnitude * a)
  let r : Fe := ⟨impl_mul_int_unchecked r.n a, mag, 0⟩
  fe_verify chk r
  pure r

def fe_add (chk : Bool) (r a : Fe) : Option Fe := do
  fe_verify chk r
  fe_verify chk a
  vle32 chk (r.magnitude + a.magnitude)
  let mag ← bk chk (r.magnitude + a.magnitude)
  let r : Fe := ⟨impl_add r.n a.n, mag, 0⟩
  fe_verify chk r
  pure r

def fe_mul (chk : Bool) (a b : Fe) : Option Fe := do
  fe_verify chk a
  fe_verify chk b
  verify_magnitude chk a 8
  verify_magnitude chk b 8
  let n ← mul_inner chk a.n b.n
  let r : Fe := ⟨n, 1, 0⟩
  fe_verify chk r
  pure r

def fe_sqr (chk : Bool) (a : Fe) : Option Fe := do
  fe_verify chk a
  verify_magnitude chk a 8
  let n ← sqr_inner chk a.n
  let r : Fe := ⟨n, 1, 0⟩
  fe_verify chk r
  pure r

def fe_half (chk : Bool) (r : Fe) : Option Fe := do
  fe_verify chk r
  verify_magnitude chk r 31
  let n ← impl_half chk r.n
  let r : Fe := ⟨n, (r.magnitude >>> 1) + 1, 0⟩
  fe_verify chk r
  pure r

def impl_inv (chk : Bool) (x : Fe) : Option L5 := do
  let tmp := x
  let tmp ← fe_normalize chk tmp
  let s := to_signed62 tmp.n
  let s ← modinv64 chk s const_modinfo_fe
  from_signed62 chk s

def impl_inv_var (chk : Bool) (fuel : Nat) (x : Fe) : Option L5 := do
  let tmp := x
  let tmp ← fe_normalize_var chk tmp
  let s := to_signed62 tmp.n
  let s ← modinv64_var chk fuel s const_modinfo_fe
  from_signed62 chk s

def fe_inv (chk : Bool) (x : Fe) : Option Fe := do
  let input_is_zero ← fe_normalizes_to_zero chk x
  fe_verify chk x
  let n ← impl_inv chk x
  let r : Fe := ⟨n, if x.magnitude > 0 then 1 else 0, 1⟩
  let z ← fe_normalizes_to_zero chk r
  vcheck chk (z == input_is_zero)
  fe_verify chk r
  pure r

def fe_inv_var (chk : Bool) (fuel : Nat) (x : Fe) : Option Fe := do
  let input_is_zero ← fe_normalizes_to_zero chk x
  fe_verify chk x
  let n ← impl_inv_var chk fuel x
  let r : Fe := ⟨n, if x.magnitude > 0 then 1 else 0, 1⟩
  let z ← fe_normalizes_to_zero chk r
  vcheck chk (z == input_is_zero)
  fe_verify chk r
  pure r

def impl_set_int (a : Int) : L5 := ⟨UInt64.ofInt a, 0, 0, 0, 0⟩

def fe_set_int (chk : Bool) (a : Int) : Option Fe := do
  vcheck chk (decide (0 ≤ a ∧ a ≤ 0x7FFF))
  let r : Fe := ⟨impl_set_int a, if a != 0 then 1 else 0, 1⟩
  fe_verify chk r
  pure r

def impl_is_zero (a : L5) : Bool := (a.n0 ||| a.n1 ||| a.n2 ||| a.n3 ||| a.n4) == 0

def fe_is_zero (chk : Bool) (a : Fe) : Option Bool := do
  fe_verify chk a
  vcheck chk (a.normalized != 0)
  pure (impl_is_zero a.n)

def impl_is_odd (a : L5) : UInt64 := a.n0 &&& 1

def fe_is_odd (chk : Bool) (a : Fe) : Option UInt64 := do
  fe_verify chk a
  vcheck chk (a.normalized != 0)
  pure (impl_is_odd a.n)

def cmp_limb (x y : UInt64) (k : Int) : Int := if x > y then 1 else if x < y then -1 else k

def impl_cmp_var (a b : L5) : Int :=
  cmp_limb a.n4 b.n4 (cmp_limb a.n3 b.n3 (cmp_limb a.n2 b.n2 (cmp_limb a.n1 b.n1 (cmp_limb a.n0 b.n0 0))))

def fe_cmp_var (chk : Bool) (a b : Fe) : Option Int := do
  fe_verify chk a
  fe_verify chk b
  vcheck chk (a.normalized != 0)
  vcheck chk (b.normalized != 0)
  pure (impl_cmp_var a.n b.n)

def fe_equal (chk : Bool) (a b : Fe) : Option Bool := do
  fe_verify chk a
  fe_verify chk b
  verify_magnitude chk a 1
  verify_magnitude chk b 30
  let na ← fe_negate_unchecked chk a 1
  let na ← fe_add chk na b
  fe_normalizes_to_zero chk na

def impl_cmov (chk : Bool) (r a : L5) (flag : Int) : Option L5 := do
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  let mask0 := UInt64.ofInt flag + ~~~(0 : UInt64)
  let mask1 := ~~~mask0
  pure ⟨(r.n0 &&& mask0) ||| (a.n0 &&& mask1), (r.n1 &&& mask0) ||| (a.n1 &&& mask1),
    (r.n2 &&& mask0) ||| (a.n2 &&& mask1), (r.n3 &&& mask0) ||| (a.n3 &&& mask1),
    (r.n4 &&& mask0) ||| (a.n4 &&& mask1)⟩

def fe_cmov (chk : Bool) (r a : Fe) (flag : Int) : Option Fe := do
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  fe_verify chk a
  fe_verify chk r
  let n ← impl_cmov chk r.n a.n flag
  let mag := if a.magnitude > r.magnitude then a.magnitude else r.magnitude
  let nrm := if a.normalized != 0 then r.normalized else 0
  let o : Fe := ⟨n, mag, nrm⟩
  fe_verify chk o
  pure o

structure St where
  s0 : UInt64
  s1 : UInt64
  s2 : UInt64
  s3 : UInt64

def impl_to_storage (a : L5) : St :=
  ⟨a.n0 ||| a.n1 <<< 52, a.n1 >>> 12 ||| a.n2 <<< 40, a.n2 >>> 24 ||| a.n3 <<< 28, a.n3 >>> 36 ||| a.n4 <<< 16⟩

def fe_to_storage (chk : Bool) (a : Fe) : Option St := do
  fe_verify chk a
  vcheck chk (a.normalized != 0)
  pure (impl_to_storage a.n)

def impl_from_storage (a : St) : L5 :=
  ⟨a.s0 &&& 0xFFFFFFFFFFFFF, a.s0 >>> 52 ||| ((a.s1 <<< 12) &&& 0xFFFFFFFFFFFFF),
    a.s1 >>> 40 ||| ((a.s2 <<< 24) &&& 0xFFFFFFFFFFFFF), a.s2 >>> 28 ||| ((a.s3 <<< 36) &&& 0xFFFFFFFFFFFFF),
    a.s3 >>> 16⟩

def fe_from_storage (chk : Bool) (a : St) : Option Fe := do
  let r : Fe := ⟨impl_from_storage a, 1, 1⟩
  fe_verify chk r
  pure r

def storage_cmov (chk : Bool) (r a : St) (flag : Int) : Option St := do
  vcheck chk (decide (flag = 0 ∨ flag = 1))
  let mask0 := UInt64.ofInt flag + ~~~(0 : UInt64)
  let mask1 := ~~~mask0
  pure ⟨(r.s0 &&& mask0) ||| (a.s0 &&& mask1), (r.s1 &&& mask0) ||| (a.s1 &&& mask1),
    (r.s2 &&& mask0) ||| (a.s2 &&& mask1), (r.s3 &&& mask0) ||| (a.s3 &&& mask1)⟩

def sqrn (chk : Bool) : Nat → Fe → Option Fe
  | 0, x => pure x
  | n + 1, x => do
    let x ← fe_sqr chk x
    sqrn chk n x

def fe_sqrt (chk : Bool) (a : Fe) : Option (Fe × Bool) := do
  fe_verify chk a
  verify_magnitude chk a 8
  let x2 ← fe_sqr chk a
  let x2 ← fe_mul chk x2 a
  let x3 ← fe_sqr chk x2
  let x3 ← fe_mul chk x3 a
  let x6 ← sqrn chk 3 x3
  let x6 ← fe_mul chk x6 x3
  let x9 ← sqrn chk 3 x6
  let x9 ← fe_mul chk x9 x3
  let x11 ← sqrn chk 2 x9
  let x11 ← fe_mul chk x11 x2
  let x22 ← sqrn chk 11 x11
  let x22 ← fe_mul chk x22 x11
  let x44 ← sqrn chk 22 x22
  let x44 ← fe_mul chk x44 x22
  let x88 ← sqrn chk 44 x44
  let x88 ← fe_mul chk x88 x44
  let x176 ← sqrn chk 88 x88
  let x176 ← fe_mul chk x176 x88
  let x220 ← sqrn chk 44 x176
  let x220 ← fe_mul chk x220 x44
  let x223 ← sqrn chk 3 x220
  let x223 ← fe_mul chk x223 x3
  let t1 ← sqrn chk 23 x223
  let t1 ← fe_mul chk t1 x22
  let t1 ← sqrn chk 6 t1
  let t1 ← fe_mul chk t1 x2
  let t1 ← fe_sqr chk t1
  let r ← fe_sqr chk t1
  let t1 ← fe_sqr chk r
  let ret ← fe_equal chk t1 a
  if chk then
    if !ret then do
      let t1 ← fe_negate_unchecked chk t1 1
      let t1 ← fe_normalize_var chk t1
      let e ← fe_equal chk t1 a
      vcheck chk e
  pure (r, ret)

def impl_is_square_var (chk : Bool) (x : Fe) : Option Bool := do
  let tmp ← fe_normalize_var chk x
  let z ← fe_is_zero chk tmp
  if z then return true
  let s := to_signed62 tmp.n
  let jac ← jacobi64_maybe_var chk s const_modinfo_fe
  if jac == 0 then do
    let (_, ret) ← fe_sqrt chk tmp
    pure ret
  else pure (decide (jac ≥ 0))

def fe_is_square_var (chk : Bool) (x : Fe) : Option Bool :=
  if chk then do
    fe_verify chk x
    let ret ← impl_is_square_var chk x
    let tmp ← fe_normalize_weak chk x
    let (_, r2) ← fe_sqrt chk tmp
    vcheck chk (ret == r2)
    pure ret
  else impl_is_square_var chk x

end Field
