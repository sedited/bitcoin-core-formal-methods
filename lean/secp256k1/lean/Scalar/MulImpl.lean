import Scalar.Arith

namespace Scalar

open Modinv

structure A3 where
  c0 : UInt64
  c1 : UInt64
  c2 : UInt64

def muladd (chk : Bool) (s : A3) (a b : UInt64) : Option A3 := do
  let t := Field.u128_mul a b
  let th := u128_hi t
  let tl := Field.u128_to_u64 t
  let c0 := s.c0 + tl
  let th := th + Field.b2u (c0 < tl)
  let c1 := s.c1 + th
  let c2 := s.c2 + Field.b2u (c1 < th)
  vcheck chk (c1 ≥ th || c2 != 0)
  pure ⟨c0, c1, c2⟩

def muladd32 (chk : Bool) (s : A3) (a b : UInt64) : Option A3 := do
  let t := Field.u128_mul a b
  let th := u128_hi t
  let tl := Field.u128_to_u64 t
  let c0 := s.c0 + tl
  let th := th + Field.b2u (c0 < tl)
  let c1 := s.c1 + th
  let c2 := (s.c2.toUInt32 + (Field.b2u (c1 < th)).toUInt32).toUInt64
  vcheck chk (c1 ≥ th || c2 != 0)
  pure ⟨c0, c1, c2⟩

def muladd_fast (chk : Bool) (s : A3) (a b : UInt64) : Option A3 := do
  let t := Field.u128_mul a b
  let th := u128_hi t
  let tl := Field.u128_to_u64 t
  let c0 := s.c0 + tl
  let th := th + Field.b2u (c0 < tl)
  let c1 := s.c1 + th
  vcheck chk (c1 ≥ th)
  pure ⟨c0, c1, s.c2⟩

def sumadd (s : A3) (a : UInt64) : A3 :=
  let c0 := s.c0 + a
  let over : UInt32 := (Field.b2u (c0 < a)).toUInt32
  let c1 := s.c1 + over.toUInt64
  let c2 := s.c2 + Field.b2u (c1 < over.toUInt64)
  ⟨c0, c1, c2⟩

def sumadd_fast (chk : Bool) (s : A3) (a : UInt64) : Option A3 := do
  let c0 := s.c0 + a
  let c1 := s.c1 + Field.b2u (c0 < a)
  vcheck chk (c1 != 0 || c0 ≥ a)
  vcheck chk (s.c2 == 0)
  pure ⟨c0, c1, s.c2⟩

def extract (s : A3) : UInt64 × A3 := (s.c0, ⟨s.c1, s.c2, 0⟩)

def extract_fast (chk : Bool) (s : A3) : Option (UInt64 × A3) := do
  vcheck chk (s.c2 == 0)
  pure (s.c0, ⟨s.c1, 0, s.c2⟩)

structure W8 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  l6 : UInt64
  l7 : UInt64

def mul_512 (chk : Bool) (a b : Sc) : Option W8 := do
  let s : A3 := ⟨0, 0, 0⟩
  let s ← muladd_fast chk s a.d0 b.d0
  let (l0, s) ← extract_fast chk s
  let s ← muladd32 chk s a.d0 b.d1
  let s ← muladd32 chk s a.d1 b.d0
  let (l1, s) := extract s
  let s ← muladd32 chk s a.d0 b.d2
  let s ← muladd32 chk s a.d1 b.d1
  let s ← muladd32 chk s a.d2 b.d0
  let (l2, s) := extract s
  let s ← muladd32 chk s a.d0 b.d3
  let s ← muladd32 chk s a.d1 b.d2
  let s ← muladd32 chk s a.d2 b.d1
  let s ← muladd32 chk s a.d3 b.d0
  let (l3, s) := extract s
  let s ← muladd32 chk s a.d1 b.d3
  let s ← muladd32 chk s a.d2 b.d2
  let s ← muladd32 chk s a.d3 b.d1
  let (l4, s) := extract s
  let s ← muladd32 chk s a.d2 b.d3
  let s ← muladd32 chk s a.d3 b.d2
  let (l5, s) := extract s
  let s ← muladd_fast chk s a.d3 b.d3
  let (l6, s) ← extract_fast chk s
  vcheck chk (s.c1 == 0)
  let l7 := s.c0
  pure ⟨l0, l1, l2, l3, l4, l5, l6, l7⟩

def red385 (chk : Bool) (l : W8) : Option (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt32) := do
  let n0 := l.l4
  let n1 := l.l5
  let n2 := l.l6
  let n3 := l.l7
  let s : A3 := ⟨l.l0, 0, 0⟩
  let s ← muladd_fast chk s n0 N_C_0
  let (m0, s) ← extract_fast chk s
  let s ← sumadd_fast chk s l.l1
  let s ← muladd chk s n1 N_C_0
  let s ← muladd chk s n0 N_C_1
  let (m1, s) := extract s
  let s := sumadd s l.l2
  let s ← muladd chk s n2 N_C_0
  let s ← muladd chk s n1 N_C_1
  let s := sumadd s n0
  let (m2, s) := extract s
  let s := sumadd s l.l3
  let s ← muladd chk s n3 N_C_0
  let s ← muladd chk s n2 N_C_1
  let s := sumadd s n1
  let (m3, s) := extract s
  let s ← muladd chk s n3 N_C_1
  let s := sumadd s n2
  let (m4, s) := extract s
  let s ← sumadd_fast chk s n3
  let (m5, s) ← extract_fast chk s
  vcheck chk (s.c0 ≤ 1)
  let m6 : UInt32 := s.c0.toUInt32
  pure (m0, m1, m2, m3, m4, m5, m6)

def red258 (chk : Bool) (m0 m1 m2 m3 m4 m5 : UInt64) (m6 : UInt32) :
    Option (UInt64 × UInt64 × UInt64 × UInt64 × UInt32) := do
  let s : A3 := ⟨m0, 0, 0⟩
  let s ← muladd_fast chk s m4 N_C_0
  let (p0, s) ← extract_fast chk s
  let s ← sumadd_fast chk s m1
  let s ← muladd chk s m5 N_C_0
  let s ← muladd chk s m4 N_C_1
  let (p1, s) := extract s
  let s := sumadd s m2
  let s ← muladd chk s m6.toUInt64 N_C_0
  let s ← muladd chk s m5 N_C_1
  let s := sumadd s m4
  let (p2, s) := extract s
  let s ← sumadd_fast chk s m3
  let s ← muladd_fast chk s m6.toUInt64 N_C_1
  let s ← sumadd_fast chk s m5
  let (p3, s) ← extract_fast chk s
  let p4 : UInt32 := (s.c0 + m6.toUInt64).toUInt32
  vcheck chk (p4 ≤ 2)
  pure (p0, p1, p2, p3, p4)

def red256 (chk : Bool) (p0 p1 p2 p3 : UInt64) (p4 : UInt32) : Option Sc := do
  let c := p0.toNat
  let c := Field.u128_accum_mul c N_C_0 p4.toUInt64
  let d0 := Field.u128_to_u64 c
  let c ← Field.u128_rshift chk c 64
  let c := Field.u128_accum_u64 c p1
  let c := Field.u128_accum_mul c N_C_1 p4.toUInt64
  let d1 := Field.u128_to_u64 c
  let c ← Field.u128_rshift chk c 64
  let c := Field.u128_accum_u64 c p2
  let c := Field.u128_accum_u64 c p4.toUInt64
  let d2 := Field.u128_to_u64 c
  let c ← Field.u128_rshift chk c 64
  let c := Field.u128_accum_u64 c p3
  let d3 := Field.u128_to_u64 c
  let cc := u128_hi c
  let r : Sc := ⟨d0, d1, d2, d3⟩
  let (r, _) ← reduce chk r (cc + UInt64.ofInt (check_overflow r).toInt).toUInt32
  pure r

def reduce_512 (chk : Bool) (l : W8) : Option Sc := do
  let (m0, m1, m2, m3, m4, m5, m6) ← red385 chk l
  let (p0, p1, p2, p3, p4) ← red258 chk m0 m1 m2 m3 m4 m5 m6
  red256 chk p0 p1 p2 p3 p4

def mul (chk : Bool) (a b : Sc) : Option Sc := do
  scalar_verify chk a
  scalar_verify chk b
  let l ← mul_512 chk a b
  let r ← reduce_512 chk l
  scalar_verify chk r
  pure r

def getl (l : W8) (i : UInt32) : Option UInt64 :=
  if i = 0 then some l.l0 else if i = 1 then some l.l1 else if i = 2 then some l.l2
  else if i = 3 then some l.l3 else if i = 4 then some l.l4 else if i = 5 then some l.l5
  else if i = 6 then some l.l6 else if i = 7 then some l.l7 else none

def shword (l : W8) (shift : UInt32) (k : UInt32) (lim1 lim2 : UInt32) : Option UInt64 :=
  if shift < lim1 then do
    let x ← getl l (k + (shift >>> (6 : UInt32)))
    let y ← (if shift < lim2 && (shift &&& 0x3F) != 0 then do
        let z ← getl l (k + 1 + (shift >>> (6 : UInt32)))
        pure (z <<< (64 - (shift &&& 0x3F)).toUInt64)
      else pure 0 : Option UInt64)
    pure (x >>> (shift &&& 0x3F).toUInt64 ||| y)
  else pure 0

def mul_shift_var (chk : Bool) (a b : Sc) (shift : UInt32) : Option Sc := do
  scalar_verify chk a
  scalar_verify chk b
  vcheck chk (shift ≥ 256)
  let l ← mul_512 chk a b
  let d0 ← shword l shift 0 512 448
  let d1 ← shword l shift 1 448 384
  let d2 ← shword l shift 2 384 320
  let d3 ← (if shift < 320 then do
      let x ← getl l ((3 : UInt32) + (shift >>> (6 : UInt32)))
      pure (x >>> (shift &&& 0x3F).toUInt64)
    else pure 0 : Option UInt64)
  let lb ← getl l ((shift - 1) >>> 6)
  let bit := (lb >>> ((shift - 1) &&& 0x3f).toUInt64) &&& 1
  let r ← cadd_bit chk ⟨d0, d1, d2, d3⟩ 0 (bit.toNat : Int)
  scalar_verify chk r
  pure r

def const_lambda : Sc := ⟨0xDF02967C1B23BD72, 0x122E22EA20816678, 0xA5261C028812645A, 0x5363AD4CC05C30E0⟩
def minus_b1 : Sc := ⟨0x6F547FA90ABFE4C3, 0xE4437ED6010E8828, 0, 0⟩
def minus_b2 : Sc := ⟨0xD765CDA83DB1562C, 0x8A280AC50774346D, 0xFFFFFFFFFFFFFFFE, 0xFFFFFFFFFFFFFFFF⟩
def g1 : Sc := ⟨0xE893209A45DBB031, 0x3DAA8A1471E8CA7F, 0xE86C90E49284EB15, 0x3086D221A7D46BCD⟩
def g2 : Sc := ⟨0x1571B4AE8AC47F71, 0x221208AC9DF506C6, 0x6F547FA90ABFE4C4, 0xE4437ED6010E8828⟩

def k1_bound : List UInt8 := [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0xa2, 0xa8, 0x91, 0x8c, 0xa8, 0x5b, 0xaf, 0xe2, 0x20, 0x16, 0xd0, 0xb9, 0x17, 0xe4, 0xdd, 0x77]
def k2_bound : List UInt8 := [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x8a, 0x65, 0x28, 0x7b, 0xd4, 0x71, 0x79, 0xfb, 0x2b, 0xe0, 0x88, 0x46, 0xce, 0xa2, 0x67, 0xed]

def memcmp_var : List UInt8 → List UInt8 → Int
  | x :: xs, y :: ys => if (x.toNat : Int) - y.toNat != 0 then (x.toNat : Int) - y.toNat else memcmp_var xs ys
  | _, _ => 0

def split_lambda_verify (chk : Bool) (r1 r2 k : Sc) : Option Unit := do
  let s ← mul chk const_lambda r2
  let (s, _) ← add chk s r1
  let e ← eq chk s k
  vcheck chk e
  let s ← negate chk r1
  let buf1 ← get_b32 chk r1
  let buf2 ← get_b32 chk s
  vcheck chk (decide (memcmp_var buf1 k1_bound < 0) || decide (memcmp_var buf2 k1_bound < 0))
  let s ← negate chk r2
  let buf1 ← get_b32 chk r2
  let buf2 ← get_b32 chk s
  vcheck chk (decide (memcmp_var buf1 k2_bound < 0) || decide (memcmp_var buf2 k2_bound < 0))

def split_lambda (chk : Bool) (k : Sc) : Option (Sc × Sc) := do
  scalar_verify chk k
  let c1 ← mul_shift_var chk k g1 384
  let c2 ← mul_shift_var chk k g2 384
  let c1 ← mul chk c1 minus_b1
  let c2 ← mul chk c2 minus_b2
  let (r2, _) ← add chk c1 c2
  let r1 ← mul chk r2 const_lambda
  let r1 ← negate chk r1
  let (r1, _) ← add chk r1 k
  scalar_verify chk r1
  scalar_verify chk r2
  if chk then split_lambda_verify chk r1 r2 k
  pure (r1, r2)

end Scalar
