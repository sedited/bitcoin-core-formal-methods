import Modinv.Impl
import Modinv.VarImpl

namespace Scalar

open Modinv

structure Sc where
  d0 : UInt64
  d1 : UInt64
  d2 : UInt64
  d3 : UInt64

def N_0 : UInt64 := 0xBFD25E8CD0364141
def N_1 : UInt64 := 0xBAAEDCE6AF48A03B
def N_2 : UInt64 := 0xFFFFFFFFFFFFFFFE
def N_3 : UInt64 := 0xFFFFFFFFFFFFFFFF

def b2i (b : Bool) : Int32 := if b then 1 else 0

def check_overflow (a : Sc) : Int32 :=
  let yes : Int32 := 0
  let no : Int32 := 0
  let no := no ||| b2i (a.d3 < N_3)
  let no := no ||| b2i (a.d2 < N_2)
  let yes := yes ||| (b2i (a.d2 > N_2) &&& ~~~no)
  let no := no ||| b2i (a.d1 < N_1)
  let yes := yes ||| (b2i (a.d1 > N_1) &&& ~~~no)
  let yes := yes ||| (b2i (a.d0 ≥ N_0) &&& ~~~no)
  yes

def scalar_verify (chk : Bool) (r : Sc) : Option Unit :=
  vcheck chk (check_overflow r == 0)

def is_zero (chk : Bool) (a : Sc) : Option Bool := do
  scalar_verify chk a
  pure ((a.d0 ||| a.d1 ||| a.d2 ||| a.d3) == 0)

def from_signed62 (chk : Bool) (a : S62) : Option Sc := do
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
  let r : Sc := ⟨a0 ||| a1 <<< 62, a1 >>> 2 ||| a2 <<< 60, a2 >>> 4 ||| a3 <<< 58, a3 >>> 6 ||| a4 <<< 56⟩
  scalar_verify chk r
  pure r

def to_signed62 (chk : Bool) (a : Sc) : Option S62 := do
  let M62 : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> 2
  let a0 := a.d0
  let a1 := a.d1
  let a2 := a.d2
  let a3 := a.d3
  scalar_verify chk a
  pure ⟨(a0 &&& M62).toInt64, ((a0 >>> 62 ||| a1 <<< 2) &&& M62).toInt64, ((a1 >>> 60 ||| a2 <<< 4) &&& M62).toInt64,
    ((a2 >>> 58 ||| a3 <<< 6) &&& M62).toInt64, (a3 >>> 56).toInt64⟩

def const_modinfo_scalar : ModInfo := ⟨⟨0x3FD25E8CD0364141, 0x2ABB739ABD2280EE, -0x15, 0, 256⟩, 0x34F20099AA774EC1⟩

def inverse (chk : Bool) (x : Sc) : Option Sc := do
  let zero_in ← if chk then is_zero chk x else pure false
  scalar_verify chk x
  let s ← to_signed62 chk x
  let s ← modinv64 chk s const_modinfo_scalar
  let r ← from_signed62 chk s
  scalar_verify chk r
  if chk then do
    let z ← is_zero chk r
    vcheck chk (z == zero_in)
  else pure ()
  pure r

def inverse_var (chk : Bool) (fuel : Nat) (x : Sc) : Option Sc := do
  let zero_in ← if chk then is_zero chk x else pure false
  scalar_verify chk x
  let s ← to_signed62 chk x
  let s ← modinv64_var chk fuel s const_modinfo_scalar
  let r ← from_signed62 chk s
  scalar_verify chk r
  if chk then do
    let z ← is_zero chk r
    vcheck chk (z == zero_in)
  else pure ()
  pure r

end Scalar
