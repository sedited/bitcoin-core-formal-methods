import Sha256.CoreD64Impl

namespace CoreSha

open Sha256 (St)

abbrev TransformD64Type := List UInt8 → Option (List UInt8)

def padding1 : List UInt8 :=
  [0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0,    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0,    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0,    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]

def buffer2 : List UInt8 :=
  [0,    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0,    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0,    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]

def stateBytes (s : St) : List UInt8 :=
  WriteBE32 s.a ++ WriteBE32 s.b ++ WriteBE32 s.c ++ WriteBE32 s.d ++ WriteBE32 s.e ++ WriteBE32 s.f ++
    WriteBE32 s.g ++ WriteBE32 s.h

def TransformD64Wrapper (tr : TransformType) (inp : List UInt8) : Option (List UInt8) := do
  let s := Initialize
  let s ← tr s inp 1
  let s ← tr s padding1 1
  let buf := stateBytes s ++ buffer2.drop 32
  let s := Initialize
  let s ← tr s buf 1
  pure (stateBytes s)

def genericD64 : TransformD64Type := fun inp => some (TransformD64 inp)

structure D64Sel where
  d64 : TransformD64Type
  d64_2way : Option TransformD64Type
  d64_4way : Option TransformD64Type
  d64_8way : Option TransformD64Type

def standardSel : D64Sel := ⟨genericD64, none, none, none⟩

def wayLoop (tr : TransformD64Type) (n : Nat) (out inp : List UInt8) (blocks : Nat) :
    Option (List UInt8 × List UInt8 × Nat) :=
  if _h : 0 < n ∧ n ≤ blocks then
    (tr inp).bind fun o => wayLoop tr n (out ++ o) (inp.drop (64 * n)) (blocks - n)
  else some (out, inp, blocks)
termination_by blocks
decreasing_by omega

def optLoop (tr : Option TransformD64Type) (n : Nat) (st : List UInt8 × List UInt8 × Nat) :
    Option (List UInt8 × List UInt8 × Nat) :=
  match tr with
  | some f => wayLoop f n st.1 st.2.1 st.2.2
  | none => some st

def SHA256D64 (sel : D64Sel) (inp : List UInt8) (blocks : Nat) : Option (List UInt8) := do
  let st ← optLoop sel.d64_8way 8 ([], inp, blocks)
  let st ← optLoop sel.d64_4way 4 st
  let st ← optLoop sel.d64_2way 2 st
  let st ← wayLoop sel.d64 1 st.1 st.2.1 st.2.2
  pure st.1

end CoreSha
