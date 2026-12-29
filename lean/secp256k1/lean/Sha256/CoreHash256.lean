import Sha256.Core

namespace CoreSha

open Sha256 (St)

structure CHash256 where
  sha : CSHA256

def CHash256.Finalize (tr : TransformType) (h : CHash256) : Option (List UInt8 × CHash256) := do
  let (buf, sha) ← CoreSha.Finalize tr h.sha
  let sha := CoreSha.Reset sha
  let sha ← CoreSha.Write tr sha buf
  let (output, sha) ← CoreSha.Finalize tr sha
  pure (output, ⟨sha⟩)

def CHash256.Write (tr : TransformType) (h : CHash256) (input : List UInt8) : Option CHash256 := do
  let sha ← CoreSha.Write tr h.sha input
  pure ⟨sha⟩

def CHash256.Reset (h : CHash256) : CHash256 := ⟨CoreSha.Reset h.sha⟩

def CHash256.create (buf : List UInt8) : CHash256 := ⟨CoreSha.create buf⟩

def Hash1 (tr : TransformType) (buf in1 : List UInt8) : Option (List UInt8) := do
  let h ← (CHash256.create buf).Write tr in1
  let (result, _) ← h.Finalize tr
  pure result

def Hash2 (tr : TransformType) (buf in1 in2 : List UInt8) : Option (List UInt8) := do
  let h ← (CHash256.create buf).Write tr in1
  let h ← h.Write tr in2
  let (result, _) ← h.Finalize tr
  pure result

end CoreSha
