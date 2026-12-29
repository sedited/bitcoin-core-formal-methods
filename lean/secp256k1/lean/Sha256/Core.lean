import Sha256.CoreTransform

namespace CoreSha

open Sha256 (St)

structure CSHA256 where
  s : St
  buf : List UInt8
  bytes : UInt64

abbrev TransformType := St → List UInt8 → Nat → Option St

def generic : TransformType := fun s chunk blocks => Transform blocks s chunk

def memcpy (dst : List UInt8) (off : Nat) (src : List UInt8) (n : Nat) : Option (List UInt8) :=
  if off + n ≤ dst.length ∧ n ≤ src.length then some (dst.take off ++ src.take n ++ dst.drop (off + n)) else none

def create (buf : List UInt8) : CSHA256 := ⟨Initialize, buf, 0⟩

def Write (tr : TransformType) (hash : CSHA256) (data : List UInt8) : Option CSHA256 := do
  let len : UInt64 := UInt64.ofNat data.length
  let bufsize := hash.bytes % 64
  (if bufsize ≠ 0 ∧ bufsize + len ≥ 64 then do
      let buf ← memcpy hash.buf bufsize.toNat data (64 - bufsize).toNat
      let bytes := hash.bytes + (64 - bufsize)
      let data := data.drop (64 - bufsize).toNat
      let s ← tr hash.s buf 1
      pure (s, buf, bytes, data, (0 : UInt64))
    else pure (hash.s, hash.buf, hash.bytes, data, bufsize)) >>= fun (s, buf, bytes, data, bufsize) => do
  (if data.length ≥ 64 then do
      let blocks := data.length / 64
      let s ← tr s data blocks
      pure (s, data.drop (64 * blocks), bytes + UInt64.ofNat (64 * blocks))
    else pure (s, data, bytes)) >>= fun (s, data, bytes) => do
  if data.length > 0 then do
    let buf ← memcpy buf bufsize.toNat data data.length
    pure ⟨s, buf, bytes + UInt64.ofNat data.length⟩
  else pure ⟨s, buf, bytes⟩

def WriteBE32 (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def WriteBE64 (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8, (x >>> 24).toUInt8,
   (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def pad : List UInt8 := 0x80 :: List.replicate 63 0

def Finalize (tr : TransformType) (hash : CSHA256) : Option (List UInt8 × CSHA256) := do
  let sizedesc := WriteBE64 (hash.bytes <<< 3)
  let hash ← Write tr hash (pad.take (1 + ((119 - hash.bytes % 64) % 64)).toNat)
  let hash ← Write tr hash sizedesc
  let s := hash.s
  pure (WriteBE32 s.a ++ WriteBE32 s.b ++ WriteBE32 s.c ++ WriteBE32 s.d ++ WriteBE32 s.e ++ WriteBE32 s.f ++
    WriteBE32 s.g ++ WriteBE32 s.h, hash)

def Reset (hash : CSHA256) : CSHA256 := { hash with bytes := 0, s := Initialize }

def GetSHA256 (tr : TransformType) (ctx : CSHA256) : Option (List UInt8) := do
  let (result, _) ← Finalize tr ctx
  pure result

def TaggedHash (tr : TransformType) (wbuf hbuf : List UInt8) (tag : List UInt8) : Option CSHA256 := do
  let writer := create wbuf
  let h ← Write tr (create hbuf) tag
  let (taghash, _) ← Finalize tr h
  let writer ← Write tr writer taghash
  Write tr writer taghash

def ComputeTapTweakHash (tr : TransformType) (hasher : CSHA256) (keydata : List UInt8)
    (merkle_root : Option (List UInt8)) : Option (List UInt8) :=
  match merkle_root with
  | none => do
    let w ← Write tr hasher keydata
    GetSHA256 tr w
  | some root => do
    let w ← Write tr hasher keydata
    let w ← Write tr w root
    GetSHA256 tr w

def tapTweakTag : List UInt8 := Sha256.ascii "TapTweak"

def taggedHashSpec (tag x : List UInt8) : List UInt8 :=
  Sha256.sha256 (Sha256.sha256 tag ++ Sha256.sha256 tag ++ x)

end CoreSha
