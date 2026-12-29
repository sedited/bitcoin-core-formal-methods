import Ffi.Common
import CoreSign.Impl
import Ecmult.Impl

namespace SecpArea.K_all

open Field Group Scalar MagGen Sign Ser CoreSign CoreVerify

def ctx0 : GenCtx := ⟨0, ⟨0, 0, 0, 0⟩, ⟨⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩, 0⟩, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩⟩

def ctxPlain : GenCtx := (ecmult_gen_context_build false Sign.prec ctx0).getD ctx0

def ctxVerify : GenCtx := (ecmult_gen_context_build true Sign.prec ctx0).getD ctx0

def ctxOf (chk : Bool) : GenCtx := if chk then ctxVerify else ctxPlain

def buf64 : List UInt8 := List.replicate 64 0

def mkkey (chk : Bool) (k : List UInt8) (c : Bool) : Option CKey := CKey.Set chk CKey.default k c

def initPub : CPubKey := ⟨0xFF :: List.replicate 64 0, by simp⟩

def hashV : U256 := ⟨List.replicate 32 1, by simp⟩

def fuel : Nat := 64

def order : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
   0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41]

def b01 (b : Bool) : UInt64 := if b then 1 else 0

def putPub (out : ByteArray) (pk : CPubKey) : ByteArray :=
  putFill (putBytes (putU64 out (UInt64.ofNat pk.size)) (pk.vch.take pk.size)) (65 - pk.size) 0

def pubEq (a b : CPubKey) : Bool := a.size == b.size && a.vch.take a.size == b.vch.take b.size

def xorAt (l : List UInt8) (i : Nat) (v : UInt8) : List UInt8 := l.set i (l.getD i 0 ^^^ v)

def spliceAt (l : List UInt8) (o : Nat) (p : List UInt8) : List UInt8 := l.take o ++ p ++ l.drop (o + p.length)

def resizeTo (l : List UInt8) (n : Nat) : List UInt8 := (l ++ List.replicate n 0).take n

def stepPub (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) (b.get! 32 != 0)
  if !key.IsValid then return putFill (putU64 .empty 2) 65 0
  let pk ← CKey.GetPubKey chk (ctxOf chk) key initPub
  pure (putPub .empty pk)

def stepSign (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) (b.get! 32 != 0)
  let tc : UInt32 := (b.get! 66).toUInt32 ||| (b.get! 67).toUInt32 <<< 8 |||
    (b.get! 68).toUInt32 <<< 16 ||| (b.get! 69).toUInt32 <<< 24
  let (ok, sig) ← CKey.Sign chk (ctxOf chk) Ecmult.ecmult fuel fuel key (slice b 33 32) (b.get! 65 != 0) tc
  pure (putFill (putBytes (putU64 (putU64 .empty (b01 ok)) (UInt64.ofNat sig.length)) sig) (72 - sig.length) 0)

def stepCompact (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) (b.get! 32 != 0)
  let (ok, sig) ← CKey.SignCompact chk (ctxOf chk) Ecmult.ecmult fuel key (slice b 33 32)
  pure (putFill (putBytes (putU64 .empty (b01 ok)) sig) (65 - sig.length) 0)

def putSchnorr : Bool × Option (List UInt8) → ByteArray
  | (ok, some sig) => putBytes (putU64 .empty (b01 ok)) sig
  | (ok, none) => putFill (putU64 .empty (b01 ok)) 64 0xAA

def merkleOf (b : ByteArray) : Option (List UInt8) := if b.get! 64 == 0 then none else some (slice b 65 32)

def stepSchnorr (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) true
  let r ← CKey.SignSchnorr chk (ctxOf chk) Ecmult.ecmult buf64 buf64 key (slice b 32 32) (merkleOf b) (slice b 97 32)
  pure (putSchnorr r)

def stepVerifyPub (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) (b.get! 32 != 0)
  if !key.IsValid then return putU64 .empty 2
  let other ← mkkey chk (slice b 34 32) (b.get! 66 != 0)
  let flip ← mkkey chk (slice b 0 32) (b.get! 32 == 0)
  let mode := (b.get! 33).toNat
  let src := if mode == 1 then other else if mode == 2 then flip else key
  let pk ← CKey.GetPubKey chk (ctxOf chk) src initPub
  let v ← CKey.VerifyPubKey chk (ctxOf chk) Ecmult.ecmult fuel fuel key pk hashV
  pure (putU64 .empty (b01 v))

def stepRecover (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) (b.get! 32 != 0)
  let mode := (b.get! 65).toNat % 8
  let pos := (b.get! 66).toNat
  let val := b.get! 67
  let hash := slice b 33 32
  let raw := slice b 69 65
  let (sok, sig) ← if key.IsValid && mode != 4 && mode != 6 && mode != 7 then do
      let (ok, s) ← CKey.SignCompact chk (ctxOf chk) Ecmult.ecmult fuel key hash
      pure (b01 ok, s)
    else pure (2, raw)
  let sig := if mode == 2 then xorAt sig (1 + pos % 64) (if val == 0 then 1 else val) else sig
  let sig := if mode == 3 then sig.set 0 val else sig
  let fl := b.get! 68
  let sig := if mode == 6 then (spliceAt sig 1 (List.replicate 16 0)).set 0 ((29 : UInt8) + (val &&& 5)) else sig
  let sig := if mode == 7 then
      (spliceAt sig (1 + (if val &&& 1 != 0 then 32 else 0)) (if val &&& 2 != 0 then order else List.replicate 32 0)).set
        0 ((27 : UInt8) + ((val >>> 2) &&& 7))
    else sig
  let sig := if mode == 5 || (fl >>> 2) % 3 == 1 then resizeTo sig (if pos % 66 == 65 then 66 else pos % 66) else sig
  let h := if fl &&& 3 == 1 then xorAt hash 0 1 else hash
  let (rok, pk) ← CPubKey.RecoverCompact chk Ecmult.ecmult initPub h sig
  let m ← if key.IsValid && rok then do
      let gp ← CKey.GetPubKey chk (ctxOf chk) key initPub
      pure (pubEq pk gp)
    else pure false
  let (hok, hpk) ← CPubKey.RecoverCompact chk Ecmult.ecmult initPub h (xorAt sig 0 2)
  let (cok, cpk) ← CPubKey.RecoverCompact chk Ecmult.ecmult initPub h (resizeTo sig 64)
  pure (putPub (putU64 (putPub (putU64 (putU64 (putPub (putU64 (putU64 .empty sok) (b01 rok)) pk) (b01 m)) (b01 hok))
    hpk) (b01 cok)) cpk)

def keyPairs (cmp : Option (List UInt8) → Option (Option (List UInt8))) (mrp alt : Option (List UInt8)) :
    Nat → Option (Option (List UInt8) × Option (List UInt8))
  | 0 =>
    let kp := KeyPair.default
    pure (kp, (KeyPair.moveAssign KeyPair.default (KeyPair.copy kp)).1)
  | 1 => do
    let src ← cmp mrp
    let (kp, src) := KeyPair.moveAssign KeyPair.default src
    let t ← cmp alt
    let other := (KeyPair.moveAssign KeyPair.default t).1
    pure (kp, KeyPair.assign other src)
  | 2 => do
    let src ← cmp mrp
    let cp := KeyPair.copy src
    pure (KeyPair.assign KeyPair.default cp, (KeyPair.moveAssign KeyPair.default src).1)
  | 3 => do
    let src := KeyPair.default
    let t ← cmp mrp
    let kp := (KeyPair.moveAssign KeyPair.default t).1
    pure (KeyPair.assign kp src, (KeyPair.moveAssign KeyPair.default (KeyPair.copy src)).1)
  | 4 => do
    let src ← cmp mrp
    let t ← cmp alt
    let kp := (KeyPair.moveAssign KeyPair.default t).1
    pure (KeyPair.assign kp src, KeyPair.assign KeyPair.default src)
  | _ => do
    let src ← cmp mrp
    let (mv, src) := KeyPair.move src
    let kp := (KeyPair.moveAssign KeyPair.default mv).1
    let t ← cmp alt
    let other := (KeyPair.moveAssign KeyPair.default t).1
    pure (kp, KeyPair.assign other src)

def stepKeyPair (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let key ← mkkey chk (slice b 0 32) true
  let alt := if b.get! 64 == 0 then some (slice b 65 32) else none
  let cmp := CKey.ComputeKeyPair chk (ctxOf chk) Ecmult.ecmult buf64 buf64 key
  let (kp, other) ← keyPairs cmp (merkleOf b) alt ((b.get! 129).toNat % 6)
  let r1 ← KeyPair.SignSchnorr chk (ctxOf chk) Ecmult.ecmult kp (slice b 32 32) (slice b 97 32)
  let r2 ← KeyPair.SignSchnorr chk (ctxOf chk) Ecmult.ecmult other (slice b 32 32) (slice b 97 32)
  pure (putSchnorr r1 ++ putSchnorr r2)

def stepSet (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let pre := (b.get! 42).toNat % 3
  let c0 := b.get! 43 != 0
  let k0 ← if pre != 0 then CKey.Set chk CKey.default (slice b 44 32) c0 else pure CKey.default
  let k0 ← if pre == 2 then CKey.Set chk k0 (slice b 44 31) (!c0) else pure k0
  let tail := putU64 (putU64 .empty (b01 k0.IsValid)) (b01 k0.compressed)
  let sel := (b.get! 40).toNat
  let key ← CKey.Set chk k0 (slice b 0 (if sel % 4 == 0 then sel / 4 % 41 else 32)) (b.get! 41 != 0)
  let d := key.data.getD []
  let out := putFill (putBytes (putU64 (putU64 (putU64 .empty (b01 key.IsValid)) (b01 key.compressed))
    (UInt64.ofNat d.length)) d) (32 - d.length) 0
  if !key.IsValid then return putFill out 73 0 ++ tail
  let pk ← CKey.GetPubKey chk (ctxOf chk) key initPub
  pure (putPub out pk ++ tail)

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => stepPub chk b
  | 1 => stepSign chk b
  | 2 => stepCompact chk b
  | 3 => stepSchnorr chk b
  | 4 => stepVerifyPub chk b
  | 5 => stepRecover chk b
  | 6 => stepKeyPair chk b
  | _ => stepSet chk b

@[export lean_secp_area_coresign]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.K_all
