import Common.Bytes

namespace MurmurCore

open Bytes

def rotl (x : UInt32) (n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

def ReadLE32 (d : List UInt8) (off : Nat) : UInt32 := le32 ((d.drop off).take 4)

def getD (d : List UInt8) (i : Nat) : UInt8 := d.getD i 0

def c1 : UInt32 := 0xcc9e2d51
def c2 : UInt32 := 0x1b873593

def blockStep (blocks : List UInt8) (h1 : UInt32) (i : Nat) : UInt32 :=
  let k1 := ReadLE32 blocks (i * 4)
  let k1 := k1 * c1
  let k1 := rotl k1 15
  let k1 := k1 * c2
  let h1 := h1 ^^^ k1
  let h1 := rotl h1 13
  h1 * 5 + 0xe6546b64

def MurmurHash3 (nHashSeed : UInt32) (vDataToHash : List UInt8) : UInt32 :=
  let h1 := nHashSeed
  let nblocks := vDataToHash.length / 4
  let h1 := (List.range nblocks).foldl (blockStep vDataToHash) h1
  let tail := vDataToHash.drop (nblocks * 4)
  let k1 : UInt32 := 0
  let sw := vDataToHash.length % 4
  let k1 := if sw = 3 then k1 ^^^ ((getD tail 2).toUInt32 <<< 16) else k1
  let k1 := if sw = 3 ∨ sw = 2 then k1 ^^^ ((getD tail 1).toUInt32 <<< 8) else k1
  let h1 := if sw = 3 ∨ sw = 2 ∨ sw = 1 then
      let k1 := k1 ^^^ (getD tail 0).toUInt32
      let k1 := k1 * c1
      let k1 := rotl k1 15
      let k1 := k1 * c2
      h1 ^^^ k1
    else h1
  let h1 := h1 ^^^ UInt32.ofNat vDataToHash.length
  let h1 := h1 ^^^ (h1 >>> 16)
  let h1 := h1 * 0x85ebca6b
  let h1 := h1 ^^^ (h1 >>> 13)
  let h1 := h1 * 0xc2b2ae35
  h1 ^^^ (h1 >>> 16)

end MurmurCore
