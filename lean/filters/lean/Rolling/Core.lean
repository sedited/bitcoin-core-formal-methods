import Murmur.Core

namespace RollingCore

structure CRollingBloomFilter where
  nEntriesPerGeneration : Int
  nEntriesThisGeneration : Int
  nGeneration : Int
  data : Array UInt64
  nTweak : UInt32
  nHashFuncs : Int

def CeilDiv (dividend divisor : Nat) : Nat := dividend / divisor + (if dividend % divisor ≠ 0 then 1 else 0)

def FastRange32 (x n : UInt32) : UInt32 := ((x.toUInt64 * n.toUInt64) >>> 32).toUInt32

def RollingBloomHash (nHashNum : Nat) (nTweak : UInt32) (vDataToHash : List UInt8) : UInt32 :=
  MurmurCore.MurmurHash3 (UInt32.ofNat nHashNum * 0xFBA4C795 + nTweak) vDataToHash

def CRollingBloomFilter.reset (f : CRollingBloomFilter) (randTweak : UInt32) : CRollingBloomFilter :=
  { f with nTweak := randTweak, nEntriesThisGeneration := 0, nGeneration := 1,
           data := Array.replicate f.data.size 0 }

def CRollingBloomFilter.new (nElements : UInt32) (roundedHashFuncs : Int) (nFilterBits : UInt32)
    (randTweak : UInt32) : CRollingBloomFilter :=
  let nHashFuncs := max 1 (min roundedHashFuncs 50)
  let nEntriesPerGeneration : Int := CeilDiv nElements.toNat 2
  let data := Array.replicate (CeilDiv nFilterBits.toNat 64 * 2) 0
  CRollingBloomFilter.reset ⟨nEntriesPerGeneration, 0, 0, data, 0, nHashFuncs⟩ randTweak

def wipe (data : Array UInt64) (nGenerationMask1 nGenerationMask2 : UInt64) : Array UInt64 :=
  (List.range ((data.size + 1) / 2)).foldl (fun data j =>
    let p := 2 * j
    let p1 := data.getD p 0
    let p2 := data.getD (p + 1) 0
    let mask := (p1 ^^^ nGenerationMask1) ||| (p2 ^^^ nGenerationMask2)
    let data := data.setIfInBounds p (p1 &&& mask)
    data.setIfInBounds (p + 1) (p2 &&& mask)) data

def setBit (data : Array UInt64) (pos : UInt32) (bit : Nat) (nGeneration : Int) : Array UInt64 :=
  let lo := (pos &&& ~~~1).toNat
  let hi := (pos ||| 1).toNat
  let data := data.setIfInBounds lo ((data.getD lo 0 &&& ~~~((1 : UInt64) <<< bit.toUInt64)) |||
    (UInt64.ofNat (nGeneration.toNat % 2) <<< bit.toUInt64))
  data.setIfInBounds hi ((data.getD hi 0 &&& ~~~((1 : UInt64) <<< bit.toUInt64)) |||
    (UInt64.ofNat (nGeneration.toNat / 2) <<< bit.toUInt64))

def hashStep (nTweak : UInt32) (vKey : List UInt8) (nGeneration : Int) (data : Array UInt64) (n : Nat) :
    Array UInt64 :=
  let h := RollingBloomHash n nTweak vKey
  let bit := (h &&& 0x3F).toNat
  let pos := FastRange32 h (UInt32.ofNat data.size)
  setBit data pos bit nGeneration

def CRollingBloomFilter.insert (f : CRollingBloomFilter) (vKey : List UInt8) : CRollingBloomFilter :=
  let f := if f.nEntriesThisGeneration = f.nEntriesPerGeneration then
      let nGeneration := f.nGeneration + 1
      let nGeneration := if nGeneration = 4 then 1 else nGeneration
      let nGenerationMask1 : UInt64 := 0 - UInt64.ofNat (nGeneration.toNat % 2)
      let nGenerationMask2 : UInt64 := 0 - UInt64.ofNat (nGeneration.toNat / 2)
      { f with nEntriesThisGeneration := 0, nGeneration := nGeneration,
               data := wipe f.data nGenerationMask1 nGenerationMask2 }
    else f
  let f := { f with nEntriesThisGeneration := f.nEntriesThisGeneration + 1 }
  { f with data := (List.range f.nHashFuncs.toNat).foldl (hashStep f.nTweak vKey f.nGeneration) f.data }

def CRollingBloomFilter.contains (f : CRollingBloomFilter) (vKey : List UInt8) : Bool :=
  (List.range f.nHashFuncs.toNat).all fun n =>
    let h := RollingBloomHash n f.nTweak vKey
    let bit := (h &&& 0x3F).toNat
    let pos := FastRange32 h (UInt32.ofNat f.data.size)
    (((f.data.getD (pos &&& ~~~1).toNat 0 ||| f.data.getD (pos ||| 1).toNat 0) >>> bit.toUInt64) &&& 1) != 0

end RollingCore
