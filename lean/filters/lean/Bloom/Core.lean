import Common.Bytes
import Murmur.Core

namespace BloomCore

open Bytes

def MAX_BLOOM_FILTER_SIZE : Nat := 36000
def MAX_HASH_FUNCS : UInt32 := 50

structure CBloomFilter where
  vData : Array UInt8
  nHashFuncs : UInt32
  nTweak : UInt32
  nFlags : UInt8

def BloomFilterSize (elements : UInt32) (rateIsZero : Bool) (scaledFloor : Nat) : Nat :=
  if elements = 0 then 0
  else if rateIsZero then MAX_BLOOM_FILTER_SIZE
  else min scaledFloor (MAX_BLOOM_FILTER_SIZE * 8) / 8

def CBloomFilter.new (nElements : UInt32) (rateIsZero : Bool) (scaledFloor : Nat) (hashFuncsTrunc : UInt32)
    (nTweakIn : UInt32) (nFlagsIn : UInt8) : CBloomFilter :=
  ⟨Array.replicate (BloomFilterSize nElements rateIsZero scaledFloor) 0,
   if nElements = 0 then 0 else min hashFuncsTrunc MAX_HASH_FUNCS, nTweakIn, nFlagsIn⟩

def CBloomFilter.Hash (f : CBloomFilter) (nHashNum : UInt32) (vDataToHash : List UInt8) : UInt32 :=
  UInt32.ofNat ((MurmurCore.MurmurHash3 (nHashNum * 0xFBA4C795 + f.nTweak) vDataToHash).toNat % (f.vData.size * 8))

def bitMask (nIndex : UInt32) : UInt8 := (1 : UInt8) <<< (7 &&& nIndex).toUInt8

def CBloomFilter.insert (f : CBloomFilter) (vKey : List UInt8) : CBloomFilter :=
  if f.vData.isEmpty then f else
  { f with vData := (List.range f.nHashFuncs.toNat).foldl (fun vData i =>
    let nIndex := f.Hash (UInt32.ofNat i) vKey
    vData.modify (nIndex >>> 3).toNat (· ||| bitMask nIndex)) f.vData }

def CBloomFilter.contains (f : CBloomFilter) (vKey : List UInt8) : Bool :=
  if f.vData.isEmpty then true else
  (List.range f.nHashFuncs.toNat).all fun i =>
    let nIndex := f.Hash (UInt32.ofNat i) vKey
    (f.vData.getD (nIndex >>> 3).toNat 0 &&& bitMask nIndex) != 0

def outPointBytes (hash : List UInt8) (n : UInt32) : List UInt8 := hash ++ le32bytes n

def CBloomFilter.insertOutPoint (f : CBloomFilter) (hash : List UInt8) (n : UInt32) : CBloomFilter :=
  f.insert (outPointBytes hash n)

def CBloomFilter.containsOutPoint (f : CBloomFilter) (hash : List UInt8) (n : UInt32) : Bool :=
  f.contains (outPointBytes hash n)

def CBloomFilter.IsWithinSizeConstraints (f : CBloomFilter) : Bool :=
  decide (f.vData.size ≤ MAX_BLOOM_FILTER_SIZE) && decide (f.nHashFuncs ≤ MAX_HASH_FUNCS)

end BloomCore
