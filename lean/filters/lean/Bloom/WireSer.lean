import ConsensusSer
import Bloom.Core

namespace BloomWireSer

open Bytes
open BloomCore
open Common.CompactSize (encode readBytes)
open ConsensusSer (readVarBytes readUInt32LE)

/-- Bitcoin Core `CBloomFilter` wire serialization (`src/common/bloom.h:70`):
    `READWRITE(obj.vData, obj.nHashFuncs, obj.nTweak, obj.nFlags)`
    where `vData : std::vector<unsigned char>` is CompactSize-length-prefixed,
    `nHashFuncs` and `nTweak` are 32-bit little-endian unsigned integers,
    and `nFlags` is a single byte (`uint8_t`). -/
def serializeBloomFilter (f : CBloomFilter) : List UInt8 :=
  encode f.vData.size ++ f.vData.toList ++ le32bytes f.nHashFuncs ++ le32bytes f.nTweak ++ [f.nFlags]

/-- Bitcoin Core `CBloomFilter` wire deserialization (`src/common/bloom.h:70`),
    enforcing canonical `ReadCompactSize` with `MAX_SIZE` range check on `vData`,
    followed by little-endian `nHashFuncs` (4 bytes), `nTweak` (4 bytes), and `nFlags` (1 byte). -/
def unserializeBloomFilter (bs : List UInt8) : Option (CBloomFilter × List UInt8) := do
  let (vDataList, bs) ← readVarBytes bs
  let (nHashFuncs, bs) ← readUInt32LE bs
  let (nTweak, bs) ← readUInt32LE bs
  let (flagBytes, bs) ← readBytes bs 1
  match flagBytes with
  | [nFlags] =>
    some ({ vData := vDataList.toArray, nHashFuncs, nTweak, nFlags }, bs)
  | _ => none

/-- Wire-level size constraint check matching Bitcoin Core's
    `CBloomFilter::IsWithinSizeConstraints()` (`src/common/bloom.cpp:98-101`):
    `vData.size() <= MAX_BLOOM_FILTER_SIZE (36000) && nHashFuncs <= MAX_HASH_FUNCS (50)`. -/
def isWithinSizeConstraintsWire (f : CBloomFilter) : Bool :=
  decide (f.vData.size ≤ MAX_BLOOM_FILTER_SIZE) && decide (f.nHashFuncs ≤ MAX_HASH_FUNCS)

end BloomWireSer
