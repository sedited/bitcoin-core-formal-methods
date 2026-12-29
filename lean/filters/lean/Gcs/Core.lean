import Common.SipHash
import Common.CompactSize

namespace GcsCore

open Bytes Common.CompactSize

structure BitStreamWriter where
  m_buffer : UInt8
  m_offset : Nat
  m_ostream : List UInt8

def BitStreamWriter.Flush (w : BitStreamWriter) : BitStreamWriter :=
  if w.m_offset = 0 then w else ⟨0, 0, w.m_ostream ++ [w.m_buffer]⟩

def writeLoop : Nat → BitStreamWriter → UInt64 → Nat → BitStreamWriter
  | 0, w, _, _ => w
  | fuel + 1, w, data, nbits =>
    if nbits > 0 then
      let bits := min (8 - w.m_offset) nbits
      let m_buffer := w.m_buffer ||| ((data <<< (64 - nbits).toUInt64) >>> (64 - 8 + w.m_offset).toUInt64).toUInt8
      let w : BitStreamWriter := ⟨m_buffer, w.m_offset + bits, w.m_ostream⟩
      let nbits := nbits - bits
      let w := if w.m_offset = 8 then w.Flush else w
      writeLoop fuel w data nbits
    else w

def BitStreamWriter.Write (w : BitStreamWriter) (data : UInt64) (nbits : Nat) : Option BitStreamWriter :=
  if nbits > 64 then none else some (writeLoop nbits w data nbits)

structure BitStreamReader where
  m_buffer : UInt8
  m_offset : Nat
  m_istream : List UInt8

def readLoop : Nat → BitStreamReader → UInt64 → Nat → Option (UInt64 × BitStreamReader)
  | 0, r, data, _ => some (data, r)
  | fuel + 1, r, data, nbits =>
    if nbits > 0 then do
      let r ← if r.m_offset = 8 then
          match r.m_istream with
          | b :: s => some (⟨b, 0, s⟩ : BitStreamReader)
          | [] => none
        else some r
      let bits := min (8 - r.m_offset) nbits
      let data := data <<< bits.toUInt64
      let data := data ||| ((r.m_buffer <<< r.m_offset.toUInt8) >>> (8 - bits).toUInt8).toUInt64
      readLoop fuel ⟨r.m_buffer, r.m_offset + bits, r.m_istream⟩ data (nbits - bits)
    else some (data, r)

def BitStreamReader.Read (r : BitStreamReader) (nbits : Nat) : Option (UInt64 × BitStreamReader) :=
  if nbits > 64 then none else readLoop nbits r 0 nbits

def onesLoop : Nat → BitStreamWriter → UInt64 → Option BitStreamWriter
  | 0, w, _ => some w
  | fuel + 1, w, q =>
    if q > 0 then do
      let nbits := if q ≤ 64 then q.toNat else 64
      let w ← w.Write (~~~0) nbits
      onesLoop fuel w (q - UInt64.ofNat nbits)
    else some w

def GolombRiceEncode (bitwriter : BitStreamWriter) (P : UInt8) (x : UInt64) : Option BitStreamWriter := do
  let q := x >>> P.toUInt64
  let bitwriter ← onesLoop (q.toNat / 64 + 1) bitwriter q
  let bitwriter ← bitwriter.Write 0 1
  bitwriter.Write x P.toNat

def unaryLoop : Nat → BitStreamReader → UInt64 → Option (UInt64 × BitStreamReader)
  | 0, _, _ => none
  | fuel + 1, r, q => do
    let (b, r) ← r.Read 1
    if b = 1 then unaryLoop fuel r (q + 1) else some (q, r)

def remainingBits (r : BitStreamReader) : Nat := (8 - r.m_offset) + 8 * r.m_istream.length

def GolombRiceDecode (bitreader : BitStreamReader) (P : UInt8) : Option (UInt64 × BitStreamReader) := do
  let (q, bitreader) ← unaryLoop (remainingBits bitreader + 1) bitreader 0
  let (r, bitreader) ← bitreader.Read P.toNat
  some ((q <<< P.toUInt64) + r, bitreader)

structure Params where
  m_siphash_k0 : UInt64
  m_siphash_k1 : UInt64
  m_P : UInt8
  m_M : UInt32

structure GCSFilter where
  m_params : Params
  m_N : UInt32
  m_F : UInt64
  m_encoded : List UInt8

def FastRange64 (x n : UInt64) : UInt64 := UInt64.ofNat (x.toNat * n.toNat / 2 ^ 64)

def HashToRange (p : Params) (m_F : UInt64) (element : List UInt8) : UInt64 :=
  FastRange64 ((Common.SipHash.CSipHasher.new p.m_siphash_k0 p.m_siphash_k1).write element).finalize m_F

def insertSorted (x : UInt64) : List UInt64 → List UInt64
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def sort : List UInt64 → List UInt64
  | [] => []
  | x :: xs => insertSorted x (sort xs)

def BuildHashedSet (p : Params) (m_F : UInt64) (elements : List (List UInt8)) : List UInt64 :=
  sort (elements.map (HashToRange p m_F))

def encodeLoop (P : UInt8) : List UInt64 → BitStreamWriter → UInt64 → Option BitStreamWriter
  | [], w, _ => some w
  | value :: values, w, last_value => do
    let delta := value - last_value
    let w ← GolombRiceEncode w P delta
    encodeLoop P values w value

def GCSFilter.build (params : Params) (elements : List (List UInt8)) : Option GCSFilter :=
  let N := elements.length
  if N ≥ 2 ^ 32 then none else
  let m_N : UInt32 := UInt32.ofNat N
  let m_F : UInt64 := m_N.toUInt64 * params.m_M.toUInt64
  let stream := writeCompactSize [] m_N.toUInt64
  if elements.isEmpty then some ⟨params, m_N, m_F, stream⟩ else
  (encodeLoop params.m_P (BuildHashedSet params m_F elements) ⟨0, 0, stream⟩ 0).map fun w =>
    ⟨params, m_N, m_F, w.Flush.m_ostream⟩

def checkLoop (P : UInt8) : Nat → BitStreamReader → Option BitStreamReader
  | 0, r => some r
  | i + 1, r => do
    let (_, r) ← GolombRiceDecode r P
    checkLoop P i r

def GCSFilter.decode (params : Params) (encoded_filter : List UInt8) (skip_decode_check : Bool) : Option GCSFilter := do
  let (N, stream) ← readCompactSize encoded_filter true
  let m_N : UInt32 := N.toUInt32
  if m_N.toUInt64 ≠ N then none
  let m_F : UInt64 := m_N.toUInt64 * params.m_M.toUInt64
  if skip_decode_check then return ⟨params, m_N, m_F, encoded_filter⟩
  let r ← checkLoop params.m_P m_N.toNat ⟨0, 8, stream⟩
  if r.m_istream ≠ [] then none
  some ⟨params, m_N, m_F, encoded_filter⟩

def innerLoop (hashes : List UInt64) (value : UInt64) : Nat → Nat → Sum Bool Nat
  | 0, idx => .inr idx
  | fuel + 1, idx =>
    if idx = hashes.length then .inl false
    else if hashes.getD idx 0 = value then .inl true
    else if hashes.getD idx 0 > value then .inr idx
    else innerLoop hashes value fuel (idx + 1)

def matchLoop (P : UInt8) (hashes : List UInt64) : Nat → BitStreamReader → UInt64 → Nat → Option Bool
  | 0, _, _, _ => some false
  | i + 1, r, value, idx => do
    let (delta, r) ← GolombRiceDecode r P
    let value := value + delta
    match innerLoop hashes value (hashes.length - idx + 1) idx with
    | .inl b => some b
    | .inr idx => matchLoop P hashes i r value idx

def GCSFilter.MatchInternal (f : GCSFilter) (element_hashes : List UInt64) : Option Bool := do
  let (N, stream) ← readCompactSize f.m_encoded true
  if N ≠ f.m_N.toUInt64 then none
  matchLoop f.m_params.m_P element_hashes f.m_N.toNat ⟨0, 8, stream⟩ 0 0

def GCSFilter.Match (f : GCSFilter) (element : List UInt8) : Option Bool :=
  f.MatchInternal [HashToRange f.m_params f.m_F element]

def GCSFilter.MatchAny (f : GCSFilter) (elements : List (List UInt8)) : Option Bool :=
  f.MatchInternal (BuildHashedSet f.m_params f.m_F elements)

def BASIC_FILTER_P : UInt8 := 19
def BASIC_FILTER_M : UInt32 := 784931
def OP_RETURN : UInt8 := 0x6a

def emplace (elements : List (List UInt8)) (e : List UInt8) : List (List UInt8) :=
  if e ∈ elements then elements else elements ++ [e]

def BasicFilterElements (vtx : List (List (List UInt8))) (vtxundo : List (List (List UInt8))) : List (List UInt8) :=
  let elements := vtx.foldl (fun elements vout => vout.foldl (fun elements script =>
    if script.isEmpty || script.headD 0 == OP_RETURN then elements else emplace elements script) elements) []
  vtxundo.foldl (fun elements vprevout => vprevout.foldl (fun elements script =>
    if script.isEmpty then elements else emplace elements script) elements) elements

def BuildParams (block_hash : List UInt8) : Params :=
  ⟨Common.SipHash.getUint64LE block_hash 0, Common.SipHash.getUint64LE block_hash 1, BASIC_FILTER_P, BASIC_FILTER_M⟩

def BlockFilter (block_hash : List UInt8) (vtx vtxundo : List (List (List UInt8))) : Option GCSFilter :=
  GCSFilter.build (BuildParams block_hash) (BasicFilterElements vtx vtxundo)

end GcsCore
