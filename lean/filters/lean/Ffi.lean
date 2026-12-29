import Common.SipHash
import Common.CompactSize
import SipHash.Ops
import Murmur.Spec
import Murmur.Core
import Bloom.Core
import Bloom.WireSer
import Rolling.Core
import Gcs.Spec
import Gcs.Core
import Common.Wire

open Wire
open Bytes

namespace FiltersFfi

def fail : UInt64 := 0xffffffffffffffff

def doSip (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (k0, r) := r.u64
  let (k1, r) := r.u64
  let (nops, r0) := r.u64
  let mut r := r0
  let mut ops : Array SipProof.Op := #[]
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:nops.toNat] do
    let (kind, r1) := r.u64
    if kind == 0 then
      let (x, r2) := r1.u64
      ops := ops.push (.u64 x)
      r := r2
    else
      let (v, r2) := r1.lenList64
      ops := ops.push (.bytes v)
      r := r2
    let t := match SipProof.runOps (Common.SipHash.CSipHasher.new k0 k1) ops.toList with
      | some h => h.finalize
      | none => fail
    w := w.u64 t
    w := w.u64 (Common.SipHash.siphash24 (le64bytes k0 ++ le64bytes k1) (SipProof.opsBytes ops.toList))
  return w

def doSipx (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (k0, r) := r.u64
  let (k1, r) := r.u64
  let (val, r) := r.rawList 32
  let (extra, r) := r.u64
  let (extra64, r) := r.u64
  let (nops, r0) := r.u64
  let key := le64bytes k0 ++ le64bytes k1
  let ps := Common.SipHash.PresaltedSipHasher.new k0 k1
  let e32 := extra.toUInt32
  let mut w := Wr.mk ByteArray.empty
  w := w.u64 (ps.call val)
  w := w.u64 (Common.SipHash.siphash24 key val)
  w := w.u64 ((Common.SipHash.CSipHasher.new k0 k1).write val).finalize
  w := w.u64 (ps.callExtra val e32)
  w := w.u64 (Common.SipHash.siphash24 key (val ++ le32bytes e32))
  w := w.u64 (((Common.SipHash.CSipHasher.new k0 k1).write val).write (le32bytes e32)).finalize
  let mut h := Common.SipHash.SipHasher13UJ.new k0 k1
  let mut r := r0
  for _ in [0:nops.toNat] do
    let (kind, r1) := r.u64
    if kind == 0 then
      let (x, r2) := r1.u64
      h := h.write x
      r := r2
    else
      let (j, r2) := r1.rawList 32
      h := h.writeJumbo j
      r := r2
  w := w.u64 h.finalize
  w := w.u64 (h.hash val)
  w := w.u64 (h.hashExtra val extra64)
  w := w.u64 (h.writeJumbo val).finalize
  w := w.u64 ((h.writeJumbo val).write extra64).finalize
  return w

def doMurmur (rec : ByteArray) : Wr :=
  let r := Rd.mk rec 0
  let (seed, r) := r.u64
  let (v, _) := r.lenList64
  let w := (Wr.mk ByteArray.empty).u64 (MurmurCore.MurmurHash3 seed.toUInt32 v).toUInt64
  w.u64 (MurmurSpec.MurmurHash3_x86_32 v seed.toUInt32).toUInt64

def fnv8 (v : Array UInt8) : UInt64 :=
  v.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def fnv64 (v : Array UInt64) : UInt64 :=
  v.foldl (fun h x => (h ^^^ x) * 0x100000001b3) 0xcbf29ce484222325

def LN2SQUARED : Float := 0.4804530139182014246671025263266649717305529515945455
def LN2 : Float := 0.6931471805599453094172321214581765680755001343602552

def floatOfBits (x : UInt64) : Float := Float.ofBits x

def bloomCtor (ne : UInt32) (fp : Float) (tweak : UInt32) (flags : UInt8) : BloomCore.CBloomFilter :=
  let rateIsZero := fp == 0.0
  let x : Float := -1.0 / LN2SQUARED * ne.toNat.toFloat * Float.log fp
  let scaledFloor := if x ≤ 0.0 then 0 else x.floor.toUInt64.toNat
  let size := BloomCore.BloomFilterSize ne rateIsZero scaledFloor
  let hfTrunc : UInt32 := if ne = 0 then 0 else ((size * 8 / ne.toNat).toFloat * LN2).toUInt32
  BloomCore.CBloomFilter.new ne rateIsZero scaledFloor hfTrunc tweak flags

def bloomState (w : Wr) (f : BloomCore.CBloomFilter) : Wr :=
  ((w.u64 (UInt64.ofNat f.vData.size)).u64 (fnv8 f.vData)).u64 f.nHashFuncs.toUInt64

def doBloom (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (mode, r) := r.u64
  let (f, r0) := if mode == 0 then
      let (ne, r) := r.u64
      let (fpb, r) := r.u64
      let (tw, r) := r.u64
      let (fl, r) := r.u64
      (bloomCtor ne.toUInt32 (floatOfBits fpb) tw.toUInt32 fl.toUInt8, r)
    else
      let (vd, r) := r.lenList64
      let (hf, r) := r.u64
      let (tw, r) := r.u64
      let (fl, r) := r.u64
      (({ vData := vd.toArray, nHashFuncs := hf.toUInt32, nTweak := tw.toUInt32, nFlags := fl.toUInt8 } :
        BloomCore.CBloomFilter), r)
  let mut f := f
  let mut w := bloomState (Wr.mk ByteArray.empty) f
  w := w.u64 (if f.IsWithinSizeConstraints then 1 else 0)
  w := w.lenList64 (BloomWireSer.serializeBloomFilter f)
  let (wireRaw, r0b) := r0.lenList64
  match BloomWireSer.unserializeBloomFilter wireRaw with
  | none =>
    w := w.u64 0
  | some (g, rem) =>
    w := w.u64 1
    w := bloomState w g
    w := w.u64 g.nTweak.toUInt64
    w := w.u64 g.nFlags.toUInt64
    w := w.u64 (if BloomWireSer.isWithinSizeConstraintsWire g then 1 else 0)
    w := w.u64 (UInt64.ofNat rem.length)
  let (nops, r1) := r0b.u64
  let mut r := r1
  for _ in [0:nops.toNat] do
    let (k, r2) := r.u64
    let mut res : UInt64 := 2
    if k < 2 then
      let (key, r3) := r2.lenList64
      r := r3
      if k == 0 then f := f.insert key else res := if f.contains key then 1 else 0
    else
      let (op, r3) := r2.rawList 36
      r := r3
      let n := le32 (op.drop 32)
      if k == 2 then f := f.insertOutPoint (op.take 32) n
      else res := if f.containsOutPoint (op.take 32) n then 1 else 0
    w := w.u64 res
    w := bloomState w f
  return w

def rollingCtor (ne : UInt32) (fp : Float) (tweak : UInt32) : RollingCore.CRollingBloomFilter :=
  let logFpRate := Float.log fp
  let rounded := Float.round (logFpRate / Float.log 0.5)
  let roundedInt : Int := if rounded < 0.0 then -((-rounded).toUInt64.toNat : Int) else (rounded.toUInt64.toNat : Int)
  let nHashFuncs : Int := max 1 (min roundedInt 50)
  let e := RollingCore.CeilDiv ne.toNat 2
  let nMaxElements : UInt32 := UInt32.ofNat (e * 3)
  let nFilterBits : UInt32 := (-1.0 * (Float.ofInt nHashFuncs) * nMaxElements.toNat.toFloat /
    Float.log (1.0 - Float.exp (logFpRate / Float.ofInt nHashFuncs))).ceil.toUInt32
  RollingCore.CRollingBloomFilter.new ne roundedInt nFilterBits tweak

def rollingState (w : Wr) (f : RollingCore.CRollingBloomFilter) : Wr :=
  ((w.u64 (UInt64.ofInt f.nEntriesThisGeneration)).u64 (UInt64.ofInt f.nGeneration)).u64 (fnv64 f.data)

def doRolling (rec tws : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (ne, r) := r.u64
  let (fpb, r) := r.u64
  let (nops, r0) := r.u64
  let t := Rd.mk tws 0
  let (tw0, t0) := t.u64
  let mut t := t0
  let mut f := rollingCtor ne.toUInt32 (floatOfBits fpb) tw0.toUInt32
  let mut w := Wr.mk ByteArray.empty
  w := w.u64 (UInt64.ofInt f.nHashFuncs)
  w := w.u64 (UInt64.ofInt f.nEntriesPerGeneration)
  w := w.u64 (UInt64.ofNat f.data.size)
  w := rollingState w f
  let mut r := r0
  for _ in [0:nops.toNat] do
    let (k, r1) := r.u64
    let mut res : UInt64 := 2
    if k == 0 then
      let (key, r2) := r1.lenList64
      r := r2
      f := f.insert key
    else if k == 1 then
      let (key, r2) := r1.lenList64
      r := r2
      res := if f.contains key then 1 else 0
    else
      r := r1
      let (tw, t1) := t.u64
      t := t1
      f := f.reset tw.toUInt32
    w := w.u64 res
    w := rollingState w f
  return w

def dedupKeep (l : List (List UInt8)) : List (List UInt8) :=
  (l.foldl (fun (acc : Array (List UInt8)) x => if acc.contains x then acc else acc.push x) #[]).toList

def optRes (o : Option Bool) : UInt64 :=
  match o with
  | some true => 1
  | some false => 0
  | none => 2

def doGcs (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (k0, r) := r.u64
  let (k1, r) := r.u64
  let (P, r) := r.u64
  let (M, r) := r.u64
  let p : GcsCore.Params := ⟨k0, k1, P.toUInt8, M.toUInt32⟩
  let (els, r) := r.list64 Rd.lenList64
  let (qs, r) := r.list64 Rd.lenList64
  let (any, r) := r.list64 Rd.lenList64
  let (nm, r0) := r.u64
  let els := dedupKeep els
  let any := dedupKeep any
  let mut w := Wr.mk ByteArray.empty
  match GcsCore.GCSFilter.build p els with
  | none => return w.u64 fail
  | some g =>
    w := w.u64 g.m_N.toUInt64
    w := w.lenList64 g.m_encoded
    for q in qs do
      w := w.u64 (optRes (g.Match q))
    w := w.u64 (optRes (g.MatchAny any))
    w := w.u64 (if (GcsCore.GCSFilter.decode p g.m_encoded false).isSome then 1 else 0)
    let csVecs : Array (List UInt8) := #[
      [0xfc],
      [0xfd, 0xfd, 0x00],
      [0xfd, 0xff, 0xff],
      [0xfe, 0x00, 0x00, 0x01, 0x00],
      [0xfe, 0xff, 0xff, 0xff, 0xff],
      [0xff, 0x00, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00],
      [0xfd, 0xfc, 0x00],
      [0xfe, 0xff, 0xff, 0x00, 0x00],
      [0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00],
      [0xfe, 0x00, 0x00, 0x00, 0x02],
      [0xfe, 0x01, 0x00, 0x00, 0x02]
    ]
    let mut r := r0
    for _ in [0:nm.toNat] do
      let (kind, r1) := r.u64
      let (param, r2) := r1.u64
      r := r2
      if kind == 4 then
        let raw := csVecs.getD (param.toNat % csVecs.size) []
        for rcFlag in [false, true] do
          match Common.CompactSize.readCompactSize raw rcFlag with
          | some (v, _) =>
            w := w.u64 1
            w := w.u64 v
          | none =>
            w := w.u64 0
            w := w.u64 0
      else if kind == 5 then
        let br : GcsCore.BitStreamReader := ⟨0, 8, List.replicate 16 0xaa⟩
        match br.Read param.toNat with
        | some (v, _) =>
          w := w.u64 1
          w := w.u64 v
        | none =>
          w := w.u64 0
          w := w.u64 0
        let bw : GcsCore.BitStreamWriter := ⟨0, 0, []⟩
        match bw.Write 0x0123456789abcdef param.toNat with
        | some bw1 =>
          w := w.u64 1
          w := w.lenList64 bw1.Flush.m_ostream
        | none =>
          w := w.u64 0
          w := w.lenList64 []
      else if kind == 6 then
        w := w.u64 (if param == 0 then 1 else 0)
      else
        let e := g.m_encoded
        let e := if kind == 0 then
            let i := (param / 8).toNat % e.length
            e.set i (e.getD i 0 ^^^ ((1 : UInt8) <<< (param % 8).toUInt8))
          else if kind == 1 then e.take (param.toNat % (e.length + 1))
          else if kind == 2 then e ++ [param.toUInt8]
          else e.set 0 param.toUInt8
        w := w.lenList64 e
        w := w.u64 (if (GcsCore.GCSFilter.decode p e false).isSome then 1 else 0)
        match GcsCore.GCSFilter.decode p e true with
        | none => w := w.u64 0
        | some h =>
          w := w.u64 1
          for q in qs do
            w := w.u64 (optRes (h.Match q))
          w := w.u64 (optRes (h.MatchAny any))
    return w

def readNested (r : Rd) : List (List (List UInt8)) × Rd :=
  r.list64 (fun r' => r'.list64 Rd.lenList64)

def doBasic (side : ByteArray) : Wr :=
  let r := Rd.mk side 0
  let (hash, r) := r.rawList 32
  let (vtx, r) := readNested r
  let (vtxundo, _) := readNested r
  let enc := match GcsCore.BlockFilter hash vtx vtxundo with
    | some g => g.m_encoded
    | none => []
  let w := (Wr.mk ByteArray.empty).lenList64 enc
  w.lenList64 (Bip158.basicFilter hash vtx.flatten vtxundo.flatten)

@[export lean_filters_sip]
def leanFiltersSip (rec : ByteArray) : ByteArray :=
  (doSip rec).b

@[export lean_filters_sipx]
def leanFiltersSipx (rec : ByteArray) : ByteArray :=
  (doSipx rec).b

@[export lean_filters_murmur]
def leanFiltersMurmur (rec : ByteArray) : ByteArray :=
  (doMurmur rec).b

@[export lean_filters_bloom]
def leanFiltersBloom (rec : ByteArray) : ByteArray :=
  (doBloom rec).b

@[export lean_filters_rolling]
def leanFiltersRolling (rec tws : ByteArray) : ByteArray :=
  (doRolling rec tws).b

@[export lean_filters_gcs]
def leanFiltersGcs (rec : ByteArray) : ByteArray :=
  (doGcs rec).b

@[export lean_filters_basic]
def leanFiltersBasic (side : ByteArray) : ByteArray :=
  (doBasic side).b

end FiltersFfi
