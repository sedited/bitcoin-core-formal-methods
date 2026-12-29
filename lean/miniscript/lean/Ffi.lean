import Types
import Parse
import Satisfy
import Common.Wire

open Wire
open Miniscript

namespace Ffi

def bytesToAscii (bs : List UInt8) : String :=
  String.ofList (bs.map fun b => Char.ofNat b.toNat)

def decodeCtx (x : UInt8) : MsContext :=
  if x == 0 then .p2wsh else .tapscript

def encodeAvail : Availability → UInt8
  | .no => 0
  | .yes => 1
  | .maybe => 2

def doParseType (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (ctxU, r) := r.u8
  let (strBytes, _) := r.lenList64
  let ctx := decodeCtx ctxU
  let s := bytesToAscii strBytes
  let mut w := Wr.mk ByteArray.empty
  match parseMiniscript s ctx with
  | none =>
    w := w.bool false
    return w
  | some node =>
    w := w.bool true
    w := w.u32 (nodeType node)
    w := w.u64 (UInt64.ofNat (scriptLen node))
    w := w.bool (isValid node)
    w := w.bool (isValidTopLevel node)
    w := w.bool (isSane node)
    w := w.bool (isSaneSubexpression node)
    w := w.bool (checkOpsLimit node)
    w := w.bool (checkStackSize node)
    w := w.bool (checkDuplicateKey node)
    w := w.bool (checkTimeLocksMix node)
    match getOps node with
    | none =>
      w := w.bool false
      w := w.u64 0
    | some v =>
      w := w.bool true
      w := w.u64 (UInt64.ofNat v)
    match getStackSize node with
    | none =>
      w := w.bool false
      w := w.u64 0
    | some v =>
      w := w.bool true
      w := w.u64 v.toUInt64
    match getExecStackSize node with
    | none =>
      w := w.bool false
      w := w.u64 0
    | some v =>
      w := w.bool true
      w := w.u64 v.toUInt64
    let ws := calcWitnessSize node
    if ws.sat.valid then
      w := w.bool true
      w := w.u64 (UInt64.ofNat ws.sat.val)
    else
      w := w.bool false
      w := w.u64 0
    return w

def doToScript (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (ctxU, r) := r.u8
  let (strBytes, _) := r.lenList64
  let ctx := decodeCtx ctxU
  let s := bytesToAscii strBytes
  let mut w := Wr.mk ByteArray.empty
  match parseMiniscript s ctx with
  | none =>
    w := w.bool false
    return w
  | some node =>
    w := w.bool true
    w := w.lenList64 (toScript node)
    return w

def makeSig (ctx : MsContext) (id : UInt8) : List UInt8 :=
  let len : Nat := if isTapscript ctx then 64 else 71
  let body := List.replicate (len - 1) 0x55
  body ++ [id]

def makePreimage (tag : UInt8) (h : List UInt8) : List UInt8 :=
  tag :: (h.take 16) ++ List.replicate (31 - (h.take 16).length) 0x33

def doSatisfy (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (ctxU, r) := r.u8
  let (strBytes, r) := r.lenList64
  let (sigMask, r) := r.u64
  let (olderMax, r) := r.u32
  let (afterMax, r) := r.u32
  let (hashMask, r) := r.u8
  let (nonMalU, r) := r.u8
  let (maybeU, _) := r.u8
  let ctx := decodeCtx ctxU
  let s := bytesToAscii strBytes
  let mut w := Wr.mk ByteArray.empty
  match parseMiniscript s ctx with
  | none =>
    w := w.bool false
    return w
  | some node =>
    if !isValid node then
      w := w.bool false
      return w
    let okAv := if maybeU != 0 then Availability.maybe else Availability.yes
    let sctx : SatCtx := {
      ctx := ctx
      sign := fun id =>
        let bit := (sigMask >>> (id.toUInt64 % 64)) &&& 1
        if bit != 0 then (okAv, makeSig ctx id) else (.no, [])
      checkOlder := fun k =>
        let sameKind := ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) == (olderMax &&& SEQUENCE_LOCKTIME_TYPE_FLAG))
        sameKind && ((k &&& 0x0000ffff) ≤ (olderMax &&& 0x0000ffff))
      checkAfter := fun k =>
        let sameKind := ((k ≥ LOCKTIME_THRESHOLD) == (afterMax ≥ LOCKTIME_THRESHOLD))
        sameKind && (k ≤ afterMax)
      satSha256 := fun h =>
        if (hashMask &&& 1) != 0 then (okAv, makePreimage 0x01 h) else (.no, [])
      satRipemd160 := fun h =>
        if (hashMask &&& 2) != 0 then (okAv, makePreimage 0x02 h) else (.no, [])
      satHash256 := fun h =>
        if (hashMask &&& 4) != 0 then (okAv, makePreimage 0x03 h) else (.no, [])
      satHash160 := fun h =>
        if (hashMask &&& 8) != 0 then (okAv, makePreimage 0x04 h) else (.no, [])
    }
    let (av, st) := satisfy node sctx (nonMalU != 0)
    w := w.bool true
    w := w.u8 (encodeAvail av)
    w := w.list64 Wr.lenList64 st
    return w

@[export lean_miniscript_parse_type]
def leanMiniscriptParseType (rec : ByteArray) : ByteArray :=
  (doParseType rec).b

@[export lean_miniscript_to_script]
def leanMiniscriptToScript (rec : ByteArray) : ByteArray :=
  (doToScript rec).b

@[export lean_miniscript_satisfy]
def leanMiniscriptSatisfy (rec : ByteArray) : ByteArray :=
  (doSatisfy rec).b

end Ffi
