import Psbt.Types
import Psbt.Combiner
import Psbt.Codec
import Psbt.Finalize
import Psbt.Analyze
import Common.Wire

open Wire
open Psbt
open ConsensusSer

namespace Psbt.Ffi

private def writeOptU32 (w : Wr) : Option UInt32 → Wr
  | none => w.u8 0
  | some x => (w.u8 1).u32 x

private def writeOptI64 (w : Wr) : Option Int → Wr
  | none => w.u8 0
  | some x => (w.u8 1).i64 x

private def writeOptU64 (w : Wr) : Option Nat → Wr
  | none => w.u8 0
  | some x => (w.u8 1).u64 x.toUInt64

private def doCodec (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (wire, _) := r0.lenList
  let mut w := Wr.mk ByteArray.empty
  match decodeRawPSBT wire with
  | none =>
    w := w.u8 0
  | some psbt =>
    w := w.u8 1
    w := w.u32 psbt.getVersion
    w := w.u32 psbt.inputs.length.toUInt32
    w := w.u32 psbt.outputs.length.toUInt32
    w := w.u32 (countPSBTUnsignedInputs psbt).toUInt32
    w := writeOptU32 w psbt.computeTimeLock
    match psbt.getUniqueID with
    | none => w := w.u8 0
    | some id =>
      w := w.u8 1
      w := w.rawList id
    w := w.lenList psbt.serialize
  return w

private def doMerge (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let (wires, _) := r.list Rd.lenList
  let mut psbts : Array PartiallySignedTransaction := #[]
  let mut decodeOk := true
  for wire in wires do
    match decodeRawPSBT wire with
    | none => decodeOk := false
    | some p => psbts := psbts.push p
  let mut w := Wr.mk ByteArray.empty
  if !decodeOk then
    return w.u8 2
  let res : Option PartiallySignedTransaction :=
    if op == 0 then
      match psbts.toList with
      | [a, b] => a.merge b
      | _ => none
    else
      combinePSBTs psbts.toList
  match res with
  | none => w := w.u8 0
  | some merged =>
    w := w.u8 1
    w := w.lenList merged.serialize
  return w

private def doFinalize (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (wire, _) := r0.lenList
  let mut w := Wr.mk ByteArray.empty
  match decodeRawPSBT wire with
  | none =>
    return w.u8 0
  | some psbt =>
    w := w.u8 1
    w := w.u32 psbt.inputs.length.toUInt32
    for idx in [0:psbt.inputs.length] do
      match psbt.inputs[idx]? with
      | none => pure ()
      | some inp =>
        w := w.bool (psbtInputSigned inp)
        w := w.bool (psbtInputSignedAndVerified psbt idx)
        w := w.bool inp.hasSignatures
        w := w.bool inp.getUTXO.isSome
    w := w.u32 (countPSBTUnsignedInputs psbt).toUInt32
    let (ok, psbtFin) := finalizePSBT psbt
    w := w.bool ok
    w := w.lenList psbtFin.serialize
    match finalizeAndExtractPSBT psbt with
    | none =>
      w := w.u8 0
    | some (_, tx) =>
      w := w.u8 1
      w := w.lenList (serializeTransaction tx true)
    return w

private def doAnalyze (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (wire, _) := r0.lenList
  let mut w := Wr.mk ByteArray.empty
  match decodeRawPSBT wire with
  | none =>
    return w.u8 0
  | some psbt =>
    let res := analyzePSBT psbt
    w := w.u8 1
    w := w.bool (res.error == "")
    w := w.u8 res.next.rank.toUInt8
    w := writeOptI64 w res.fee
    w := writeOptU64 w res.estimatedVsize
    w := writeOptI64 w res.estimatedFeerate
    w := w.u32 res.inputs.length.toUInt32
    for ia in res.inputs do
      w := w.bool ia.hasUtxo
      w := w.bool ia.isFinal
      w := w.u8 ia.next.rank.toUInt8
      w := w.bool ia.hasMissingPubkeys
      w := w.bool ia.hasMissingSigs
      w := w.lenList ia.missingRedeemScript
      w := w.lenList ia.missingWitnessScript
    return w

@[export lean_psbt_codec]
def leanPsbtCodec (rec : ByteArray) : ByteArray :=
  (doCodec rec).b

@[export lean_psbt_merge]
def leanPsbtMerge (rec : ByteArray) : ByteArray :=
  (doMerge rec).b

@[export lean_psbt_finalize]
def leanPsbtFinalize (rec : ByteArray) : ByteArray :=
  (doFinalize rec).b

@[export lean_psbt_analyze]
def leanPsbtAnalyze (rec : ByteArray) : ByteArray :=
  (doAnalyze rec).b

end Psbt.Ffi
