import Common.Wire
import Bip352.Types
import Bip352.Crypto
import Bip352.Address
import Bip352.Inputs

open Wire
open Bip352

namespace Bip352.Ffi

private def readOutPoint (r : Rd) : OutPoint × Rd :=
  let (h, r1) := r.rawList 32
  let (n, r2) := r1.u32
  (⟨h, n⟩, r2)

private def readTxIn (r : Rd) : TxIn × Rd :=
  let (op, r1) := readOutPoint r
  let (sig, r2) := r1.lenList
  let (wit, r3) := r2.list Rd.lenList
  (⟨op, sig, wit⟩, r3)

private def writeDest (w : Wr) (d : SilentPaymentsDestination) : Wr :=
  let w := w.u8 d.getVersion
  let w := w.lenList d.getScanPubKey
  let w := w.lenList d.getSpendPubKey
  w.lenList d.getExtensionData

private def doDecodeAddr (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (hrp, r1) := r0.lenList
  let (addr, _) := r1.lenList
  let mut w := Wr.mk ByteArray.empty
  match decodeSilentPaymentsAddress addr hrp with
  | none =>
    w := w.u8 0
  | some dest =>
    w := w.u8 1
    w := writeDest w dest
    match encodeSilentPaymentsAddress hrp dest with
    | none => w := w.u8 0
    | some reenc =>
      w := w.u8 1
      w := w.lenList reenc
  return w

private def doOutpointCmp (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (a, r1) := readOutPoint r0
  let (b, r2) := readOutPoint r1
  let (ops, _) := r2.list readOutPoint
  let mut w := Wr.mk ByteArray.empty
  w := w.bool (bip352Comparator a b)
  w := w.bool (bip352Comparator b a)
  match smallestOutpoint ops with
  | none => w := w.u8 0
  | some m =>
    w := w.u8 1
    w := w.rawList m.hash
    w := w.u32 m.n
  return w

private def doInputPubkey (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (txin, r1) := readTxIn r0
  let (spk, _) := r1.lenList
  let mut w := Wr.mk ByteArray.empty
  match getPubKeyFromInput txin spk with
  | none => w := w.u8 0
  | some (.compressed pk) =>
    w := w.u8 1
    w := w.lenList pk
  | some (.xonly pk) =>
    w := w.u8 2
    w := w.lenList pk
  return w

private def doPrevoutsSummary (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (vin, r2) := r0.list readTxIn
  let (coins, rCur) := r2.list fun rA =>
    let (op, rB) := readOutPoint rA
    let (spk, rC) := rB.lenList
    ((op, ⟨spk⟩), rC)
  let (scanKey, r3) := rCur.lenList
  let (spendPub, r4) := r3.lenList
  let (txOuts, _) := r4.list Rd.lenList
  let mut w := Wr.mk ByteArray.empty
  match getSilentPaymentsPrevoutsSummary vin coins with
  | .error .missingCoin => w := w.u8 1
  | .error .notEligible => w := w.u8 2
  | .ok summary =>
    w := w.u8 0
    match SilentPaymentsReceiver.init scanKey spendPub [] with
    | none => w := w.u8 0
    | some recv =>
      match recv.scan summary txOuts with
      | none => w := w.u8 1
      | some found =>
        w := w.u8 2
        w := w.u32 found.length.toUInt32
        for fo in found do
          w := w.lenList fo.output
          w := w.lenList fo.tweak
          match fo.label with
          | none => w := w.u8 0
          | some lbl =>
            w := w.u8 1
            w := w.lenList lbl.serialize
  return w

private def doSendReceive (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (plainKeys, r2) := r0.list Rd.lenList
  let (tapKeys, r3) := r2.list Rd.lenList
  let (smallestOp, r4) := readOutPoint r3
  let (nDests, r4b) := r4.u32
  let mut rCur := r4b
  let mut spDests : Array (Nat × SilentPaymentsDestination) := #[]
  for _ in [0:nDests.toNat] do
    let (idx, rA) := rCur.u32
    let (ver, rB) := rA.u8
    let (scanPk, rC) := rB.lenList
    let (spendPk, rD) := rC.lenList
    let (ext, rE) := rD.lenList
    rCur := rE
    match SilentPaymentsDestination.from scanPk spendPk ver ext with
    | some d => spDests := spDests.push (idx.toNat, d)
    | none => pure ()
  let (recvScanKey, r5) := rCur.lenList
  let (recvSpendPub, r6) := r5.lenList
  let (labelMs, r8) := r6.list Rd.u32
  let (extraOuts, _) := r8.list Rd.lenList
  let mut w := Wr.mk ByteArray.empty
  let genRes := generateSilentPaymentsTaprootDestinations spDests.toList plainKeys tapKeys smallestOp
  match genRes with
  | none => w := w.u8 0
  | some outs =>
    w := w.u8 1
    w := w.u32 outs.length.toUInt32
    for (idx, xonly) in outs do
      w := w.u32 idx.toUInt32
      w := w.lenList xonly
  match SilentPaymentsReceiver.init recvScanKey recvSpendPub [] with
  | none => w := w.u8 0
  | some recv0 =>
    w := w.u8 1
    let mut recv := recv0
    match recv.getChangeDestination with
    | none => w := w.u8 0
    | some chg =>
      w := w.u8 1
      w := writeDest w chg
    w := w.u32 labelMs.length.toUInt32
    for m in labelMs do
      match recv.generateLabeledAddress m with
      | none => w := w.u8 0
      | some (recv', dest) =>
        recv := recv'
        w := w.u8 1
        w := writeDest w dest
    let lbls := recv.getLabels
    w := w.u32 lbls.length.toUInt32
    for (lbl, twk) in lbls do
      let ser := lbl.serialize
      w := w.lenList ser
      w := w.lenList twk
      w := w.bool (SilentPaymentsLabel.unserialize ser == some lbl)
    let mut plainPks : Array (List UInt8) := #[]
    let mut tapPks : Array (List UInt8) := #[]
    let mut allKeysOk := true
    for k in plainKeys do
      match seckeyToPubKey k with
      | some pk => plainPks := plainPks.push pk
      | none => allKeysOk := false
    for k in tapKeys do
      match seckeyToScalar k with
      | some s =>
        match serializeXOnlyPoint (Secp256k1.scalarMul s Secp256k1.G) with
        | some xpk => tapPks := tapPks.push xpk
        | none => allKeysOk := false
      | none => allKeysOk := false
    if !allKeysOk then
      w := w.u8 0
    else
      match createInputPubkeysTweak plainPks.toList tapPks.toList smallestOp with
      | none => w := w.u8 0
      | some summary =>
        let scanOuts := (match genRes with | some os => os.map Prod.snd | none => []) ++ extraOuts
        match recv.scan summary scanOuts with
        | none => w := w.u8 1
        | some found =>
          w := w.u8 2
          w := w.u32 found.length.toUInt32
          for fo in found do
            w := w.lenList fo.output
            w := w.lenList fo.tweak
            match fo.label with
            | none => w := w.u8 0
            | some lbl =>
              w := w.u8 1
              w := w.lenList lbl.serialize
  return w

@[export lean_bip352_decode_addr]
def leanBip352DecodeAddr (rec : ByteArray) : ByteArray :=
  (doDecodeAddr rec).b

@[export lean_bip352_outpoint_cmp]
def leanBip352OutpointCmp (rec : ByteArray) : ByteArray :=
  (doOutpointCmp rec).b

@[export lean_bip352_input_pubkey]
def leanBip352InputPubkey (rec : ByteArray) : ByteArray :=
  (doInputPubkey rec).b

@[export lean_bip352_prevouts_summary]
def leanBip352PrevoutsSummary (rec : ByteArray) : ByteArray :=
  (doPrevoutsSummary rec).b

@[export lean_bip352_send_receive]
def leanBip352SendReceive (rec : ByteArray) : ByteArray :=
  (doSendReceive rec).b

end Bip352.Ffi
