import Hkdf
import Common.ChaCha20
import Poly1305
import Bip324
import Common.Wire

open Wire
open ChaCha20
open V2Transport

namespace Ffi

def doHkdf (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (ikm, r) := r.bytes
  let (salt, r) := r.bytes
  let (nInfos, r0) := r.u32
  let hkdf := HkdfState.init ikm salt
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:nInfos.toNat] do
    let (info, r1) := rCur.bytes
    rCur := r1
    w := w.raw (hkdf.expand32 info)
  return w

def doAead (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (key, r) := r.raw 32
  let (nf, r) := r.u32
  let (ns, r) := r.u64
  let (plain, r) := r.bytes
  let (aad, r) := r.bytes
  let (tamperIdx, r) := r.u32
  let (tamperMask, _) := r.u8
  let ct := aeadEncrypt key plain aad nf ns
  let decOk := aeadDecrypt key ct aad nf ns
  let mut tampered := ct
  if tamperMask != 0 && tamperIdx.toNat < tampered.size then
    let i := tamperIdx.toNat
    tampered := tampered.set! i ((tampered.get! i) ^^^ tamperMask)
  let decTamper := aeadDecrypt key tampered aad nf ns
  let mut w := Wr.mk ByteArray.empty
  w := w.bytes ct
  match decOk with
  | some pt =>
    w := w.bool true
    w := w.bytes pt
  | none =>
    w := w.bool false
    w := w.bytes ByteArray.empty
  match decTamper with
  | some pt =>
    w := w.bool true
    w := w.bytes pt
  | none =>
    w := w.bool false
    w := w.bytes ByteArray.empty
  return w

def doFsAead (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (key, r) := r.raw 32
  let (rekeyInterval, r) := r.u32
  let (skipCount, r) := r.u32
  let (nPackets, r0) := r.u32
  let ri := if rekeyInterval.toNat == 0 then 1 else rekeyInterval.toNat
  let mut encSt := FSAeadState.init key ri
  let mut decSt := FSAeadState.init key ri
  let mut fsL1 := FSChaCha20State.init key ri
  let mut fsL2 := FSChaCha20State.init key ri
  let dummyLen := encodeLen3 0
  for _ in [0:skipCount.toNat] do
    let (ct, st1) := encSt.encrypt ByteArray.empty ByteArray.empty
    let (_, st2) := decSt.decrypt ct ByteArray.empty
    let (el, l1) := fsL1.crypt dummyLen
    let (_, l2) := fsL2.crypt el
    encSt := st1
    decSt := st2
    fsL1 := l1
    fsL2 := l2
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:nPackets.toNat] do
    let (plain, r1) := rCur.bytes
    let (aad, r2) := r1.bytes
    let (tamperFlag, r3) := r2.u8
    rCur := r3
    let (encL, l1) := fsL1.crypt (encodeLen3 plain.size)
    let (decL, l2) := fsL2.crypt encL
    fsL1 := l1
    fsL2 := l2
    let (ct, st1) := encSt.encrypt plain aad
    encSt := st1
    let mut ctIn := ct
    if tamperFlag != 0 && ctIn.size > 0 then
      let last := ctIn.size - 1
      ctIn := ctIn.set! last ((ctIn.get! last) ^^^ tamperFlag)
    let (decRes, st2) := decSt.decrypt ctIn aad
    decSt := st2
    w := w.raw encL
    w := w.raw decL
    w := w.bytes ct
    match decRes with
    | some pt =>
      w := w.bool true
      w := w.bytes pt
    | none =>
      w := w.bool false
      w := w.bytes ByteArray.empty
  return w

def doBip324Packet (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (secS, r) := r.raw 32
  let (secR, r) := r.raw 32
  let (magic, r) := r.raw 4
  let (initFlag, r) := r.u8
  let (sdFlags, r) := r.u8
  let (skipCount, r) := r.u32
  let (nPackets, r0) := r.u32
  let initiator := (initFlag &&& 1) != 0
  let sdS := (sdFlags &&& 1) != 0
  let sdR := (sdFlags &&& 2) != 0
  let mut stS := Bip324State.initFromEcdhSecret secS magic initiator sdS
  let mut stR := Bip324State.initFromEcdhSecret secR magic (!initiator) sdR
  let mut w := Wr.mk ByteArray.empty
  w := w.raw stS.sessionId
  w := w.raw stS.sendGarbageTerminator
  w := w.raw stS.recvGarbageTerminator
  w := w.raw stR.sessionId
  w := w.raw stR.sendGarbageTerminator
  w := w.raw stR.recvGarbageTerminator
  for _ in [0:skipCount.toNat] do
    let (pkt, stS1) := stS.encrypt ByteArray.empty ByteArray.empty false
    let (_, stR1) := stR.decryptLength (pkt.extract 0 3)
    let (_, stR2) := stR1.decrypt (pkt.extract 3 pkt.size) ByteArray.empty
    stS := stS1
    stR := stR2
  let mut rCur := r0
  for _ in [0:nPackets.toNat] do
    let (contents, r1) := rCur.bytes
    let (aad, r2) := r1.bytes
    let (flags, r3) := r2.u8
    let (lenx, r4) := r3.raw 3
    rCur := r4
    let ignore := (flags &&& 1) != 0
    let tamper := (flags &&& 2) != 0
    let (pkt, stS1) := stS.encrypt contents aad ignore
    stS := stS1
    let encLen := ByteArray.mk ((pkt.extract 0 3).data.zipWith (· ^^^ ·) lenx.data)
    let (decLen, stR1) := stR.decryptLength encLen
    let mut payload := pkt.extract 3 pkt.size
    if tamper && payload.size > 0 then
      let last := payload.size - 1
      payload := payload.set! last ((payload.get! last) ^^^ 1)
    let (decRes, stR2) := stR1.decrypt payload aad
    stR := stR2
    w := w.bytes pkt
    w := w.u32 (UInt32.ofNat decLen)
    match decRes with
    | some (decIgn, decContents) =>
      w := w.bool true
      w := w.bool decIgn
      w := w.bytes decContents
    | none =>
      w := w.bool false
      w := w.bool false
      w := w.bytes ByteArray.empty
  return w

def doBip324RawHdr (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (secS, r) := r.raw 32
  let (secR, r) := r.raw 32
  let (magic, r) := r.raw 4
  let (initFlag, r) := r.u8
  let (nPackets, r0) := r.u32
  let initiator := (initFlag &&& 1) != 0
  let mut stS := Bip324State.initFromEcdhSecret secS magic initiator false
  let mut stR := Bip324State.initFromEcdhSecret secR magic (!initiator) false
  let mut rCur := r0
  let mut w := Wr.mk ByteArray.empty
  for _ in [0:nPackets.toNat] do
    let (hdrByte, r1) := rCur.u8
    let (contents, r2) := r1.bytes
    let (aad, r3) := r2.bytes
    let (tamper, r4) := r3.u8
    rCur := r4
    let hdr : ByteArray := ByteArray.empty.push hdrByte
    let (encPayload, sendP') := stS.sendP.encrypt (hdr ++ contents) aad
    stS := { stS with sendP := sendP' }
    let mut payload := encPayload
    if tamper != 0 && payload.size > 0 then
      let last := payload.size - 1
      payload := payload.set! last ((payload.get! last) ^^^ tamper)
    let (decRes, stR') := stR.decrypt payload aad
    stR := stR'
    w := w.bytes encPayload
    match decRes with
    | some (decIgn, decContents) =>
      w := w.bool true
      w := w.bool decIgn
      w := w.bytes decContents
    | none =>
      w := w.bool false
      w := w.bool false
      w := w.bytes ByteArray.empty
  return w

@[export lean_v2transport_hkdf]
def leanV2transportHkdf (rec : ByteArray) : ByteArray :=
  (doHkdf rec).b

@[export lean_v2transport_aead]
def leanV2transportAead (rec : ByteArray) : ByteArray :=
  (doAead rec).b

@[export lean_v2transport_fs_aead]
def leanV2transportFsAead (rec : ByteArray) : ByteArray :=
  (doFsAead rec).b

@[export lean_v2transport_bip324_packet]
def leanV2transportBip324Packet (rec : ByteArray) : ByteArray :=
  (doBip324Packet rec).b

@[export lean_v2transport_bip324_raw_hdr]
def leanV2transportBip324RawHdr (rec : ByteArray) : ByteArray :=
  (doBip324RawHdr rec).b

end Ffi
