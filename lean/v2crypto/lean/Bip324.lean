import Hkdf
import Common.ChaCha20
import Poly1305

open ChaCha20

namespace V2Transport

def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n 0)

def pad16Len (n : Nat) : Nat :=
  (16 - (n % 16)) % 16

def computeAeadTag (key aad cipher : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) : ByteArray :=
  let firstBlock := chacha20Block key nonceFirst nonceSecond 0
  let polyKey := firstBlock.extract 0 32
  let aadPad := zeroBytes (pad16Len aad.size)
  let cipherPad := zeroBytes (pad16Len cipher.size)
  let lenDesc := pushLE64 (pushLE64 ByteArray.empty (UInt64.ofNat aad.size)) (UInt64.ofNat cipher.size)
  let macData := aad ++ aadPad ++ cipher ++ cipherPad ++ lenDesc
  poly1305 polyKey macData

def aeadEncrypt (key plain aad : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) : ByteArray :=
  let ct := chacha20Crypt key nonceFirst nonceSecond 1 plain
  let tag := computeAeadTag key aad ct nonceFirst nonceSecond
  ct ++ tag

def aeadDecrypt (key cipherWithTag aad : ByteArray) (nonceFirst : UInt32) (nonceSecond : UInt64) : Option ByteArray :=
  if cipherWithTag.size < 16 then
    none
  else
    let ctLen := cipherWithTag.size - 16
    let ct := cipherWithTag.extract 0 ctLen
    let tag := cipherWithTag.extract ctLen cipherWithTag.size
    let expected := computeAeadTag key aad ct nonceFirst nonceSecond
    if expected == tag then
      some (chacha20Crypt key nonceFirst nonceSecond 1 ct)
    else
      none

structure FSAeadState where
  key : ByteArray
  rekeyInterval : Nat
  packetCounter : UInt32
  rekeyCounter : UInt64
  deriving BEq

def FSAeadState.init (key : ByteArray) (rekeyInterval : Nat) : FSAeadState :=
  { key := key
    rekeyInterval := rekeyInterval
    packetCounter := 0
    rekeyCounter := 0 }

def FSAeadState.nextPacket (st : FSAeadState) : FSAeadState :=
  let pc' := st.packetCounter + 1
  if pc'.toNat == st.rekeyInterval then
    let oneBlock := chacha20Block st.key 0xFFFFFFFF st.rekeyCounter 1
    let newKey := oneBlock.extract 0 32
    { key := newKey
      rekeyInterval := st.rekeyInterval
      packetCounter := 0
      rekeyCounter := st.rekeyCounter + 1 }
  else
    { st with packetCounter := pc' }

def FSAeadState.encrypt (st : FSAeadState) (plain aad : ByteArray) : ByteArray × FSAeadState :=
  let ct := aeadEncrypt st.key plain aad st.packetCounter st.rekeyCounter
  (ct, st.nextPacket)

def FSAeadState.decrypt (st : FSAeadState) (cipher aad : ByteArray) : Option ByteArray × FSAeadState :=
  let res := aeadDecrypt st.key cipher aad st.packetCounter st.rekeyCounter
  (res, st.nextPacket)

def fsAeadEncryptStream (st : FSAeadState) : List (ByteArray × ByteArray) → List ByteArray × FSAeadState
  | [] => ([], st)
  | (plain, aad) :: rest =>
    let (ct, st1) := st.encrypt plain aad
    let (cts, st2) := fsAeadEncryptStream st1 rest
    (ct :: cts, st2)

def fsAeadDecryptStream (st : FSAeadState) : List (ByteArray × ByteArray) → List (Option ByteArray) × FSAeadState
  | [] => ([], st)
  | (ct, aad) :: rest =>
    let (pt, st1) := st.decrypt ct aad
    let (pts, st2) := fsAeadDecryptStream st1 rest
    (pt :: pts, st2)

def bip324RekeyInterval : Nat := 224
def bip324IgnoreBit : UInt8 := 0x80

structure Bip324State where
  sendL : FSChaCha20State
  recvL : FSChaCha20State
  sendP : FSAeadState
  recvP : FSAeadState
  sessionId : ByteArray
  sendGarbageTerminator : ByteArray
  recvGarbageTerminator : ByteArray
  deriving BEq

def encodeLen3 (n : Nat) : ByteArray :=
  ((ByteArray.empty.push (UInt8.ofNat (n &&& 0xff))).push (UInt8.ofNat ((n >>> 8) &&& 0xff))).push (UInt8.ofNat ((n >>> 16) &&& 0xff))

def decodeLen3 (b : ByteArray) : Nat :=
  (b[0]!).toNat + ((b[1]!).toNat <<< 8) + ((b[2]!).toNat <<< 16)

def Bip324State.initFromEcdhSecret (ecdhSecret networkMagic : ByteArray) (initiator selfDecrypt : Bool) : Bip324State :=
  let salt := "bitcoin_v2_shared_secret".toUTF8 ++ networkMagic
  let hkdf := HkdfState.init ecdhSecret salt
  let initL := hkdf.expand32 "initiator_L".toUTF8
  let initP := hkdf.expand32 "initiator_P".toUTF8
  let respL := hkdf.expand32 "responder_L".toUTF8
  let respP := hkdf.expand32 "responder_P".toUTF8
  let garb := hkdf.expand32 "garbage_terminators".toUTF8
  let sid := hkdf.expand32 "session_id".toUTF8
  let side := initiator != selfDecrypt
  let sendLKey := if side then initL else respL
  let recvLKey := if side then respL else initL
  let sendPKey := if side then initP else respP
  let recvPKey := if side then respP else initP
  let g0 := garb.extract 0 16
  let g1 := garb.extract 16 32
  { sendL := FSChaCha20State.init sendLKey bip324RekeyInterval
    recvL := FSChaCha20State.init recvLKey bip324RekeyInterval
    sendP := FSAeadState.init sendPKey bip324RekeyInterval
    recvP := FSAeadState.init recvPKey bip324RekeyInterval
    sessionId := sid
    sendGarbageTerminator := if initiator then g0 else g1
    recvGarbageTerminator := if initiator then g1 else g0 }

def Bip324State.encrypt (st : Bip324State) (contents aad : ByteArray) (ignore : Bool) : ByteArray × Bip324State :=
  let (encLen, sendL') := st.sendL.crypt (encodeLen3 contents.size)
  let header : ByteArray := ByteArray.empty.push (if ignore then bip324IgnoreBit else 0)
  let (encPayload, sendP') := st.sendP.encrypt (header ++ contents) aad
  (encLen ++ encPayload, { st with sendL := sendL', sendP := sendP' })

def Bip324State.decryptLength (st : Bip324State) (encLen : ByteArray) : Nat × Bip324State :=
  let (decLen, recvL') := st.recvL.crypt encLen
  (decodeLen3 decLen, { st with recvL := recvL' })

def Bip324State.decrypt (st : Bip324State) (encPayload aad : ByteArray) : Option (Bool × ByteArray) × Bip324State :=
  let (res, recvP') := st.recvP.decrypt encPayload aad
  let st' := { st with recvP := recvP' }
  match res with
  | none => (none, st')
  | some plain =>
    if plain.size < 1 then
      (none, st')
    else
      let ign := ((plain[0]!) &&& bip324IgnoreBit) == bip324IgnoreBit
      (some (ign, plain.extract 1 plain.size), st')

theorem byteArray_extract_append_left (a b : ByteArray) :
    (a ++ b).extract 0 a.size = a := by
  refine byteArray_ext (by simp [ByteArray.size_extract, ByteArray.size_append]) (fun i hi => ?_)
  have hi' : i < a.size := by simp [ByteArray.size_extract, ByteArray.size_append] at hi; exact hi
  rw [ByteArray.getElem_extract]
  simp only [Nat.zero_add]
  rw [ByteArray.getElem_append_left hi']

theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a.size + b.size) = b := by
  refine byteArray_ext (by simp [ByteArray.size_extract, ByteArray.size_append]) (fun i hi => ?_)
  have hi' : i < b.size := by simp [ByteArray.size_extract, ByteArray.size_append] at hi; exact hi
  rw [ByteArray.getElem_extract]
  have hge : a.size ≤ a.size + i := Nat.le_add_right _ _
  rw [ByteArray.getElem_append_right hge]
  simp

theorem computeAeadTag_size (key aad cipher : ByteArray) (nf : UInt32) (ns : UInt64) :
    (computeAeadTag key aad cipher nf ns).size = 16 :=
  poly1305_size _ _

theorem aeadEncrypt_size (key plain aad : ByteArray) (nf : UInt32) (ns : UInt64) :
    (aeadEncrypt key plain aad nf ns).size = plain.size + 16 := by
  unfold aeadEncrypt
  rw [ByteArray.size_append, chacha20Crypt_size, computeAeadTag_size]

theorem aeadDecrypt_append (key ct tag aad : ByteArray) (nf : UInt32) (ns : UInt64)
    (htagSz : tag.size = 16) :
    aeadDecrypt key (ct ++ tag) aad nf ns =
      if computeAeadTag key aad ct nf ns == tag then
        some (chacha20Crypt key nf ns 1 ct)
      else
        none := by
  unfold aeadDecrypt
  have hsz : (ct ++ tag).size = ct.size + 16 := by rw [ByteArray.size_append, htagSz]
  have hnotlt : ¬ (ct ++ tag).size < 16 := by omega
  simp only [hnotlt, ite_false]
  have hsub : (ct ++ tag).size - 16 = ct.size := by omega
  rw [hsub, byteArray_extract_append_left]
  have hsz2 : (ct ++ tag).size = ct.size + tag.size := by rw [ByteArray.size_append]
  rw [hsz2, byteArray_extract_append_right]

theorem aead_roundtrip (key plain aad : ByteArray) (nf : UInt32) (ns : UInt64) :
    aeadDecrypt key (aeadEncrypt key plain aad nf ns) aad nf ns = some plain := by
  unfold aeadEncrypt
  dsimp only
  rw [aeadDecrypt_append _ _ _ _ _ _ (computeAeadTag_size key aad _ nf ns)]
  have hbeq : (computeAeadTag key aad (chacha20Crypt key nf ns 1 plain) nf ns ==
      computeAeadTag key aad (chacha20Crypt key nf ns 1 plain) nf ns) = true := beq_self_eq_true _
  simp only [hbeq, ite_true]
  exact congrArg some (chacha20Crypt_involutive key nf ns 1 plain)

theorem aead_tag_tamper_reject (key ct tag aad : ByteArray) (nf : UInt32) (ns : UInt64)
    (htagSz : tag.size = 16)
    (htamper : tag ≠ computeAeadTag key aad ct nf ns) :
    aeadDecrypt key (ct ++ tag) aad nf ns = none := by
  rw [aeadDecrypt_append key ct tag aad nf ns htagSz]
  have hne : (computeAeadTag key aad ct nf ns == tag) = false := by
    cases h : (computeAeadTag key aad ct nf ns == tag)
    · rfl
    · exact absurd (beq_iff_eq.mp h).symm htamper
  simp [hne]

theorem aead_short_cipher_reject (key cipher aad : ByteArray) (nf : UInt32) (ns : UInt64)
    (h : cipher.size < 16) :
    aeadDecrypt key cipher aad nf ns = none := by
  unfold aeadDecrypt
  simp [h]

theorem fsAead_rekey_rollover (st : FSAeadState)
    (h : (st.packetCounter + 1).toNat = st.rekeyInterval) :
    st.nextPacket.packetCounter = 0 ∧
    st.nextPacket.rekeyCounter = st.rekeyCounter + 1 ∧
    st.nextPacket.key.size = 32 := by
  unfold FSAeadState.nextPacket
  have hbeq : ((st.packetCounter + 1).toNat == st.rekeyInterval) = true := by simp [h]
  simp only [hbeq, ite_true]
  refine ⟨trivial, trivial, ?_⟩
  rw [ByteArray.size_extract, chacha20Block_size]
  omega

theorem fsAead_bip324_rekey_224 (key : ByteArray) (rc : UInt64) :
    let st : FSAeadState := { key := key, rekeyInterval := bip324RekeyInterval, packetCounter := 223, rekeyCounter := rc }
    st.nextPacket.packetCounter = 0 ∧
    st.nextPacket.rekeyCounter = rc + 1 ∧
    st.nextPacket.key.size = 32 := by
  apply fsAead_rekey_rollover
  dsimp only [bip324RekeyInterval]
  decide

theorem fsAead_roundtrip_step (st : FSAeadState) (plain aad : ByteArray) :
    let (ct, st1) := st.encrypt plain aad
    let (pt, st2) := st.decrypt ct aad
    pt = some plain ∧ st1 = st2 := by
  dsimp only [FSAeadState.encrypt, FSAeadState.decrypt]
  exact ⟨aead_roundtrip st.key plain aad st.packetCounter st.rekeyCounter, rfl⟩

theorem fsAead_stream_roundtrip (st : FSAeadState) (packets : List (ByteArray × ByteArray)) :
    let (cts, st1) := fsAeadEncryptStream st packets
    let (pts, st2) := fsAeadDecryptStream st (cts.zip (packets.map Prod.snd))
    pts = packets.map (fun p => some p.1) ∧ st1 = st2 := by
  induction packets generalizing st with
  | nil => simp [fsAeadEncryptStream, fsAeadDecryptStream]
  | cons pkt rest ih =>
    rcases pkt with ⟨plain, aad⟩
    simp only [fsAeadEncryptStream, fsAeadDecryptStream, List.map_cons, List.zip_cons_cons]
    have hstep := fsAead_roundtrip_step st plain aad
    dsimp only at hstep
    have hrec := ih st.nextPacket
    dsimp only at hrec
    simp only [FSAeadState.encrypt, FSAeadState.decrypt] at hstep ⊢
    exact ⟨by rw [hstep.1, hrec.1], hrec.2⟩

theorem encodeLen3_size (n : Nat) : (encodeLen3 n).size = 3 := by
  simp [encodeLen3, ByteArray.size_push]

theorem decodeLen3_encodeLen3 (n : Nat) (h : n < 16777216) :
    decodeLen3 (encodeLen3 n) = n := by
  unfold decodeLen3 encodeLen3
  have hmod : ∀ x : Nat, (UInt8.ofNat (x &&& 0xff)).toNat = x % 256 := by
    intro x
    change (x &&& 0xff) % 256 = x % 256
    rw [Nat.and_two_pow_sub_one_eq_mod x 8, Nat.mod_mod]
  have h0 : (UInt8.ofNat (n &&& 0xff)).toNat = n % 256 := hmod n
  have h1 : (UInt8.ofNat ((n >>> 8) &&& 0xff)).toNat = (n / 256) % 256 := by
    rw [hmod, Nat.shiftRight_eq_div_pow]
  have h2 : (UInt8.ofNat ((n >>> 16) &&& 0xff)).toNat = (n / 65536) % 256 := by
    rw [hmod, Nat.shiftRight_eq_div_pow]
  have hb0 : (((ByteArray.empty.push (UInt8.ofNat (n &&& 0xff))).push (UInt8.ofNat ((n >>> 8) &&& 0xff))).push (UInt8.ofNat ((n >>> 16) &&& 0xff)))[0]! = UInt8.ofNat (n &&& 0xff) := rfl
  have hb1 : (((ByteArray.empty.push (UInt8.ofNat (n &&& 0xff))).push (UInt8.ofNat ((n >>> 8) &&& 0xff))).push (UInt8.ofNat ((n >>> 16) &&& 0xff)))[1]! = UInt8.ofNat ((n >>> 8) &&& 0xff) := rfl
  have hb2 : (((ByteArray.empty.push (UInt8.ofNat (n &&& 0xff))).push (UInt8.ofNat ((n >>> 8) &&& 0xff))).push (UInt8.ofNat ((n >>> 16) &&& 0xff)))[2]! = UInt8.ofNat ((n >>> 16) &&& 0xff) := rfl
  rw [hb0, hb1, hb2, h0, h1, h2]
  simp only [Nat.shiftLeft_eq]
  omega

theorem bip324_init_symmetry (ecdhSecret networkMagic : ByteArray) :
    let stI := Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false
    let stR := Bip324State.initFromEcdhSecret ecdhSecret networkMagic false false
    stI.sendL = stR.recvL ∧
    stI.sendP = stR.recvP ∧
    stI.recvL = stR.sendL ∧
    stI.recvP = stR.sendP ∧
    stI.sessionId = stR.sessionId ∧
    stI.sendGarbageTerminator = stR.recvGarbageTerminator ∧
    stI.recvGarbageTerminator = stR.sendGarbageTerminator := by
  simp [Bip324State.initFromEcdhSecret]

theorem bip324_init_self_decrypt (ecdhSecret networkMagic : ByteArray) (initiator : Bool) :
    let stD := Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator true
    let stN := Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator false
    stD.recvL = stN.sendL ∧
    stD.recvP = stN.sendP ∧
    stD.sendL = stN.recvL ∧
    stD.sendP = stN.recvP ∧
    stD.sessionId = stN.sessionId ∧
    stD.sendGarbageTerminator = stN.sendGarbageTerminator ∧
    stD.recvGarbageTerminator = stN.recvGarbageTerminator := by
  cases initiator <;> simp [Bip324State.initFromEcdhSecret]

theorem bip324_packet_roundtrip (stS stR : Bip324State) (contents aad : ByteArray) (ignore : Bool)
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP) (hLen : contents.size < 16777216) :
    let (pkt, stS') := stS.encrypt contents aad ignore
    let (decLen, stR1) := stR.decryptLength (pkt.extract 0 3)
    let (decRes, stR2) := stR1.decrypt (pkt.extract 3 pkt.size) aad
    decLen = contents.size ∧ decRes = some (ignore, contents) ∧
    stS'.sendL = stR2.recvL ∧ stS'.sendP = stR2.recvP := by
  dsimp only [Bip324State.encrypt, Bip324State.decryptLength, Bip324State.decrypt]
  rw [hL, hP]
  let header : ByteArray := ByteArray.empty.push (if ignore then bip324IgnoreBit else 0)
  have hEncLenSz : (stR.recvL.crypt (encodeLen3 contents.size)).1.size = 3 := by
    rw [fsChaCha20_crypt_size, encodeLen3_size]
  have hExt0 : ((stR.recvL.crypt (encodeLen3 contents.size)).1 ++ (stR.recvP.encrypt (header ++ contents) aad).1).extract 0 3 =
      (stR.recvL.crypt (encodeLen3 contents.size)).1 := by
    rw [← hEncLenSz, byteArray_extract_append_left]
  have hExt1 : ((stR.recvL.crypt (encodeLen3 contents.size)).1 ++ (stR.recvP.encrypt (header ++ contents) aad).1).extract 3
      ((stR.recvL.crypt (encodeLen3 contents.size)).1 ++ (stR.recvP.encrypt (header ++ contents) aad).1).size =
      (stR.recvP.encrypt (header ++ contents) aad).1 := by
    rw [ByteArray.size_append, ← hEncLenSz, byteArray_extract_append_right]
  change decodeLen3 (stR.recvL.crypt (((stR.recvL.crypt (encodeLen3 contents.size)).1 ++ (stR.recvP.encrypt (header ++ contents) aad).1).extract 0 3)).1 = _ ∧ _
  rw [hExt0, hExt1]
  have hLInv := fsChaCha20_crypt_involution stR.recvL (encodeLen3 contents.size)
  dsimp only at hLInv
  have hPInv := fsAead_roundtrip_step stR.recvP (header ++ contents) aad
  dsimp only at hPInv
  have hHdrSz : header.size = 1 := by simp [header, ByteArray.size_push]
  have hPlainSz : ¬ (header ++ contents).size < 1 := by
    rw [ByteArray.size_append, hHdrSz]; omega
  have hExtC : (header ++ contents).extract 1 (header ++ contents).size = contents := by
    rw [ByteArray.size_append, ← hHdrSz, byteArray_extract_append_right]
  have hIgn : ((((header ++ contents)[0]!) &&& bip324IgnoreBit) == bip324IgnoreBit) = ignore := by
    have h0 : (header ++ contents)[0]! = (if ignore then bip324IgnoreBit else 0) := by
      rw [getElem!_pos _ 0 (by rw [ByteArray.size_append, hHdrSz]; omega)]
      rw [ByteArray.getElem_append_left (by omega : 0 < header.size)]
      rfl
    rw [h0]
    cases ignore <;> decide
  rw [hPInv.1]
  simp only [hPlainSz, ite_false, hExtC, hIgn]
  refine ⟨?_, trivial, hLInv.2, hPInv.2⟩
  rw [hLInv.1]
  exact decodeLen3_encodeLen3 contents.size hLen

end V2Transport
