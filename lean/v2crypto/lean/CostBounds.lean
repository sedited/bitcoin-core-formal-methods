import Hkdf
import Common.Sha256
import Common.ChaCha20
import Poly1305
import Bip324

open Sha256
open ChaCha20

namespace V2Transport

def BIP324_REKEY_INTERVAL : Nat := bip324RekeyInterval
def BIP324_LENGTH_LEN : Nat := 3
def BIP324_HEADER_LEN : Nat := 1
def POLY1305_TAG_LEN : Nat := 16
def POLY1305_BLOCK_BYTES : Nat := 16
def CHACHA20_BLOCK_BYTES : Nat := 64
def CHACHA20_KEY_BYTES : Nat := 32
def SHA256_BLOCK_BYTES : Nat := 64
def SHA256_DIGEST_BYTES : Nat := 32
def BIP324_SESSION_ID_LEN : Nat := 32
def BIP324_GARBAGE_TERMINATOR_LEN : Nat := 16
def BIP324_EXPANSION : Nat := BIP324_LENGTH_LEN + BIP324_HEADER_LEN + POLY1305_TAG_LEN
def BIP324_STATE_KEY_BYTES : Nat :=
  4 * CHACHA20_KEY_BYTES + BIP324_SESSION_ID_LEN + 2 * BIP324_GARBAGE_TERMINATOR_LEN
def BIP324_HKDF_INFO_COUNT : Nat := 6
def BIP324_INIT_HMAC_CALLS : Nat := 1 + BIP324_HKDF_INFO_COUNT
def BIP324_INIT_SHA256_CALLS : Nat := 2 * BIP324_INIT_HMAC_CALLS
def BIP324_INIT_SHA256_BLOCKS : Nat := 4 * BIP324_INIT_HMAC_CALLS
def BIP324_SALT_PREFIX_LEN : Nat := 24
def BIP324_NETWORK_MAGIC_LEN : Nat := 4
def BIP324_MAX_HKDF_INFO_LEN : Nat := 128
def BIP324_MAX_PACKET_CONTENTS_LEN : Nat := 16777215
def MAX_PROTOCOL_MESSAGE_LENGTH : Nat := 4000000
def V2_MAX_GARBAGE_LEN : Nat := 4095
def V2_HANDSHAKE_RECV_BUF_BYTES : Nat := V2_MAX_GARBAGE_LEN + BIP324_GARBAGE_TERMINATOR_LEN
def FSCHACHA20_LENGTH_EPOCH_BYTES : Nat :=
  BIP324_REKEY_INTERVAL * BIP324_LENGTH_LEN + CHACHA20_KEY_BYTES
def FSCHACHA20_LENGTH_EPOCH_BLOCKS : Nat := 11

def ceilDiv (n d : Nat) : Nat :=
  (n + d - 1) / d

def sha256Blocks (msgBytes : Nat) : Nat :=
  (msgBytes + 8) / SHA256_BLOCK_BYTES + 1

def chacha20SpanBlocks (startByte len : Nat) : Nat :=
  if len = 0 then 0
  else (startByte + len - 1) / CHACHA20_BLOCK_BYTES - startByte / CHACHA20_BLOCK_BYTES + 1

def bip324StateKeyBytes (st : Bip324State) : Nat :=
  st.sendL.key.size + st.recvL.key.size + st.sendP.key.size + st.recvP.key.size +
  st.sessionId.size + st.sendGarbageTerminator.size + st.recvGarbageTerminator.size

theorem ceilDiv_mono {a b d : Nat} (h : a ≤ b) : ceilDiv a d ≤ ceilDiv b d := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

theorem pad16Len_add_eq (n : Nat) :
    n + pad16Len n = POLY1305_BLOCK_BYTES * ceilDiv n POLY1305_BLOCK_BYTES := by
  unfold pad16Len ceilDiv POLY1305_BLOCK_BYTES
  omega

theorem chacha20SpanBlocks_zero_start (len : Nat) :
    chacha20SpanBlocks 0 len = ceilDiv len CHACHA20_BLOCK_BYTES := by
  unfold chacha20SpanBlocks ceilDiv CHACHA20_BLOCK_BYTES
  split <;> omega

theorem chacha20SpanBlocks_le (startByte len : Nat) :
    chacha20SpanBlocks startByte len ≤ ceilDiv len CHACHA20_BLOCK_BYTES + 1 := by
  unfold chacha20SpanBlocks ceilDiv CHACHA20_BLOCK_BYTES
  split
  · omega
  · omega

theorem chacha20SpanBlocks_len3_le (startByte : Nat) :
    chacha20SpanBlocks startByte BIP324_LENGTH_LEN ≤ 2 := by
  unfold chacha20SpanBlocks BIP324_LENGTH_LEN CHACHA20_BLOCK_BYTES
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  omega

theorem chacha20SpanBlocks_len32_le (startByte : Nat) :
    chacha20SpanBlocks startByte CHACHA20_KEY_BYTES ≤ 2 := by
  unfold chacha20SpanBlocks CHACHA20_KEY_BYTES CHACHA20_BLOCK_BYTES
  simp only [Nat.reduceEqDiff, ↓reduceIte]
  omega

theorem chacha20SpanBlocks_epoch_rekey :
    chacha20SpanBlocks (BIP324_REKEY_INTERVAL * BIP324_LENGTH_LEN) CHACHA20_KEY_BYTES = 1 ∧
    FSCHACHA20_LENGTH_EPOCH_BYTES = FSCHACHA20_LENGTH_EPOCH_BLOCKS * CHACHA20_BLOCK_BYTES := by
  decide

theorem emptyWithCapacity_size (n : Nat) : (ByteArray.emptyWithCapacity n).size = 0 := rfl

theorem chacha20KeystreamFrom_size (key : ByteArray) (nf : UInt32) (ns : UInt64)
    (sb : UInt32) (startByte len : Nat) :
    (chacha20KeystreamFrom key nf ns sb startByte len).size = len := by
  unfold chacha20KeystreamFrom
  simp only [Id.run, pure, bind, Std.Legacy.Range.forIn_eq_forIn_range']
  have h : ∀ (xs : List Nat) (acc : ByteArray × Nat × ByteArray),
      (forIn (m := Id) xs acc fun i __s =>
        if ((startByte + i) / 64 != __s.2.1) = true then
          ForInStep.yield
            (__s.1.push ((chacha20Block key (nf + ((sb.toUInt64 + UInt64.ofNat ((startByte + i) / 64)) >>> 32).toUInt32) ns
              (sb.toUInt64 + UInt64.ofNat ((startByte + i) / 64)).toUInt32).data.getD ((startByte + i) % 64) 0),
             (startByte + i) / 64,
             chacha20Block key (nf + ((sb.toUInt64 + UInt64.ofNat ((startByte + i) / 64)) >>> 32).toUInt32) ns
              (sb.toUInt64 + UInt64.ofNat ((startByte + i) / 64)).toUInt32)
        else
          ForInStep.yield (__s.1.push (__s.2.2.data.getD ((startByte + i) % 64) 0), __s.2.1, __s.2.2)).1.size =
      acc.1.size + xs.length := by
    intro xs
    induction xs with
    | nil =>
      intro acc
      simp only [List.forIn_nil, List.length_nil, Nat.add_zero]
      rfl
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, List.length_cons]
      split
      · exact (ih _).trans (by rw [ByteArray.size_push]; omega)
      · exact (ih _).trans (by rw [ByteArray.size_push]; omega)
  have h0 := h (List.range' 0 [:len].size 1) (ByteArray.emptyWithCapacity len, startByte / 64 + 1, ByteArray.empty)
  have hsz : [:len].size = len := by simp [Std.Legacy.Range.size]
  rw [List.length_range', emptyWithCapacity_size, Nat.zero_add] at h0
  rw [h0, hsz]

def hmacSha256WithCost (key data : ByteArray) : ByteArray × Nat × Nat :=
  let keyHashCalls := if key.size > SHA256_BLOCK_BYTES then 1 else 0
  let keyHashBlocks := if key.size > SHA256_BLOCK_BYTES then sha256Blocks key.size else 0
  let innerBlocks := sha256Blocks (SHA256_BLOCK_BYTES + data.size)
  let outerBlocks := sha256Blocks (SHA256_BLOCK_BYTES + SHA256_DIGEST_BYTES)
  (hmacSha256 key data, keyHashCalls + 2, keyHashBlocks + innerBlocks + outerBlocks)

def hkdfInitWithCost (ikm salt : ByteArray) : HkdfState × Nat × Nat :=
  let (prk, calls, blocks) := hmacSha256WithCost salt ikm
  ({ prk := prk }, calls, blocks)

def hkdfExpand32WithCost (st : HkdfState) (info : ByteArray) : ByteArray × Nat × Nat :=
  hmacSha256WithCost st.prk (info.push 1)

theorem hkdf_init_cost_bounds (ikm salt : ByteArray) :
    (hkdfInitWithCost ikm salt).1 = HkdfState.init ikm salt ∧
    (hkdfInitWithCost ikm salt).1.prk.size = SHA256_DIGEST_BYTES ∧
    (salt.size ≤ SHA256_BLOCK_BYTES →
      (hkdfInitWithCost ikm salt).2.1 = 2 ∧
      (hkdfInitWithCost ikm salt).2.2 = sha256Blocks (SHA256_BLOCK_BYTES + ikm.size) + 2) ∧
    (salt.size ≤ SHA256_BLOCK_BYTES → ikm.size = CHACHA20_KEY_BYTES →
      (hkdfInitWithCost ikm salt).2.1 = 2 ∧
      (hkdfInitWithCost ikm salt).2.2 = 4) := by
  unfold hkdfInitWithCost hmacSha256WithCost HkdfState.init
  refine ⟨rfl, hkdf_prk_size ikm salt, ?_, ?_⟩
  · intro hs
    have hng : ¬ salt.size > SHA256_BLOCK_BYTES := by omega
    simp only [hng, ↓reduceIte, Nat.zero_add]
    exact ⟨trivial, by unfold sha256Blocks SHA256_BLOCK_BYTES SHA256_DIGEST_BYTES; omega⟩
  · intro hs hikm
    have hng : ¬ salt.size > SHA256_BLOCK_BYTES := by omega
    simp only [hng, ↓reduceIte, Nat.zero_add]
    refine ⟨trivial, ?_⟩
    unfold sha256Blocks SHA256_BLOCK_BYTES SHA256_DIGEST_BYTES CHACHA20_KEY_BYTES at *
    omega

theorem hkdf_expand32_cost_bounds (st : HkdfState) (info : ByteArray) :
    (hkdfExpand32WithCost st info).1 = st.expand32 info ∧
    (hkdfExpand32WithCost st info).1.size = SHA256_DIGEST_BYTES ∧
    (st.prk.size = SHA256_DIGEST_BYTES →
      (hkdfExpand32WithCost st info).2.1 = 2 ∧
      (hkdfExpand32WithCost st info).2.2 = sha256Blocks (SHA256_BLOCK_BYTES + info.size + 1) + 2) ∧
    (st.prk.size = SHA256_DIGEST_BYTES → info.size ≤ 54 →
      (hkdfExpand32WithCost st info).2.2 = 4) ∧
    (st.prk.size = SHA256_DIGEST_BYTES → info.size ≤ BIP324_MAX_HKDF_INFO_LEN →
      (hkdfExpand32WithCost st info).2.2 ≤ 6) := by
  unfold hkdfExpand32WithCost hmacSha256WithCost HkdfState.expand32
  refine ⟨rfl, hkdf_expand32_size st info, ?_, ?_, ?_⟩
  · intro hprk
    have hng : ¬ st.prk.size > SHA256_BLOCK_BYTES := by
      unfold SHA256_DIGEST_BYTES SHA256_BLOCK_BYTES at *; omega
    simp only [hng, ↓reduceIte, Nat.zero_add, ByteArray.size_push]
    refine ⟨trivial, ?_⟩
    unfold sha256Blocks SHA256_BLOCK_BYTES SHA256_DIGEST_BYTES
    omega
  · intro hprk hinf
    have hng : ¬ st.prk.size > SHA256_BLOCK_BYTES := by
      unfold SHA256_DIGEST_BYTES SHA256_BLOCK_BYTES at *; omega
    simp only [hng, ↓reduceIte, Nat.zero_add, ByteArray.size_push]
    unfold sha256Blocks SHA256_BLOCK_BYTES SHA256_DIGEST_BYTES
    omega
  · intro hprk hinf
    have hng : ¬ st.prk.size > SHA256_BLOCK_BYTES := by
      unfold SHA256_DIGEST_BYTES SHA256_BLOCK_BYTES at *; omega
    simp only [hng, ↓reduceIte, Nat.zero_add, ByteArray.size_push]
    unfold sha256Blocks SHA256_BLOCK_BYTES SHA256_DIGEST_BYTES BIP324_MAX_HKDF_INFO_LEN at *
    omega

def poly1305LoopWithCost (r : Nat) (msg : ByteArray) (off acc : Nat) : Nat × Nat :=
  if off < msg.size then
    let rem := msg.size - off
    let take := min 16 rem
    let blockNum := ofBytesLE msg off take + (1 <<< (8 * take))
    let acc' := ((acc + blockNum) * r) % poly1305P
    let res := poly1305LoopWithCost r msg (off + take) acc'
    (res.1, res.2 + 1)
  else
    (acc, 0)
termination_by msg.size - off

def poly1305WithCost (key msg : ByteArray) : ByteArray × Nat :=
  let r := poly1305Clamp (ofBytesLE key 0 16)
  let s := ofBytesLE key 16 16
  let (a, blocks) := poly1305LoopWithCost r msg 0 0
  (toBytesLE16 ((a + s) % (1 <<< 128)), blocks)

theorem poly1305LoopWithCost_spec (r : Nat) (msg : ByteArray) (off acc : Nat) :
    (poly1305LoopWithCost r msg off acc).1 = poly1305Loop r msg off acc ∧
    (poly1305LoopWithCost r msg off acc).2 = ceilDiv (msg.size - off) POLY1305_BLOCK_BYTES := by
  induction hn : msg.size - off using Nat.strongRecOn generalizing off acc with
  | ind n ih =>
    rw [poly1305LoopWithCost.eq_def, poly1305Loop.eq_def]
    by_cases hlt : off < msg.size
    · simp only [hlt, ↓reduceIte]
      let rem := msg.size - off
      let take := min 16 rem
      let blockNum := ofBytesLE msg off take + (1 <<< (8 * take))
      let acc' := ((acc + blockNum) * r) % poly1305P
      have hdec : msg.size - (off + take) < n := by omega
      have hrec := ih (msg.size - (off + take)) hdec (off + take) acc' rfl
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2]
      unfold ceilDiv POLY1305_BLOCK_BYTES
      omega
    · simp only [hlt, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      unfold ceilDiv POLY1305_BLOCK_BYTES
      omega

theorem poly1305WithCost_spec (key msg : ByteArray) :
    (poly1305WithCost key msg).1 = poly1305 key msg ∧
    (poly1305WithCost key msg).1.size = POLY1305_TAG_LEN ∧
    (poly1305WithCost key msg).2 = ceilDiv msg.size POLY1305_BLOCK_BYTES := by
  unfold poly1305WithCost poly1305
  dsimp only
  have h := poly1305LoopWithCost_spec (poly1305Clamp (ofBytesLE key 0 16)) msg 0 0
  simp only [Nat.sub_zero] at h
  rcases hl : poly1305LoopWithCost (poly1305Clamp (ofBytesLE key 0 16)) msg 0 0 with ⟨a, blocks⟩
  rw [hl] at h
  dsimp only at h ⊢
  rw [h.1]
  exact ⟨rfl, toBytesLE16_size _, h.2⟩

def computeAeadTagWithCost (key aad cipher : ByteArray) (nf : UInt32) (ns : UInt64) :
    ByteArray × Nat × Nat × Nat :=
  let firstBlock := chacha20Block key nf ns 0
  let polyKey := firstBlock.extract 0 32
  let aadPad := zeroBytes (pad16Len aad.size)
  let cipherPad := zeroBytes (pad16Len cipher.size)
  let lenDesc := pushLE64 (pushLE64 ByteArray.empty (UInt64.ofNat aad.size)) (UInt64.ofNat cipher.size)
  let macData := aad ++ aadPad ++ cipher ++ cipherPad ++ lenDesc
  let (tag, polyBlocks) := poly1305WithCost polyKey macData
  (tag, 1, polyBlocks, macData.size)

theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

theorem computeAeadTagWithCost_spec (key aad cipher : ByteArray) (nf : UInt32) (ns : UInt64) :
    (computeAeadTagWithCost key aad cipher nf ns).1 = computeAeadTag key aad cipher nf ns ∧
    (computeAeadTagWithCost key aad cipher nf ns).1.size = POLY1305_TAG_LEN ∧
    (computeAeadTagWithCost key aad cipher nf ns).2.1 = 1 ∧
    (computeAeadTagWithCost key aad cipher nf ns).2.2.1 =
      ceilDiv aad.size POLY1305_BLOCK_BYTES + ceilDiv cipher.size POLY1305_BLOCK_BYTES + 1 ∧
    (computeAeadTagWithCost key aad cipher nf ns).2.2.2 =
      POLY1305_BLOCK_BYTES * (ceilDiv aad.size POLY1305_BLOCK_BYTES + ceilDiv cipher.size POLY1305_BLOCK_BYTES + 1) := by
  unfold computeAeadTagWithCost computeAeadTag
  dsimp only
  let polyKey := (chacha20Block key nf ns 0).extract 0 32
  let macData := aad ++ zeroBytes (pad16Len aad.size) ++ cipher ++ zeroBytes (pad16Len cipher.size) ++
    pushLE64 (pushLE64 ByteArray.empty (UInt64.ofNat aad.size)) (UInt64.ofNat cipher.size)
  have hsz : macData.size =
      POLY1305_BLOCK_BYTES * (ceilDiv aad.size POLY1305_BLOCK_BYTES + ceilDiv cipher.size POLY1305_BLOCK_BYTES + 1) := by
    simp only [macData, ByteArray.size_append, zeroBytes_size, pushLE64_size, ByteArray.size_empty]
    have ha := pad16Len_add_eq aad.size
    have hc := pad16Len_add_eq cipher.size
    unfold POLY1305_BLOCK_BYTES at ha hc ⊢
    omega
  have hp := poly1305WithCost_spec polyKey macData
  have hceil : ceilDiv macData.size POLY1305_BLOCK_BYTES =
      ceilDiv aad.size POLY1305_BLOCK_BYTES + ceilDiv cipher.size POLY1305_BLOCK_BYTES + 1 := by
    rw [hsz]
    unfold ceilDiv POLY1305_BLOCK_BYTES
    omega
  exact ⟨hp.1, hp.2.1, rfl, by rw [hp.2.2, hceil], hsz⟩

def xorBytesAuxWithSteps (a b : ByteArray) (i : Nat) (acc : ByteArray) : ByteArray × Nat :=
  if h : i < a.size then
    let xb := if hb : i < b.size then b[i] else 0
    let (res, st) := xorBytesAuxWithSteps a b (i + 1) (acc.push (a[i] ^^^ xb))
    (res, st + 1)
  else
    (acc, 0)
termination_by a.size - i

def xorBytesWithSteps (a b : ByteArray) : ByteArray × Nat :=
  xorBytesAuxWithSteps a b 0 ByteArray.empty

theorem xorBytesAuxWithSteps_spec (a b : ByteArray) (i : Nat) (acc : ByteArray) :
    (xorBytesAuxWithSteps a b i acc).1 = xorBytesAux a b i acc ∧
    (xorBytesAuxWithSteps a b i acc).2 = a.size - i := by
  induction hn : a.size - i using Nat.strongRecOn generalizing i acc with
  | ind n ih =>
    rw [xorBytesAuxWithSteps.eq_def, xorBytesAux.eq_def]
    by_cases hlt : i < a.size
    · simp only [hlt, ↓reduceDIte]
      let xb := if hb : i < b.size then b[i] else 0
      have hrec := ih (a.size - (i + 1)) (by omega) (i + 1) (acc.push (a[i] ^^^ xb)) rfl
      refine ⟨hrec.1, ?_⟩
      rw [← hn]
      have h2 : (xorBytesAuxWithSteps a b (i + 1) (acc.push (a[i] ^^^ if hb : i < b.size then b[i] else 0))).2 =
          a.size - (i + 1) := hrec.2
      omega
    · simp only [hlt, ↓reduceDIte]
      exact ⟨trivial, by omega⟩

theorem xorBytesWithSteps_spec (a b : ByteArray) :
    (xorBytesWithSteps a b).1 = xorBytes a b ∧
    (xorBytesWithSteps a b).1.size = a.size ∧
    (xorBytesWithSteps a b).2 = a.size := by
  unfold xorBytesWithSteps xorBytes
  have h := xorBytesAuxWithSteps_spec a b 0 ByteArray.empty
  simp only [Nat.sub_zero] at h
  exact ⟨h.1, by rw [h.1]; exact xorBytes_size a b, h.2⟩

def chacha20CryptFromWithCost (key : ByteArray) (nf : UInt32) (ns : UInt64)
    (sb : UInt32) (startByte : Nat) (msg : ByteArray) : ByteArray × Nat × Nat :=
  let ks := chacha20KeystreamFrom key nf ns sb startByte msg.size
  let (out, steps) := xorBytesWithSteps msg ks
  (out, chacha20SpanBlocks startByte msg.size, steps)

def aeadEncryptWithCost (key plain aad : ByteArray) (nf : UInt32) (ns : UInt64) :
    ByteArray × Nat × Nat × Nat :=
  let (ct, ctBlocks, xorSteps) := chacha20CryptFromWithCost key nf ns 1 0 plain
  let (tag, tagChaChaBlocks, polyBlocks, _) := computeAeadTagWithCost key aad ct nf ns
  (ct ++ tag, ctBlocks + tagChaChaBlocks, polyBlocks, xorSteps)

def aeadDecryptWithCost (key cipherWithTag aad : ByteArray) (nf : UInt32) (ns : UInt64) :
    Option ByteArray × Nat × Nat × Nat :=
  if cipherWithTag.size < 16 then
    (none, 0, 0, 0)
  else
    let ctLen := cipherWithTag.size - 16
    let ct := cipherWithTag.extract 0 ctLen
    let tag := cipherWithTag.extract ctLen cipherWithTag.size
    let (expected, tagChaChaBlocks, polyBlocks, _) := computeAeadTagWithCost key aad ct nf ns
    if expected == tag then
      let (pt, ptBlocks, xorSteps) := chacha20CryptFromWithCost key nf ns 1 0 ct
      (some pt, tagChaChaBlocks + ptBlocks, polyBlocks, xorSteps)
    else
      (none, tagChaChaBlocks, polyBlocks, 0)

theorem chacha20CryptFromWithCost_spec (key : ByteArray) (nf : UInt32) (ns : UInt64)
    (sb : UInt32) (startByte : Nat) (msg : ByteArray) :
    (chacha20CryptFromWithCost key nf ns sb startByte msg).1 =
      chacha20CryptFrom key nf ns sb startByte msg ∧
    (chacha20CryptFromWithCost key nf ns sb startByte msg).1.size = msg.size ∧
    (chacha20CryptFromWithCost key nf ns sb startByte msg).2.1 =
      chacha20SpanBlocks startByte msg.size ∧
    (chacha20CryptFromWithCost key nf ns sb startByte msg).2.2 = msg.size := by
  unfold chacha20CryptFromWithCost chacha20CryptFrom
  have hx := xorBytesWithSteps_spec msg (chacha20KeystreamFrom key nf ns sb startByte msg.size)
  exact ⟨hx.1, hx.2.1, rfl, hx.2.2⟩

theorem aeadEncryptWithCost_spec (key plain aad : ByteArray) (nf : UInt32) (ns : UInt64) :
    (aeadEncryptWithCost key plain aad nf ns).1 = aeadEncrypt key plain aad nf ns ∧
    (aeadEncryptWithCost key plain aad nf ns).1.size = plain.size + POLY1305_TAG_LEN ∧
    (aeadEncryptWithCost key plain aad nf ns).2.1 = ceilDiv plain.size CHACHA20_BLOCK_BYTES + 1 ∧
    (aeadEncryptWithCost key plain aad nf ns).2.2.1 =
      ceilDiv aad.size POLY1305_BLOCK_BYTES + ceilDiv plain.size POLY1305_BLOCK_BYTES + 1 ∧
    (aeadEncryptWithCost key plain aad nf ns).2.2.2 = plain.size := by
  unfold aeadEncryptWithCost aeadEncrypt chacha20Crypt
  dsimp only
  have hc := chacha20CryptFromWithCost_spec key nf ns 1 0 plain
  rcases hcf : chacha20CryptFromWithCost key nf ns 1 0 plain with ⟨ct, ctBlocks, xorSteps⟩
  rw [hcf] at hc
  dsimp only at hc ⊢
  have ht := computeAeadTagWithCost_spec key aad ct nf ns
  rcases htf : computeAeadTagWithCost key aad ct nf ns with ⟨tag, tagChaChaBlocks, polyBlocks, macBytes⟩
  rw [htf] at ht
  dsimp only at ht ⊢
  have hzero := chacha20SpanBlocks_zero_start plain.size
  refine ⟨?_, ?_, ?_, ?_, hc.2.2.2⟩
  · rw [ht.1, hc.1]
  · rw [ByteArray.size_append, hc.2.1, ht.2.1]
  · rw [hc.2.2.1, hzero, ht.2.2.1]
  · rw [ht.2.2.2.1, hc.2.1]

theorem aeadDecryptWithCost_spec (key cipherWithTag aad : ByteArray) (nf : UInt32) (ns : UInt64) :
    (aeadDecryptWithCost key cipherWithTag aad nf ns).1 = aeadDecrypt key cipherWithTag aad nf ns ∧
    (cipherWithTag.size < POLY1305_TAG_LEN →
      (aeadDecryptWithCost key cipherWithTag aad nf ns).1 = none ∧
      (aeadDecryptWithCost key cipherWithTag aad nf ns).2.1 = 0 ∧
      (aeadDecryptWithCost key cipherWithTag aad nf ns).2.2.1 = 0 ∧
      (aeadDecryptWithCost key cipherWithTag aad nf ns).2.2.2 = 0) ∧
    (POLY1305_TAG_LEN ≤ cipherWithTag.size →
      (aeadDecryptWithCost key cipherWithTag aad nf ns).2.1 ≤
        ceilDiv (cipherWithTag.size - POLY1305_TAG_LEN) CHACHA20_BLOCK_BYTES + 1 ∧
      (aeadDecryptWithCost key cipherWithTag aad nf ns).2.2.1 =
        ceilDiv aad.size POLY1305_BLOCK_BYTES +
        ceilDiv (cipherWithTag.size - POLY1305_TAG_LEN) POLY1305_BLOCK_BYTES + 1 ∧
      (aeadDecryptWithCost key cipherWithTag aad nf ns).2.2.2 ≤
        cipherWithTag.size - POLY1305_TAG_LEN) ∧
    (∀ pt, (aeadDecryptWithCost key cipherWithTag aad nf ns).1 = some pt →
      pt.size = cipherWithTag.size - POLY1305_TAG_LEN) := by
  unfold aeadDecryptWithCost aeadDecrypt chacha20Crypt POLY1305_TAG_LEN
  by_cases hlt : cipherWithTag.size < 16
  · simp only [hlt, ↓reduceIte]
    refine ⟨trivial, fun _ => ⟨trivial, trivial, trivial, trivial⟩, fun hge => by omega, fun _ h => by cases h⟩
  · simp only [hlt, ↓reduceIte]
    have hctSz : (cipherWithTag.extract 0 (cipherWithTag.size - 16)).size = cipherWithTag.size - 16 := by
      simp only [ByteArray.size_extract]
      omega
    have ht := computeAeadTagWithCost_spec key aad (cipherWithTag.extract 0 (cipherWithTag.size - 16)) nf ns
    rcases htf : computeAeadTagWithCost key aad (cipherWithTag.extract 0 (cipherWithTag.size - 16)) nf ns with
      ⟨expected, tagChaChaBlocks, polyBlocks, macBytes⟩
    rw [htf] at ht
    dsimp only at ht ⊢
    rw [ht.1]
    by_cases hbeq : (computeAeadTag key aad (cipherWithTag.extract 0 (cipherWithTag.size - 16)) nf ns ==
        cipherWithTag.extract (cipherWithTag.size - 16) cipherWithTag.size) = true
    · simp only [hbeq, ↓reduceIte]
      have hc := chacha20CryptFromWithCost_spec key nf ns 1 0 (cipherWithTag.extract 0 (cipherWithTag.size - 16))
      rcases hcf : chacha20CryptFromWithCost key nf ns 1 0 (cipherWithTag.extract 0 (cipherWithTag.size - 16)) with
        ⟨pt, ptBlocks, xorSteps⟩
      rw [hcf] at hc
      dsimp only at hc ⊢
      have hzero := chacha20SpanBlocks_zero_start (cipherWithTag.extract 0 (cipherWithTag.size - 16)).size
      refine ⟨by rw [hc.1], False.elim, ?_, ?_⟩
      · intro _
        refine ⟨?_, ?_, ?_⟩
        · rw [ht.2.2.1, hc.2.2.1, hzero, hctSz]; omega
        · rw [ht.2.2.2.1, hctSz]
        · rw [hc.2.2.2, hctSz]; omega
      · intro pt' hsome
        cases hsome
        rw [hc.2.1, hctSz]
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨trivial, False.elim, ?_, fun _ h => by cases h⟩
      intro _
      refine ⟨?_, ?_, by omega⟩
      · rw [ht.2.2.1]; omega
      · rw [ht.2.2.2.1, hctSz]

def fsChaCha20AdvanceWithCost (st : FSChaCha20State) (len : Nat) : FSChaCha20State × Nat :=
  let bytePos' := st.bytePos + len
  let cc' := st.chunkCounter + 1
  if cc' == st.rekeyInterval then
    let newKey := chacha20KeystreamFrom st.key 0 st.rekeyCounter 0 bytePos' 32
    ({ key := newKey
       rekeyInterval := st.rekeyInterval
       chunkCounter := 0
       rekeyCounter := st.rekeyCounter + 1
       bytePos := 0 }, chacha20SpanBlocks bytePos' CHACHA20_KEY_BYTES)
  else
    ({ st with chunkCounter := cc', bytePos := bytePos' }, 0)

def fsChaCha20CryptWithCost (st : FSChaCha20State) (msg : ByteArray) :
    (ByteArray × FSChaCha20State) × Nat × Nat × Nat :=
  let (out, cryptBlocks, xorSteps) := chacha20CryptFromWithCost st.key 0 st.rekeyCounter 0 st.bytePos msg
  let (st', rekeyBlocks) := fsChaCha20AdvanceWithCost st msg.size
  ((out, st'), cryptBlocks, rekeyBlocks, xorSteps)

theorem fsChaCha20AdvanceWithCost_spec (st : FSChaCha20State) (len : Nat) :
    (fsChaCha20AdvanceWithCost st len).1 = st.advance len ∧
    (fsChaCha20AdvanceWithCost st len).2 ≤ 2 ∧
    (st.key.size = CHACHA20_KEY_BYTES → (fsChaCha20AdvanceWithCost st len).1.key.size = CHACHA20_KEY_BYTES) := by
  unfold fsChaCha20AdvanceWithCost FSChaCha20State.advance
  by_cases hrekey : ((st.chunkCounter + 1) == st.rekeyInterval) = true
  · simp only [hrekey, ↓reduceIte]
    refine ⟨trivial, chacha20SpanBlocks_len32_le (st.bytePos + len), fun _ => ?_⟩
    exact chacha20KeystreamFrom_size st.key 0 st.rekeyCounter 0 (st.bytePos + len) 32
  · simp only [hrekey, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, by omega, fun hk => hk⟩

theorem fsChaCha20CryptWithCost_spec (st : FSChaCha20State) (msg : ByteArray) :
    (fsChaCha20CryptWithCost st msg).1 = st.crypt msg ∧
    (fsChaCha20CryptWithCost st msg).1.1.size = msg.size ∧
    (st.key.size = CHACHA20_KEY_BYTES → (fsChaCha20CryptWithCost st msg).1.2.key.size = CHACHA20_KEY_BYTES) ∧
    (fsChaCha20CryptWithCost st msg).2.1 = chacha20SpanBlocks st.bytePos msg.size ∧
    (fsChaCha20CryptWithCost st msg).2.1 ≤ ceilDiv msg.size CHACHA20_BLOCK_BYTES + 1 ∧
    (fsChaCha20CryptWithCost st msg).2.2.1 ≤ 2 ∧
    (fsChaCha20CryptWithCost st msg).2.2.2 = msg.size := by
  unfold fsChaCha20CryptWithCost FSChaCha20State.crypt
  dsimp only
  have hc := chacha20CryptFromWithCost_spec st.key 0 st.rekeyCounter 0 st.bytePos msg
  rcases hcf : chacha20CryptFromWithCost st.key 0 st.rekeyCounter 0 st.bytePos msg with ⟨out, cryptBlocks, xorSteps⟩
  rw [hcf] at hc
  dsimp only at hc ⊢
  have ha := fsChaCha20AdvanceWithCost_spec st msg.size
  rcases haf : fsChaCha20AdvanceWithCost st msg.size with ⟨st', rekeyBlocks⟩
  rw [haf] at ha
  dsimp only at ha ⊢
  refine ⟨by rw [hc.1, ha.1], hc.2.1, ha.2.2, hc.2.2.1, ?_, ha.2.1, hc.2.2.2⟩
  rw [hc.2.2.1]
  exact chacha20SpanBlocks_le st.bytePos msg.size

def fsChaCha20StreamRekeys (st : FSChaCha20State) : List Nat → FSChaCha20State × Nat
  | [] => (st, 0)
  | len :: rest =>
    let rekeyed := if (st.chunkCounter + 1) == st.rekeyInterval then 1 else 0
    let (stEnd, rRest) := fsChaCha20StreamRekeys (st.advance len) rest
    (stEnd, rekeyed + rRest)

theorem fsChaCha20StreamRekeys_exact (st : FSChaCha20State) (lens : List Nat)
    (hpos : 0 < st.rekeyInterval) (hlt : st.chunkCounter < st.rekeyInterval) :
    (fsChaCha20StreamRekeys st lens).2 = (st.chunkCounter + lens.length) / st.rekeyInterval := by
  induction lens generalizing st with
  | nil =>
    simp only [fsChaCha20StreamRekeys, List.length_nil, Nat.add_zero]
    exact (Nat.div_eq_of_lt hlt).symm
  | cons len rest ih =>
    simp only [fsChaCha20StreamRekeys, List.length_cons]
    by_cases hhit : st.chunkCounter + 1 = st.rekeyInterval
    · have hbeq : ((st.chunkCounter + 1) == st.rekeyInterval) = true := by simp [hhit]
      simp only [hbeq, ↓reduceIte]
      have hadv : (st.advance len).rekeyInterval = st.rekeyInterval ∧ (st.advance len).chunkCounter = 0 := by
        unfold FSChaCha20State.advance
        simp [hbeq]
      have hrec := ih (st.advance len) (by rw [hadv.1]; exact hpos) (by rw [hadv.2, hadv.1]; exact hpos)
      rw [hrec, hadv.2, hadv.1, Nat.zero_add]
      have heq : st.chunkCounter + (rest.length + 1) = rest.length + st.rekeyInterval := by omega
      rw [heq, Nat.add_div_right _ hpos]
      omega
    · have hbeq : ((st.chunkCounter + 1) == st.rekeyInterval) = false := by
        simp [hhit]
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hadv : (st.advance len).rekeyInterval = st.rekeyInterval ∧
          (st.advance len).chunkCounter = st.chunkCounter + 1 := by
        unfold FSChaCha20State.advance
        simp [hbeq]
      have hrec := ih (st.advance len) (by rw [hadv.1]; exact hpos) (by rw [hadv.2, hadv.1]; omega)
      rw [hrec, hadv.2, hadv.1]
      congr 1
      omega

theorem fsChaCha20_amortized_rekey_bound (key : ByteArray) (lens : List Nat) :
    let st0 := FSChaCha20State.init key BIP324_REKEY_INTERVAL
    (fsChaCha20StreamRekeys st0 lens).2 = lens.length / BIP324_REKEY_INTERVAL ∧
    BIP324_REKEY_INTERVAL * (fsChaCha20StreamRekeys st0 lens).2 ≤ lens.length := by
  dsimp only
  have hpos : 0 < (FSChaCha20State.init key BIP324_REKEY_INTERVAL).rekeyInterval := by
    dsimp [FSChaCha20State.init, BIP324_REKEY_INTERVAL, bip324RekeyInterval]; decide
  have hlt : (FSChaCha20State.init key BIP324_REKEY_INTERVAL).chunkCounter <
      (FSChaCha20State.init key BIP324_REKEY_INTERVAL).rekeyInterval := by
    dsimp [FSChaCha20State.init, BIP324_REKEY_INTERVAL, bip324RekeyInterval]; decide
  have h := fsChaCha20StreamRekeys_exact (FSChaCha20State.init key BIP324_REKEY_INTERVAL) lens hpos hlt
  have hcc : (FSChaCha20State.init key BIP324_REKEY_INTERVAL).chunkCounter = 0 := rfl
  have hri : (FSChaCha20State.init key BIP324_REKEY_INTERVAL).rekeyInterval = BIP324_REKEY_INTERVAL := rfl
  rw [hcc, hri, Nat.zero_add] at h
  refine ⟨h, ?_⟩
  rw [h]
  exact Nat.mul_div_le lens.length BIP324_REKEY_INTERVAL

def fsAeadNextPacketWithCost (st : FSAeadState) : FSAeadState × Nat :=
  let pc' := st.packetCounter + 1
  if pc'.toNat == st.rekeyInterval then
    let oneBlock := chacha20Block st.key 0xFFFFFFFF st.rekeyCounter 1
    let newKey := oneBlock.extract 0 32
    ({ key := newKey
       rekeyInterval := st.rekeyInterval
       packetCounter := 0
       rekeyCounter := st.rekeyCounter + 1 }, 1)
  else
    ({ st with packetCounter := pc' }, 0)

def fsAeadEncryptWithCost (st : FSAeadState) (plain aad : ByteArray) :
    (ByteArray × FSAeadState) × Nat × Nat × Nat × Nat :=
  let (ct, chachaBlocks, polyBlocks, xorSteps) :=
    aeadEncryptWithCost st.key plain aad st.packetCounter st.rekeyCounter
  let (st', rekeyBlocks) := fsAeadNextPacketWithCost st
  ((ct, st'), chachaBlocks, rekeyBlocks, polyBlocks, xorSteps)

def fsAeadDecryptWithCost (st : FSAeadState) (cipher aad : ByteArray) :
    (Option ByteArray × FSAeadState) × Nat × Nat × Nat × Nat :=
  let (res, chachaBlocks, polyBlocks, xorSteps) :=
    aeadDecryptWithCost st.key cipher aad st.packetCounter st.rekeyCounter
  let (st', rekeyBlocks) := fsAeadNextPacketWithCost st
  ((res, st'), chachaBlocks, rekeyBlocks, polyBlocks, xorSteps)

theorem fsAeadNextPacketWithCost_spec (st : FSAeadState) :
    (fsAeadNextPacketWithCost st).1 = st.nextPacket ∧
    (fsAeadNextPacketWithCost st).2 ≤ 1 ∧
    (st.key.size = CHACHA20_KEY_BYTES → (fsAeadNextPacketWithCost st).1.key.size = CHACHA20_KEY_BYTES) := by
  unfold fsAeadNextPacketWithCost FSAeadState.nextPacket
  by_cases hrekey : ((st.packetCounter + 1).toNat == st.rekeyInterval) = true
  · simp only [hrekey, ↓reduceIte]
    refine ⟨trivial, Nat.le_refl 1, fun _ => ?_⟩
    rw [ByteArray.size_extract, chacha20Block_size]
    unfold CHACHA20_KEY_BYTES
    omega
  · simp only [hrekey, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, Nat.zero_le 1, fun hk => hk⟩

theorem fsAeadEncryptWithCost_spec (st : FSAeadState) (plain aad : ByteArray) :
    (fsAeadEncryptWithCost st plain aad).1 = st.encrypt plain aad ∧
    (fsAeadEncryptWithCost st plain aad).1.1.size = plain.size + POLY1305_TAG_LEN ∧
    (st.key.size = CHACHA20_KEY_BYTES → (fsAeadEncryptWithCost st plain aad).1.2.key.size = CHACHA20_KEY_BYTES) ∧
    (fsAeadEncryptWithCost st plain aad).2.1 = ceilDiv plain.size CHACHA20_BLOCK_BYTES + 1 ∧
    (fsAeadEncryptWithCost st plain aad).2.2.1 ≤ 1 ∧
    (fsAeadEncryptWithCost st plain aad).2.1 + (fsAeadEncryptWithCost st plain aad).2.2.1 ≤
      ceilDiv plain.size CHACHA20_BLOCK_BYTES + 2 ∧
    (fsAeadEncryptWithCost st plain aad).2.2.2.1 =
      ceilDiv aad.size POLY1305_BLOCK_BYTES + ceilDiv plain.size POLY1305_BLOCK_BYTES + 1 ∧
    (fsAeadEncryptWithCost st plain aad).2.2.2.2 = plain.size := by
  unfold fsAeadEncryptWithCost FSAeadState.encrypt
  dsimp only
  have he := aeadEncryptWithCost_spec st.key plain aad st.packetCounter st.rekeyCounter
  rcases hef : aeadEncryptWithCost st.key plain aad st.packetCounter st.rekeyCounter with
    ⟨ct, chachaBlocks, polyBlocks, xorSteps⟩
  rw [hef] at he
  dsimp only at he ⊢
  have hn := fsAeadNextPacketWithCost_spec st
  rcases hnf : fsAeadNextPacketWithCost st with ⟨st', rekeyBlocks⟩
  rw [hnf] at hn
  dsimp only at hn ⊢
  refine ⟨by rw [he.1, hn.1], he.2.1, hn.2.2, he.2.2.1, hn.2.1, ?_, he.2.2.2.1, he.2.2.2.2⟩
  omega

theorem fsAeadDecryptWithCost_spec (st : FSAeadState) (cipher aad : ByteArray) :
    (fsAeadDecryptWithCost st cipher aad).1 = st.decrypt cipher aad ∧
    (st.key.size = CHACHA20_KEY_BYTES → (fsAeadDecryptWithCost st cipher aad).1.2.key.size = CHACHA20_KEY_BYTES) ∧
    (fsAeadDecryptWithCost st cipher aad).2.2.1 ≤ 1 ∧
    (cipher.size < POLY1305_TAG_LEN →
      (fsAeadDecryptWithCost st cipher aad).1.1 = none ∧
      (fsAeadDecryptWithCost st cipher aad).2.1 = 0 ∧
      (fsAeadDecryptWithCost st cipher aad).2.2.2.1 = 0 ∧
      (fsAeadDecryptWithCost st cipher aad).2.2.2.2 = 0) ∧
    (POLY1305_TAG_LEN ≤ cipher.size →
      (fsAeadDecryptWithCost st cipher aad).2.1 + (fsAeadDecryptWithCost st cipher aad).2.2.1 ≤
        ceilDiv (cipher.size - POLY1305_TAG_LEN) CHACHA20_BLOCK_BYTES + 2 ∧
      (fsAeadDecryptWithCost st cipher aad).2.2.2.1 =
        ceilDiv aad.size POLY1305_BLOCK_BYTES +
        ceilDiv (cipher.size - POLY1305_TAG_LEN) POLY1305_BLOCK_BYTES + 1 ∧
      (fsAeadDecryptWithCost st cipher aad).2.2.2.2 ≤ cipher.size - POLY1305_TAG_LEN) ∧
    (∀ pt, (fsAeadDecryptWithCost st cipher aad).1.1 = some pt →
      pt.size = cipher.size - POLY1305_TAG_LEN) := by
  unfold fsAeadDecryptWithCost FSAeadState.decrypt
  dsimp only
  have hd := aeadDecryptWithCost_spec st.key cipher aad st.packetCounter st.rekeyCounter
  rcases hdf : aeadDecryptWithCost st.key cipher aad st.packetCounter st.rekeyCounter with
    ⟨res, chachaBlocks, polyBlocks, xorSteps⟩
  rw [hdf] at hd
  dsimp only at hd ⊢
  have hn := fsAeadNextPacketWithCost_spec st
  rcases hnf : fsAeadNextPacketWithCost st with ⟨st', rekeyBlocks⟩
  rw [hnf] at hn
  dsimp only at hn ⊢
  refine ⟨by rw [hd.1, hn.1], hn.2.2, hn.2.1, hd.2.1, ?_, hd.2.2.2⟩
  intro hge
  have hb := hd.2.2.1 hge
  exact ⟨by omega, hb.2.1, hb.2.2⟩

def fsAeadEncryptStreamWithCost (st : FSAeadState) :
    List (ByteArray × ByteArray) → (List ByteArray × FSAeadState) × Nat × Nat × Nat
  | [] => (([], st), 0, 0, 0)
  | (plain, aad) :: rest =>
    let ((ct, st1), cb, rb, pb, _) := fsAeadEncryptWithCost st plain aad
    let ((cts, st2), cbRest, rbRest, pbRest) := fsAeadEncryptStreamWithCost st1 rest
    ((ct :: cts, st2), cb + cbRest, rb + rbRest, pb + pbRest)

def fsAeadDecryptStreamWithCost (st : FSAeadState) :
    List (ByteArray × ByteArray) → (List (Option ByteArray) × FSAeadState) × Nat × Nat × Nat
  | [] => (([], st), 0, 0, 0)
  | (ct, aad) :: rest =>
    let ((pt, st1), cb, rb, pb, _) := fsAeadDecryptWithCost st ct aad
    let ((pts, st2), cbRest, rbRest, pbRest) := fsAeadDecryptStreamWithCost st1 rest
    ((pt :: pts, st2), cb + cbRest, rb + rbRest, pb + pbRest)

theorem uint32_succ_toNat_of_lt (x : UInt32) (R : Nat) (hR : R < UInt32.size) (hlt : x.toNat < R) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [UInt32.toNat_add]
  have h1 : (1 : UInt32).toNat = 1 := rfl
  rw [h1]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt hR)

theorem fsAeadEncryptStreamWithCost_rekeys (st : FSAeadState) (packets : List (ByteArray × ByteArray))
    (hpos : 0 < st.rekeyInterval) (hR : st.rekeyInterval < UInt32.size)
    (hlt : st.packetCounter.toNat < st.rekeyInterval) :
    (fsAeadEncryptStreamWithCost st packets).1 = fsAeadEncryptStream st packets ∧
    (fsAeadEncryptStreamWithCost st packets).2.2.1 =
      (st.packetCounter.toNat + packets.length) / st.rekeyInterval := by
  induction packets generalizing st with
  | nil =>
    simp only [fsAeadEncryptStreamWithCost, fsAeadEncryptStream, List.length_nil, Nat.add_zero]
    exact ⟨trivial, (Nat.div_eq_of_lt hlt).symm⟩
  | cons pkt rest ih =>
    rcases pkt with ⟨plain, aad⟩
    simp only [fsAeadEncryptStreamWithCost, fsAeadEncryptStream, List.length_cons]
    have he := fsAeadEncryptWithCost_spec st plain aad
    rcases hef : fsAeadEncryptWithCost st plain aad with ⟨⟨ct, st1⟩, cb, rb, pb, xs⟩
    rw [hef] at he
    dsimp only at he ⊢
    have hpcSucc := uint32_succ_toNat_of_lt st.packetCounter st.rekeyInterval hR hlt
    have hst1Eq : st1 = st.nextPacket := by
      have := congrArg Prod.snd he.1
      simpa [FSAeadState.encrypt] using this
    have hctEq : ct = (st.encrypt plain aad).1 := congrArg Prod.fst he.1
    have hrbEq : rb = (fsAeadNextPacketWithCost st).2 := by
      unfold fsAeadEncryptWithCost at hef
      simp only [Prod.mk.injEq] at hef
      exact hef.2.2.1.symm
    by_cases hhit : st.packetCounter.toNat + 1 = st.rekeyInterval
    · have hbeq : ((st.packetCounter + 1).toNat == st.rekeyInterval) = true := by
        rw [hpcSucc]; simp [hhit]
      have hrb1 : rb = 1 := by
        rw [hrbEq]; unfold fsAeadNextPacketWithCost; simp only [hbeq, ↓reduceIte]
      have hst1Meta : st1.rekeyInterval = st.rekeyInterval ∧ st1.packetCounter.toNat = 0 := by
        rw [hst1Eq]; unfold FSAeadState.nextPacket; simp only [hbeq, ↓reduceIte]; exact ⟨trivial, rfl⟩
      have hrec := ih st1 (by rw [hst1Meta.1]; exact hpos) (by rw [hst1Meta.1]; exact hR)
        (by rw [hst1Meta.2, hst1Meta.1]; exact hpos)
      rcases hrf : fsAeadEncryptStreamWithCost st1 rest with ⟨⟨cts, st2⟩, cbR, rbR, pbR⟩
      rw [hrf] at hrec
      dsimp only at hrec ⊢
      refine ⟨?_, ?_⟩
      · simp only [FSAeadState.encrypt] at hctEq ⊢
        rw [hctEq, ← hst1Eq, ← hrec.1]
      · rw [hrb1, hrec.2, hst1Meta.2, hst1Meta.1, Nat.zero_add]
        have heq : st.packetCounter.toNat + (rest.length + 1) = rest.length + st.rekeyInterval := by omega
        rw [heq, Nat.add_div_right _ hpos]
        omega
    · have hbeq : ((st.packetCounter + 1).toNat == st.rekeyInterval) = false := by
        rw [hpcSucc]; simp [hhit]
      have hrb0 : rb = 0 := by
        rw [hrbEq]; unfold fsAeadNextPacketWithCost; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hst1Meta : st1.rekeyInterval = st.rekeyInterval ∧
          st1.packetCounter.toNat = st.packetCounter.toNat + 1 := by
        rw [hst1Eq]; unfold FSAeadState.nextPacket; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, hpcSucc⟩
      have hrec := ih st1 (by rw [hst1Meta.1]; exact hpos) (by rw [hst1Meta.1]; exact hR)
        (by rw [hst1Meta.2, hst1Meta.1]; omega)
      rcases hrf : fsAeadEncryptStreamWithCost st1 rest with ⟨⟨cts, st2⟩, cbR, rbR, pbR⟩
      rw [hrf] at hrec
      dsimp only at hrec ⊢
      refine ⟨?_, ?_⟩
      · simp only [FSAeadState.encrypt] at hctEq ⊢
        rw [hctEq, ← hst1Eq, ← hrec.1]
      · rw [hrb0, Nat.zero_add, hrec.2, hst1Meta.2, hst1Meta.1]
        congr 1
        omega

theorem fsAeadDecryptStreamWithCost_rekeys (st : FSAeadState) (packets : List (ByteArray × ByteArray))
    (hpos : 0 < st.rekeyInterval) (hR : st.rekeyInterval < UInt32.size)
    (hlt : st.packetCounter.toNat < st.rekeyInterval) :
    (fsAeadDecryptStreamWithCost st packets).1 = fsAeadDecryptStream st packets ∧
    (fsAeadDecryptStreamWithCost st packets).2.2.1 =
      (st.packetCounter.toNat + packets.length) / st.rekeyInterval := by
  induction packets generalizing st with
  | nil =>
    simp only [fsAeadDecryptStreamWithCost, fsAeadDecryptStream, List.length_nil, Nat.add_zero]
    exact ⟨trivial, (Nat.div_eq_of_lt hlt).symm⟩
  | cons pkt rest ih =>
    rcases pkt with ⟨ct, aad⟩
    simp only [fsAeadDecryptStreamWithCost, fsAeadDecryptStream, List.length_cons]
    have hd := fsAeadDecryptWithCost_spec st ct aad
    rcases hdf : fsAeadDecryptWithCost st ct aad with ⟨⟨pt, st1⟩, cb, rb, pb, xs⟩
    rw [hdf] at hd
    dsimp only at hd ⊢
    have hpcSucc := uint32_succ_toNat_of_lt st.packetCounter st.rekeyInterval hR hlt
    have hst1Eq : st1 = st.nextPacket := by
      have := congrArg Prod.snd hd.1
      simpa [FSAeadState.decrypt] using this
    have hptEq : pt = (st.decrypt ct aad).1 := congrArg Prod.fst hd.1
    have hrbEq : rb = (fsAeadNextPacketWithCost st).2 := by
      unfold fsAeadDecryptWithCost at hdf
      simp only [Prod.mk.injEq] at hdf
      exact hdf.2.2.1.symm
    by_cases hhit : st.packetCounter.toNat + 1 = st.rekeyInterval
    · have hbeq : ((st.packetCounter + 1).toNat == st.rekeyInterval) = true := by
        rw [hpcSucc]; simp [hhit]
      have hrb1 : rb = 1 := by
        rw [hrbEq]; unfold fsAeadNextPacketWithCost; simp only [hbeq, ↓reduceIte]
      have hst1Meta : st1.rekeyInterval = st.rekeyInterval ∧ st1.packetCounter.toNat = 0 := by
        rw [hst1Eq]; unfold FSAeadState.nextPacket; simp only [hbeq, ↓reduceIte]; exact ⟨trivial, rfl⟩
      have hrec := ih st1 (by rw [hst1Meta.1]; exact hpos) (by rw [hst1Meta.1]; exact hR)
        (by rw [hst1Meta.2, hst1Meta.1]; exact hpos)
      rcases hrf : fsAeadDecryptStreamWithCost st1 rest with ⟨⟨pts, st2⟩, cbR, rbR, pbR⟩
      rw [hrf] at hrec
      dsimp only at hrec ⊢
      refine ⟨?_, ?_⟩
      · simp only [FSAeadState.decrypt] at hptEq ⊢
        rw [hptEq, ← hst1Eq, ← hrec.1]
      · rw [hrb1, hrec.2, hst1Meta.2, hst1Meta.1, Nat.zero_add]
        have heq : st.packetCounter.toNat + (rest.length + 1) = rest.length + st.rekeyInterval := by omega
        rw [heq, Nat.add_div_right _ hpos]
        omega
    · have hbeq : ((st.packetCounter + 1).toNat == st.rekeyInterval) = false := by
        rw [hpcSucc]; simp [hhit]
      have hrb0 : rb = 0 := by
        rw [hrbEq]; unfold fsAeadNextPacketWithCost; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hst1Meta : st1.rekeyInterval = st.rekeyInterval ∧
          st1.packetCounter.toNat = st.packetCounter.toNat + 1 := by
        rw [hst1Eq]; unfold FSAeadState.nextPacket; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, hpcSucc⟩
      have hrec := ih st1 (by rw [hst1Meta.1]; exact hpos) (by rw [hst1Meta.1]; exact hR)
        (by rw [hst1Meta.2, hst1Meta.1]; omega)
      rcases hrf : fsAeadDecryptStreamWithCost st1 rest with ⟨⟨pts, st2⟩, cbR, rbR, pbR⟩
      rw [hrf] at hrec
      dsimp only at hrec ⊢
      refine ⟨?_, ?_⟩
      · simp only [FSAeadState.decrypt] at hptEq ⊢
        rw [hptEq, ← hst1Eq, ← hrec.1]
      · rw [hrb0, Nat.zero_add, hrec.2, hst1Meta.2, hst1Meta.1]
        congr 1
        omega

theorem fsAead_stream_amortized_rekey_bound (key : ByteArray) (packets : List (ByteArray × ByteArray)) :
    let st0 := FSAeadState.init key BIP324_REKEY_INTERVAL
    (fsAeadEncryptStreamWithCost st0 packets).1 = fsAeadEncryptStream st0 packets ∧
    (fsAeadEncryptStreamWithCost st0 packets).2.2.1 = packets.length / BIP324_REKEY_INTERVAL ∧
    BIP324_REKEY_INTERVAL * (fsAeadEncryptStreamWithCost st0 packets).2.2.1 ≤ packets.length ∧
    (fsAeadDecryptStreamWithCost st0 packets).1 = fsAeadDecryptStream st0 packets ∧
    (fsAeadDecryptStreamWithCost st0 packets).2.2.1 = packets.length / BIP324_REKEY_INTERVAL ∧
    BIP324_REKEY_INTERVAL * (fsAeadDecryptStreamWithCost st0 packets).2.2.1 ≤ packets.length := by
  dsimp only
  have hpos : 0 < (FSAeadState.init key BIP324_REKEY_INTERVAL).rekeyInterval := by
    dsimp [FSAeadState.init, BIP324_REKEY_INTERVAL, bip324RekeyInterval]; decide
  have hR : (FSAeadState.init key BIP324_REKEY_INTERVAL).rekeyInterval < UInt32.size := by
    dsimp [FSAeadState.init, BIP324_REKEY_INTERVAL, bip324RekeyInterval]; decide
  have hlt : (FSAeadState.init key BIP324_REKEY_INTERVAL).packetCounter.toNat <
      (FSAeadState.init key BIP324_REKEY_INTERVAL).rekeyInterval := by
    dsimp [FSAeadState.init, BIP324_REKEY_INTERVAL, bip324RekeyInterval]; decide
  have he := fsAeadEncryptStreamWithCost_rekeys (FSAeadState.init key BIP324_REKEY_INTERVAL) packets hpos hR hlt
  have hd := fsAeadDecryptStreamWithCost_rekeys (FSAeadState.init key BIP324_REKEY_INTERVAL) packets hpos hR hlt
  have hpc0 : (FSAeadState.init key BIP324_REKEY_INTERVAL).packetCounter.toNat = 0 := rfl
  have hri0 : (FSAeadState.init key BIP324_REKEY_INTERVAL).rekeyInterval = BIP324_REKEY_INTERVAL := rfl
  rw [hpc0, hri0, Nat.zero_add] at he hd
  refine ⟨he.1, he.2, ?_, hd.1, hd.2, ?_⟩
  · rw [he.2]; exact Nat.mul_div_le packets.length BIP324_REKEY_INTERVAL
  · rw [hd.2]; exact Nat.mul_div_le packets.length BIP324_REKEY_INTERVAL

def bip324InitWithCost (ecdhSecret networkMagic : ByteArray) (initiator selfDecrypt : Bool) :
    Bip324State × Nat × Nat × Nat :=
  let salt := "bitcoin_v2_shared_secret".toUTF8 ++ networkMagic
  let (hkdf, c0, b0) := hkdfInitWithCost ecdhSecret salt
  let (initL, c1, b1) := hkdfExpand32WithCost hkdf "initiator_L".toUTF8
  let (initP, c2, b2) := hkdfExpand32WithCost hkdf "initiator_P".toUTF8
  let (respL, c3, b3) := hkdfExpand32WithCost hkdf "responder_L".toUTF8
  let (respP, c4, b4) := hkdfExpand32WithCost hkdf "responder_P".toUTF8
  let (garb, c5, b5) := hkdfExpand32WithCost hkdf "garbage_terminators".toUTF8
  let (sid, c6, b6) := hkdfExpand32WithCost hkdf "session_id".toUTF8
  let side := initiator != selfDecrypt
  let sendLKey := if side then initL else respL
  let recvLKey := if side then respL else initL
  let sendPKey := if side then initP else respP
  let recvPKey := if side then respP else initP
  let g0 := garb.extract 0 16
  let g1 := garb.extract 16 32
  ({ sendL := FSChaCha20State.init sendLKey bip324RekeyInterval
     recvL := FSChaCha20State.init recvLKey bip324RekeyInterval
     sendP := FSAeadState.init sendPKey bip324RekeyInterval
     recvP := FSAeadState.init recvPKey bip324RekeyInterval
     sessionId := sid
     sendGarbageTerminator := if initiator then g0 else g1
     recvGarbageTerminator := if initiator then g1 else g0 },
   BIP324_INIT_HMAC_CALLS,
   c0 + c1 + c2 + c3 + c4 + c5 + c6,
   b0 + b1 + b2 + b3 + b4 + b5 + b6)

theorem bip324InitWithCost_spec (ecdhSecret networkMagic : ByteArray) (initiator selfDecrypt : Bool) :
    let r := bip324InitWithCost ecdhSecret networkMagic initiator selfDecrypt
    r.1 = Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt ∧
    r.1.sendL.key.size = CHACHA20_KEY_BYTES ∧
    r.1.recvL.key.size = CHACHA20_KEY_BYTES ∧
    r.1.sendP.key.size = CHACHA20_KEY_BYTES ∧
    r.1.recvP.key.size = CHACHA20_KEY_BYTES ∧
    r.1.sessionId.size = BIP324_SESSION_ID_LEN ∧
    r.1.sendGarbageTerminator.size = BIP324_GARBAGE_TERMINATOR_LEN ∧
    r.1.recvGarbageTerminator.size = BIP324_GARBAGE_TERMINATOR_LEN ∧
    bip324StateKeyBytes r.1 = BIP324_STATE_KEY_BYTES ∧
    (ecdhSecret.size = CHACHA20_KEY_BYTES → networkMagic.size = BIP324_NETWORK_MAGIC_LEN →
      r.2.1 = BIP324_INIT_HMAC_CALLS ∧
      r.2.2.1 = BIP324_INIT_SHA256_CALLS ∧
      r.2.2.2 = BIP324_INIT_SHA256_BLOCKS) := by
  dsimp only
  let salt := "bitcoin_v2_shared_secret".toUTF8 ++ networkMagic
  have h0 := hkdf_init_cost_bounds ecdhSecret salt
  let hkdf := HkdfState.init ecdhSecret salt
  have hprk : hkdf.prk.size = SHA256_DIGEST_BYTES := hkdf_prk_size ecdhSecret salt
  have h1 := hkdf_expand32_cost_bounds hkdf "initiator_L".toUTF8
  have h2 := hkdf_expand32_cost_bounds hkdf "initiator_P".toUTF8
  have h3 := hkdf_expand32_cost_bounds hkdf "responder_L".toUTF8
  have h4 := hkdf_expand32_cost_bounds hkdf "responder_P".toUTF8
  have h5 := hkdf_expand32_cost_bounds hkdf "garbage_terminators".toUTF8
  have h6 := hkdf_expand32_cost_bounds hkdf "session_id".toUTF8
  have hSaltPrefix : "bitcoin_v2_shared_secret".toUTF8.size = BIP324_SALT_PREFIX_LEN := by decide
  have hL1 : "initiator_L".toUTF8.size ≤ 54 := by decide
  have hL2 : "initiator_P".toUTF8.size ≤ 54 := by decide
  have hL3 : "responder_L".toUTF8.size ≤ 54 := by decide
  have hL4 : "responder_P".toUTF8.size ≤ 54 := by decide
  have hL5 : "garbage_terminators".toUTF8.size ≤ 54 := by decide
  have hL6 : "session_id".toUTF8.size ≤ 54 := by decide
  have hEq : (bip324InitWithCost ecdhSecret networkMagic initiator selfDecrypt).1 =
      Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt := by
    unfold bip324InitWithCost Bip324State.initFromEcdhSecret
    simp only [hkdfInitWithCost, hkdfExpand32WithCost, hmacSha256WithCost, HkdfState.init, HkdfState.expand32]
  have hsendL : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).sendL.key.size = CHACHA20_KEY_BYTES := by
    unfold Bip324State.initFromEcdhSecret FSChaCha20State.init
    dsimp only
    split <;> exact hkdf_expand32_size _ _
  have hrecvL : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).recvL.key.size = CHACHA20_KEY_BYTES := by
    unfold Bip324State.initFromEcdhSecret FSChaCha20State.init
    dsimp only
    split <;> exact hkdf_expand32_size _ _
  have hsendP : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).sendP.key.size = CHACHA20_KEY_BYTES := by
    unfold Bip324State.initFromEcdhSecret FSAeadState.init
    dsimp only
    split <;> exact hkdf_expand32_size _ _
  have hrecvP : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).recvP.key.size = CHACHA20_KEY_BYTES := by
    unfold Bip324State.initFromEcdhSecret FSAeadState.init
    dsimp only
    split <;> exact hkdf_expand32_size _ _
  have hsendG : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).sendGarbageTerminator.size = BIP324_GARBAGE_TERMINATOR_LEN := by
    unfold Bip324State.initFromEcdhSecret
    dsimp only
    split
    · rw [ByteArray.size_extract, hkdf_expand32_size]; decide
    · rw [ByteArray.size_extract, hkdf_expand32_size]; decide
  have hrecvG : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).recvGarbageTerminator.size = BIP324_GARBAGE_TERMINATOR_LEN := by
    unfold Bip324State.initFromEcdhSecret
    dsimp only
    split
    · rw [ByteArray.size_extract, hkdf_expand32_size]; decide
    · rw [ByteArray.size_extract, hkdf_expand32_size]; decide
  have hsid : (Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator selfDecrypt).sessionId.size = BIP324_SESSION_ID_LEN := by
    unfold Bip324State.initFromEcdhSecret
    dsimp only
    exact hkdf_expand32_size _ _
  refine ⟨hEq, by rw [hEq]; exact hsendL, by rw [hEq]; exact hrecvL, by rw [hEq]; exact hsendP,
    by rw [hEq]; exact hrecvP, by rw [hEq]; exact hsid, by rw [hEq]; exact hsendG, by rw [hEq]; exact hrecvG, ?_, ?_⟩
  · rw [hEq]
    unfold bip324StateKeyBytes BIP324_STATE_KEY_BYTES
    rw [hsendL, hrecvL, hsendP, hrecvP, hsid, hsendG, hrecvG]
    omega
  · intro hikm hmag
    have hsLe : salt.size ≤ SHA256_BLOCK_BYTES := by
      simp only [salt, ByteArray.size_append, hSaltPrefix, hmag]
      decide
    have hc0 := h0.2.2.2 hsLe hikm
    have hc1 := h1.2.2.1 hprk
    have hb1 := h1.2.2.2.1 hprk hL1
    have hc2 := h2.2.2.1 hprk
    have hb2 := h2.2.2.2.1 hprk hL2
    have hc3 := h3.2.2.1 hprk
    have hb3 := h3.2.2.2.1 hprk hL3
    have hc4 := h4.2.2.1 hprk
    have hb4 := h4.2.2.2.1 hprk hL4
    have hc5 := h5.2.2.1 hprk
    have hb5 := h5.2.2.2.1 hprk hL5
    have hc6 := h6.2.2.1 hprk
    have hb6 := h6.2.2.2.1 hprk hL6
    unfold bip324InitWithCost BIP324_INIT_SHA256_CALLS BIP324_INIT_SHA256_BLOCKS
      BIP324_INIT_HMAC_CALLS BIP324_HKDF_INFO_COUNT
    dsimp only
    have hhkdfEq : (hkdfInitWithCost ecdhSecret salt).1 = hkdf := h0.1
    rw [hhkdfEq]
    refine ⟨rfl, ?_, ?_⟩
    · have hc0' : (hkdfInitWithCost ecdhSecret ("bitcoin_v2_shared_secret".toUTF8 ++ networkMagic)).2.1 = 2 := hc0.1
      rw [hc0', hc1.1, hc2.1, hc3.1, hc4.1, hc5.1, hc6.1]
    · have hb0' : (hkdfInitWithCost ecdhSecret ("bitcoin_v2_shared_secret".toUTF8 ++ networkMagic)).2.2 = 4 := hc0.2
      rw [hb0', hb1, hb2, hb3, hb4, hb5, hb6]

def bip324EncryptWithCost (st : Bip324State) (contents aad : ByteArray) (ignore : Bool) :
    (ByteArray × Bip324State) × Nat × Nat × Nat :=
  let ((encLen, sendL'), lenCryptBlocks, lenRekeyBlocks, lenXorSteps) :=
    fsChaCha20CryptWithCost st.sendL (encodeLen3 contents.size)
  let header : ByteArray := ByteArray.empty.push (if ignore then bip324IgnoreBit else 0)
  let ((encPayload, sendP'), pChaChaBlocks, pRekeyBlocks, polyBlocks, pXorSteps) :=
    fsAeadEncryptWithCost st.sendP (header ++ contents) aad
  ((encLen ++ encPayload, { st with sendL := sendL', sendP := sendP' }),
   lenCryptBlocks + lenRekeyBlocks + pChaChaBlocks + pRekeyBlocks,
   polyBlocks,
   lenXorSteps + pXorSteps)

def bip324DecryptPacketWithCost (st : Bip324State) (encLen encPayload aad : ByteArray) :
    (Nat × Option (Bool × ByteArray) × Bip324State) × Nat × Nat × Nat :=
  let ((decLenBytes, recvL'), lenCryptBlocks, lenRekeyBlocks, lenXorSteps) :=
    fsChaCha20CryptWithCost st.recvL encLen
  let decLen := decodeLen3 decLenBytes
  let ((res, recvP'), pChaChaBlocks, pRekeyBlocks, polyBlocks, pXorSteps) :=
    fsAeadDecryptWithCost st.recvP encPayload aad
  let st' := { st with recvL := recvL', recvP := recvP' }
  let decOut := match res with
    | none => none
    | some plain =>
      if plain.size < 1 then
        none
      else
        let ign := ((plain[0]!) &&& bip324IgnoreBit) == bip324IgnoreBit
        some (ign, plain.extract 1 plain.size)
  ((decLen, decOut, st'),
   lenCryptBlocks + lenRekeyBlocks + pChaChaBlocks + pRekeyBlocks,
   polyBlocks,
   lenXorSteps + pXorSteps)

theorem bip324EncryptWithCost_spec (st : Bip324State) (contents aad : ByteArray) (ignore : Bool) :
    let r := bip324EncryptWithCost st contents aad ignore
    r.1 = st.encrypt contents aad ignore ∧
    r.1.1.size = contents.size + BIP324_EXPANSION ∧
    r.2.1 ≤ ceilDiv (contents.size + BIP324_HEADER_LEN) CHACHA20_BLOCK_BYTES + 6 ∧
    r.2.2.1 = ceilDiv aad.size POLY1305_BLOCK_BYTES +
      ceilDiv (contents.size + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES + 1 ∧
    r.2.2.2 = contents.size + BIP324_LENGTH_LEN + BIP324_HEADER_LEN ∧
    (st.sendL.key.size = CHACHA20_KEY_BYTES → st.sendP.key.size = CHACHA20_KEY_BYTES →
      r.1.2.sendL.key.size = CHACHA20_KEY_BYTES ∧
      r.1.2.sendP.key.size = CHACHA20_KEY_BYTES ∧
      bip324StateKeyBytes r.1.2 = bip324StateKeyBytes st) := by
  dsimp only
  unfold bip324EncryptWithCost Bip324State.encrypt
  dsimp only
  let header : ByteArray := ByteArray.empty.push (if ignore then bip324IgnoreBit else 0)
  have hHdrSz : header.size = BIP324_HEADER_LEN := by simp [header, ByteArray.size_push, BIP324_HEADER_LEN]
  have hPlainSz : (header ++ contents).size = contents.size + BIP324_HEADER_LEN := by
    rw [ByteArray.size_append, hHdrSz]; omega
  have hLenSz : (encodeLen3 contents.size).size = BIP324_LENGTH_LEN := encodeLen3_size contents.size
  have hL := fsChaCha20CryptWithCost_spec st.sendL (encodeLen3 contents.size)
  rcases hLf : fsChaCha20CryptWithCost st.sendL (encodeLen3 contents.size) with
    ⟨⟨encLen, sendL'⟩, lenCB, lenRB, lenXS⟩
  rw [hLf] at hL
  dsimp only at hL ⊢
  have hP := fsAeadEncryptWithCost_spec st.sendP (header ++ contents) aad
  rcases hPf : fsAeadEncryptWithCost st.sendP (header ++ contents) aad with
    ⟨⟨encPayload, sendP'⟩, pCB, pRB, polyB, pXS⟩
  rw [hPf] at hP
  dsimp only at hP ⊢
  have hLenCB : lenCB ≤ 2 := by
    rw [hL.2.2.2.1, hLenSz]
    exact chacha20SpanBlocks_len3_le st.sendL.bytePos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hL.1, ← hP.1]
  · rw [ByteArray.size_append, hL.2.1, hLenSz, hP.2.1, hPlainSz]
    unfold BIP324_EXPANSION BIP324_LENGTH_LEN BIP324_HEADER_LEN POLY1305_TAG_LEN
    omega
  · have h1 := hL.2.2.2.2.2.1
    have h2 := hP.2.2.2.2.2.1
    rw [hPlainSz] at h2
    omega
  · rw [hP.2.2.2.2.2.2.1, hPlainSz]
  · rw [hL.2.2.2.2.2.2, hLenSz, hP.2.2.2.2.2.2.2, hPlainSz]
    omega
  · intro hLk hPk
    have hLk' := hL.2.2.1 hLk
    have hPk' := hP.2.2.1 hPk
    refine ⟨hLk', hPk', ?_⟩
    unfold bip324StateKeyBytes
    dsimp only
    rw [hLk', hPk', hLk, hPk]

theorem bip324DecryptPacketWithCost_spec (st : Bip324State) (encLen encPayload aad : ByteArray) :
    let r := bip324DecryptPacketWithCost st encLen encPayload aad
    let (decLen0, st1) := st.decryptLength encLen
    let (decOut0, st2) := st1.decrypt encPayload aad
    r.1 = (decLen0, decOut0, st2) ∧
    (st.recvL.key.size = CHACHA20_KEY_BYTES → st.recvP.key.size = CHACHA20_KEY_BYTES →
      r.1.2.2.recvL.key.size = CHACHA20_KEY_BYTES ∧
      r.1.2.2.recvP.key.size = CHACHA20_KEY_BYTES ∧
      bip324StateKeyBytes r.1.2.2 = bip324StateKeyBytes st) ∧
    (encLen.size = BIP324_LENGTH_LEN →
      ∀ contentsLen, encPayload.size = contentsLen + BIP324_HEADER_LEN + POLY1305_TAG_LEN →
        r.2.1 ≤ ceilDiv (contentsLen + BIP324_HEADER_LEN) CHACHA20_BLOCK_BYTES + 6 ∧
        r.2.2.1 = ceilDiv aad.size POLY1305_BLOCK_BYTES +
          ceilDiv (contentsLen + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES + 1 ∧
        r.2.2.2 ≤ contentsLen + BIP324_LENGTH_LEN + BIP324_HEADER_LEN ∧
        (∀ ign pt, r.1.2.1 = some (ign, pt) → pt.size = contentsLen)) := by
  dsimp only
  unfold bip324DecryptPacketWithCost Bip324State.decryptLength Bip324State.decrypt
  dsimp only
  have hL := fsChaCha20CryptWithCost_spec st.recvL encLen
  rcases hLf : fsChaCha20CryptWithCost st.recvL encLen with
    ⟨⟨decLenBytes, recvL'⟩, lenCB, lenRB, lenXS⟩
  rw [hLf] at hL
  dsimp only at hL ⊢
  have hP := fsAeadDecryptWithCost_spec st.recvP encPayload aad
  rcases hPf : fsAeadDecryptWithCost st.recvP encPayload aad with
    ⟨⟨res, recvP'⟩, pCB, pRB, polyB, pXS⟩
  rw [hPf] at hP
  dsimp only at hP ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [← hL.1, ← hP.1]
    dsimp only
    cases res with
    | none => rfl
    | some plain =>
      dsimp only
      split <;> rfl
  · intro hLk hPk
    have hLk' := hL.2.2.1 hLk
    have hPk' := hP.2.1 hPk
    refine ⟨hLk', hPk', ?_⟩
    unfold bip324StateKeyBytes
    dsimp only
    rw [hLk', hPk', hLk, hPk]
  · intro hEncLen contentsLen hPaySz
    have hLenCB : lenCB ≤ 2 := by
      rw [hL.2.2.2.1, hEncLen]
      exact chacha20SpanBlocks_len3_le st.recvL.bytePos
    have hge : POLY1305_TAG_LEN ≤ encPayload.size := by
      unfold POLY1305_TAG_LEN BIP324_HEADER_LEN at *; omega
    have hsub : encPayload.size - POLY1305_TAG_LEN = contentsLen + BIP324_HEADER_LEN := by
      unfold POLY1305_TAG_LEN BIP324_HEADER_LEN at *; omega
    have hPb := hP.2.2.2.2.1 hge
    rw [hsub] at hPb
    have hLenRB := hL.2.2.2.2.2.1
    have hLenXS := hL.2.2.2.2.2.2
    refine ⟨by omega, hPb.2.1, by omega, ?_⟩
    intro ign pt hsome
    cases hres : res with
    | none =>
      rw [hres] at hsome
      cases hsome
    | some plain =>
      rw [hres] at hsome
      dsimp only at hsome
      by_cases hlt1 : plain.size < 1
      · simp only [hlt1, ↓reduceIte] at hsome
        cases hsome
      · simp only [hlt1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
        have hptSz := hP.2.2.2.2.2 plain hres
        rw [← hsome.2, ByteArray.size_extract, hptSz, hsub]
        unfold BIP324_HEADER_LEN
        omega

def MAINNET_4MB_MAX_PACKET_BYTES : Nat := MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_EXPANSION
def MAINNET_4MB_MAX_CHACHA20_BLOCKS : Nat :=
  ceilDiv (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN) CHACHA20_BLOCK_BYTES + 6
def MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD : Nat :=
  ceilDiv (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES + 1
def MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD : Nat :=
  ceilDiv V2_MAX_GARBAGE_LEN POLY1305_BLOCK_BYTES +
  ceilDiv (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES + 1
def MAINNET_4MB_MAX_XOR_STEPS : Nat :=
  MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_LENGTH_LEN + BIP324_HEADER_LEN
def HANDSHAKE_1MSG_CHACHA20_BLOCKS : Nat := 3
def HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS : Nat :=
  ceilDiv V2_MAX_GARBAGE_LEN POLY1305_BLOCK_BYTES + 2
def HANDSHAKE_1MSG_EMPTY_AAD_POLY1305_BLOCKS : Nat := 2
def HANDSHAKE_1MSG_XOR_STEPS : Nat := BIP324_LENGTH_LEN + BIP324_HEADER_LEN

theorem bip324_mainnet_4mb_packet_bounds (st : Bip324State) (contents aad encLen encPayload : ByteArray)
    (ignore : Bool)
    (hLen : contents.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH)
    (hEncLen : encLen.size = BIP324_LENGTH_LEN)
    (hPaySz : encPayload.size = contents.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN) :
    let re := bip324EncryptWithCost st contents aad ignore
    let rd := bip324DecryptPacketWithCost st encLen encPayload aad
    re.1.1.size ≤ MAINNET_4MB_MAX_PACKET_BYTES ∧
    contents.size ≤ BIP324_MAX_PACKET_CONTENTS_LEN ∧
    decodeLen3 (encodeLen3 contents.size) = contents.size ∧
    re.2.1 ≤ MAINNET_4MB_MAX_CHACHA20_BLOCKS ∧
    re.2.2.2 ≤ MAINNET_4MB_MAX_XOR_STEPS ∧
    (aad.size = 0 → re.2.2.1 ≤ MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD) ∧
    (aad.size ≤ V2_MAX_GARBAGE_LEN → re.2.2.1 ≤ MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD) ∧
    rd.2.1 ≤ MAINNET_4MB_MAX_CHACHA20_BLOCKS ∧
    rd.2.2.2 ≤ MAINNET_4MB_MAX_XOR_STEPS ∧
    (aad.size = 0 → rd.2.2.1 ≤ MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD) ∧
    (aad.size ≤ V2_MAX_GARBAGE_LEN → rd.2.2.1 ≤ MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD) ∧
    MAINNET_4MB_MAX_PACKET_BYTES = 4000020 ∧
    MAINNET_4MB_MAX_CHACHA20_BLOCKS = 62507 ∧
    MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD = 250002 ∧
    MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD = 250258 ∧
    MAINNET_4MB_MAX_XOR_STEPS = 4000004 := by
  dsimp only
  have he := bip324EncryptWithCost_spec st contents aad ignore
  have hd := (bip324DecryptPacketWithCost_spec st encLen encPayload aad).2.2 hEncLen contents.size hPaySz
  have hmc : ceilDiv (contents.size + BIP324_HEADER_LEN) CHACHA20_BLOCK_BYTES ≤
      ceilDiv (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN) CHACHA20_BLOCK_BYTES :=
    ceilDiv_mono (by omega)
  have hmp : ceilDiv (contents.size + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES ≤
      ceilDiv (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES :=
    ceilDiv_mono (by omega)
  have h0aad : ceilDiv 0 POLY1305_BLOCK_BYTES = 0 := by decide
  have hLen24 : contents.size ≤ BIP324_MAX_PACKET_CONTENTS_LEN := by
    unfold MAX_PROTOCOL_MESSAGE_LENGTH BIP324_MAX_PACKET_CONTENTS_LEN at *; omega
  have hLenLt : contents.size < 16777216 := by
    unfold BIP324_MAX_PACKET_CONTENTS_LEN at hLen24; omega
  refine ⟨?_, hLen24, decodeLen3_encodeLen3 contents.size hLenLt, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · unfold MAINNET_4MB_MAX_PACKET_BYTES; omega
  · unfold MAINNET_4MB_MAX_CHACHA20_BLOCKS; omega
  · unfold MAINNET_4MB_MAX_XOR_STEPS; omega
  · intro ha0
    unfold MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD
    rw [he.2.2.2.1, ha0, h0aad]
    omega
  · intro haLe
    have hma : ceilDiv aad.size POLY1305_BLOCK_BYTES ≤ ceilDiv V2_MAX_GARBAGE_LEN POLY1305_BLOCK_BYTES :=
      ceilDiv_mono haLe
    unfold MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD
    rw [he.2.2.2.1]
    omega
  · unfold MAINNET_4MB_MAX_CHACHA20_BLOCKS; omega
  · unfold MAINNET_4MB_MAX_XOR_STEPS; omega
  · intro ha0
    unfold MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD
    rw [hd.2.1, ha0, h0aad]
    omega
  · intro haLe
    have hma : ceilDiv aad.size POLY1305_BLOCK_BYTES ≤ ceilDiv V2_MAX_GARBAGE_LEN POLY1305_BLOCK_BYTES :=
      ceilDiv_mono haLe
    unfold MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD
    rw [hd.2.1]
    omega

theorem bip324_handshake_init_1msg_bounds (ecdhSecret networkMagic aad : ByteArray)
    (initiator selfDecrypt : Bool)
    (hSec : ecdhSecret.size = CHACHA20_KEY_BYTES)
    (hMag : networkMagic.size = BIP324_NETWORK_MAGIC_LEN)
    (hAad : aad.size ≤ V2_MAX_GARBAGE_LEN) :
    let rInit := bip324InitWithCost ecdhSecret networkMagic initiator selfDecrypt
    let rPkt := bip324EncryptWithCost rInit.1 ByteArray.empty aad false
    rInit.2.1 = BIP324_INIT_HMAC_CALLS ∧
    rInit.2.2.1 = BIP324_INIT_SHA256_CALLS ∧
    rInit.2.2.2 = BIP324_INIT_SHA256_BLOCKS ∧
    bip324StateKeyBytes rInit.1 = BIP324_STATE_KEY_BYTES ∧
    rPkt.1.1.size = BIP324_EXPANSION ∧
    rPkt.2.1 = HANDSHAKE_1MSG_CHACHA20_BLOCKS ∧
    rPkt.2.2.1 ≤ HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS ∧
    (aad.size = 0 → rPkt.2.2.1 = HANDSHAKE_1MSG_EMPTY_AAD_POLY1305_BLOCKS) ∧
    rPkt.2.2.2 = HANDSHAKE_1MSG_XOR_STEPS ∧
    bip324StateKeyBytes rPkt.1.2 = BIP324_STATE_KEY_BYTES ∧
    BIP324_INIT_HMAC_CALLS = 7 ∧
    BIP324_INIT_SHA256_CALLS = 14 ∧
    BIP324_INIT_SHA256_BLOCKS = 28 ∧
    BIP324_STATE_KEY_BYTES = 192 ∧
    V2_HANDSHAKE_RECV_BUF_BYTES = 4111 ∧
    HANDSHAKE_1MSG_CHACHA20_BLOCKS = 3 ∧
    HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS = 258 ∧
    HANDSHAKE_1MSG_EMPTY_AAD_POLY1305_BLOCKS = 2 ∧
    HANDSHAKE_1MSG_XOR_STEPS = 4 := by
  dsimp only
  have hi := bip324InitWithCost_spec ecdhSecret networkMagic initiator selfDecrypt
  dsimp only at hi
  have hiCost := hi.2.2.2.2.2.2.2.2.2 hSec hMag
  have he := bip324EncryptWithCost_spec
    (bip324InitWithCost ecdhSecret networkMagic initiator selfDecrypt).1 ByteArray.empty aad false
  dsimp only at he
  have hKeyInv := he.2.2.2.2.2 hi.2.1 hi.2.2.2.1
  have hCb3 : (bip324EncryptWithCost
      (bip324InitWithCost ecdhSecret networkMagic initiator selfDecrypt).1 ByteArray.empty aad false).2.1 =
      HANDSHAKE_1MSG_CHACHA20_BLOCKS := by
    unfold bip324EncryptWithCost
    dsimp only
    let st0 := (bip324InitWithCost ecdhSecret networkMagic initiator selfDecrypt).1
    have hbp0 : st0.sendL.bytePos = 0 := rfl
    have hcc0 : st0.sendL.chunkCounter = 0 := rfl
    have hriL : st0.sendL.rekeyInterval = 224 := rfl
    have hpc0 : st0.sendP.packetCounter = 0 := rfl
    have hriP : st0.sendP.rekeyInterval = 224 := rfl
    have hLcb : (fsChaCha20CryptWithCost st0.sendL (encodeLen3 ByteArray.empty.size)).2.1 = 1 := by
      have h := (fsChaCha20CryptWithCost_spec st0.sendL (encodeLen3 ByteArray.empty.size)).2.2.2.1
      rw [h, hbp0, encodeLen3_size]
      decide
    have hLrb : (fsChaCha20CryptWithCost st0.sendL (encodeLen3 ByteArray.empty.size)).2.2.1 = 0 := by
      unfold fsChaCha20CryptWithCost fsChaCha20AdvanceWithCost
      simp [hcc0, hriL]
    have hPcb : (fsAeadEncryptWithCost st0.sendP ((ByteArray.empty.push 0) ++ ByteArray.empty) aad).2.1 = 2 := by
      have h := (fsAeadEncryptWithCost_spec st0.sendP ((ByteArray.empty.push 0) ++ ByteArray.empty) aad).2.2.2.1
      rw [h]
      have hsz : ((ByteArray.empty.push (0 : UInt8)) ++ ByteArray.empty).size = 1 := by
        simp [ByteArray.size_push]
      rw [hsz]
      decide
    have hPrb : (fsAeadEncryptWithCost st0.sendP ((ByteArray.empty.push 0) ++ ByteArray.empty) aad).2.2.1 = 0 := by
      unfold fsAeadEncryptWithCost fsAeadNextPacketWithCost
      simp [hpc0, hriP]
    change (fsChaCha20CryptWithCost st0.sendL (encodeLen3 ByteArray.empty.size)).2.1 +
      (fsChaCha20CryptWithCost st0.sendL (encodeLen3 ByteArray.empty.size)).2.2.1 +
      (fsAeadEncryptWithCost st0.sendP ((ByteArray.empty.push 0) ++ ByteArray.empty) aad).2.1 +
      (fsAeadEncryptWithCost st0.sendP ((ByteArray.empty.push 0) ++ ByteArray.empty) aad).2.2.1 =
      HANDSHAKE_1MSG_CHACHA20_BLOCKS
    rw [hLcb, hLrb, hPcb, hPrb]
    rfl
  have hma : ceilDiv aad.size POLY1305_BLOCK_BYTES ≤ ceilDiv V2_MAX_GARBAGE_LEN POLY1305_BLOCK_BYTES :=
    ceilDiv_mono hAad
  have h1p : ceilDiv (ByteArray.empty.size + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES = 1 := by decide
  have h0p : ceilDiv 0 POLY1305_BLOCK_BYTES = 0 := by decide
  refine ⟨hiCost.1, hiCost.2.1, hiCost.2.2, hi.2.2.2.2.2.2.2.2.1, ?_, hCb3, ?_, ?_, ?_, ?_,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  · rw [he.2.1]; simp
  · rw [he.2.2.2.1, h1p]
    unfold HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS
    omega
  · intro ha0
    rw [he.2.2.2.1, ha0, h0p, h1p]
    rfl
  · rw [he.2.2.2.2.1]
    unfold HANDSHAKE_1MSG_XOR_STEPS
    simp
  · rw [hKeyInv.2.2, hi.2.2.2.2.2.2.2.2.1]

theorem bip324_handshake_inputs_exists :
    ∃ x : ByteArray × ByteArray × ByteArray × Bool × Bool,
      x.1.size = CHACHA20_KEY_BYTES ∧
      x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧
      x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN := by
  refine ⟨(zeroBytes CHACHA20_KEY_BYTES, zeroBytes BIP324_NETWORK_MAGIC_LEN, ByteArray.empty, true, false), ?_, ?_, ?_⟩
  · exact zeroBytes_size CHACHA20_KEY_BYTES
  · exact zeroBytes_size BIP324_NETWORK_MAGIC_LEN
  · simp [ByteArray.size_empty]

theorem bip324_handshake_empty_aad_exists :
    ∃ x : ByteArray × ByteArray × ByteArray × Bool × Bool,
      x.1.size = CHACHA20_KEY_BYTES ∧
      x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧
      x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN ∧
      x.2.2.1.size = 0 := by
  refine ⟨(zeroBytes CHACHA20_KEY_BYTES, zeroBytes BIP324_NETWORK_MAGIC_LEN, ByteArray.empty, true, false), ?_, ?_, ?_, ?_⟩
  · exact zeroBytes_size CHACHA20_KEY_BYTES
  · exact zeroBytes_size BIP324_NETWORK_MAGIC_LEN
  · simp [ByteArray.size_empty]
  · simp [ByteArray.size_empty]

theorem handshake_1msg_max_poly1305_blocks_tight :
    ∃ x : ByteArray × ByteArray × ByteArray × Bool × Bool,
      (x.1.size = CHACHA20_KEY_BYTES ∧
       x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧
       x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) ∧
      (bip324EncryptWithCost (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).1
        ByteArray.empty x.2.2.1 false).2.2.1 = HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS := by
  let sec := zeroBytes CHACHA20_KEY_BYTES
  let mag := zeroBytes BIP324_NETWORK_MAGIC_LEN
  let aad := zeroBytes V2_MAX_GARBAGE_LEN
  refine ⟨(sec, mag, aad, true, false),
    ⟨zeroBytes_size CHACHA20_KEY_BYTES, zeroBytes_size BIP324_NETWORK_MAGIC_LEN,
      by rw [zeroBytes_size]; exact Nat.le_refl _⟩, ?_⟩
  have he := (bip324EncryptWithCost_spec (bip324InitWithCost sec mag true false).1
    ByteArray.empty aad false).2.2.2.1
  rw [he, zeroBytes_size]
  unfold HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS
  have h1p : ceilDiv (ByteArray.empty.size + BIP324_HEADER_LEN) POLY1305_BLOCK_BYTES = 1 := by decide
  rw [h1p]

private def mainnetWitnessState : Bip324State :=
  (bip324InitWithCost (zeroBytes CHACHA20_KEY_BYTES) (zeroBytes BIP324_NETWORK_MAGIC_LEN) true false).1

theorem mainnet_4mb_max_packet_bytes_tight :
    ∃ x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool,
      (x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
       x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
       x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN) ∧
      (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).1.1.size =
        MAINNET_4MB_MAX_PACKET_BYTES := by
  let contents := zeroBytes MAX_PROTOCOL_MESSAGE_LENGTH
  let encLen := zeroBytes BIP324_LENGTH_LEN
  let encPayload := zeroBytes (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN + POLY1305_TAG_LEN)
  refine ⟨(mainnetWitnessState, contents, ByteArray.empty, encLen, encPayload, false),
    ⟨by rw [zeroBytes_size]; exact Nat.le_refl _, zeroBytes_size _, by rw [zeroBytes_size, zeroBytes_size]⟩, ?_⟩
  have he := (bip324EncryptWithCost_spec mainnetWitnessState contents ByteArray.empty false).2.1
  rw [he, zeroBytes_size]
  rfl

theorem mainnet_4mb_max_poly1305_blocks_no_aad_tight :
    ∃ x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool,
      (x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
       x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
       x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN ∧
       x.2.2.1.size = 0) ∧
      (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.2.1 =
        MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD := by
  let contents := zeroBytes MAX_PROTOCOL_MESSAGE_LENGTH
  let encLen := zeroBytes BIP324_LENGTH_LEN
  let encPayload := zeroBytes (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN + POLY1305_TAG_LEN)
  refine ⟨(mainnetWitnessState, contents, ByteArray.empty, encLen, encPayload, false),
    ⟨by rw [zeroBytes_size]; exact Nat.le_refl _, zeroBytes_size _, by rw [zeroBytes_size, zeroBytes_size],
      by simp [ByteArray.size_empty]⟩, ?_⟩
  have he := (bip324EncryptWithCost_spec mainnetWitnessState contents ByteArray.empty false).2.2.2.1
  rw [he, zeroBytes_size]
  have h0 : ceilDiv ByteArray.empty.size POLY1305_BLOCK_BYTES = 0 := by decide
  rw [h0, Nat.zero_add]
  rfl

theorem mainnet_4mb_max_poly1305_blocks_max_garbage_aad_tight :
    ∃ x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool,
      (x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
       x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
       x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN ∧
       x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) ∧
      (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.2.1 =
        MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD := by
  let contents := zeroBytes MAX_PROTOCOL_MESSAGE_LENGTH
  let aad := zeroBytes V2_MAX_GARBAGE_LEN
  let encLen := zeroBytes BIP324_LENGTH_LEN
  let encPayload := zeroBytes (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN + POLY1305_TAG_LEN)
  refine ⟨(mainnetWitnessState, contents, aad, encLen, encPayload, false),
    ⟨by rw [zeroBytes_size]; exact Nat.le_refl _, zeroBytes_size _, by rw [zeroBytes_size, zeroBytes_size],
      by rw [zeroBytes_size]; exact Nat.le_refl _⟩, ?_⟩
  have he := (bip324EncryptWithCost_spec mainnetWitnessState contents aad false).2.2.2.1
  rw [he, zeroBytes_size, zeroBytes_size]
  rfl

theorem mainnet_4mb_max_xor_steps_tight :
    ∃ x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool,
      (x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
       x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
       x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN) ∧
      (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.2.2 =
        MAINNET_4MB_MAX_XOR_STEPS := by
  let contents := zeroBytes MAX_PROTOCOL_MESSAGE_LENGTH
  let encLen := zeroBytes BIP324_LENGTH_LEN
  let encPayload := zeroBytes (MAX_PROTOCOL_MESSAGE_LENGTH + BIP324_HEADER_LEN + POLY1305_TAG_LEN)
  refine ⟨(mainnetWitnessState, contents, ByteArray.empty, encLen, encPayload, false),
    ⟨by rw [zeroBytes_size]; exact Nat.le_refl _, zeroBytes_size _, by rw [zeroBytes_size, zeroBytes_size]⟩, ?_⟩
  have he := (bip324EncryptWithCost_spec mainnetWitnessState contents ByteArray.empty false).2.2.2.2.1
  rw [he, zeroBytes_size]
  rfl

theorem bip324_session_state_key_bytes_eq (x : ByteArray × ByteArray × Bool × Bool) :
    bip324StateKeyBytes (bip324InitWithCost x.1 x.2.1 x.2.2.1 x.2.2.2).1 = BIP324_STATE_KEY_BYTES :=
  (bip324InitWithCost_spec x.1 x.2.1 x.2.2.1 x.2.2.2).2.2.2.2.2.2.2.2.1

theorem bip324_handshake_init_hmac_calls_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).2.1 = BIP324_INIT_HMAC_CALLS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).1

theorem bip324_handshake_init_sha256_calls_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).2.2.1 = BIP324_INIT_SHA256_CALLS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).2.1

theorem bip324_handshake_init_sha256_blocks_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).2.2.2 = BIP324_INIT_SHA256_BLOCKS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).2.2.1

theorem bip324_handshake_recv_buf_bytes_eq :
    V2_HANDSHAKE_RECV_BUF_BYTES = 4111 :=
  (bip324_handshake_init_1msg_bounds
    (zeroBytes CHACHA20_KEY_BYTES) (zeroBytes BIP324_NETWORK_MAGIC_LEN) ByteArray.empty true false
    (zeroBytes_size _) (zeroBytes_size _) (by simp [ByteArray.size_empty])).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem handshake_1msg_packet_bytes_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324EncryptWithCost (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).1
      ByteArray.empty x.2.2.1 false).1.1.size = BIP324_EXPANSION :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).2.2.2.2.1

theorem handshake_1msg_chacha20_blocks_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324EncryptWithCost (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).1
      ByteArray.empty x.2.2.1 false).2.1 = HANDSHAKE_1MSG_CHACHA20_BLOCKS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).2.2.2.2.2.1

theorem handshake_1msg_max_poly1305_blocks_le
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324EncryptWithCost (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).1
      ByteArray.empty x.2.2.1 false).2.2.1 ≤ HANDSHAKE_1MSG_MAX_POLY1305_BLOCKS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).2.2.2.2.2.2.1

theorem handshake_1msg_empty_aad_poly1305_blocks_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧
         x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN ∧ x.2.2.1.size = 0) :
    (bip324EncryptWithCost (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).1
      ByteArray.empty x.2.2.1 false).2.2.1 = HANDSHAKE_1MSG_EMPTY_AAD_POLY1305_BLOCKS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2.1).2.2.2.2.2.2.2.1 h.2.2.2

theorem handshake_1msg_xor_steps_eq
    (x : ByteArray × ByteArray × ByteArray × Bool × Bool)
    (h : x.1.size = CHACHA20_KEY_BYTES ∧ x.2.1.size = BIP324_NETWORK_MAGIC_LEN ∧ x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324EncryptWithCost (bip324InitWithCost x.1 x.2.1 x.2.2.2.1 x.2.2.2.2).1
      ByteArray.empty x.2.2.1 false).2.2.2 = HANDSHAKE_1MSG_XOR_STEPS :=
  (bip324_handshake_init_1msg_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 h.1 h.2.1 h.2.2).2.2.2.2.2.2.2.2.1

theorem mainnet_4mb_max_packet_bytes_le
    (x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool)
    (h : x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
         x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
         x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN) :
    (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).1.1.size ≤ MAINNET_4MB_MAX_PACKET_BYTES :=
  (bip324_mainnet_4mb_packet_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.1 h.2.1 h.2.2).1

theorem mainnet_4mb_max_chacha20_blocks_le
    (x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool)
    (h : x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
         x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
         x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN) :
    (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.1 ≤ MAINNET_4MB_MAX_CHACHA20_BLOCKS :=
  (bip324_mainnet_4mb_packet_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.1 h.2.1 h.2.2).2.2.2.1

theorem mainnet_4mb_max_poly1305_blocks_no_aad_le
    (x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool)
    (h : x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
         x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
         x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN ∧
         x.2.2.1.size = 0) :
    (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.2.1 ≤ MAINNET_4MB_MAX_POLY1305_BLOCKS_NO_AAD :=
  (bip324_mainnet_4mb_packet_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.1 h.2.1 h.2.2.1).2.2.2.2.2.1 h.2.2.2

theorem mainnet_4mb_max_poly1305_blocks_max_garbage_aad_le
    (x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool)
    (h : x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
         x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
         x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN ∧
         x.2.2.1.size ≤ V2_MAX_GARBAGE_LEN) :
    (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.2.1 ≤ MAINNET_4MB_MAX_POLY1305_BLOCKS_MAX_GARBAGE_AAD :=
  (bip324_mainnet_4mb_packet_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.1 h.2.1 h.2.2.1).2.2.2.2.2.2.1 h.2.2.2

theorem mainnet_4mb_max_xor_steps_le
    (x : Bip324State × ByteArray × ByteArray × ByteArray × ByteArray × Bool)
    (h : x.2.1.size ≤ MAX_PROTOCOL_MESSAGE_LENGTH ∧
         x.2.2.2.1.size = BIP324_LENGTH_LEN ∧
         x.2.2.2.2.1.size = x.2.1.size + BIP324_HEADER_LEN + POLY1305_TAG_LEN) :
    (bip324EncryptWithCost x.1 x.2.1 x.2.2.1 x.2.2.2.2.2).2.2.2 ≤ MAINNET_4MB_MAX_XOR_STEPS :=
  (bip324_mainnet_4mb_packet_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h.1 h.2.1 h.2.2).2.2.2.2.1

end V2Transport
