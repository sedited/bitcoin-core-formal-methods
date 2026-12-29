import Bip324

open ChaCha20

namespace V2Transport

/-!
# BIP324 Multi-Packet Stream Roundtrip, Rekeying Invariants, and Zero Nonce Reuse

This module proves:
1. Multi-packet BIP324 stream encrypt/decrypt roundtrip across arbitrarily many
   `REKEY_INTERVAL = 224` boundaries (both per-packet streams and raw concatenated
   wire-framed byte streams), starting from `Bip324State.initFromEcdhSecret`
   (`bip324_init_symmetry`), in both directions and full-duplex.
2. `FSChaCha20Poly1305` (`FSAeadState`) and `FSChaCha20` (`FSChaCha20State`)
   exact counter/epoch evolution, `(rekey_epoch, packet_counter)` injectivity,
   strict zero `(key, nonce)` reuse, disjointness of packet nonces from the
   dedicated rekey nonce `0xFFFFFFFF`, non-overlapping `FSChaCha20` length
   keystream intervals (disjoint from the rekey keystream `[672, 704)`), and
   lockstep rekeying between length (`L`) and payload (`P`) ciphers.
3. Decoy (`IGNORE`) packet transparency: filtering decrypted outputs by `!ignore`
   recovers the exact sequence of genuine application payloads while advancing
   both sender and receiver rekeying states identically.
-/

/-! ## Section 1: ByteArray slicing helpers -/

theorem byteArray_extract_append_sub (a b : ByteArray) (lo hi : Nat) (hhi : hi ≤ a.size) :
    (a ++ b).extract lo hi = a.extract lo hi := by
  refine byteArray_ext (by simp [ByteArray.size_extract, ByteArray.size_append]; omega) (fun i hi' => ?_)
  have hlt : lo + i < a.size := by
    simp [ByteArray.size_extract, ByteArray.size_append] at hi'
    omega
  rw [ByteArray.getElem_extract, ByteArray.getElem_extract]
  exact ByteArray.getElem_append_left hlt

theorem byteArray_extract_append_tail (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  rw [ByteArray.size_append]
  exact byteArray_extract_append_right a b

/-! ## Section 2: Iterated state transitions for `FSAeadState` and `FSChaCha20State` -/

/-- Advance `FSAeadState` by `n` packet steps (including rekeys every `rekeyInterval`). -/
def fsAeadStepN (st : FSAeadState) : Nat → FSAeadState
  | 0 => st
  | n + 1 => (fsAeadStepN st n).nextPacket

/-- Advance `FSChaCha20State` by `n` chunks of `chunkLen` bytes each. -/
def fsChaCha20StepN (st : FSChaCha20State) (chunkLen : Nat) : Nat → FSChaCha20State
  | 0 => st
  | n + 1 => (fsChaCha20StepN st chunkLen n).advance chunkLen

theorem fsAeadStepN_succ_left (st : FSAeadState) (n : Nat) :
    fsAeadStepN st.nextPacket n = fsAeadStepN st (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsAeadStepN, ih]

theorem fsAeadStepN_add (st : FSAeadState) (m n : Nat) :
    fsAeadStepN (fsAeadStepN st m) n = fsAeadStepN st (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fsAeadStepN (fsAeadStepN st m) n).nextPacket = (fsAeadStepN st (m + n)).nextPacket
    rw [ih]

theorem fsChaCha20StepN_succ_left (st : FSChaCha20State) (chunkLen n : Nat) :
    fsChaCha20StepN (st.advance chunkLen) chunkLen n = fsChaCha20StepN st chunkLen (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsChaCha20StepN, ih]

theorem fsChaCha20StepN_add (st : FSChaCha20State) (chunkLen m n : Nat) :
    fsChaCha20StepN (fsChaCha20StepN st chunkLen m) chunkLen n =
      fsChaCha20StepN st chunkLen (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fsChaCha20StepN (fsChaCha20StepN st chunkLen m) chunkLen n).advance chunkLen =
      (fsChaCha20StepN st chunkLen (m + n)).advance chunkLen
    rw [ih]

/-! ## Section 3: Rekey Epoch, Packet Counter, and Zero Nonce Reuse -/

/-- The rekey epoch index of packet `i` under BIP324 (`REKEY_INTERVAL = 224`). -/
def rekeyEpoch (i : Nat) : Nat :=
  i / bip324RekeyInterval

/-- The within-epoch packet counter of packet `i` under BIP324 (`REKEY_INTERVAL = 224`). -/
def packetCounterInEpoch (i : Nat) : Nat :=
  i % bip324RekeyInterval

/-- The 96-bit ChaCha20 nonce `(nonceFirst, nonceSecond)` used by `FSAeadState` on packet `i`. -/
def fsAeadPacketNonce (key : ByteArray) (i : Nat) : UInt32 × UInt64 :=
  let st := fsAeadStepN (FSAeadState.init key bip324RekeyInterval) i
  (st.packetCounter, st.rekeyCounter)

/-- The dedicated 96-bit ChaCha20 rekey nonce `(0xFFFFFFFF, rekeyCounter)` used at rekey boundaries. -/
def fsAeadRekeyNonce (rekeyCounter : UInt64) : UInt32 × UInt64 :=
  (0xFFFFFFFF, rekeyCounter)

theorem rekeyEpoch_eq (i : Nat) :
    rekeyEpoch i = i / 224 := rfl

theorem packetCounterInEpoch_lt (i : Nat) :
    packetCounterInEpoch i < bip324RekeyInterval :=
  Nat.mod_lt i (by decide : 0 < bip324RekeyInterval)

/-- For any two distinct packet indices `i ≠ j`, the pair
    `(rekeyEpoch i, packetCounterInEpoch i)` is strictly distinct from
    `(rekeyEpoch j, packetCounterInEpoch j)`. -/
theorem fs_nonce_epoch_injective (i j : Nat) (hne : i ≠ j) :
    (rekeyEpoch i, packetCounterInEpoch i) ≠ (rekeyEpoch j, packetCounterInEpoch j) := by
  intro heq
  have hdiv : i / bip324RekeyInterval = j / bip324RekeyInterval := congrArg Prod.fst heq
  have hmod : i % bip324RekeyInterval = j % bip324RekeyInterval := congrArg Prod.snd heq
  have hij : i = j := by
    rw [← Nat.div_add_mod i bip324RekeyInterval, ← Nat.div_add_mod j bip324RekeyInterval,
        hdiv, hmod]
  exact hne hij

theorem fs_nonce_epoch_lt_injective (i j : Nat) (hlt : i < j) :
    (rekeyEpoch i, packetCounterInEpoch i) ≠ (rekeyEpoch j, packetCounterInEpoch j) :=
  fs_nonce_epoch_injective i j (Nat.ne_of_lt hlt)

/-- Exact counter and epoch invariant of `FSAeadState` after `n` packets from
    `FSAeadState.init key bip324RekeyInterval`. -/
theorem fsAeadStepN_bip324_invariant (key : ByteArray) (n : Nat) :
    let st := fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n
    st.rekeyInterval = bip324RekeyInterval ∧
    st.packetCounter.toNat = packetCounterInEpoch n ∧
    st.rekeyCounter.toNat = rekeyEpoch n % UInt64.size := by
  induction n with
  | zero =>
    simp [fsAeadStepN, FSAeadState.init, packetCounterInEpoch, rekeyEpoch, bip324RekeyInterval]
  | succ n ih =>
    rcases ih with ⟨hInt, hPC, hRC⟩
    have hPC224 : (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n).packetCounter.toNat =
        n % 224 := hPC
    have hRC224 : (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n).rekeyCounter.toNat =
        (n / 224) % UInt64.size := hRC
    have hInt224 : (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n).rekeyInterval =
        224 := hInt
    dsimp only [fsAeadStepN]
    generalize hst : fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n = st at hInt224 hPC224 hRC224 ⊢
    change st.nextPacket.rekeyInterval = 224 ∧
      st.nextPacket.packetCounter.toNat = (n + 1) % 224 ∧
      st.nextPacket.rekeyCounter.toNat = ((n + 1) / 224) % UInt64.size
    unfold FSAeadState.nextPacket
    have hpcAdd : (st.packetCounter + 1).toNat = n % 224 + 1 := by
      rw [UInt32.toNat_add]
      have h1 : (1 : UInt32).toNat = 1 := rfl
      have hsz : UInt32.size = 4294967296 := rfl
      rw [h1, hPC224, Nat.mod_eq_of_lt (by omega)]
    by_cases hrekey : n % 224 + 1 = 224
    · have hcond : ((st.packetCounter + 1).toNat == st.rekeyInterval) = true := by
        rw [hpcAdd, hInt224, hrekey]; rfl
      simp only [hcond, ite_true]
      refine ⟨hInt224, ?_, ?_⟩
      · change 0 = (n + 1) % 224
        omega
      · rw [UInt64.toNat_add]
        have h1 : (1 : UInt64).toNat = 1 := rfl
        have hdiv : (n + 1) / 224 = n / 224 + 1 := by omega
        rw [h1, hRC224, hdiv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · have hcond : ((st.packetCounter + 1).toNat == st.rekeyInterval) = false := by
        rw [hpcAdd, hInt224]
        exact beq_false_of_ne hrekey
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hInt224, ?_, ?_⟩
      · rw [hpcAdd]; omega
      · rw [hRC224]
        have hdiv : (n + 1) / 224 = n / 224 := by omega
        rw [hdiv]

theorem fsAeadStepN_bip324_packetCounter_lt (key : ByteArray) (n : Nat) :
    (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n).packetCounter.toNat <
      bip324RekeyInterval := by
  rw [(fsAeadStepN_bip324_invariant key n).2.1]
  exact packetCounterInEpoch_lt n

theorem fsAeadStepN_bip324_rekeyCounter_exact (key : ByteArray) (n : Nat)
    (hbound : n < bip324RekeyInterval * UInt64.size) :
    (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n).rekeyCounter.toNat =
      rekeyEpoch n := by
  rw [(fsAeadStepN_bip324_invariant key n).2.2]
  apply Nat.mod_eq_of_lt
  unfold rekeyEpoch
  exact Nat.div_lt_of_lt_mul hbound

/-- Within any single rekey epoch, distinct packet indices always produce strictly
    distinct 32-bit packet counters (no upper bound on `i, j` required). -/
theorem fsAead_same_epoch_packetCounter_injective (key : ByteArray) (i j : Nat)
    (hepoch : rekeyEpoch i = rekeyEpoch j) (hne : i ≠ j) :
    (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) i).packetCounter ≠
      (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) j).packetCounter := by
  intro heq
  have hpc : packetCounterInEpoch i = packetCounterInEpoch j := by
    rw [← (fsAeadStepN_bip324_invariant key i).2.1, ← (fsAeadStepN_bip324_invariant key j).2.1]
    exact congrArg UInt32.toNat heq
  exact fs_nonce_epoch_injective i j hne (Prod.ext hepoch hpc)

/-- Full 96-bit ChaCha20 AEAD nonce injectivity across the entire `224 * 2^64`
    packet lifetime: distinct packets `i ≠ j` never reuse a `(packetCounter, rekeyCounter)`
    nonce pair. -/
theorem fsAead_nonce_injective (key : ByteArray) (i j : Nat)
    (hi : i < bip324RekeyInterval * UInt64.size)
    (hj : j < bip324RekeyInterval * UInt64.size)
    (hne : i ≠ j) :
    fsAeadPacketNonce key i ≠ fsAeadPacketNonce key j := by
  intro heq
  have hpc : packetCounterInEpoch i = packetCounterInEpoch j := by
    have h1 := congrArg (fun p => p.1.toNat) heq
    dsimp only [fsAeadPacketNonce] at h1
    rw [(fsAeadStepN_bip324_invariant key i).2.1, (fsAeadStepN_bip324_invariant key j).2.1] at h1
    exact h1
  have hrc : rekeyEpoch i = rekeyEpoch j := by
    have h2 := congrArg (fun p => p.2.toNat) heq
    dsimp only [fsAeadPacketNonce] at h2
    rw [fsAeadStepN_bip324_rekeyCounter_exact key i hi,
        fsAeadStepN_bip324_rekeyCounter_exact key j hj] at h2
    exact h2
  exact fs_nonce_epoch_injective i j hne (Prod.ext hrc hpc)

/-- Every packet AEAD nonce is strictly disjoint from every rekey nonce `0xFFFFFFFF`,
    because `packetCounter < 224 < 0xFFFFFFFF`. -/
theorem fsAead_packet_nonce_ne_rekey_nonce (key : ByteArray) (i : Nat) (rc : UInt64) :
    fsAeadPacketNonce key i ≠ fsAeadRekeyNonce rc := by
  intro heq
  have h1 := congrArg (fun p => p.1.toNat) heq
  dsimp only [fsAeadPacketNonce, fsAeadRekeyNonce] at h1
  have hlt := fsAeadStepN_bip324_packetCounter_lt key i
  have hff : (0xFFFFFFFF : UInt32).toNat = 4294967295 := rfl
  have h224 : bip324RekeyInterval = 224 := rfl
  omega

/-- Every 224th packet (`i % 224 = 223`) triggers a rekey using the dedicated rekey
    nonce `(0xFFFFFFFF, rekeyCounter)` and block counter `1`, producing a fresh
    32-byte key, resetting `packetCounter` to `0`, and incrementing `rekeyCounter`. -/
theorem fsAead_rekey_at_boundary (key : ByteArray) (i : Nat)
    (hboundary : packetCounterInEpoch i = 223) :
    let st := fsAeadStepN (FSAeadState.init key bip324RekeyInterval) i
    let st' := fsAeadStepN (FSAeadState.init key bip324RekeyInterval) (i + 1)
    st'.packetCounter = 0 ∧
    st'.rekeyCounter = st.rekeyCounter + 1 ∧
    st'.key = (chacha20Block st.key 0xFFFFFFFF st.rekeyCounter 1).extract 0 32 ∧
    st'.key.size = 32 := by
  have hinv := fsAeadStepN_bip324_invariant key i
  rcases hinv with ⟨hInt, hPC, _⟩
  dsimp only [fsAeadStepN]
  generalize hst : fsAeadStepN (FSAeadState.init key bip324RekeyInterval) i = st at hInt hPC ⊢
  have hpc223 : st.packetCounter.toNat = 223 := by rw [hPC, hboundary]
  have hpcAdd : (st.packetCounter + 1).toNat = bip324RekeyInterval := by
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hsz : UInt32.size = 4294967296 := rfl
    have h224 : bip324RekeyInterval = 224 := rfl
    omega
  have hcond : ((st.packetCounter + 1).toNat == st.rekeyInterval) = true := by
    rw [hpcAdd, hInt]; rfl
  change st.nextPacket.packetCounter = 0 ∧
    st.nextPacket.rekeyCounter = st.rekeyCounter + 1 ∧
    st.nextPacket.key = (chacha20Block st.key 0xFFFFFFFF st.rekeyCounter 1).extract 0 32 ∧
    st.nextPacket.key.size = 32
  unfold FSAeadState.nextPacket
  simp only [hcond, ite_true]
  refine ⟨trivial, trivial, trivial, ?_⟩
  rw [ByteArray.size_extract, chacha20Block_size]
  omega

/-- Between rekey boundaries (`i % 224 < 223`), stepping `FSAeadState` preserves the
    epoch key and `rekeyCounter` and increments `packetCounter` by `1`. -/
theorem fsAead_no_rekey_within_epoch (key : ByteArray) (i : Nat)
    (hinner : packetCounterInEpoch i < 223) :
    let st := fsAeadStepN (FSAeadState.init key bip324RekeyInterval) i
    let st' := fsAeadStepN (FSAeadState.init key bip324RekeyInterval) (i + 1)
    st'.key = st.key ∧
    st'.rekeyCounter = st.rekeyCounter ∧
    st'.packetCounter = st.packetCounter + 1 := by
  have hinv := fsAeadStepN_bip324_invariant key i
  rcases hinv with ⟨hInt, hPC, _⟩
  dsimp only [fsAeadStepN]
  generalize hst : fsAeadStepN (FSAeadState.init key bip324RekeyInterval) i = st at hInt hPC ⊢
  have hpcAdd : (st.packetCounter + 1).toNat = st.packetCounter.toNat + 1 := by
    rw [UInt32.toNat_add]
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hsz : UInt32.size = 4294967296 := rfl
    omega
  have hne : (st.packetCounter + 1).toNat ≠ st.rekeyInterval := by
    rw [hpcAdd, hInt, hPC]
    have h224 : bip324RekeyInterval = 224 := rfl
    omega
  have hcond : ((st.packetCounter + 1).toNat == st.rekeyInterval) = false :=
    beq_false_of_ne hne
  change st.nextPacket.key = st.key ∧
    st.nextPacket.rekeyCounter = st.rekeyCounter ∧
    st.nextPacket.packetCounter = st.packetCounter + 1
  unfold FSAeadState.nextPacket
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial⟩

/-- If the initial key is 32 bytes (as produced by HKDF-Expand32), the `FSAeadState`
    key remains 32 bytes after every packet and every rekey. -/
theorem fsAeadStepN_key_size (key : ByteArray) (hkey : key.size = 32) (n : Nat) :
    (fsAeadStepN (FSAeadState.init key bip324RekeyInterval) n).key.size = 32 := by
  induction n with
  | zero => exact hkey
  | succ n ih =>
    have hlt := packetCounterInEpoch_lt n
    have h224 : bip324RekeyInterval = 224 := rfl
    by_cases hb : packetCounterInEpoch n = 223
    · exact (fsAead_rekey_at_boundary key n hb).2.2.2
    · have hinner : packetCounterInEpoch n < 223 := by omega
      rw [(fsAead_no_rekey_within_epoch key n hinner).1]
      exact ih

/-- Exact counter, byte-position, and epoch invariant of `FSChaCha20State` (used
    for 3-byte encrypted packet lengths) after `n` chunks of `chunkLen` bytes. -/
theorem fsChaCha20StepN_bip324_invariant (key : ByteArray) (chunkLen n : Nat) :
    let st := fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) chunkLen n
    st.rekeyInterval = bip324RekeyInterval ∧
    st.chunkCounter = packetCounterInEpoch n ∧
    st.bytePos = chunkLen * packetCounterInEpoch n ∧
    st.rekeyCounter.toNat = rekeyEpoch n % UInt64.size := by
  induction n with
  | zero =>
    simp [fsChaCha20StepN, FSChaCha20State.init, packetCounterInEpoch, rekeyEpoch, bip324RekeyInterval]
  | succ n ih =>
    rcases ih with ⟨hInt, hCC, hPos, hRC⟩
    have hInt224 : (fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) chunkLen n).rekeyInterval =
        224 := hInt
    have hCC224 : (fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) chunkLen n).chunkCounter =
        n % 224 := hCC
    have hPos224 : (fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) chunkLen n).bytePos =
        chunkLen * (n % 224) := hPos
    have hRC224 : (fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) chunkLen n).rekeyCounter.toNat =
        (n / 224) % UInt64.size := hRC
    dsimp only [fsChaCha20StepN]
    generalize hst : fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) chunkLen n = st
      at hInt224 hCC224 hPos224 hRC224 ⊢
    change (st.advance chunkLen).rekeyInterval = 224 ∧
      (st.advance chunkLen).chunkCounter = (n + 1) % 224 ∧
      (st.advance chunkLen).bytePos = chunkLen * ((n + 1) % 224) ∧
      (st.advance chunkLen).rekeyCounter.toNat = ((n + 1) / 224) % UInt64.size
    unfold FSChaCha20State.advance
    by_cases hrekey : n % 224 + 1 = 224
    · have hcond : ((st.chunkCounter + 1) == st.rekeyInterval) = true := by
        rw [hCC224, hInt224, hrekey]; rfl
      simp only [hcond, ite_true]
      have hz : (n + 1) % 224 = 0 := by omega
      refine ⟨hInt224, hz.symm, by rw [hz, Nat.mul_zero], ?_⟩
      rw [UInt64.toNat_add]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hdiv : (n + 1) / 224 = n / 224 + 1 := by omega
      rw [h1, hRC224, hdiv, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    · have hcond : ((st.chunkCounter + 1) == st.rekeyInterval) = false := by
        rw [hCC224, hInt224]
        exact beq_false_of_ne hrekey
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hpcSucc : (n + 1) % 224 = n % 224 + 1 := by omega
      have hdiv : (n + 1) / 224 = n / 224 := by omega
      refine ⟨hInt224, by rw [hCC224, hpcSucc], ?_, by rw [hRC224, hdiv]⟩
      rw [hPos224, hpcSucc, Nat.mul_add, Nat.mul_one]

/-- In BIP324 length encryption (`chunkLen = 3`), distinct packets in the same epoch
    consume strictly disjoint 3-byte keystream slices `[bytePos, bytePos + 3)`, and
    every packet's slice lies strictly below the rekey keystream `[672, 704)`. -/
theorem fsChaCha20_len3_keystream_disjoint (key : ByteArray) (i j : Nat)
    (hepoch : rekeyEpoch i = rekeyEpoch j) (hlt : i < j) :
    let stI := fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) 3 i
    let stJ := fsChaCha20StepN (FSChaCha20State.init key bip324RekeyInterval) 3 j
    stI.bytePos + 3 ≤ stJ.bytePos ∧ stJ.bytePos + 3 ≤ 672 := by
  have hI := fsChaCha20StepN_bip324_invariant key 3 i
  have hJ := fsChaCha20StepN_bip324_invariant key 3 j
  dsimp only
  rw [hI.2.2.1, hJ.2.2.1]
  have hdiv : i / 224 = j / 224 := hepoch
  dsimp only [packetCounterInEpoch, bip324RekeyInterval]
  have hi := Nat.div_add_mod i 224
  have hj := Nat.div_add_mod j 224
  have hmodJ := Nat.mod_lt j (by decide : 0 < 224)
  omega

/-- Lockstep synchronization between the length cipher (`FSChaCha20State`) and payload
    AEAD (`FSAeadState`): after `n` packets, both are in the exact same rekey epoch
    and have the exact same within-epoch packet counter. -/
theorem fs_length_payload_rekey_lockstep (keyL keyP : ByteArray) (n : Nat) :
    let stL := fsChaCha20StepN (FSChaCha20State.init keyL bip324RekeyInterval) 3 n
    let stP := fsAeadStepN (FSAeadState.init keyP bip324RekeyInterval) n
    stL.rekeyCounter = stP.rekeyCounter ∧
    stL.chunkCounter = stP.packetCounter.toNat := by
  have hL := fsChaCha20StepN_bip324_invariant keyL 3 n
  have hP := fsAeadStepN_bip324_invariant keyP n
  refine ⟨?_, ?_⟩
  · have hnat :
      (fsChaCha20StepN (FSChaCha20State.init keyL bip324RekeyInterval) 3 n).rekeyCounter.toNat =
      (fsAeadStepN (FSAeadState.init keyP bip324RekeyInterval) n).rekeyCounter.toNat := by
      rw [hL.2.2.2, hP.2.2]
    rw [← @UInt64.ofNat_toNat
          (fsChaCha20StepN (FSChaCha20State.init keyL bip324RekeyInterval) 3 n).rekeyCounter,
        ← @UInt64.ofNat_toNat
          (fsAeadStepN (FSAeadState.init keyP bip324RekeyInterval) n).rekeyCounter,
        hnat]
  · rw [hL.2.1, hP.2.1]

/-! ## Section 4: BIP324 Multi-Packet Stream Encrypt / Decrypt & Roundtrip -/

/-- Exact ciphertext size of a single BIP324 packet: 3-byte encrypted length +
    1-byte header + `contents.size` + 16-byte Poly1305 tag = `contents.size + 20`. -/
theorem bip324_encrypt_size (st : Bip324State) (contents aad : ByteArray) (ignore : Bool) :
    (st.encrypt contents aad ignore).1.size = contents.size + 20 := by
  unfold Bip324State.encrypt
  dsimp only
  rw [ByteArray.size_append, fsChaCha20_crypt_size, encodeLen3_size]
  unfold FSAeadState.encrypt
  dsimp only
  rw [aeadEncrypt_size, ByteArray.size_append]
  simp only [ByteArray.size_push, ByteArray.size_empty]
  omega

/-- Post-encryption state depends only on stepping `sendL` by 3 bytes and `sendP` by
    one packet — completely independent of `contents`, `aad`, and `ignore`. -/
theorem bip324_encrypt_state (st : Bip324State) (contents aad : ByteArray) (ignore : Bool) :
    (st.encrypt contents aad ignore).2 =
      { st with sendL := st.sendL.advance 3, sendP := st.sendP.nextPacket } := by
  unfold Bip324State.encrypt FSChaCha20State.crypt FSAeadState.encrypt
  simp [encodeLen3_size]

/-- Decrypt a single framed BIP324 packet (`encLen ++ encPayload`) with associated `aad`,
    verifying both the Poly1305 tag and consistency of the decrypted 3-byte length header. -/
def Bip324State.decryptPacket (st : Bip324State) (pkt aad : ByteArray) :
    Option (ByteArray × Bool) × Bip324State :=
  if pkt.size < 3 then
    (none, st)
  else
    let (decLen, st1) := st.decryptLength (pkt.extract 0 3)
    let (decRes, st2) := st1.decrypt (pkt.extract 3 pkt.size) aad
    match decRes with
    | none => (none, st2)
    | some (ignore, contents) =>
      if decLen == contents.size then
        (some (contents, ignore), st2)
      else
        (none, st2)

theorem bip324_decryptPacket_state (st : Bip324State) (pkt aad : ByteArray) (hsz : 3 ≤ pkt.size) :
    (st.decryptPacket pkt aad).2 =
      { st with recvL := st.recvL.advance 3, recvP := st.recvP.nextPacket } := by
  unfold Bip324State.decryptPacket
  have hnotlt : ¬ pkt.size < 3 := by omega
  simp only [hnotlt, ite_false]
  have hExtSz : (pkt.extract 0 3).size = 3 := by
    rw [ByteArray.size_extract]; omega
  unfold Bip324State.decryptLength Bip324State.decrypt FSChaCha20State.crypt FSAeadState.decrypt
  dsimp only
  rw [hExtSz]
  cases aeadDecrypt st.recvP.key (pkt.extract 3 pkt.size) aad st.recvP.packetCounter st.recvP.rekeyCounter with
  | none => rfl
  | some plain =>
    dsimp only
    by_cases hlt : plain.size < 1
    · simp only [hlt, ite_true]
    · simp only [hlt, ite_false]
      split <;> rfl

theorem bip324_decryptPacket_roundtrip (stS stR : Bip324State) (contents aad : ByteArray)
    (ignore : Bool) (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hLen : contents.size < 16777216) :
    let (pkt, stS') := stS.encrypt contents aad ignore
    let (res, stR') := stR.decryptPacket pkt aad
    res = some (contents, ignore) ∧
    stS'.sendL = stR'.recvL ∧
    stS'.sendP = stR'.recvP := by
  have hrt := bip324_packet_roundtrip stS stR contents aad ignore hL hP hLen
  have hsz : ¬ (stS.encrypt contents aad ignore).1.size < 3 := by
    rw [bip324_encrypt_size]; omega
  dsimp only at hrt ⊢
  unfold Bip324State.decryptPacket
  simp only [hsz, ite_false]
  rw [hrt.2.1, hrt.1]
  simp only [beq_self_eq_true, ite_true]
  exact ⟨trivial, hrt.2.2.1, hrt.2.2.2⟩

/-- Encrypt a stream of `(contents, aad, ignore)` packets sequentially under `Bip324State`. -/
def encryptStream (st : Bip324State) :
    List (ByteArray × ByteArray × Bool) → List ByteArray × Bip324State
  | [] => ([], st)
  | (contents, aad, ignore) :: rest =>
    let (pkt, st1) := st.encrypt contents aad ignore
    let (pkts, st2) := encryptStream st1 rest
    (pkt :: pkts, st2)

/-- Decrypt a stream of `(pkt, aad)` packets sequentially under `Bip324State`. -/
def decryptStream (st : Bip324State) :
    List (ByteArray × ByteArray) → List (Option (ByteArray × Bool)) × Bip324State
  | [] => ([], st)
  | (pkt, aad) :: rest =>
    let (res, st1) := st.decryptPacket pkt aad
    let (ress, st2) := decryptStream st1 rest
    (res :: ress, st2)

theorem encryptStream_length (st : Bip324State) (packets : List (ByteArray × ByteArray × Bool)) :
    (encryptStream st packets).1.length = packets.length := by
  induction packets generalizing st with
  | nil => rfl
  | cons pkt rest ih =>
    rcases pkt with ⟨contents, aad, ignore⟩
    simp only [encryptStream, List.length_cons, ih]

/-- Encrypting `N` packets advances `sendL` by `fsChaCha20StepN · 3 N` and `sendP` by
    `fsAeadStepN · N`, leaving `recvL`, `recvP`, `sessionId`, and garbage terminators
    completely untouched. -/
theorem encryptStream_state (st : Bip324State) (packets : List (ByteArray × ByteArray × Bool)) :
    (encryptStream st packets).2 =
      { st with
        sendL := fsChaCha20StepN st.sendL 3 packets.length
        sendP := fsAeadStepN st.sendP packets.length } := by
  induction packets generalizing st with
  | nil => rfl
  | cons pkt rest ih =>
    rcases pkt with ⟨contents, aad, ignore⟩
    simp only [encryptStream, List.length_cons]
    rw [ih, bip324_encrypt_state]
    simp only [fsChaCha20StepN_succ_left, fsAeadStepN_succ_left]

/-- Decrypting `N` packets (each of size ≥ 3) advances `recvL` by `fsChaCha20StepN · 3 N`
    and `recvP` by `fsAeadStepN · N`, leaving `sendL`, `sendP`, `sessionId`, and garbage
    terminators completely untouched. -/
theorem decryptStream_state (st : Bip324State) (pkts : List (ByteArray × ByteArray))
    (hsz : ∀ p ∈ pkts, 3 ≤ p.1.size) :
    (decryptStream st pkts).2 =
      { st with
        recvL := fsChaCha20StepN st.recvL 3 pkts.length
        recvP := fsAeadStepN st.recvP pkts.length } := by
  induction pkts generalizing st with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨pkt, aad⟩
    have hp : 3 ≤ pkt.size := hsz (pkt, aad) (List.Mem.head rest)
    have hrest : ∀ q ∈ rest, 3 ≤ q.1.size := fun q hq => hsz q (List.Mem.tail _ hq)
    simp only [decryptStream, List.length_cons]
    rw [ih _ hrest, bip324_decryptPacket_state st pkt aad hp]
    simp only [fsChaCha20StepN_succ_left, fsAeadStepN_succ_left]

/-- Every packet produced by `encryptStream` has size ≥ 3 (in fact `contents.size + 20`). -/
theorem encryptStream_pkt_sizes (st : Bip324State) (packets : List (ByteArray × ByteArray × Bool)) :
    ∀ p ∈ (encryptStream st packets).1, 3 ≤ p.size := by
  induction packets generalizing st with
  | nil => intro p hp; cases hp
  | cons pkt rest ih =>
    rcases pkt with ⟨contents, aad, ignore⟩
    intro p hp
    simp only [encryptStream, List.mem_cons] at hp
    rcases hp with rfl | hmem
    · rw [bip324_encrypt_size]; omega
    · exact ih _ p hmem

/-- **Headline Theorem 1 (`bip324_stream_roundtrip`)**:
    Starting from any synchronized `(stS, stR)` (`stS.sendL = stR.recvL` and
    `stS.sendP = stR.recvP`), encrypting any stream of `N` packets (crossing
    `REKEY_INTERVAL = 224` arbitrarily many times, with arbitrary `ignore` decoys
    and arbitrary AADs) and decrypting them recovers the EXACT list of
    `(contents, ignore)` packets AND keeps the post-stream states synchronized
    (`stS'.sendL = stR'.recvL` and `stS'.sendP = stR'.recvP`), while preserving
    the reverse channel states untouched. -/
theorem bip324_stream_roundtrip (stS stR : Bip324State)
    (packets : List (ByteArray × ByteArray × Bool))
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hLens : ∀ p ∈ packets, p.1.size < 16777216) :
    let (pkts, stS') := encryptStream stS packets
    let (outs, stR') := decryptStream stR (pkts.zip (packets.map (fun p => p.2.1)))
    outs = packets.map (fun p => some (p.1, p.2.2)) ∧
    stS'.sendL = stR'.recvL ∧
    stS'.sendP = stR'.recvP ∧
    stS'.recvL = stS.recvL ∧
    stS'.recvP = stS.recvP ∧
    stR'.sendL = stR.sendL ∧
    stR'.sendP = stR.sendP := by
  induction packets generalizing stS stR with
  | nil =>
    simp [encryptStream, decryptStream, hL, hP]
  | cons pkt rest ih =>
    rcases pkt with ⟨contents, aad, ignore⟩
    have hLen : contents.size < 16777216 := hLens (contents, aad, ignore) (List.Mem.head rest)
    have hLensRest : ∀ p ∈ rest, p.1.size < 16777216 :=
      fun p hp => hLens p (List.Mem.tail _ hp)
    simp only [encryptStream, List.map_cons, List.zip_cons_cons, decryptStream]
    have hstep := bip324_decryptPacket_roundtrip stS stR contents aad ignore hL hP hLen
    dsimp only at hstep
    have hrec := ih (stS.encrypt contents aad ignore).2
      (stR.decryptPacket (stS.encrypt contents aad ignore).1 aad).2
      hstep.2.1 hstep.2.2 hLensRest
    dsimp only at hrec
    have hEncSt := bip324_encrypt_state stS contents aad ignore
    have hDecSt := bip324_decryptPacket_state stR (stS.encrypt contents aad ignore).1 aad
      (by rw [bip324_encrypt_size]; omega)
    refine ⟨by rw [hstep.1, hrec.1], hrec.2.1, hrec.2.2.1, ?_, ?_, ?_, ?_⟩
    · rw [hrec.2.2.2.1, hEncSt]
    · rw [hrec.2.2.2.2.1, hEncSt]
    · rw [hrec.2.2.2.2.2.1, hDecSt]
    · rw [hrec.2.2.2.2.2.2, hDecSt]

/-- Initiator-to-Responder stream roundtrip starting directly from
    `Bip324State.initFromEcdhSecret` via `bip324_init_symmetry`, preserving
    full-duplex symmetry and proving exact post-stream rekey epoch counts. -/
theorem bip324_stream_roundtrip_from_init (ecdhSecret networkMagic : ByteArray)
    (packets : List (ByteArray × ByteArray × Bool))
    (hLens : ∀ p ∈ packets, p.1.size < 16777216) :
    let stI := Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false
    let stR := Bip324State.initFromEcdhSecret ecdhSecret networkMagic false false
    let (pkts, stI') := encryptStream stI packets
    let (outs, stR') := decryptStream stR (pkts.zip (packets.map (fun p => p.2.1)))
    outs = packets.map (fun p => some (p.1, p.2.2)) ∧
    stI'.sendL = stR'.recvL ∧
    stI'.sendP = stR'.recvP ∧
    stI'.recvL = stR'.sendL ∧
    stI'.recvP = stR'.sendP ∧
    stI'.sendP.packetCounter.toNat = packets.length % bip324RekeyInterval ∧
    stI'.sendP.rekeyCounter.toNat = (packets.length / bip324RekeyInterval) % UInt64.size ∧
    stI'.sendL.rekeyCounter = stI'.sendP.rekeyCounter := by
  have hsym := bip324_init_symmetry ecdhSecret networkMagic
  dsimp only at hsym
  let stI := Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false
  let stR := Bip324State.initFromEcdhSecret ecdhSecret networkMagic false false
  have hrt := bip324_stream_roundtrip stI stR packets hsym.1 hsym.2.1 hLens
  dsimp only at hrt
  have hst := encryptStream_state stI packets
  have hinvP := fsAeadStepN_bip324_invariant
    ((HkdfState.init ecdhSecret ("bitcoin_v2_shared_secret".toUTF8 ++ networkMagic)).expand32
      "initiator_P".toUTF8) packets.length
  have hlock := fs_length_payload_rekey_lockstep
    ((HkdfState.init ecdhSecret ("bitcoin_v2_shared_secret".toUTF8 ++ networkMagic)).expand32
      "initiator_L".toUTF8)
    ((HkdfState.init ecdhSecret ("bitcoin_v2_shared_secret".toUTF8 ++ networkMagic)).expand32
      "initiator_P".toUTF8) packets.length
  refine ⟨hrt.1, hrt.2.1, hrt.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrt.2.2.2.1, hrt.2.2.2.2.2.1]; exact hsym.2.2.1
  · rw [hrt.2.2.2.2.1, hrt.2.2.2.2.2.2]; exact hsym.2.2.2.1
  · rw [hst]; exact hinvP.2.1
  · rw [hst]; exact hinvP.2.2
  · rw [hst]; exact hlock.1

/-- Multi-rekey crossing corollary: for any stream crossing at least `k` rekey intervals
    (`224 * k ≤ packets.length < 224 * 2^64`, e.g. `N > 224` with `k = 1`, `N > 448`
    with `k = 2`, etc.), stream roundtrip succeeds and both sender and receiver have
    performed `packets.length / 224 ≥ k` synchronized rekeys on both `L` and `P` ciphers. -/
theorem bip324_stream_roundtrip_multi_rekey (ecdhSecret networkMagic : ByteArray)
    (packets : List (ByteArray × ByteArray × Bool)) (k : Nat)
    (hLens : ∀ p ∈ packets, p.1.size < 16777216)
    (hMin : bip324RekeyInterval * k ≤ packets.length)
    (hBound : packets.length < bip324RekeyInterval * UInt64.size) :
    let stI := Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false
    let stR := Bip324State.initFromEcdhSecret ecdhSecret networkMagic false false
    let (pkts, stI') := encryptStream stI packets
    let (outs, stR') := decryptStream stR (pkts.zip (packets.map (fun p => p.2.1)))
    outs = packets.map (fun p => some (p.1, p.2.2)) ∧
    stI'.sendL = stR'.recvL ∧
    stI'.sendP = stR'.recvP ∧
    k ≤ stI'.sendP.rekeyCounter.toNat ∧
    k ≤ stR'.recvP.rekeyCounter.toNat ∧
    k ≤ stI'.sendL.rekeyCounter.toNat ∧
    k ≤ stR'.recvL.rekeyCounter.toNat := by
  have hrt := bip324_stream_roundtrip_from_init ecdhSecret networkMagic packets hLens
  dsimp only at hrt
  have hdivLt : packets.length / bip324RekeyInterval < UInt64.size :=
    Nat.div_lt_of_lt_mul hBound
  have hrcExact : (encryptStream (Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false)
      packets).2.sendP.rekeyCounter.toNat = packets.length / bip324RekeyInterval := by
    rw [hrt.2.2.2.2.2.2.1, Nat.mod_eq_of_lt hdivLt]
  have hkLe : k ≤ packets.length / bip324RekeyInterval :=
    (Nat.le_div_iff_mul_le (by decide : 0 < bip324RekeyInterval)).mpr (by rw [Nat.mul_comm]; exact hMin)
  have hkP : k ≤ (encryptStream (Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false)
      packets).2.sendP.rekeyCounter.toNat := by
    rw [hrcExact]; exact hkLe
  refine ⟨hrt.1, hrt.2.1, hrt.2.2.1, hkP, ?_, ?_, ?_⟩
  · rw [← hrt.2.2.1]; exact hkP
  · rw [hrt.2.2.2.2.2.2.2]; exact hkP
  · rw [← hrt.2.1, hrt.2.2.2.2.2.2.2]; exact hkP

/-- Full-duplex (bidirectional) stream roundtrip: initiator sends `pktsIR` while
    responder sends `pktsRI`; both sides decrypt each other's streams exactly and
    all four cipher states remain synchronized across arbitrary rekey intervals. -/
theorem bip324_bidirectional_stream_roundtrip (ecdhSecret networkMagic : ByteArray)
    (pktsIR pktsRI : List (ByteArray × ByteArray × Bool))
    (hLensIR : ∀ p ∈ pktsIR, p.1.size < 16777216)
    (hLensRI : ∀ p ∈ pktsRI, p.1.size < 16777216) :
    let stI0 := Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false
    let stR0 := Bip324State.initFromEcdhSecret ecdhSecret networkMagic false false
    let (wireIR, stI1) := encryptStream stI0 pktsIR
    let (wireRI, stR1) := encryptStream stR0 pktsRI
    let (outsR, stR2) := decryptStream stR1 (wireIR.zip (pktsIR.map (fun p => p.2.1)))
    let (outsI, stI2) := decryptStream stI1 (wireRI.zip (pktsRI.map (fun p => p.2.1)))
    outsR = pktsIR.map (fun p => some (p.1, p.2.2)) ∧
    outsI = pktsRI.map (fun p => some (p.1, p.2.2)) ∧
    stI2.sendL = stR2.recvL ∧
    stI2.sendP = stR2.recvP ∧
    stI2.recvL = stR2.sendL ∧
    stI2.recvP = stR2.sendP := by
  have hsym := bip324_init_symmetry ecdhSecret networkMagic
  dsimp only at hsym
  let stI0 := Bip324State.initFromEcdhSecret ecdhSecret networkMagic true false
  let stR0 := Bip324State.initFromEcdhSecret ecdhSecret networkMagic false false
  have hEncI := encryptStream_state stI0 pktsIR
  have hEncR := encryptStream_state stR0 pktsRI
  have hL_IR : stI0.sendL = (encryptStream stR0 pktsRI).2.recvL := by
    rw [hEncR]; exact hsym.1
  have hP_IR : stI0.sendP = (encryptStream stR0 pktsRI).2.recvP := by
    rw [hEncR]; exact hsym.2.1
  have hrtIR := bip324_stream_roundtrip stI0 (encryptStream stR0 pktsRI).2 pktsIR hL_IR hP_IR hLensIR
  dsimp only at hrtIR
  have hL_RI : stR0.sendL = (encryptStream stI0 pktsIR).2.recvL := by
    rw [hEncI]; exact hsym.2.2.1.symm
  have hP_RI : stR0.sendP = (encryptStream stI0 pktsIR).2.recvP := by
    rw [hEncI]; exact hsym.2.2.2.1.symm
  have hrtRI := bip324_stream_roundtrip stR0 (encryptStream stI0 pktsIR).2 pktsRI hL_RI hP_RI hLensRI
  dsimp only at hrtRI
  refine ⟨hrtIR.1, hrtRI.1, ?_, ?_, ?_, ?_⟩
  · rw [hrtRI.2.2.2.2.2.1]; exact hrtIR.2.1
  · rw [hrtRI.2.2.2.2.2.2]; exact hrtIR.2.2.1
  · rw [← hrtRI.2.1, hrtIR.2.2.2.2.2.1]
  · rw [← hrtRI.2.2.1, hrtIR.2.2.2.2.2.2]

/-! ## Section 5: Concatenated Wire-Framed Stream Roundtrip (No External Packet Delimiters) -/

/-- Concatenate a list of encrypted wire packets into a single contiguous byte stream. -/
def concatByteArrays : List ByteArray → ByteArray
  | [] => ByteArray.empty
  | b :: bs => b ++ concatByteArrays bs

/-- Encrypt a stream of packets into a single concatenated BIP324 wire byte stream. -/
def encryptWireStream (st : Bip324State) (packets : List (ByteArray × ByteArray × Bool)) :
    ByteArray × Bip324State :=
  let (pkts, st') := encryptStream st packets
  (concatByteArrays pkts, st')

/-- Decrypt a contiguous BIP324 wire byte stream using only the encrypted 3-byte
    length headers to delimit each packet. -/
def decryptWireStream (st : Bip324State) (wire : ByteArray) :
    List ByteArray → List (Option (ByteArray × Bool)) × ByteArray × Bip324State
  | [] => ([], wire, st)
  | aad :: restAads =>
    if wire.size < 3 then
      (none :: restAads.map (fun _ => none), wire, st)
    else
      let (decLen, st1) := st.decryptLength (wire.extract 0 3)
      let pktEnd := 3 + decLen + 17
      if wire.size < pktEnd then
        (none :: restAads.map (fun _ => none), wire, st1)
      else
        let (decRes, st2) := st1.decrypt (wire.extract 3 pktEnd) aad
        let res := match decRes with
          | some (ign, contents) => some (contents, ign)
          | none => none
        let (ress, rem, st3) := decryptWireStream st2 (wire.extract pktEnd wire.size) restAads
        (res :: ress, rem, st3)

theorem decryptWireStream_step (stS stR : Bip324State) (contents aad : ByteArray) (ignore : Bool)
    (tail : ByteArray) (restAads : List ByteArray)
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hLen : contents.size < 16777216) :
    let enc := stS.encrypt contents aad ignore
    let stR2 := ((stR.decryptLength (enc.1.extract 0 3)).2.decrypt (enc.1.extract 3 enc.1.size) aad).2
    let next := decryptWireStream stR2 tail restAads
    decryptWireStream stR (enc.1 ++ tail) (aad :: restAads) =
      (some (contents, ignore) :: next.1, next.2.1, next.2.2) := by
  let enc := stS.encrypt contents aad ignore
  let wire := enc.1 ++ tail
  have hEncSz : enc.1.size = contents.size + 20 := bip324_encrypt_size stS contents aad ignore
  have hWireGe3 : ¬ wire.size < 3 := by
    simp only [wire, ByteArray.size_append, hEncSz]; omega
  have hExt03 : wire.extract 0 3 = enc.1.extract 0 3 :=
    byteArray_extract_append_sub enc.1 tail 0 3 (by omega)
  have hrt := bip324_packet_roundtrip stS stR contents aad ignore hL hP hLen
  dsimp only at hrt
  have hDecLen : (stR.decryptLength (wire.extract 0 3)).1 = contents.size := by
    rw [hExt03]; exact hrt.1
  have hSt1 : (stR.decryptLength (wire.extract 0 3)).2 =
      (stR.decryptLength (enc.1.extract 0 3)).2 := by
    rw [hExt03]
  have hPktEnd : 3 + (stR.decryptLength (wire.extract 0 3)).1 + 17 = enc.1.size := by
    rw [hDecLen, hEncSz]; omega
  have hWireGeEnd : ¬ wire.size < 3 + (stR.decryptLength (wire.extract 0 3)).1 + 17 := by
    rw [hPktEnd]; simp only [wire, ByteArray.size_append]; omega
  have hExtPay : wire.extract 3 (3 + (stR.decryptLength (wire.extract 0 3)).1 + 17) =
      enc.1.extract 3 enc.1.size := by
    rw [hPktEnd]
    exact byteArray_extract_append_sub enc.1 tail 3 enc.1.size (Nat.le_refl _)
  have hExtTail : wire.extract (3 + (stR.decryptLength (wire.extract 0 3)).1 + 17) wire.size =
      tail := by
    rw [hPktEnd]
    exact byteArray_extract_append_tail enc.1 tail
  show decryptWireStream stR wire (aad :: restAads) = _
  rw [decryptWireStream]
  simp only [hWireGe3, hWireGeEnd, ite_false]
  rw [hSt1, hExtPay, hExtTail, hrt.2.1]

/-- Raw wire-stream framing roundtrip: concatenating all encrypted packets onto a
    single byte stream and framing solely via the decrypted 3-byte length prefixes
    recovers the exact packet list, consumes every wire byte (`rem = empty`), and
    keeps sender and receiver synchronized across arbitrary rekey intervals. -/
theorem bip324_wire_stream_roundtrip (stS stR : Bip324State)
    (packets : List (ByteArray × ByteArray × Bool))
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hLens : ∀ p ∈ packets, p.1.size < 16777216) :
    let (wire, stS') := encryptWireStream stS packets
    let (outs, rem, stR') := decryptWireStream stR wire (packets.map (fun p => p.2.1))
    outs = packets.map (fun p => some (p.1, p.2.2)) ∧
    rem = ByteArray.empty ∧
    stS'.sendL = stR'.recvL ∧
    stS'.sendP = stR'.recvP := by
  induction packets generalizing stS stR with
  | nil =>
    simp [encryptWireStream, encryptStream, concatByteArrays, decryptWireStream, hL, hP]
  | cons pkt rest ih =>
    rcases pkt with ⟨contents, aad, ignore⟩
    have hLen : contents.size < 16777216 := hLens (contents, aad, ignore) (List.Mem.head rest)
    have hLensRest : ∀ p ∈ rest, p.1.size < 16777216 :=
      fun p hp => hLens p (List.Mem.tail _ hp)
    have hrt := bip324_packet_roundtrip stS stR contents aad ignore hL hP hLen
    dsimp only at hrt
    have hstep := decryptWireStream_step stS stR contents aad ignore
      (concatByteArrays (encryptStream (stS.encrypt contents aad ignore).2 rest).1)
      (rest.map (fun p => p.2.1)) hL hP hLen
    dsimp only at hstep
    have hrec := ih (stS.encrypt contents aad ignore).2
      ((stR.decryptLength ((stS.encrypt contents aad ignore).1.extract 0 3)).2.decrypt
        ((stS.encrypt contents aad ignore).1.extract 3 (stS.encrypt contents aad ignore).1.size) aad).2
      hrt.2.2.1 hrt.2.2.2 hLensRest
    dsimp only [encryptWireStream, encryptStream, concatByteArrays] at hrec ⊢
    simp only [List.map_cons]
    rw [hstep]
    exact ⟨by rw [hrec.1], hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

/-! ## Section 6: Connecting `encryptStream` Packet Positions to Nonce Uniqueness -/

/-- The `Bip324State` immediately before encrypting packet index `i` of `packets`. -/
def encryptStreamStateAt (st : Bip324State) (packets : List (ByteArray × ByteArray × Bool))
    (i : Nat) : Bip324State :=
  (encryptStream st (packets.take i)).2

theorem encryptStreamStateAt_eq (st : Bip324State) (packets : List (ByteArray × ByteArray × Bool))
    (i : Nat) (hi : i ≤ packets.length) :
    encryptStreamStateAt st packets i =
      { st with
        sendL := fsChaCha20StepN st.sendL 3 i
        sendP := fsAeadStepN st.sendP i } := by
  unfold encryptStreamStateAt
  rw [encryptStream_state, List.length_take_of_le hi]

/-- Every two distinct packets `i < j < packets.length` in a BIP324 stream initialized
    from `initFromEcdhSecret` are encrypted under strictly distinct 96-bit AEAD nonces
    (up to `224 * 2^64` packets), and no packet ever uses the rekey nonce `0xFFFFFFFF`. -/
theorem bip324_stream_zero_nonce_reuse (ecdhSecret networkMagic : ByteArray) (initiator : Bool)
    (packets : List (ByteArray × ByteArray × Bool))
    (i j : Nat) (hij : i < j) (hj : j < packets.length)
    (hbound : packets.length ≤ bip324RekeyInterval * UInt64.size) :
    let st0 := Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator false
    let stI := encryptStreamStateAt st0 packets i
    let stJ := encryptStreamStateAt st0 packets j
    (stI.sendP.packetCounter, stI.sendP.rekeyCounter) ≠
      (stJ.sendP.packetCounter, stJ.sendP.rekeyCounter) ∧
    (stI.sendP.packetCounter, stI.sendP.rekeyCounter) ≠ fsAeadRekeyNonce stI.sendP.rekeyCounter ∧
    stI.sendP.packetCounter.toNat < bip324RekeyInterval ∧
    stI.sendP.rekeyCounter.toNat = rekeyEpoch i := by
  let st0 := Bip324State.initFromEcdhSecret ecdhSecret networkMagic initiator false
  have hiLe : i ≤ packets.length := by omega
  have hjLe : j ≤ packets.length := by omega
  have hiB : i < bip324RekeyInterval * UInt64.size := by omega
  have hjB : j < bip324RekeyInterval * UInt64.size := by omega
  have hstI := encryptStreamStateAt_eq st0 packets i hiLe
  have hstJ := encryptStreamStateAt_eq st0 packets j hjLe
  let hkdf := HkdfState.init ecdhSecret ("bitcoin_v2_shared_secret".toUTF8 ++ networkMagic)
  let keyP := if (initiator != false) then hkdf.expand32 "initiator_P".toUTF8
              else hkdf.expand32 "responder_P".toUTF8
  have hsendP : st0.sendP = FSAeadState.init keyP bip324RekeyInterval := rfl
  dsimp only
  rw [hstI, hstJ]
  dsimp only
  rw [hsendP]
  refine ⟨fsAead_nonce_injective keyP i j hiB hjB (Nat.ne_of_lt hij),
    fsAead_packet_nonce_ne_rekey_nonce keyP i _,
    fsAeadStepN_bip324_packetCounter_lt keyP i,
    fsAeadStepN_bip324_rekeyCounter_exact keyP i hiB⟩

/-! ## Section 7: Decoy (`IGNORE`) Packet Transparency -/

/-- Filter an input stream `(contents, aad, ignore)` down to genuine (`ignore = false`)
    application payloads. -/
def genuinePayloads (packets : List (ByteArray × ByteArray × Bool)) : List ByteArray :=
  packets.filterMap fun (contents, _aad, ignore) =>
    if !ignore then some contents else none

/-- Filter a decrypted output stream down to genuine (`ignore = false`) application payloads. -/
def filterGenuineDecrypted (outputs : List (Option (ByteArray × Bool))) : List ByteArray :=
  outputs.filterMap fun
    | some (contents, ignore) => if !ignore then some contents else none
    | none => none

theorem filterGenuineDecrypted_map_some (packets : List (ByteArray × ByteArray × Bool)) :
    filterGenuineDecrypted (packets.map (fun p => some (p.1, p.2.2))) =
      genuinePayloads packets := by
  simp only [filterGenuineDecrypted, genuinePayloads, List.filterMap_map]
  rfl

/-- **Headline Theorem 3 (`bip324_decoy_filter_transparency`)**:
    Filtering decrypted stream outputs by `!ignore` recovers the exact sequence of
    genuine application payloads while advancing both sender and receiver rekeying
    states identically (including every decoy packet in the rekey cadence). -/
theorem bip324_decoy_filter_transparency (stS stR : Bip324State)
    (packets : List (ByteArray × ByteArray × Bool))
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hLens : ∀ p ∈ packets, p.1.size < 16777216) :
    let (pkts, stS') := encryptStream stS packets
    let (outs, stR') := decryptStream stR (pkts.zip (packets.map (fun p => p.2.1)))
    filterGenuineDecrypted outs = genuinePayloads packets ∧
    stS'.sendL = stR'.recvL ∧
    stS'.sendP = stR'.recvP ∧
    stS'.sendL = fsChaCha20StepN stS.sendL 3 packets.length ∧
    stS'.sendP = fsAeadStepN stS.sendP packets.length ∧
    stR'.recvL = fsChaCha20StepN stR.recvL 3 packets.length ∧
    stR'.recvP = fsAeadStepN stR.recvP packets.length := by
  have hrt := bip324_stream_roundtrip stS stR packets hL hP hLens
  have hEnc := encryptStream_state stS packets
  dsimp only at hrt ⊢
  refine ⟨?_, hrt.2.1, hrt.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [hrt.1, filterGenuineDecrypted_map_some]
  · rw [hEnc]
  · rw [hEnc]
  · rw [← hrt.2.1, hEnc, hL]
  · rw [← hrt.2.2.1, hEnc, hP]

/-- A decoy (`ignore = true`) packet advances sender cipher/rekey state identically to
    any genuine (`ignore = false`) packet regardless of payload or AAD. -/
theorem bip324_decoy_advances_state_identically (st : Bip324State)
    (decoyContents decoyAad realContents realAad : ByteArray) :
    (st.encrypt decoyContents decoyAad true).2 =
      (st.encrypt realContents realAad false).2 := by
  rw [bip324_encrypt_state, bip324_encrypt_state]

/-- Inserting a decoy (`ignore = true`) packet anywhere in a packet stream does not
    change the sequence of genuine application payloads recovered after decryption,
    while advancing both sender and receiver rekeying states by one additional packet
    in lockstep. -/
theorem bip324_decoy_insertion_transparency (stS stR : Bip324State)
    (pre suf : List (ByteArray × ByteArray × Bool))
    (decoyContents decoyAad : ByteArray)
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hDecoyLen : decoyContents.size < 16777216)
    (hPreLens : ∀ p ∈ pre, p.1.size < 16777216)
    (hSufLens : ∀ p ∈ suf, p.1.size < 16777216) :
    let augmented := pre ++ (decoyContents, decoyAad, true) :: suf
    let (pkts, stS') := encryptStream stS augmented
    let (outs, stR') := decryptStream stR (pkts.zip (augmented.map (fun p => p.2.1)))
    filterGenuineDecrypted outs = genuinePayloads (pre ++ suf) ∧
    stS'.sendL = stR'.recvL ∧
    stS'.sendP = stR'.recvP ∧
    stS'.sendP = fsAeadStepN stS.sendP (pre.length + suf.length + 1) ∧
    stR'.recvP = fsAeadStepN stR.recvP (pre.length + suf.length + 1) := by
  let augmented := pre ++ (decoyContents, decoyAad, true) :: suf
  have hAugLens : ∀ p ∈ augmented, p.1.size < 16777216 := by
    intro p hp
    simp only [augmented, List.mem_append, List.mem_cons] at hp
    rcases hp with hpre | rfl | hsuf
    · exact hPreLens p hpre
    · exact hDecoyLen
    · exact hSufLens p hsuf
  have htr := bip324_decoy_filter_transparency stS stR augmented hL hP hAugLens
  dsimp only at htr ⊢
  have hgen : genuinePayloads augmented = genuinePayloads (pre ++ suf) := by
    simp [augmented, genuinePayloads, List.filterMap_append]
  have hlen : augmented.length = pre.length + suf.length + 1 := by
    simp [augmented]; omega
  refine ⟨by rw [htr.1, hgen], htr.2.1, htr.2.2.1, ?_, ?_⟩
  · rw [htr.2.2.2.2.1, hlen]
  · rw [htr.2.2.2.2.2.2, hlen]

/-- A pure decoy stream (every packet has `ignore = true`) produces no genuine
    application payloads after decryption, while still advancing both sender and
    receiver across arbitrary rekey intervals in lockstep. -/
theorem bip324_pure_decoy_stream_empty_genuine (stS stR : Bip324State)
    (decoys : List (ByteArray × ByteArray))
    (hL : stS.sendL = stR.recvL) (hP : stS.sendP = stR.recvP)
    (hLens : ∀ p ∈ decoys, p.1.size < 16777216) :
    let packets := decoys.map (fun p => (p.1, p.2, true))
    let (pkts, stS') := encryptStream stS packets
    let (outs, stR') := decryptStream stR (pkts.zip (packets.map (fun p => p.2.1)))
    filterGenuineDecrypted outs = [] ∧
    stS'.sendL = stR'.recvL ∧
    stS'.sendP = stR'.recvP ∧
    stS'.sendP = fsAeadStepN stS.sendP decoys.length := by
  let packets := decoys.map (fun p => (p.1, p.2, true))
  have hPktLens : ∀ p ∈ packets, p.1.size < 16777216 := by
    intro p hp
    simp only [packets, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact hLens q hq
  have htr := bip324_decoy_filter_transparency stS stR packets hL hP hPktLens
  dsimp only at htr ⊢
  have hgen : genuinePayloads packets = [] := by
    induction decoys with
    | nil => rfl
    | cons d rest ih =>
      simp [packets, genuinePayloads] at ih ⊢
  refine ⟨by rw [htr.1, hgen], htr.2.1, htr.2.2.1, ?_⟩
  rw [htr.2.2.2.2.1]
  simp [packets]

end V2Transport
