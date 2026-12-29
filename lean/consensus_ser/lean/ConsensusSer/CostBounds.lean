import ConsensusSer.Types
import ConsensusSer.CompactSize
import ConsensusSer.VarInt
import ConsensusSer.TxSer
import ConsensusSer.BlockSer

namespace ConsensusSer

/-! ### Worst-case serialization size and weight-derived resource bounds -/

/-- Every `UInt64` CompactSize encoding fits in at most 9 bytes. -/
theorem compactSize_max_9_bytes (n : UInt64) :
    (writeCompactSize n).length ≤ 9 :=
  compactSize_len_le_9 n

private theorem writeVarIntPrefix_length_le :
    ∀ k m : Nat, m < 128 ^ (k + 1) → (writeVarIntPrefix m).length ≤ k + 1
  | 0, m, hm => by
    unfold writeVarIntPrefix
    have hle : m ≤ 0x7f := by omega
    simp [hle]
  | k + 1, m, hm => by
    unfold writeVarIntPrefix
    by_cases hle : m ≤ 0x7f
    · simp [hle]
    · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
      have hlt : m / 128 - 1 < 128 ^ (k + 1) := by
        have hpow : 128 ^ (k + 2) = 128 ^ (k + 1) * 128 := Nat.pow_succ _ _
        omega
      have ih := writeVarIntPrefix_length_le k (m / 128 - 1) hlt
      omega

/-- Every `UInt64` Bitcoin Core VarInt encoding fits in at most 10 bytes (`ceil(64 / 7) = 10`). -/
theorem varIntDefault_max_10_bytes (n : UInt64) :
    (writeVarIntDefault n).length ≤ 10 := by
  unfold writeVarIntDefault writeVarIntNat
  by_cases hle : n.toNat ≤ 0x7f
  · simp [hle]
  · simp only [hle, ↓reduceIte, List.length_append, List.length_singleton]
    have hn : n.toNat < 2 ^ 64 := n.toNat_lt
    have hlt : n.toNat / 128 - 1 < 128 ^ 9 := by omega
    have hpre := writeVarIntPrefix_length_le 8 (n.toNat / 128 - 1) hlt
    omega

/-- Every well-formed `BlockHeader` serializes to exactly 80 bytes. -/
theorem blockHeader_exact_80_bytes (h : BlockHeader) (hwf : h.WellFormed) :
    (serializeBlockHeader h).length = 80 :=
  blockHeader_len_80 h hwf.1 hwf.2

/-- Any block within the 4,000,000 weight limit has base (non-witness) serialized size ≤ 1,000,000 bytes. -/
theorem block_base_size_bound_from_weight (b : Block)
    (h : getBlockWeight b ≤ 4000000) :
    (serializeBlock b false).length ≤ 1000000 := by
  have hge := block_weight_ge_4x_base b
  omega

/-- Any block within the 4,000,000 weight limit has witness-inclusive serialized size ≤ 4,000,000 bytes. -/
theorem block_witness_size_bound_from_weight (b : Block)
    (h : getBlockWeight b ≤ 4000000) :
    (serializeBlock b true).length ≤ 4000000 := by
  unfold getBlockWeight at h
  omega

/-- Any transaction within the 4,000,000 weight limit has base (non-witness) serialized size ≤ 1,000,000 bytes. -/
theorem tx_base_size_bound_from_weight (tx : Transaction)
    (h : getTransactionWeight tx ≤ 4000000) :
    (serializeTransaction tx false).length ≤ 1000000 := by
  have hge := tx_weight_ge_4x_base tx
  omega

/-- Any transaction within the 4,000,000 weight limit has witness-inclusive serialized size ≤ 4,000,000 bytes. -/
theorem tx_witness_size_bound_from_weight (tx : Transaction)
    (h : getTransactionWeight tx ≤ 4000000) :
    (serializeTransaction tx true).length ≤ 4000000 := by
  unfold getTransactionWeight at h
  omega

private theorem compactSize_len_ge_1 (n : Nat) : (Bytes.compactSize n).length ≥ 1 := by
  unfold Bytes.compactSize
  split
  · simp
  · split
    · simp [Bytes.le16bytes]
    · split
      · simp [Bytes.le32bytes]
      · simp [Bytes.le64bytes]

/-- Every transaction input with a 32-byte prevout hash serializes to at least 41 base bytes
    (`MIN_WEIGHT_PER_TXIN / WITNESS_SCALE_FACTOR = 36 + 1 + 4 = 41`). -/
theorem min_txIn_serialized_size_ge_41 (inp : TxIn) (hhash : inp.prevout.hash.length = 32) :
    (serializeTxIn inp).length ≥ 41 := by
  unfold serializeTxIn serializeOutPoint Bytes.serBytes
  simp only [List.length_append, hhash,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  have hcs := compactSize_len_ge_1 inp.scriptSig.length
  omega

/-- Every transaction output serializes to at least 9 base bytes
    (`MIN_WEIGHT_PER_TXOUT / WITNESS_SCALE_FACTOR = 8 + 1 = 9`). -/
theorem min_txOut_serialized_size_ge_9 (out : TxOut) :
    (serializeTxOut out).length ≥ 9 := by
  unfold serializeTxOut Bytes.serBytes
  simp only [List.length_append,
    show ∀ x : UInt64, (Bytes.le64bytes x).length = 8 from fun _ => rfl]
  have hcs := compactSize_len_ge_1 out.scriptPubKey.length
  omega

private theorem serializeList_length_ge_mul {α : Type} {f : α → List UInt8} {k : Nat}
    {P : α → Prop} (hmin : ∀ x, P x → (f x).length ≥ k) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → (serializeList f xs).length ≥ k * xs.length
  | [], _ => by simp [serializeList]
  | x :: xs, hxs => by
    simp only [serializeList, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    have hx := hmin x (hxs x (List.mem_cons_self ..))
    have hrest := serializeList_length_ge_mul hmin xs (fun y hy => hxs y (List.mem_cons_of_mem x hy))
    omega

/-- Soundness of Core's `MAX_INPUTS_PER_BLOCK` deserialization cap: any transaction with 32-byte
    prevout hashes fitting within `MAX_BLOCK_WEIGHT` has at most `MAX_INPUTS_PER_BLOCK` inputs. -/
theorem tx_inputs_le_max_from_weight (tx : Transaction)
    (hhashes : ∀ inp ∈ tx.vin, inp.prevout.hash.length = 32)
    (h : getTransactionWeight tx ≤ MAX_BLOCK_WEIGHT) :
    tx.vin.length ≤ MAX_INPUTS_PER_BLOCK := by
  have hbase : (serializeTransaction tx false).length ≤ 1000000 :=
    tx_base_size_bound_from_weight tx h
  have hvin : (serializeList serializeTxIn tx.vin).length ≥ 41 * tx.vin.length :=
    serializeList_length_ge_mul (P := fun inp => inp.prevout.hash.length = 32)
      min_txIn_serialized_size_ge_41 tx.vin hhashes
  have hser : (serializeTransaction tx false).length ≥ (serializeList serializeTxIn tx.vin).length := by
    unfold serializeTransaction
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil]
    omega
  unfold MAX_INPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXIN WITNESS_SCALE_FACTOR
  omega

/-- Soundness of Core's `MAX_OUTPUTS_PER_BLOCK` deserialization cap: any transaction fitting within
    `MAX_BLOCK_WEIGHT` has at most `MAX_OUTPUTS_PER_BLOCK` outputs. -/
theorem tx_outputs_le_max_from_weight (tx : Transaction)
    (h : getTransactionWeight tx ≤ MAX_BLOCK_WEIGHT) :
    tx.vout.length ≤ MAX_OUTPUTS_PER_BLOCK := by
  have hbase : (serializeTransaction tx false).length ≤ 1000000 :=
    tx_base_size_bound_from_weight tx h
  have hvout : (serializeList serializeTxOut tx.vout).length ≥ 9 * tx.vout.length :=
    serializeList_length_ge_mul (P := fun _ => True)
      (fun out _ => min_txOut_serialized_size_ge_9 out) tx.vout (fun _ _ => trivial)
  have hser : (serializeTransaction tx false).length ≥ (serializeList serializeTxOut tx.vout).length := by
    unfold serializeTransaction
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil]
    omega
  unfold MAX_OUTPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXOUT WITNESS_SCALE_FACTOR
  omega

theorem witness_scale_factor_eq : WITNESS_SCALE_FACTOR = 4 := rfl

theorem compactSize_max_9_bytes_tight :
    ∃ n : UInt64, (writeCompactSize n).length = 9 :=
  ⟨0x100000000, by decide⟩

private theorem writeVarIntPrefix_length_step (m : Nat) (h : ¬(m ≤ 0x7f)) :
    (writeVarIntPrefix m).length = (writeVarIntPrefix (m / 128 - 1)).length + 1 := by
  rw [writeVarIntPrefix]
  simp [h]

private theorem writeVarIntPrefix_length_base (m : Nat) (h : m ≤ 0x7f) :
    (writeVarIntPrefix m).length = 1 := by
  rw [writeVarIntPrefix]
  simp [h]

theorem varIntDefault_max_10_bytes_tight :
    ∃ n : UInt64, (writeVarIntDefault n).length = 10 := by
  refine ⟨0xffffffffffffffff, ?_⟩
  unfold writeVarIntDefault writeVarIntNat
  have h0 : ¬((0xffffffffffffffff : UInt64).toNat ≤ 0x7f) := by decide
  simp only [h0, ↓reduceIte, List.length_append, List.length_singleton]
  have hn : (0xffffffffffffffff : UInt64).toNat / 128 - 1 = 144115188075855870 := by decide
  rw [hn]
  rw [writeVarIntPrefix_length_step 144115188075855870 (by omega)]
  rw [writeVarIntPrefix_length_step 1125899906842622 (by omega)]
  rw [writeVarIntPrefix_length_step 8796093022206 (by omega)]
  rw [writeVarIntPrefix_length_step 68719476734 (by omega)]
  rw [writeVarIntPrefix_length_step 536870910 (by omega)]
  rw [writeVarIntPrefix_length_step 4194302 (by omega)]
  rw [writeVarIntPrefix_length_step 32766 (by omega)]
  rw [writeVarIntPrefix_length_step 254 (by omega)]
  rw [writeVarIntPrefix_length_base 0 (by omega)]

theorem blockHeader_wellFormed_exists :
    ∃ h : BlockHeader, h.WellFormed :=
  ⟨{ version := 0, prevBlock := List.replicate 32 0, merkleRoot := List.replicate 32 0,
     time := 0, bits := 0, nonce := 0 }, ⟨by simp, by simp⟩⟩

private def zeroHeader : BlockHeader :=
  { version := 0, prevBlock := List.replicate 32 0, merkleRoot := List.replicate 32 0,
    time := 0, bits := 0, nonce := 0 }

private def oneOutputBlock (script : List UInt8) : Block :=
  { header := zeroHeader
    vtx := [{ version := 0, vin := [], vout := [{ nValue := 0, scriptPubKey := script }], lockTime := 0 }] }

private theorem oneOutputBlock_base_length (script : List UInt8) :
    (serializeBlock (oneOutputBlock script) false).length =
      99 + (Bytes.compactSize script.length).length + script.length := by
  have hhdr : (serializeBlockHeader zeroHeader).length = 80 :=
    blockHeader_len_80 zeroHeader (by simp [zeroHeader]) (by simp [zeroHeader])
  have hcs1 : (Common.CompactSize.encode 1).length = 1 := by decide
  have hcs0 : (Common.CompactSize.encode 0).length = 1 := by decide
  unfold serializeBlock serializeTransaction serializeTxOut Bytes.serBytes
  simp only [oneOutputBlock, serializeList, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.length_append, List.length_nil, List.length_cons, Nat.zero_add, hhdr, hcs0, hcs1,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl,
    show ∀ x : UInt64, (Bytes.le64bytes x).length = 8 from fun _ => rfl]
  omega

private theorem oneOutputBlock_weight (script : List UInt8) :
    getBlockWeight (oneOutputBlock script) =
      4 * (serializeBlock (oneOutputBlock script) false).length :=
  block_weight_eq_4x_base_of_noWitness _ (by
    intro t ht
    rw [oneOutputBlock, List.mem_singleton] at ht
    subst ht
    rfl)

theorem block_base_size_bound_tight :
    ∃ b : Block, getBlockWeight b ≤ 4000000 ∧ (serializeBlock b false).length = 1000000 := by
  obtain ⟨script, hlen⟩ : ∃ script : List UInt8, script.length = 999896 :=
    ⟨List.replicate _ 0, List.length_replicate⟩
  have hcs : (Bytes.compactSize 999896).length = 5 := by decide
  have hbase := oneOutputBlock_base_length script
  rw [hlen, hcs] at hbase
  exact ⟨oneOutputBlock script, by rw [oneOutputBlock_weight, hbase]; decide, hbase⟩

end ConsensusSer
