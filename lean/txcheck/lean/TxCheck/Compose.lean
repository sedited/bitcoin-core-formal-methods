import ConsensusSer
import TxCheck.Core
import TxCheck.Proofs

namespace TxCheck

/-! ### Conversion helpers between `TxCheck` and wire-level `ConsensusSer` types -/

/-- Convert a `TxCheck.OutPoint` to a wire-level `ConsensusSer.OutPoint`. -/
def toSerOutPoint (op : OutPoint) : ConsensusSer.OutPoint :=
  { hash := op.hash.toList, n := op.n }

/-- Convert a wire-level `ConsensusSer.OutPoint` to a `TxCheck.OutPoint`. -/
def fromSerOutPoint (op : ConsensusSer.OutPoint) : OutPoint :=
  { hash := op.hash.toArray, n := op.n }

/-- Convert a `TxCheck.TxIn` to a wire-level `ConsensusSer.TxIn`. -/
def toSerTxIn (inp : TxIn) : ConsensusSer.TxIn :=
  { prevout := toSerOutPoint inp.prevout
    scriptSig := inp.scriptSig.data.toList
    nSequence := inp.sequence
    witness := inp.witness.map (fun w => w.data.toList) }

/-- Convert a wire-level `ConsensusSer.TxIn` to a `TxCheck.TxIn`. -/
def fromSerTxIn (inp : ConsensusSer.TxIn) : TxIn :=
  { prevout := fromSerOutPoint inp.prevout
    scriptSig := ByteArray.mk inp.scriptSig.toArray
    sequence := inp.nSequence
    witness := inp.witness.map (fun w => ByteArray.mk w.toArray) }

/-- Convert a `TxCheck.TxOut` to a wire-level `ConsensusSer.TxOut`. -/
def toSerTxOut (out : TxOut) : ConsensusSer.TxOut :=
  { nValue := out.value
    scriptPubKey := out.scriptPubKey.data.toList }

/-- Convert a wire-level `ConsensusSer.TxOut` to a `TxCheck.TxOut`. -/
def fromSerTxOut (out : ConsensusSer.TxOut) : TxOut :=
  { value := out.nValue
    scriptPubKey := ByteArray.mk out.scriptPubKey.toArray }

/-- Convert a `TxCheck.Transaction` to a wire-level `ConsensusSer.Transaction`. -/
def toSerTx (tx : Transaction) : ConsensusSer.Transaction :=
  { version := tx.version
    vin := tx.vin.map toSerTxIn
    vout := tx.vout.map toSerTxOut
    lockTime := tx.lockTime }

/-- Convert a wire-level `ConsensusSer.Transaction` to a `TxCheck.Transaction`. -/
def fromSerTx (tx : ConsensusSer.Transaction) : Transaction :=
  { version := tx.version
    vin := tx.vin.map fromSerTxIn
    vout := tx.vout.map fromSerTxOut
    lockTime := tx.lockTime }

/-! ### Roundtrip lemmas for `toSer*` / `fromSer*` -/

private theorem byteArray_mk_data_toList_toArray (ba : ByteArray) :
    ByteArray.mk ba.data.toList.toArray = ba := by
  cases ba with
  | mk data =>
    simp

theorem fromSerOutPoint_toSerOutPoint (op : OutPoint) :
    fromSerOutPoint (toSerOutPoint op) = op := by
  cases op
  simp [fromSerOutPoint, toSerOutPoint]

theorem toSerOutPoint_fromSerOutPoint (op : ConsensusSer.OutPoint) :
    toSerOutPoint (fromSerOutPoint op) = op := by
  cases op
  simp [fromSerOutPoint, toSerOutPoint]

theorem fromSerTxIn_toSerTxIn (inp : TxIn) :
    fromSerTxIn (toSerTxIn inp) = inp := by
  cases inp with
  | mk prevout scriptSig sequence witness =>
    simp only [fromSerTxIn, toSerTxIn, fromSerOutPoint_toSerOutPoint,
      byteArray_mk_data_toList_toArray, List.map_map]
    congr 1
    induction witness with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, Function.comp_apply, byteArray_mk_data_toList_toArray, ih]

theorem toSerTxIn_fromSerTxIn (inp : ConsensusSer.TxIn) :
    toSerTxIn (fromSerTxIn inp) = inp := by
  cases inp with
  | mk prevout scriptSig nSequence witness =>
    simp only [fromSerTxIn, toSerTxIn, toSerOutPoint_fromSerOutPoint, List.toList_toArray,
      List.map_map]
    congr 1
    induction witness with
    | nil => rfl
    | cons w ws ih =>
      simp only [List.map_cons, Function.comp_apply, ih]

theorem fromSerTxOut_toSerTxOut (out : TxOut) :
    fromSerTxOut (toSerTxOut out) = out := by
  cases out with
  | mk value scriptPubKey =>
    simp [fromSerTxOut, toSerTxOut]

theorem toSerTxOut_fromSerTxOut (out : ConsensusSer.TxOut) :
    toSerTxOut (fromSerTxOut out) = out := by
  cases out with
  | mk nValue scriptPubKey =>
    simp [fromSerTxOut, toSerTxOut]

theorem fromSerTx_toSerTx (tx : Transaction) :
    fromSerTx (toSerTx tx) = tx := by
  cases tx with
  | mk version vin vout lockTime =>
    simp only [fromSerTx, toSerTx, List.map_map]
    congr 1
    · induction vin with
      | nil => rfl
      | cons inp rest ih =>
        simp only [List.map_cons, Function.comp_apply, fromSerTxIn_toSerTxIn, ih]
    · induction vout with
      | nil => rfl
      | cons out rest ih =>
        simp only [List.map_cons, Function.comp_apply, fromSerTxOut_toSerTxOut, ih]

theorem toSerTx_fromSerTx (tx : ConsensusSer.Transaction) :
    toSerTx (fromSerTx tx) = tx := by
  cases tx with
  | mk version vin vout lockTime =>
    simp only [fromSerTx, toSerTx, List.map_map]
    congr 1
    · induction vin with
      | nil => rfl
      | cons inp rest ih =>
        simp only [List.map_cons, Function.comp_apply, toSerTxIn_fromSerTxIn, ih]
    · induction vout with
      | nil => rfl
      | cons out rest ih =>
        simp only [List.map_cons, Function.comp_apply, toSerTxOut_fromSerTxOut, ih]

/-! ### Wire-size equivalence between `TxCheck` and `ConsensusSer` -/

/-- `TxCheck.txInSerializeSize` equals the exact serialized wire byte length of
    `ConsensusSer.serializeTxIn (toSerTxIn inp)` whenever the prevout hash is 32 bytes. -/
theorem txInSerializeSize_eq_consensusSer (inp : TxIn)
    (hhash : inp.prevout.hash.size = 32) :
    txInSerializeSize inp = (ConsensusSer.serializeTxIn (toSerTxIn inp)).length := by
  have hsig : inp.scriptSig.data.size = inp.scriptSig.size := rfl
  unfold txInSerializeSize ConsensusSer.serializeTxIn ConsensusSer.serializeOutPoint
    toSerTxIn toSerOutPoint Common.CompactSize.encodedLen
  simp only [List.length_append, Bytes.serBytes_length, Array.length_toList, hsig, hhash,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  omega

/-- `TxCheck.txOutSerializeSize` equals the exact serialized wire byte length of
    `ConsensusSer.serializeTxOut (toSerTxOut out)`. -/
theorem txOutSerializeSize_eq_consensusSer (out : TxOut) :
    txOutSerializeSize out = (ConsensusSer.serializeTxOut (toSerTxOut out)).length := by
  have hspk : out.scriptPubKey.data.size = out.scriptPubKey.size := rfl
  unfold txOutSerializeSize ConsensusSer.serializeTxOut toSerTxOut Common.CompactSize.encodedLen
  simp only [List.length_append, Bytes.serBytes_length, Array.length_toList, hspk,
    show ∀ x : UInt64, (Bytes.le64bytes x).length = 8 from fun _ => rfl]
  omega

private theorem sumVinSize_eq_serializeList (vin : List TxIn)
    (hhashes : ∀ inp ∈ vin, inp.prevout.hash.size = 32) :
    sumVinSize vin =
      (ConsensusSer.serializeList ConsensusSer.serializeTxIn (vin.map toSerTxIn)).length := by
  induction vin with
  | nil => simp [sumVinSize, ConsensusSer.serializeList]
  | cons inp rest ih =>
    simp only [sumVinSize, List.map_cons, ConsensusSer.serializeList, List.length_append]
    rw [txInSerializeSize_eq_consensusSer inp (hhashes inp (List.mem_cons_self ..))]
    rw [ih (fun x hx => hhashes x (List.mem_cons_of_mem inp hx))]

private theorem sumVoutSize_eq_serializeList (vout : List TxOut) :
    sumVoutSize vout =
      (ConsensusSer.serializeList ConsensusSer.serializeTxOut (vout.map toSerTxOut)).length := by
  induction vout with
  | nil => simp [sumVoutSize, ConsensusSer.serializeList]
  | cons out rest ih =>
    simp only [sumVoutSize, List.map_cons, ConsensusSer.serializeList, List.length_append]
    rw [txOutSerializeSize_eq_consensusSer out, ih]

/-- `TxCheck.baseSerializeSize` equals the exact wire byte length of legacy
    (non-witness) serialization `ConsensusSer.serializeTransaction (toSerTx tx) false`. -/
theorem baseSerializeSize_eq_serializeTx_noWitness (tx : Transaction)
    (hhashes : ∀ inp ∈ tx.vin, inp.prevout.hash.size = 32) :
    baseSerializeSize tx = (ConsensusSer.serializeTransaction (toSerTx tx) false).length := by
  unfold baseSerializeSize ConsensusSer.serializeTransaction toSerTx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.length_append, List.length_nil, List.length_map, Common.CompactSize.encode_length_eq,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  rw [sumVinSize_eq_serializeList tx.vin hhashes, sumVoutSize_eq_serializeList tx.vout]

/-- Symmetric version on a `ConsensusSer.Transaction` lifted via `fromSerTx`. -/
theorem baseSerializeSize_fromSerTx_eq (serTx : ConsensusSer.Transaction)
    (hhashes : ∀ inp ∈ serTx.vin, inp.prevout.hash.length = 32) :
    baseSerializeSize (fromSerTx serTx) =
      (ConsensusSer.serializeTransaction serTx false).length := by
  have h32 : ∀ inp ∈ (fromSerTx serTx).vin, inp.prevout.hash.size = 32 := by
    intro inp hmem
    unfold fromSerTx at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨sinp, hsmem, rfl⟩
    simpa [fromSerTxIn, fromSerOutPoint] using hhashes sinp hsmem
  have heq := baseSerializeSize_eq_serializeTx_noWitness (fromSerTx serTx) h32
  rw [toSerTx_fromSerTx] at heq
  exact heq

/-! ### Wire-level transaction weight and `CheckTransaction` oversize bound -/

/-- Wire-level `ConsensusSer.getTransactionWeight` is always at least
    `TxCheck.baseSerializeSize tx * TxCheck.WITNESS_SCALE_FACTOR`. -/
theorem wire_txWeight_ge_scaled_baseSerializeSize (tx : Transaction)
    (hhashes : ∀ inp ∈ tx.vin, inp.prevout.hash.size = 32) :
    ConsensusSer.getTransactionWeight (toSerTx tx) ≥
      baseSerializeSize tx * WITNESS_SCALE_FACTOR := by
  rw [baseSerializeSize_eq_serializeTx_noWitness tx hhashes]
  have hge := ConsensusSer.tx_weight_ge_4x_base (toSerTx tx)
  unfold WITNESS_SCALE_FACTOR
  omega

/-- For witness-free transactions, wire-level `ConsensusSer.getTransactionWeight` equals
    exactly `TxCheck.baseSerializeSize tx * TxCheck.WITNESS_SCALE_FACTOR`. -/
theorem wire_txWeight_eq_scaled_baseSerializeSize_of_noWitness (tx : Transaction)
    (hhashes : ∀ inp ∈ tx.vin, inp.prevout.hash.size = 32)
    (hnowit : (toSerTx tx).hasWitness = false) :
    ConsensusSer.getTransactionWeight (toSerTx tx) =
      baseSerializeSize tx * WITNESS_SCALE_FACTOR := by
  rw [baseSerializeSize_eq_serializeTx_noWitness tx hhashes]
  have heq := ConsensusSer.tx_weight_eq_4x_base_of_noWitness (toSerTx tx) hnowit
  unfold WITNESS_SCALE_FACTOR
  omega

/-- **CheckTransaction Wire Weight Cap**: if `TxCheck.checkTransaction tx = .ok`, then
    the real wire-serialized legacy byte length satisfies
    `(ConsensusSer.serializeTransaction (toSerTx tx) false).length * WITNESS_SCALE_FACTOR ≤ MAX_BLOCK_WEIGHT`. -/
theorem checkTransaction_ok_wire_base_weight_bound (tx : Transaction)
    (hhashes : ∀ inp ∈ tx.vin, inp.prevout.hash.size = 32)
    (hok : checkTransaction tx = .ok) :
    (ConsensusSer.serializeTransaction (toSerTx tx) false).length * WITNESS_SCALE_FACTOR ≤
      MAX_BLOCK_WEIGHT := by
  have hsound := Proofs.checkTransaction_sound tx hok
  rw [← baseSerializeSize_eq_serializeTx_noWitness tx hhashes]
  exact hsound.2.2.1

/-! ### Wire deserialization framing lemmas and end-to-end raw-byte theorem -/

private theorem readBytes_length_eq {bs chunk rest : List UInt8} {n : Nat}
    (h : Common.CompactSize.readBytes bs n = some (chunk, rest)) :
    bs.length = n + rest.length ∧ chunk.length = n := by
  rcases ConsensusSer.readBytes_some h with ⟨hbs, hlen⟩
  exact ⟨by rw [hbs, List.length_append, hlen], hlen⟩

private theorem readUInt32LE_length_eq {bs rest : List UInt8} {x : UInt32}
    (h : ConsensusSer.readUInt32LE bs = some (x, rest)) :
    bs.length = 4 + rest.length := by
  have hbs := ConsensusSer.readUInt32LE_some h
  rw [hbs, List.length_append]
  rfl

private theorem readUInt64LE_length_eq {bs rest : List UInt8} {x : UInt64}
    (h : ConsensusSer.readUInt64LE bs = some (x, rest)) :
    bs.length = 8 + rest.length := by
  unfold ConsensusSer.readUInt64LE at h
  cases hb : Common.CompactSize.readBytes bs 8 with
  | none => simp [hb] at h
  | some p =>
    rcases p with ⟨chunk, rest'⟩
    simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact (readBytes_length_eq hb).1

private theorem readCompactSize_length_eq {bs rest : List UInt8} {rc : Bool} {n : UInt64}
    (h : Common.CompactSize.readCompactSize bs rc = some (n, rest)) :
    bs.length = Common.CompactSize.encodedLen n.toNat + rest.length := by
  unfold Common.CompactSize.readCompactSize at h
  cases h1 : Common.CompactSize.readBytes bs 1 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨c, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    have hlen1 := (readBytes_length_eq h1).1
    by_cases hc1 : c.headD 0 < 253
    · simp only [hc1, ↓reduceIte] at h
      split at h
      · cases h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlt : (c.headD 0).toUInt64.toNat < 253 := by
          rw [UInt8.lt_iff_toNat_lt] at hc1
          simpa [UInt8.toNat_toUInt64] using hc1
        unfold Common.CompactSize.encodedLen Bytes.compactSizeLen
        simp only [hlt, ↓reduceIte]
        omega
    · simp only [hc1, ↓reduceIte] at h
      by_cases hc2 : c.headD 0 = 253
      · simp only [hc2, ↓reduceIte] at h
        cases h2 : Common.CompactSize.readBytes bs1 2 with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨b, bs2⟩
          simp only [h2, Option.bind_some] at h
          have ⟨hlen2, hblen⟩ := readBytes_length_eq h2
          split at h
          · cases h
          · next hge =>
            split at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hgeNat : ¬ ((Bytes.le64 b).toNat < 253) :=
                fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
              have hleNat : (Bytes.le64 b).toNat ≤ 0xffff := by
                rw [Bytes.toNat_le64 b (by omega)]
                have hlt := Bytes.leNat_lt b
                rw [hblen] at hlt
                omega
              unfold Common.CompactSize.encodedLen Bytes.compactSizeLen
              simp only [hgeNat, hleNat, ↓reduceIte]
              omega
      · simp only [hc2, ↓reduceIte] at h
        by_cases hc3 : c.headD 0 = 254
        · simp only [hc3, ↓reduceIte] at h
          cases h3 : Common.CompactSize.readBytes bs1 4 with
          | none => simp [h3] at h
          | some p3 =>
            rcases p3 with ⟨b, bs2⟩
            simp only [h3, Option.bind_some] at h
            have ⟨hlen3, hblen⟩ := readBytes_length_eq h3
            split at h
            · cases h
            · next hge =>
              split at h
              · cases h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hgeNat : ¬ ((Bytes.le64 b).toNat < 0x10000) :=
                  fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
                have hnot1 : ¬ ((Bytes.le64 b).toNat < 253) := by omega
                have hnot2 : ¬ ((Bytes.le64 b).toNat ≤ 0xffff) := by omega
                have hleNat : (Bytes.le64 b).toNat ≤ 0xffffffff := by
                  rw [Bytes.toNat_le64 b (by omega)]
                  have hlt := Bytes.leNat_lt b
                  rw [hblen] at hlt
                  omega
                unfold Common.CompactSize.encodedLen Bytes.compactSizeLen
                simp only [hnot1, hnot2, hleNat, ↓reduceIte]
                omega
        · simp only [hc3, ↓reduceIte] at h
          cases h4 : Common.CompactSize.readBytes bs1 8 with
          | none => simp [h4] at h
          | some p4 =>
            rcases p4 with ⟨b, bs2⟩
            simp only [h4, Option.bind_some] at h
            have ⟨hlen4, _⟩ := readBytes_length_eq h4
            split at h
            · cases h
            · next hge =>
              split at h
              · cases h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have hgeNat : ¬ ((Bytes.le64 b).toNat < 0x100000000) :=
                  fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
                have hnot1 : ¬ ((Bytes.le64 b).toNat < 253) := by omega
                have hnot2 : ¬ ((Bytes.le64 b).toNat ≤ 0xffff) := by omega
                have hnot3 : ¬ ((Bytes.le64 b).toNat ≤ 0xffffffff) := by omega
                unfold Common.CompactSize.encodedLen Bytes.compactSizeLen
                simp only [hnot1, hnot2, hnot3, ↓reduceIte]
                omega

private theorem readVarBytes_length_eq {bs data rest : List UInt8}
    (h : ConsensusSer.readVarBytes bs = some (data, rest)) :
    bs.length = (Bytes.serBytes data).length + rest.length := by
  unfold ConsensusSer.readVarBytes at h
  cases hcs : Common.CompactSize.readCompactSize bs true with
  | none => simp [hcs] at h
  | some p =>
    rcases p with ⟨len, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    have h1 := readCompactSize_length_eq hcs
    have ⟨h2, hlen⟩ := readBytes_length_eq h
    rw [Bytes.serBytes_length, hlen]
    change bs.length = Common.CompactSize.encodedLen len.toNat + len.toNat + rest.length
    omega

private theorem unserializeOutPoint_spec {bs rest : List UInt8} {op : ConsensusSer.OutPoint}
    (h : ConsensusSer.unserializeOutPoint bs = some (op, rest)) :
    op.hash.length = 32 ∧ bs.length = (ConsensusSer.serializeOutPoint op).length + rest.length := by
  unfold ConsensusSer.unserializeOutPoint at h
  cases h1 : Common.CompactSize.readBytes bs 32 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨hash, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : ConsensusSer.readUInt32LE bs1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨n, bs2⟩
      simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ⟨hlen1, hhash⟩ := readBytes_length_eq h1
      have hlen2 := readUInt32LE_length_eq h2
      refine ⟨hhash, ?_⟩
      unfold ConsensusSer.serializeOutPoint
      simp only [List.length_append, hhash,
        show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
      omega

private theorem unserializeTxIn_spec {bs rest : List UInt8} {inp : ConsensusSer.TxIn}
    (h : ConsensusSer.unserializeTxIn bs = some (inp, rest)) :
    inp.prevout.hash.length = 32 ∧
    bs.length = (ConsensusSer.serializeTxIn inp).length + rest.length := by
  unfold ConsensusSer.unserializeTxIn at h
  cases h1 : ConsensusSer.unserializeOutPoint bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨prevout, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : ConsensusSer.readVarBytes bs1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨scriptSig, bs2⟩
      simp only [h2, Option.bind_some] at h
      cases h3 : ConsensusSer.readUInt32LE bs2 with
      | none => simp [h3] at h
      | some p3 =>
        rcases p3 with ⟨nSequence, bs3⟩
        simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hhash, hlen1⟩ := unserializeOutPoint_spec h1
        have hlen2 := readVarBytes_length_eq h2
        have hlen3 := readUInt32LE_length_eq h3
        refine ⟨hhash, ?_⟩
        unfold ConsensusSer.serializeTxIn
        simp only [List.length_append,
          show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
        omega

private theorem unserializeTxOut_length_eq {bs rest : List UInt8} {out : ConsensusSer.TxOut}
    (h : ConsensusSer.unserializeTxOut bs = some (out, rest)) :
    bs.length = (ConsensusSer.serializeTxOut out).length + rest.length := by
  unfold ConsensusSer.unserializeTxOut at h
  cases h1 : ConsensusSer.readUInt64LE bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨valU64, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : ConsensusSer.readVarBytes bs1 with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨scriptPubKey, bs2⟩
      simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlen1 := readUInt64LE_length_eq h1
      have hlen2 := readVarBytes_length_eq h2
      unfold ConsensusSer.serializeTxOut
      simp only [List.length_append,
        show ∀ x : UInt64, (Bytes.le64bytes x).length = 8 from fun _ => rfl]
      omega

private theorem readList_spec {α : Type} {f : List UInt8 → Option (α × List UInt8)}
    {g : α → List UInt8} {P : α → Prop}
    (hf : ∀ b x r, f b = some (x, r) → P x ∧ b.length = (g x).length + r.length) :
    ∀ n bs xs rest, ConsensusSer.readList n f bs = some (xs, rest) →
      xs.length = n ∧ (∀ x ∈ xs, P x) ∧
      bs.length = (ConsensusSer.serializeList g xs).length + rest.length
  | 0, bs, xs, rest, h => by
    simp only [ConsensusSer.readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨rfl, ?_, by simp [ConsensusSer.serializeList]⟩
    intro x hx
    cases hx
  | n + 1, bs, xs, rest, h => by
    unfold ConsensusSer.readList at h
    cases h1 : f bs with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨x, bs1⟩
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : ConsensusSer.readList n f bs1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨xs', bs2⟩
        simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hpx, hlen1⟩ := hf bs x bs1 h1
        have ⟨hlenxs, hpxs, hlen2⟩ := readList_spec hf n bs1 xs' bs2 h2
        refine ⟨by simp [hlenxs], ?_, ?_⟩
        · intro y hy
          cases hy with
          | head => exact hpx
          | tail _ hmem => exact hpxs y hmem
        · simp only [ConsensusSer.serializeList, List.length_append]
          omega

private theorem attachWitnesses_preserves_hashes (vin : List ConsensusSer.TxIn)
    (ws : List (List (List UInt8)))
    (h : ∀ inp ∈ vin, inp.prevout.hash.length = 32) :
    ∀ inp ∈ ConsensusSer.attachWitnesses vin ws, inp.prevout.hash.length = 32 := by
  induction vin generalizing ws with
  | nil =>
    intro inp hmem
    simp [ConsensusSer.attachWitnesses] at hmem
  | cons inp rest ih =>
    cases ws with
    | nil =>
      simpa [ConsensusSer.attachWitnesses] using h
    | cons w ws' =>
      intro x hx
      simp only [ConsensusSer.attachWitnesses, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact h inp (List.mem_cons_self ..)
      · exact ih ws' (fun y hy => h y (List.mem_cons_of_mem inp hy)) x hmem

private theorem readTxWitnessSection_preserves_hashes (vin vin' : List ConsensusSer.TxIn)
    (flags : UInt8) (allowWitness : Bool) (bs bs' : List UInt8)
    (hvin : ∀ inp ∈ vin, inp.prevout.hash.length = 32)
    (hsec : ConsensusSer.readTxWitnessSection vin flags allowWitness bs = some (vin', bs')) :
    ∀ inp ∈ vin', inp.prevout.hash.length = 32 := by
  unfold ConsensusSer.readTxWitnessSection at hsec
  split at hsec
  · cases hw : ConsensusSer.readList vin.length ConsensusSer.unserializeWitness bs with
    | none => simp [hw] at hsec
    | some pw =>
      rcases pw with ⟨wits, bs6'⟩
      simp only [hw, Option.bind_eq_bind, Option.bind_some] at hsec
      split at hsec
      · cases hsec
      · simp only [Option.some.injEq, Prod.mk.injEq] at hsec
        rcases hsec with ⟨rfl, _⟩
        exact attachWitnesses_preserves_hashes vin wits hvin
  · simp only [Option.some.injEq, Prod.mk.injEq] at hsec
    rcases hsec with ⟨rfl, _⟩
    exact hvin

private theorem unserializeTx_tail_hashes_32 {ver : UInt32} {flags : UInt8}
    {allowWitness : Bool} {vin : List ConsensusSer.TxIn} {nOut : Nat}
    {bs rest : List UInt8} {serTx : ConsensusSer.Transaction}
    (hvin : ∀ inp ∈ vin, inp.prevout.hash.length = 32)
    (htail : (do
        let (vout, bs) ← ConsensusSer.readList nOut ConsensusSer.unserializeTxOut bs
        let (vin, bs) ← ConsensusSer.readTxWitnessSection vin flags allowWitness bs
        if (flags &&& ~~~1) != 0 then none
        else do
          let (lockTime, bs) ← ConsensusSer.readUInt32LE bs
          some ({ version := ver, vin, vout, lockTime }, bs)) = some (serTx, rest)) :
    ∀ inp ∈ serTx.vin, inp.prevout.hash.length = 32 := by
  cases h5 : ConsensusSer.readList nOut ConsensusSer.unserializeTxOut bs with
  | none => simp [h5] at htail
  | some p5 =>
    rcases p5 with ⟨vout, bs5⟩
    simp only [h5, Option.bind_eq_bind, Option.bind_some] at htail
    cases h6 : ConsensusSer.readTxWitnessSection vin flags allowWitness bs5 with
    | none => simp [h6] at htail
    | some p6 =>
      rcases p6 with ⟨vin', bs6⟩
      simp only [h6, Option.bind_some] at htail
      split at htail
      · cases htail
      · cases h7 : ConsensusSer.readUInt32LE bs6 with
        | none => simp [h7] at htail
        | some p7 =>
          rcases p7 with ⟨lockTime, bs7⟩
          simp only [h7, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at htail
          rcases htail with ⟨rfl, rfl⟩
          exact readTxWitnessSection_preserves_hashes vin vin' flags allowWitness bs5 bs6 hvin h6

/-- Every transaction decoded by `ConsensusSer.unserializeTransaction` (legacy or SegWit)
    has 32-byte prevout hashes on every input. -/
theorem unserializeTransaction_hashes_32 (raw rest : List UInt8) (allowWitness : Bool)
    (serTx : ConsensusSer.Transaction)
    (hdeser : ConsensusSer.unserializeTransaction raw allowWitness = some (serTx, rest)) :
    ∀ inp ∈ serTx.vin, inp.prevout.hash.length = 32 := by
  unfold ConsensusSer.unserializeTransaction ConsensusSer.unserializeTransactionWithParams at hdeser
  cases h1 : ConsensusSer.readUInt32LE raw with
  | none => simp [h1] at hdeser
  | some p1 =>
    rcases p1 with ⟨ver, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hdeser
    cases h2 : ConsensusSer.readTxFlagsAndInCount bs1 allowWitness with
    | none => simp [h2] at hdeser
    | some p2 =>
      rcases p2 with ⟨flags, nIn, bs2⟩
      simp only [h2, Option.bind_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hdeser
      split at hdeser
      · cases hdeser
      · cases h3 : ConsensusSer.readList nIn.toNat ConsensusSer.unserializeTxIn bs2 with
        | none => simp [h3] at hdeser
        | some p3 =>
          rcases p3 with ⟨vin, bs3⟩
          simp only [h3, Option.bind_some] at hdeser
          have hvin := (readList_spec (fun _ _ _ h => unserializeTxIn_spec h)
            nIn.toNat bs2 vin bs3 h3).2.1
          cases h4 : ConsensusSer.readTxOutCount nIn flags allowWitness bs3 with
          | none => simp [h4] at hdeser
          | some p4 =>
            rcases p4 with ⟨nOut, bs4⟩
            simp only [h4, Option.bind_some] at hdeser
            split at hdeser
            · cases hdeser
            · exact unserializeTx_tail_hashes_32 hvin hdeser

private theorem readTxFlagsAndInCount_noWitness (bs : List UInt8) :
    ConsensusSer.readTxFlagsAndInCount bs false =
      (Common.CompactSize.readCompactSize bs true).bind (fun p => some ((0 : UInt8), p.1, p.2)) := by
  unfold ConsensusSer.readTxFlagsAndInCount
  cases Common.CompactSize.readCompactSize bs true <;> simp

private theorem readTxWitnessSection_noWitness (vin : List ConsensusSer.TxIn)
    (flags : UInt8) (bs : List UInt8) :
    ConsensusSer.readTxWitnessSection vin flags false bs = some (vin, bs) := by
  unfold ConsensusSer.readTxWitnessSection
  simp

/-- Legacy (`allowWitness = false`) wire deserialization preserves exact canonical
    byte length and guarantees 32-byte prevout hashes on every decoded input. -/
theorem unserializeTransaction_noWitness_length (raw rest : List UInt8)
    (serTx : ConsensusSer.Transaction)
    (hdeser : ConsensusSer.unserializeTransaction raw false = some (serTx, rest)) :
    (∀ inp ∈ serTx.vin, inp.prevout.hash.length = 32) ∧
    raw.length = (ConsensusSer.serializeTransaction serTx false).length + rest.length := by
  unfold ConsensusSer.unserializeTransaction ConsensusSer.unserializeTransactionWithParams
    ConsensusSer.readTxOutCount at hdeser
  cases h1 : ConsensusSer.readUInt32LE raw with
  | none => simp [h1] at hdeser
  | some p1 =>
    rcases p1 with ⟨ver, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some, readTxFlagsAndInCount_noWitness] at hdeser
    cases h2 : Common.CompactSize.readCompactSize bs1 true with
    | none => simp [h2] at hdeser
    | some p2 =>
      rcases p2 with ⟨nIn, bs2⟩
      simp only [h2, Option.bind_some, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] at hdeser
      split at hdeser
      · cases hdeser
      · cases h3 : ConsensusSer.readList nIn.toNat ConsensusSer.unserializeTxIn bs2 with
        | none => simp [h3] at hdeser
        | some p3 =>
          rcases p3 with ⟨vin, bs3⟩
          simp only [h3, Option.bind_some] at hdeser
          cases h4 : Common.CompactSize.readCompactSize bs3 true with
          | none => simp [h4] at hdeser
          | some p4 =>
            rcases p4 with ⟨nOut, bs4⟩
            simp only [h4, Option.bind_some] at hdeser
            split at hdeser
            · cases hdeser
            · cases h5 : ConsensusSer.readList nOut.toNat ConsensusSer.unserializeTxOut bs4 with
              | none => simp [h5] at hdeser
              | some p5 =>
                rcases p5 with ⟨vout, bs5⟩
                simp only [h5, Option.bind_some, readTxWitnessSection_noWitness] at hdeser
                have hflag0 : (((0 : UInt8) &&& ~~~1) != 0) = false := by decide
                simp only [hflag0, Bool.false_eq_true, ↓reduceIte] at hdeser
                cases h6 : ConsensusSer.readUInt32LE bs5 with
                | none => simp [h6] at hdeser
                | some p6 =>
                  rcases p6 with ⟨lockTime, bs6⟩
                  simp only [h6, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hdeser
                  rcases hdeser with ⟨rfl, rfl⟩
                  have hl1 := readUInt32LE_length_eq h1
                  have hl2 := readCompactSize_length_eq h2
                  have ⟨hvinLen, hvinH, hl3⟩ := readList_spec
                    (g := ConsensusSer.serializeTxIn)
                    (fun _ _ _ h => unserializeTxIn_spec h) nIn.toNat bs2 vin bs3 h3
                  have hl4 := readCompactSize_length_eq h4
                  have ⟨hvoutLen, _, hl5⟩ := readList_spec
                    (g := ConsensusSer.serializeTxOut)
                    (P := fun _ => True)
                    (fun _ _ _ h => ⟨trivial, unserializeTxOut_length_eq h⟩)
                    nOut.toNat bs4 vout bs5 h5
                  have hl6 := readUInt32LE_length_eq h6
                  refine ⟨hvinH, ?_⟩
                  unfold ConsensusSer.serializeTransaction
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    List.length_append, List.length_nil, Common.CompactSize.encode_length_eq,
                    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl,
                    hvinLen, hvoutLen]
                  omega

/-- **End-to-End Raw Wire Bytes -> CheckTransaction Base-Size Weight Bound**:
    if raw legacy wire bytes decode cleanly via
    `ConsensusSer.unserializeTransaction raw false = some (serTx, [])` and
    `TxCheck.checkTransaction (fromSerTx serTx) = .ok`, then
    `raw.length * 4 ≤ MAX_BLOCK_WEIGHT` and the base serialized size of `serTx`
    is at most `MAX_BLOCK_WEIGHT / 4` (1,000,000 bytes). -/
theorem wire_deserialize_checkTransaction_base_bound
    (raw : List UInt8) (serTx : ConsensusSer.Transaction)
    (hdeser : ConsensusSer.unserializeTransaction raw false = some (serTx, []))
    (hok : checkTransaction (fromSerTx serTx) = .ok) :
    raw.length * WITNESS_SCALE_FACTOR ≤ MAX_BLOCK_WEIGHT ∧
    (ConsensusSer.serializeTransaction serTx false).length ≤
      MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR := by
  have ⟨hhashes, hrawLen⟩ := unserializeTransaction_noWitness_length raw [] serTx hdeser
  simp only [List.length_nil, Nat.add_zero] at hrawLen
  have hsound := Proofs.checkTransaction_sound (fromSerTx serTx) hok
  have hbaseEq := baseSerializeSize_fromSerTx_eq serTx hhashes
  have hbound : (ConsensusSer.serializeTransaction serTx false).length * WITNESS_SCALE_FACTOR ≤
      MAX_BLOCK_WEIGHT := by
    rw [← hbaseEq]
    exact hsound.2.2.1
  refine ⟨by rw [hrawLen]; exact hbound, ?_⟩
  unfold WITNESS_SCALE_FACTOR MAX_BLOCK_WEIGHT at hbound ⊢
  omega

/-- **General Wire Deserialization (Legacy or SegWit) -> CheckTransaction Base-Size Bound**:
    for any wire-decoded transaction `serTx` (with or without witness data, and with
    arbitrary trailing stream bytes) that passes `TxCheck.checkTransaction (fromSerTx serTx) = .ok`,
    its legacy (base) wire serialization satisfies
    `base_size * WITNESS_SCALE_FACTOR ≤ MAX_BLOCK_WEIGHT` and `base_size ≤ MAX_BLOCK_WEIGHT / 4`. -/
theorem wire_deserialize_any_checkTransaction_base_bound
    (raw rest : List UInt8) (allowWitness : Bool) (serTx : ConsensusSer.Transaction)
    (hdeser : ConsensusSer.unserializeTransaction raw allowWitness = some (serTx, rest))
    (hok : checkTransaction (fromSerTx serTx) = .ok) :
    (ConsensusSer.serializeTransaction serTx false).length * WITNESS_SCALE_FACTOR ≤
      MAX_BLOCK_WEIGHT ∧
    (ConsensusSer.serializeTransaction serTx false).length ≤
      MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR := by
  have hhashes := unserializeTransaction_hashes_32 raw rest allowWitness serTx hdeser
  have hsound := Proofs.checkTransaction_sound (fromSerTx serTx) hok
  have hbaseEq := baseSerializeSize_fromSerTx_eq serTx hhashes
  have hbound : (ConsensusSer.serializeTransaction serTx false).length * WITNESS_SCALE_FACTOR ≤
      MAX_BLOCK_WEIGHT := by
    rw [← hbaseEq]
    exact hsound.2.2.1
  refine ⟨hbound, ?_⟩
  unfold WITNESS_SCALE_FACTOR MAX_BLOCK_WEIGHT at hbound ⊢
  omega

end TxCheck
