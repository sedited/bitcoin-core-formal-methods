import ConsensusSer
import SigHash
import ScriptCost.Core
import ScriptCost.Unserialize

namespace SerCompose

open Bytes SigHash ScriptCost Cost

/-! ### Conversion helpers: `SigHash` → `ConsensusSer` -/

/-- Lift a `SigHash.OutPoint` into `ConsensusSer.OutPoint`. -/
def toSerOutPoint (op : SigHash.OutPoint) : ConsensusSer.OutPoint :=
  { hash := op.hash, n := op.n }

/-- Lift a `SigHash.TxIn` into `ConsensusSer.TxIn`. -/
def toSerTxIn (ti : SigHash.TxIn) : ConsensusSer.TxIn :=
  { prevout := toSerOutPoint ti.prevout
    scriptSig := ti.scriptSig
    nSequence := ti.nSequence
    witness := ti.scriptWitness }

/-- Lift a `SigHash.TxOut` into `ConsensusSer.TxOut`. -/
def toSerTxOut (o : SigHash.TxOut) : ConsensusSer.TxOut :=
  { nValue := o.nValue.toInt
    scriptPubKey := o.scriptPubKey }

/-- Lift a `SigHash.Tx` into `ConsensusSer.Transaction`. -/
def toSerTx (tx : SigHash.Tx) : ConsensusSer.Transaction :=
  { version := tx.version
    vin := tx.vin.map toSerTxIn
    vout := tx.vout.map toSerTxOut
    lockTime := tx.nLockTime }

/-! ### Private helper lemmas -/

private theorem consensus_writeCompactSize_eq_common (x : UInt64) :
    ConsensusSer.writeCompactSize x = Common.CompactSize.writeCompactSize [] x := by
  unfold ConsensusSer.writeCompactSize Common.CompactSize.writeCompactSize
    Common.CompactSize.serWriteData16 Common.CompactSize.serWriteData32
    Common.CompactSize.serWriteData64
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

private theorem serializeList_length {α : Type} (f : α → List UInt8) (xs : List α) :
    (ConsensusSer.serializeList f xs).length =
      xs.foldl (fun acc x => acc + (f x).length) 0 := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    simp only [ConsensusSer.serializeList, List.length_append, List.foldl_cons, Nat.zero_add]
    rw [ScriptCost.foldl_add_shift (fun y => (f y).length) r (f x).length, ih]

private theorem foldl_add_map {α β : Type} (g : α → β) (f : β → Nat) (xs : List α) :
    (xs.map g).foldl (fun acc y => acc + f y) 0 =
      xs.foldl (fun acc x => acc + f (g x)) 0 := by
  induction xs with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
    rw [ScriptCost.foldl_add_shift f (r.map g) (f (g x)),
        ScriptCost.foldl_add_shift (fun y => f (g y)) r (f (g x)), ih]

private theorem foldl_add_congr {α : Type} (f g : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) :
    xs.foldl (fun acc x => acc + f x) 0 = xs.foldl (fun acc x => acc + g x) 0 :=
  Nat.le_antisymm
    (ScriptCost.foldl_add_le f g xs 0 0 (Nat.le_refl 0) fun x hx => Nat.le_of_eq (h x hx))
    (ScriptCost.foldl_add_le g f xs 0 0 (Nat.le_refl 0) fun x hx => Nat.le_of_eq (h x hx).symm)

private theorem readUInt64LE_some {bs rest : List UInt8} {x : UInt64}
    (h : ConsensusSer.readUInt64LE bs = some (x, rest)) :
    bs = Bytes.le64bytes x ++ rest := by
  unfold ConsensusSer.readUInt64LE at h
  cases hb : Common.CompactSize.readBytes bs 8 with
  | none => simp [hb] at h
  | some p =>
    rcases p with ⟨chunk, rest'⟩
    simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hx, hrest⟩
    subst hrest; subst hx
    rcases ConsensusSer.readBytes_some hb with ⟨hbs, hlen⟩
    match chunk, hlen with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      rw [hbs, Bytes.le64bytes_le64]

private theorem readCompactSize_common_canonical {bs rest : List UInt8} {n : UInt64}
    (h : Common.CompactSize.readCompactSize bs true = some (n, rest)) :
    bs = Common.CompactSize.encode n.toNat ++ rest := by
  unfold Common.CompactSize.readCompactSize at h
  cases h1 : Common.CompactSize.readBytes bs 1 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨c, bs1⟩
    rcases ConsensusSer.readBytes_some h1 with ⟨hbs1, hcLen⟩
    match c, hcLen with
    | [ch], _ =>
      simp only [h1, Option.bind_eq_bind, Option.bind_some, List.headD_cons] at h
      by_cases hlt : ch < 253
      · simp only [hlt, ↓reduceIte] at h
        split at h
        · cases h
        · injection h with hp
          injection hp with hn hrest
          subst hn; subst hrest
          have hchNat : ch.toNat < 253 := UInt8.lt_iff_toNat_lt.mp hlt
          rw [hbs1]
          simp [Common.CompactSize.encode, Bytes.compactSize, hchNat]
      · simp only [hlt, ↓reduceIte] at h
        by_cases h253 : ch = 253
        · simp only [h253, ↓reduceIte] at h
          cases h2 : Common.CompactSize.readBytes bs1 2 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨b, bs2⟩
            rcases ConsensusSer.readBytes_some h2 with ⟨hbs2, hbLen⟩
            match b, hbLen with
            | [b0, b1], _ =>
              simp only [h2, Option.bind_some] at h
              split at h
              · cases h
              · next hge =>
                split at h
                · cases h
                · injection h with hp
                  injection hp with hn hrest
                  subst hn; subst hrest
                  have hgeNat : ¬ ((Bytes.le64 [b0, b1]).toNat < 253) :=
                    fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
                  have hleNat : (Bytes.le64 [b0, b1]).toNat ≤ 0xffff := by
                    rw [Bytes.toNat_le64 _ (by simp)]
                    have := b0.toNat_lt; have := b1.toNat_lt
                    simp [Bytes.leNat]; omega
                  rw [hbs1, hbs2, h253]
                  simp [Common.CompactSize.encode, Bytes.compactSize, hgeNat, hleNat,
                    Bytes.le16bytes_le64]
        · simp only [h253, ↓reduceIte] at h
          by_cases h254 : ch = 254
          · simp only [h254, ↓reduceIte] at h
            cases h4 : Common.CompactSize.readBytes bs1 4 with
            | none => simp [h4] at h
            | some p4 =>
              rcases p4 with ⟨b, bs2⟩
              rcases ConsensusSer.readBytes_some h4 with ⟨hbs2, hbLen⟩
              match b, hbLen with
              | [b0, b1, b2, b3], _ =>
                simp only [h4, Option.bind_some] at h
                split at h
                · cases h
                · next hge =>
                  split at h
                  · cases h
                  · injection h with hp
                    injection hp with hn hrest
                    subst hn; subst hrest
                    have hgeNat : ¬ ((Bytes.le64 [b0, b1, b2, b3]).toNat < 0x10000) :=
                      fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
                    have hnot1 : ¬ ((Bytes.le64 [b0, b1, b2, b3]).toNat < 253) := by omega
                    have hnot2 : ¬ ((Bytes.le64 [b0, b1, b2, b3]).toNat ≤ 0xffff) := by omega
                    have hleNat : (Bytes.le64 [b0, b1, b2, b3]).toNat ≤ 0xffffffff := by
                      rw [Bytes.toNat_le64 _ (by simp)]
                      have := b0.toNat_lt; have := b1.toNat_lt
                      have := b2.toNat_lt; have := b3.toNat_lt
                      simp [Bytes.leNat]; omega
                    rw [hbs1, hbs2, h254]
                    simp [Common.CompactSize.encode, Bytes.compactSize, hnot1, hnot2, hleNat,
                      Bytes.le32bytes_le64]
          · simp only [h254, ↓reduceIte] at h
            cases h8 : Common.CompactSize.readBytes bs1 8 with
            | none => simp [h8] at h
            | some p8 =>
              rcases p8 with ⟨b, bs2⟩
              simp only [h8, Option.bind_some] at h
              split at h
              · cases h
              · next hge =>
                have hgt : Bytes.le64 b > Common.CompactSize.MAX_SIZE := by
                  have hgeNat : ¬ ((Bytes.le64 b).toNat < 0x100000000) :=
                    fun hx => hge (UInt64.lt_iff_toNat_lt.mpr hx)
                  rw [GT.gt, UInt64.lt_iff_toNat_lt]
                  have hmax : (Common.CompactSize.MAX_SIZE).toNat = 0x02000000 := rfl
                  omega
                simp [hgt] at h

private theorem readVarBytes_some {bs data rest : List UInt8}
    (h : ConsensusSer.readVarBytes bs = some (data, rest)) :
    bs = Bytes.serBytes data ++ rest := by
  unfold ConsensusSer.readVarBytes at h
  cases hcs : Common.CompactSize.readCompactSize bs true with
  | none => simp [hcs] at h
  | some p =>
    rcases p with ⟨len, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    rcases ConsensusSer.readBytes_some h with ⟨hbs1, hlen⟩
    have hbs := readCompactSize_common_canonical hcs
    rw [hbs, hbs1, ← List.append_assoc, ← hlen]
    rfl

private theorem unserializeOutPoint_some {bs rest : List UInt8} {op : ConsensusSer.OutPoint}
    (h : ConsensusSer.unserializeOutPoint bs = some (op, rest)) :
    bs = ConsensusSer.serializeOutPoint op ++ rest ∧ op.hash.length = 32 := by
  unfold ConsensusSer.unserializeOutPoint at h
  cases hh : Common.CompactSize.readBytes bs 32 with
  | none => simp [hh] at h
  | some p1 =>
    rcases p1 with ⟨hash, bs1⟩
    simp only [hh, Option.bind_eq_bind, Option.bind_some] at h
    cases hn : ConsensusSer.readUInt32LE bs1 with
    | none => simp [hn] at h
    | some p2 =>
      rcases p2 with ⟨n, bs2⟩
      simp only [hn, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hop, hrest⟩
      subst hop; subst hrest
      rcases ConsensusSer.readBytes_some hh with ⟨hbs, hhashLen⟩
      have hbs1 := ConsensusSer.readUInt32LE_some hn
      refine ⟨?_, hhashLen⟩
      rw [hbs, hbs1, ← List.append_assoc]
      rfl

private theorem unserializeTxIn_some {bs rest : List UInt8} {inp : ConsensusSer.TxIn}
    (h : ConsensusSer.unserializeTxIn bs = some (inp, rest)) :
    bs = ConsensusSer.serializeTxIn inp ++ rest ∧ inp.prevout.hash.length = 32 := by
  unfold ConsensusSer.unserializeTxIn at h
  cases hop : ConsensusSer.unserializeOutPoint bs with
  | none => simp [hop] at h
  | some p1 =>
    rcases p1 with ⟨prevout, bs1⟩
    simp only [hop, Option.bind_eq_bind, Option.bind_some] at h
    cases hsig : ConsensusSer.readVarBytes bs1 with
    | none => simp [hsig] at h
    | some p2 =>
      rcases p2 with ⟨scriptSig, bs2⟩
      simp only [hsig, Option.bind_some] at h
      cases hseq : ConsensusSer.readUInt32LE bs2 with
      | none => simp [hseq] at h
      | some p3 =>
        rcases p3 with ⟨nSequence, bs3⟩
        simp only [hseq, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨hinp, hrest⟩
        subst hinp; subst hrest
        rcases unserializeOutPoint_some hop with ⟨hbs, hhashLen⟩
        have hbs1 := readVarBytes_some hsig
        have hbs2 := ConsensusSer.readUInt32LE_some hseq
        refine ⟨?_, hhashLen⟩
        rw [hbs, hbs1, hbs2]
        simp [ConsensusSer.serializeTxIn, List.append_assoc]

private theorem unserializeTxOut_some {bs rest : List UInt8} {out : ConsensusSer.TxOut}
    (h : ConsensusSer.unserializeTxOut bs = some (out, rest)) :
    bs = ConsensusSer.serializeTxOut out ++ rest := by
  unfold ConsensusSer.unserializeTxOut at h
  cases hv : ConsensusSer.readUInt64LE bs with
  | none => simp [hv] at h
  | some p1 =>
    rcases p1 with ⟨valU64, bs1⟩
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    cases hspk : ConsensusSer.readVarBytes bs1 with
    | none => simp [hspk] at h
    | some p2 =>
      rcases p2 with ⟨scriptPubKey, bs2⟩
      simp only [hspk, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨hout, hrest⟩
      subst hout; subst hrest
      have hbs := readUInt64LE_some hv
      have hbs1 := readVarBytes_some hspk
      rw [hbs, hbs1, ← List.append_assoc]
      simp [ConsensusSer.serializeTxOut]

private theorem readList_some {α : Type} {f : α → List UInt8}
    {g : List UInt8 → Option (α × List UInt8)} {P : α → Prop}
    (hg : ∀ bs x r, g bs = some (x, r) → bs = f x ++ r ∧ P x) :
    ∀ (n : Nat) (bs : List UInt8) (xs : List α) (rest : List UInt8),
      ConsensusSer.readList n g bs = some (xs, rest) →
      xs.length = n ∧ bs = ConsensusSer.serializeList f xs ++ rest ∧ ∀ x ∈ xs, P x
  | 0, bs, xs, rest, h => by
    simp only [ConsensusSer.readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [ConsensusSer.serializeList]
  | n + 1, bs, xs, rest, h => by
    simp only [ConsensusSer.readList] at h
    cases hx : g bs with
    | none => simp [hx] at h
    | some p1 =>
      rcases p1 with ⟨x, bs1⟩
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      cases hxs : ConsensusSer.readList n g bs1 with
      | none => simp [hxs] at h
      | some p2 =>
        rcases p2 with ⟨xs', bs2⟩
        simp only [hxs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases hg bs x bs1 hx with ⟨hbs, hPx⟩
        rcases readList_some hg n bs1 xs' bs2 hxs with ⟨hlen, hbs1, hPxs⟩
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [hbs, hbs1, ← List.append_assoc]
          rfl
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hPx
          · exact hPxs y hy'

private theorem unserializeTransaction_noWitness_some (raw : List UInt8)
    (stx : ConsensusSer.Transaction) (rest : List UInt8)
    (h : ConsensusSer.unserializeTransaction raw false = some (stx, rest)) :
    raw = ConsensusSer.serializeTransaction stx false ++ rest ∧
      ∀ inp ∈ stx.vin, inp.prevout.hash.length = 32 := by
  unfold ConsensusSer.unserializeTransaction ConsensusSer.unserializeTransactionWithParams
    ConsensusSer.readTxFlagsAndInCount ConsensusSer.readTxOutCount
    ConsensusSer.readTxWitnessSection at h
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  cases hver : ConsensusSer.readUInt32LE raw with
  | none => simp [hver] at h
  | some p1 =>
    rcases p1 with ⟨version, bs1⟩
    simp only [hver, Option.bind_eq_bind, Option.bind_some] at h
    cases hnin : Common.CompactSize.readCompactSize bs1 true with
    | none => simp [hnin] at h
    | some p2 =>
      rcases p2 with ⟨nIn, bs2⟩
      simp only [hnin, Option.bind_some] at h
      split at h
      · cases h
      · cases hvin : ConsensusSer.readList nIn.toNat ConsensusSer.unserializeTxIn bs2 with
        | none => simp [hvin] at h
        | some p3 =>
          rcases p3 with ⟨vin, bs3⟩
          simp only [hvin, Option.bind_some] at h
          cases hnout : Common.CompactSize.readCompactSize bs3 true with
          | none => simp [hnout] at h
          | some p4 =>
            rcases p4 with ⟨nOut, bs4⟩
            simp only [hnout, Option.bind_some] at h
            split at h
            · cases h
            · cases hvout : ConsensusSer.readList nOut.toNat ConsensusSer.unserializeTxOut bs4 with
              | none => simp [hvout] at h
              | some p5 =>
                rcases p5 with ⟨vout, bs5⟩
                simp only [hvout, Option.bind_some] at h
                have hflag0 : (((0 : UInt8) &&& ~~~1) != 0) = false := by decide
                simp only [hflag0, Bool.false_eq_true, ↓reduceIte] at h
                cases hlt : ConsensusSer.readUInt32LE bs5 with
                | none => simp [hlt] at h
                | some p6 =>
                  rcases p6 with ⟨lockTime, bs6⟩
                  simp only [hlt, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨hstx, hrest⟩
                  subst hstx; subst hrest
                  have hraw := ConsensusSer.readUInt32LE_some hver
                  have hbs1 := readCompactSize_common_canonical hnin
                  rcases readList_some (fun _ _ _ => unserializeTxIn_some) nIn.toNat bs2 vin bs3 hvin with
                    ⟨hvinLen, hbs2, hvinHash⟩
                  have hbs3 := readCompactSize_common_canonical hnout
                  rcases readList_some
                    (fun _ _ _ hx => ⟨unserializeTxOut_some hx, trivial⟩)
                    nOut.toNat bs4 vout bs5 hvout with ⟨hvoutLen, hbs4, _⟩
                  have hbs5 := ConsensusSer.readUInt32LE_some hlt
                  refine ⟨?_, hvinHash⟩
                  rw [hraw, hbs1, hbs2, hbs3, hbs4, hbs5, ← hvinLen, ← hvoutLen]
                  simp [ConsensusSer.serializeTransaction, List.append_assoc]

/-! ### Main composition theorems -/

/-- `Bytes.compactSize` agrees byte-for-byte with `ConsensusSer.writeCompactSize`
    on every 64-bit unsigned natural `n < 2^64`. -/
theorem compactSize_eq_writeCompactSize (n : Nat) (hn : n < 2 ^ 64) :
    Bytes.compactSize n = ConsensusSer.writeCompactSize n.toUInt64 := by
  rw [consensus_writeCompactSize_eq_common, Common.CompactSize.writeCompactSize_eq_encode]
  unfold Common.CompactSize.encode
  have hnat : n.toUInt64.toNat = n := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt hn
  rw [hnat]

/-- `SigHash.serTxOut` agrees byte-for-byte with `ConsensusSer.serializeTxOut`. -/
theorem serTxOut_eq_serializeTxOut (o : SigHash.TxOut) :
    SigHash.serTxOut o = ConsensusSer.serializeTxOut (toSerTxOut o) := by
  unfold SigHash.serTxOut ConsensusSer.serializeTxOut toSerTxOut
  rw [Int64.ofInt_toInt]

/-- `ScriptCost.txOutSize` equals the exact wire byte length of `ConsensusSer.serializeTxOut`. -/
theorem txOutSize_eq_serializeTxOut_length (o : SigHash.TxOut) :
    ScriptCost.txOutSize o = (ConsensusSer.serializeTxOut (toSerTxOut o)).length := by
  rw [← serTxOut_eq_serializeTxOut, ScriptCost.serTxOut_length]

/-- `ScriptCost.txInBaseSize` equals the exact wire byte length of `ConsensusSer.serializeTxIn`
    whenever the prevout hash is 32 bytes. -/
theorem txInBaseSize_eq_serializeTxIn_length (ti : SigHash.TxIn)
    (hhash : ti.prevout.hash.length = 32) :
    ScriptCost.txInBaseSize ti = (ConsensusSer.serializeTxIn (toSerTxIn ti)).length := by
  unfold ScriptCost.txInBaseSize ConsensusSer.serializeTxIn ConsensusSer.serializeOutPoint
    toSerTxIn toSerOutPoint
  simp only [List.length_append, ScriptCost.serBytes_length, hhash]
  have h4 : (Bytes.le32bytes ti.prevout.n).length = 4 ∧
      (Bytes.le32bytes ti.nSequence).length = 4 := by
    simp [Bytes.le32bytes]
  rw [h4.1, h4.2]
  omega

/-- `ScriptCost.txBaseSize` equals the exact non-witness wire byte length of
    `ConsensusSer.serializeTransaction (toSerTx tx) false` when every prevout hash is 32 bytes. -/
theorem txBaseSize_eq_serializeTx_noWitness_length (tx : SigHash.Tx)
    (hv : ScriptCost.validPrevoutHashes tx) :
    ScriptCost.txBaseSize tx = (ConsensusSer.serializeTransaction (toSerTx tx) false).length := by
  unfold ScriptCost.txBaseSize ScriptCost.vinBaseSize ScriptCost.voutPayloadSize
    ConsensusSer.serializeTransaction toSerTx
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.append_nil,
    List.length_append, List.length_map, Common.CompactSize.encode_length_eq,
    Common.CompactSize.encodedLen, serializeList_length, foldl_add_map]
  have hver : (Bytes.le32bytes tx.version).length = 4 := rfl
  have hlt : (Bytes.le32bytes tx.nLockTime).length = 4 := rfl
  have hvin : tx.vin.foldl (fun acc ti => acc + ScriptCost.txInBaseSize ti) 0 =
      tx.vin.foldl (fun acc ti => acc + (ConsensusSer.serializeTxIn (toSerTxIn ti)).length) 0 :=
    foldl_add_congr _ _ tx.vin fun ti hti => txInBaseSize_eq_serializeTxIn_length ti (hv ti hti)
  have hvout : tx.vout.foldl (fun acc o => acc + ScriptCost.txOutSize o) 0 =
      tx.vout.foldl (fun acc o => acc + (ConsensusSer.serializeTxOut (toSerTxOut o)).length) 0 :=
    foldl_add_congr _ _ tx.vout fun o _ => txOutSize_eq_serializeTxOut_length o
  rw [hver, hlt, hvin, hvout]

/-- `Bytes.witnessSerializeSize` equals the exact wire byte length of
    `ConsensusSer.serializeWitness`. -/
theorem witnessSerializeSize_eq_serializeWitness_length (w : List (List UInt8)) :
    Bytes.witnessSerializeSize w = (ConsensusSer.serializeWitness w).length := by
  unfold Bytes.witnessSerializeSize ConsensusSer.serializeWitness
  simp only [List.length_append, Common.CompactSize.encode_length_eq,
    Common.CompactSize.encodedLen, serializeList_length]
  congr 1
  have h1 : w.foldl (fun acc elem => acc + Bytes.compactSizeLen elem.length + elem.length) 0 =
      w.foldl (fun acc elem => acc + (Bytes.compactSizeLen elem.length + elem.length)) 0 := by
    congr 1; funext acc elem; omega
  rw [h1]
  exact foldl_add_congr _ _ w fun elem _ => (ScriptCost.serBytes_length elem).symm

theorem wire_witness_unserialize_amp_bound
    (maxVectorAllocate vecElemBytes allocPageSlack : Nat)
    (hve : vecElemBytes > 0) (hmva : maxVectorAllocate ≥ vecElemBytes)
    (w : List (List UInt8)) :
    (ScriptCost.unserializeWitnessCostBatched maxVectorAllocate vecElemBytes allocPageSlack w Cost.zero).2.peakAllocBytes ≤
      ScriptCost.witnessUnserializePeakBound maxVectorAllocate vecElemBytes allocPageSlack
        (ConsensusSer.serializeWitness w).length := by
  rw [← witnessSerializeSize_eq_serializeWitness_length w]
  exact ScriptCost.unserialize_witness_batched_bound maxVectorAllocate vecElemBytes allocPageSlack hve hmva w

/-- Any raw non-witness wire byte stream that canonically deserializes to `toSerTx tx`
    via `ConsensusSer.unserializeTransaction raw false` has length equal to
    `ScriptCost.txBaseSize tx`. -/
theorem wire_tx_deserialize_base_size (raw : List UInt8) (tx : SigHash.Tx)
    (h : ConsensusSer.unserializeTransaction raw false = some (toSerTx tx, [])) :
    raw.length = ScriptCost.txBaseSize tx := by
  rcases unserializeTransaction_noWitness_some raw (toSerTx tx) [] h with ⟨hraw, hhash⟩
  have hv : ScriptCost.validPrevoutHashes tx := by
    intro ti hti
    exact hhash (toSerTxIn ti) (List.mem_map_of_mem hti)
  rw [hraw, List.append_nil]
  exact (txBaseSize_eq_serializeTx_noWitness_length tx hv).symm

/-- Well-formed witness-free `SigHash.Tx` round-trips through `ConsensusSer.unserializeTransaction`
    with wire byte length equal to `ScriptCost.txBaseSize tx`. -/
theorem wire_tx_roundtrip_base_size (tx : SigHash.Tx)
    (hwf : (toSerTx tx).WellFormed)
    (hnowit : (toSerTx tx).hasWitness = false) :
    ConsensusSer.unserializeTransaction (ConsensusSer.serializeTransaction (toSerTx tx) false) false =
      some (toSerTx tx, []) ∧
    (ConsensusSer.serializeTransaction (toSerTx tx) false).length = ScriptCost.txBaseSize tx := by
  have hrt := ConsensusSer.tx_roundtrip_noWitness (toSerTx tx) [] hwf hnowit
  rw [List.append_nil] at hrt
  exact ⟨hrt, wire_tx_deserialize_base_size _ tx hrt⟩

end SerCompose
