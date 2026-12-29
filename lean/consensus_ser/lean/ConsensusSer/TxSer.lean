import ConsensusSer.Types
import ConsensusSer.CompactSize
import Common.Bytes
import Common.CompactSize

namespace ConsensusSer

open Bytes
open Common.CompactSize (encode readBytes readCompactSize_encode)

/-! ### Low-level binary readers, list combinators, and `@[csimp]` O(1)/O(N) implementations -/

private def takeSplitAux : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | _ + 1, [], _ => none
  | n + 1, b :: bs, acc => takeSplitAux n bs (b :: acc)

private def takeSplit (bs : List UInt8) (n : Nat) : Option (List UInt8 × List UInt8) :=
  takeSplitAux n bs []

private theorem takeSplitAux_eq : ∀ (n : Nat) (bs acc : List UInt8),
    takeSplitAux n bs acc =
      if n ≤ bs.length then some (acc.reverse ++ bs.take n, bs.drop n) else none
  | 0, bs, acc => by
    simp [takeSplitAux]
  | n + 1, [], acc => by
    simp [takeSplitAux]
  | n + 1, b :: bs, acc => by
    simp only [takeSplitAux, List.length_cons, Nat.add_le_add_iff_right, List.take_succ_cons,
      List.drop_succ_cons]
    rw [takeSplitAux_eq n bs (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem takeSplit_eq_readBytes (bs : List UInt8) (n : Nat) :
    takeSplit bs n = readBytes bs n := by
  unfold takeSplit readBytes
  rw [takeSplitAux_eq]
  simp

def readUInt32LE (bs : List UInt8) : Option (UInt32 × List UInt8) := do
  let (b, rest) ← readBytes bs 4
  some (le32 b, rest)

private def readUInt32LEFast : List UInt8 → Option (UInt32 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: rest => some (le32 [b0, b1, b2, b3], rest)
  | _ => none

@[csimp] theorem readUInt32LE_eq_fast : @readUInt32LE = @readUInt32LEFast := by
  funext bs
  match bs with
  | [] | [_] | [_, _] | [_, _, _] =>
    unfold readUInt32LE readBytes readUInt32LEFast; simp
  | b0 :: b1 :: b2 :: b3 :: rest =>
    unfold readUInt32LE readBytes readUInt32LEFast; simp

def readUInt64LE (bs : List UInt8) : Option (UInt64 × List UInt8) := do
  let (b, rest) ← readBytes bs 8
  some (le64 b, rest)

private def readUInt64LEFast : List UInt8 → Option (UInt64 × List UInt8)
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    some (le64 [b0, b1, b2, b3, b4, b5, b6, b7], rest)
  | _ => none

@[csimp] theorem readUInt64LE_eq_fast : @readUInt64LE = @readUInt64LEFast := by
  funext bs
  match bs with
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] =>
    unfold readUInt64LE readBytes readUInt64LEFast; simp
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    unfold readUInt64LE readBytes readUInt64LEFast; simp

def readVarBytes (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (len, rest) ← Common.CompactSize.readCompactSize bs true
  readBytes rest len.toNat

private def readVarBytesFast (bs : List UInt8) : Option (List UInt8 × List UInt8) := do
  let (len, rest) ← ConsensusSer.readCompactSize bs true
  takeSplit rest len.toNat

@[csimp] theorem readVarBytes_eq_fast : @readVarBytes = @readVarBytesFast := by
  funext bs
  unfold readVarBytes readVarBytesFast
  rw [common_readCompactSize_eq]
  cases ConsensusSer.readCompactSize bs true with
  | none => rfl
  | some p => exact (takeSplit_eq_readBytes p.2 p.1.toNat).symm

def serializeList {α : Type} (f : α → List UInt8) : List α → List UInt8
  | [] => []
  | x :: xs => f x ++ serializeList f xs

private def serializeListAux {α : Type} (f : α → List UInt8) :
    List α → List (List UInt8) → List UInt8
  | [], acc => acc.foldl (fun rest chunk => chunk ++ rest) []
  | x :: xs, acc => serializeListAux f xs (f x :: acc)

private def serializeListTR {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 :=
  serializeListAux f xs []

private theorem serializeListAux_eq {α : Type} (f : α → List UInt8) :
    ∀ (xs : List α) (acc : List (List UInt8)),
      serializeListAux f xs acc = acc.foldl (fun rest chunk => chunk ++ rest) (serializeList f xs)
  | [], acc => rfl
  | x :: xs, acc => by
    simp only [serializeListAux, serializeList]
    rw [serializeListAux_eq f xs (f x :: acc)]
    rfl

@[csimp] theorem serializeList_eq_serializeListTR : @serializeList = @serializeListTR := by
  funext α f xs
  unfold serializeListTR
  rw [serializeListAux_eq]
  rfl

def readList {α : Type} :
    Nat → (List UInt8 → Option (α × List UInt8)) → List UInt8 → Option (List α × List UInt8)
  | 0, _, bs => some ([], bs)
  | n + 1, f, bs => do
    let (x, bs1) ← f bs
    let (xs, bs2) ← readList n f bs1
    some (x :: xs, bs2)

private def readListAux {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    Nat → List UInt8 → List α → Option (List α × List UInt8)
  | 0, bs, acc => some (acc.reverse, bs)
  | n + 1, bs, acc =>
    match f bs with
    | none => none
    | some (x, bs1) => readListAux f n bs1 (x :: acc)

private def readListTR {α : Type} (n : Nat) (f : List UInt8 → Option (α × List UInt8))
    (bs : List UInt8) : Option (List α × List UInt8) :=
  readListAux f n bs []

private theorem readListAux_eq {α : Type} (f : List UInt8 → Option (α × List UInt8)) :
    ∀ (n : Nat) (bs : List UInt8) (acc : List α),
      readListAux f n bs acc = (readList n f bs).map (fun p => (acc.reverse ++ p.1, p.2))
  | 0, bs, acc => by
    simp [readListAux, readList]
  | n + 1, bs, acc => by
    unfold readListAux readList
    cases h : f bs with
    | none => simp
    | some p =>
      rcases p with ⟨x, bs1⟩
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [readListAux_eq f n bs1 (x :: acc)]
      cases readList n f bs1 with
      | none => simp
      | some p2 =>
        simp [List.reverse_cons, List.append_assoc]

@[csimp] theorem readList_eq_readListTR : @readList = @readListTR := by
  funext α n f bs
  unfold readListTR
  rw [readListAux_eq]
  cases readList n f bs <;> simp

/-! ### Transaction component serialization & deserialization -/

def serializeOutPoint (op : OutPoint) : List UInt8 :=
  op.hash ++ le32bytes op.n

def unserializeOutPoint (bs : List UInt8) : Option (OutPoint × List UInt8) := do
  let (h, bs) ← readBytes bs 32
  let (n, bs) ← readUInt32LE bs
  some ({ hash := h, n }, bs)

private def unserializeOutPointFast (bs : List UInt8) : Option (OutPoint × List UInt8) := do
  let (h, bs) ← takeSplit bs 32
  let (n, bs) ← readUInt32LEFast bs
  some ({ hash := h, n }, bs)

@[csimp] theorem unserializeOutPoint_eq_fast : @unserializeOutPoint = @unserializeOutPointFast := by
  funext bs
  unfold unserializeOutPoint unserializeOutPointFast
  rw [← takeSplit_eq_readBytes, readUInt32LE_eq_fast]

def serializeTxIn (inp : TxIn) : List UInt8 :=
  serializeOutPoint inp.prevout ++ serBytes inp.scriptSig ++ le32bytes inp.nSequence

def unserializeTxIn (bs : List UInt8) : Option (TxIn × List UInt8) := do
  let (prevout, bs) ← unserializeOutPoint bs
  let (scriptSig, bs) ← readVarBytes bs
  let (nSequence, bs) ← readUInt32LE bs
  some ({ prevout, scriptSig, nSequence, witness := [] }, bs)

def serializeTxOut (out : TxOut) : List UInt8 :=
  le64bytes (Int64.ofInt out.nValue).toUInt64 ++ serBytes out.scriptPubKey

def unserializeTxOut (bs : List UInt8) : Option (TxOut × List UInt8) := do
  let (valU64, bs) ← readUInt64LE bs
  let (scriptPubKey, bs) ← readVarBytes bs
  some ({ nValue := valU64.toInt64.toInt, scriptPubKey }, bs)

def serializeWitness (w : List (List UInt8)) : List UInt8 :=
  encode w.length ++ serializeList serBytes w

def unserializeWitness (bs : List UInt8) : Option (List (List UInt8) × List UInt8) := do
  let (count, bs) ← Common.CompactSize.readCompactSize bs true
  readList count.toNat readVarBytes bs

private def unserializeWitnessFast (bs : List UInt8) : Option (List (List UInt8) × List UInt8) := do
  let (count, bs) ← ConsensusSer.readCompactSize bs true
  readListTR count.toNat readVarBytesFast bs

@[csimp] theorem unserializeWitness_eq_fast : @unserializeWitness = @unserializeWitnessFast := by
  funext bs
  unfold unserializeWitness unserializeWitnessFast
  rw [common_readCompactSize_eq, readList_eq_readListTR, readVarBytes_eq_fast]

def attachWitnesses : List TxIn → List (List (List UInt8)) → List TxIn
  | [], _ => []
  | inp :: inps, w :: ws => { inp with witness := w } :: attachWitnesses inps ws
  | inp :: inps, [] => inp :: inps

private def attachWitnessesAux : List TxIn → List (List (List UInt8)) → List TxIn → List TxIn
  | [], _, acc => acc.reverse
  | inp :: inps, w :: ws, acc => attachWitnessesAux inps ws ({ inp with witness := w } :: acc)
  | inp :: inps, [], acc => acc.reverse ++ (inp :: inps)

private def attachWitnessesTR (vin : List TxIn) (ws : List (List (List UInt8))) : List TxIn :=
  attachWitnessesAux vin ws []

private theorem attachWitnessesAux_eq :
    ∀ (vin : List TxIn) (ws : List (List (List UInt8))) (acc : List TxIn),
      attachWitnessesAux vin ws acc = acc.reverse ++ attachWitnesses vin ws
  | [], _, acc => by simp [attachWitnessesAux, attachWitnesses]
  | inp :: inps, [], acc => by simp [attachWitnessesAux, attachWitnesses]
  | inp :: inps, w :: ws, acc => by
    simp only [attachWitnessesAux, attachWitnesses]
    rw [attachWitnessesAux_eq inps ws ({ inp with witness := w } :: acc)]
    simp [List.reverse_cons, List.append_assoc]

@[csimp] theorem attachWitnesses_eq_TR : @attachWitnesses = @attachWitnessesTR := by
  funext vin ws
  unfold attachWitnessesTR
  rw [attachWitnessesAux_eq]
  simp

def stripWitness (tx : Transaction) : Transaction :=
  { tx with vin := tx.vin.map (fun inp => { inp with witness := [] }) }

/-! ### Transaction wire format (BIP 144 / Bitcoin Core `primitives/transaction.h`) -/

def serializeTransaction (tx : Transaction) (allowWitness : Bool) : List UInt8 :=
  let hasWit := allowWitness && tx.hasWitness
  le32bytes tx.version ++
    (if hasWit then [0x00, 0x01] else []) ++
    encode tx.vin.length ++
    serializeList serializeTxIn tx.vin ++
    encode tx.vout.length ++
    serializeList serializeTxOut tx.vout ++
    (if hasWit then serializeList (fun inp => serializeWitness inp.witness) tx.vin else []) ++
    le32bytes tx.lockTime

def readTxFlagsAndInCount (bs : List UInt8) (allowWitness : Bool) :
    Option (UInt8 × UInt64 × List UInt8) := do
  let (nIn0, bs) ← Common.CompactSize.readCompactSize bs true
  if nIn0 == 0 && allowWitness then
    let (flagBytes, bs) ← readBytes bs 1
    let flags := flagBytes.headD 0
    if flags != 0 then
      let (nIn1, bs) ← Common.CompactSize.readCompactSize bs true
      some (flags, nIn1, bs)
    else
      some ((0 : UInt8), (0 : UInt64), bs)
  else
    some ((0 : UInt8), nIn0, bs)

private def readTxFlagsAndInCountFast (bs : List UInt8) (allowWitness : Bool) :
    Option (UInt8 × UInt64 × List UInt8) := do
  let (nIn0, bs) ← ConsensusSer.readCompactSize bs true
  if nIn0 == 0 && allowWitness then
    match bs with
    | [] => none
    | flags :: bs =>
      if flags != 0 then
        let (nIn1, bs) ← ConsensusSer.readCompactSize bs true
        some (flags, nIn1, bs)
      else
        some ((0 : UInt8), (0 : UInt64), bs)
  else
    some ((0 : UInt8), nIn0, bs)

@[csimp] theorem readTxFlagsAndInCount_eq_fast :
    @readTxFlagsAndInCount = @readTxFlagsAndInCountFast := by
  funext bs allowWitness
  unfold readTxFlagsAndInCount readTxFlagsAndInCountFast
  rw [common_readCompactSize_eq]
  cases ConsensusSer.readCompactSize bs true with
  | none => rfl
  | some p =>
    rcases p with ⟨nIn0, bs1⟩
    simp only [Option.bind_eq_bind, Option.bind_some]
    split
    · cases bs1 with
      | nil => simp [readBytes]
      | cons flags bs2 =>
        simp only [readBytes, List.length_cons, Nat.le_add_left, ite_true, List.take_succ_cons,
          List.take_zero, List.drop_succ_cons, List.drop_zero, Option.bind_some, List.headD_cons]
        by_cases hf : (flags != 0) = true
        · simp only [hf, ↓reduceIte]
          rw [common_readCompactSize_eq]
        · simp [hf]
    · rfl

def readTxWitnessSection (vin : List TxIn) (flags : UInt8) (allowWitness : Bool)
    (bs : List UInt8) : Option (List TxIn × List UInt8) :=
  if (flags &&& 1) != 0 && allowWitness then do
    let (wits, bs) ← readList vin.length unserializeWitness bs
    let vin' := attachWitnesses vin wits
    if !(vin'.any (fun inp => !inp.witness.isEmpty)) then none
    else some (vin', bs)
  else
    some (vin, bs)

def readTxOutCount (nIn : UInt64) (flags : UInt8) (allowWitness : Bool) (bs : List UInt8) :
    Option (UInt64 × List UInt8) :=
  if nIn == 0 && allowWitness && flags == 0 then
    some ((0 : UInt64), bs)
  else
    Common.CompactSize.readCompactSize bs true

private def readTxOutCountFast (nIn : UInt64) (flags : UInt8) (allowWitness : Bool)
    (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  if nIn == 0 && allowWitness && flags == 0 then
    some ((0 : UInt64), bs)
  else
    ConsensusSer.readCompactSize bs true

@[csimp] theorem readTxOutCount_eq_fast : @readTxOutCount = @readTxOutCountFast := by
  funext nIn flags allowWitness bs
  unfold readTxOutCount readTxOutCountFast
  by_cases h : (nIn == 0 && allowWitness && flags == 0) = true
  · simp [h]
  · simp [h, common_readCompactSize_eq]

/-- Full Bitcoin Core `UnserializeTransaction` (`src/primitives/transaction.h:218-272`),
    parameterized by `TransactionSerParams` (`allowWitness`, `rejectEmpty`) and enforcing
    the exact `MAX_INPUTS_PER_BLOCK` and `MAX_OUTPUTS_PER_BLOCK` caps. -/
def unserializeTransactionWithParams (bs : List UInt8) (allowWitness : Bool) (rejectEmpty : Bool) :
    Option (Transaction × List UInt8) := do
  let (version, bs) ← readUInt32LE bs
  let (flags, nIn, bs) ← readTxFlagsAndInCount bs allowWitness
  if nIn > MAX_INPUTS_PER_BLOCK.toUInt64 then none
  else if nIn == 0 && rejectEmpty then none
  else
    let (vin, bs) ← readList nIn.toNat unserializeTxIn bs
    let (nOut, bs) ← readTxOutCount nIn flags allowWitness bs
    if nOut > MAX_OUTPUTS_PER_BLOCK.toUInt64 then none
    else if nOut == 0 && rejectEmpty then none
    else
      let (vout, bs) ← readList nOut.toNat unserializeTxOut bs
      let (vin, bs) ← readTxWitnessSection vin flags allowWitness bs
      if (flags &&& ~~~1) != 0 then none
      else
        let (lockTime, bs) ← readUInt32LE bs
        some ({ version, vin, vout, lockTime }, bs)

def unserializeTransaction (bs : List UInt8) (allowWitness : Bool) :
    Option (Transaction × List UInt8) :=
  unserializeTransactionWithParams bs allowWitness false

def getTransactionWeight (tx : Transaction) : Nat :=
  3 * (serializeTransaction tx false).length + (serializeTransaction tx true).length

/-! ### Well-formedness predicates -/

def TxIn.WellFormed (inp : TxIn) : Prop :=
  inp.prevout.hash.length = 32 ∧
  inp.scriptSig.length ≤ ConsensusSer.MAX_SIZE ∧
  inp.witness.length ≤ ConsensusSer.MAX_SIZE ∧
  ∀ w ∈ inp.witness, w.length ≤ ConsensusSer.MAX_SIZE

def TxOut.WellFormed (out : TxOut) : Prop :=
  -(2 ^ 63 : Int) ≤ out.nValue ∧ out.nValue < (2 ^ 63 : Int) ∧
  out.scriptPubKey.length ≤ ConsensusSer.MAX_SIZE

def Transaction.WellFormed (tx : Transaction) : Prop :=
  tx.vin.length > 0 ∧
  tx.vin.length ≤ ConsensusSer.MAX_INPUTS_PER_BLOCK ∧
  tx.vout.length ≤ ConsensusSer.MAX_OUTPUTS_PER_BLOCK ∧
  (∀ inp ∈ tx.vin, inp.WellFormed) ∧
  (∀ out ∈ tx.vout, out.WellFormed)

/-! ### Primitive roundtrip and structural lemmas -/

theorem readBytes_append (a rest : List UInt8) :
    readBytes (a ++ rest) a.length = some (a, rest) := by
  unfold readBytes
  simp

theorem readBytes_some {bs chunk rest : List UInt8} {n : Nat}
    (h : readBytes bs n = some (chunk, rest)) :
    bs = chunk ++ rest ∧ chunk.length = n := by
  unfold readBytes at h
  split at h
  · next hle =>
    injection h with hpair
    injection hpair with hchunk hrest
    subst hchunk; subst hrest
    exact ⟨(List.take_append_drop n bs).symm, by simp [hle]⟩
  · cases h

theorem le32_le32bytes (x : UInt32) : le32 (le32bytes x) = x := by
  unfold le32
  rw [le32bytes_leNat]
  exact UInt32.ofNat_toNat

theorem le32bytes_le32 (b0 b1 b2 b3 : UInt8) :
    le32bytes (le32 [b0, b1, b2, b3]) = [b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have hval : (le32 [b0, b1, b2, b3]).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    unfold le32
    rw [UInt32.toNat_ofNat']
    simp only [leNat, Nat.mul_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  unfold le32bytes
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, hval,
      show (8 : UInt32).toNat % 32 = 8 from rfl,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      show (24 : UInt32).toNat % 32 = 24 from rfl] <;>
    omega

theorem le64bytes_le64_8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    le64bytes (le64 [b0, b1, b2, b3, b4, b5, b6, b7]) =
      [b0, b1, b2, b3, b4, b5, b6, b7] :=
  Bytes.le64bytes_le64 b0 b1 b2 b3 b4 b5 b6 b7

theorem readUInt32LE_le32bytes (x : UInt32) (rest : List UInt8) :
    readUInt32LE (le32bytes x ++ rest) = some (x, rest) := by
  unfold readUInt32LE
  have hlen : (le32bytes x).length = 4 := rfl
  rw [← hlen, readBytes_append]
  simp [le32_le32bytes]

theorem readUInt32LE_some {bs rest : List UInt8} {x : UInt32}
    (h : readUInt32LE bs = some (x, rest)) :
    bs = le32bytes x ++ rest := by
  unfold readUInt32LE at h
  cases hb : readBytes bs 4 with
  | none => simp [hb] at h
  | some p =>
    rcases p with ⟨chunk, rest'⟩
    simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hx, hrest⟩
    subst hrest; subst hx
    rcases readBytes_some hb with ⟨hbs, hlen⟩
    match chunk, hlen with
    | [b0, b1, b2, b3], _ =>
      rw [hbs, le32bytes_le32]

theorem readUInt64LE_le64bytes (x : UInt64) (rest : List UInt8) :
    readUInt64LE (le64bytes x ++ rest) = some (x, rest) := by
  unfold readUInt64LE
  have hlen : (le64bytes x).length = 8 := rfl
  rw [← hlen, readBytes_append]
  simp [le64_le64bytes]

theorem readUInt64LE_some {bs rest : List UInt8} {x : UInt64}
    (h : readUInt64LE bs = some (x, rest)) :
    bs = le64bytes x ++ rest := by
  unfold readUInt64LE at h
  cases hb : readBytes bs 8 with
  | none => simp [hb] at h
  | some p =>
    rcases p with ⟨chunk, rest'⟩
    simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hx, hrest⟩
    subst hrest; subst hx
    rcases readBytes_some hb with ⟨hbs, hlen⟩
    match chunk, hlen with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      rw [hbs, le64bytes_le64_8]

private theorem writeCompactSize_eq_encode_nat (n : UInt64) :
    ConsensusSer.writeCompactSize n = encode n.toNat := by
  rw [← Common.CompactSize.writeCompactSize_eq_encode]
  unfold ConsensusSer.writeCompactSize Common.CompactSize.writeCompactSize
    Common.CompactSize.serWriteData16 Common.CompactSize.serWriteData32 Common.CompactSize.serWriteData64
  split
  · simp
  · split
    · simp
    · split
      · simp
      · simp

private theorem common_readCompactSize_canonical {bs rest : List UInt8} {rc : Bool} {n : UInt64}
    (h : Common.CompactSize.readCompactSize bs rc = some (n, rest)) :
    bs = encode n.toNat ++ rest := by
  rw [common_readCompactSize_eq] at h
  have hcan := ConsensusSer.compactSize_canonical bs rc n rest h
  rwa [writeCompactSize_eq_encode_nat] at hcan

theorem readVarBytes_serBytes (data rest : List UInt8) (hlen : data.length ≤ ConsensusSer.MAX_SIZE) :
    readVarBytes (serBytes data ++ rest) = some (data, rest) := by
  unfold readVarBytes serBytes
  rw [List.append_assoc]
  have hcs : Common.CompactSize.readCompactSize (compactSize data.length ++ (data ++ rest)) true =
      some (UInt64.ofNat data.length, data ++ rest) :=
    readCompactSize_encode data.length (data ++ rest) hlen
  simp only [hcs, Option.bind_eq_bind, Option.bind_some]
  have hnat : (UInt64.ofNat data.length).toNat = data.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hlen; omega)
  rw [hnat, readBytes_append]

private theorem readVarBytes_some {bs data rest : List UInt8}
    (h : readVarBytes bs = some (data, rest)) :
    bs = serBytes data ++ rest := by
  unfold readVarBytes at h
  cases hcs : Common.CompactSize.readCompactSize bs true with
  | none => simp [hcs] at h
  | some p =>
    rcases p with ⟨len, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    rcases readBytes_some h with ⟨hbs1, hlen⟩
    have hbs := common_readCompactSize_canonical hcs
    unfold serBytes
    rw [hbs, hbs1, ← hlen, List.append_assoc]
    rfl

theorem readList_serializeList_map {α β : Type} {f : α → List UInt8}
    {g : List UInt8 → Option (β × List UInt8)} {h : α → β} {P : α → Prop}
    (hfg : ∀ x rest, P x → g (f x ++ rest) = some (h x, rest))
    (xs : List α) (rest : List UInt8) (hxs : ∀ x ∈ xs, P x) :
    readList xs.length g (serializeList f xs ++ rest) = some (xs.map h, rest) := by
  induction xs with
  | nil =>
    simp [serializeList, readList]
  | cons x xs ih =>
    simp only [List.length_cons, serializeList, List.append_assoc, readList]
    have hx : P x := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ y ∈ xs, P y := fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [hfg x (serializeList f xs ++ rest) hx]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih hxs']
    simp

theorem readList_serializeList {α : Type} {f : α → List UInt8}
    {g : List UInt8 → Option (α × List UInt8)} {P : α → Prop}
    (hfg : ∀ x rest, P x → g (f x ++ rest) = some (x, rest))
    (xs : List α) (rest : List UInt8) (hxs : ∀ x ∈ xs, P x) :
    readList xs.length g (serializeList f xs ++ rest) = some (xs, rest) := by
  simpa using readList_serializeList_map (h := id) hfg xs rest hxs

theorem readList_length {α : Type} {g : List UInt8 → Option (α × List UInt8)} :
    ∀ (n : Nat) (bs : List UInt8) (xs : List α) (rest : List UInt8),
      readList n g bs = some (xs, rest) → xs.length = n
  | 0, _, _, _, h => by
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; rfl
  | n + 1, bs, xs, rest, h => by
    unfold readList at h
    cases hx : g bs with
    | none => simp [hx] at h
    | some p1 =>
      rcases p1 with ⟨x, bs1⟩
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      cases hxs : readList n g bs1 with
      | none => simp [hxs] at h
      | some p2 =>
        rcases p2 with ⟨xs', bs2⟩
        simp only [hxs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        simp [readList_length n bs1 xs' bs2 hxs]

private theorem readList_canonical {α : Type} {f : α → List UInt8}
    {g : List UInt8 → Option (α × List UInt8)} {P : α → Prop}
    (hg : ∀ bs x r, g bs = some (x, r) → bs = f x ++ r ∧ P x) :
    ∀ (n : Nat) (bs : List UInt8) (xs : List α) (rest : List UInt8),
      readList n g bs = some (xs, rest) →
      xs.length = n ∧ bs = serializeList f xs ++ rest ∧ ∀ x ∈ xs, P x
  | 0, bs, xs, rest, h => by
    simp only [readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [serializeList]
  | n + 1, bs, xs, rest, h => by
    unfold readList at h
    cases hx : g bs with
    | none => simp [hx] at h
    | some p1 =>
      rcases p1 with ⟨x, bs1⟩
      simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      cases hxs : readList n g bs1 with
      | none => simp [hxs] at h
      | some p2 =>
        rcases p2 with ⟨xs', bs2⟩
        simp only [hxs, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases hg bs x bs1 hx with ⟨hbs, hPx⟩
        rcases readList_canonical hg n bs1 xs' bs2 hxs with ⟨hlen, hbs1, hPxs⟩
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [hbs, hbs1, ← List.append_assoc]; rfl
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hPx
          · exact hPxs y hy'

theorem unserializeOutPoint_roundtrip (op : OutPoint) (rest : List UInt8)
    (hlen : op.hash.length = 32) :
    unserializeOutPoint (serializeOutPoint op ++ rest) = some (op, rest) := by
  unfold unserializeOutPoint serializeOutPoint
  rw [List.append_assoc, ← hlen, readBytes_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readUInt32LE_le32bytes]
  simp

private theorem unserializeOutPoint_canonical {bs rest : List UInt8} {op : OutPoint}
    (h : unserializeOutPoint bs = some (op, rest)) :
    bs = serializeOutPoint op ++ rest ∧ op.hash.length = 32 := by
  unfold unserializeOutPoint at h
  cases hh : readBytes bs 32 with
  | none => simp [hh] at h
  | some p1 =>
    rcases p1 with ⟨hash, bs1⟩
    simp only [hh, Option.bind_eq_bind, Option.bind_some] at h
    cases hn : readUInt32LE bs1 with
    | none => simp [hn] at h
    | some p2 =>
      rcases p2 with ⟨n, bs2⟩
      simp only [hn, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rcases readBytes_some hh with ⟨hbs, hlen⟩
      have hbs1 := readUInt32LE_some hn
      exact ⟨by unfold serializeOutPoint; rw [hbs, hbs1, List.append_assoc], hlen⟩

theorem unserializeTxIn_roundtrip (inp : TxIn) (rest : List UInt8) (hwf : inp.WellFormed) :
    unserializeTxIn (serializeTxIn inp ++ rest) = some ({ inp with witness := [] }, rest) := by
  rcases hwf with ⟨hhash, hsig, _, _⟩
  unfold unserializeTxIn serializeTxIn
  simp only [List.append_assoc]
  rw [unserializeOutPoint_roundtrip inp.prevout _ hhash]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readVarBytes_serBytes inp.scriptSig _ hsig]
  simp only [Option.bind_some]
  rw [readUInt32LE_le32bytes]
  simp

private theorem unserializeTxIn_canonical {bs rest : List UInt8} {inp : TxIn}
    (h : unserializeTxIn bs = some (inp, rest)) :
    bs = serializeTxIn inp ++ rest ∧ inp.witness = [] := by
  unfold unserializeTxIn at h
  cases hop : unserializeOutPoint bs with
  | none => simp [hop] at h
  | some p1 =>
    rcases p1 with ⟨prevout, bs1⟩
    simp only [hop, Option.bind_eq_bind, Option.bind_some] at h
    cases hsig : readVarBytes bs1 with
    | none => simp [hsig] at h
    | some p2 =>
      rcases p2 with ⟨scriptSig, bs2⟩
      simp only [hsig, Option.bind_some] at h
      cases hseq : readUInt32LE bs2 with
      | none => simp [hseq] at h
      | some p3 =>
        rcases p3 with ⟨nSequence, bs3⟩
        simp only [hseq, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hbs := (unserializeOutPoint_canonical hop).1
        have hbs1 := readVarBytes_some hsig
        have hbs2 := readUInt32LE_some hseq
        refine ⟨?_, rfl⟩
        unfold serializeTxIn
        rw [hbs, hbs1, hbs2]
        simp [List.append_assoc]

theorem unserializeTxOut_roundtrip (out : TxOut) (rest : List UInt8) (hwf : out.WellFormed) :
    unserializeTxOut (serializeTxOut out ++ rest) = some (out, rest) := by
  rcases hwf with ⟨hlo, hhi, hspk⟩
  unfold unserializeTxOut serializeTxOut
  rw [List.append_assoc, readUInt64LE_le64bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readVarBytes_serBytes out.scriptPubKey _ hspk]
  simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
  cases out with
  | mk nValue scriptPubKey =>
    simp only [TxOut.mk.injEq, and_true]
    exact Bytes.int64_roundtrip nValue hlo hhi

private theorem unserializeTxOut_canonical {bs rest : List UInt8} {out : TxOut}
    (h : unserializeTxOut bs = some (out, rest)) :
    bs = serializeTxOut out ++ rest := by
  unfold unserializeTxOut at h
  cases hv : readUInt64LE bs with
  | none => simp [hv] at h
  | some p1 =>
    rcases p1 with ⟨valU64, bs1⟩
    simp only [hv, Option.bind_eq_bind, Option.bind_some] at h
    cases hspk : readVarBytes bs1 with
    | none => simp [hspk] at h
    | some p2 =>
      rcases p2 with ⟨scriptPubKey, bs2⟩
      simp only [hspk, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hbs := readUInt64LE_some hv
      have hbs1 := readVarBytes_some hspk
      unfold serializeTxOut
      rw [Int64.ofInt_toInt, UInt64.toUInt64_toInt64, hbs, hbs1, List.append_assoc]

theorem unserializeWitness_roundtrip (w : List (List UInt8)) (rest : List UInt8)
    (hlen : w.length ≤ ConsensusSer.MAX_SIZE)
    (helems : ∀ e ∈ w, e.length ≤ ConsensusSer.MAX_SIZE) :
    unserializeWitness (serializeWitness w ++ rest) = some (w, rest) := by
  unfold unserializeWitness serializeWitness
  rw [List.append_assoc, readCompactSize_encode w.length _ hlen]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hnat : (UInt64.ofNat w.length).toNat = w.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hlen; omega)
  rw [hnat]
  exact readList_serializeList readVarBytes_serBytes w rest helems

private theorem unserializeWitness_canonical {bs rest : List UInt8} {w : List (List UInt8)}
    (h : unserializeWitness bs = some (w, rest)) :
    bs = serializeWitness w ++ rest := by
  unfold unserializeWitness at h
  cases hcs : Common.CompactSize.readCompactSize bs true with
  | none => simp [hcs] at h
  | some p1 =>
    rcases p1 with ⟨cnt, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    rcases readList_canonical (fun _ _ _ hx => ⟨readVarBytes_some hx, trivial⟩)
        cnt.toNat bs1 w rest h with ⟨hlen, hbs1, _⟩
    have hbs := common_readCompactSize_canonical hcs
    unfold serializeWitness
    rw [hbs, hbs1, ← hlen, List.append_assoc]

private theorem attachWitnesses_length (vin : List TxIn) (ws : List (List (List UInt8))) :
    (attachWitnesses vin ws).length = vin.length := by
  induction vin generalizing ws with
  | nil => simp [attachWitnesses]
  | cons inp inps ih =>
    cases ws with
    | nil => simp [attachWitnesses]
    | cons w ws => simp [attachWitnesses, ih]

private theorem serializeList_txIn_attachWitnesses (vin : List TxIn)
    (ws : List (List (List UInt8))) :
    serializeList serializeTxIn (attachWitnesses vin ws) = serializeList serializeTxIn vin := by
  induction vin generalizing ws with
  | nil => simp [attachWitnesses, serializeList]
  | cons inp inps ih =>
    cases ws with
    | nil => simp [attachWitnesses]
    | cons w ws =>
      simp only [attachWitnesses, serializeList, ih]
      rfl

private theorem serializeList_witness_attachWitnesses (vin : List TxIn)
    (ws : List (List (List UInt8))) (hlen : ws.length = vin.length) :
    serializeList (fun inp => serializeWitness inp.witness) (attachWitnesses vin ws) =
      serializeList serializeWitness ws := by
  induction vin generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons inp inps ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [attachWitnesses, serializeList]
      rw [ih ws (by simpa using hlen)]

private theorem serializeList_txIn_map_witness (vin : List TxIn)
    (f : TxIn → List (List UInt8)) :
    serializeList serializeTxIn (vin.map (fun inp => { inp with witness := f inp })) =
      serializeList serializeTxIn vin := by
  induction vin with
  | nil => simp [serializeList]
  | cons inp inps ih =>
    simp only [List.map_cons, serializeList, ih]
    rfl

private theorem attachWitnesses_restore (vin : List TxIn) :
    attachWitnesses (vin.map (fun inp => { inp with witness := [] })) (vin.map (·.witness)) =
      vin := by
  induction vin with
  | nil => rfl
  | cons inp inps ih =>
    simp only [List.map_cons, attachWitnesses, ih]

private theorem map_strip_eq_self_of_noWitness (vin : List TxIn)
    (h : vin.any (fun inp => !inp.witness.isEmpty) = false) :
    vin.map (fun inp => { inp with witness := [] }) = vin := by
  induction vin with
  | nil => rfl
  | cons inp inps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
    rcases h with ⟨hempty, hrest⟩
    have hw : inp.witness = [] := List.isEmpty_iff.mp hempty
    simp only [List.map_cons, ih hrest, List.cons.injEq, and_true]
    cases inp with
    | mk prevout scriptSig nSequence witness =>
      simp only at hw
      subst hw
      rfl

private theorem any_nonempty_witness_false_of_all_empty (vin : List TxIn)
    (h : ∀ inp ∈ vin, inp.witness = []) :
    vin.any (fun inp => !inp.witness.isEmpty) = false := by
  induction vin with
  | nil => rfl
  | cons inp inps ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff, Bool.not_eq_false']
    exact ⟨by simp [h inp (List.mem_cons_self ..)],
           ih (fun x hx => h x (List.mem_cons_of_mem inp hx))⟩

private theorem option_bind_const_none {α β : Type} (o : Option α) (f : α → Option β)
    (hf : ∀ a, f a = none) : o.bind f = none := by
  cases o <;> simp [hf]

private theorem max_inputs_le_max_size : MAX_INPUTS_PER_BLOCK ≤ MAX_SIZE := by
  unfold MAX_INPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXIN WITNESS_SCALE_FACTOR MAX_SIZE
  omega

private theorem max_outputs_le_max_size : MAX_OUTPUTS_PER_BLOCK ≤ MAX_SIZE := by
  unfold MAX_OUTPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXOUT WITNESS_SCALE_FACTOR MAX_SIZE
  omega

private theorem max_inputs_toUInt64_toNat : MAX_INPUTS_PER_BLOCK.toUInt64.toNat = MAX_INPUTS_PER_BLOCK := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  unfold MAX_INPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXIN WITNESS_SCALE_FACTOR
  omega

private theorem max_outputs_toUInt64_toNat : MAX_OUTPUTS_PER_BLOCK.toUInt64.toNat = MAX_OUTPUTS_PER_BLOCK := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  unfold MAX_OUTPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXOUT WITNESS_SCALE_FACTOR
  omega

/-! ### Main consensus serialization theorems -/

/-- Witness-independence of legacy serialization (`txid` does not depend on witness stacks). -/
theorem serialize_noWitness_ignores_witness (tx : Transaction)
    (ws : List (List (List UInt8))) :
    serializeTransaction { tx with vin := attachWitnesses tx.vin ws } false =
      serializeTransaction tx false := by
  unfold serializeTransaction
  simp [attachWitnesses_length, serializeList_txIn_attachWitnesses]

/-- Pointwise witness replacement also leaves `serializeTransaction tx false` unchanged. -/
theorem serialize_noWitness_map_witness (tx : Transaction)
    (f : TxIn → List (List UInt8)) :
    serializeTransaction { tx with vin := tx.vin.map (fun inp => { inp with witness := f inp }) } false =
      serializeTransaction tx false := by
  unfold serializeTransaction
  simp [serializeList_txIn_map_witness]

/-- Stripping all witnesses does not change `serializeTransaction tx false`. -/
theorem serialize_noWitness_stripWitness (tx : Transaction) :
    serializeTransaction (stripWitness tx) false = serializeTransaction tx false :=
  serialize_noWitness_map_witness tx (fun _ => [])

/-- In Bitcoin Core's `TX_WITH_WITNESS` mode (`reject_empty = false`), `0x00 0x00`
    after version decodes as an empty legacy transaction (`vin = []`, `vout = []`). -/
theorem unserialize_empty_tx_withWitness (b0 b1 b2 b3 l0 l1 l2 l3 : UInt8) (rest : List UInt8) :
    unserializeTransaction (b0 :: b1 :: b2 :: b3 :: 0x00 :: 0x00 :: l0 :: l1 :: l2 :: l3 :: rest) true =
      some ({ version := le32 [b0, b1, b2, b3], vin := [], vout := [], lockTime := le32 [l0, l1, l2, l3] }, rest) := by
  unfold unserializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount
    readTxOutCount readTxWitnessSection readUInt32LE Common.CompactSize.readCompactSize readBytes readList
  have hgtIn : ¬ ((0 : UInt64) > MAX_INPUTS_PER_BLOCK.toUInt64) := by decide
  have hgtOut : ¬ ((0 : UInt64) > MAX_OUTPUTS_PER_BLOCK.toUInt64) := by decide
  simp [hgtIn, hgtOut]

/-- BIP 144 superfluous witness rejection: dummy `0x00`, witness flag `0x01`, and empty `vin` (`0x00`) is rejected. -/
theorem unserialize_rejects_superfluous_witness_empty_vin (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    unserializeTransaction (b0 :: b1 :: b2 :: b3 :: 0x00 :: 0x01 :: 0x00 :: rest) true = none := by
  unfold unserializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount
    readTxOutCount readTxWitnessSection
  have hread4 : readUInt32LE (b0 :: b1 :: b2 :: b3 :: 0x00 :: 0x01 :: 0x00 :: rest) =
      some (le32 [b0, b1, b2, b3], 0x00 :: 0x01 :: 0x00 :: rest) := by
    unfold readUInt32LE readBytes; simp
  have hcs0 : ∀ tl, Common.CompactSize.readCompactSize (0x00 :: tl) true = some (0, tl) := by
    intro tl; unfold Common.CompactSize.readCompactSize readBytes; simp
  have hflag1 : readBytes (0x01 :: 0x00 :: rest) 1 = some ([0x01], 0x00 :: rest) := by
    unfold readBytes; simp
  have hgtIn : ¬ ((0 : UInt64) > MAX_INPUTS_PER_BLOCK.toUInt64) := by decide
  have h1ne0 : ((1 : UInt8) != 0) = true := by decide
  have h1eq0 : ((1 : UInt8) == 0) = false := by decide
  have hbit0 : (((1 : UInt8) &&& 1) != 0) = true := by decide
  simp only [hread4, hcs0, hflag1, Option.bind_eq_bind, Option.bind_some,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, List.headD_cons, h1ne0, hgtIn,
    Bool.and_false, Bool.false_eq_true, UInt64.toNat_zero, readList, h1eq0]
  apply option_bind_const_none; intro p1
  rcases p1 with ⟨nOut, bs1⟩
  split
  · rfl
  · apply option_bind_const_none; intro p2
    rcases p2 with ⟨vout, bs2⟩
    simp only [hbit0, Bool.and_self, ↓reduceIte, List.length_nil, readList, attachWitnesses,
      List.any_nil, Bool.not_false, Option.bind_some, Option.bind_none]

/-- BIP 144 unknown flag rejection: any flag byte with bits outside bit 0 set is rejected. -/
theorem unserialize_rejects_unknown_flags (b0 b1 b2 b3 flags : UInt8) (rest : List UInt8)
    (hflag : (flags &&& ~~~1) != 0) :
    unserializeTransaction (b0 :: b1 :: b2 :: b3 :: 0x00 :: flags :: rest) true = none := by
  have hne0 : (flags == 0) = false := by
    cases h0 : (flags == 0)
    · rfl
    · have hf0 : flags = 0 := beq_iff_eq.mp h0
      subst hf0
      simp at hflag
  have hneq0 : (flags != 0) = true := by
    simp [bne, hne0]
  unfold unserializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount readTxOutCount
  have hread4 : readUInt32LE (b0 :: b1 :: b2 :: b3 :: 0x00 :: flags :: rest) =
      some (le32 [b0, b1, b2, b3], 0x00 :: flags :: rest) := by
    unfold readUInt32LE readBytes; simp
  have hcs0 : Common.CompactSize.readCompactSize (0x00 :: flags :: rest) true = some (0, flags :: rest) := by
    unfold Common.CompactSize.readCompactSize readBytes; simp
  have hflagRead : readBytes (flags :: rest) 1 = some ([flags], rest) := by
    unfold readBytes; simp
  simp only [hread4, hcs0, hflagRead, Option.bind_eq_bind, Option.bind_some,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, List.headD_cons, hneq0]
  cases h1 : Common.CompactSize.readCompactSize rest true with
  | none => rfl
  | some p1 =>
    rcases p1 with ⟨nIn1, bs1⟩
    simp only [Option.bind_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · apply option_bind_const_none; intro p2
      rcases p2 with ⟨vin, bs2⟩
      simp only [hne0, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      apply option_bind_const_none; intro p3
      rcases p3 with ⟨nOut, bs3⟩
      split
      · rfl
      · apply option_bind_const_none; intro p4
        rcases p4 with ⟨vout, bs4⟩
        apply option_bind_const_none; intro p5
        rcases p5 with ⟨vin', bs5⟩
        rfl

/-- Soundness bounds enforced by `unserializeTransactionWithParams`: every decoded transaction
    respects `MAX_INPUTS_PER_BLOCK`, `MAX_OUTPUTS_PER_BLOCK`, and (when `rejectEmpty = true`)
    has non-empty `vin` and `vout`. -/
theorem unserializeTransactionWithParams_bounds (bs rest : List UInt8)
    (allowWitness rejectEmpty : Bool) (tx : Transaction)
    (h : unserializeTransactionWithParams bs allowWitness rejectEmpty = some (tx, rest)) :
    tx.vin.length ≤ MAX_INPUTS_PER_BLOCK ∧
    tx.vout.length ≤ MAX_OUTPUTS_PER_BLOCK ∧
    (rejectEmpty = true → tx.vin.length > 0 ∧ tx.vout.length > 0) := by
  unfold unserializeTransactionWithParams at h
  cases h1 : readUInt32LE bs with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨version, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : readTxFlagsAndInCount bs1 allowWitness with
    | none => simp [h2] at h
    | some p2 =>
      rcases p2 with ⟨flags, nIn, bs2⟩
      simp only [h2, Option.bind_some] at h
      split at h
      · cases h
      · next hleIn =>
        split at h
        · cases h
        · next hneIn =>
          cases h3 : readList nIn.toNat unserializeTxIn bs2 with
          | none => simp [h3] at h
          | some p3 =>
            rcases p3 with ⟨vin, bs3⟩
            simp only [h3, Option.bind_some] at h
            have hvinLen : vin.length = nIn.toNat := readList_length _ _ _ _ h3
            cases h4 : readTxOutCount nIn flags allowWitness bs3 with
            | none => simp [h4] at h
            | some p4 =>
              rcases p4 with ⟨nOut, bs4⟩
              simp only [h4, Option.bind_some] at h
              split at h
              · cases h
              · next hleOut =>
                split at h
                · cases h
                · next hneOut =>
                  cases h5 : readList nOut.toNat unserializeTxOut bs4 with
                  | none => simp [h5] at h
                  | some p5 =>
                    rcases p5 with ⟨vout, bs5⟩
                    simp only [h5, Option.bind_some] at h
                    have hvoutLen : vout.length = nOut.toNat := readList_length _ _ _ _ h5
                    cases h6 : readTxWitnessSection vin flags allowWitness bs5 with
                    | none => simp [h6] at h
                    | some p6 =>
                      rcases p6 with ⟨vin', bs6⟩
                      simp only [h6, Option.bind_some] at h
                      have hvin'Len : vin'.length = vin.length := by
                        unfold readTxWitnessSection at h6
                        split at h6
                        · cases hw : readList vin.length unserializeWitness bs5 with
                          | none => simp [hw] at h6
                          | some pw =>
                            simp only [hw, Option.bind_eq_bind, Option.bind_some] at h6
                            split at h6
                            · cases h6
                            · cases h6; exact attachWitnesses_length vin pw.1
                        · cases h6; rfl
                      split at h
                      · cases h
                      · cases h7 : readUInt32LE bs6 with
                        | none => simp [h7] at h
                        | some p7 =>
                          rcases p7 with ⟨lockTime, bs7⟩
                          simp only [h7, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          have hInBound : nIn.toNat ≤ MAX_INPUTS_PER_BLOCK := by
                            have : ¬ (MAX_INPUTS_PER_BLOCK.toUInt64.toNat < nIn.toNat) :=
                              fun hlt => hleIn (UInt64.lt_iff_toNat_lt.mpr hlt)
                            rw [max_inputs_toUInt64_toNat] at this; omega
                          have hOutBound : nOut.toNat ≤ MAX_OUTPUTS_PER_BLOCK := by
                            have : ¬ (MAX_OUTPUTS_PER_BLOCK.toUInt64.toNat < nOut.toNat) :=
                              fun hlt => hleOut (UInt64.lt_iff_toNat_lt.mpr hlt)
                            rw [max_outputs_toUInt64_toNat] at this; omega
                          refine ⟨by simp only; omega, by simp only; omega, ?_⟩
                          intro hre
                          subst hre
                          simp only [Bool.and_true, beq_iff_eq] at hneIn hneOut
                          have hInPos : nIn.toNat > 0 := by
                            cases h0 : nIn.toNat with
                            | zero =>
                              exfalso; apply hneIn; apply UInt64.toNat_inj.mp; exact h0
                            | succ k => omega
                          have hOutPos : nOut.toNat > 0 := by
                            cases h0 : nOut.toNat with
                            | zero =>
                              exfalso; apply hneOut; apply UInt64.toNat_inj.mp; exact h0
                            | succ k => omega
                          simp only; omega

/-- Rejecting more than `MAX_INPUTS_PER_BLOCK` claimed inputs immediately (`primitives/transaction.h:236`). -/
theorem unserialize_rejects_too_many_inputs (ver : UInt32) (nIn : Nat) (rest : List UInt8)
    (allowWitness rejectEmpty : Bool)
    (hgt : nIn > MAX_INPUTS_PER_BLOCK) (hle : nIn ≤ MAX_SIZE) :
    unserializeTransactionWithParams (le32bytes ver ++ encode nIn ++ rest) allowWitness rejectEmpty =
      none := by
  unfold unserializeTransactionWithParams readTxFlagsAndInCount
  rw [List.append_assoc, readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCompactSize_encode nIn rest hle]
  simp only [Option.bind_some]
  have hnat : (UInt64.ofNat nIn).toNat = nIn := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_SIZE at hle; omega)
  have hne0 : (UInt64.ofNat nIn == 0) = false := by
    apply beq_false_of_ne
    intro heq
    have : (UInt64.ofNat nIn).toNat = 0 := by rw [heq]; rfl
    unfold MAX_INPUTS_PER_BLOCK MAX_BLOCK_WEIGHT MIN_WEIGHT_PER_TXIN WITNESS_SCALE_FACTOR at hgt
    omega
  have hgt64 : UInt64.ofNat nIn > MAX_INPUTS_PER_BLOCK.toUInt64 := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_inputs_toUInt64_toNat, hnat]
    exact hgt
  simp [hne0, hgt64]

/-- Rejecting more than `MAX_OUTPUTS_PER_BLOCK` claimed outputs immediately (`primitives/transaction.h:247`). -/
theorem unserialize_rejects_too_many_outputs (tx : Transaction) (nOut : Nat) (rest : List UInt8)
    (allowWitness rejectEmpty : Bool) (hwf : tx.WellFormed)
    (hgt : nOut > MAX_OUTPUTS_PER_BLOCK) (hle : nOut ≤ MAX_SIZE) :
    unserializeTransactionWithParams
      (le32bytes tx.version ++ encode tx.vin.length ++ serializeList serializeTxIn tx.vin ++
        encode nOut ++ rest)
      allowWitness rejectEmpty = none := by
  rcases hwf with ⟨hvinPos, hvinMax, _, hvinWf, _⟩
  have hvinSize : tx.vin.length ≤ MAX_SIZE := Nat.le_trans hvinMax max_inputs_le_max_size
  have hvinNat : (UInt64.ofNat tx.vin.length).toNat = tx.vin.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_SIZE at hvinSize; omega)
  have hvinNotGt : ¬ (UInt64.ofNat tx.vin.length > MAX_INPUTS_PER_BLOCK.toUInt64) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_inputs_toUInt64_toNat, hvinNat]; omega
  have hvinNe0 : (UInt64.ofNat tx.vin.length == 0) = false := by
    apply beq_false_of_ne; intro heq
    have : (UInt64.ofNat tx.vin.length).toNat = 0 := by rw [heq]; rfl
    omega
  unfold unserializeTransactionWithParams readTxFlagsAndInCount readTxOutCount
  simp only [List.append_assoc]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCompactSize_encode tx.vin.length _ hvinSize]
  simp only [Option.bind_some, hvinNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    hvinNotGt, hvinNat]
  rw [readList_serializeList_map unserializeTxIn_roundtrip tx.vin _ hvinWf]
  simp only [Option.bind_some]
  rw [readCompactSize_encode nOut rest hle]
  simp only [Option.bind_some]
  have houtNat : (UInt64.ofNat nOut).toNat = nOut := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold MAX_SIZE at hle; omega)
  have houtGt : UInt64.ofNat nOut > MAX_OUTPUTS_PER_BLOCK.toUInt64 := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_outputs_toUInt64_toNat, houtNat]
    exact hgt
  simp [houtGt]

/-- When `rejectEmpty = true`, a transaction with 0 inputs is rejected (`primitives/transaction.h:237`). -/
theorem unserialize_rejects_empty_vin_when_rejectEmpty (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    unserializeTransactionWithParams (b0 :: b1 :: b2 :: b3 :: 0x00 :: rest) false true = none := by
  unfold unserializeTransactionWithParams readTxFlagsAndInCount
  have hread4 : readUInt32LE (b0 :: b1 :: b2 :: b3 :: 0x00 :: rest) =
      some (le32 [b0, b1, b2, b3], 0x00 :: rest) := by
    unfold readUInt32LE readBytes; simp
  have hcs0 : Common.CompactSize.readCompactSize (0x00 :: rest) true = some (0, rest) := by
    unfold Common.CompactSize.readCompactSize readBytes; simp
  have hgtIn : ¬ ((0 : UInt64) > MAX_INPUTS_PER_BLOCK.toUInt64) := by decide
  simp [hread4, hcs0, hgtIn]

/-- When `rejectEmpty = true`, the `0x00 0x00` empty-transaction encoding in witness mode is rejected (`primitives/transaction.h:237`). -/
theorem unserialize_rejects_empty_tx_withWitness_rejectEmpty (b0 b1 b2 b3 : UInt8) (rest : List UInt8) :
    unserializeTransactionWithParams (b0 :: b1 :: b2 :: b3 :: 0x00 :: 0x00 :: rest) true true = none := by
  unfold unserializeTransactionWithParams readTxFlagsAndInCount
  have hread4 : readUInt32LE (b0 :: b1 :: b2 :: b3 :: 0x00 :: 0x00 :: rest) =
      some (le32 [b0, b1, b2, b3], 0x00 :: 0x00 :: rest) := by
    unfold readUInt32LE readBytes; simp
  have hcs0 : Common.CompactSize.readCompactSize (0x00 :: 0x00 :: rest) true = some (0, 0x00 :: rest) := by
    unfold Common.CompactSize.readCompactSize readBytes; simp
  have hflag0 : readBytes (0x00 :: rest) 1 = some ([0x00], rest) := by
    unfold readBytes; simp
  have hgtIn : ¬ ((0 : UInt64) > MAX_INPUTS_PER_BLOCK.toUInt64) := by decide
  simp [hread4, hcs0, hflag0, hgtIn]

/-- When `rejectEmpty = true`, any transaction with 0 outputs is rejected (`primitives/transaction.h:248`). -/
theorem unserialize_rejects_empty_vout_when_rejectEmpty (tx : Transaction) (rest : List UInt8)
    (allowWitness : Bool) (hwf : tx.WellFormed) (hempty : tx.vout = []) :
    unserializeTransactionWithParams (serializeTransaction tx allowWitness ++ rest) allowWitness true =
      none := by
  cases h : unserializeTransactionWithParams (serializeTransaction tx allowWitness ++ rest) allowWitness true with
  | none => rfl
  | some p =>
    exfalso
    rcases p with ⟨tx', rest'⟩
    have hbounds := unserializeTransactionWithParams_bounds _ _ _ _ _ h
    rcases hwf with ⟨hvinPos, hvinMax, _, hvinWf, _⟩
    have hvinSize : tx.vin.length ≤ MAX_SIZE := Nat.le_trans hvinMax max_inputs_le_max_size
    have hvinNat : (UInt64.ofNat tx.vin.length).toNat = tx.vin.length := by
      rw [UInt64.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by unfold MAX_SIZE at hvinSize; omega)
    have hvinNotGt : ¬ (UInt64.ofNat tx.vin.length > MAX_INPUTS_PER_BLOCK.toUInt64) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, max_inputs_toUInt64_toNat, hvinNat]; omega
    have hvinNe0 : (UInt64.ofNat tx.vin.length == 0) = false := by
      apply beq_false_of_ne; intro heq
      have : (UInt64.ofNat tx.vin.length).toNat = 0 := by rw [heq]; rfl
      omega
    have hgtOut0 : ¬ ((0 : UInt64) > MAX_OUTPUTS_PER_BLOCK.toUInt64) := by decide
    unfold serializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount readTxOutCount at h
    by_cases hw : (allowWitness && tx.hasWitness) = true
    · have ⟨haw, htxw⟩ := Bool.and_eq_true_iff.mp hw
      subst haw
      simp only [Bool.true_and, htxw, ↓reduceIte, List.append_assoc, List.cons_append,
        List.nil_append, hempty, List.length_nil] at h
      rw [readUInt32LE_le32bytes] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      have hcs0 : ∀ tl, Common.CompactSize.readCompactSize (0x00 :: tl) true = some (0, tl) := by
        intro tl; unfold Common.CompactSize.readCompactSize readBytes; simp
      have hflag1 : ∀ tl, readBytes (0x01 :: tl) 1 = some ([0x01], tl) := by
        intro tl; unfold readBytes; simp
      have h1ne0 : ((1 : UInt8) != 0) = true := by decide
      rw [hcs0] at h
      simp only [Option.bind_some, beq_self_eq_true, Bool.and_self, ↓reduceIte, hflag1,
        List.headD_cons, h1ne0] at h
      rw [readCompactSize_encode tx.vin.length _ hvinSize] at h
      simp only [Option.bind_some, hvinNotGt, hvinNe0, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, hvinNat] at h
      rw [readList_serializeList_map unserializeTxIn_roundtrip tx.vin _ hvinWf] at h
      simp only [Option.bind_some] at h
      rw [readCompactSize_encode 0 _ (by decide)] at h
      simp [hgtOut0] at h
    · have hwfBool : (allowWitness && tx.hasWitness) = false := Bool.eq_false_iff.mpr hw
      simp only [hwfBool, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc,
        hempty, List.length_nil] at h
      rw [readUInt32LE_le32bytes] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      rw [readCompactSize_encode tx.vin.length _ hvinSize] at h
      simp only [Option.bind_some, hvinNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hvinNotGt, hvinNat] at h
      rw [readList_serializeList_map unserializeTxIn_roundtrip tx.vin _ hvinWf] at h
      simp only [Option.bind_some] at h
      rw [readCompactSize_encode 0 _ (by decide)] at h
      simp [hgtOut0] at h

theorem serializeTransaction_length_ge (tx : Transaction) :
    (serializeTransaction tx false).length ≤ (serializeTransaction tx true).length := by
  unfold serializeTransaction
  by_cases hw : tx.hasWitness = true
  · simp [hw]
    omega
  · have hwf : tx.hasWitness = false := Bool.eq_false_iff.mpr hw
    simp [hwf]

theorem serializeTransaction_eq_of_noWitness (tx : Transaction) (h : tx.hasWitness = false) :
    serializeTransaction tx true = serializeTransaction tx false := by
  unfold serializeTransaction
  simp [h]

/-- Transaction weight is always at least `4 * base_size`. -/
theorem tx_weight_ge_4x_base (tx : Transaction) :
    getTransactionWeight tx ≥ 4 * (serializeTransaction tx false).length := by
  unfold getTransactionWeight
  have h := serializeTransaction_length_ge tx
  omega

/-- For transactions without witness data, weight equals exactly `4 * base_size`. -/
theorem tx_weight_eq_4x_base_of_noWitness (tx : Transaction) (h : tx.hasWitness = false) :
    getTransactionWeight tx = 4 * (serializeTransaction tx false).length := by
  unfold getTransactionWeight
  rw [serializeTransaction_eq_of_noWitness tx h]
  omega

/-- Legacy (`allowWitness = false`) roundtrip with `TransactionSerParams` recovers `stripWitness tx`. -/
theorem tx_roundtrip_withParams_noWitness_strip (tx : Transaction) (rest : List UInt8)
    (rejectEmpty : Bool) (hwf : tx.WellFormed)
    (hnonEmptyOut : rejectEmpty = true → tx.vout.length > 0) :
    unserializeTransactionWithParams (serializeTransaction tx false ++ rest) false rejectEmpty =
      some (stripWitness tx, rest) := by
  rcases hwf with ⟨hvinPos, hvinMax, hvoutMax, hvinWf, hvoutWf⟩
  have hvinLen : tx.vin.length ≤ MAX_SIZE := Nat.le_trans hvinMax max_inputs_le_max_size
  have hvoutLen : tx.vout.length ≤ MAX_SIZE := Nat.le_trans hvoutMax max_outputs_le_max_size
  have hvinNat : (UInt64.ofNat tx.vin.length).toNat = tx.vin.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hvinLen; omega)
  have hvoutNat : (UInt64.ofNat tx.vout.length).toNat = tx.vout.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hvoutLen; omega)
  have hvinNotGt : ¬ (UInt64.ofNat tx.vin.length > MAX_INPUTS_PER_BLOCK.toUInt64) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_inputs_toUInt64_toNat, hvinNat]; omega
  have hvoutNotGt : ¬ (UInt64.ofNat tx.vout.length > MAX_OUTPUTS_PER_BLOCK.toUInt64) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_outputs_toUInt64_toNat, hvoutNat]; omega
  have hvinNe0 : (UInt64.ofNat tx.vin.length == 0) = false := by
    apply beq_false_of_ne; intro heq
    have : (UInt64.ofNat tx.vin.length).toNat = 0 := by rw [heq]; rfl
    omega
  have hvoutGuard : (UInt64.ofNat tx.vout.length == 0 && rejectEmpty) = false := by
    cases rejectEmpty with
    | false => simp
    | true =>
      have hpos := hnonEmptyOut rfl
      simp only [Bool.and_true]
      apply beq_false_of_ne; intro heq
      have : (UInt64.ofNat tx.vout.length).toNat = 0 := by rw [heq]; rfl
      omega
  unfold serializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount
    readTxOutCount readTxWitnessSection
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
  rw [readUInt32LE_le32bytes]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCompactSize_encode tx.vin.length _ hvinLen]
  simp only [Option.bind_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    hvinNotGt, hvinNe0, Bool.false_and, hvinNat]
  rw [readList_serializeList_map unserializeTxIn_roundtrip tx.vin _ hvinWf]
  simp only [Option.bind_some]
  rw [readCompactSize_encode tx.vout.length _ hvoutLen]
  simp only [Option.bind_some, hvoutNotGt, hvoutGuard, Bool.false_eq_true, ↓reduceIte, hvoutNat]
  rw [readList_serializeList unserializeTxOut_roundtrip tx.vout _ hvoutWf]
  simp only [Option.bind_some]
  have hflag0 : (((0 : UInt8) &&& ~~~1) != 0) = false := by decide
  simp only [hflag0, Bool.false_eq_true, ↓reduceIte]
  rw [readUInt32LE_le32bytes]
  simp [stripWitness]

/-- Legacy (`allowWitness = false`) roundtrip recovers `stripWitness tx`. -/
theorem tx_roundtrip_noWitness_strip (tx : Transaction) (rest : List UInt8)
    (hwf : tx.WellFormed) :
    unserializeTransaction (serializeTransaction tx false ++ rest) false =
      some (stripWitness tx, rest) :=
  tx_roundtrip_withParams_noWitness_strip tx rest false hwf (fun h => by cases h)

/-- Legacy (`allowWitness = false`) exact roundtrip with `TransactionSerParams` for witness-free
    well-formed transactions. -/
theorem tx_roundtrip_withParams_noWitness (tx : Transaction) (rest : List UInt8)
    (rejectEmpty : Bool) (hwf : tx.WellFormed) (hnowit : tx.hasWitness = false)
    (hnonEmptyOut : rejectEmpty = true → tx.vout.length > 0) :
    unserializeTransactionWithParams (serializeTransaction tx false ++ rest) false rejectEmpty =
      some (tx, rest) := by
  rw [tx_roundtrip_withParams_noWitness_strip tx rest rejectEmpty hwf hnonEmptyOut]
  congr 2
  unfold stripWitness
  cases tx with
  | mk version vin vout lockTime =>
    simp only [Transaction.mk.injEq, true_and, and_true]
    exact map_strip_eq_self_of_noWitness vin hnowit

/-- Legacy (`allowWitness = false`) exact roundtrip for witness-free well-formed transactions. -/
theorem tx_roundtrip_noWitness (tx : Transaction) (rest : List UInt8)
    (hwf : tx.WellFormed) (hnowit : tx.hasWitness = false) :
    unserializeTransaction (serializeTransaction tx false ++ rest) false = some (tx, rest) :=
  tx_roundtrip_withParams_noWitness tx rest false hwf hnowit (fun h => by cases h)

/-- Extended (`allowWitness = true`) exact roundtrip with `TransactionSerParams` for all
    well-formed transactions (both SegWit and non-SegWit). -/
theorem tx_roundtrip_withParams_withWitness (tx : Transaction) (rest : List UInt8)
    (rejectEmpty : Bool) (hwf : tx.WellFormed)
    (hnonEmptyOut : rejectEmpty = true → tx.vout.length > 0) :
    unserializeTransactionWithParams (serializeTransaction tx true ++ rest) true rejectEmpty =
      some (tx, rest) := by
  rcases hwf with ⟨hvinPos, hvinMax, hvoutMax, hvinWf, hvoutWf⟩
  have hvinLen : tx.vin.length ≤ MAX_SIZE := Nat.le_trans hvinMax max_inputs_le_max_size
  have hvoutLen : tx.vout.length ≤ MAX_SIZE := Nat.le_trans hvoutMax max_outputs_le_max_size
  have hvinNat : (UInt64.ofNat tx.vin.length).toNat = tx.vin.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hvinLen; omega)
  have hvoutNat : (UInt64.ofNat tx.vout.length).toNat = tx.vout.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hvoutLen; omega)
  have hvinNotGt : ¬ (UInt64.ofNat tx.vin.length > MAX_INPUTS_PER_BLOCK.toUInt64) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_inputs_toUInt64_toNat, hvinNat]; omega
  have hvoutNotGt : ¬ (UInt64.ofNat tx.vout.length > MAX_OUTPUTS_PER_BLOCK.toUInt64) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, max_outputs_toUInt64_toNat, hvoutNat]; omega
  have hvinNe0 : (UInt64.ofNat tx.vin.length == 0) = false := by
    apply beq_false_of_ne; intro heq
    have : (UInt64.ofNat tx.vin.length).toNat = 0 := by rw [heq]; rfl
    omega
  have hvoutGuard : (UInt64.ofNat tx.vout.length == 0 && rejectEmpty) = false := by
    cases rejectEmpty with
    | false => simp
    | true =>
      have hpos := hnonEmptyOut rfl
      simp only [Bool.and_true]
      apply beq_false_of_ne; intro heq
      have : (UInt64.ofNat tx.vout.length).toNat = 0 := by rw [heq]; rfl
      omega
  by_cases hw : tx.hasWitness = true
  · unfold serializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount
      readTxOutCount readTxWitnessSection
    simp only [Bool.true_and, hw, ↓reduceIte, List.append_assoc]
    rw [readUInt32LE_le32bytes]
    simp only [Option.bind_eq_bind, Option.bind_some, List.cons_append, List.nil_append]
    have hcs0 : ∀ tl, Common.CompactSize.readCompactSize (0x00 :: tl) true = some (0, tl) := by
      intro tl; unfold Common.CompactSize.readCompactSize readBytes; simp
    rw [hcs0]
    simp only [Option.bind_some, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    have hflag1 : ∀ tl, readBytes (0x01 :: tl) 1 = some ([0x01], tl) := by
      intro tl; unfold readBytes; simp
    rw [hflag1]
    simp only [Option.bind_some, List.headD_cons]
    have h1ne0 : ((1 : UInt8) != 0) = true := by decide
    simp only [h1ne0, ↓reduceIte]
    rw [readCompactSize_encode tx.vin.length _ hvinLen]
    simp only [Option.bind_some, hvinNotGt, hvinNe0, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, hvinNat]
    rw [readList_serializeList_map unserializeTxIn_roundtrip tx.vin _ hvinWf]
    simp only [Option.bind_some]
    rw [readCompactSize_encode tx.vout.length _ hvoutLen]
    simp only [Option.bind_some, hvoutNotGt, hvoutGuard, Bool.false_eq_true, ↓reduceIte, hvoutNat]
    rw [readList_serializeList unserializeTxOut_roundtrip tx.vout _ hvoutWf]
    simp only [Option.bind_some]
    have hbit0 : (((1 : UInt8) &&& 1) != 0) = true := by decide
    have hother : (((1 : UInt8) &&& ~~~1) != 0) = false := by decide
    simp only [hbit0, Bool.and_self, ↓reduceIte, List.length_map]
    have hwitList :
        readList tx.vin.length unserializeWitness
          (serializeList (fun inp => serializeWitness inp.witness) tx.vin ++
            (le32bytes tx.lockTime ++ rest)) =
        some (tx.vin.map (·.witness), le32bytes tx.lockTime ++ rest) := by
      apply readList_serializeList_map (P := TxIn.WellFormed)
      · intro inp r hinp
        exact unserializeWitness_roundtrip inp.witness r hinp.2.2.1 hinp.2.2.2
      · exact hvinWf
    rw [hwitList]
    simp only [Option.bind_some, attachWitnesses_restore]
    have hhas : tx.vin.any (fun inp => !inp.witness.isEmpty) = true := hw
    simp only [hhas, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some, hother]
    rw [readUInt32LE_le32bytes]
    simp
  · have hwfBool : tx.hasWitness = false := Bool.eq_false_iff.mpr hw
    unfold serializeTransaction unserializeTransactionWithParams readTxFlagsAndInCount
      readTxOutCount readTxWitnessSection
    simp only [Bool.true_and, hwfBool, Bool.false_eq_true, ↓reduceIte, List.nil_append,
      List.append_assoc]
    rw [readUInt32LE_le32bytes]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [readCompactSize_encode tx.vin.length _ hvinLen]
    simp only [Option.bind_some, hvinNe0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      hvinNotGt, hvinNat]
    rw [readList_serializeList_map unserializeTxIn_roundtrip tx.vin _ hvinWf]
    simp only [Option.bind_some]
    rw [readCompactSize_encode tx.vout.length _ hvoutLen]
    simp only [Option.bind_some, hvoutNotGt, hvoutGuard, Bool.false_eq_true, ↓reduceIte, hvoutNat]
    rw [readList_serializeList unserializeTxOut_roundtrip tx.vout _ hvoutWf]
    simp only [Option.bind_some]
    have hbit0 : (((0 : UInt8) &&& 1) != 0) = false := by decide
    have hother : (((0 : UInt8) &&& ~~~1) != 0) = false := by decide
    simp only [hbit0, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Option.bind_some, hother]
    rw [readUInt32LE_le32bytes]
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
    cases tx with
    | mk version vin vout lockTime =>
      simp only [Transaction.mk.injEq, true_and, and_true]
      exact map_strip_eq_self_of_noWitness vin hwfBool

/-- Extended (`allowWitness = true`) exact roundtrip for all well-formed transactions
    (both SegWit and non-SegWit). -/
theorem tx_roundtrip_withWitness (tx : Transaction) (rest : List UInt8)
    (hwf : tx.WellFormed) :
    unserializeTransaction (serializeTransaction tx true ++ rest) true = some (tx, rest) :=
  tx_roundtrip_withParams_withWitness tx rest false hwf (fun h => by cases h)

/-- Canonical wire encoding uniqueness for legacy (`allowWitness = false`) transaction
    deserialization under any `rejectEmpty` setting. -/
theorem tx_canonical_noWitness (bs rest : List UInt8) (rejectEmpty : Bool) (tx : Transaction)
    (h : unserializeTransactionWithParams bs false rejectEmpty = some (tx, rest)) :
    bs = serializeTransaction tx false ++ rest := by
  unfold unserializeTransactionWithParams readTxFlagsAndInCount readTxOutCount readTxWitnessSection at h
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
  cases hver : readUInt32LE bs with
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
      · split at h
        · cases h
        · cases hvin : readList nIn.toNat unserializeTxIn bs2 with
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
              · split at h
                · cases h
                · cases hvout : readList nOut.toNat unserializeTxOut bs4 with
                  | none => simp [hvout] at h
                  | some p5 =>
                    rcases p5 with ⟨vout, bs5⟩
                    simp only [hvout, Option.bind_some] at h
                    have hflag0 : (((0 : UInt8) &&& ~~~1) != 0) = false := by decide
                    simp only [hflag0, Bool.false_eq_true, ↓reduceIte] at h
                    cases hlt : readUInt32LE bs5 with
                    | none => simp [hlt] at h
                    | some p6 =>
                      rcases p6 with ⟨lockTime, bs6⟩
                      simp only [hlt, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hbs := readUInt32LE_some hver
                      have hbs1 := common_readCompactSize_canonical hnin
                      rcases readList_canonical (fun _ _ _ => unserializeTxIn_canonical)
                        nIn.toNat bs2 vin bs3 hvin with ⟨hvinLen, hbs2, _⟩
                      have hbs3 := common_readCompactSize_canonical hnout
                      rcases readList_canonical
                        (fun _ _ _ hx => ⟨unserializeTxOut_canonical hx, trivial⟩)
                        nOut.toNat bs4 vout bs5 hvout with ⟨hvoutLen, hbs4, _⟩
                      have hbs5 := readUInt32LE_some hlt
                      unfold serializeTransaction
                      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.nil_append,
                        List.append_assoc]
                      rw [hbs, hbs1, hbs2, hbs3, hbs4, hbs5, ← hvinLen, ← hvoutLen]

/-- Canonical wire encoding uniqueness for SegWit-aware (`allowWitness = true`) transaction
    deserialization under any `rejectEmpty` setting: every accepted byte stream begins with
    the exact unique `serializeTransaction tx true` encoding. -/
theorem tx_canonical_withWitness (bs rest : List UInt8) (rejectEmpty : Bool) (tx : Transaction)
    (h : unserializeTransactionWithParams bs true rejectEmpty = some (tx, rest)) :
    bs = serializeTransaction tx true ++ rest := by
  unfold unserializeTransactionWithParams at h
  cases hver : readUInt32LE bs with
  | none => simp [hver] at h
  | some p1 =>
    rcases p1 with ⟨version, bs1⟩
    simp only [hver, Option.bind_eq_bind, Option.bind_some] at h
    cases hfl : readTxFlagsAndInCount bs1 true with
    | none => simp [hfl] at h
    | some p2 =>
      rcases p2 with ⟨flags, nIn, bs2⟩
      simp only [hfl, Option.bind_some] at h
      split at h
      · cases h
      · split at h
        · cases h
        · cases hvin : readList nIn.toNat unserializeTxIn bs2 with
          | none => simp [hvin] at h
          | some p3 =>
            rcases p3 with ⟨vin, bs3⟩
            simp only [hvin, Option.bind_some] at h
            rcases readList_canonical (fun _ _ _ => unserializeTxIn_canonical)
              nIn.toNat bs2 vin bs3 hvin with ⟨hvinLen, hbs2, hvinEmptyWit⟩
            cases hnout : readTxOutCount nIn flags true bs3 with
            | none => simp [hnout] at h
            | some p4 =>
              rcases p4 with ⟨nOut, bs4⟩
              simp only [hnout, Option.bind_some] at h
              split at h
              · cases h
              · split at h
                · cases h
                · cases hvout : readList nOut.toNat unserializeTxOut bs4 with
                  | none => simp [hvout] at h
                  | some p5 =>
                    rcases p5 with ⟨vout, bs5⟩
                    simp only [hvout, Option.bind_some] at h
                    rcases readList_canonical
                      (fun _ _ _ hx => ⟨unserializeTxOut_canonical hx, trivial⟩)
                      nOut.toNat bs4 vout bs5 hvout with ⟨hvoutLen, hbs4, _⟩
                    cases hwsec : readTxWitnessSection vin flags true bs5 with
                    | none => simp [hwsec] at h
                    | some p6 =>
                      rcases p6 with ⟨vin', bs6⟩
                      simp only [hwsec, Option.bind_some] at h
                      split at h
                      · cases h
                      · next hflagsValid =>
                        cases hlt : readUInt32LE bs6 with
                        | none => simp [hlt] at h
                        | some p7 =>
                          rcases p7 with ⟨lockTime, bs7⟩
                          simp only [hlt, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          have hbs := readUInt32LE_some hver
                          have hbs6 := readUInt32LE_some hlt
                          have hfl01 : flags = 0 ∨ flags = 1 := by
                            have hall : ∀ f : UInt8, (f &&& ~~~1 != 0) = false → f = 0 ∨ f = 1 := by decide
                            exact hall flags (Bool.eq_false_iff.mpr hflagsValid)
                          rcases hfl01 with rfl | rfl
                          · -- flags = 0: no witness section
                            have hbit0 : (((0 : UInt8) &&& 1) != 0) = false := by decide
                            unfold readTxWitnessSection at hwsec
                            simp only [hbit0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                              Option.some.injEq, Prod.mk.injEq] at hwsec
                            rcases hwsec with ⟨rfl, rfl⟩
                            have hnoWit : Transaction.hasWitness
                                { version, vin, vout, lockTime } = false :=
                              any_nonempty_witness_false_of_all_empty vin hvinEmptyWit
                            unfold readTxFlagsAndInCount at hfl
                            cases hcs0 : Common.CompactSize.readCompactSize bs1 true with
                            | none => simp [hcs0] at hfl
                            | some q0 =>
                              rcases q0 with ⟨nIn0, bs1a⟩
                              simp only [hcs0, Option.bind_eq_bind, Option.bind_some] at hfl
                              have hbs1 := common_readCompactSize_canonical hcs0
                              by_cases hn0 : nIn0 = 0
                              · subst hn0
                                simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hfl
                                cases hfb : readBytes bs1a 1 with
                                | none => simp [hfb] at hfl
                                | some qf =>
                                  rcases qf with ⟨fbytes, bs1b⟩
                                  simp only [hfb, Option.bind_some] at hfl
                                  rcases readBytes_some hfb with ⟨hbs1a, hflen⟩
                                  match fbytes, hflen with
                                  | [fb], _ =>
                                    simp only [List.headD_cons] at hfl
                                    by_cases hfb0 : fb = 0
                                    · subst hfb0
                                      have h0ne : ((0 : UInt8) != 0) = false := by decide
                                      simp only [h0ne, Bool.false_eq_true, ↓reduceIte,
                                        Option.some.injEq, Prod.mk.injEq] at hfl
                                      rcases hfl with ⟨_, rfl, rfl⟩
                                      unfold readTxOutCount at hnout
                                      simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte,
                                        Option.some.injEq, Prod.mk.injEq] at hnout
                                      rcases hnout with ⟨rfl, rfl⟩
                                      have hvinNil : vin = [] := List.eq_nil_of_length_eq_zero (by simpa using hvinLen)
                                      have hvoutNil : vout = [] := List.eq_nil_of_length_eq_zero (by simpa using hvoutLen)
                                      subst hvinNil; subst hvoutNil
                                      simp only [serializeList, List.nil_append] at hbs2 hbs4
                                      subst hbs2; subst hbs4
                                      unfold serializeTransaction
                                      simp only [Bool.true_and, hnoWit, Bool.false_eq_true,
                                        ↓reduceIte, List.length_nil, serializeList,
                                        List.append_nil, List.append_assoc]
                                      rw [hbs, hbs1, hbs1a, hbs6]
                                      simp [encode, Bytes.compactSize]
                                    · have hfbne : (fb != 0) = true := by simp [bne, beq_false_of_ne hfb0]
                                      simp only [hfbne, ↓reduceIte] at hfl
                                      cases hcs1 : Common.CompactSize.readCompactSize bs1b true with
                                      | none => simp [hcs1] at hfl
                                      | some q1 =>
                                        simp only [hcs1, Option.bind_some, Option.some.injEq,
                                          Prod.mk.injEq] at hfl
                                        exact absurd hfl.1 hfb0
                              · have hne0 : (nIn0 == 0) = false := beq_false_of_ne hn0
                                simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                                  Option.some.injEq, Prod.mk.injEq] at hfl
                                rcases hfl with ⟨_, rfl, rfl⟩
                                unfold readTxOutCount at hnout
                                simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hnout
                                have hbs3 := common_readCompactSize_canonical hnout
                                unfold serializeTransaction
                                simp only [Bool.true_and, hnoWit, Bool.false_eq_true, ↓reduceIte,
                                  List.nil_append, List.append_assoc]
                                rw [hbs, hbs1, hbs2, hbs3, hbs4, hbs6, ← hvinLen, ← hvoutLen]
                          · -- flags = 1: extended witness format
                            have h1eq0 : ((1 : UInt8) == 0) = false := by decide
                            have hbit0 : (((1 : UInt8) &&& 1) != 0) = true := by decide
                            unfold readTxOutCount at hnout
                            simp only [h1eq0, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hnout
                            have hbs3 := common_readCompactSize_canonical hnout
                            unfold readTxWitnessSection at hwsec
                            simp only [hbit0, Bool.and_self, ↓reduceIte] at hwsec
                            cases hwits : readList vin.length unserializeWitness bs5 with
                            | none => simp [hwits] at hwsec
                            | some qw =>
                              rcases qw with ⟨wits, bs5w⟩
                              simp only [hwits, Option.bind_eq_bind, Option.bind_some] at hwsec
                              split at hwsec
                              · cases hwsec
                              · next hhasWit =>
                                simp only [Option.some.injEq, Prod.mk.injEq] at hwsec
                                rcases hwsec with ⟨rfl, rfl⟩
                                have htxHasWit : Transaction.hasWitness
                                    { version, vin := attachWitnesses vin wits, vout, lockTime } = true := by
                                  unfold Transaction.hasWitness
                                  cases hb : (attachWitnesses vin wits).any (fun inp => !inp.witness.isEmpty)
                                  · exfalso; exact hhasWit (by simp [hb])
                                  · rfl
                                rcases readList_canonical
                                  (fun _ _ _ hx => ⟨unserializeWitness_canonical hx, trivial⟩)
                                  vin.length bs5 wits bs5w hwits with ⟨hwitsLen, hbs5, _⟩
                                unfold readTxFlagsAndInCount at hfl
                                cases hcs0 : Common.CompactSize.readCompactSize bs1 true with
                                | none => simp [hcs0] at hfl
                                | some q0 =>
                                  rcases q0 with ⟨nIn0, bs1a⟩
                                  simp only [hcs0, Option.bind_eq_bind, Option.bind_some] at hfl
                                  have hbs1 := common_readCompactSize_canonical hcs0
                                  by_cases hn0 : nIn0 = 0
                                  · subst hn0
                                    simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at hfl
                                    cases hfb : readBytes bs1a 1 with
                                    | none => simp [hfb] at hfl
                                    | some qf =>
                                      rcases qf with ⟨fbytes, bs1b⟩
                                      simp only [hfb, Option.bind_some] at hfl
                                      rcases readBytes_some hfb with ⟨hbs1a, hflen⟩
                                      match fbytes, hflen with
                                      | [fb], _ =>
                                        simp only [List.headD_cons] at hfl
                                        by_cases hfb0 : fb = 0
                                        · subst hfb0
                                          have h0ne : ((0 : UInt8) != 0) = false := by decide
                                          simp only [h0ne, Bool.false_eq_true, ↓reduceIte,
                                            Option.some.injEq, Prod.mk.injEq] at hfl
                                          exact absurd hfl.1 (by decide)
                                        · have hfbne : (fb != 0) = true := by simp [bne, beq_false_of_ne hfb0]
                                          simp only [hfbne, ↓reduceIte] at hfl
                                          cases hcs1 : Common.CompactSize.readCompactSize bs1b true with
                                          | none => simp [hcs1] at hfl
                                          | some q1 =>
                                            rcases q1 with ⟨nIn1, bs1c⟩
                                            simp only [hcs1, Option.bind_some, Option.some.injEq,
                                              Prod.mk.injEq] at hfl
                                            rcases hfl with ⟨rfl, rfl, rfl⟩
                                            have hbs1b := common_readCompactSize_canonical hcs1
                                            unfold serializeTransaction
                                            simp only [Bool.true_and, htxHasWit, ↓reduceIte,
                                              attachWitnesses_length,
                                              serializeList_txIn_attachWitnesses,
                                              serializeList_witness_attachWitnesses vin wits hwitsLen,
                                              List.append_assoc]
                                            rw [hbs, hbs1, hbs1a, hbs1b, hbs2, hbs3, hbs4, hbs5, hbs6,
                                              ← hvinLen, ← hvoutLen]
                                            simp [encode, Bytes.compactSize]
                                  · have hne0 : (nIn0 == 0) = false := beq_false_of_ne hn0
                                    simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                                      Option.some.injEq, Prod.mk.injEq] at hfl
                                    exact absurd hfl.1 (by decide)

end ConsensusSer
