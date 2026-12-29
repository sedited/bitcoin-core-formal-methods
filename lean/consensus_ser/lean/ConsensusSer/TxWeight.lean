import ConsensusSer.Types
import ConsensusSer.TxSer

namespace ConsensusSer

open Common.CompactSize (encode encodedLen encode_length_eq)

/-! ### Closed-form transaction weight (`lib/TxWeight.tla`) -/

def MAX_STANDARD_TX_WEIGHT : Nat := 400000

/-- `MinTxBaseBytes` in `lib/TxWeight.tla`. -/
def MIN_STANDARD_TX_NONWITNESS_SIZE : Nat := 65

/-- `CompactSizeLen` in `lib/TxWeight.tla`. -/
def compactSizeLen (n : Nat) : Nat :=
  if n < 253 then 1 else if n ≤ 65535 then 3 else 5

/-- `TxBaseBytes` in `lib/TxWeight.tla`. -/
def txBaseBytes (nin nout spk : Nat) : Nat :=
  8 + compactSizeLen nin + 41 * nin + compactSizeLen nout + (8 + compactSizeLen spk + spk) * nout

/-- `TxWeightOf` in `lib/TxWeight.tla`. -/
def txWeight (nin nout spk wit : Nat) : Nat :=
  4 * txBaseBytes nin nout spk + (if wit = 0 then 0 else 2 + wit)

/-- `WitnessFits` in `lib/TxWeight.tla`. -/
def witnessFits (nin wit : Nat) : Prop :=
  wit = 0 ∨ wit > nin

instance (nin wit : Nat) : Decidable (witnessFits nin wit) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Total length of the serialized witness stacks, 0 when the transaction has no witness. -/
def Transaction.witnessBytes (tx : Transaction) : Nat :=
  if tx.hasWitness then (serializeList (fun inp => serializeWitness inp.witness) tx.vin).length else 0

/-- A transaction with `nin` inputs with empty `scriptSig`, `nout` outputs with `spk` script bytes
    each and `wit` bytes of serialized witness stacks. -/
structure TxShape (tx : Transaction) (nin nout spk wit : Nat) : Prop where
  vin_length : tx.vin.length = nin
  vout_length : tx.vout.length = nout
  hash_length : ∀ inp ∈ tx.vin, inp.prevout.hash.length = 32
  scriptSig_nil : ∀ inp ∈ tx.vin, inp.scriptSig = []
  spk_length : ∀ out ∈ tx.vout, out.scriptPubKey.length = spk
  witness_length : tx.witnessBytes = wit

private theorem encode_length (n : Nat) (h : n < 2 ^ 32) : (encode n).length = compactSizeLen n := by
  rw [encode_length_eq]
  unfold encodedLen Bytes.compactSizeLen compactSizeLen
  repeat' split
  all_goals omega

private theorem encode_length_pos (n : Nat) : 1 ≤ (encode n).length := by
  rw [encode_length_eq]
  unfold encodedLen Bytes.compactSizeLen
  repeat' split
  all_goals omega

private theorem serBytes_length (bs : List UInt8) :
    (Bytes.serBytes bs).length = (encode bs.length).length + bs.length := by
  unfold Bytes.serBytes encode
  simp

private theorem serializeList_length_eq_mul {α : Type} {f : α → List UInt8} {k : Nat} :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length = k) → (serializeList f xs).length = k * xs.length
  | [], _ => by simp [serializeList]
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hrest := serializeList_length_eq_mul xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [serializeList, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    omega

private theorem txIn_length (inp : TxIn) (hh : inp.prevout.hash.length = 32)
    (hs : inp.scriptSig = []) : (serializeTxIn inp).length = 41 := by
  unfold serializeTxIn serializeOutPoint
  rw [hs]
  simp only [List.length_append, hh, serBytes_length, List.length_nil,
    encode_length 0 (by decide),
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  rfl

private theorem txOut_length (out : TxOut) :
    (serializeTxOut out).length =
      8 + (encode out.scriptPubKey.length).length + out.scriptPubKey.length := by
  unfold serializeTxOut
  simp only [List.length_append, serBytes_length,
    show ∀ x : UInt64, (Bytes.le64bytes x).length = 8 from fun _ => rfl]
  omega

private theorem serialized_length_noWitness (tx : Transaction) :
    (serializeTransaction tx false).length =
      8 + (encode tx.vin.length).length + (serializeList serializeTxIn tx.vin).length +
        (encode tx.vout.length).length + (serializeList serializeTxOut tx.vout).length := by
  unfold serializeTransaction
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_nil,
    show ∀ x : UInt32, (Bytes.le32bytes x).length = 4 from fun _ => rfl]
  omega

private theorem serializeWitness_length_ge (w : List (List UInt8)) :
    1 ≤ (serializeWitness w).length ∧ (w.isEmpty = false → 2 ≤ (serializeWitness w).length) := by
  have hc := encode_length_pos w.length
  unfold serializeWitness
  rw [List.length_append]
  refine ⟨by omega, ?_⟩
  cases w with
  | nil => simp
  | cons a as =>
    intro _
    have ha := encode_length_pos a.length
    simp only [serializeList, List.length_append, serBytes_length]
    omega

private theorem stacks_length_ge :
    ∀ vin : List TxIn,
      vin.length ≤ (serializeList (fun inp => serializeWitness inp.witness) vin).length ∧
      (vin.any (fun inp => !inp.witness.isEmpty) = true →
        vin.length < (serializeList (fun inp => serializeWitness inp.witness) vin).length)
  | [] => by simp [serializeList]
  | inp :: vin => by
    have ih := stacks_length_ge vin
    have hc := serializeWitness_length_ge inp.witness
    simp only [serializeList, List.length_append, List.length_cons, List.any_cons,
      Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨by omega, fun h => ?_⟩
    rcases h with h | h
    · have := hc.2 h
      omega
    · have := ih.2 h
      omega

private theorem hasWitness_bytes (tx : Transaction) (h : tx.hasWitness = true) :
    tx.vin.length < tx.witnessBytes := by
  unfold Transaction.witnessBytes
  rw [ite_eq_left h]
  exact (stacks_length_ge tx.vin).2 h

/-- The witness bytes of any transaction satisfy `WitnessFits`. -/
theorem witnessBytes_fits (tx : Transaction) : witnessFits tx.vin.length tx.witnessBytes := by
  cases h : tx.hasWitness with
  | true => exact Or.inr (hasWitness_bytes tx h)
  | false => exact Or.inl (by simp [Transaction.witnessBytes, h])

/-- Weight splits into four times the base size plus marker, flag and witness bytes. -/
theorem tx_weight_eq_base_add_witness (tx : Transaction) :
    getTransactionWeight tx = 4 * (serializeTransaction tx false).length +
      (if tx.witnessBytes = 0 then 0 else 2 + tx.witnessBytes) := by
  cases h : tx.hasWitness with
  | false =>
    rw [tx_weight_eq_4x_base_of_noWitness tx h]
    simp [Transaction.witnessBytes, h]
  | true =>
    have hpos := hasWitness_bytes tx h
    have hne : tx.witnessBytes ≠ 0 := by omega
    have hser : (serializeTransaction tx true).length =
        (serializeTransaction tx false).length + 2 + tx.witnessBytes := by
      unfold serializeTransaction Transaction.witnessBytes
      simp only [h, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        List.length_append, List.length_nil, List.length_cons]
      omega
    unfold getTransactionWeight
    simp only [hne, ↓reduceIte, hser]
    omega

private theorem shape_base_length {tx : Transaction} {nin nout spk wit : Nat}
    (hs : TxShape tx nin nout spk wit) :
    (serializeTransaction tx false).length =
      8 + (encode nin).length + 41 * nin + (encode nout).length +
        (8 + (encode spk).length + spk) * nout := by
  have hin := serializeList_length_eq_mul (f := serializeTxIn) tx.vin
    (fun inp hi => txIn_length inp (hs.hash_length inp hi) (hs.scriptSig_nil inp hi))
  have hout := serializeList_length_eq_mul (f := serializeTxOut)
    (k := 8 + (encode spk).length + spk) tx.vout
    (fun out ho => by rw [txOut_length, hs.spk_length out ho])
  rw [serialized_length_noWitness, hin, hout, hs.vin_length, hs.vout_length]

/-- The non-witness size equals `TxBaseBytes` for every transaction of the shape whose counts are
    below `2 ^ 32`. -/
theorem base_length_eq_txBaseBytes {tx : Transaction} {nin nout spk wit : Nat}
    (hs : TxShape tx nin nout spk wit)
    (hnin : nin < 2 ^ 32) (hnout : nout < 2 ^ 32) (hspk : spk < 2 ^ 32) :
    (serializeTransaction tx false).length = txBaseBytes nin nout spk := by
  rw [shape_base_length hs, encode_length nin hnin, encode_length nout hnout, encode_length spk hspk]
  rfl

/-- `getTransactionWeight` equals `TxWeight` for every transaction of the shape whose counts are
    below `2 ^ 32`. -/
theorem getTransactionWeight_eq_txWeight {tx : Transaction} {nin nout spk wit : Nat}
    (hs : TxShape tx nin nout spk wit)
    (hnin : nin < 2 ^ 32) (hnout : nout < 2 ^ 32) (hspk : spk < 2 ^ 32) :
    getTransactionWeight tx = txWeight nin nout spk wit := by
  rw [tx_weight_eq_base_add_witness, base_length_eq_txBaseBytes hs hnin hnout hspk, hs.witness_length]
  rfl

/-- Within `MAX_BLOCK_WEIGHT` the equality needs no range assumptions. -/
theorem getTransactionWeight_eq_txWeight_of_le {tx : Transaction} {nin nout spk wit : Nat}
    (hs : TxShape tx nin nout spk wit) (hw : getTransactionWeight tx ≤ MAX_BLOCK_WEIGHT) :
    getTransactionWeight tx = txWeight nin nout spk wit := by
  have hge := tx_weight_ge_4x_base tx
  have hbase := shape_base_length hs
  unfold MAX_BLOCK_WEIGHT at hw
  rcases Nat.eq_zero_or_pos nout with h0 | hpos
  · subst h0
    rw [tx_weight_eq_base_add_witness, hbase, hs.witness_length,
      encode_length nin (by omega), encode_length 0 (by decide)]
    simp [txWeight, txBaseBytes]
  · have h1 := Nat.mul_le_mul_left (8 + (encode spk).length + spk) hpos
    have h2 := Nat.mul_le_mul_right nout (show 1 ≤ 8 + (encode spk).length + spk by omega)
    exact getTransactionWeight_eq_txWeight hs (by omega) (by omega) (by omega)

private theorem compactSizeLen_mono {a b : Nat} (h : a ≤ b) :
    compactSizeLen a ≤ compactSizeLen b := by
  unfold compactSizeLen
  repeat' split
  all_goals omega

theorem txWeight_mono {nin nin' nout nout' spk spk' : Nat} (wit : Nat)
    (h1 : nin ≤ nin') (h2 : nout ≤ nout') (h3 : spk ≤ spk') :
    txWeight nin nout spk wit ≤ txWeight nin' nout' spk' wit := by
  have c1 := compactSizeLen_mono h1
  have c2 := compactSizeLen_mono h2
  have c3 := compactSizeLen_mono h3
  have hm : (8 + compactSizeLen spk + spk) * nout ≤ (8 + compactSizeLen spk' + spk') * nout' :=
    Nat.mul_le_mul (by omega) h2
  unfold txWeight txBaseBytes
  omega

theorem txWeight_ge_noWitness (nin nout spk wit : Nat) :
    txWeight nin nout spk 0 ≤ txWeight nin nout spk wit := by
  unfold txWeight
  simp

/-! ### Largest input and output counts under a weight limit -/

/-- Largest `n` with `compactSizeLen n + unit * n ≤ room`. -/
def maxCount (unit room : Nat) : Nat :=
  if 65536 ≤ (room - 5) / unit then (room - 5) / unit
  else if 253 ≤ (room - 3) / unit then min ((room - 3) / unit) 65535
  else min ((room - 1) / unit) 252

theorem maxCount_spec {unit room : Nat} (hu : 1 ≤ unit) (hr : 1 ≤ room) (n : Nat) :
    compactSizeLen n + unit * n ≤ room ↔ n ≤ maxCount unit room := by
  have key : ∀ m k, m ≤ k / unit ↔ unit * m ≤ k := fun m k => by
    rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]
  have m1 : ∀ a b, a ≤ b → unit * a ≤ unit * b := fun a b h => Nat.mul_le_mul_left unit h
  have k5 := key 65536 (room - 5)
  have k3 := key 253 (room - 3)
  have n5 := key n (room - 5)
  have n3 := key n (room - 3)
  have n1 := key n (room - 1)
  have b3 := key 65536 (room - 3)
  have b1 := key 253 (room - 1)
  have a1 := m1 n 252
  have a2 := m1 252 253 (by omega)
  have a3 := m1 253 n
  have a4 := m1 n 65535
  have a5 := m1 65535 65536 (by omega)
  have a6 := m1 65536 n
  have a7 := m1 253 65535 (by omega)
  have u1 : unit * 65536 = 65536 * unit := Nat.mul_comm ..
  have u2 : unit * 65535 = 65535 * unit := Nat.mul_comm ..
  have u3 : unit * 253 = 253 * unit := Nat.mul_comm ..
  have u4 : unit * 252 = 252 * unit := Nat.mul_comm ..
  unfold compactSizeLen maxCount
  repeat' split
  all_goals omega

/-- Largest `nin` with `txWeight nin nout spk wit ≤ limit`. -/
def maxInputs (limit nout spk wit : Nat) : Nat :=
  maxCount 41 ((limit - (if wit = 0 then 0 else 2 + wit)) / 4 -
    (8 + compactSizeLen nout + (8 + compactSizeLen spk + spk) * nout))

/-- Largest `nout` with `txWeight nin nout spk wit ≤ limit`. -/
def maxOutputs (limit nin spk wit : Nat) : Nat :=
  maxCount (8 + compactSizeLen spk + spk) ((limit - (if wit = 0 then 0 else 2 + wit)) / 4 -
    (8 + compactSizeLen nin + 41 * nin))

theorem txWeight_le_iff_le_maxInputs {limit nout spk wit : Nat}
    (hfeas : txWeight 0 nout spk wit ≤ limit) (nin : Nat) :
    txWeight nin nout spk wit ≤ limit ↔ nin ≤ maxInputs limit nout spk wit := by
  have h0 : compactSizeLen 0 = 1 := rfl
  unfold maxInputs
  unfold txWeight txBaseBytes at hfeas ⊢
  rw [h0] at hfeas
  generalize (if wit = 0 then 0 else 2 + wit) = w at hfeas ⊢
  generalize (8 + compactSizeLen spk + spk) * nout = o at hfeas ⊢
  rw [← maxCount_spec (by omega) (by omega)]
  omega

theorem txWeight_le_iff_le_maxOutputs {limit nin spk wit : Nat}
    (hfeas : txWeight nin 0 spk wit ≤ limit) (nout : Nat) :
    txWeight nin nout spk wit ≤ limit ↔ nout ≤ maxOutputs limit nin spk wit := by
  have h0 : compactSizeLen 0 = 1 := rfl
  unfold maxOutputs
  unfold txWeight txBaseBytes at hfeas ⊢
  rw [h0, Nat.mul_zero] at hfeas
  generalize (if wit = 0 then 0 else 2 + wit) = w at hfeas ⊢
  rw [← maxCount_spec (by omega) (by omega)]
  omega

/-- No choice of at least `nout₀` outputs, at least `spk₀` script bytes and any witness allows more
    than `maxInputs limit nout₀ spk₀ 0` inputs. -/
theorem nin_le_maxInputs {limit nin nout spk wit nout₀ spk₀ : Nat}
    (hnout : nout₀ ≤ nout) (hspk : spk₀ ≤ spk) (h : txWeight nin nout spk wit ≤ limit) :
    nin ≤ maxInputs limit nout₀ spk₀ 0 := by
  have h1 := txWeight_ge_noWitness nin nout spk wit
  have h2 := txWeight_mono 0 (Nat.le_refl nin) hnout hspk
  have h3 := txWeight_mono (spk := spk₀) 0 (Nat.zero_le nin) (Nat.le_refl nout₀) (Nat.le_refl _)
  exact (txWeight_le_iff_le_maxInputs (by omega) nin).mp (by omega)

/-- No choice of at least `nin₀` inputs, at least `spk₀` script bytes and any witness allows more
    than `maxOutputs limit nin₀ spk₀ 0` outputs. -/
theorem nout_le_maxOutputs {limit nin nout spk wit nin₀ spk₀ : Nat}
    (hnin : nin₀ ≤ nin) (hspk : spk₀ ≤ spk) (h : txWeight nin nout spk wit ≤ limit) :
    nout ≤ maxOutputs limit nin₀ spk₀ 0 := by
  have h1 := txWeight_ge_noWitness nin nout spk wit
  have h2 := txWeight_mono 0 hnin (Nat.le_refl nout) hspk
  have h3 := txWeight_mono (spk := spk₀) 0 (Nat.le_refl nin₀) (Nat.zero_le nout) (Nat.le_refl _)
  exact (txWeight_le_iff_le_maxOutputs (by omega) nout).mp (by omega)

/-! ### Every admissible point of the formula is a transaction -/

private theorem stack1_length (a : Nat) (ha : a < 2 ^ 32) :
    (serializeWitness [List.replicate a 0]).length = 1 + compactSizeLen a + a := by
  unfold serializeWitness
  simp only [serializeList, List.length_append, serBytes_length, List.length_replicate,
    encode_length a ha, List.length_cons, List.length_nil, encode_length (0 + 1) (by decide),
    show compactSizeLen (0 + 1) = 1 from rfl]
  omega

private theorem stack2_length (a : Nat) (ha : a < 2 ^ 32) :
    (serializeWitness [[0], List.replicate a 0]).length = 3 + compactSizeLen a + a := by
  unfold serializeWitness
  simp only [serializeList, List.length_append, serBytes_length, List.length_replicate,
    encode_length a ha, List.length_cons, List.length_nil, encode_length (0 + 1) (by decide),
    encode_length (0 + 1 + 1) (by decide),
    show compactSizeLen (0 + 1) = 1 from rfl, show compactSizeLen (0 + 1 + 1) = 1 from rfl]
  omega

private theorem exists_stack (w : Nat) (h2 : 2 ≤ w) (hw : w < 2 ^ 32) :
    ∃ s : List (List UInt8), s.isEmpty = false ∧ (serializeWitness s).length = w := by
  have one : ∀ a, a < 2 ^ 32 → 1 + compactSizeLen a + a = w →
      ∃ s : List (List UInt8), s.isEmpty = false ∧ (serializeWitness s).length = w :=
    fun a ha h => ⟨[List.replicate a 0], rfl, by rw [stack1_length a ha, h]⟩
  have two : ∀ a, a < 2 ^ 32 → 3 + compactSizeLen a + a = w →
      ∃ s : List (List UInt8), s.isEmpty = false ∧ (serializeWitness s).length = w :=
    fun a ha h => ⟨[[0], List.replicate a 0], rfl, by rw [stack2_length a ha, h]⟩
  unfold compactSizeLen at one two
  by_cases c1 : w ≤ 254
  · exact one (w - 2) (by omega) (by repeat' split
                                     all_goals omega)
  by_cases c2 : w ≤ 256
  · exact two (w - 4) (by omega) (by repeat' split
                                     all_goals omega)
  by_cases c3 : w ≤ 65539
  · exact one (w - 4) (by omega) (by repeat' split
                                     all_goals omega)
  by_cases c4 : w ≤ 65541
  · exact two (w - 6) (by omega) (by repeat' split
                                     all_goals omega)
  · exact one (w - 6) (by omega) (by repeat' split
                                     all_goals omega)

private def plainIn (w : List (List UInt8)) : TxIn :=
  { prevout := { hash := List.replicate 32 0, n := 0 }, scriptSig := [], nSequence := 0, witness := w }

private def plainTx (w : List (List UInt8)) (nin nout spk : Nat) : Transaction :=
  { version := 0
    vin := plainIn w :: List.replicate (nin - 1) (plainIn [])
    vout := List.replicate nout { nValue := 0, scriptPubKey := List.replicate spk 0 }
    lockTime := 0 }

private theorem plainTx_shape (w : List (List UInt8)) {nin : Nat} (nout spk : Nat) (h : 1 ≤ nin) :
    TxShape (plainTx w nin nout spk) nin nout spk (plainTx w nin nout spk).witnessBytes := by
  have hin : ∀ inp ∈ (plainTx w nin nout spk).vin, ∃ v, inp = plainIn v := by
    intro inp hi
    rcases List.mem_cons.mp hi with h1 | h1
    · exact ⟨w, h1⟩
    · exact ⟨[], List.eq_of_mem_replicate h1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp only [plainTx, List.length_cons, List.length_replicate]
    omega
  · simp [plainTx]
  · intro inp hi
    obtain ⟨v, rfl⟩ := hin inp hi
    simp [plainIn]
  · intro inp hi
    obtain ⟨v, rfl⟩ := hin inp hi
    rfl
  · intro out ho
    rw [List.eq_of_mem_replicate ho]
    simp

private theorem plainTx_witnessBytes_nil (nin nout spk : Nat) :
    (plainTx [] nin nout spk).witnessBytes = 0 := by
  have h : (plainTx [] nin nout spk).hasWitness = false := by
    simp [Transaction.hasWitness, plainTx, plainIn]
  simp [Transaction.witnessBytes, h]

private theorem plainTx_witnessBytes_cons (w : List (List UInt8)) (hw : w.isEmpty = false)
    (nin nout spk : Nat) :
    (plainTx w nin nout spk).witnessBytes = (serializeWitness w).length + (nin - 1) := by
  have h : (plainTx w nin nout spk).hasWitness = true := by
    simp [Transaction.hasWitness, plainTx, plainIn, hw]
  have hrest := serializeList_length_eq_mul (f := fun inp : TxIn => serializeWitness inp.witness)
    (k := 1) (List.replicate (nin - 1) (plainIn []))
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; rfl)
  rw [List.length_replicate, Nat.one_mul] at hrest
  unfold Transaction.witnessBytes
  rw [ite_eq_left h]
  simp only [plainTx, serializeList, List.length_append, hrest]
  rfl

/-- Every `nin ≥ 1`, `nout`, `spk` and every `wit < 2 ^ 32` admitted by `WitnessFits` is the shape of
    some transaction. -/
theorem txShape_exists {nin wit : Nat} (nout spk : Nat) (hnin : 1 ≤ nin)
    (hfit : witnessFits nin wit) (hwit : wit < 2 ^ 32) :
    ∃ tx, TxShape tx nin nout spk wit := by
  rcases hfit with h0 | hgt
  · subst h0
    have hs := plainTx_shape [] nout spk hnin
    rw [plainTx_witnessBytes_nil] at hs
    exact ⟨_, hs⟩
  · obtain ⟨w, hw, hlen⟩ := exists_stack (wit - (nin - 1)) (by omega) (by omega)
    have hs := plainTx_shape w nout spk hnin
    rw [plainTx_witnessBytes_cons w hw, hlen, Nat.sub_add_cancel (by omega)] at hs
    exact ⟨_, hs⟩

/-! ### Limits at `MAX_STANDARD_TX_WEIGHT` -/

/-- At least one input, at least one output, uniform non-empty output scripts, standard non-witness
    size and standard weight. -/
def StandardShape (tx : Transaction) : Prop :=
  ∃ nin nout spk wit, TxShape tx nin nout spk wit ∧ 1 ≤ nin ∧ 1 ≤ nout ∧ 1 ≤ spk ∧
    MIN_STANDARD_TX_NONWITNESS_SIZE ≤ (serializeTransaction tx false).length ∧
    getTransactionWeight tx ≤ MAX_STANDARD_TX_WEIGHT

private theorem standard_txWeight {tx : Transaction} {nin nout spk wit : Nat}
    (hs : TxShape tx nin nout spk wit) (hw : getTransactionWeight tx ≤ MAX_STANDARD_TX_WEIGHT) :
    txWeight nin nout spk wit ≤ MAX_STANDARD_TX_WEIGHT := by
  rw [← getTransactionWeight_eq_txWeight_of_le hs (Nat.le_trans hw (by decide))]
  exact hw

theorem standard_tx_inputs_le (tx : Transaction) (h : StandardShape tx) : tx.vin.length ≤ 2438 := by
  obtain ⟨nin, nout, spk, wit, hs, _, h2, h3, _, hw⟩ := h
  rw [hs.vin_length]
  exact Nat.le_trans (nin_le_maxInputs h2 h3 (standard_txWeight hs hw)) (by decide)

theorem standard_tx_outputs_le (tx : Transaction) (h : StandardShape tx) : tx.vout.length ≤ 9994 := by
  obtain ⟨nin, nout, spk, wit, hs, h1, _, h3, _, hw⟩ := h
  rw [hs.vout_length]
  exact Nat.le_trans (nout_le_maxOutputs h1 h3 (standard_txWeight hs hw)) (by decide)

theorem standard_tx_inputs_tight : ∃ tx, StandardShape tx ∧ tx.vin.length = 2438 := by
  obtain ⟨tx, hs⟩ := txShape_exists (nin := 2438) (wit := 0) 1 1 (by decide) (Or.inl rfl) (by decide)
  refine ⟨tx, ⟨2438, 1, 1, 0, hs, by decide, by decide, by decide, ?_, ?_⟩, hs.vin_length⟩
  · rw [base_length_eq_txBaseBytes hs (by decide) (by decide) (by decide)]
    decide
  · rw [getTransactionWeight_eq_txWeight hs (by decide) (by decide) (by decide)]
    decide

theorem standard_tx_outputs_tight : ∃ tx, StandardShape tx ∧ tx.vout.length = 9994 := by
  obtain ⟨tx, hs⟩ := txShape_exists (nin := 1) (wit := 0) 9994 1 (by decide) (Or.inl rfl) (by decide)
  refine ⟨tx, ⟨1, 9994, 1, 0, hs, by decide, by decide, by decide, ?_, ?_⟩, hs.vout_length⟩
  · rw [base_length_eq_txBaseBytes hs (by decide) (by decide) (by decide)]
    decide
  · rw [getTransactionWeight_eq_txWeight hs (by decide) (by decide) (by decide)]
    decide

end ConsensusSer
