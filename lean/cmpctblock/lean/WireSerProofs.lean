import ConsensusSer
import CmpctBlock
import SerCompose
import WireSer

namespace CmpctBlock

/-!
# BIP152 Compact Block Relay Wire Serialization Proofs

Formal proofs of wire serialization roundtrip, canonicality, strict monotonicity,
zero-overflow `DifferenceFormatter` decoding, and message size/count bounds for
BIP152 compact block relay messages (`WireSer.lean`), matching Bitcoin Core
`90895b370b` (`src/blockencodings.h`, `src/serialize.h`).
-/

/-! ### Auxiliary Lemmas -/

private theorem writeCompactSize_length_pos (n : UInt64) :
    (ConsensusSer.writeCompactSize n).length ≥ 1 := by
  unfold ConsensusSer.writeCompactSize
  split
  · simp
  · split
    · simp [Bytes.le16bytes]
    · split
      · simp [Bytes.le32bytes]
      · simp [Bytes.le64bytes]

private theorem serializeList_length_const {α : Type} {f : α → List UInt8} {k : Nat}
    (hf : ∀ x, (f x).length = k) (xs : List α) :
    (ConsensusSer.serializeList f xs).length = k * xs.length := by
  induction xs with
  | nil => simp [ConsensusSer.serializeList]
  | cons x xs ih =>
    simp only [ConsensusSer.serializeList, List.length_append, List.length_cons, hf, ih,
      Nat.mul_succ, Nat.add_comm]

private theorem readList_forall {α : Type} {g : List UInt8 → Option (α × List UInt8)} {P : α → Prop}
    (hg : ∀ bs x r, g bs = some (x, r) → P x) :
    ∀ (n : Nat) (bs : List UInt8) (xs : List α) (rest : List UInt8),
      ConsensusSer.readList n g bs = some (xs, rest) → ∀ x ∈ xs, P x
  | 0, _, _, _, h => by
    simp only [ConsensusSer.readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro _ hx
    cases hx
  | n + 1, bs, xs, rest, h => by
    unfold ConsensusSer.readList at h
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
        rcases h with ⟨rfl, _⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hg bs _ bs1 hx
        · exact readList_forall hg n bs1 xs' bs2 hxs y hy'

private theorem pairwise_uint16_length_le_shift :
    ∀ (idxs : List UInt16) (shift : Nat),
      shift ≤ 65536 →
      (∀ v ∈ idxs, shift ≤ v.toNat) →
      List.Pairwise (· < ·) idxs →
      idxs.length + shift ≤ 65536
  | [], shift, hshift, _, _ => by simp; omega
  | v :: rest, shift, _, hge, hp => by
    rcases List.pairwise_cons.mp hp with ⟨hrel, hprest⟩
    have hv_ge : shift ≤ v.toNat := hge v (List.mem_cons_self ..)
    have hv_lt : v.toNat < 65536 := v.toNat_lt
    have hrest_ge : ∀ u ∈ rest, v.toNat + 1 ≤ u.toNat := by
      intro u hu
      have hlt : v < u := hrel u hu
      have hltNat : v.toNat < u.toNat := UInt16.lt_iff_toNat_lt.mp hlt
      omega
    have ih := pairwise_uint16_length_le_shift rest (v.toNat + 1) (by omega) hrest_ge hprest
    simp only [List.length_cons]
    omega

private theorem pairwise_uint16_length_le (idxs : List UInt16)
    (hp : List.Pairwise (· < ·) idxs) :
    idxs.length ≤ 65536 := by
  have h := pairwise_uint16_length_le_shift idxs 0 (by omega) (fun _ _ => Nat.zero_le _) hp
  omega

private theorem pairwise_prefilled_length_le_shift :
    ∀ (ps : List WirePrefilledTx) (shift : Nat),
      shift ≤ 65536 →
      (∀ p ∈ ps, shift ≤ p.index.toNat) →
      List.Pairwise (fun a b => a.index < b.index) ps →
      ps.length + shift ≤ 65536
  | [], shift, hshift, _, _ => by simp; omega
  | p :: rest, shift, _, hge, hp => by
    rcases List.pairwise_cons.mp hp with ⟨hrel, hprest⟩
    have hp_ge : shift ≤ p.index.toNat := hge p (List.mem_cons_self ..)
    have hp_lt : p.index.toNat < 65536 := p.index.toNat_lt
    have hrest_ge : ∀ q ∈ rest, p.index.toNat + 1 ≤ q.index.toNat := by
      intro q hq
      have hlt : p.index < q.index := hrel q hq
      have hltNat : p.index.toNat < q.index.toNat := UInt16.lt_iff_toNat_lt.mp hlt
      omega
    have ih := pairwise_prefilled_length_le_shift rest (p.index.toNat + 1) (by omega) hrest_ge hprest
    simp only [List.length_cons]
    omega

private theorem pairwise_prefilled_length_le (ps : List WirePrefilledTx)
    (hp : List.Pairwise (fun a b => a.index < b.index) ps) :
    ps.length ≤ 65536 := by
  have h := pairwise_prefilled_length_le_shift ps 0 (by omega) (fun _ _ => Nat.zero_le _) hp
  omega

private theorem uint64_add_no_wrap {a b : UInt64} (h : ¬ (a + b < b)) :
    a.toNat + b.toNat < 2 ^ 64 ∧ (a + b).toNat = a.toNat + b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hge : ¬ ((a + b).toNat < b.toNat) := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  have hadd : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
  rw [hadd] at hge
  have hlt : a.toNat + b.toNat < 2 ^ 64 := by
    by_cases hlt : a.toNat + b.toNat < 2 ^ 64
    · exact hlt
    · exfalso
      have hmod : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat - 2 ^ 64 := by omega
      omega
  exact ⟨hlt, by rw [hadd, Nat.mod_eq_of_lt hlt]⟩

/-! ### 1. 6-byte `ShortID` Bijection (`CustomUintFormatter<6, false>`) -/

/-- `serializeShortID` always produces exactly 6 bytes. -/
theorem serializeShortID_length (sid : UInt64) :
    (serializeShortID sid).length = 6 :=
  rfl

/-- Serializing a 48-bit short ID (`sid ≤ SHORTTXID_MASK`, i.e., `sid.toNat < 2 ^ 48`)
    followed by arbitrary trailing bytes and deserializing via `unserializeShortID`
    recovers `(sid, rest)` identically. -/
theorem shortID_roundtrip (sid : UInt64) (rest : List UInt8) (h : sid ≤ SHORTTXID_MASK) :
    unserializeShortID (serializeShortID sid ++ rest) = some (sid, rest) := by
  have hnat : sid.toNat ≤ 0xffffffffffff := UInt64.le_iff_toNat_le.mp h
  unfold serializeShortID unserializeShortID
  simp only [List.cons_append, List.nil_append, Option.some.injEq, Prod.mk.injEq, and_true]
  apply UInt64.toNat_inj.mp
  rw [Bytes.toNat_le64 _ (by simp)]
  simp only [Bytes.leNat, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    show (8 : UInt64).toNat % 64 = 8 from rfl,
    show (16 : UInt64).toNat % 64 = 16 from rfl,
    show (24 : UInt64).toNat % 64 = 24 from rfl,
    show (32 : UInt64).toNat % 64 = 32 from rfl,
    show (40 : UInt64).toNat % 64 = 40 from rfl]
  omega

/-- Checked `serializeShortIDChecked` roundtrip for 48-bit short IDs. -/
theorem serializeShortIDChecked_roundtrip (sid : UInt64) (rest : List UInt8)
    (h : sid ≤ SHORTTXID_MASK) :
    serializeShortIDChecked sid = some (serializeShortID sid) ∧
    unserializeShortID (serializeShortID sid ++ rest) = some (sid, rest) := by
  have hngt : ¬ (sid > SHORTTXID_MASK) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt]
    have hnat : sid.toNat ≤ SHORTTXID_MASK.toNat := UInt64.le_iff_toNat_le.mp h
    omega
  exact ⟨by simp [serializeShortIDChecked, hngt], shortID_roundtrip sid rest h⟩

/-- Canonicality and 48-bit range of `unserializeShortID`: any accepted byte stream
    decodes a value strictly less than `2 ^ 48` (`≤ SHORTTXID_MASK`) and begins with
    the unique 6-byte encoding `serializeShortID sid`. -/
theorem shortID_canonical {bs rest : List UInt8} {sid : UInt64}
    (h : unserializeShortID bs = some (sid, rest)) :
    sid.toNat < 2 ^ 48 ∧ bs = serializeShortID sid ++ rest := by
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: tl =>
    simp only [unserializeShortID, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    have h0 := b0.toNat_lt
    have h1 := b1.toNat_lt
    have h2 := b2.toNat_lt
    have h3 := b3.toNat_lt
    have h4 := b4.toNat_lt
    have h5 := b5.toNat_lt
    have hle : (Bytes.le64 [b0, b1, b2, b3, b4, b5]).toNat =
        b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
        256 * (b4.toNat + 256 * b5.toNat)))) := by
      rw [Bytes.toNat_le64 _ (by simp)]
      simp [Bytes.leNat]
    refine ⟨by omega, ?_⟩
    unfold serializeShortID
    simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hle, Nat.shiftRight_eq_div_pow,
        show (8 : UInt64).toNat % 64 = 8 from rfl,
        show (16 : UInt64).toNat % 64 = 16 from rfl,
        show (24 : UInt64).toNat % 64 = 24 from rfl,
        show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (40 : UInt64).toNat % 64 = 40 from rfl] <;>
      omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] =>
    simp [unserializeShortID] at h

/-- Every short ID accepted by `unserializeShortID` satisfies `sid ≤ SHORTTXID_MASK`. -/
theorem shortID_unserialize_le_mask {bs rest : List UInt8} {sid : UInt64}
    (h : unserializeShortID bs = some (sid, rest)) :
    sid ≤ SHORTTXID_MASK := by
  have hlt := (shortID_canonical h).1
  rw [UInt64.le_iff_toNat_le]
  change sid.toNat ≤ 0xffffffffffff
  omega

/-! ### 2. `CompactUInt16`, `WireTx`, and `PrefilledTx` Codecs -/

/-- Exact roundtrip for `COMPACTSIZE(v)` on any `v : UInt16`. -/
theorem compactUInt16_roundtrip (v : UInt16) (rest : List UInt8) :
    unserializeCompactUInt16 (serializeCompactUInt16 v ++ rest) = some (v, rest) := by
  unfold serializeCompactUInt16 unserializeCompactUInt16
  have hv_le_max : v.toUInt64.toNat ≤ ConsensusSer.MAX_SIZE := by
    rw [UInt16.toNat_toUInt64]
    have := v.toNat_lt
    unfold ConsensusSer.MAX_SIZE
    omega
  rw [ConsensusSer.compactSize_roundtrip v.toUInt64 rest true (fun _ => hv_le_max)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hngt : ¬ (v.toUInt64 > UInt64.ofNat MAX_UINT16) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64]
    have := v.toNat_lt
    simp only [MAX_UINT16, UInt64.toNat_ofNat']
    omega
  have hback : v.toUInt64.toUInt16 = v := by
    apply UInt16.toNat_inj.mp
    simp
  simp [hngt, hback]

/-- Exact roundtrip for `TX_WITH_WITNESS_P2P` (`serializeWireTx` / `unserializeWireTx`). -/
theorem wireTx_roundtrip (tx : ConsensusSer.Transaction) (rest : List UInt8)
    (hwf : WireTxWellFormed tx) :
    unserializeWireTx (serializeWireTx tx ++ rest) = some (tx, rest) :=
  ConsensusSer.tx_roundtrip_withParams_withWitness tx rest true hwf.1 (fun _ => hwf.2)

/-- Every transaction decoded by `unserializeWireTx` (`TX_WITH_WITNESS_P2P`, `rejectEmpty = true`)
    has non-empty `vin` and `vout` and satisfies consensus input/output count bounds. -/
theorem wireTx_unserialize_bounds {bs rest : List UInt8} {tx : ConsensusSer.Transaction}
    (h : unserializeWireTx bs = some (tx, rest)) :
    tx.vin.length > 0 ∧
    tx.vout.length > 0 ∧
    tx.vin.length ≤ ConsensusSer.MAX_INPUTS_PER_BLOCK ∧
    tx.vout.length ≤ ConsensusSer.MAX_OUTPUTS_PER_BLOCK := by
  have hb := ConsensusSer.unserializeTransactionWithParams_bounds bs rest true true tx h
  rcases hb with ⟨hInMax, hOutMax, hne⟩
  rcases hne rfl with ⟨hInPos, hOutPos⟩
  exact ⟨hInPos, hOutPos, hInMax, hOutMax⟩

/-- Exact roundtrip for `PrefilledTransaction` (`serializePrefilledTx` / `unserializePrefilledTx`). -/
theorem prefilledTx_roundtrip (p : WirePrefilledTx) (rest : List UInt8) (hwf : p.WellFormed) :
    unserializePrefilledTx (serializePrefilledTx p ++ rest) = some (p, rest) := by
  unfold serializePrefilledTx unserializePrefilledTx
  rw [List.append_assoc, compactUInt16_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [wireTx_roundtrip p.tx rest hwf]
  simp

/-- Every `WirePrefilledTx` decoded by `unserializePrefilledTx` has non-empty `vin` and `vout`. -/
theorem prefilledTx_unserialize_nonempty {bs rest : List UInt8} {p : WirePrefilledTx}
    (h : unserializePrefilledTx bs = some (p, rest)) :
    p.tx.vin.length > 0 ∧ p.tx.vout.length > 0 := by
  unfold unserializePrefilledTx at h
  cases h1 : unserializeCompactUInt16 bs with
  | none => simp [h1] at h
  | some q1 =>
    rcases q1 with ⟨idx, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    cases h2 : unserializeWireTx bs1 with
    | none => simp [h2] at h
    | some q2 =>
      rcases q2 with ⟨tx, bs2⟩
      simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      have hb := wireTx_unserialize_bounds h2
      exact ⟨hb.1, hb.2.1⟩

/-! ### 3. `DifferenceFormatter` Strict Monotonicity, Roundtrip & Zero `uint16_t` Overflow -/

/-- Single-element `diffSerUInt16` succeeds whenever `shift.toNat ≤ v.toNat`, producing
    the canonical `CompactSize(v - shift)` bytes and advancing `shift` to `v + 1`. -/
theorem diffSerUInt16_of_le {shift : UInt64} {v : UInt16} (hle : shift.toNat ≤ v.toNat) :
    diffSerUInt16 shift v =
      some (ConsensusSer.writeCompactSize (v.toUInt64 - shift), v.toUInt64 + 1) := by
  unfold diffSerUInt16
  have hv_lt := v.toNat_lt
  have hnlt : ¬ (v.toUInt64 < shift) := by
    rw [UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64]
    omega
  have hne : (v.toUInt64 == UInt64.ofNat MAX_UINT64) = false := by
    apply beq_false_of_ne
    intro heq
    have : v.toUInt64.toNat = (UInt64.ofNat MAX_UINT64).toNat := by rw [heq]
    simp only [UInt16.toNat_toUInt64, MAX_UINT64, UInt64.toNat_ofNat'] at this
    omega
  simp [hnlt, hne]

/-- Single-element `diffUnserUInt16` specification: no `UInt64` wraparound, no `UInt16`
    overflow (`≤ 65535`), exact sum `shift.toNat + delta.toNat = v.toNat`, and exact
    successor `shift'.toNat = v.toNat + 1`. -/
theorem diffUnserUInt16_spec {shift shift' : UInt64} {bs rest : List UInt8} {v : UInt16}
    (h : diffUnserUInt16 shift bs = some (v, shift', rest)) :
    ∃ delta : UInt64,
      ConsensusSer.readCompactSize bs true = some (delta, rest) ∧
      shift.toNat + delta.toNat = v.toNat ∧
      v.toNat ≤ MAX_UINT16 ∧
      shift.toNat ≤ v.toNat ∧
      shift'.toNat = v.toNat + 1 := by
  unfold diffUnserUInt16 at h
  cases hcs : ConsensusSer.readCompactSize bs true with
  | none => simp [hcs] at h
  | some q =>
    rcases q with ⟨delta, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
    · next hok =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
      rcases hok with ⟨⟨hnowrap, _⟩, hle16⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have ⟨_, hsum⟩ := uint64_add_no_wrap hnowrap
      have hmle : (shift + delta).toNat ≤ MAX_UINT16 := by
        have hnotgt : ¬ ((UInt64.ofNat MAX_UINT16).toNat < (shift + delta).toNat) :=
          fun hlt => hle16 (UInt64.lt_iff_toNat_lt.mpr hlt)
        simp only [MAX_UINT16, UInt64.toNat_ofNat'] at hnotgt
        unfold MAX_UINT16
        omega
      have hvNat : (shift + delta).toUInt16.toNat = (shift + delta).toNat := by
        rw [UInt64.toNat_toUInt16]
        apply Nat.mod_eq_of_lt
        unfold MAX_UINT16 at hmle
        omega
      have hshift'Nat : (shift + delta + 1).toNat = (shift + delta).toNat + 1 := by
        rw [UInt64.toNat_add]
        simp only [UInt64.toNat_one]
        apply Nat.mod_eq_of_lt
        unfold MAX_UINT16 at hmle
        omega
      exact ⟨delta, rfl, by omega, by omega, by omega, by omega⟩

/-- Single-element `DifferenceFormatter` roundtrip (`diffSerUInt16` → `diffUnserUInt16`). -/
theorem diffUInt16_roundtrip {shift : UInt64} {v : UInt16} (rest : List UInt8)
    (hle : shift.toNat ≤ v.toNat) :
    diffUnserUInt16 shift (ConsensusSer.writeCompactSize (v.toUInt64 - shift) ++ rest) =
      some (v, v.toUInt64 + 1, rest) := by
  have hv_lt := v.toNat_lt
  have hsubNat : (v.toUInt64 - shift).toNat = v.toNat - shift.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa [UInt16.toNat_toUInt64]))]
    simp [UInt16.toNat_toUInt64]
  have hsub_le_max : (v.toUInt64 - shift).toNat ≤ ConsensusSer.MAX_SIZE := by
    unfold ConsensusSer.MAX_SIZE; omega
  unfold diffUnserUInt16
  rw [ConsensusSer.compactSize_roundtrip (v.toUInt64 - shift) rest true (fun _ => hsub_le_max)]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hmShift : shift + (v.toUInt64 - shift) = v.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, hsubNat, UInt16.toNat_toUInt64]
    rw [Nat.add_sub_of_le hle]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmShift]
  have hnlt : ¬ (v.toUInt64 < v.toUInt64 - shift) := by
    rw [UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64, hsubNat]
    omega
  have hneMax64 : (v.toUInt64 == UInt64.ofNat MAX_UINT64) = false := by
    apply beq_false_of_ne
    intro heq
    have : v.toUInt64.toNat = (UInt64.ofNat MAX_UINT64).toNat := by rw [heq]
    simp only [UInt16.toNat_toUInt64, MAX_UINT64, UInt64.toNat_ofNat'] at this
    omega
  have hngt16 : ¬ (v.toUInt64 > UInt64.ofNat MAX_UINT16) := by
    rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64]
    simp only [MAX_UINT16, UInt64.toNat_ofNat']
    omega
  have hback : v.toUInt64.toUInt16 = v := by
    apply UInt16.toNat_inj.mp
    simp
  simp [hnlt, hneMax64, hngt16, hback]

private theorem serializeDiffIndexesAux_roundtrip :
    ∀ (idxs : List UInt16) (shift : UInt64),
      (∀ v ∈ idxs, shift.toNat ≤ v.toNat) →
      List.Pairwise (· < ·) idxs →
      ∃ body, serializeDiffIndexesAux shift idxs = some body ∧
        ∀ rest, unserializeDiffIndexesAux idxs.length shift (body ++ rest) = some (idxs, rest)
  | [], shift, _, _ => ⟨[], rfl, fun rest => by simp [unserializeDiffIndexesAux]⟩
  | v :: vs, shift, hge, hp => by
    rcases List.pairwise_cons.mp hp with ⟨hrel, hpvs⟩
    have hv_ge : shift.toNat ≤ v.toNat := hge v (List.mem_cons_self ..)
    have hv_lt := v.toNat_lt
    have hshift'_nat : (v.toUInt64 + 1).toNat = v.toNat + 1 := by
      rw [UInt64.toNat_add, UInt16.toNat_toUInt64, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    have hvs_ge : ∀ u ∈ vs, (v.toUInt64 + 1).toNat ≤ u.toNat := by
      intro u hu
      have hlt : v.toNat < u.toNat := UInt16.lt_iff_toNat_lt.mp (hrel u hu)
      omega
    rcases serializeDiffIndexesAux_roundtrip vs (v.toUInt64 + 1) hvs_ge hpvs with
      ⟨tailBody, hserTail, hunserTail⟩
    refine ⟨ConsensusSer.writeCompactSize (v.toUInt64 - shift) ++ tailBody, ?_, ?_⟩
    · unfold serializeDiffIndexesAux
      rw [diffSerUInt16_of_le hv_ge]
      simp [hserTail]
    · intro rest
      simp only [List.length_cons, unserializeDiffIndexesAux, List.append_assoc]
      rw [diffUInt16_roundtrip (tailBody ++ rest) hv_ge]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [hunserTail rest]
      simp

/-- `DifferenceFormatter` roundtrip for `List UInt16`: any strictly increasing list of
    `UInt16` indices serializes via `serializeDiffIndexes` and deserializes back identically
    via `unserializeDiffIndexes`. -/
theorem diffIndexes_roundtrip (idxs : List UInt16) (hinc : List.Pairwise (· < ·) idxs) :
    ∃ bytes, serializeDiffIndexes idxs = some bytes ∧
      ∀ rest, unserializeDiffIndexes (bytes ++ rest) = some (idxs, rest) := by
  rcases serializeDiffIndexesAux_roundtrip idxs 0 (fun _ _ => Nat.zero_le _) hinc with
    ⟨body, hbody, hunser⟩
  have hlen : idxs.length ≤ 65536 := pairwise_uint16_length_le idxs hinc
  have hlenNat : (UInt64.ofNat idxs.length).toNat = idxs.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hlenMax : (UInt64.ofNat idxs.length).toNat ≤ ConsensusSer.MAX_SIZE := by
    rw [hlenNat]; unfold ConsensusSer.MAX_SIZE; omega
  refine ⟨ConsensusSer.writeCompactSize (UInt64.ofNat idxs.length) ++ body, ?_, ?_⟩
  · unfold serializeDiffIndexes
    simp [hbody]
  · intro rest
    unfold unserializeDiffIndexes
    rw [List.append_assoc, ConsensusSer.compactSize_roundtrip _ _ true (fun _ => hlenMax)]
    simp only [Option.bind_eq_bind, Option.bind_some, hlenNat]
    exact hunser rest

private theorem unserializeDiffIndexesAux_spec :
    ∀ (k : Nat) (shift : UInt64) (bs rest : List UInt8) (idxs : List UInt16),
      unserializeDiffIndexesAux k shift bs = some (idxs, rest) →
      idxs.length = k ∧
      (∀ v ∈ idxs, shift.toNat ≤ v.toNat) ∧
      List.Pairwise (· < ·) idxs ∧
      ∃ body, serializeDiffIndexesAux shift idxs = some body ∧ bs = body ++ rest
  | 0, shift, bs, rest, idxs, h => by
    simp only [unserializeDiffIndexesAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ hv => by cases hv), List.Pairwise.nil, ⟨[], rfl, rfl⟩⟩
  | k + 1, shift, bs, rest, idxs, h => by
    unfold unserializeDiffIndexesAux at h
    cases h1 : diffUnserUInt16 shift bs with
    | none => simp [h1] at h
    | some q1 =>
      rcases q1 with ⟨v, shift', bs1⟩
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : unserializeDiffIndexesAux k shift' bs1 with
      | none => simp [h2] at h
      | some q2 =>
        rcases q2 with ⟨vs, bs2⟩
        simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases diffUnserUInt16_spec h1 with ⟨delta, hcs, hsum, hv16, hshift_le, hshift'_nat⟩
        rcases unserializeDiffIndexesAux_spec k shift' bs1 bs2 vs h2 with
          ⟨hvsLen, hvsGe, hvsInc, ⟨tailBody, hserTail, hbs1⟩⟩
        have hshift'_eq : shift' = v.toUInt64 + 1 := by
          apply UInt64.toNat_inj.mp
          rw [hshift'_nat, UInt64.toNat_add, UInt16.toNat_toUInt64, UInt64.toNat_one]
          have := v.toNat_lt
          rw [Nat.mod_eq_of_lt (by omega)]
        have hdelta_eq : delta = v.toUInt64 - shift := by
          apply UInt64.toNat_inj.mp
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa [UInt16.toNat_toUInt64]))]
          simp only [UInt16.toNat_toUInt64]
          omega
        have hbs_eq : bs = ConsensusSer.writeCompactSize (v.toUInt64 - shift) ++ bs1 := by
          rw [← hdelta_eq]
          exact ConsensusSer.compactSize_canonical bs true delta bs1 hcs
        refine ⟨by simp [hvsLen], ?_, ?_, ?_⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hshift_le
          · have := hvsGe u hu'
            omega
        · rw [List.pairwise_cons]
          refine ⟨?_, hvsInc⟩
          intro u hu
          rw [UInt16.lt_iff_toNat_lt]
          have := hvsGe u hu
          omega
        · refine ⟨ConsensusSer.writeCompactSize (v.toUInt64 - shift) ++ tailBody, ?_, ?_⟩
          · unfold serializeDiffIndexesAux
            rw [diffSerUInt16_of_le hshift_le]
            simp only [Option.bind_eq_bind, Option.bind_some, ← hshift'_eq, hserTail]
          · rw [hbs_eq, hbs1, List.append_assoc]

/-- Any `List UInt16` decoded by `unserializeDiffIndexes` is strictly increasing,
    every decoded index fits in `uint16_t` (`≤ 65535`) with zero wraparound,
    and the total count is at most `65536`. -/
theorem diffIndexes_unserialize_strictly_increasing {bs rest : List UInt8} {idxs : List UInt16}
    (hu : unserializeDiffIndexes bs = some (idxs, rest)) :
    List.Pairwise (· < ·) idxs ∧
    (∀ idx ∈ idxs, idx.toNat ≤ MAX_UINT16) ∧
    idxs.length ≤ 65536 := by
  unfold unserializeDiffIndexes at hu
  cases hcs : ConsensusSer.readCompactSize bs true with
  | none => simp [hcs] at hu
  | some q =>
    rcases q with ⟨count, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at hu
    rcases unserializeDiffIndexesAux_spec count.toNat 0 bs1 rest idxs hu with
      ⟨_, _, hinc, _⟩
    refine ⟨hinc, ?_, pairwise_uint16_length_le idxs hinc⟩
    intro idx _
    have := idx.toNat_lt
    unfold MAX_UINT16
    omega

/-- Canonicality of `unserializeDiffIndexes`: every accepted byte stream begins with the
    unique canonical `serializeDiffIndexes idxs` encoding. -/
theorem diffIndexes_canonical {bs rest : List UInt8} {idxs : List UInt16}
    (hu : unserializeDiffIndexes bs = some (idxs, rest)) :
    ∃ bytes, serializeDiffIndexes idxs = some bytes ∧ bs = bytes ++ rest := by
  unfold unserializeDiffIndexes at hu
  cases hcs : ConsensusSer.readCompactSize bs true with
  | none => simp [hcs] at hu
  | some q =>
    rcases q with ⟨count, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at hu
    rcases unserializeDiffIndexesAux_spec count.toNat 0 bs1 rest idxs hu with
      ⟨hlen, _, _, ⟨body, hbody, hbs1⟩⟩
    have hcount_eq : count = UInt64.ofNat idxs.length := by
      apply UInt64.toNat_inj.mp
      rw [hlen, UInt64.toNat_ofNat']
      have := count.toNat_lt
      exact (Nat.mod_eq_of_lt this).symm
    have hbs := ConsensusSer.compactSize_canonical bs true count bs1 hcs
    refine ⟨ConsensusSer.writeCompactSize (UInt64.ofNat idxs.length) ++ body, ?_, ?_⟩
    · unfold serializeDiffIndexes
      simp [hbody]
    · rw [hbs, hbs1, hcount_eq, List.append_assoc]

/-! ### 4. Differential `PrefilledTransaction` Roundtrip & Abs/Diff Bijection -/

private theorem serializeDiffPrefilledAux_roundtrip :
    ∀ (ps : List WirePrefilledTx) (shift : UInt64),
      (∀ p ∈ ps, shift.toNat ≤ p.index.toNat) →
      List.Pairwise (fun a b => a.index < b.index) ps →
      (∀ p ∈ ps, p.WellFormed) →
      ∃ body, serializeDiffPrefilledAux shift ps = some body ∧
        ∀ rest, unserializeDiffPrefilledAux ps.length shift (body ++ rest) = some (ps, rest)
  | [], shift, _, _, _ => ⟨[], rfl, fun rest => by simp [unserializeDiffPrefilledAux]⟩
  | p :: ps, shift, hge, hp, hwf => by
    rcases List.pairwise_cons.mp hp with ⟨hrel, hpps⟩
    have hp_ge : shift.toNat ≤ p.index.toNat := hge p (List.mem_cons_self ..)
    have hp_wf : p.WellFormed := hwf p (List.mem_cons_self ..)
    have hp_lt := p.index.toNat_lt
    have hshift'_nat : (p.index.toUInt64 + 1).toNat = p.index.toNat + 1 := by
      rw [UInt64.toNat_add, UInt16.toNat_toUInt64, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    have hps_ge : ∀ q ∈ ps, (p.index.toUInt64 + 1).toNat ≤ q.index.toNat := by
      intro q hq
      have hlt : p.index.toNat < q.index.toNat := UInt16.lt_iff_toNat_lt.mp (hrel q hq)
      omega
    have hps_wf : ∀ q ∈ ps, q.WellFormed := fun q hq => hwf q (List.mem_cons_of_mem p hq)
    rcases serializeDiffPrefilledAux_roundtrip ps (p.index.toUInt64 + 1) hps_ge hpps hps_wf with
      ⟨tailBody, hserTail, hunserTail⟩
    refine ⟨ConsensusSer.writeCompactSize (p.index.toUInt64 - shift) ++
            serializeWireTx p.tx ++ tailBody, ?_, ?_⟩
    · unfold serializeDiffPrefilledAux
      rw [diffSerUInt16_of_le hp_ge]
      simp [hserTail]
    · intro rest
      simp only [List.length_cons, unserializeDiffPrefilledAux, List.append_assoc]
      rw [diffUInt16_roundtrip (serializeWireTx p.tx ++ (tailBody ++ rest)) hp_ge]
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [wireTx_roundtrip p.tx (tailBody ++ rest) hp_wf]
      simp only [Option.bind_some]
      rw [hunserTail rest]
      simp

/-- Differential `PrefilledTransaction` wire roundtrip (`serializeDiffPrefilled` /
    `unserializeDiffPrefilled`) for strictly increasing well-formed prefilled transactions. -/
theorem diffPrefilled_roundtrip (ps : List WirePrefilledTx)
    (hinc : List.Pairwise (fun a b => a.index < b.index) ps)
    (hwf : ∀ p ∈ ps, p.WellFormed) :
    ∃ bytes, serializeDiffPrefilled ps = some bytes ∧
      ∀ rest, unserializeDiffPrefilled (bytes ++ rest) = some (ps, rest) := by
  rcases serializeDiffPrefilledAux_roundtrip ps 0 (fun _ _ => Nat.zero_le _) hinc hwf with
    ⟨body, hbody, hunser⟩
  have hlen : ps.length ≤ 65536 := pairwise_prefilled_length_le ps hinc
  have hlenNat : (UInt64.ofNat ps.length).toNat = ps.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  have hlenMax : (UInt64.ofNat ps.length).toNat ≤ ConsensusSer.MAX_SIZE := by
    rw [hlenNat]; unfold ConsensusSer.MAX_SIZE; omega
  refine ⟨ConsensusSer.writeCompactSize (UInt64.ofNat ps.length) ++ body, ?_, ?_⟩
  · unfold serializeDiffPrefilled
    simp [hbody]
  · intro rest
    unfold unserializeDiffPrefilled
    rw [List.append_assoc, ConsensusSer.compactSize_roundtrip _ _ true (fun _ => hlenMax)]
    simp only [Option.bind_eq_bind, Option.bind_some, hlenNat]
    exact hunser rest

private theorem unserializeDiffPrefilledAux_spec :
    ∀ (k : Nat) (shift : UInt64) (bs rest : List UInt8) (ps : List WirePrefilledTx),
      unserializeDiffPrefilledAux k shift bs = some (ps, rest) →
      ps.length = k ∧
      (∀ p ∈ ps, shift.toNat ≤ p.index.toNat ∧ p.tx.vin.length > 0 ∧ p.tx.vout.length > 0) ∧
      List.Pairwise (fun a b => a.index < b.index) ps
  | 0, _, _, _, _, h => by
    simp only [unserializeDiffPrefilledAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, (fun _ hp => by cases hp), List.Pairwise.nil⟩
  | k + 1, shift, bs, rest, ps, h => by
    unfold unserializeDiffPrefilledAux at h
    cases h1 : diffUnserUInt16 shift bs with
    | none => simp [h1] at h
    | some q1 =>
      rcases q1 with ⟨absIdx, shift', bs1⟩
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : unserializeWireTx bs1 with
      | none => simp [h2] at h
      | some q2 =>
        rcases q2 with ⟨tx, bs2⟩
        simp only [h2, Option.bind_some] at h
        cases h3 : unserializeDiffPrefilledAux k shift' bs2 with
        | none => simp [h3] at h
        | some q3 =>
          rcases q3 with ⟨tail, bs3⟩
          simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases diffUnserUInt16_spec h1 with ⟨_, _, _, _, hshift_le, hshift'_nat⟩
          have htx := wireTx_unserialize_bounds h2
          rcases unserializeDiffPrefilledAux_spec k shift' bs2 bs3 tail h3 with
            ⟨hlen, htailProp, htailInc⟩
          refine ⟨by simp [hlen], ?_, ?_⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact ⟨hshift_le, htx.1, htx.2.1⟩
            · rcases htailProp q hq' with ⟨hqGe, hqIn, hqOut⟩
              exact ⟨by omega, hqIn, hqOut⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, htailInc⟩
            intro q hq
            rw [UInt16.lt_iff_toNat_lt]
            have hqGe := (htailProp q hq).1
            simp only
            omega

/-- Any `List WirePrefilledTx` decoded by `unserializeDiffPrefilled` has strictly increasing
    absolute `UInt16` indices and non-empty `vin`/`vout` on every transaction. -/
theorem diffPrefilled_unserialize_strictly_increasing {bs rest : List UInt8}
    {ps : List WirePrefilledTx}
    (hu : unserializeDiffPrefilled bs = some (ps, rest)) :
    List.Pairwise (fun a b => a.index < b.index) ps ∧
    (∀ p ∈ ps, p.tx.vin.length > 0 ∧ p.tx.vout.length > 0) := by
  unfold unserializeDiffPrefilled at hu
  cases hcs : ConsensusSer.readCompactSize bs true with
  | none => simp [hcs] at hu
  | some q =>
    rcases q with ⟨count, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at hu
    rcases unserializeDiffPrefilledAux_spec count.toNat 0 bs1 rest ps hu with ⟨_, hprop, hinc⟩
    exact ⟨hinc, fun p hp => ⟨(hprop p hp).2.1, (hprop p hp).2.2⟩⟩

private theorem prefilledAbsToDiffAux_roundtrip :
    ∀ (ps : List WirePrefilledTx) (shift : UInt64),
      (∀ p ∈ ps, shift.toNat ≤ p.index.toNat) →
      List.Pairwise (fun a b => a.index < b.index) ps →
      ∃ diffs, prefilledAbsToDiffAux shift ps = some diffs ∧
        prefilledDiffToAbsAux shift diffs = some ps
  | [], shift, _, _ => ⟨[], rfl, rfl⟩
  | p :: ps, shift, hge, hp => by
    rcases List.pairwise_cons.mp hp with ⟨hrel, hpps⟩
    have hp_ge : shift.toNat ≤ p.index.toNat := hge p (List.mem_cons_self ..)
    have hp_lt := p.index.toNat_lt
    have hshift'_nat : (p.index.toUInt64 + 1).toNat = p.index.toNat + 1 := by
      rw [UInt64.toNat_add, UInt16.toNat_toUInt64, UInt64.toNat_one]
      exact Nat.mod_eq_of_lt (by omega)
    have hps_ge : ∀ q ∈ ps, (p.index.toUInt64 + 1).toNat ≤ q.index.toNat := by
      intro q hq
      have hlt : p.index.toNat < q.index.toNat := UInt16.lt_iff_toNat_lt.mp (hrel q hq)
      omega
    rcases prefilledAbsToDiffAux_roundtrip ps (p.index.toUInt64 + 1) hps_ge hpps with
      ⟨tailDiffs, htoDiff, htoAbs⟩
    have hnlt : ¬ (p.index.toUInt64 < shift) := by
      rw [UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64]; omega
    have hneMax64 : (p.index.toUInt64 == UInt64.ofNat MAX_UINT64) = false := by
      apply beq_false_of_ne
      intro heq
      have : p.index.toUInt64.toNat = (UInt64.ofNat MAX_UINT64).toNat := by rw [heq]
      simp only [UInt16.toNat_toUInt64, MAX_UINT64, UInt64.toNat_ofNat'] at this
      omega
    have hsubNat : (p.index.toUInt64 - shift).toNat = p.index.toNat - shift.toNat := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simpa [UInt16.toNat_toUInt64]))]
      simp [UInt16.toNat_toUInt64]
    have hdiffNat : (p.index.toUInt64 - shift).toUInt16.toUInt64.toNat =
        p.index.toNat - shift.toNat := by
      rw [UInt16.toNat_toUInt64, UInt64.toNat_toUInt16, hsubNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hmShift : shift + (p.index.toUInt64 - shift).toUInt16.toUInt64 = p.index.toUInt64 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, hdiffNat, UInt16.toNat_toUInt64, Nat.add_sub_of_le hp_ge]
      exact Nat.mod_eq_of_lt (by omega)
    have hnlt2 : ¬ (p.index.toUInt64 < (p.index.toUInt64 - shift).toUInt16.toUInt64) := by
      rw [UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64, hdiffNat]; omega
    have hngt16 : ¬ (p.index.toUInt64 > UInt64.ofNat MAX_UINT16) := by
      rw [GT.gt, UInt64.lt_iff_toNat_lt, UInt16.toNat_toUInt64]
      simp only [MAX_UINT16, UInt64.toNat_ofNat']; omega
    have hback : p.index.toUInt64.toUInt16 = p.index := by
      apply UInt16.toNat_inj.mp
      simp
    refine ⟨{ p with index := (p.index.toUInt64 - shift).toUInt16 } :: tailDiffs, ?_, ?_⟩
    · unfold prefilledAbsToDiffAux
      simp [hnlt, hneMax64, htoDiff]
    · unfold prefilledDiffToAbsAux
      simp only [hmShift, hnlt2, hneMax64, hngt16, Bool.false_or, decide_false, Bool.false_eq_true,
        ↓reduceIte, htoAbs, Option.bind_eq_bind, Option.bind_some, hback]

private theorem prefilledDiffToAbsAux_roundtrip :
    ∀ (diffs : List WirePrefilledTx) (shift : UInt64) (ps : List WirePrefilledTx),
      prefilledDiffToAbsAux shift diffs = some ps →
      (∀ p ∈ ps, shift.toNat ≤ p.index.toNat) ∧
      List.Pairwise (fun a b => a.index < b.index) ps ∧
      prefilledAbsToDiffAux shift ps = some diffs
  | [], shift, ps, h => by
    simp only [prefilledDiffToAbsAux, Option.some.injEq] at h
    subst h
    exact ⟨(fun _ hp => by cases hp), List.Pairwise.nil, rfl⟩
  | p :: diffs, shift, ps, h => by
    simp only [prefilledDiffToAbsAux] at h
    split at h
    · cases h
    · next hok =>
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
      rcases hok with ⟨⟨hnowrap, hneMax64⟩, hle16⟩
      cases htail : prefilledDiffToAbsAux (shift + p.index.toUInt64 + 1) diffs with
      | none => simp [htail] at h
      | some psTail =>
        simp only [htail, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        have ⟨_, hsum⟩ := uint64_add_no_wrap hnowrap
        have hmle : (shift + p.index.toUInt64).toNat ≤ MAX_UINT16 := by
          have hnotgt : ¬ ((UInt64.ofNat MAX_UINT16).toNat < (shift + p.index.toUInt64).toNat) :=
            fun hlt => hle16 (UInt64.lt_iff_toNat_lt.mpr hlt)
          simp only [MAX_UINT16, UInt64.toNat_ofNat'] at hnotgt
          unfold MAX_UINT16
          omega
        have hmEq : (shift + p.index.toUInt64).toUInt16.toUInt64 = shift + p.index.toUInt64 := by
          apply UInt64.toNat_inj.mp
          rw [UInt16.toNat_toUInt64, UInt64.toNat_toUInt16]
          apply Nat.mod_eq_of_lt
          unfold MAX_UINT16 at hmle
          omega
        have hshift'_nat : (shift + p.index.toUInt64 + 1).toNat =
            (shift + p.index.toUInt64).toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one]
          apply Nat.mod_eq_of_lt
          unfold MAX_UINT16 at hmle
          omega
        have hp_nat : (shift + p.index.toUInt64).toUInt16.toNat =
            (shift + p.index.toUInt64).toNat := by
          rw [UInt64.toNat_toUInt16]
          apply Nat.mod_eq_of_lt
          unfold MAX_UINT16 at hmle
          omega
        rcases prefilledDiffToAbsAux_roundtrip diffs (shift + p.index.toUInt64 + 1) psTail htail with
          ⟨htailGe, htailInc, htailBack⟩
        refine ⟨?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp only [hp_nat, hsum]; omega
          · have := htailGe q hq'; omega
        · rw [List.pairwise_cons]
          refine ⟨?_, htailInc⟩
          intro q hq
          rw [UInt16.lt_iff_toNat_lt]
          have := htailGe q hq
          simp only [hp_nat]; omega
        · unfold prefilledAbsToDiffAux
          have hnlt : ¬ (shift + p.index.toUInt64 < shift) := by
            rw [UInt64.lt_iff_toNat_lt, hsum]; omega
          have hsub : (shift + p.index.toUInt64 - shift).toUInt16 = p.index := by
            apply UInt16.toNat_inj.mp
            rw [UInt64.toNat_toUInt16,
              UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)),
              hsum, UInt16.toNat_toUInt64]
            have := p.index.toNat_lt
            have : shift.toNat + p.index.toNat - shift.toNat = p.index.toNat := by omega
            rw [this]
            exact Nat.mod_eq_of_lt (by omega)
          have hneBool : (shift + p.index.toUInt64 == UInt64.ofNat MAX_UINT64) = false :=
            Bool.eq_false_iff.mpr hneMax64
          simp only [hmEq, hnlt, decide_false, hneBool, Bool.false_or, Bool.false_eq_true,
            ↓reduceIte, htailBack, Option.bind_eq_bind, Option.bind_some, hsub]

/-- Bijection (forward direction): every strictly increasing `List WirePrefilledTx` converts
    via `prefilledAbsToDiff` to differential offsets that `prefilledDiffToAbs` inverts identically. -/
theorem prefilledAbsToDiff_roundtrip (ps : List WirePrefilledTx)
    (hinc : List.Pairwise (fun a b => a.index < b.index) ps) :
    ∃ diffs, prefilledAbsToDiff ps = some diffs ∧ prefilledDiffToAbs diffs = some ps :=
  prefilledAbsToDiffAux_roundtrip ps 0 (fun _ _ => Nat.zero_le _) hinc

/-- Bijection (backward direction): any differential `List WirePrefilledTx` accepted by
    `prefilledDiffToAbs` yields strictly increasing absolute `UInt16` indices and is
    inverted identically by `prefilledAbsToDiff`. -/
theorem prefilledDiffToAbs_roundtrip {diffs ps : List WirePrefilledTx}
    (h : prefilledDiffToAbs diffs = some ps) :
    List.Pairwise (fun a b => a.index < b.index) ps ∧ prefilledAbsToDiff ps = some diffs := by
  rcases prefilledDiffToAbsAux_roundtrip diffs 0 ps h with ⟨_, hinc, hback⟩
  exact ⟨hinc, hback⟩

/-- Complete bijection between strictly increasing absolute `WirePrefilledTx` lists and
    valid differential-offset `WirePrefilledTx` lists. -/
theorem prefilledAbsDiff_bijection (ps diffs : List WirePrefilledTx) :
    prefilledAbsToDiff ps = some diffs ↔ prefilledDiffToAbs diffs = some ps := by
  constructor
  · intro h
    have hinc : List.Pairwise (fun a b => a.index < b.index) ps := by
      have aux : ∀ (l : List WirePrefilledTx) (shift : UInt64) (d : List WirePrefilledTx),
          prefilledAbsToDiffAux shift l = some d →
          (∀ p ∈ l, shift.toNat ≤ p.index.toNat) ∧ List.Pairwise (fun a b => a.index < b.index) l := by
        intro l
        induction l with
        | nil =>
          intro shift d hd
          exact ⟨(fun _ hp => by cases hp), List.Pairwise.nil⟩
        | cons p rest ih =>
          intro shift d hd
          simp only [prefilledAbsToDiffAux] at hd
          split at hd
          · cases hd
          · next hok =>
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hok
            rcases hok with ⟨hnlt, _⟩
            cases ht : prefilledAbsToDiffAux (p.index.toUInt64 + 1) rest with
            | none => simp [ht] at hd
            | some dt =>
              have hp_ge : shift.toNat ≤ p.index.toNat := by
                have : ¬ (p.index.toUInt64.toNat < shift.toNat) :=
                  fun hlt => hnlt (UInt64.lt_iff_toNat_lt.mpr hlt)
                rw [UInt16.toNat_toUInt64] at this; omega
              have hshift'_nat : (p.index.toUInt64 + 1).toNat = p.index.toNat + 1 := by
                rw [UInt64.toNat_add, UInt16.toNat_toUInt64, UInt64.toNat_one]
                have := p.index.toNat_lt
                exact Nat.mod_eq_of_lt (by omega)
              rcases ih (p.index.toUInt64 + 1) dt ht with ⟨hrestGe, hrestInc⟩
              refine ⟨?_, ?_⟩
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · exact hp_ge
                · have := hrestGe q hq'; omega
              · rw [List.pairwise_cons]
                refine ⟨?_, hrestInc⟩
                intro q hq
                rw [UInt16.lt_iff_toNat_lt]
                have := hrestGe q hq; omega
      exact (aux ps 0 diffs h).2
    rcases prefilledAbsToDiff_roundtrip ps hinc with ⟨diffs', h1, h2⟩
    rw [h] at h1
    cases h1
    exact h2
  · intro h
    exact (prefilledDiffToAbs_roundtrip h).2

/-! ### 5. Top-Level BIP152 Wire Message Roundtrips & Bounds -/

/-- Exact roundtrip for `BlockTransactionsRequest` (`serializeBlockTxReq` /
    `unserializeBlockTxReq`) for all well-formed requests (32-byte blockhash and
    strictly increasing `UInt16` indexes). -/
theorem blockTxReq_roundtrip (req : WireBlockTxReq) (hwf : req.WellFormed) :
    ∃ bytes, serializeBlockTxReq req = some bytes ∧
      ∀ rest, unserializeBlockTxReq (bytes ++ rest) = some (req, rest) := by
  rcases hwf with ⟨hhash, hinc⟩
  rcases diffIndexes_roundtrip req.indexes hinc with ⟨idxBytes, hserIdx, hunserIdx⟩
  refine ⟨req.blockhash ++ idxBytes, ?_, ?_⟩
  · unfold serializeBlockTxReq
    simp [hserIdx]
  · intro rest
    unfold unserializeBlockTxReq
    rw [List.append_assoc, ← hhash, ConsensusSer.readBytes_append]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hunserIdx rest]
    simp

/-- Any `WireBlockTxReq` decoded by `unserializeBlockTxReq` is well-formed (32-byte
    blockhash and strictly increasing `UInt16` indexes). -/
theorem blockTxReq_unserialize_wellFormed {bs rest : List UInt8} {req : WireBlockTxReq}
    (hu : unserializeBlockTxReq bs = some (req, rest)) :
    req.WellFormed := by
  unfold unserializeBlockTxReq at hu
  cases h1 : Common.CompactSize.readBytes bs 32 with
  | none => simp [h1] at hu
  | some q1 =>
    rcases q1 with ⟨blockhash, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : unserializeDiffIndexes bs1 with
    | none => simp [h2] at hu
    | some q2 =>
      rcases q2 with ⟨indexes, bs2⟩
      simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, _⟩
      exact ⟨(ConsensusSer.readBytes_some h1).2,
        (diffIndexes_unserialize_strictly_increasing h2).1⟩

/-- Exact roundtrip for `BlockTransactions` (`serializeBlockTx` / `unserializeBlockTx`)
    for all well-formed `WireBlockTx` messages. -/
theorem blockTx_roundtrip (btx : WireBlockTx) (rest : List UInt8) (hwf : btx.WellFormed) :
    unserializeBlockTx (serializeBlockTx btx ++ rest) = some (btx, rest) := by
  rcases hwf with ⟨hhash, hlen, htxn⟩
  unfold serializeBlockTx unserializeBlockTx
  simp only [List.append_assoc]
  rw [← hhash, ConsensusSer.readBytes_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hlenNat : (UInt64.ofNat btx.txn.length).toNat = btx.txn.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by unfold ConsensusSer.MAX_SIZE at hlen; omega)
  rw [ConsensusSer.compactSize_roundtrip _ _ true (fun _ => by rw [hlenNat]; exact hlen)]
  simp only [Option.bind_some, hlenNat]
  rw [ConsensusSer.readList_serializeList wireTx_roundtrip btx.txn rest htxn]
  simp

/-- Exact roundtrip for `CBlockHeaderAndShortTxIDs` (`serializeWireCmpctBlock` /
    `unserializeWireCmpctBlock`) for all well-formed compact blocks. -/
theorem wireCmpctBlock_roundtrip (c : WireCmpctBlock) (rest : List UInt8) (hwf : c.WellFormed) :
    unserializeWireCmpctBlock (serializeWireCmpctBlock c ++ rest) = some (c, rest) := by
  rcases hwf with ⟨⟨hp, hm⟩, hcnt, hsids, hpre⟩
  have hcnt' : c.shorttxids.length + c.prefilledtxn.length ≤ MAX_UINT16 := hcnt
  have hshortNat : (UInt64.ofNat c.shorttxids.length).toNat = c.shorttxids.length := by
    rw [UInt64.toNat_ofNat']
    unfold MAX_UINT16 at hcnt'
    exact Nat.mod_eq_of_lt (by omega)
  have hpreNat : (UInt64.ofNat c.prefilledtxn.length).toNat = c.prefilledtxn.length := by
    rw [UInt64.toNat_ofNat']
    unfold MAX_UINT16 at hcnt'
    exact Nat.mod_eq_of_lt (by omega)
  have hshortMax : (UInt64.ofNat c.shorttxids.length).toNat ≤ ConsensusSer.MAX_SIZE := by
    rw [hshortNat]; unfold MAX_UINT16 at hcnt'; unfold ConsensusSer.MAX_SIZE; omega
  have hpreMax : (UInt64.ofNat c.prefilledtxn.length).toNat ≤ ConsensusSer.MAX_SIZE := by
    rw [hpreNat]; unfold MAX_UINT16 at hcnt'; unfold ConsensusSer.MAX_SIZE; omega
  unfold serializeWireCmpctBlock unserializeWireCmpctBlock
  simp only [List.append_assoc]
  rw [ConsensusSer.blockHeader_roundtrip c.header _ hp hm]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ConsensusSer.readUInt64LE_le64bytes c.nonce]
  simp only [Option.bind_some]
  rw [ConsensusSer.compactSize_roundtrip _ _ true (fun _ => hshortMax)]
  simp only [Option.bind_some, hshortNat]
  rw [ConsensusSer.readList_serializeList shortID_roundtrip c.shorttxids _ hsids]
  simp only [Option.bind_some]
  rw [ConsensusSer.compactSize_roundtrip _ _ true (fun _ => hpreMax)]
  simp only [Option.bind_some, hpreNat]
  rw [ConsensusSer.readList_serializeList prefilledTx_roundtrip c.prefilledtxn rest hpre]
  simp only [Option.bind_some]
  have hngt : ¬ (c.shorttxids.length + c.prefilledtxn.length > MAX_UINT16) := by omega
  simp [hngt]

/-- Soundness bounds enforced by `unserializeWireCmpctBlock`: every accepted compact block
    satisfies `c.blockTxCount ≤ 65535`, `c.header.WellFormed`, and every prefilled
    transaction has non-empty `vin` and `vout` (from `TX_WITH_WITNESS_P2P` with
    `rejectEmpty = true`). -/
theorem wireCmpctBlock_unserialize_txcount_le_65535 {bs rest : List UInt8} {c : WireCmpctBlock}
    (hu : unserializeWireCmpctBlock bs = some (c, rest)) :
    c.blockTxCount ≤ 65535 ∧
    c.header.WellFormed ∧
    (∀ p ∈ c.prefilledtxn, p.tx.vin.length > 0 ∧ p.tx.vout.length > 0) := by
  unfold unserializeWireCmpctBlock at hu
  cases h1 : ConsensusSer.unserializeBlockHeader bs with
  | none => simp [h1] at hu
  | some q1 =>
    rcases q1 with ⟨header, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : ConsensusSer.readUInt64LE bs1 with
    | none => simp [h2] at hu
    | some q2 =>
      rcases q2 with ⟨nonce, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : ConsensusSer.readCompactSize bs2 true with
      | none => simp [h3] at hu
      | some q3 =>
        rcases q3 with ⟨nShort, bs3⟩
        simp only [h3, Option.bind_some] at hu
        cases h4 : ConsensusSer.readList nShort.toNat unserializeShortID bs3 with
        | none => simp [h4] at hu
        | some q4 =>
          rcases q4 with ⟨shorttxids, bs4⟩
          simp only [h4, Option.bind_some] at hu
          cases h5 : ConsensusSer.readCompactSize bs4 true with
          | none => simp [h5] at hu
          | some q5 =>
            rcases q5 with ⟨nPre, bs5⟩
            simp only [h5, Option.bind_some] at hu
            cases h6 : ConsensusSer.readList nPre.toNat unserializePrefilledTx bs5 with
            | none => simp [h6] at hu
            | some q6 =>
              rcases q6 with ⟨prefilledtxn, bs6⟩
              simp only [h6, Option.bind_some] at hu
              split at hu
              · cases hu
              · next hle =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hu
                rcases hu with ⟨rfl, _⟩
                have hhdr : header.WellFormed := unserializeBlockHeader_wellFormed h1
                have hpre : ∀ p ∈ prefilledtxn, p.tx.vin.length > 0 ∧ p.tx.vout.length > 0 :=
                  readList_forall (fun _ _ _ hp => prefilledTx_unserialize_nonempty hp)
                    nPre.toNat bs5 prefilledtxn bs6 h6
                refine ⟨?_, hhdr, hpre⟩
                unfold WireCmpctBlock.blockTxCount
                simp only
                unfold MAX_UINT16 at hle
                omega

/-- Every short TXID decoded by `unserializeWireCmpctBlock` satisfies `sid ≤ SHORTTXID_MASK`
    (`sid.toNat < 2 ^ 48`). -/
theorem wireCmpctBlock_unserialize_shorttxids_le_mask {bs rest : List UInt8} {c : WireCmpctBlock}
    (hu : unserializeWireCmpctBlock bs = some (c, rest)) :
    ∀ sid ∈ c.shorttxids, sid ≤ SHORTTXID_MASK := by
  unfold unserializeWireCmpctBlock at hu
  cases h1 : ConsensusSer.unserializeBlockHeader bs with
  | none => simp [h1] at hu
  | some q1 =>
    rcases q1 with ⟨header, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : ConsensusSer.readUInt64LE bs1 with
    | none => simp [h2] at hu
    | some q2 =>
      rcases q2 with ⟨nonce, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : ConsensusSer.readCompactSize bs2 true with
      | none => simp [h3] at hu
      | some q3 =>
        rcases q3 with ⟨nShort, bs3⟩
        simp only [h3, Option.bind_some] at hu
        cases h4 : ConsensusSer.readList nShort.toNat unserializeShortID bs3 with
        | none => simp [h4] at hu
        | some q4 =>
          rcases q4 with ⟨shorttxids, bs4⟩
          simp only [h4, Option.bind_some] at hu
          cases h5 : ConsensusSer.readCompactSize bs4 true with
          | none => simp [h5] at hu
          | some q5 =>
            rcases q5 with ⟨nPre, bs5⟩
            simp only [h5, Option.bind_some] at hu
            cases h6 : ConsensusSer.readList nPre.toNat unserializePrefilledTx bs5 with
            | none => simp [h6] at hu
            | some q6 =>
              rcases q6 with ⟨prefilledtxn, bs6⟩
              simp only [h6, Option.bind_some] at hu
              split at hu
              · cases hu
              · simp only [Option.some.injEq, Prod.mk.injEq] at hu
                rcases hu with ⟨rfl, _⟩
                exact readList_forall (fun _ _ _ hs => shortID_unserialize_le_mask hs)
                  nShort.toNat bs3 shorttxids bs4 h4

/-- Exact 80-byte serialized header length for any compact block with a well-formed header. -/
theorem wireCmpctBlock_header_exact_80 (c : WireCmpctBlock) (hwf : c.header.WellFormed) :
    (ConsensusSer.serializeBlockHeader c.header).length = 80 :=
  ConsensusSer.blockHeader_len_80 c.header hwf.1 hwf.2

/-- Exact serialized short-TXID payload length (`6 * c.shorttxids.length`). -/
theorem serializeShortIDs_length (sids : List UInt64) :
    (ConsensusSer.serializeList serializeShortID sids).length = 6 * sids.length :=
  serializeList_length_const serializeShortID_length sids

/-- Minimum wire size of a serialized `CBlockHeaderAndShortTxIDs` message:
    80-byte header + 8-byte nonce + ≥1-byte shorttxid count + `6 * shorttxids.length` +
    ≥1-byte prefilled count (+ prefilled payload). -/
theorem wireCmpctBlock_min_wire_len (c : WireCmpctBlock) (hwf : c.header.WellFormed) :
    (serializeWireCmpctBlock c).length ≥ 80 + 8 + 1 + 6 * c.shorttxids.length + 1 := by
  unfold serializeWireCmpctBlock
  simp only [List.length_append]
  have hhdr : (ConsensusSer.serializeBlockHeader c.header).length = 80 :=
    wireCmpctBlock_header_exact_80 c hwf
  have hnonce : (Bytes.le64bytes c.nonce).length = 8 := rfl
  have hcs1 : (ConsensusSer.writeCompactSize (UInt64.ofNat c.shorttxids.length)).length ≥ 1 :=
    writeCompactSize_length_pos _
  have hsids : (ConsensusSer.serializeList serializeShortID c.shorttxids).length =
      6 * c.shorttxids.length :=
    serializeShortIDs_length c.shorttxids
  have hcs2 : (ConsensusSer.writeCompactSize (UInt64.ofNat c.prefilledtxn.length)).length ≥ 1 :=
    writeCompactSize_length_pos _
  omega

end CmpctBlock
