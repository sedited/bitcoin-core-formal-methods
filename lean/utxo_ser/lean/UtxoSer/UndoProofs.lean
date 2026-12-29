import UtxoSer.Types
import UtxoSer.Amount
import UtxoSer.Script
import UtxoSer.Undo
import ConsensusSer

namespace UtxoSer

/-!
# Bitcoin Core UTXO & Block Undo Wire Serialization Bijection Proofs

This module proves exact lossless wire serialization roundtrips and injectivity
for Bitcoin Core's UTXO database and `rev*.dat` block undo format:

1. `coinCode` (`(height << 1) | coinbase`) bit-packing bijection (`src/coins.h:74-89`,
   `src/undo.h:24-49`):
   - `coinCode_toNat`, `coinCode_decode`, `coinCode_decode_ne_zero`,
     `coinCode_injective`, `coinCode_encode_decode`
2. `TxOutCompression` wire roundtrip & injectivity (`src/compressor.h:113-116`):
   - `txOutCompression_roundtrip`, `txOutCompression_injective`
3. `Coin` wire roundtrip, injectivity & height bound (`src/coins.h:74-90`):
   - `coin_roundtrip`, `coin_injective`, `coin_prefix_free`, `unserializeCoin_nHeight_le`
4. `TxInUndo` wire roundtrip including the `nHeight > 0` dummy compatibility byte
   and arbitrary legacy `nVersionDummy` skipping (`src/undo.h:22-49`):
   - `txInUndo_roundtrip`, `txInUndo_roundtrip_height_zero`, `txInUndo_roundtrip_height_pos`,
     `txInUndo_eq_coin_of_height_zero`, `txInUndo_dummy_version_ignored`,
     `txInUndo_injective`, `txInUndo_prefix_free`
5. `CTxUndo` & `CBlockUndo` full wire roundtrip, injectivity & prefix-freeness
   (`src/undo.h:53-70`):
   - `txUndo_roundtrip`, `txUndo_injective`, `txUndo_prefix_free`,
     `blockUndo_roundtrip`, `blockUndo_roundtrip_exact`, `blockUndo_injective`,
     `blockUndo_prefix_free`
-/

/-! ### Well-formedness predicates for `TxUndo` and `BlockUndo` -/

/-- Well-formedness of a transaction undo record (`CTxUndo`):
    the spent-output vector length fits within `ConsensusSer.MAX_SIZE` and every
    spent `Coin` is well-formed. -/
def TxUndo.WellFormed (u : TxUndo) : Prop :=
  u.vprevout.length ≤ ConsensusSer.MAX_SIZE ∧
  ∀ c ∈ u.vprevout, c.WellFormed

/-- Well-formedness of a block undo record (`CBlockUndo`):
    the transaction-undo vector length fits within `ConsensusSer.MAX_SIZE` and every
    `TxUndo` entry is well-formed. -/
def BlockUndo.WellFormed (bu : BlockUndo) : Prop :=
  bu.vtxundo.length ≤ ConsensusSer.MAX_SIZE ∧
  ∀ u ∈ bu.vtxundo, u.WellFormed

/-! ### Section 1: `coinCode` (`2 * height + coinbase`) exact bit-packing bijection -/

private theorem nat_two_mul_or_one (k : Nat) : (2 * k) ||| 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i =>
    have h1 : Nat.testBit 1 (i + 1) = false := by
      simp [Nat.testBit_succ]
    rw [h1, Bool.or_false]
    simp only [Nat.testBit_succ]
    have hdiv : (2 * k + 1) / 2 = (2 * k) / 2 := by omega
    rw [hdiv]

private theorem nat_and_one_eq_mod_two (n : Nat) : n &&& 1 = n % 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases i with
  | zero =>
    simp [Nat.testBit_zero]
  | succ i =>
    have h1 : Nat.testBit 1 (i + 1) = false := by simp [Nat.testBit_succ]
    have hmod : (n % 2) / 2 = 0 := by omega
    rw [h1, Bool.and_false, Nat.testBit_succ, hmod, Nat.zero_testBit]

/-- Exact arithmetic value of `coinCode h cb = 2 * h + (if cb then 1 else 0)`
    whenever `h` fits in Bitcoin Core's 31-bit height field (`h.toNat ≤ MAX_COIN_HEIGHT`). -/
theorem coinCode_toNat (h : UInt32) (cb : Bool) (hh : h.toNat ≤ MAX_COIN_HEIGHT) :
    (coinCode h cb).toNat = 2 * h.toNat + (if cb then 1 else 0) := by
  unfold coinCode MAX_COIN_HEIGHT at *
  have hsh : (h <<< 1).toNat = 2 * h.toNat := by
    rw [UInt32.toNat_shiftLeft]
    have hmod : (1 : UInt32).toNat % 32 = 1 := rfl
    rw [hmod, Nat.shiftLeft_eq]
    omega
  cases cb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, UInt32.toNat_or, hsh, UInt32.toNat_zero,
      Nat.or_zero, Nat.add_zero]
  | true =>
    simp only [↓reduceIte, UInt32.toNat_or, hsh, UInt32.toNat_one, nat_two_mul_or_one]

/-- Exact decoding of `coinCode`: right-shifting by 1 recovers `h`, and testing bit 0
    recovers `cb`, for every 31-bit height `h.toNat ≤ MAX_COIN_HEIGHT`. -/
theorem coinCode_decode (h : UInt32) (cb : Bool) (hh : h.toNat ≤ MAX_COIN_HEIGHT) :
    (coinCode h cb) >>> 1 = h ∧ ((coinCode h cb) &&& 1 == 1) = cb := by
  have hnat := coinCode_toNat h cb hh
  constructor
  · apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_shiftRight, hnat]
    have hmod : (1 : UInt32).toNat % 32 = 1 := rfl
    rw [hmod]
    cases cb <;> simp <;> omega
  · have hand : ((coinCode h cb) &&& 1).toNat = if cb then 1 else 0 := by
      rw [UInt32.toNat_and, hnat, UInt32.toNat_one, nat_and_one_eq_mod_two]
      cases cb <;> simp <;> omega
    cases cb with
    | false =>
      have h0 : (coinCode h false) &&& 1 = 0 := UInt32.toNat_inj.mp (by simpa using hand)
      rw [h0]
      decide
    | true =>
      have h1 : (coinCode h true) &&& 1 = 1 := UInt32.toNat_inj.mp (by simpa using hand)
      rw [h1]
      decide

/-- Bit-0 decoding matching `unserializeCoinWith` / `unserializeTxInUndoWith` (`(code &&& 1) != 0`). -/
theorem coinCode_decode_ne_zero (h : UInt32) (cb : Bool) (hh : h.toNat ≤ MAX_COIN_HEIGHT) :
    ((coinCode h cb) &&& 1 != 0) = cb := by
  have hnat := coinCode_toNat h cb hh
  have hand : ((coinCode h cb) &&& 1).toNat = if cb then 1 else 0 := by
    rw [UInt32.toNat_and, hnat, UInt32.toNat_one, nat_and_one_eq_mod_two]
    cases cb <;> simp <;> omega
  cases cb with
  | false =>
    have h0 : (coinCode h false) &&& 1 = 0 := UInt32.toNat_inj.mp (by simpa using hand)
    rw [h0]
    decide
  | true =>
    have h1 : (coinCode h true) &&& 1 = 1 := UInt32.toNat_inj.mp (by simpa using hand)
    rw [h1]
    decide

/-- `coinCode` is injective on 31-bit heights × coinbase flags. -/
theorem coinCode_injective (h₁ h₂ : UInt32) (cb₁ cb₂ : Bool)
    (hh₁ : h₁.toNat ≤ MAX_COIN_HEIGHT) (hh₂ : h₂.toNat ≤ MAX_COIN_HEIGHT)
    (heq : coinCode h₁ cb₁ = coinCode h₂ cb₂) :
    h₁ = h₂ ∧ cb₁ = cb₂ := by
  have d₁ := coinCode_decode h₁ cb₁ hh₁
  have d₂ := coinCode_decode h₂ cb₂ hh₂
  constructor
  · rw [← d₁.1, heq, d₂.1]
  · rw [← d₁.2, heq, d₂.2]

/-- Right inverse / surjectivity of `coinCode`: every 32-bit `code` decodes into a valid
    31-bit height `code >>> 1 ≤ MAX_COIN_HEIGHT` and coinbase flag `(code &&& 1) != 0`
    that re-packs identically to `code`. -/
theorem coinCode_encode_decode (code : UInt32) :
    (code >>> 1).toNat ≤ MAX_COIN_HEIGHT ∧
    coinCode (code >>> 1) ((code &&& 1) != 0) = code := by
  have hlt := code.toNat_lt
  have hdiv : (code >>> 1).toNat = code.toNat / 2 := by
    rw [UInt32.toNat_shiftRight]
    have hmod : (1 : UInt32).toNat % 32 = 1 := rfl
    rw [hmod, Nat.shiftRight_eq_div_pow]
  have hle : (code >>> 1).toNat ≤ MAX_COIN_HEIGHT := by
    unfold MAX_COIN_HEIGHT
    omega
  refine ⟨hle, ?_⟩
  apply UInt32.toNat_inj.mp
  rw [coinCode_toNat (code >>> 1) ((code &&& 1) != 0) hle, hdiv]
  have hand : (code &&& 1).toNat = code.toNat % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_one, nat_and_one_eq_mod_two]
  by_cases hodd : code.toNat % 2 = 0
  · have hzero : code &&& 1 = 0 := UInt32.toNat_inj.mp (by rw [hand, hodd]; rfl)
    rw [hzero]
    simp
    omega
  · have hone : code &&& 1 = 1 := UInt32.toNat_inj.mp (by rw [hand]; change code.toNat % 2 = 1; omega)
    rw [hone]
    simp
    omega

/-! ### Section 2: Self-contained local Amount & Script compression roundtrip helpers -/

private theorem decompressAmount_compressAmount_local (n : Nat) :
    decompressAmount (compressAmount n) = n := by
  unfold compressAmount
  by_cases hn : n = 0
  · subst hn
    simp [decompressAmount]
  · have hneq : (n == 0) = false := beq_false_of_ne hn
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    have hrec := stripTrailingZeros_reconstruct 9 n 0
    have hbd := stripTrailingZeros_bound 9 n 0
    cases hst : stripTrailingZeros 9 n 0 with
    | mk m e =>
      rw [hst] at hrec hbd
      dsimp only at hrec hbd ⊢
      simp only [Nat.pow_zero, Nat.mul_one] at hrec
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by
        subst hm0
        simp at hrec
        exact hn hrec.symm
      by_cases he : e < 9
      · simp only [he, ↓reduceIte]
        have hmod_nz : m % 10 ≠ 0 := hbd.2.2 (by omega)
        have hd_pos : 1 ≤ m % 10 := by omega
        have hx_pos : 1 + (m / 10 * 9 + m % 10 - 1) * 10 + e ≠ 0 := by omega
        unfold decompressAmount
        have hx_beq : (1 + (m / 10 * 9 + m % 10 - 1) * 10 + e == 0) = false :=
          beq_false_of_ne hx_pos
        simp only [hx_beq, Bool.false_eq_true, ↓reduceIte]
        have hx_sub : 1 + (m / 10 * 9 + m % 10 - 1) * 10 + e - 1 =
            (m / 10 * 9 + (m % 10 - 1)) * 10 + e := by omega
        have he_eq : ((m / 10 * 9 + (m % 10 - 1)) * 10 + e) % 10 = e := by omega
        have hdiv10 : ((m / 10 * 9 + (m % 10 - 1)) * 10 + e) / 10 =
            m / 10 * 9 + (m % 10 - 1) := by omega
        have hmod9 : (m / 10 * 9 + (m % 10 - 1)) % 9 = m % 10 - 1 := by omega
        have hdiv9 : (m / 10 * 9 + (m % 10 - 1)) / 9 = m / 10 := by omega
        rw [hx_sub, he_eq, hdiv10]
        simp only [he, ↓reduceIte, hmod9, hdiv9]
        have hm_eq : m / 10 * 10 + (m % 10 - 1 + 1) = m := by omega
        rw [hm_eq, hrec]
      · simp only [he, ↓reduceIte]
        have he9 : e = 9 := by omega
        subst he9
        have hx_pos : 1 + (m - 1) * 10 + 9 ≠ 0 := by omega
        unfold decompressAmount
        have hx_beq : (1 + (m - 1) * 10 + 9 == 0) = false := beq_false_of_ne hx_pos
        simp only [hx_beq, Bool.false_eq_true, ↓reduceIte]
        have hx_sub : 1 + (m - 1) * 10 + 9 - 1 = (m - 1) * 10 + 9 := by omega
        have he_eq : ((m - 1) * 10 + 9) % 10 = 9 := by omega
        have hdiv10 : ((m - 1) * 10 + 9) / 10 = m - 1 := by omega
        rw [hx_sub, he_eq, hdiv10]
        have hnotlt : ¬ (9 < 9) := by omega
        simp only [hnotlt, ↓reduceIte]
        have hm_eq : m - 1 + 1 = m := by omega
        rw [hm_eq, hrec]

private theorem compressAmount_le_bound_local (n : Nat) :
    compressAmount n ≤ 10 * n + 10 := by
  unfold compressAmount
  by_cases hn : n = 0
  · subst hn; simp
  · have hneq : (n == 0) = false := beq_false_of_ne hn
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    have hrec := stripTrailingZeros_reconstruct 9 n 0
    have hbd := stripTrailingZeros_bound 9 n 0
    cases hst : stripTrailingZeros 9 n 0 with
    | mk m e =>
      rw [hst] at hrec hbd
      dsimp only at hrec hbd
      simp only [Nat.pow_zero, Nat.mul_one] at hrec
      have hpow_pos : 1 ≤ 10 ^ e := Nat.one_le_pow e 10 (by omega)
      have hm_le_n : m ≤ n := by
        calc m = m * 1 := (Nat.mul_one m).symm
          _ ≤ m * 10 ^ e := Nat.mul_le_mul_left m hpow_pos
          _ = n := hrec
      by_cases he : e < 9
      · simp only [he, ↓reduceIte]
        omega
      · simp only [he, ↓reduceIte]
        omega

private theorem compressedAmount_roundtrip_local (val : Int) (rest : List UInt8)
    (h0 : 0 ≤ val) (hmax : val ≤ (MAX_MONEY : Int)) :
    unserializeCompressedAmount (serializeCompressedAmount val ++ rest) = some (val, rest) := by
  unfold serializeCompressedAmount unserializeCompressedAmount
  rw [ConsensusSer.varIntDefault_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_true]
  have hval_lt : val < (2 ^ 63 : Int) := by
    unfold MAX_MONEY COIN at hmax
    omega
  have hu_nat : (Int64.ofInt val).toUInt64.toNat = val.toNat := by
    have hbv : (Int64.ofInt val).toUInt64.toNat = (BitVec.ofInt 64 val).toNat := rfl
    rw [hbv, BitVec.toNat_ofInt]
    have hmod : val % ((2 ^ 64 : Nat) : Int) = val := Int.emod_eq_of_lt h0 (by omega)
    rw [hmod]
  have hn_le : (Int64.ofInt val).toUInt64.toNat ≤ MAX_MONEY := by
    rw [hu_nat]
    omega
  have hcomp_lt : compressAmount (Int64.ofInt val).toUInt64.toNat < 2 ^ 64 := by
    have hbd := compressAmount_le_bound_local (Int64.ofInt val).toUInt64.toNat
    unfold MAX_MONEY COIN at hn_le
    omega
  have hround_u64 : decompressAmountU64 (compressAmountU64 (Int64.ofInt val).toUInt64) =
      (Int64.ofInt val).toUInt64 := by
    apply UInt64.toNat_inj.mp
    unfold decompressAmountU64 compressAmountU64
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt hcomp_lt, decompressAmount_compressAmount_local]
    exact Nat.mod_eq_of_lt (Int64.ofInt val).toUInt64.toNat_lt
  rw [hround_u64]
  exact Bytes.int64_roundtrip val (by omega) (by omega)

private theorem getD_eq_getElem_local (xs : List UInt8) (i : Nat) (h : i < xs.length) :
    xs.getD i 0 = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

private theorem list_drop_take_getElem_local (xs : List UInt8) (a b i : Nat)
    (hi : i < b) (hab : a + b ≤ xs.length) :
    ((xs.drop a).take b)[i]'(by simp; omega) = xs[a + i]'(by omega) := by
  simp [List.getElem_take, List.getElem_drop]

private theorem compressScript_decompressScript_local (codec : PubKeyCodec)
    (hcodec : codec.Lawful) (script : List UInt8) (nSize : Nat) (payload : List UInt8)
    (h : compressScriptWith codec script = some (nSize, payload)) :
    nSize < N_SPECIAL_SCRIPTS ∧
    payload.length = getSpecialScriptSize nSize ∧
    decompressScriptWith codec nSize payload = some script := by
  unfold compressScriptWith at h
  cases hk : isToKeyID script with
  | some p =>
    rw [hk] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    unfold isToKeyID at hk
    split at hk
    · next hcond =>
      simp only [Option.some.injEq] at hk
      subst hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨⟨hlen, h0⟩, h1⟩, h2⟩, h23⟩, h24⟩
      have hplen : ((script.drop 3).take 20).length = 20 := by simp [hlen]
      refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, by simp [getSpecialScriptSize, hplen], ?_⟩
      unfold decompressScriptWith
      simp only [hplen, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        have hget : ∀ k (hklt : k < script.length), script.getD k 0 = script[k]'hklt :=
          fun k hklt => getD_eq_getElem_local script k hklt
        by_cases hi0 : i = 0
        · subst hi0; rw [← hget 0 (by omega), h0]; rfl
        · by_cases hi1' : i = 1
          · subst hi1'; rw [← hget 1 (by omega), h1]; rfl
          · by_cases hi2' : i = 2
            · subst hi2'; rw [← hget 2 (by omega), h2]; rfl
            · by_cases hi23 : i = 23
              · subst hi23
                have hidx : ([OP_DUP, OP_HASH160, 20] ++ (script.drop 3).take 20 ++
                    [OP_EQUALVERIFY, OP_CHECKSIG])[23]'(by simpa using hi1) = OP_EQUALVERIFY := by
                  rw [List.getElem_append_right (by simp [hplen])]
                  simp [hplen]
                rw [hidx, ← h23, hget 23 (by omega)]
              · by_cases hi24 : i = 24
                · subst hi24
                  have hidx : ([OP_DUP, OP_HASH160, 20] ++ (script.drop 3).take 20 ++
                      [OP_EQUALVERIFY, OP_CHECKSIG])[24]'(by simpa using hi1) = OP_CHECKSIG := by
                    rw [List.getElem_append_right (by simp [hplen])]
                    simp [hplen]
                  rw [hidx, ← h24, hget 24 (by omega)]
                · rw [List.getElem_append_left (by simp [hplen]; omega)]
                  rw [List.getElem_append_right (by simp; omega)]
                  simp only [List.length_cons, List.length_nil, Nat.zero_add]
                  rw [list_drop_take_getElem_local script 3 20 (i - 3) (by omega) (by omega)]
                  congr 1
                  omega
    · cases hk
  | none =>
    rw [hk] at h
    cases hs : isToScriptID script with
    | some p =>
      rw [hs] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      unfold isToScriptID at hs
      split at hs
      · next hcond =>
        simp only [Option.some.injEq] at hs
        subst hs
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hlen, h0⟩, h1⟩, h22⟩
        have hplen : ((script.drop 2).take 20).length = 20 := by simp [hlen]
        refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, by simp [getSpecialScriptSize, hplen], ?_⟩
        unfold decompressScriptWith
        simp only [hplen, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 hi2
          have hget : ∀ k (hklt : k < script.length), script.getD k 0 = script[k]'hklt :=
            fun k hklt => getD_eq_getElem_local script k hklt
          by_cases hi0 : i = 0
          · subst hi0; rw [← hget 0 (by omega), h0]; rfl
          · by_cases hi1' : i = 1
            · subst hi1'; rw [← hget 1 (by omega), h1]; rfl
            · by_cases hi22 : i = 22
              · subst hi22
                have hidx : ([OP_HASH160, 20] ++ (script.drop 2).take 20 ++
                    [OP_EQUAL])[22]'(by simpa using hi1) = OP_EQUAL := by
                  rw [List.getElem_append_right (by simp [hplen])]
                  simp [hplen]
                rw [hidx, ← h22, hget 22 (by omega)]
              · rw [List.getElem_append_left (by simp [hplen]; omega)]
                rw [List.getElem_append_right (by simp; omega)]
                simp only [List.length_cons, List.length_nil, Nat.zero_add]
                rw [list_drop_take_getElem_local script 2 20 (i - 2) (by omega) (by omega)]
                congr 1
                omega
      · cases hs
    | none =>
      rw [hs] at h
      cases hcp : isToCompressedPubKey script with
      | some p =>
        rw [hcp] at h
        simp only [Option.some.injEq] at h
        subst h
        unfold isToCompressedPubKey at hcp
        split at hcp
        · next hcond =>
          simp only [Option.some.injEq] at hcp
          rcases hcp with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hlen, h0⟩, h34⟩, h1⟩
          have hplen : ((script.drop 2).take 32).length = 32 := by simp [hlen]
          have hget : ∀ k (hklt : k < script.length), script.getD k 0 = script[k]'hklt :=
            fun k hklt => getD_eq_getElem_local script k hklt
          rcases h1 with h1_2 | h1_3
          · have hnSize : (script.getD 1 0).toNat = 2 := by rw [h1_2]; rfl
            rw [hnSize]
            refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, by simp [getSpecialScriptSize, hplen], ?_⟩
            unfold decompressScriptWith
            simp only [hplen, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi1 hi2
              by_cases hi0 : i = 0
              · subst hi0; rw [← hget 0 (by omega), h0]; rfl
              · by_cases hi1' : i = 1
                · subst hi1'; rw [← hget 1 (by omega), h1_2]; rfl
                · by_cases hi34 : i = 34
                  · subst hi34
                    have hidx : ([33, 0x02] ++ (script.drop 2).take 32 ++
                        [OP_CHECKSIG])[34]'(by simpa using hi1) = OP_CHECKSIG := by
                      rw [List.getElem_append_right (by simp [hplen])]
                      simp [hplen]
                    rw [hidx, ← h34, hget 34 (by omega)]
                  · rw [List.getElem_append_left (by simp [hplen]; omega)]
                    rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_cons, List.length_nil, Nat.zero_add]
                    rw [list_drop_take_getElem_local script 2 32 (i - 2) (by omega) (by omega)]
                    congr 1
                    omega
          · have hnSize : (script.getD 1 0).toNat = 3 := by rw [h1_3]; rfl
            rw [hnSize]
            refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, by simp [getSpecialScriptSize, hplen], ?_⟩
            unfold decompressScriptWith
            simp only [hplen, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi1 hi2
              by_cases hi0 : i = 0
              · subst hi0; rw [← hget 0 (by omega), h0]; rfl
              · by_cases hi1' : i = 1
                · subst hi1'; rw [← hget 1 (by omega), h1_3]; rfl
                · by_cases hi34 : i = 34
                  · subst hi34
                    have hidx : ([33, 0x03] ++ (script.drop 2).take 32 ++
                        [OP_CHECKSIG])[34]'(by simpa using hi1) = OP_CHECKSIG := by
                      rw [List.getElem_append_right (by simp [hplen])]
                      simp [hplen]
                    rw [hidx, ← h34, hget 34 (by omega)]
                  · rw [List.getElem_append_left (by simp [hplen]; omega)]
                    rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_cons, List.length_nil, Nat.zero_add]
                    rw [list_drop_take_getElem_local script 2 32 (i - 2) (by omega) (by omega)]
                    congr 1
                    omega
        · cases hcp
      | none =>
        rw [hcp] at h
        unfold isToUncompressedPubKey at h
        by_cases hcond :
            (script.length == 67 &&
             script.getD 0 0 == 65 &&
             script.getD 66 0 == OP_CHECKSIG &&
             script.getD 1 0 == 0x04) = true
        · simp only [hcond, ↓reduceIte] at h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hlen, h0⟩, h66⟩, h1⟩
          by_cases hvalid : codec.isFullyValidUncompressed ((script.drop 1).take 65) = true
          · simp only [hvalid, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            let pk := (script.drop 1).take 65
            have hpk_len : pk.length = 65 := by simp [pk, hlen]
            have hget : ∀ k (hklt : k < script.length), script.getD k 0 = script[k]'hklt :=
              fun k hklt => getD_eq_getElem_local script k hklt
            have hpk0 : pk.getD 0 0 = 0x04 := by
              rw [getD_eq_getElem_local pk 0 (by omega)]
              have hstep := list_drop_take_getElem_local script 1 65 0 (by omega) (by omega)
              rw [← hget 1 (by omega), h1] at hstep
              exact hstep
            have hpk64 : pk.getD 64 0 = script.getD 65 0 := by
              rw [getD_eq_getElem_local pk 64 (by omega), hget 65 (by omega)]
              exact list_drop_take_getElem_local script 1 65 64 (by omega) (by omega)
            have hpk_x : (pk.drop 1).take 32 = (script.drop 2).take 32 := by
              apply List.ext_getElem
              · simp [pk, hlen]
              · intro i hi1 hi2
                have hi32 : i < 32 := by simp [pk, hlen] at hi1; exact hi1
                simp only [List.getElem_take, List.getElem_drop, pk]
                congr 1
                omega
            have hdec := hcodec pk hpk_len hpk0 hvalid
            rw [hpk64, hpk_x] at hdec
            have hplen : ((script.drop 2).take 32).length = 32 := by simp [hlen]
            have hrecon : [65] ++ pk ++ [OP_CHECKSIG] = script := by
              apply List.ext_getElem
              · simp [hpk_len, hlen]
              · intro i hi1 hi2
                by_cases hi0 : i = 0
                · subst hi0; rw [← hget 0 (by omega), h0]; rfl
                · by_cases hi66 : i = 66
                  · subst hi66
                    have hidx : ([65] ++ pk ++ [OP_CHECKSIG])[66]'(by simpa using hi1) = OP_CHECKSIG := by
                      rw [List.getElem_append_right (by simp [hpk_len])]
                      simp [hpk_len]
                    rw [hidx, ← h66, hget 66 (by omega)]
                  · rw [List.getElem_append_left (by simp [hpk_len]; omega)]
                    rw [List.getElem_append_right (by simp; omega)]
                    simp only [List.length_cons, List.length_nil, Nat.zero_add]
                    have := list_drop_take_getElem_local script 1 65 (i - 1) (by omega) (by omega)
                    simpa [pk, show 1 + (i - 1) = i by omega] using this
            by_cases hpar : (script.getD 65 0).toNat % 2 = 0
            · have htag_eq : 4 + (script.getD 65 0).toNat % 2 = 4 := by omega
              rw [htag_eq]
              have hdec' : codec.decompress 0x02 ((script.drop 2).take 32) = some pk := by
                rw [hpar] at hdec
                simpa using hdec
              refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, by simp [getSpecialScriptSize, hplen], ?_⟩
              unfold decompressScriptWith
              simp only [hplen, beq_self_eq_true, ↓reduceIte, hdec', hpk_len, hrecon]
            · have hpar1 : (script.getD 65 0).toNat % 2 = 1 := by omega
              have htag_eq : 4 + (script.getD 65 0).toNat % 2 = 5 := by omega
              rw [htag_eq]
              have hdec' : codec.decompress 0x03 ((script.drop 2).take 32) = some pk := by
                rw [hpar1] at hdec
                simpa using hdec
              refine ⟨by unfold N_SPECIAL_SCRIPTS; omega, by simp [getSpecialScriptSize, hplen], ?_⟩
              unfold decompressScriptWith
              simp only [hplen, beq_self_eq_true, ↓reduceIte, hdec', hpk_len, hrecon]
          · simp only [ite_eq_right hvalid] at h
            cases h
        · simp only [ite_eq_right hcond] at h
          cases h

private theorem compressedScript_roundtrip_local (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (script : List UInt8) (rest : List UInt8) (hlen : script.length ≤ MAX_SCRIPT_SIZE) :
    unserializeCompressedScriptWith codec (serializeCompressedScriptWith codec script ++ rest) =
      some (script, rest) := by
  unfold serializeCompressedScriptWith unserializeCompressedScriptWith
  cases hc : compressScriptWith codec script with
  | some p =>
    rcases p with ⟨nSize, payload⟩
    rcases compressScript_decompressScript_local codec hcodec script nSize payload hc with
      ⟨hlt, hplen, hdec⟩
    have hvar : [UInt8.ofNat nSize] = writeVarIntU32 (UInt32.ofNat nSize) := by
      unfold writeVarIntU32 ConsensusSer.writeVarIntNat
      have hu : (UInt32.ofNat nSize).toNat = nSize := by
        rw [UInt32.toNat_ofNat']
        unfold N_SPECIAL_SCRIPTS at hlt
        omega
      rw [hu]
      have h7f : nSize ≤ 0x7f := by unfold N_SPECIAL_SCRIPTS at hlt; omega
      have hmod : nSize % 128 = nSize := by unfold N_SPECIAL_SCRIPTS at hlt; omega
      simp [h7f, hmod]
    have hbytes : (UInt8.ofNat nSize :: payload) ++ rest =
        writeVarIntU32 (UInt32.ofNat nSize) ++ (payload ++ rest) := by
      rw [← hvar]
      simp
    rw [hbytes, varIntU32_roundtrip]
    have hu : (UInt32.ofNat nSize).toNat = nSize := by
      rw [UInt32.toNat_ofNat']
      unfold N_SPECIAL_SCRIPTS at hlt
      omega
    simp only [Option.bind_eq_bind, Option.bind_some, hu, hlt, ↓reduceIte]
    rw [← hplen, ConsensusSer.readBytes_append]
    simp only [Option.bind_some, hdec]
  | none =>
    rw [List.append_assoc, varIntU32_roundtrip]
    have hu : (UInt32.ofNat (script.length + N_SPECIAL_SCRIPTS)).toNat =
        script.length + N_SPECIAL_SCRIPTS := by
      rw [UInt32.toNat_ofNat']
      unfold MAX_SCRIPT_SIZE N_SPECIAL_SCRIPTS at *
      omega
    have hnotlt : ¬ (script.length + N_SPECIAL_SCRIPTS < N_SPECIAL_SCRIPTS) := by omega
    have hsub : script.length + N_SPECIAL_SCRIPTS - N_SPECIAL_SCRIPTS = script.length := by omega
    have hnotgt : ¬ (script.length > MAX_SCRIPT_SIZE) := by omega
    simp only [Option.bind_eq_bind, Option.bind_some, hu, hnotlt, ↓reduceIte, hsub, hnotgt]
    exact ConsensusSer.readBytes_append script rest

/-! ### Section 3: `TxOutCompression` wire roundtrip & injectivity -/

/-- Exact wire serialization roundtrip for `TxOutCompression` (`src/compressor.h:113-116`):
    for any lawful `PubKeyCodec`, valid `CAmount` in `[0, MAX_MONEY]`, and script of length
    `≤ MAX_SCRIPT_SIZE`, compressing and decompressing restores `out` bit-for-bit. -/
theorem txOutCompression_roundtrip (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (out : ConsensusSer.TxOut) (rest : List UInt8)
    (hval0 : 0 ≤ out.nValue) (hvalMax : out.nValue ≤ (MAX_MONEY : Int))
    (hlen : out.scriptPubKey.length ≤ MAX_SCRIPT_SIZE) :
    unserializeTxOutCompressionWith codec (serializeTxOutCompressionWith codec out ++ rest) =
      some (out, rest) := by
  unfold serializeTxOutCompressionWith unserializeTxOutCompressionWith
  rw [List.append_assoc, compressedAmount_roundtrip_local out.nValue _ hval0 hvalMax]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [compressedScript_roundtrip_local codec hcodec out.scriptPubKey rest hlen]
  simp

/-- `serializeTxOutCompressionWith` is injective on valid outputs. -/
theorem txOutCompression_injective (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (out₁ out₂ : ConsensusSer.TxOut)
    (hval0₁ : 0 ≤ out₁.nValue) (hvalMax₁ : out₁.nValue ≤ (MAX_MONEY : Int))
    (hlen₁ : out₁.scriptPubKey.length ≤ MAX_SCRIPT_SIZE)
    (hval0₂ : 0 ≤ out₂.nValue) (hvalMax₂ : out₂.nValue ≤ (MAX_MONEY : Int))
    (hlen₂ : out₂.scriptPubKey.length ≤ MAX_SCRIPT_SIZE)
    (heq : serializeTxOutCompressionWith codec out₁ = serializeTxOutCompressionWith codec out₂) :
    out₁ = out₂ := by
  have h1 := txOutCompression_roundtrip codec hcodec out₁ [] hval0₁ hvalMax₁ hlen₁
  have h2 := txOutCompression_roundtrip codec hcodec out₂ [] hval0₂ hvalMax₂ hlen₂
  rw [heq] at h1
  rw [h1] at h2
  cases h2
  rfl

/-! ### Section 4: `Coin` wire roundtrip (`src/coins.h:74-90`) -/

/-- Exact wire serialization roundtrip for `Coin` (`Coin::Serialize` / `Coin::Unserialize`
    in `src/coins.h:74-90`) with any lawful `PubKeyCodec`. -/
theorem coin_roundtrip (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c : Coin) (rest : List UInt8) (hc : c.WellFormed) :
    unserializeCoinWith codec (serializeCoinWith codec c ++ rest) = some (c, rest) := by
  rcases hc with ⟨hval0, hvalMax, hh, hlen⟩
  unfold serializeCoinWith unserializeCoinWith
  rw [List.append_assoc, varIntU32_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [(coinCode_decode c.nHeight c.fCoinBase hh).1,
    coinCode_decode_ne_zero c.nHeight c.fCoinBase hh,
    txOutCompression_roundtrip codec hcodec c.out rest hval0 hvalMax hlen]
  simp

/-- Prefix-freeness / self-delimiting framing for `Coin` serialization. -/
theorem coin_prefix_free (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c₁ c₂ : Coin) (r₁ r₂ : List UInt8) (hc₁ : c₁.WellFormed) (hc₂ : c₂.WellFormed)
    (heq : serializeCoinWith codec c₁ ++ r₁ = serializeCoinWith codec c₂ ++ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  have h1 := coin_roundtrip codec hcodec c₁ r₁ hc₁
  have h2 := coin_roundtrip codec hcodec c₂ r₂ hc₂
  rw [heq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `serializeCoinWith` is injective on well-formed `Coin` values. -/
theorem coin_injective (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c₁ c₂ : Coin) (hc₁ : c₁.WellFormed) (hc₂ : c₂.WellFormed)
    (heq : serializeCoinWith codec c₁ = serializeCoinWith codec c₂) :
    c₁ = c₂ :=
  (coin_prefix_free codec hcodec c₁ c₂ [] [] hc₁ hc₂ (by simpa using heq)).1

/-- Any `Coin` decoded by `unserializeCoinWith` automatically has a 31-bit height
    `c.nHeight.toNat ≤ MAX_COIN_HEIGHT`. -/
theorem unserializeCoin_nHeight_le (codec : PubKeyCodec)
    (bs : List UInt8) (c : Coin) (rest : List UInt8)
    (h : unserializeCoinWith codec bs = some (c, rest)) :
    c.nHeight.toNat ≤ MAX_COIN_HEIGHT := by
  unfold unserializeCoinWith at h
  cases hcode : readVarIntU32 bs with
  | none => simp [hcode] at h
  | some p1 =>
    rcases p1 with ⟨code, bs1⟩
    simp only [hcode, Option.bind_eq_bind, Option.bind_some] at h
    cases hout : unserializeTxOutCompressionWith codec bs1 with
    | none => simp [hout] at h
    | some p2 =>
      rcases p2 with ⟨out, bs2⟩
      simp only [hout, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _⟩
      exact (coinCode_encode_decode code).1

/-! ### Section 5: `TxInUndo` wire roundtrip (`src/undo.h:22-49`) -/

private theorem writeVarIntU32_zero : writeVarIntU32 0 = [0x00] := by
  decide

/-- When `c.nHeight = 0`, `TxInUndoFormatter` omits the legacy dummy compatibility byte
    and produces the exact same bytes as `Coin::Serialize`. -/
theorem txInUndo_eq_coin_of_height_zero (codec : PubKeyCodec) (c : Coin)
    (h0 : c.nHeight = 0) :
    serializeTxInUndoWith codec c = serializeCoinWith codec c := by
  unfold serializeTxInUndoWith serializeCoinWith
  have hnotgt : ¬ (c.nHeight > 0) := by
    rw [h0]
    decide
  simp [hnotgt]

/-- Exact wire serialization roundtrip for `TxInUndoFormatter` (`src/undo.h:22-49`),
    covering both `c.nHeight = 0` (no dummy byte) and `c.nHeight > 0` (`[0x00]` dummy byte). -/
theorem txInUndo_roundtrip (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c : Coin) (rest : List UInt8) (hc : c.WellFormed) :
    unserializeTxInUndoWith codec (serializeTxInUndoWith codec c ++ rest) = some (c, rest) := by
  rcases hc with ⟨hval0, hvalMax, hh, hlen⟩
  unfold serializeTxInUndoWith unserializeTxInUndoWith
  rw [List.append_assoc, List.append_assoc, varIntU32_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [(coinCode_decode c.nHeight c.fCoinBase hh).1,
    coinCode_decode_ne_zero c.nHeight c.fCoinBase hh]
  by_cases hpos : c.nHeight > 0
  · simp only [hpos, ↓reduceIte]
    rw [← writeVarIntU32_zero, varIntU32_roundtrip]
    simp only [Option.bind_some]
    rw [txOutCompression_roundtrip codec hcodec c.out rest hval0 hvalMax hlen]
    simp
  · simp only [hpos, ↓reduceIte, List.nil_append]
    rw [txOutCompression_roundtrip codec hcodec c.out rest hval0 hvalMax hlen]
    simp

/-- Explicit `nHeight = 0` branch of `txInUndo_roundtrip` (no legacy dummy byte emitted). -/
theorem txInUndo_roundtrip_height_zero (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c : Coin) (rest : List UInt8) (hc : c.WellFormed) (h0 : c.nHeight = 0) :
    serializeTxInUndoWith codec c =
      writeVarIntU32 (coinCode 0 c.fCoinBase) ++ serializeTxOutCompressionWith codec c.out ∧
    unserializeTxInUndoWith codec (serializeTxInUndoWith codec c ++ rest) = some (c, rest) := by
  refine ⟨?_, txInUndo_roundtrip codec hcodec c rest hc⟩
  rw [txInUndo_eq_coin_of_height_zero codec c h0]
  simp [serializeCoinWith, h0]

/-- Explicit `nHeight > 0` branch of `txInUndo_roundtrip` (`[0x00]` dummy compatibility byte
    emitted and consumed). -/
theorem txInUndo_roundtrip_height_pos (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c : Coin) (rest : List UInt8) (hc : c.WellFormed) (hpos : c.nHeight > 0) :
    serializeTxInUndoWith codec c =
      writeVarIntU32 (coinCode c.nHeight c.fCoinBase) ++ [0x00] ++
        serializeTxOutCompressionWith codec c.out ∧
    unserializeTxInUndoWith codec (serializeTxInUndoWith codec c ++ rest) = some (c, rest) := by
  refine ⟨?_, txInUndo_roundtrip codec hcodec c rest hc⟩
  simp [serializeTxInUndoWith, hpos]

/-- Backward compatibility with pre-0.15 `rev*.dat` files (`src/undo.h:41-47`):
    when `c.nHeight > 0`, any legacy `nVersionDummy : UInt32` varint between `coinCode`
    and `TxOutCompression` is skipped cleanly, recovering the exact same `Coin`. -/
theorem txInUndo_dummy_version_ignored (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c : Coin) (dummyVersion : UInt32) (rest : List UInt8)
    (hc : c.WellFormed) (hpos : c.nHeight > 0) :
    unserializeTxInUndoWith codec
      (writeVarIntU32 (coinCode c.nHeight c.fCoinBase) ++
        writeVarIntU32 dummyVersion ++
        serializeTxOutCompressionWith codec c.out ++ rest) =
      some (c, rest) := by
  rcases hc with ⟨hval0, hvalMax, hh, hlen⟩
  unfold unserializeTxInUndoWith
  rw [List.append_assoc, List.append_assoc, varIntU32_roundtrip]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [(coinCode_decode c.nHeight c.fCoinBase hh).1,
    coinCode_decode_ne_zero c.nHeight c.fCoinBase hh]
  simp only [hpos, ↓reduceIte]
  rw [varIntU32_roundtrip]
  simp only [Option.bind_some]
  rw [txOutCompression_roundtrip codec hcodec c.out rest hval0 hvalMax hlen]
  simp

/-- Prefix-freeness / self-delimiting framing for `TxInUndo` serialization. -/
theorem txInUndo_prefix_free (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c₁ c₂ : Coin) (r₁ r₂ : List UInt8) (hc₁ : c₁.WellFormed) (hc₂ : c₂.WellFormed)
    (heq : serializeTxInUndoWith codec c₁ ++ r₁ = serializeTxInUndoWith codec c₂ ++ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  have h1 := txInUndo_roundtrip codec hcodec c₁ r₁ hc₁
  have h2 := txInUndo_roundtrip codec hcodec c₂ r₂ hc₂
  rw [heq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `serializeTxInUndoWith` is injective on well-formed `Coin` values. -/
theorem txInUndo_injective (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (c₁ c₂ : Coin) (hc₁ : c₁.WellFormed) (hc₂ : c₂.WellFormed)
    (heq : serializeTxInUndoWith codec c₁ = serializeTxInUndoWith codec c₂) :
    c₁ = c₂ :=
  (txInUndo_prefix_free codec hcodec c₁ c₂ [] [] hc₁ hc₂ (by simpa using heq)).1

/-! ### Section 6: `CTxUndo` & `CBlockUndo` full wire roundtrip (`src/undo.h:53-70`) -/

/-- Exact wire serialization roundtrip for `CTxUndo` (`src/undo.h:53-60`). -/
theorem txUndo_roundtrip (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (u : TxUndo) (rest : List UInt8) (hu : u.WellFormed) :
    unserializeTxUndoWith codec (serializeTxUndoWith codec u ++ rest) = some (u, rest) := by
  rcases hu with ⟨hlen, hcoins⟩
  unfold serializeTxUndoWith unserializeTxUndoWith
  rw [List.append_assoc, Common.CompactSize.readCompactSize_encode u.vprevout.length _ hlen]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hcnt : (UInt64.ofNat u.vprevout.length).toNat = u.vprevout.length := by
    rw [UInt64.toNat_ofNat']
    unfold ConsensusSer.MAX_SIZE at hlen
    omega
  rw [hcnt]
  rw [ConsensusSer.readList_serializeList (P := Coin.WellFormed)
    (fun c r hc => txInUndo_roundtrip codec hcodec c r hc)
    u.vprevout rest hcoins]
  simp

/-- Prefix-freeness / self-delimiting framing for `CTxUndo` serialization. -/
theorem txUndo_prefix_free (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (u₁ u₂ : TxUndo) (r₁ r₂ : List UInt8) (hu₁ : u₁.WellFormed) (hu₂ : u₂.WellFormed)
    (heq : serializeTxUndoWith codec u₁ ++ r₁ = serializeTxUndoWith codec u₂ ++ r₂) :
    u₁ = u₂ ∧ r₁ = r₂ := by
  have h1 := txUndo_roundtrip codec hcodec u₁ r₁ hu₁
  have h2 := txUndo_roundtrip codec hcodec u₂ r₂ hu₂
  rw [heq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `serializeTxUndoWith` is injective on well-formed `TxUndo` values. -/
theorem txUndo_injective (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (u₁ u₂ : TxUndo) (hu₁ : u₁.WellFormed) (hu₂ : u₂.WellFormed)
    (heq : serializeTxUndoWith codec u₁ = serializeTxUndoWith codec u₂) :
    u₁ = u₂ :=
  (txUndo_prefix_free codec hcodec u₁ u₂ [] [] hu₁ hu₂ (by simpa using heq)).1

/-- Exact wire serialization roundtrip for `CBlockUndo` (`src/undo.h:63-69`):
    writing a block's undo data to `rev*.dat` and reading it back during a chain
    reorganization restores the exact list of spent UTXOs bit-for-bit. -/
theorem blockUndo_roundtrip (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (bu : BlockUndo) (rest : List UInt8) (hbu : bu.WellFormed) :
    unserializeBlockUndoWith codec (serializeBlockUndoWith codec bu ++ rest) = some (bu, rest) := by
  rcases hbu with ⟨hlen, htxs⟩
  unfold serializeBlockUndoWith unserializeBlockUndoWith
  rw [List.append_assoc, Common.CompactSize.readCompactSize_encode bu.vtxundo.length _ hlen]
  simp only [Option.bind_eq_bind, Option.bind_some]
  have hcnt : (UInt64.ofNat bu.vtxundo.length).toNat = bu.vtxundo.length := by
    rw [UInt64.toNat_ofNat']
    unfold ConsensusSer.MAX_SIZE at hlen
    omega
  rw [hcnt]
  rw [ConsensusSer.readList_serializeList (P := TxUndo.WellFormed)
    (fun u r hu => txUndo_roundtrip codec hcodec u r hu)
    bu.vtxundo rest htxs]
  simp

/-- Exact whole-record `CBlockUndo` roundtrip with no trailing bytes (`rest = []`). -/
theorem blockUndo_roundtrip_exact (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (bu : BlockUndo) (hbu : bu.WellFormed) :
    unserializeBlockUndoWith codec (serializeBlockUndoWith codec bu) = some (bu, []) := by
  simpa using blockUndo_roundtrip codec hcodec bu [] hbu

/-- Prefix-freeness / self-delimiting framing for `CBlockUndo` serialization
    (essential for sequentially framed records in `rev*.dat`). -/
theorem blockUndo_prefix_free (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (bu₁ bu₂ : BlockUndo) (r₁ r₂ : List UInt8)
    (hbu₁ : bu₁.WellFormed) (hbu₂ : bu₂.WellFormed)
    (heq : serializeBlockUndoWith codec bu₁ ++ r₁ = serializeBlockUndoWith codec bu₂ ++ r₂) :
    bu₁ = bu₂ ∧ r₁ = r₂ := by
  have h1 := blockUndo_roundtrip codec hcodec bu₁ r₁ hbu₁
  have h2 := blockUndo_roundtrip codec hcodec bu₂ r₂ hbu₂
  rw [heq] at h1
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `serializeBlockUndoWith` is injective on well-formed `BlockUndo` values. -/
theorem blockUndo_injective (codec : PubKeyCodec) (hcodec : codec.Lawful)
    (bu₁ bu₂ : BlockUndo) (hbu₁ : bu₁.WellFormed) (hbu₂ : bu₂.WellFormed)
    (heq : serializeBlockUndoWith codec bu₁ = serializeBlockUndoWith codec bu₂) :
    bu₁ = bu₂ :=
  (blockUndo_prefix_free codec hcodec bu₁ bu₂ [] [] hbu₁ hbu₂ (by simpa using heq)).1

end UtxoSer
