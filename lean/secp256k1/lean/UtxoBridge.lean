import Sign.Bip340Sound
import UtxoSer.ScriptProofs
import UtxoSer.UndoProofs

/-!
# Cross-Package Bridge: `secp256k1` × `utxo_ser`

Closes the sole remaining cryptographic hypothesis in `lean/utxo_ser` (`PubKeyCodec.Lawful`)
by proving `UtxoSer.secp256k1Codec.Lawful` using `lean/secp256k1`'s already-proved
primality (`Spec.p_prime` via `Prime.prime_p`), modular square root (`Group.sqrt_pow`),
curve non-zero Y (`Sign.y_ne_zero`), quadratic root uniqueness (`Sign.sq_eq_cases`),
and negation parity (`Sign.neg_val_parity`), while keeping `lean/utxo_ser` 100% Mathlib-free.

Instantiates all key `UtxoSer` script compression, `TxOutCompression`, `Coin`,
`TxInUndo`, `CTxUndo`, and `CBlockUndo` wire roundtrip, injectivity, and prefix-freeness
theorems unconditionally for `UtxoSer.secp256k1Codec`.
-/

namespace UtxoBridge

open Spec Sign Top Field

/-! ### 1. Field prime & square-root exponent agreement -/

/-- `UtxoSer.SECP256K1_P` equals `Spec.p = 2^256 - 2^32 - 977`. -/
theorem secp256k1_p_eq : UtxoSer.SECP256K1_P = Spec.p := by
  decide

/-- `UtxoSer.SECP256K1_P` equals `Field.P = 2^256 - 4294968273`. -/
theorem secp256k1_P_eq : UtxoSer.SECP256K1_P = Field.P := by
  decide

/-- `UtxoSer.SECP256K1_SQRT_EXP` equals `(Spec.p + 1) / 4`. -/
theorem secp256k1_sqrt_exp_eq : UtxoSer.SECP256K1_SQRT_EXP = (Spec.p + 1) / 4 := by
  unfold UtxoSer.SECP256K1_SQRT_EXP
  rw [secp256k1_p_eq]

/-! ### 2. Binary modular exponentiation specification -/

private theorem modPow_go_spec (m : Nat) (hm : 1 < m) :
    ∀ e b acc : Nat, acc < m → UtxoSer.modPow.go m b e acc = (acc * b ^ e) % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    intro b acc hacc
    unfold UtxoSer.modPow.go
    by_cases he : e = 0
    · subst he
      simp only [beq_self_eq_true, ↓reduceDIte, pow_zero, mul_one]
      exact (Nat.mod_eq_of_lt hacc).symm
    · have hbeq : (e == 0) = false := beq_false_of_ne he
      simp only [hbeq, Bool.false_eq_true, ↓reduceDIte]
      have hdiv_lt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      have hmod2 : e % 2 = 0 ∨ e % 2 = 1 := Nat.mod_two_eq_zero_or_one e
      rcases hmod2 with h0 | h1
      · simp only [h0, show ((0 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) hdiv_lt ((b * b) % m) acc hacc]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [← pow_two, ← pow_mul, show 2 * (e / 2) = e by omega]
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        have hacc' : (acc * b) % m < m := Nat.mod_lt _ (by omega)
        rw [ih (e / 2) hdiv_lt ((b * b) % m) ((acc * b) % m) hacc']
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        rw [← pow_two, ← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]

/-- `UtxoSer.modPow a e m` computes `(a ^ e) % m` for every modulus `m > 1`. -/
theorem modPow_eq_pow_mod (a e m : Nat) (hm : 1 < m) :
    UtxoSer.modPow a e m = (a ^ e) % m := by
  unfold UtxoSer.modPow
  have hnotle : ¬ (m ≤ 1) := by omega
  simp only [hnotle, ↓reduceIte]
  rw [modPow_go_spec m hm e (a % m) 1 hm, one_mul, ← Nat.pow_mod]

/-! ### 3. Big-endian 32-byte encoding/decoding bridge -/

/-- `UtxoSer.beNat` agrees identically with `Field.bval`. -/
theorem utxoBeNat_eq_bval (bs : List UInt8) : UtxoSer.beNat bs = Field.bval bs :=
  rfl

/-- `UtxoSer.be256Bytes` agrees identically with `Spec.be32`. -/
theorem be256Bytes_eq_be32 (n : Nat) : UtxoSer.be256Bytes n = Spec.be32 n := by
  unfold UtxoSer.be256Bytes Spec.be32
  apply List.map_congr_left
  intro i _
  have hpow : 2 ^ (8 * (31 - i)) = 256 ^ (31 - i) := by
    rw [pow_mul]
    norm_num
  rw [hpow]
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_mod]

/-- Encoding a 32-byte big-endian natural number back to 32 bytes is the identity. -/
theorem be256Bytes_beNat (bs : List UInt8) (hlen : bs.length = 32) :
    UtxoSer.be256Bytes (UtxoSer.beNat bs) = bs := by
  rw [be256Bytes_eq_be32, utxoBeNat_eq_bval]
  exact Top.be32_bval bs hlen

/-- The parity of `UtxoSer.beNat bs` for a 32-byte big-endian integer is the parity of its
    least-significant byte (`bs.getD 31 0`). -/
theorem beNat_mod_two (bs : List UInt8) (hlen : bs.length = 32) :
    UtxoSer.beNat bs % 2 = (bs.getD 31 0).toNat % 2 := by
  have hsplit : bs = bs.take 31 ++ [bs[31]'(by omega)] := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      by_cases hi : i < 31
      · rw [List.getElem_append_left (by simp [hlen]; omega), List.getElem_take]
      · have hi31 : i = 31 := by omega
        subst hi31
        rw [List.getElem_append_right (by simp [hlen])]
        simp [hlen]
  have hget : bs.getD 31 0 = bs[31]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [hget]
  conv_lhs => rw [hsplit]
  rw [utxoBeNat_eq_bval, Top.bval_snoc]
  omega

/-! ### 4. Proof of `UtxoSer.secp256k1Codec.Lawful` -/

private theorem pk_split_65 (pk : List UInt8) (hlen : pk.length = 65) (hhead : pk.getD 0 0 = 0x04) :
    pk = 0x04 :: ((pk.drop 1).take 32 ++ (pk.drop 33).take 32) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    match i with
    | 0 =>
      simp only [List.getElem_cons_zero]
      have h0 : pk.getD 0 0 = pk[0]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, hlen]
      rw [← h0, hhead]
    | j + 1 =>
      simp only [List.getElem_cons_succ]
      by_cases hj : j < 32
      · rw [List.getElem_append_left (by simp [hlen]; omega)]
        simp
      · rw [List.getElem_append_right (by simp [hlen]; omega)]
        simp only [List.length_take, List.length_drop, hlen, show 65 - 1 = 64 from rfl,
          show min 32 64 = 32 from rfl, List.getElem_take, List.getElem_drop]
        congr 1
        omega

/-- **Main Bridge Theorem**: Bitcoin Core's pure-Lean secp256k1 public-key codec
    `UtxoSer.secp256k1Codec` satisfies `UtxoSer.PubKeyCodec.Lawful`. -/
theorem secp256k1Codec_lawful : UtxoSer.secp256k1Codec.Lawful := by
  intro pk hlen hhead hvalid
  dsimp only
  simp only [UtxoSer.secp256k1Codec] at hvalid ⊢
  unfold UtxoSer.secp256k1IsValidUncompressed at hvalid
  have hcond : (pk.length == 65 && pk.getD 0 0 == 0x04) = true := by
    rw [hlen, hhead]
    rfl
  simp only [hcond, ↓reduceIte, decide_eq_true_eq] at hvalid
  rw [secp256k1_p_eq] at hvalid
  set xBytes := (pk.drop 1).take 32
  set yBytes := (pk.drop 33).take 32
  set x := UtxoSer.beNat xBytes
  set y := UtxoSer.beNat yBytes
  rcases hvalid with ⟨hxlt, hylt, hcurve⟩
  have hxLen : xBytes.length = 32 := by simp [xBytes, hlen]
  have hyLen : yBytes.length = 32 := by simp [yBytes, hlen]
  have hp_gt1 : 1 < Spec.p := by decide
  have hp_pos : 0 < Spec.p := by omega
  -- Lift coordinates to `Spec.F = ZMod Spec.p`
  let X : Spec.F := (x : Spec.F)
  let Y : Spec.F := (y : Spec.F)
  have hXval : X.val = x := ZMod.val_natCast_of_lt hxlt
  have hYval : Y.val = y := ZMod.val_natCast_of_lt hylt
  have hY2 : Y ^ 2 = X ^ 3 + 7 := by
    have hcast : ((y * y : Nat) : Spec.F) = ((x * x * x + 7 : Nat) : Spec.F) :=
      (ZMod.natCast_eq_natCast_iff' (y * y) (x * x * x + 7) Spec.p).mpr hcurve
    push_cast at hcast
    simpa [X, Y, pow_two, pow_succ, mul_assoc] using hcast
  have hY0 : Y ≠ 0 := Sign.y_ne_zero X Y hY2
  have hy0_ne : y ≠ 0 := by
    intro h0
    apply hY0
    exact (ZMod.val_eq_zero Y).mp (by rw [hYval, h0])
  -- Compute parity of `y` from byte 64 of `pk`
  have hpk64 : pk.getD 64 0 = yBytes.getD 31 0 := by
    have h1 : pk.getD 64 0 = pk[64]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hlen]
    have h2 : yBytes.getD 31 0 = yBytes[31]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, hyLen]
    rw [h1, h2]
    simp [yBytes]
  have hy_par : y % 2 = (pk.getD 64 0).toNat % 2 := by
    rw [hpk64]
    exact beNat_mod_two yBytes hyLen
  -- Unfold decompression
  set tag : UInt8 := if (pk.getD 64 0).toNat % 2 == 1 then 0x03 else 0x02
  change UtxoSer.secp256k1Decompress tag xBytes = some pk
  unfold UtxoSer.secp256k1Decompress
  have htag_ok : (tag == 0x02 || tag == 0x03) = true := by
    dsimp only [tag]
    split <;> decide
  have hpre : ((tag == 0x02 || tag == 0x03) && xBytes.length == 32) = true := by
    simp [htag_ok, hxLen]
  rw [ite_eq_left hpre]
  dsimp only
  rw [secp256k1_p_eq, secp256k1_sqrt_exp_eq]
  have hnotge : ¬ (UtxoSer.beNat xBytes ≥ Spec.p) := by omega
  rw [ite_eq_right hnotge]
  -- Evaluate modular square root via `modPow_eq_pow_mod` and `Group.sqrt_pow`
  set rhs := (x * x * x + 7) % Spec.p
  set y0 := UtxoSer.modPow rhs ((Spec.p + 1) / 4) Spec.p
  have hrhs_lt : rhs < Spec.p := Nat.mod_lt _ hp_pos
  have hrhs_F : (rhs : Spec.F) = Y ^ 2 := by
    rw [ZMod.natCast_mod]
    push_cast
    rw [hY2]
    simp [X, pow_succ, mul_assoc]
  have hy0_eq : y0 = rhs ^ ((Spec.p + 1) / 4) % Spec.p :=
    modPow_eq_pow_mod rhs ((Spec.p + 1) / 4) Spec.p hp_gt1
  have hy0_lt : y0 < Spec.p := by
    rw [hy0_eq]
    exact Nat.mod_lt _ hp_pos
  let Y0 : Spec.F := (y0 : Spec.F)
  have hY0val : Y0.val = y0 := ZMod.val_natCast_of_lt hy0_lt
  have hY0_def : Y0 = (Y ^ 2) ^ ((Spec.p + 1) / 4) := by
    dsimp only [Y0]
    rw [hy0_eq, ZMod.natCast_mod, Nat.cast_pow, hrhs_F]
  have hY0_sq : Y0 ^ 2 = Y ^ 2 := by
    rw [hY0_def]
    exact Group.sqrt_pow (Y ^ 2) (pow_ne_zero 2 hY0) ⟨Y, by ring⟩
  have hcheck_eq : (y0 * y0) % Spec.p = rhs := by
    have hcast : ((y0 * y0 : Nat) : Spec.F) = (rhs : Spec.F) := by
      push_cast
      rw [← pow_two]
      exact hY0_sq.trans hrhs_F.symm
    have hmod := (ZMod.natCast_eq_natCast_iff' (y0 * y0) rhs Spec.p).mp hcast
    rw [hmod, Nat.mod_eq_of_lt hrhs_lt]
  have hcheck_false : ((y0 * y0) % Spec.p != rhs) = false := by
    rw [hcheck_eq]
    simp
  simp only [hcheck_false, Bool.false_eq_true, ↓reduceIte]
  -- Select the unique root matching the parity of `y` via `Sign.sq_eq_cases` and `Sign.neg_val_parity`
  have hcases : Y0 = Y ∨ Y0 = -Y := Sign.sq_eq_cases Y0 Y hY0_sq
  have hwant : (tag == 0x03) = (y % 2 == 1) := by
    dsimp only [tag]
    rw [← hy_par]
    have h01 : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
    rcases h01 with h0 | h1
    · simp [h0]
    · simp [h1]
  have hy_rec :
      (if (y0 % 2 == 1) == (tag == 0x03) then y0 else if y0 == 0 then 0 else Spec.p - y0) = y := by
    rw [hwant]
    rcases hcases with hpos | hneg
    · have hy0_y : y0 = y := by rw [← hY0val, hpos, hYval]
      rw [hy0_y]
      simp
    · have hy0_neg : y0 = Spec.p - y := by
        rw [← hY0val, hneg, ZMod.neg_val, ite_eq_right hY0, hYval]
      have hy0_ne0 : y0 ≠ 0 := by omega
      have hpar_neg : y0 % 2 = 1 - y % 2 := by
        rw [← hY0val, hneg, Sign.neg_val_parity Y hY0, hYval]
      have hpar_ne : ((y0 % 2 == 1) == (y % 2 == 1)) = false := by
        have h01 : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
        rcases h01 with h0 | h1
        · simp [hpar_neg, h0]
        · simp [hpar_neg, h1]
      have hne0_beq : (y0 == 0) = false := beq_false_of_ne hy0_ne0
      simp only [hpar_ne, hne0_beq, Bool.false_eq_true, ↓reduceIte]
      omega
  rw [hy_rec, be256Bytes_beNat yBytes hyLen, List.cons_append]
  rw [← pk_split_65 pk hlen hhead]

/-! ### 5. Unconditional `UtxoSer` instantiations (zero `PubKeyCodec.Lawful` hypothesis) -/

/-- Unconditional uncompressed P2PK roundtrip (templates 4 & 5, `67 B → 33 B → 67 B`)
    for Bitcoin Core's default `secp256k1Codec`. -/
theorem decompressScript_compressScript_p2pk_uncompressed_unconditional
    (pk : List UInt8) (hlen : pk.length = 65) (hhead : pk.getD 0 0 = 0x04)
    (hvalid : UtxoSer.secp256k1IsValidUncompressed pk = true) :
    let script := [65] ++ pk ++ [UtxoSer.OP_CHECKSIG]
    (UtxoSer.compressScript script >>= fun p => UtxoSer.decompressScript p.1 p.2) =
      some script :=
  UtxoSer.decompressScript_compressScript_p2pk_uncompressed
    UtxoSer.secp256k1Codec secp256k1Codec_lawful pk hlen hhead hvalid

/-- Unconditional unified `CompressScript` / `DecompressScript` roundtrip across all
    6 special templates (P2PKH, P2SH, compressed P2PK, uncompressed P2PK) and raw scripts. -/
theorem decompressScript_compressScript_unified_unconditional
    (script : List UInt8) (hlen : script.length ≤ UtxoSer.MAX_SCRIPT_SIZE) :
    (match UtxoSer.compressScript script with
     | some (nSize, payload) => UtxoSer.decompressScript nSize payload
     | none => if script.length ≤ UtxoSer.MAX_SCRIPT_SIZE then some script else none) =
      some script :=
  UtxoSer.decompressScript_compressScript_unified
    UtxoSer.secp256k1Codec secp256k1Codec_lawful script hlen

/-- Unconditional `ScriptCompression` wire roundtrip (`src/compressor.h:54-96`)
    for all 6 special templates and all raw scripts of length `≤ MAX_SCRIPT_SIZE`. -/
theorem compressedScript_wire_roundtrip_unconditional
    (script rest : List UInt8) (hlen : script.length ≤ UtxoSer.MAX_SCRIPT_SIZE) :
    UtxoSer.unserializeCompressedScript (UtxoSer.serializeCompressedScript script ++ rest) =
      some (script, rest) :=
  UtxoSer.compressedScript_wire_roundtrip
    UtxoSer.secp256k1Codec secp256k1Codec_lawful script rest hlen

/-- Unconditional `TxOutCompression` wire roundtrip (`src/compressor.h:113-116`). -/
theorem txOutCompression_roundtrip_unconditional
    (out : ConsensusSer.TxOut) (rest : List UInt8)
    (hval0 : 0 ≤ out.nValue) (hvalMax : out.nValue ≤ (UtxoSer.MAX_MONEY : Int))
    (hlen : out.scriptPubKey.length ≤ UtxoSer.MAX_SCRIPT_SIZE) :
    UtxoSer.unserializeTxOutCompression (UtxoSer.serializeTxOutCompression out ++ rest) =
      some (out, rest) :=
  UtxoSer.txOutCompression_roundtrip
    UtxoSer.secp256k1Codec secp256k1Codec_lawful out rest hval0 hvalMax hlen

/-- Unconditional `Coin` wire roundtrip (`src/coins.h:74-90`). -/
theorem coin_roundtrip_unconditional
    (c : UtxoSer.Coin) (rest : List UInt8) (hc : c.WellFormed) :
    UtxoSer.unserializeCoin (UtxoSer.serializeCoin c ++ rest) = some (c, rest) :=
  UtxoSer.coin_roundtrip UtxoSer.secp256k1Codec secp256k1Codec_lawful c rest hc

/-- Unconditional `Coin` wire injectivity. -/
theorem coin_injective_unconditional
    (c₁ c₂ : UtxoSer.Coin) (hc₁ : c₁.WellFormed) (hc₂ : c₂.WellFormed)
    (heq : UtxoSer.serializeCoin c₁ = UtxoSer.serializeCoin c₂) :
    c₁ = c₂ :=
  UtxoSer.coin_injective UtxoSer.secp256k1Codec secp256k1Codec_lawful c₁ c₂ hc₁ hc₂ heq

/-- Unconditional `TxInUndo` wire roundtrip (`src/undo.h:22-49`), covering both
    `nHeight = 0` and `nHeight > 0` (legacy compatibility dummy byte). -/
theorem txInUndo_roundtrip_unconditional
    (c : UtxoSer.Coin) (rest : List UInt8) (hc : c.WellFormed) :
    UtxoSer.unserializeTxInUndo (UtxoSer.serializeTxInUndo c ++ rest) = some (c, rest) :=
  UtxoSer.txInUndo_roundtrip UtxoSer.secp256k1Codec secp256k1Codec_lawful c rest hc

/-- Unconditional `TxInUndo` backward compatibility with pre-0.15 `rev*.dat` legacy
    `nVersionDummy` varints (`src/undo.h:41-47`). -/
theorem txInUndo_dummy_version_ignored_unconditional
    (c : UtxoSer.Coin) (dummyVersion : UInt32) (rest : List UInt8)
    (hc : c.WellFormed) (hpos : c.nHeight > 0) :
    UtxoSer.unserializeTxInUndo
      (UtxoSer.writeVarIntU32 (UtxoSer.coinCode c.nHeight c.fCoinBase) ++
        UtxoSer.writeVarIntU32 dummyVersion ++
        UtxoSer.serializeTxOutCompression c.out ++ rest) =
      some (c, rest) :=
  UtxoSer.txInUndo_dummy_version_ignored
    UtxoSer.secp256k1Codec secp256k1Codec_lawful c dummyVersion rest hc hpos

/-- Unconditional `CTxUndo` wire roundtrip (`src/undo.h:53-60`). -/
theorem txUndo_roundtrip_unconditional
    (u : UtxoSer.TxUndo) (rest : List UInt8) (hu : u.WellFormed) :
    UtxoSer.unserializeTxUndo (UtxoSer.serializeTxUndo u ++ rest) = some (u, rest) :=
  UtxoSer.txUndo_roundtrip UtxoSer.secp256k1Codec secp256k1Codec_lawful u rest hu

/-- Unconditional `CBlockUndo` full reorg-restoration wire roundtrip (`src/undo.h:63-69`),
    with arbitrary trailing stream bytes. -/
theorem blockUndo_roundtrip_unconditional
    (bu : UtxoSer.BlockUndo) (rest : List UInt8) (hbu : bu.WellFormed) :
    UtxoSer.unserializeBlockUndo (UtxoSer.serializeBlockUndo bu ++ rest) = some (bu, rest) :=
  UtxoSer.blockUndo_roundtrip UtxoSer.secp256k1Codec secp256k1Codec_lawful bu rest hbu

/-- Unconditional whole-record `CBlockUndo` reorg-restoration wire roundtrip (`rest = []`). -/
theorem blockUndo_roundtrip_exact_unconditional
    (bu : UtxoSer.BlockUndo) (hbu : bu.WellFormed) :
    UtxoSer.unserializeBlockUndo (UtxoSer.serializeBlockUndo bu) = some (bu, []) :=
  UtxoSer.blockUndo_roundtrip_exact UtxoSer.secp256k1Codec secp256k1Codec_lawful bu hbu

/-- Unconditional `CBlockUndo` wire prefix-freeness (self-delimiting framing in `rev*.dat`). -/
theorem blockUndo_prefix_free_unconditional
    (bu₁ bu₂ : UtxoSer.BlockUndo) (r₁ r₂ : List UInt8)
    (hbu₁ : bu₁.WellFormed) (hbu₂ : bu₂.WellFormed)
    (heq : UtxoSer.serializeBlockUndo bu₁ ++ r₁ = UtxoSer.serializeBlockUndo bu₂ ++ r₂) :
    bu₁ = bu₂ ∧ r₁ = r₂ :=
  UtxoSer.blockUndo_prefix_free
    UtxoSer.secp256k1Codec secp256k1Codec_lawful bu₁ bu₂ r₁ r₂ hbu₁ hbu₂ heq

/-- Unconditional `CBlockUndo` wire injectivity. -/
theorem blockUndo_injective_unconditional
    (bu₁ bu₂ : UtxoSer.BlockUndo) (hbu₁ : bu₁.WellFormed) (hbu₂ : bu₂.WellFormed)
    (heq : UtxoSer.serializeBlockUndo bu₁ = UtxoSer.serializeBlockUndo bu₂) :
    bu₁ = bu₂ :=
  UtxoSer.blockUndo_injective
    UtxoSer.secp256k1Codec secp256k1Codec_lawful bu₁ bu₂ hbu₁ hbu₂ heq

end UtxoBridge
