import UtxoSer
import UtxoSer.Ffi
import Common.BoundEmit

open UtxoSer
open BoundEmit

abbrev ScriptCompression := List UInt8
abbrev AmountCompression := Int
abbrev TxOutCompression := ConsensusSer.TxOut
abbrev TxInUndoFormatter := Coin
abbrev CTxUndo := TxUndo
abbrev CBlockUndo := BlockUndo
abbrev BlockStatus := UInt32
abbrev CDiskBlockIndex := DiskBlockIndex

theorem scriptCompression_roundtrip (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (s : ScriptCompression) (rest : List UInt8) (hlen : s.length ≤ MAX_SCRIPT_SIZE) :
    unserializeCompressedScriptWith codec (serializeCompressedScriptWith codec s ++ rest) =
      some (s, rest) :=
  compressedScript_wire_roundtrip codec hlaw s rest hlen

theorem amountCompression_roundtrip (v : AmountCompression) (rest : List UInt8)
    (h0 : 0 ≤ v) (hmax : v ≤ (MAX_MONEY : Int)) :
    unserializeCompressedAmount (serializeCompressedAmount v ++ rest) = some (v, rest) :=
  compressedAmount_wire_roundtrip v rest h0 hmax

theorem txOutCompression_bridge_roundtrip (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (out : TxOutCompression) (rest : List UInt8)
    (h0 : 0 ≤ out.nValue) (hmax : out.nValue ≤ (MAX_MONEY : Int))
    (hlen : out.scriptPubKey.length ≤ MAX_SCRIPT_SIZE) :
    unserializeTxOutCompressionWith codec (serializeTxOutCompressionWith codec out ++ rest) =
      some (out, rest) :=
  txOutCompression_roundtrip codec hlaw out rest h0 hmax hlen

theorem txInUndoFormatter_roundtrip (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (c : TxInUndoFormatter) (rest : List UInt8) (hwf : c.WellFormed) :
    unserializeTxInUndoWith codec (serializeTxInUndoWith codec c ++ rest) = some (c, rest) :=
  txInUndo_roundtrip codec hlaw c rest hwf

theorem cTxUndo_roundtrip (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (u : CTxUndo) (rest : List UInt8) (hwf : u.WellFormed) :
    unserializeTxUndoWith codec (serializeTxUndoWith codec u ++ rest) = some (u, rest) :=
  txUndo_roundtrip codec hlaw u rest hwf

theorem cBlockUndo_roundtrip (codec : PubKeyCodec) (hlaw : codec.Lawful)
    (bu : CBlockUndo) (rest : List UInt8) (hwf : bu.WellFormed) :
    unserializeBlockUndoWith codec (serializeBlockUndoWith codec bu ++ rest) = some (bu, rest) :=
  blockUndo_roundtrip codec hlaw bu rest hwf

theorem blockStatus_masks_disjoint :
    (BLOCK_VALID_UNKNOWN : BlockStatus) = 0 ∧
    (BLOCK_VALID_MASK &&& BLOCK_HAVE_MASK) = 0 ∧
    (BLOCK_HAVE_MASK &&& BLOCK_FAILED_MASK) = 0 ∧
    (BLOCK_OPT_WITNESS &&& BLOCK_STATUS_RESERVED) = 0 := by
  decide

theorem cDiskBlockIndex_roundtrip (idx : CDiskBlockIndex) (rest : List UInt8)
    (hwf : idx.WellFormed) :
    unserializeDiskBlockIndex (serializeDiskBlockIndex idx ++ rest) = some (idx, rest) :=
  diskBlockIndex_roundtrip idx rest hwf

theorem compressScript_decompressScript_p2pkh (h : List UInt8) (hlen : h.length = 20) :
    let script := [OP_DUP, OP_HASH160, 20] ++ h ++ [OP_EQUALVERIFY, OP_CHECKSIG]
    compressScript script = some (0, h) ∧ decompressScript 0 h = some script := by
  refine ⟨compressScript_p2pkh secp256k1Codec h hlen, ?_⟩
  simp [decompressScript, decompressScriptWith, hlen]

private def exportedTheorems : List Lean.Name := [
  ``decompressAmount_compressAmount,
  ``compressAmount_decompressAmount,
  ``compressAmount_bijective,
  ``decompressAmount_bijective,
  ``compressAmount_le_nine_mul,
  ``compressAmount_lt_u64_of_le_max_money,
  ``decompressAmountU64_compressAmountU64,
  ``compressedAmount_wire_roundtrip,
  ``serializeCompressedAmount_prefix_free,
  ``serializeCompressedAmount_injective,
  ``compressScript_p2pkh,
  ``compressScript_p2sh,
  ``compressScript_p2pk_compressed,
  ``compressScript_p2pk_uncompressed,
  ``decompressScriptWith_compressScriptWith,
  ``decompressScript_compressScript_unified,
  ``compressedScript_wire_roundtrip,
  ``compressedScript_oversize_returns_op_return,
  ``compressedScript_invalid_special_returns_empty,
  ``compressedScript_special_strictly_shorter,
  ``coinCode_toNat,
  ``coinCode_decode,
  ``txOutCompression_roundtrip,
  ``coin_roundtrip,
  ``coin_injective,
  ``coin_prefix_free,
  ``txInUndo_roundtrip,
  ``txInUndo_eq_coin_of_height_zero,
  ``txInUndo_dummy_version_ignored,
  ``txUndo_roundtrip,
  ``blockUndo_roundtrip,
  ``blockUndo_injective,
  ``flatFilePos_roundtrip,
  ``flatFilePos_canonical,
  ``diskBlockIndex_roundtrip,
  ``diskBlockIndex_header_80,
  ``diskBlockIndex_unserialize_wellFormed,
  ``diskBlockIndex_omitted_fields_zero,
  ``diskBlockIndex_undo_subset_data_roundtrip,
  ``diskBlockIndex_pruned_max_wire_bytes,
  ``compressedAmount_varint_le_10,
  ``serializeCompressedAmount_le_10,
  ``compressedScript_p2pkh_exact_21,
  ``compressedScript_p2sh_exact_21,
  ``compressedScript_p2pk_exact_33,
  ``compressedScript_wire_le,
  ``compressedScript_wire_max_bytes,
  ``coin_wire_max_bytes_bound,
  ``coin_wire_p2pkh_le_36,
  ``coin_wire_p2sh_le_36,
  ``flatFilePos_wire_le_15,
  ``diskBlockIndex_wire_le_125,
  ``diskBlockIndex_pruned_lt_full,
  ``scriptCompression_roundtrip,
  ``amountCompression_roundtrip,
  ``txOutCompression_bridge_roundtrip,
  ``txInUndoFormatter_roundtrip,
  ``cTxUndo_roundtrip,
  ``cBlockUndo_roundtrip,
  ``blockStatus_masks_disjoint,
  ``cDiskBlockIndex_roundtrip,
  ``compressScript_decompressScript_p2pkh,
  ``serializeCompressedAmount_tight_10,
  ``compressedScript_p2pkh_exists,
  ``compressedScript_p2sh_exists,
  ``compressedScript_p2pk_exists,
  ``flatFilePos_wire_tight_15,
  ``compressedScript_p2pkh_exact_21_spec,
  ``compressedScript_p2sh_exact_21_spec,
  ``compressedScript_p2pk_exact_33_spec,
  ``diskBlockIndex_pruned_max_wire_bytes_le
]

private def exportedBounds : List BoundSpec := [
  boundLe1Tight "utxo_amount_varint_max_bytes"
    serializeCompressedAmount_le_10 serializeCompressedAmount_tight_10,
  boundCondEq1Tight "utxo_p2pkh_compressed_bytes"
    compressedScript_p2pkh_exact_21_spec compressedScript_p2pkh_exists,
  boundCondEq1Tight "utxo_p2sh_compressed_bytes"
    compressedScript_p2sh_exact_21_spec compressedScript_p2sh_exists,
  boundCondEq1Tight "utxo_p2pk_compressed_bytes"
    compressedScript_p2pk_exact_33_spec compressedScript_p2pk_exists,
  boundCondLe2 "utxo_script_max_wire_bytes" compressedScript_wire_max_bytes,
  boundCondLe2 "utxo_coin_max_wire_bytes" coin_wire_max_bytes_bound,
  boundLe1Tight "flat_file_pos_max_bytes"
    flatFilePos_wire_le_15 flatFilePos_wire_tight_15,
  boundCondLe1 "disk_block_index_max_bytes" diskBlockIndex_wire_le_125,
  boundCondLe1 "disk_block_index_pruned_max_bytes" diskBlockIndex_pruned_max_wire_bytes_le
]

#guard validateSpecs exportedBounds exportedTheorems

private def costBoundsDoc : CostBoundsDoc := {
  pkg := "lean/utxo_ser"
  theorems := exportedTheorems
  constants := [
    ("coin", COIN),
    ("max_money", MAX_MONEY),
    ("n_special_scripts", N_SPECIAL_SCRIPTS),
    ("max_script_size", MAX_SCRIPT_SIZE),
    ("max_coin_height", MAX_COIN_HEIGHT),
    ("block_valid_unknown", BLOCK_VALID_UNKNOWN.toNat),
    ("block_valid_mask", BLOCK_VALID_MASK.toNat),
    ("block_have_data", BLOCK_HAVE_DATA.toNat),
    ("block_have_undo", BLOCK_HAVE_UNDO.toNat),
    ("block_have_mask", BLOCK_HAVE_MASK.toNat),
    ("block_failed_mask", BLOCK_FAILED_MASK.toNat),
    ("block_opt_witness", BLOCK_OPT_WITNESS.toNat),
    ("block_status_reserved", BLOCK_STATUS_RESERVED.toNat),
    ("dummy_version", DISK_BLOCK_INDEX_DUMMY_VERSION.toInt)
  ]
  bounds := exportedBounds
  coreConstChecks := [
    .eq "lean_utxo_ser_core:max_script_size" "bytes" "bytes" "constants.max_script_size" "core.max_script_size"
      "Live Core MAX_SCRIPT_SIZE == Lean utxo_ser max_script_size",
    .eq "lean_utxo_ser_core:n_special_scripts" "count" "count" "constants.n_special_scripts" "core.n_special_scripts"
      "Live Core ScriptCompression::nSpecialScripts == Lean utxo_ser n_special_scripts",
    .sum "lean_utxo_ser_script:utxo_p2pk_compressed_bytes" "bytes" "bytes" "bounds.utxo_p2pk_compressed_bytes" ["core.uint256_bytes", "lit.1"]
      "Lean utxo_ser utxo_p2pk_compressed_bytes == Live Core uint256_bytes(32) + tag(1)",
    .sum "lean_utxo_ser_script:utxo_script_max_wire_bytes" "bytes" "bytes" "bounds.utxo_script_max_wire_bytes" ["core.max_script_size", "lit.3"]
      "Lean utxo_ser utxo_script_max_wire_bytes == Live Core MAX_SCRIPT_SIZE + 3",
    .sum "lean_utxo_ser_coin:utxo_coin_max_wire_bytes" "bytes" "bytes" "bounds.utxo_coin_max_wire_bytes" ["core.max_script_size", "lit.18"]
      "Lean utxo_ser utxo_coin_max_wire_bytes == Live Core MAX_SCRIPT_SIZE + 18",
    .sum "lean_utxo_ser_coin:utxo_coin_sum" "bytes" "bytes" "bounds.utxo_coin_max_wire_bytes" ["lit.5", "bounds.utxo_amount_varint_max_bytes", "bounds.utxo_script_max_wire_bytes"]
      "Lean utxo_ser utxo_coin_max_wire_bytes == 5 + amount(10) + script(10003)",
    .sum "lean_utxo_ser_index:disk_block_index_max_bytes" "bytes" "bytes" "bounds.disk_block_index_max_bytes" ["core.block_header_bytes", "lit.45"]
      "Lean utxo_ser disk_block_index_max_bytes == Live Core block_header_bytes(80) + 45",
    .sum "lean_utxo_ser_index_pruned:disk_block_index_pruned_max_bytes" "bytes" "bytes" "bounds.disk_block_index_pruned_max_bytes" ["core.block_header_bytes", "lit.20"]
      "Lean utxo_ser disk_block_index_pruned_max_bytes == Live Core block_header_bytes(80) + 20 and diskBlockIndex_undo_subset_data_roundtrip present"
      (requiredTheorems := ["diskBlockIndex_undo_subset_data_roundtrip"]),
    .sum "lean_utxo_ser_index_pruned:disk_block_index_pruned_sum" "bytes" "bytes" "bounds.disk_block_index_max_bytes" ["bounds.disk_block_index_pruned_max_bytes", "bounds.flat_file_pos_max_bytes", "lit.10"]
      "Lean utxo_ser disk_block_index_max_bytes == disk_block_index_pruned_max_bytes + flat_file_pos_max_bytes + 10"
      (requiredTheorems := ["diskBlockIndex_undo_subset_data_roundtrip"])
  ]
}

private def runSelfCheck : Bool :=
  let amtOk :=
    [0, 1, 10, 100, COIN, 10 * COIN, MAX_MONEY].all fun a =>
      decompressAmount (compressAmount a) == a
  let hash20 : List UInt8 := List.replicate 20 0x42
  let p2pkh := [OP_DUP, OP_HASH160, 20] ++ hash20 ++ [OP_EQUALVERIFY, OP_CHECKSIG]
  let p2sh := [OP_HASH160, 20] ++ hash20 ++ [OP_EQUAL]
  let gx : List UInt8 := be256Bytes 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
  let gy : List UInt8 := be256Bytes 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
  let p2pkComp := [33, 0x02] ++ gx ++ [OP_CHECKSIG]
  let p2pkUncomp := [65, 0x04] ++ gx ++ gy ++ [OP_CHECKSIG]
  let rawScript : List UInt8 := [OP_RETURN, 0x04, 0xde, 0xad, 0xbe, 0xef]
  let scriptOk :=
    [p2pkh, p2sh, p2pkComp, p2pkUncomp, rawScript].all fun sc =>
      unserializeCompressedScript (serializeCompressedScript sc) == some (sc, [])
  let coin : Coin := { out := { nValue := COIN, scriptPubKey := p2pkh }, nHeight := 840000, fCoinBase := true }
  let coinOk := unserializeCoin (serializeCoin coin) == some (coin, [])
  let undoOk := unserializeTxInUndo (serializeTxInUndo coin) == some (coin, [])
  let pos : FlatFilePos := { nFile := 42, nPos := 123456 }
  let posOk := unserializeFlatFilePos (serializeFlatFilePos pos) == some (pos, [])
  let hdr : ConsensusSer.BlockHeader := {
    version := 0x20000000
    prevBlock := List.replicate 32 0x11
    merkleRoot := List.replicate 32 0x22
    time := 1700000000
    bits := 0x1d00ffff
    nonce := 12345
  }
  let idx : DiskBlockIndex := {
    nHeight := 840000
    nStatus := BLOCK_VALID_SCRIPTS ||| BLOCK_HAVE_DATA ||| BLOCK_HAVE_UNDO
    nTx := 3000
    nFile := 12
    nDataPos := 65536
    nUndoPos := 4096
    header := hdr
  }
  let idxPruned : DiskBlockIndex := {
    nHeight := 840000
    nStatus := BLOCK_VALID_SCRIPTS
    nTx := 3000
    nFile := 0
    nDataPos := 0
    nUndoPos := 0
    header := hdr
  }
  let idxDataOnly : DiskBlockIndex := {
    nHeight := 840000
    nStatus := BLOCK_VALID_SCRIPTS ||| BLOCK_HAVE_DATA
    nTx := 3000
    nFile := 12
    nDataPos := 65536
    nUndoPos := 0
    header := hdr
  }
  let idxOk :=
    unserializeDiskBlockIndex (serializeDiskBlockIndex idx) == some (idx, []) &&
    unserializeDiskBlockIndex (serializeDiskBlockIndex idxPruned) == some (idxPruned, []) &&
    unserializeDiskBlockIndex (serializeDiskBlockIndex idxDataOnly) == some (idxDataOnly, []) &&
    (serializeDiskBlockIndex idxPruned).length ≤ DISK_BLOCK_INDEX_PRUNED_MAX_BYTES
  amtOk && scriptOk && coinOk && undoOk && posOk && idxOk

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--self-check"] =>
    if runSelfCheck then
      IO.println "utxoserlink self-check: OK"
      return 0
    else
      IO.eprintln "utxoserlink self-check: FAIL"
      return 1
  | _ =>
    runCostBoundsMain "utxoserlink" costBoundsDoc args
      ["bounds", "--cost-bounds", "--summary", "--bounds", "--info"]
      (some "bounds | --cost-bounds | --summary | --self-check")
