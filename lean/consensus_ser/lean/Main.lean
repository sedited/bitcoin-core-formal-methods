import ConsensusSer
import ConsensusSer.Ffi
import Common.BoundEmit

open ConsensusSer
open BoundEmit

abbrev writeVarInt (nonNeg : Bool) (n : UInt64) : List UInt8 :=
  if nonNeg then writeVarIntNonNeg n else writeVarIntDefault n

abbrev readVarInt (nonNeg : Bool) (bs : List UInt8) : Option (UInt64 × List UInt8) :=
  if nonNeg then readVarIntNonNeg bs else readVarIntDefault bs

abbrev CBlockHeader := BlockHeader
abbrev CBlock := Block

theorem writeVarInt_readVarInt_roundtrip (nonNeg : Bool) (n : UInt64) (rest : List UInt8)
    (h : nonNeg = true → n.toNat ≤ 0x7fffffffffffffff) :
    readVarInt nonNeg (writeVarInt nonNeg n ++ rest) = some (n, rest) := by
  cases nonNeg with
  | false => exact varIntDefault_roundtrip n rest
  | true => exact varIntNonNeg_roundtrip n rest (h rfl)

theorem cBlockHeader_roundtrip (h : CBlockHeader) (rest : List UInt8)
    (hp : h.prevBlock.length = 32) (hm : h.merkleRoot.length = 32) :
    unserializeBlockHeader (serializeBlockHeader h ++ rest) = some (h, rest) :=
  blockHeader_roundtrip h rest hp hm

theorem cBlock_roundtrip (b : CBlock) (rest : List UInt8) (hwf : b.WellFormed) :
    unserializeBlock (serializeBlock b true ++ rest) true = some (b, rest) :=
  block_roundtrip_withWitness b rest hwf

private def exportedTheorems : List Lean.Name := [
  ``compactSize_roundtrip,
  ``compactSize_canonical,
  ``compactSize_len_le_9,
  ``compactSize_max_9_bytes,
  ``compactSize_max_9_bytes_tight,
  ``varIntDefault_roundtrip,
  ``varIntNonNeg_roundtrip,
  ``varIntDefault_canonical,
  ``varIntNonNeg_canonical,
  ``varIntDefault_nonempty,
  ``varIntNonNeg_rejects_gt_max,
  ``varIntDefault_max_10_bytes,
  ``varIntDefault_max_10_bytes_tight,
  ``writeVarInt_readVarInt_roundtrip,
  ``serialize_noWitness_ignores_witness,
  ``serialize_noWitness_map_witness,
  ``serialize_noWitness_stripWitness,
  ``unserialize_empty_tx_withWitness,
  ``unserialize_rejects_superfluous_witness_empty_vin,
  ``unserialize_rejects_unknown_flags,
  ``unserializeTransactionWithParams_bounds,
  ``unserialize_rejects_too_many_inputs,
  ``unserialize_rejects_too_many_outputs,
  ``unserialize_rejects_empty_vin_when_rejectEmpty,
  ``unserialize_rejects_empty_tx_withWitness_rejectEmpty,
  ``unserialize_rejects_empty_vout_when_rejectEmpty,
  ``tx_weight_ge_4x_base,
  ``tx_weight_eq_4x_base_of_noWitness,
  ``tx_base_size_bound_from_weight,
  ``tx_witness_size_bound_from_weight,
  ``min_txIn_serialized_size_ge_41,
  ``min_txOut_serialized_size_ge_9,
  ``tx_inputs_le_max_from_weight,
  ``tx_outputs_le_max_from_weight,
  ``tx_roundtrip_withParams_noWitness_strip,
  ``tx_roundtrip_noWitness_strip,
  ``tx_roundtrip_withParams_noWitness,
  ``tx_roundtrip_noWitness,
  ``tx_roundtrip_withParams_withWitness,
  ``tx_roundtrip_withWitness,
  ``tx_canonical_noWitness,
  ``tx_canonical_withWitness,
  ``blockHeader_len_80,
  ``blockHeader_exact_80_bytes,
  ``blockHeader_wellFormed_exists,
  ``blockHeader_roundtrip,
  ``blockHeader_canonical,
  ``cBlockHeader_roundtrip,
  ``block_weight_ge_4x_base,
  ``block_weight_eq_4x_base_of_noWitness,
  ``block_base_size_bound_from_weight,
  ``block_base_size_bound_tight,
  ``block_witness_size_bound_from_weight,
  ``block_roundtrip_withWitness,
  ``block_roundtrip_noWitness,
  ``cBlock_roundtrip,
  ``witness_scale_factor_eq,
  ``witnessBytes_fits,
  ``tx_weight_eq_base_add_witness,
  ``base_length_eq_txBaseBytes,
  ``getTransactionWeight_eq_txWeight,
  ``getTransactionWeight_eq_txWeight_of_le,
  ``txWeight_mono,
  ``txWeight_ge_noWitness,
  ``maxCount_spec,
  ``txWeight_le_iff_le_maxInputs,
  ``txWeight_le_iff_le_maxOutputs,
  ``nin_le_maxInputs,
  ``nout_le_maxOutputs,
  ``txShape_exists,
  ``standard_tx_inputs_le,
  ``standard_tx_inputs_tight,
  ``standard_tx_outputs_le,
  ``standard_tx_outputs_tight
]

private def exportedBounds : List BoundSpec := [
  boundLe1Tight "compact_size_max_bytes" compactSize_max_9_bytes compactSize_max_9_bytes_tight,
  boundLe1Tight "varint_max_bytes" varIntDefault_max_10_bytes varIntDefault_max_10_bytes_tight,
  boundCondEq1Tight "block_header_exact_bytes" blockHeader_exact_80_bytes blockHeader_wellFormed_exists,
  boundCondLe1Tight "max_base_block_bytes" block_base_size_bound_from_weight block_base_size_bound_tight,
  boundCondLe1 "max_witness_block_bytes" block_witness_size_bound_from_weight,
  boundExact "witness_scale_factor" witness_scale_factor_eq,
  boundCondLe1Tight "max_standard_tx_inputs" standard_tx_inputs_le standard_tx_inputs_tight,
  boundCondLe1Tight "max_standard_tx_outputs" standard_tx_outputs_le standard_tx_outputs_tight
]

#guard validateSpecs exportedBounds exportedTheorems

private def weightTheorems : List (String × Lean.Name) := [
  ("base_bytes", ``base_length_eq_txBaseBytes),
  ("weight", ``getTransactionWeight_eq_txWeight),
  ("witness_fits", ``witnessBytes_fits),
  ("shape_exists", ``txShape_exists),
  ("max_inputs", ``txWeight_le_iff_le_maxInputs),
  ("max_outputs", ``txWeight_le_iff_le_maxOutputs)
]

#guard weightTheorems.all fun (_, t) => exportedTheorems.contains t

private def samplePoints : List Nat := [1, 252, 253, 65535, 65536]

private def row (columns : List Nat) (last : String) : String :=
  "      [" ++ String.join (columns.map fun c => s!"{c}, ") ++ last ++ "]"

private def weightSamples : List String :=
  samplePoints.flatMap fun nin => samplePoints.flatMap fun nout => samplePoints.flatMap fun spk =>
    ([0, nin, nin + 1].filter fun wit => txWeight nin nout spk wit < 2 ^ 31).map fun wit =>
      row [nin, nout, spk, wit, txBaseBytes nin nout spk, txWeight nin nout spk wit]
        s!"{decide (witnessFits nin wit)}"

private def sampleLimits (weightOf : Nat → Nat) : List Nat :=
  [MAX_STANDARD_TX_WEIGHT, MAX_BLOCK_WEIGHT, weightOf 253 - 1, weightOf 65536 - 1].filter
    fun limit => weightOf 1 ≤ limit && limit < 2 ^ 31

private def maxInputSamples : List String :=
  samplePoints.flatMap fun nout => samplePoints.flatMap fun spk => [0, 2, 65537].flatMap fun wit =>
    (sampleLimits fun nin => txWeight nin nout spk wit).map fun limit =>
      row [limit, nout, spk, wit] s!"{maxInputs limit nout spk wit}"

private def maxOutputSamples : List String :=
  samplePoints.flatMap fun nin => samplePoints.flatMap fun spk => [0, nin + 1].flatMap fun wit =>
    (sampleLimits fun nout => txWeight nin nout spk wit).map fun limit =>
      row [limit, nin, spk, wit] s!"{maxOutputs limit nin spk wit}"

private def renderWeightFormula : List String :=
  [ "  \"tx_weight_formula\": {",
    "    \"module\": \"lib/TxWeight.tla\",",
    s!"    \"min_tx_base_bytes\": {MIN_STANDARD_TX_NONWITNESS_SIZE},",
    "    \"theorems\": {" ] ++
  renderJsonEntries (weightTheorems.map fun (k, t) => s!"      \"{k}\": \"{thmNameStr t}\"") ++
  [ "    },",
    "    \"sample_columns\": [\"nin\", \"nout\", \"spk\", \"wit\", \"base_bytes\", \"weight\", \"witness_fits\"],",
    "    \"samples\": [" ] ++
  renderJsonEntries weightSamples ++
  [ "    ],",
    "    \"max_input_columns\": [\"limit\", \"nout\", \"spk\", \"wit\", \"max_nin\"],",
    "    \"max_inputs\": [" ] ++
  renderJsonEntries maxInputSamples ++
  [ "    ],",
    "    \"max_output_columns\": [\"limit\", \"nin\", \"spk\", \"wit\", \"max_nout\"],",
    "    \"max_outputs\": [" ] ++
  renderJsonEntries maxOutputSamples ++
  [ "    ]",
    "  }," ]

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "consensusserlink" {
    pkg := "lean/consensus_ser"
    soundnessViolations := some 0
    theorems := exportedTheorems
    constants := [
      ("witness_scale_factor", WITNESS_SCALE_FACTOR),
      ("max_size", MAX_SIZE),
      ("max_block_weight", MAX_BLOCK_WEIGHT),
      ("max_standard_tx_weight", MAX_STANDARD_TX_WEIGHT),
      ("min_weight_per_txin", MIN_WEIGHT_PER_TXIN),
      ("min_weight_per_txout", MIN_WEIGHT_PER_TXOUT),
      ("max_inputs_per_block", MAX_INPUTS_PER_BLOCK),
      ("max_outputs_per_block", MAX_OUTPUTS_PER_BLOCK),
      ("serialize_transaction_no_witness", SERIALIZE_TRANSACTION_NO_WITNESS.toNat),
      ("serialize_transaction_with_witness", SERIALIZE_TRANSACTION_WITH_WITNESS.toNat),
      ("varint_default_max", VARINT_DEFAULT_MAX),
      ("varint_nonneg_max", VARINT_NONNEG_MAX)
    ]
    bounds := exportedBounds
    extraBeforeChecks := renderWeightFormula
    coreConstChecks := [
      .prod "lean_consensus_ser_weight:max_block_weight" "weight_wu" "wu" "core.max_block_weight" ["bounds.max_base_block_bytes", "bounds.witness_scale_factor"]
        "Live Core MAX_BLOCK_WEIGHT == Lean consensus_ser max_base_block_bytes*witness_scale_factor",
      .eq "lean_consensus_ser_header:block_header_exact_bytes" "bytes" "bytes" "bounds.block_header_exact_bytes" "core.block_header_bytes"
        "Lean consensus_ser block_header_exact_bytes == Live Core block_header_bytes",
      .eq "lean_consensus_ser_core:witness_scale_factor" "factor" "wu_per_byte" "constants.witness_scale_factor" "core.witness_scale_factor"
        "Lean consensus_ser witness_scale_factor == Live Core WITNESS_SCALE_FACTOR",
      .eq "lean_consensus_ser_core:max_standard_tx_weight" "weight_wu" "wu" "constants.max_standard_tx_weight" "core.max_standard_tx_weight"
        "Lean consensus_ser max_standard_tx_weight == Live Core MAX_STANDARD_TX_WEIGHT",
      .eq "lean_consensus_ser_core:min_weight_per_txin" "weight_wu" "wu" "constants.min_weight_per_txin" "core.min_weight_per_txin"
        "Lean consensus_ser min_weight_per_txin == Live Core min_weight_per_txin",
      .eq "lean_consensus_ser_core:min_weight_per_txout" "weight_wu" "wu" "constants.min_weight_per_txout" "core.min_weight_per_txout"
        "Lean consensus_ser min_weight_per_txout == Live Core min_weight_per_txout",
      .eq "lean_consensus_ser_core:max_inputs_per_block" "inputs" "inputs" "constants.max_inputs_per_block" "core.max_inputs_per_block"
        "Lean consensus_ser max_inputs_per_block == Live Core max_inputs_per_block",
      .eq "lean_consensus_ser_core:max_outputs_per_block" "outputs" "outputs" "constants.max_outputs_per_block" "core.max_outputs_per_block"
        "Lean consensus_ser max_outputs_per_block == Live Core max_outputs_per_block"
    ]
  } args
