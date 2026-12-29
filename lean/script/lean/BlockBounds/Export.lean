import BlockBounds.Spec
import BlockBounds.Simplex
import ScriptCost.Unserialize

namespace BlockBounds

open Cost

def singleInput400kFamilyBudgets : List FamilyBudget :=
  coupledSingleInputFamilyBudgets maxStdTxWu maxStdTxBaseBytes true

def singleInput4mFamilyBudgets : List FamilyBudget :=
  coupledSingleInputFamilyBudgets maxBlockWu maxBlockBaseBytes false

def singleInput4mBip54FamilyBudgets : List FamilyBudget :=
  coupledSingleInputBip54FamilyBudgets maxBlockWu maxBlockBaseBytes bip54TxSigOpsCap false

def block4mFamilyBudgets : List FamilyBudget :=
  coupledBlockFamilyBudgets maxBlockWu maxBlockBaseBytes maxBlockSigOpsCost

def block4mBip54FamilyBudgets : List FamilyBudget :=
  coupledBlockBip54FamilyBudgets maxBlockWu maxBlockBaseBytes maxBlockSigOpsCost bip54TxSigOpsCap

def tx400kFamilyBudgets : List FamilyBudget :=
  coupledBlockStdPolicyFamilyBudgets maxStdTxWu maxStdTxBaseBytes maxStdTxSigOpsCost

def block4mStdPolicyFamilyBudgets : List FamilyBudget :=
  coupledBlockStdPolicyFamilyBudgets maxBlockWu maxBlockBaseBytes maxBlockSigOpsCost

def singleInput400kCap : Cost :=
  coupledSingleInputCap maxStdTxWu maxStdTxBaseBytes true

def singleInput4mCap : Cost :=
  coupledSingleInputCap maxBlockWu maxBlockBaseBytes false

def singleInput4mBip54Cap : Cost :=
  coupledSingleInputBip54Cap maxBlockWu maxBlockBaseBytes bip54TxSigOpsCap false

def tx400kCap : Cost :=
  coupledBlockCap maxStdTxWu maxStdTxBaseBytes maxStdTxSigOpsCost true

def block4mCap : Cost :=
  coupledBlockCap maxBlockWu maxBlockBaseBytes maxBlockSigOpsCost false

def block4mBip54Cap : Cost :=
  coupledBlockBip54Cap maxBlockWu maxBlockBaseBytes maxBlockSigOpsCost bip54TxSigOpsCap false

def unserialize4mCap : Cost :=
  { curAllocBytes := 24000000
    peakAllocBytes := ScriptCost.witnessUnserializePeakBound
      ScriptCost.defaultMaxVectorAllocate
      ScriptCost.defaultVecElemBytes
      ScriptCost.defaultAllocPageSlack
      maxBlockWu }

theorem unserialize4mCap_wellFormed : unserialize4mCap.WellFormed := by
  unfold Cost.WellFormed unserialize4mCap ScriptCost.witnessUnserializePeakBound
    ScriptCost.defaultMaxVectorAllocate ScriptCost.defaultVecElemBytes
    ScriptCost.defaultAllocPageSlack ScriptCost.vectorBatchSize ScriptCost.vectorPrevAlloc
    maxBlockWu
  decide

theorem singleInput400kPeak_tighter :
    singleInput400kCap.peakAllocBytes * 18 < verifyScriptPeakCapBound maxStdTxWu := by
  decide

theorem block4mPeak_tighter :
    block4mCap.peakAllocBytes < verifyScriptPeakCapBound maxBlockWu := by
  decide

theorem block4mBip54_tighter :
    block4mBip54Cap.sha256Bytes * 80 < block4mCap.sha256Bytes := by
  decide

def costToJson (c : Cost) : String :=
  "{" ++
    "\"steps\":" ++ toString c.steps ++ "," ++
    "\"sha256_bytes\":" ++ toString c.sha256Bytes ++ "," ++
    "\"sha256_calls\":" ++ toString c.sha256Calls ++ "," ++
    "\"ripemd160_bytes\":" ++ toString c.ripemd160Bytes ++ "," ++
    "\"ripemd160_calls\":" ++ toString c.ripemd160Calls ++ "," ++
    "\"sha1_bytes\":" ++ toString c.sha1Bytes ++ "," ++
    "\"sha1_calls\":" ++ toString c.sha1Calls ++ "," ++
    "\"ecdsa_checks\":" ++ toString c.ecdsaChecks ++ "," ++
    "\"schnorr_checks\":" ++ toString c.schnorrChecks ++ "," ++
    "\"tap_tweaks\":" ++ toString c.tapTweaks ++ "," ++
    "\"pubkey_parses\":" ++ toString c.pubkeyParses ++ "," ++
    "\"find_and_delete_bytes\":" ++ toString c.findAndDeleteBytes ++ "," ++
    "\"stack_copy_bytes\":" ++ toString c.stackCopyBytes ++ "," ++
    "\"cur_alloc_bytes\":" ++ toString c.curAllocBytes ++ "," ++
    "\"peak_alloc_bytes\":" ++ toString c.peakAllocBytes ++
  "}"

def familyBudgetToJson (fb : FamilyBudget) : String :=
  let c := fb.cost
  "{" ++
    "\"family\":\"" ++ fb.family ++ "\"," ++
    "\"steps\":" ++ toString c.steps ++ "," ++
    "\"sha256_bytes\":" ++ toString c.sha256Bytes ++ "," ++
    "\"sha256_calls\":" ++ toString c.sha256Calls ++ "," ++
    "\"ripemd160_bytes\":" ++ toString c.ripemd160Bytes ++ "," ++
    "\"ripemd160_calls\":" ++ toString c.ripemd160Calls ++ "," ++
    "\"sha1_bytes\":" ++ toString c.sha1Bytes ++ "," ++
    "\"sha1_calls\":" ++ toString c.sha1Calls ++ "," ++
    "\"ecdsa_checks\":" ++ toString c.ecdsaChecks ++ "," ++
    "\"schnorr_checks\":" ++ toString c.schnorrChecks ++ "," ++
    "\"tap_tweaks\":" ++ toString c.tapTweaks ++ "," ++
    "\"pubkey_parses\":" ++ toString c.pubkeyParses ++ "," ++
    "\"find_and_delete_bytes\":" ++ toString c.findAndDeleteBytes ++ "," ++
    "\"stack_copy_bytes\":" ++ toString c.stackCopyBytes ++ "," ++
    "\"peak_alloc_bytes\":" ++ toString c.peakAllocBytes ++
  "}"

def familyBudgetsToJson (fbs : List FamilyBudget) : String :=
  "[" ++ String.intercalate "," (fbs.map familyBudgetToJson) ++ "]"

structure BenchBoundSpec where
  boundId : String
  theoremName : String
  family : String
  inputParam : String
  probeParams : List String
  formulaKind : String
  coveredCases : List String

def jsonStringList (xs : List String) : String :=
  "[" ++ String.intercalate "," (xs.map fun s => "\"" ++ s ++ "\"") ++ "]"

def benchBoundToJson (b : BenchBoundSpec) : String :=
  "{" ++
    "\"bound_id\":\"" ++ b.boundId ++ "\"," ++
    "\"theorem\":\"" ++ b.theoremName ++ "\"," ++
    "\"family\":\"" ++ b.family ++ "\"," ++
    "\"input_param\":\"" ++ b.inputParam ++ "\"," ++
    "\"probe_params\":" ++ jsonStringList b.probeParams ++ "," ++
    "\"formula_kind\":\"" ++ b.formulaKind ++ "\"," ++
    "\"covered_cases\":" ++ jsonStringList b.coveredCases ++
  "}"

def scriptBenchBounds : List BenchBoundSpec :=
  [ { boundId := "empty_witness_deser_4m"
      theoremName := "wire_witness_unserialize_amp_bound"
      family := "empty_witness_deser"
      inputParam := "wire_in_b"
      probeParams := ["max_vector_allocate", "page_size", "sizeof_vec_u8"]
      formulaKind := "vector_formatter_batch_two_buf"
      coveredCases :=
        [ "cmpctblock:unsolicited_blocktxn_4mb_empty_witness"
        , "cmpctblock:unsolicited_cmpctblock_4mb_empty_witness"
        , "msgflow:ibd_blocktxn_4mb_empty_witness"
        , "msgflow:ibd_cmpctblock_4mb_empty_witness"
        , "msgflow:blocksonly_blocktxn_4mb_empty_witness"
        , "serve:GETBLOCKTXN:empty_witness_depth5_single"
        , "serve:GETBLOCKTXN:empty_witness_depth5_repeat5" ] } ]

def emitCoupledBoundsJson : String :=
  "{" ++
    "\"schema_version\":2," ++
    "\"source\":\"lean/script/lean/BlockBounds.lean\"," ++
    "\"evidence_label\":\"proved\"," ++
    "\"budgets\":{" ++
      "\"single_input_400k_wu\":" ++ costToJson singleInput400kCap ++ "," ++
      "\"single_input_4m_wu\":" ++ costToJson singleInput4mCap ++ "," ++
      "\"single_input_4m_wu_bip54\":" ++ costToJson singleInput4mBip54Cap ++ "," ++
      "\"tx_400k_wu\":" ++ costToJson tx400kCap ++ "," ++
      "\"block_4m_wu\":" ++ costToJson block4mCap ++ "," ++
      "\"block_4m_wu_bip54\":" ++ costToJson block4mBip54Cap ++ "," ++
      "\"unserialize_4m_b\":" ++ costToJson unserialize4mCap ++
    "}," ++
    "\"coupled_budgets\":{" ++
      "\"single_input_400k_wu\":" ++ familyBudgetsToJson singleInput400kFamilyBudgets ++ "," ++
      "\"single_input_4m_wu\":" ++ familyBudgetsToJson singleInput4mFamilyBudgets ++ "," ++
      "\"single_input_4m_wu_bip54\":" ++ familyBudgetsToJson singleInput4mBip54FamilyBudgets ++ "," ++
      "\"block_4m_wu\":" ++ familyBudgetsToJson block4mFamilyBudgets ++ "," ++
      "\"block_4m_wu_bip54\":" ++ familyBudgetsToJson block4mBip54FamilyBudgets ++ "," ++
      "\"tx_400k_wu\":" ++ familyBudgetsToJson tx400kFamilyBudgets ++ "," ++
      "\"block_4m_wu_standard_policy\":" ++ familyBudgetsToJson block4mStdPolicyFamilyBudgets ++
    "}," ++
    "\"bench_bounds\":[" ++ String.intercalate "," (scriptBenchBounds.map benchBoundToJson) ++ "]" ++
  "}"

end BlockBounds
