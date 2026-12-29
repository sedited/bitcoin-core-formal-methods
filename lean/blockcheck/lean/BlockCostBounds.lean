import BlockTypes
import Subsidy
import Mtp
import Merkle
import WitnessCommit
import Compose

namespace BlockCheck

/-! ### Cost-Bound Constants -/

/-- Minimum serialized weight (in weight units) of a valid non-coinbase Bitcoin transaction
    (60 stripped bytes * 4 = 240 WU). -/
def MIN_TX_WEIGHT : Nat := 240

/-- Maximum number of valid transactions that can fit in a `MAX_BLOCK_WEIGHT` (4M WU) block:
    `4000000 / 240 = 16666`. -/
def MAX_BLOCK_TXS : Nat := MAX_BLOCK_WEIGHT / MIN_TX_WEIGHT

/-- Worst-case linear slope of SHA256d pair compressions per transaction in `ComputeMerkleRoot`. -/
def MERKLE_COMPRESSIONS_MAX_SLOPE : Nat := 2

/-- Worst-case SHA256d pair compressions in `ComputeMerkleRoot` for a 4M WU mainnet block:
    `2 * (4000000 / 240) = 33332`. -/
def MERKLE_COMPRESSIONS_4M_WU_MAX : Nat := MERKLE_COMPRESSIONS_MAX_SLOPE * MAX_BLOCK_TXS

/-- Halving count threshold at which `GetBlockSubsidy` short-circuits to `0` (`O(1)` shift). -/
def SUBSIDY_MAX_HALVINGS : Nat := 64

/-! ### Merkle Tree Compression Count Model & Bounds -/

/-- Exact SHA256d pair-compression count mirroring `ComputeMerkleRoot`'s level-by-level loop
    (`src/consensus/merkle.cpp`):
    - `n ≤ 1` performs `0` compressions.
    - Each level of size `n > 1` performs `(n + 1) / 2` compressions and reduces to
      `(n + 1) / 2` nodes. -/
def merkleCompressions (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else (n + 1) / 2 + merkleCompressions ((n + 1) / 2)
termination_by n
decreasing_by omega

/-- Single-level Merkle reduction instrumented with its exact pair-compression count. -/
def merkleStepWithCount [BEq α] (compress : α → α → α) : List α → List α × Bool × Nat
  | [] => ([], false, 0)
  | [x] => ([compress x x], false, 1)
  | x :: y :: rest =>
    let (next, mutRest, cntRest) := merkleStepWithCount compress rest
    (compress x y :: next, (x == y) || mutRest, cntRest + 1)

theorem merkleStepWithCount_spec [BEq α] (compress : α → α → α) (hashes : List α) :
    (merkleStepWithCount compress hashes).1 = (merkleStep compress hashes).1 ∧
    (merkleStepWithCount compress hashes).2.1 = (merkleStep compress hashes).2 ∧
    (merkleStepWithCount compress hashes).2.2 = (hashes.length + 1) / 2 := by
  match hashes with
  | [] => simp [merkleStepWithCount, merkleStep]
  | [_] => simp [merkleStepWithCount, merkleStep]
  | _ :: _ :: rest =>
    have ih := merkleStepWithCount_spec compress rest
    simp only [merkleStepWithCount, merkleStep, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1]
    · rw [ih.2.1]
    · rw [ih.2.2]; omega

/-- Full Merkle root computation instrumented with its exact total pair-compression count. -/
def computeMerkleRootGenericWithCount [BEq α] (compress : α → α → α) (default : α)
    (hashes : List α) : α × Bool × Nat :=
  match hashes with
  | [] => (default, false, 0)
  | [h] => (h, false, 0)
  | x :: y :: rest =>
    let step := merkleStepWithCount compress (x :: y :: rest)
    let recRes := computeMerkleRootGenericWithCount compress default step.1
    (recRes.1, step.2.1 || recRes.2.1, step.2.2 + recRes.2.2)
termination_by hashes.length
decreasing_by
  have h1 := (merkleStepWithCount_spec compress (x :: y :: rest)).1
  rw [h1, merkleStep_length]
  simp only [List.length_cons]
  omega

/-- Exact correspondence between `computeMerkleRootGenericWithCount` and
    `(computeMerkleRootGeneric, merkleCompressions)`. -/
theorem computeMerkleRootGenericWithCount_spec [BEq α] (compress : α → α → α) (default : α)
    (hashes : List α) :
    (computeMerkleRootGenericWithCount compress default hashes).1 =
      (computeMerkleRootGeneric compress default hashes).1 ∧
    (computeMerkleRootGenericWithCount compress default hashes).2.1 =
      (computeMerkleRootGeneric compress default hashes).2 ∧
    (computeMerkleRootGenericWithCount compress default hashes).2.2 =
      merkleCompressions hashes.length := by
  match hashes with
  | [] =>
    simp [computeMerkleRootGenericWithCount, computeMerkleRootGeneric, merkleCompressions]
  | [_] =>
    simp [computeMerkleRootGenericWithCount, computeMerkleRootGeneric, merkleCompressions]
  | x :: y :: rest =>
    have hstep := merkleStepWithCount_spec compress (x :: y :: rest)
    have hlen : (merkleStepWithCount compress (x :: y :: rest)).1.length =
        ((x :: y :: rest).length + 1) / 2 := by
      rw [hstep.1, merkleStep_length]
    have ih := computeMerkleRootGenericWithCount_spec compress default
      (merkleStepWithCount compress (x :: y :: rest)).1
    rw [computeMerkleRootGenericWithCount, computeMerkleRootGeneric, merkleCompressions]
    have hnotle : ¬ (x :: y :: rest).length ≤ 1 := by simp
    simp only [hnotle, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [ih.1, hstep.1]
    · rw [ih.2.1, hstep.1, hstep.2.1]
    · rw [ih.2.2, hstep.2.2, hlen]
termination_by hashes.length
decreasing_by
  have h1 := (merkleStepWithCount_spec compress (x :: y :: rest)).1
  rw [h1, merkleStep_length]
  simp only [List.length_cons]
  omega

/-- Strict worst-case geometric bound for non-empty Merkle trees (`n ≥ 1`):
    `merkleCompressions n + 1 ≤ 2 * n`. -/
theorem merkle_compressions_lt_2n (n : Nat) (hn : n ≥ 1) :
    merkleCompressions n + 1 ≤ 2 * n := by
  rw [merkleCompressions]
  split
  · omega
  · have hstep : (n + 1) / 2 ≥ 1 := by omega
    have ih := merkle_compressions_lt_2n ((n + 1) / 2) hstep
    omega
termination_by n
decreasing_by omega

/-- Tight worst-case geometric bound for non-empty Merkle trees (`n ≥ 1`):
    `merkleCompressions n ≤ 2 * n - 1`. -/
theorem merkle_compressions_le_2n_sub_1 (n : Nat) (hn : n ≥ 1) :
    merkleCompressions n ≤ 2 * n - 1 := by
  have h := merkle_compressions_lt_2n n hn
  omega

/-- Universal linear upper bound on SHA256d pair compressions in `ComputeMerkleRoot`:
    for all `n : Nat`, `merkleCompressions n ≤ 2 * n`. -/
theorem merkle_compressions_le_2n (n : Nat) :
    merkleCompressions n ≤ 2 * n := by
  cases n with
  | zero => simp [merkleCompressions]
  | succ k =>
    have h := merkle_compressions_lt_2n (k + 1) (by omega)
    omega

/-- Mainnet 4M WU block bound: for any block with at most `MAX_BLOCK_WEIGHT / 240`
    transactions (minimum valid serialized tx weight = 60 B * 4 = 240 WU),
    `ComputeMerkleRoot` performs at most `2 * (4000000 / 240) = 33332` SHA256d
    compressions. -/
theorem merkle_compressions_mainnet_block_bound (n : Nat)
    (hn : n ≤ MAX_BLOCK_WEIGHT / 240) :
    merkleCompressions n ≤ 2 * (4000000 / 240) := by
  have h2n := merkle_compressions_le_2n n
  have hwt : MAX_BLOCK_WEIGHT = 4000000 := rfl
  omega

/-- End-to-end wire-block Merkle compression bound via `Compose.fullBlockTxids`:
    computing a block's Merkle root performs at most `2 * b.vtx.length` SHA256d
    compressions. -/
theorem fullBlock_merkle_compressions_le_2n (b : ConsensusSer.Block) :
    merkleCompressions (fullBlockTxids b).length ≤ MERKLE_COMPRESSIONS_MAX_SLOPE * b.vtx.length := by
  have hlen : (fullBlockTxids b).length = b.vtx.length := by
    simp [fullBlockTxids]
  rw [hlen, MERKLE_COMPRESSIONS_MAX_SLOPE]
  exact merkle_compressions_le_2n b.vtx.length

/-- End-to-end `ConsensusSer` + `TxCheck` + `BlockCheck` wire-weight and Merkle-compression
    bound: for any wire-decoded block whose transactions pass `TxCheck.checkTransaction` and
    which passes `BlockCheck.contextualCheckBlock`, every transaction's base wire weight is
    at most `MAX_BLOCK_WEIGHT`, the block weight is at most `MAX_BLOCK_WEIGHT`, and
    `merkleCompressions b.vtx.length ≤ 2 * b.vtx.length`. -/
theorem wireBlock_txcheck_weight_and_merkle_bounds
    (raw rest : List UInt8) (allowWitness : Bool)
    (height : Nat) (prevMtp : Int)
    (bip34Active bip113Active segwitActive allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (hu : ConsensusSer.unserializeBlock raw allowWitness = some (b, rest))
    (htxs : ∀ tx ∈ b.vtx, TxCheck.checkTransaction (TxCheck.fromSerTx tx) = .ok)
    (hctx : contextualCheckBlock
      (blockToContextualCtx height prevMtp bip34Active bip113Active segwitActive allTxsFinal b) = true) :
    (∀ tx ∈ b.vtx,
      (ConsensusSer.serializeTransaction tx false).length * 4 ≤ MAX_BLOCK_WEIGHT) ∧
    ConsensusSer.getBlockWeight b ≤ MAX_BLOCK_WEIGHT ∧
    merkleCompressions b.vtx.length ≤ 2 * b.vtx.length := by
  have hwb := wireBlock_txcheck_contextual_weight_bounds raw rest allowWitness height prevMtp
    bip34Active bip113Active segwitActive allTxsFinal b hu htxs hctx
  exact ⟨hwb.2.1, hwb.2.2.1, merkle_compressions_le_2n b.vtx.length⟩

/-- Mainnet 4M WU bound expressed with the exported cost-bound constants. -/
theorem merkle_compressions_4m_wu_bound (n : Nat) (hn : n ≤ MAX_BLOCK_TXS) :
    merkleCompressions n ≤ MERKLE_COMPRESSIONS_4M_WU_MAX :=
  merkle_compressions_mainnet_block_bound n hn

/-! ### Median Time Past (MTP) Bounded Window Cost -/

/-- `CBlockIndex::GetMedianTimePast` inspects at most `nMedianTimeSpan = 11` ancestors
    (`O(1)` walk, zero heap allocation). -/
theorem mtp_window_le_11 (xs : List Int) :
    (xs.take nMedianTimeSpan).length ≤ 11 := by
  simp only [List.length_take, nMedianTimeSpan]
  omega

/-- The sorted MTP window also has length at most 11. -/
theorem mtp_sorted_window_le_11 (xs : List Int) :
    (insertionSort (xs.take nMedianTimeSpan)).length ≤ 11 := by
  rw [insertionSort_length]
  exact mtp_window_le_11 xs

/-! ### Witness Commitment Single-Pass Scan Bound -/

/-- `getWitnessCommitmentIndexAux` instrumented with its exact output-visit count. -/
def getWitnessCommitmentIndexAuxWithSteps (idx : Nat) (best : Int) :
    List (List UInt8) → Int × Nat
  | [] => (best, 0)
  | s :: rest =>
    let best' := if isWitnessCommitmentScript s then (idx : Int) else best
    let (res, steps) := getWitnessCommitmentIndexAuxWithSteps (idx + 1) best' rest
    (res, steps + 1)

/-- `getWitnessCommitmentIndex` instrumented with its exact output-visit count. -/
def getWitnessCommitmentIndexWithSteps (voutScripts : List (List UInt8)) : Int × Nat :=
  getWitnessCommitmentIndexAuxWithSteps 0 NO_WITNESS_COMMITMENT voutScripts

theorem getWitnessCommitmentIndexAuxWithSteps_spec (idx : Nat) (best : Int)
    (voutScripts : List (List UInt8)) :
    (getWitnessCommitmentIndexAuxWithSteps idx best voutScripts).1 =
      getWitnessCommitmentIndexAux idx best voutScripts ∧
    (getWitnessCommitmentIndexAuxWithSteps idx best voutScripts).2 = voutScripts.length := by
  induction voutScripts generalizing idx best with
  | nil => simp [getWitnessCommitmentIndexAuxWithSteps, getWitnessCommitmentIndexAux]
  | cons s rest ih =>
    simp only [getWitnessCommitmentIndexAuxWithSteps, getWitnessCommitmentIndexAux, List.length_cons]
    have h := ih (idx + 1) (if isWitnessCommitmentScript s then (idx : Int) else best)
    exact ⟨h.1, by omega⟩

theorem getWitnessCommitmentIndexWithSteps_spec (voutScripts : List (List UInt8)) :
    (getWitnessCommitmentIndexWithSteps voutScripts).1 =
      getWitnessCommitmentIndex voutScripts ∧
    (getWitnessCommitmentIndexWithSteps voutScripts).2 = voutScripts.length :=
  getWitnessCommitmentIndexAuxWithSteps_spec 0 NO_WITNESS_COMMITMENT voutScripts

/-- Scanning `voutScripts` in `GetWitnessCommitmentIndex` visits at most
    `voutScripts.length` outputs (strict single-pass `O(|vout|)` scan). -/
theorem witnessCommit_scan_le_vouts (voutScripts : List (List UInt8)) :
    (getWitnessCommitmentIndexWithSteps voutScripts).2 ≤ voutScripts.length := by
  rw [(getWitnessCommitmentIndexWithSteps_spec voutScripts).2]
  exact Nat.le_refl _

/-! ### Block Subsidy O(1) Halving Bound -/

/-- `GetBlockSubsidy` short-circuits to `0` whenever `halvings ≥ 64`, bounding the
    right-shift to at most 63 bits (`O(1)` shift, UB-free). -/
theorem subsidy_const_halving_bound (h interval : Nat)
    (hGe : h / interval ≥ SUBSIDY_MAX_HALVINGS) :
    getBlockSubsidy h interval = 0 := by
  unfold getBlockSubsidy
  have hGe64 : h / interval ≥ 64 := hGe
  simp [hGe64]

theorem merkle_compressions_slope_bound (n : Nat) (_hn : 1 ≤ n) :
    merkleCompressions n / n ≤ MERKLE_COMPRESSIONS_MAX_SLOPE := by
  have h := merkle_compressions_le_2n n
  unfold MERKLE_COMPRESSIONS_MAX_SLOPE
  exact Nat.div_le_of_le_mul (by omega)

theorem mtp_window_le_11_witness :
    ∃ xs : List Int, (xs.take nMedianTimeSpan).length = 11 :=
  ⟨List.replicate 11 0, rfl⟩

theorem subsidy_nonzero_halvings_le_max (h interval : Nat)
    (hPos : getBlockSubsidy h interval > 0) :
    h / interval ≤ SUBSIDY_MAX_HALVINGS := by
  simp only [getBlockSubsidy] at hPos
  split at hPos
  · omega
  · unfold SUBSIDY_MAX_HALVINGS; omega

theorem contextualBlock_weight_bounded_witness :
    ∃ ctx : ContextualBlockCtx,
      contextualCheckBlock ctx = true ∧ ctx.blockWeight = MAX_BLOCK_WEIGHT :=
  ⟨{ height := 0
     prevMtp := 0
     blockTime := 1
     bip34Active := false
     bip113Active := false
     segwitActive := false
     allTxsFinal := true
     anyTxHasWitness := false
     blockWeight := MAX_BLOCK_WEIGHT
     witnessMerkleRoot := []
     coinbase := { scriptSig := [], voutScripts := [], hasWitness := false, witnessStack := [] } },
   rfl, rfl⟩

end BlockCheck
