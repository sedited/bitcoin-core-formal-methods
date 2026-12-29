import BlockTypes
import Merkle
import WitnessCommit
import HeaderCheck
import BlockCheck
import ConsensusSer
import PowArith
import VersionBits
import VersionBits.Ffi
import TxCheck

namespace BlockCheck

/-! ### Wire-Serialized `ConsensusSer.Block` -> `BlockCheck` Bridge -/

/-- Transaction ID (`txid`): double-SHA256 of legacy (witness-stripped) wire serialization,
    matching `CTransaction::ComputeHash` (`src/primitives/transaction.cpp`). -/
def blockTxid (tx : ConsensusSer.Transaction) : Hash256 :=
  sha256d (ConsensusSer.serializeTransaction tx false)

/-- Witness transaction ID (`wtxid`): double-SHA256 of extended (SegWit) wire serialization,
    matching `CTransaction::ComputeWitnessHash` (`src/primitives/transaction.cpp`). -/
def blockWtxid (tx : ConsensusSer.Transaction) : Hash256 :=
  sha256d (ConsensusSer.serializeTransaction tx true)

/-- List of transaction IDs (`txid`) for all transactions in a wire-serialized block. -/
def fullBlockTxids (b : ConsensusSer.Block) : List Hash256 :=
  b.vtx.map blockTxid

/-- List of witness transaction IDs (`wtxid`) for all transactions in a wire-serialized block. -/
def fullBlockWtxids (b : ConsensusSer.Block) : List Hash256 :=
  b.vtx.map blockWtxid

/-- Transaction Merkle root and CVE-2012-2459 mutation flag computed directly from a
    `ConsensusSer.Block`, matching `BlockMerkleRoot` (`src/consensus/merkle.cpp`). -/
def fullBlockMerkleRoot (b : ConsensusSer.Block) : Hash256 × Bool :=
  blockMerkleRoot (fullBlockTxids b)

/-- Witness Merkle root computed directly from a `ConsensusSer.Block`, matching
    `BlockWitnessMerkleRoot` (`src/consensus/merkle.cpp`). -/
def fullBlockWitnessMerkleRoot (b : ConsensusSer.Block) : Hash256 :=
  blockWitnessMerkleRoot (fullBlockWtxids b)

/-- Pointwise mutation of all input witness stacks in a `ConsensusSer.Transaction`. -/
def mutateTxWitnesses (f : ConsensusSer.TxIn → List (List UInt8))
    (tx : ConsensusSer.Transaction) : ConsensusSer.Transaction :=
  { tx with vin := tx.vin.map (fun inp => { inp with witness := f inp }) }

/-- Pointwise mutation of all input witness stacks across every transaction in a
    `ConsensusSer.Block`. -/
def mutateBlockWitnesses
    (f : ConsensusSer.Transaction → ConsensusSer.TxIn → List (List UInt8))
    (b : ConsensusSer.Block) : ConsensusSer.Block :=
  { b with vtx := b.vtx.map (fun tx => mutateTxWitnesses (f tx) tx) }

/-- Lift a wire-serialized `ConsensusSer.BlockHeader` into `BlockCheck.BlockHeaderInfo`. -/
def blockHeaderToInfo (h : ConsensusSer.BlockHeader) (powValid : Bool) : BlockHeaderInfo :=
  {
    version := h.version.toInt
    time := (h.time.toNat : Int)
    bits := h.bits
    powValid := powValid
  }

/-- Lift a coinbase `ConsensusSer.Transaction` into `BlockCheck.CoinbaseInfo`. -/
def txToCoinbaseInfo (cb : ConsensusSer.Transaction) : CoinbaseInfo :=
  let firstIn := cb.vin[0]?
  {
    scriptSig := (firstIn.map (·.scriptSig)).getD []
    voutScripts := cb.vout.map (·.scriptPubKey)
    hasWitness := cb.hasWitness
    witnessStack := (firstIn.map (·.witness)).getD []
  }

/-- Extract `BlockCheck.CoinbaseInfo` from `b.vtx[0]?` of a wire-serialized block. -/
def blockToCoinbaseInfo (b : ConsensusSer.Block) : CoinbaseInfo :=
  match b.vtx[0]? with
  | some cb => txToCoinbaseInfo cb
  | none => { scriptSig := [], voutScripts := [], hasWitness := false, witnessStack := [] }

/-- Assemble `BlockCheck.ContextualBlockCtx` directly from a wire-serialized
    `ConsensusSer.Block` and chain-context parameters (`height`, `prevMtp`,
    softfork activation flags, and transaction finality). -/
def blockToContextualCtx
    (height : Nat) (prevMtp : Int)
    (bip34Active bip113Active segwitActive allTxsFinal : Bool)
    (b : ConsensusSer.Block) : ContextualBlockCtx :=
  {
    height := height
    prevMtp := prevMtp
    blockTime := (b.header.time.toNat : Int)
    bip34Active := bip34Active
    bip113Active := bip113Active
    segwitActive := segwitActive
    allTxsFinal := allTxsFinal
    anyTxHasWitness := b.vtx.any ConsensusSer.Transaction.hasWitness
    blockWeight := ConsensusSer.getBlockWeight b
    witnessMerkleRoot := fullBlockWitnessMerkleRoot b
    coinbase := blockToCoinbaseInfo b
  }

/-! ### `ConsensusSer` -> `BlockCheck` Composition Theorems -/

/-- Mutating witness stacks on any transaction leaves its `blockTxid` unchanged. -/
theorem blockTxid_witness_independent (tx : ConsensusSer.Transaction)
    (f : ConsensusSer.TxIn → List (List UInt8)) :
    blockTxid (mutateTxWitnesses f tx) = blockTxid tx := by
  unfold blockTxid mutateTxWitnesses
  rw [ConsensusSer.serialize_noWitness_map_witness]

/-- **SegWit TXID / Merkle Witness Independence**: mutating witness stacks arbitrarily
    across any `ConsensusSer.Block` leaves every transaction's `blockTxid` and the
    block's `fullBlockMerkleRoot` (root hash and CVE-2012-2459 mutation flag) unchanged. -/
theorem fullBlock_txid_witness_independent (b : ConsensusSer.Block)
    (f : ConsensusSer.Transaction → ConsensusSer.TxIn → List (List UInt8)) :
    fullBlockTxids (mutateBlockWitnesses f b) = fullBlockTxids b ∧
    fullBlockMerkleRoot (mutateBlockWitnesses f b) = fullBlockMerkleRoot b := by
  have htxids : fullBlockTxids (mutateBlockWitnesses f b) = fullBlockTxids b := by
    unfold fullBlockTxids mutateBlockWitnesses
    rw [List.map_map]
    apply List.map_congr_left
    intro tx _
    exact blockTxid_witness_independent tx (f tx)
  exact ⟨htxids, by unfold fullBlockMerkleRoot; rw [htxids]⟩

/-- **End-to-End Block Base-Size Weight Bound**: if a wire-serialized `ConsensusSer.Block`
    passes `contextualCheckBlock`, then `4 * base_size ≤ MAX_BLOCK_WEIGHT` (composing
    `ConsensusSer.block_weight_ge_4x_base` with `BlockCheck.contextualBlock_weight_bounded`). -/
theorem fullBlock_contextual_weight_bound
    (height : Nat) (prevMtp : Int)
    (bip34Active bip113Active segwitActive allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (h : contextualCheckBlock
      (blockToContextualCtx height prevMtp bip34Active bip113Active segwitActive allTxsFinal b) = true) :
    4 * (ConsensusSer.serializeBlock b false).length ≤ MAX_BLOCK_WEIGHT := by
  have hwt : ConsensusSer.getBlockWeight b ≤ MAX_BLOCK_WEIGHT :=
    contextualBlock_weight_bounded _ h
  have hbase : ConsensusSer.getBlockWeight b ≥ 4 * (ConsensusSer.serializeBlock b false).length :=
    ConsensusSer.block_weight_ge_4x_base b
  omega

/-- **Pre-SegWit Exact Weight Characterization**: if `segwitActive = false` and a
    `ConsensusSer.Block` passes `contextualCheckBlock`, then no transaction in the block
    carries witness data and `getBlockWeight b = 4 * base_size`. -/
theorem fullBlock_no_segwit_weight_exact
    (height : Nat) (prevMtp : Int)
    (bip34Active bip113Active allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (h : contextualCheckBlock
      (blockToContextualCtx height prevMtp bip34Active bip113Active false allTxsFinal b) = true) :
    (∀ tx ∈ b.vtx, tx.hasWitness = false) ∧
    ConsensusSer.getBlockWeight b = 4 * (ConsensusSer.serializeBlock b false).length := by
  have hnowit : b.vtx.any ConsensusSer.Transaction.hasWitness = false :=
    contextualBlock_no_witness_without_segwit _ rfl h
  have hall : ∀ tx ∈ b.vtx, tx.hasWitness = false := by
    intro tx hmem
    cases hw : tx.hasWitness with
    | false => rfl
    | true =>
      have hany : b.vtx.any ConsensusSer.Transaction.hasWitness = true :=
        List.any_eq_true.mpr ⟨tx, hmem, hw⟩
      rw [hnowit] at hany
      cases hany
  exact ⟨hall, ConsensusSer.block_weight_eq_4x_base_of_noWitness b hall⟩

/-- **80-Byte Canonical Block Header Wire Framing**: any block with a well-formed header
    serializes its header to exactly 80 bytes and round-trips identically through
    `ConsensusSer.unserializeBlockHeader`. -/
theorem fullBlock_header_80_bytes (b : ConsensusSer.Block) (rest : List UInt8)
    (hwf : b.header.WellFormed) :
    (ConsensusSer.serializeBlockHeader b.header).length = 80 ∧
    ConsensusSer.unserializeBlockHeader
      (ConsensusSer.serializeBlockHeader b.header ++ rest) = some (b.header, rest) :=
  ⟨ConsensusSer.blockHeader_len_80 b.header hwf.1 hwf.2,
   ConsensusSer.blockHeader_roundtrip b.header rest hwf.1 hwf.2⟩

/-- **Wire Header -> Contextual Header Validation**: passing `contextualCheckBlockHeader`
    on `blockHeaderToInfo b.header powValid` guarantees exact `nBits`, strict MTP
    lower bound, and bounded future timestamp directly on the `ConsensusSer.BlockHeader`. -/
theorem fullBlock_header_check_fields (b : ConsensusSer.Block) (powValid : Bool)
    (ctx : HeaderCtx)
    (h : contextualCheckBlockHeader (blockHeaderToInfo b.header powValid) ctx = true) :
    b.header.bits = ctx.expectedBits ∧
    (b.header.time.toNat : Int) > ctx.prevMtp ∧
    (b.header.time.toNat : Int) ≤ ctx.adjustedTime + MAX_FUTURE_BLOCK_TIME :=
  ⟨contextualHeader_requires_expected_bits _ _ h,
   contextualHeader_requires_strict_mtp _ _ h,
   contextualHeader_bounded_future_time _ _ h⟩

/-- **Non-Empty Block Coinbase Lift**: any block with `b.vtx ≠ []` maps cleanly to
    `CoinbaseInfo` whose `voutScripts`, `hasWitness`, `scriptSig`, and `witnessStack`
    match `b.vtx[0]` directly. -/
theorem fullBlock_valid_nonempty_coinbase (b : ConsensusSer.Block)
    (hne : b.vtx ≠ []) :
    let cb := b.vtx[0]'(List.length_pos_iff.mpr hne)
    (blockToCoinbaseInfo b).voutScripts = cb.vout.map (·.scriptPubKey) ∧
    (blockToCoinbaseInfo b).hasWitness = cb.hasWitness ∧
    (blockToCoinbaseInfo b).scriptSig = (cb.vin[0]?.map (·.scriptSig)).getD [] ∧
    (blockToCoinbaseInfo b).witnessStack = (cb.vin[0]?.map (·.witness)).getD [] := by
  cases b with
  | mk hdr vtx =>
    cases vtx with
    | nil => exact absurd rfl hne
    | cons cb rest =>
      simp [blockToCoinbaseInfo, txToCoinbaseInfo]

/-- **Witness Merkle Root Coinbase Independence on Wire Blocks**: replacing the coinbase
    transaction at index 0 of a non-empty `ConsensusSer.Block` leaves
    `fullBlockWitnessMerkleRoot` unchanged. -/
theorem fullBlock_witness_merkle_coinbase_independent (hdr : ConsensusSer.BlockHeader)
    (cb₁ cb₂ : ConsensusSer.Transaction) (rest : List ConsensusSer.Transaction) :
    fullBlockWitnessMerkleRoot { header := hdr, vtx := cb₁ :: rest } =
      fullBlockWitnessMerkleRoot { header := hdr, vtx := cb₂ :: rest } := by
  simp [fullBlockWitnessMerkleRoot, fullBlockWtxids, blockWitnessMerkleRoot]

/-! ### `PowArith` + `ConsensusSer` -> `HeaderCheck` Bridge -/

/-- Block header PoW hash interpreted as a 256-bit little-endian integer, matching
    `CBlockHeader::GetHash()` converted to `arith_uint256`. -/
def blockHeaderPowHash (h : ConsensusSer.BlockHeader) : Nat :=
  Arith256.ofBytesLE (sha256d (ConsensusSer.serializeBlockHeader h))

/-- Lift a wire-serialized `ConsensusSer.BlockHeader` into `BlockCheck.BlockHeaderInfo`
    with `powValid` computed directly by `Pow.checkProofOfWork` (replacing the free
    `powValid : Bool` parameter). -/
def blockHeaderToInfoWithPow (h : ConsensusSer.BlockHeader)
    (powParams : Pow.ConsensusParams) : BlockHeaderInfo :=
  blockHeaderToInfo h (Pow.checkProofOfWork false (blockHeaderPowHash h) h.bits powParams)

/-- Build `BlockCheck.HeaderCtx` with `expectedBits` computed directly by
    `Pow.getNextWorkRequired` and `enforceBip94` taken from `powParams` (replacing
    the free `expectedBits : UInt32` parameter). -/
def headerCtxFromPow
    (height : Nat) (prevBits : UInt32)
    (powChainDesc : List Pow.BlockNode) (powParams : Pow.ConsensusParams)
    (h : ConsensusSer.BlockHeader)
    (prevMtp adjustedTime : Int)
    (bip34Active bip66Active bip65Active : Bool)
    (periodFirstTime : Int) (isRetargetBoundary : Bool) : HeaderCtx :=
  {
    height := height
    prevBits := prevBits
    expectedBits := Pow.getNextWorkRequired powChainDesc (h.time.toNat : Int) powParams
    prevMtp := prevMtp
    adjustedTime := adjustedTime
    bip34Active := bip34Active
    bip66Active := bip66Active
    bip65Active := bip65Active
    enforceBip94 := powParams.enforceBIP94
    periodFirstTime := periodFirstTime
    isRetargetBoundary := isRetargetBoundary
  }

/-- Any block header decoded by `ConsensusSer.unserializeBlockHeader` has 32-byte
    `prevBlock` and `merkleRoot` hashes, serializes to exactly 80 bytes, and matches
    the consumed input prefix canonically. -/
theorem unserializeBlockHeader_wellFormed {bs rest : List UInt8}
    {hdr : ConsensusSer.BlockHeader}
    (hu : ConsensusSer.unserializeBlockHeader bs = some (hdr, rest)) :
    hdr.WellFormed ∧
    (ConsensusSer.serializeBlockHeader hdr).length = 80 ∧
    bs = ConsensusSer.serializeBlockHeader hdr ++ rest := by
  have hwf := ConsensusSer.unserializeBlockHeader_wellFormed hu
  exact ⟨hwf, ConsensusSer.blockHeader_len_80 hdr hwf.1 hwf.2,
    ConsensusSer.blockHeader_canonical bs hdr rest hu⟩

/-- **PoW -> Context-Free Header Check**: passing `checkBlockHeader` on
    `blockHeaderToInfoWithPow h powParams` guarantees real `Pow.checkProofOfWork`
    and `Arith256.norm256 (blockHeaderPowHash h) ≤ Arith256.norm256 powParams.powLimit`. -/
theorem wireHeader_checkBlockHeader_requires_pow (h : ConsensusSer.BlockHeader)
    (powParams : Pow.ConsensusParams)
    (hok : checkBlockHeader (blockHeaderToInfoWithPow h powParams) true = true) :
    Pow.checkProofOfWork false (blockHeaderPowHash h) h.bits powParams = true ∧
    Arith256.norm256 (blockHeaderPowHash h) ≤ Arith256.norm256 powParams.powLimit := by
  have hpow : Pow.checkProofOfWork false (blockHeaderPowHash h) h.bits powParams = true :=
    checkBlockHeader_pow_required _ hok
  exact ⟨hpow, Pow.checkProofOfWorkImpl_true_le_powLimit _ _ _ hpow⟩

/-- **Wire -> PoW -> Contextual Header Validation**: when raw 80-byte wire bytes decode
    via `ConsensusSer.unserializeBlockHeader raw = some (h, [])` and pass both
    `checkBlockHeader` and `contextualCheckBlockHeader` under `blockHeaderToInfoWithPow`
    and `headerCtxFromPow`, then:
    - real `Pow.checkProofOfWork` holds (and header hash ≤ `powParams.powLimit`),
    - `h` serializes canonically to 80 bytes equal to `raw`,
    - `h.bits = Pow.getNextWorkRequired powChainDesc h.time powParams`,
    - `h.time > prevMtp` and `h.time ≤ adjustedTime + MAX_FUTURE_BLOCK_TIME`,
    - active BIP 34/66/65 gates enforce minimum header versions `≥ 2 / 3 / 4`. -/
theorem wireHeader_contextualCheck_with_pow
    (raw : List UInt8) (h : ConsensusSer.BlockHeader)
    (height : Nat) (prevBits : UInt32)
    (powChainDesc : List Pow.BlockNode) (powParams : Pow.ConsensusParams)
    (prevMtp adjustedTime : Int)
    (bip34Active bip66Active bip65Active : Bool)
    (periodFirstTime : Int) (isRetargetBoundary : Bool)
    (hdeser : ConsensusSer.unserializeBlockHeader raw = some (h, []))
    (hcbh : checkBlockHeader (blockHeaderToInfoWithPow h powParams) true = true)
    (hctx : contextualCheckBlockHeader (blockHeaderToInfoWithPow h powParams)
      (headerCtxFromPow height prevBits powChainDesc powParams h prevMtp adjustedTime
        bip34Active bip66Active bip65Active periodFirstTime isRetargetBoundary) = true) :
    Pow.checkProofOfWork false (blockHeaderPowHash h) h.bits powParams = true ∧
    (ConsensusSer.serializeBlockHeader h).length = 80 ∧
    raw = ConsensusSer.serializeBlockHeader h ∧
    h.bits = Pow.getNextWorkRequired powChainDesc (h.time.toNat : Int) powParams ∧
    (h.time.toNat : Int) > prevMtp ∧
    (h.time.toNat : Int) ≤ adjustedTime + MAX_FUTURE_BLOCK_TIME ∧
    (bip34Active = true → h.version.toInt ≥ 2) ∧
    (bip66Active = true → h.version.toInt ≥ 3) ∧
    (bip65Active = true → h.version.toInt ≥ 4) := by
  have ⟨_, hlen, hcan⟩ := unserializeBlockHeader_wellFormed hdeser
  simp only [List.append_nil] at hcan
  have ⟨hpow, _⟩ := wireHeader_checkBlockHeader_requires_pow h powParams hcbh
  have hbits := contextualHeader_requires_expected_bits _ _ hctx
  have hmtp := contextualHeader_requires_strict_mtp _ _ hctx
  have hfut := contextualHeader_bounded_future_time _ _ hctx
  have hvers := contextualHeader_version_gates _ _ hctx
  exact ⟨hpow, hlen, hcan, hbits, hmtp, hfut, hvers.1, hvers.2.1, hvers.2.2⟩

/-! ### `VersionBits` -> `BlockCheck` Soft-Fork Activation Gates Bridge -/

/-- Soft-fork deployment descriptors for BIP 34, BIP 65, BIP 66, CSV (BIP 68/112/113),
    and SegWit (BIP 141/143/147). Each entry is a `VersionBits.DeploymentKind`
    (buried activation height or BIP 9 `ThresholdState` machine) evaluated directly
    via `VersionBits.Ffi.deploymentActiveAfter`. -/
structure SoftForkDeployments where
  bip34 : VersionBits.DeploymentKind
  bip65 : VersionBits.DeploymentKind
  bip66 : VersionBits.DeploymentKind
  csv : VersionBits.DeploymentKind
  segwit : VersionBits.DeploymentKind
  deriving DecidableEq, Repr

/-- Build `SoftForkDeployments` directly from Bitcoin Core's `VersionBits.BuriedHeights`
    using `VersionBits.deploymentHeight`. -/
def SoftForkDeployments.ofBuriedHeights (bh : VersionBits.BuriedHeights) : SoftForkDeployments :=
  {
    bip34 := .buried (VersionBits.deploymentHeight bh VersionBits.DEPLOYMENT_HEIGHTINCB)
    bip65 := .buried (VersionBits.deploymentHeight bh VersionBits.DEPLOYMENT_CLTV)
    bip66 := .buried (VersionBits.deploymentHeight bh VersionBits.DEPLOYMENT_DERSIG)
    csv := .buried (VersionBits.deploymentHeight bh VersionBits.DEPLOYMENT_CSV)
    segwit := .buried (VersionBits.deploymentHeight bh VersionBits.DEPLOYMENT_SEGWIT)
  }

/-- Assemble `BlockCheck.ContextualBlockCtx` with BIP 34, CSV/BIP 113, and SegWit
    activation flags computed directly from `VersionBits.Ffi.deploymentActiveAfter`
    on `(chain, pindexPrev)`. -/
def blockToContextualCtxFromVersionBits
    (deps : SoftForkDeployments) (chain : Array VersionBits.BlockNode)
    (pindexPrev : Option Nat)
    (height : Nat) (prevMtp : Int) (allTxsFinal : Bool)
    (b : ConsensusSer.Block) : ContextualBlockCtx :=
  blockToContextualCtx
    height prevMtp
    (VersionBits.Ffi.deploymentActiveAfter deps.bip34 chain pindexPrev)
    (VersionBits.Ffi.deploymentActiveAfter deps.csv chain pindexPrev)
    (VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev)
    allTxsFinal b

/-- Assemble `BlockCheck.HeaderCtx` with `expectedBits` computed by `Pow.getNextWorkRequired`
    and BIP 34/66/65 header-version gates computed directly by
    `VersionBits.Ffi.deploymentActiveAfter`. -/
def headerCtxFromPowAndVersionBits
    (deps : SoftForkDeployments) (vbChain : Array VersionBits.BlockNode)
    (pindexPrev : Option Nat)
    (height : Nat) (prevBits : UInt32)
    (powChainDesc : List Pow.BlockNode) (powParams : Pow.ConsensusParams)
    (h : ConsensusSer.BlockHeader)
    (prevMtp adjustedTime periodFirstTime : Int)
    (isRetargetBoundary : Bool) : HeaderCtx :=
  headerCtxFromPow height prevBits powChainDesc powParams h prevMtp adjustedTime
    (VersionBits.Ffi.deploymentActiveAfter deps.bip34 vbChain pindexPrev)
    (VersionBits.Ffi.deploymentActiveAfter deps.bip66 vbChain pindexPrev)
    (VersionBits.Ffi.deploymentActiveAfter deps.bip65 vbChain pindexPrev)
    periodFirstTime isRetargetBoundary

/-- Exact characterization of `SoftForkDeployments.ofBuriedHeights`: each of the five
    gates evaluated via `VersionBits.Ffi.deploymentActiveAfter` equals
    `VersionBits.buriedActiveAfter` at the corresponding height in `bh`. -/
theorem softForkDeployments_ofBuriedHeights_activeAfter
    (bh : VersionBits.BuriedHeights)
    (chain : Array VersionBits.BlockNode) (pindexPrev : Option Nat) :
    let deps := SoftForkDeployments.ofBuriedHeights bh
    let prevH := pindexPrev.bind (fun id => (VersionBits.getNode chain id).map (fun n => (n.height : Int)))
    VersionBits.Ffi.deploymentActiveAfter deps.bip34 chain pindexPrev =
      VersionBits.buriedActiveAfter prevH bh.bip34Height ∧
    VersionBits.Ffi.deploymentActiveAfter deps.bip65 chain pindexPrev =
      VersionBits.buriedActiveAfter prevH bh.bip65Height ∧
    VersionBits.Ffi.deploymentActiveAfter deps.bip66 chain pindexPrev =
      VersionBits.buriedActiveAfter prevH bh.bip66Height ∧
    VersionBits.Ffi.deploymentActiveAfter deps.csv chain pindexPrev =
      VersionBits.buriedActiveAfter prevH bh.csvHeight ∧
    VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev =
      VersionBits.buriedActiveAfter prevH bh.segwitHeight := by
  simp only [SoftForkDeployments.ofBuriedHeights,
    VersionBits.Ffi.deploymentActiveAfter_buried, VersionBits.deploymentHeight,
    VersionBits.DEPLOYMENT_HEIGHTINCB, VersionBits.DEPLOYMENT_CLTV,
    VersionBits.DEPLOYMENT_DERSIG, VersionBits.DEPLOYMENT_CSV,
    VersionBits.DEPLOYMENT_SEGWIT, VersionBits.INT16_MIN]
  have h65 : (-32767 : Int) ≠ -32768 := by decide
  have h66_1 : (-32766 : Int) ≠ -32768 := by decide
  have h66_2 : (-32766 : Int) ≠ -32767 := by decide
  have hcsv_1 : (-32765 : Int) ≠ -32768 := by decide
  have hcsv_2 : (-32765 : Int) ≠ -32767 := by decide
  have hcsv_3 : (-32765 : Int) ≠ -32766 := by decide
  have hsw_1 : (-32764 : Int) ≠ -32768 := by decide
  have hsw_2 : (-32764 : Int) ≠ -32767 := by decide
  have hsw_3 : (-32764 : Int) ≠ -32766 := by decide
  have hsw_4 : (-32764 : Int) ≠ -32765 := by decide
  simp only [↓reduceIte, h65, h66_1, h66_2, hcsv_1, hcsv_2, hcsv_3, hsw_1, hsw_2, hsw_3, hsw_4,
    and_self]

/-- **VersionBits -> SegWit Witness Commitment Gate**:
    when `contextualCheckBlock` succeeds under `blockToContextualCtxFromVersionBits`:
    - if `VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev = true` and
      any transaction in `b.vtx` carries witness data, then the coinbase contains a valid
      witness commitment output AND a 32-byte witness nonce whose
      `sha256d (fullBlockWitnessMerkleRoot b ++ nonce)` matches `extractCommitmentHash`;
    - if `VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev = false`,
      every transaction is witness-free and `getBlockWeight b = 4 * base_size`. -/
theorem contextualBlock_versionBits_segwit_requires_commit
    (deps : SoftForkDeployments) (chain : Array VersionBits.BlockNode)
    (pindexPrev : Option Nat)
    (height : Nat) (prevMtp : Int) (allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (h : contextualCheckBlock
      (blockToContextualCtxFromVersionBits deps chain pindexPrev height prevMtp allTxsFinal b) = true) :
    (VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev = true →
      b.vtx.any ConsensusSer.Transaction.hasWitness = true →
      ∃ s ∈ (blockToCoinbaseInfo b).voutScripts,
        s.length ≥ MINIMUM_WITNESS_COMMITMENT ∧
        s.take 6 = WITNESS_COMMITMENT_PREFIX ∧
        ∃ nonce : List UInt8,
          (blockToCoinbaseInfo b).witnessStack = [nonce] ∧
          (blockToCoinbaseInfo b).hasWitness = true ∧
          nonce.length = 32 ∧
          sha256d (fullBlockWitnessMerkleRoot b ++ nonce) = extractCommitmentHash s) ∧
    (VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev = false →
      (∀ tx ∈ b.vtx, tx.hasWitness = false) ∧
      ConsensusSer.getBlockWeight b = 4 * (ConsensusSer.serializeBlock b false).length) := by
  unfold blockToContextualCtxFromVersionBits at h
  constructor
  · intro hseg hwit
    simp only [contextualCheckBlock, Bool.and_eq_true] at h
    have hwc : checkWitnessCommitment
        (blockToContextualCtx height prevMtp
          (VersionBits.Ffi.deploymentActiveAfter deps.bip34 chain pindexPrev)
          (VersionBits.Ffi.deploymentActiveAfter deps.csv chain pindexPrev)
          (VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev)
          allTxsFinal b) = true := h.1.2
    simp only [checkWitnessCommitment, blockToContextualCtx, hseg, ↓reduceIte] at hwc
    cases hfind : findLastWitnessCommitment (blockToCoinbaseInfo b).voutScripts with
    | none =>
      simp [hfind, hwit] at hwc
    | some s =>
      simp only [hfind] at hwc
      have ⟨hmem, hlen, hpre⟩ := findLastWitnessCommitment_some_spec _ _ hfind
      cases hws : (blockToCoinbaseInfo b).witnessStack with
      | nil => simp [hws] at hwc
      | cons nonce rest =>
        cases rest with
        | cons _ _ => simp [hws] at hwc
        | nil =>
          simp only [hws, Bool.and_eq_true, beq_iff_eq] at hwc
          exact ⟨s, hmem, hlen, hpre, nonce, rfl, hwc.1.1, hwc.1.2, hwc.2⟩
  · intro hnoseg
    rw [hnoseg] at h
    exact fullBlock_no_segwit_weight_exact height prevMtp _ _ allTxsFinal b h

/-- **BIP 9 ThresholdState -> Witness Rejection**: when `deps.segwit = .bip9 p` and
    `VersionBits.getStateFor p chain pindexPrev ≠ .active`, `contextualCheckBlock`
    rejects any witness-bearing block. -/
theorem contextualBlock_versionBits_bip9_segwit_inactive_rejects_witness
    (deps : SoftForkDeployments) (p : VersionBits.DeploymentParams)
    (chain : Array VersionBits.BlockNode) (pindexPrev : Option Nat)
    (height : Nat) (prevMtp : Int) (allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (hdep : deps.segwit = .bip9 p)
    (hinact : VersionBits.getStateFor p chain pindexPrev ≠ .active)
    (h : contextualCheckBlock
      (blockToContextualCtxFromVersionBits deps chain pindexPrev height prevMtp allTxsFinal b) = true) :
    ∀ tx ∈ b.vtx, tx.hasWitness = false := by
  have hfalse : VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev = false := by
    rw [hdep, VersionBits.Ffi.deploymentActiveAfter_bip9]
    simp [VersionBits.bip9ActiveAfter, hinact]
  exact (contextualBlock_versionBits_segwit_requires_commit
    deps chain pindexPrev height prevMtp allTxsFinal b h).2 hfalse |>.1

/-- **VersionBits -> BIP 34 Coinbase Height Gate**: when
    `VersionBits.Ffi.deploymentActiveAfter deps.bip34 chain pindexPrev = true` and
    `contextualCheckBlock` succeeds under `blockToContextualCtxFromVersionBits`,
    the coinbase `scriptSig` must begin with `encodeBip34Height height`. -/
theorem contextualBlock_versionBits_bip34_height
    (deps : SoftForkDeployments) (chain : Array VersionBits.BlockNode)
    (pindexPrev : Option Nat)
    (height : Nat) (prevMtp : Int) (allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (hb34 : VersionBits.Ffi.deploymentActiveAfter deps.bip34 chain pindexPrev = true)
    (h : contextualCheckBlock
      (blockToContextualCtxFromVersionBits deps chain pindexPrev height prevMtp allTxsFinal b) = true) :
    (blockToCoinbaseInfo b).scriptSig.take (encodeBip34Height height).length =
      encodeBip34Height height := by
  unfold blockToContextualCtxFromVersionBits at h
  exact contextualBlock_bip34_prefix
    (blockToContextualCtx height prevMtp
      (VersionBits.Ffi.deploymentActiveAfter deps.bip34 chain pindexPrev)
      (VersionBits.Ffi.deploymentActiveAfter deps.csv chain pindexPrev)
      (VersionBits.Ffi.deploymentActiveAfter deps.segwit chain pindexPrev)
      allTxsFinal b)
    hb34 h

/-- **VersionBits + PowArith -> Header Version & Difficulty Gates**:
    passing `contextualCheckBlockHeader` under `headerCtxFromPowAndVersionBits`
    enforces exact `Pow.getNextWorkRequired` bits AND BIP 34/66/65 minimum header
    versions whenever `VersionBits.Ffi.deploymentActiveAfter` marks them active. -/
theorem headerCheck_pow_and_versionBits_gates
    (deps : SoftForkDeployments) (vbChain : Array VersionBits.BlockNode)
    (pindexPrev : Option Nat)
    (height : Nat) (prevBits : UInt32)
    (powChainDesc : List Pow.BlockNode) (powParams : Pow.ConsensusParams)
    (h : ConsensusSer.BlockHeader)
    (prevMtp adjustedTime periodFirstTime : Int)
    (isRetargetBoundary : Bool)
    (hctx : contextualCheckBlockHeader (blockHeaderToInfoWithPow h powParams)
      (headerCtxFromPowAndVersionBits deps vbChain pindexPrev height prevBits
        powChainDesc powParams h prevMtp adjustedTime periodFirstTime isRetargetBoundary) = true) :
    h.bits = Pow.getNextWorkRequired powChainDesc (h.time.toNat : Int) powParams ∧
    (VersionBits.Ffi.deploymentActiveAfter deps.bip34 vbChain pindexPrev = true → h.version.toInt ≥ 2) ∧
    (VersionBits.Ffi.deploymentActiveAfter deps.bip66 vbChain pindexPrev = true → h.version.toInt ≥ 3) ∧
    (VersionBits.Ffi.deploymentActiveAfter deps.bip65 vbChain pindexPrev = true → h.version.toInt ≥ 4) := by
  unfold headerCtxFromPowAndVersionBits at hctx
  have hbits := contextualHeader_requires_expected_bits _ _ hctx
  have hvers := contextualHeader_version_gates _ _ hctx
  exact ⟨hbits, hvers.1, hvers.2.1, hvers.2.2⟩

/-! ### `TxCheck` + `ConsensusSer` -> `BlockCheck` Bridge -/

private theorem readList_tx_hashes_32 (allowWitness : Bool) :
    ∀ n bs vtx rest,
      ConsensusSer.readList n (fun s => ConsensusSer.unserializeTransaction s allowWitness) bs =
        some (vtx, rest) →
      ∀ tx ∈ vtx, ∀ inp ∈ tx.vin, inp.prevout.hash.length = 32
  | 0, _, vtx, _, h => by
    simp only [ConsensusSer.readList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    intro tx hmem
    cases hmem
  | n + 1, bs, vtx, rest, h => by
    unfold ConsensusSer.readList at h
    cases h1 : ConsensusSer.unserializeTransaction bs allowWitness with
    | none => simp [h1] at h
    | some p1 =>
      rcases p1 with ⟨tx, bs1⟩
      simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
      cases h2 : ConsensusSer.readList n
          (fun s => ConsensusSer.unserializeTransaction s allowWitness) bs1 with
      | none => simp [h2] at h
      | some p2 =>
        rcases p2 with ⟨vtx', bs2⟩
        simp only [h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, _⟩
        intro t ht
        cases ht with
        | head => exact TxCheck.unserializeTransaction_hashes_32 bs bs1 allowWitness tx h1
        | tail _ hmem => exact readList_tx_hashes_32 allowWitness n bs1 vtx' bs2 h2 t hmem

/-- Every block decoded by `ConsensusSer.unserializeBlock` has a well-formed 80-byte
    header and 32-byte prevout hashes on every input of every transaction (connecting
    `ConsensusSer.unserializeBlock` directly to `TxCheck.unserializeTransaction_hashes_32`). -/
theorem unserializeBlock_header_and_tx_hashes_32
    (raw rest : List UInt8) (allowWitness : Bool) (b : ConsensusSer.Block)
    (hu : ConsensusSer.unserializeBlock raw allowWitness = some (b, rest)) :
    b.header.WellFormed ∧
    (ConsensusSer.serializeBlockHeader b.header).length = 80 ∧
    ∀ tx ∈ b.vtx, ∀ inp ∈ tx.vin, inp.prevout.hash.length = 32 := by
  unfold ConsensusSer.unserializeBlock at hu
  cases h1 : ConsensusSer.unserializeBlockHeader raw with
  | none => simp [h1] at hu
  | some p1 =>
    rcases p1 with ⟨hdr, bs1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at hu
    cases h2 : Common.CompactSize.readCompactSize bs1 true with
    | none => simp [h2] at hu
    | some p2 =>
      rcases p2 with ⟨nTx, bs2⟩
      simp only [h2, Option.bind_some] at hu
      cases h3 : ConsensusSer.readList nTx.toNat
          (fun s => ConsensusSer.unserializeTransaction s allowWitness) bs2 with
      | none => simp [h3] at hu
      | some p3 =>
        rcases p3 with ⟨vtx, bs3⟩
        simp only [h3, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hu
        rcases hu with ⟨rfl, rfl⟩
        have ⟨hwf, hlen, _⟩ := unserializeBlockHeader_wellFormed h1
        exact ⟨hwf, hlen, readList_tx_hashes_32 allowWitness nTx.toNat bs2 vtx bs3 h3⟩

/-- **TxCheck -> Wire Transaction Base-Size Bound**: if a `ConsensusSer.Transaction`
    with 32-byte prevout hashes passes `TxCheck.checkTransaction (TxCheck.fromSerTx tx) = .ok`,
    then its legacy wire serialization obeys `base_size * 4 ≤ MAX_BLOCK_WEIGHT` and
    `base_size ≤ MAX_BLOCK_WEIGHT / 4` (via `TxCheck.checkTransaction_ok_wire_base_weight_bound`). -/
theorem wireTx_checkTransaction_base_weight_bound (tx : ConsensusSer.Transaction)
    (hhashes : ∀ inp ∈ tx.vin, inp.prevout.hash.length = 32)
    (hok : TxCheck.checkTransaction (TxCheck.fromSerTx tx) = .ok) :
    (ConsensusSer.serializeTransaction tx false).length * 4 ≤ MAX_BLOCK_WEIGHT ∧
    (ConsensusSer.serializeTransaction tx false).length ≤ MAX_BLOCK_WEIGHT / 4 := by
  have h32 : ∀ inp ∈ (TxCheck.fromSerTx tx).vin, inp.prevout.hash.size = 32 := by
    intro inp hmem
    unfold TxCheck.fromSerTx at hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨sinp, hsmem, rfl⟩
    simpa [TxCheck.fromSerTxIn, TxCheck.fromSerOutPoint] using hhashes sinp hsmem
  have hbound := TxCheck.checkTransaction_ok_wire_base_weight_bound (TxCheck.fromSerTx tx) h32 hok
  rw [TxCheck.toSerTx_fromSerTx] at hbound
  unfold TxCheck.WITNESS_SCALE_FACTOR TxCheck.MAX_BLOCK_WEIGHT at hbound
  unfold MAX_BLOCK_WEIGHT
  exact ⟨hbound, by omega⟩

/-- **Wire Block -> `TxCheck.checkTransaction` + `BlockCheck.contextualCheckBlock` Bounds**:
    for any raw wire block decoded via `ConsensusSer.unserializeBlock` whose transactions
    each pass `TxCheck.checkTransaction (TxCheck.fromSerTx tx) = .ok` and which passes
    `BlockCheck.contextualCheckBlock`:
    - the header serializes to 80 bytes,
    - every transaction `tx ∈ b.vtx` has legacy wire weight
      `(ConsensusSer.serializeTransaction tx false).length * 4 ≤ MAX_BLOCK_WEIGHT`,
    - the full block obeys `ConsensusSer.getBlockWeight b ≤ MAX_BLOCK_WEIGHT` and
      `4 * (ConsensusSer.serializeBlock b false).length ≤ MAX_BLOCK_WEIGHT`. -/
theorem wireBlock_txcheck_contextual_weight_bounds
    (raw rest : List UInt8) (allowWitness : Bool)
    (height : Nat) (prevMtp : Int)
    (bip34Active bip113Active segwitActive allTxsFinal : Bool)
    (b : ConsensusSer.Block)
    (hu : ConsensusSer.unserializeBlock raw allowWitness = some (b, rest))
    (htxs : ∀ tx ∈ b.vtx, TxCheck.checkTransaction (TxCheck.fromSerTx tx) = .ok)
    (hctx : contextualCheckBlock
      (blockToContextualCtx height prevMtp bip34Active bip113Active segwitActive allTxsFinal b) = true) :
    (ConsensusSer.serializeBlockHeader b.header).length = 80 ∧
    (∀ tx ∈ b.vtx,
      (ConsensusSer.serializeTransaction tx false).length * 4 ≤ MAX_BLOCK_WEIGHT) ∧
    ConsensusSer.getBlockWeight b ≤ MAX_BLOCK_WEIGHT ∧
    4 * (ConsensusSer.serializeBlock b false).length ≤ MAX_BLOCK_WEIGHT := by
  have ⟨_, hlen80, hhashes⟩ := unserializeBlock_header_and_tx_hashes_32 raw rest allowWitness b hu
  have htxBounds : ∀ tx ∈ b.vtx,
      (ConsensusSer.serializeTransaction tx false).length * 4 ≤ MAX_BLOCK_WEIGHT := by
    intro tx hmem
    exact (wireTx_checkTransaction_base_weight_bound tx (hhashes tx hmem) (htxs tx hmem)).1
  have hwt : ConsensusSer.getBlockWeight b ≤ MAX_BLOCK_WEIGHT :=
    contextualBlock_weight_bounded _ hctx
  have hbase : 4 * (ConsensusSer.serializeBlock b false).length ≤ MAX_BLOCK_WEIGHT :=
    fullBlock_contextual_weight_bound height prevMtp bip34Active bip113Active segwitActive allTxsFinal b hctx
  exact ⟨hlen80, htxBounds, hwt, hbase⟩

end BlockCheck
