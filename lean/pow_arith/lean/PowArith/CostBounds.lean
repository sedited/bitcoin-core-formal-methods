import PowArith.Arith256
import PowArith.Pow

open Arith256 Pow

namespace PowCost

def ARITH_BITS : Nat := 256
def ARITH_LIMB_BITS : Nat := 32
def ARITH_WIDTH : Nat := 8
def ARITH_LIMB_BYTES : Nat := 4
def ARITH_BYTES : Nat := 32
def ARITH_HEAP_BYTES : Nat := 0

def MAINNET_POW_TARGET_TIMESPAN : Nat := 1209600
def MAINNET_POW_TARGET_SPACING : Nat := 600
def MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL : Nat := 2016
def DIFFICULTY_CLAMP_FACTOR : Nat := 4
def MAX_HEADERS_RESULTS : Nat := 2000

def ADD256_STEPS : Nat := ARITH_WIDTH
def NOT256_STEPS : Nat := ARITH_WIDTH
def SUB256_STEPS : Nat := 3 * ARITH_WIDTH
def CMP256_STEPS : Nat := ARITH_WIDTH
def SHL256_STEPS : Nat := 3 * ARITH_WIDTH
def SHR256_STEPS : Nat := 3 * ARITH_WIDTH
def MUL32_STEPS : Nat := ARITH_WIDTH
def MUL256_MAC_STEPS : Nat := ARITH_WIDTH * (ARITH_WIDTH + 1) / 2
def MUL256_STEPS : Nat := MUL256_MAC_STEPS + 2 * ARITH_WIDTH
def BITS256_MAX_STEPS : Nat := ARITH_WIDTH + (ARITH_LIMB_BITS - 1)
def DIV256_SETUP_STEPS : Nat := 3 * ARITH_WIDTH + 2 * BITS256_MAX_STEPS + SHL256_STEPS
def DIV256_ITER_STEPS : Nat := CMP256_STEPS + SUB256_STEPS + 1 + SHR256_STEPS
def DIV256_MAX_SHIFTS : Nat := ARITH_BITS
def DIV256_MAX_STEPS : Nat := DIV256_SETUP_STEPS + DIV256_MAX_SHIFTS * DIV256_ITER_STEPS
def SETCOMPACT_MAX_STEPS : Nat := ARITH_WIDTH + SHL256_STEPS + 2
def GETCOMPACT_MAX_STEPS : Nat := BITS256_MAX_STEPS + SHR256_STEPS + 4
def BYTES_CONV_STEPS : Nat := ARITH_WIDTH

def DERIVE_TARGET_MAX_STEPS : Nat := SETCOMPACT_MAX_STEPS + BYTES_CONV_STEPS + 2 * CMP256_STEPS + 2
def CHECK_POW_MAX_STEPS : Nat := DERIVE_TARGET_MAX_STEPS + BYTES_CONV_STEPS + CMP256_STEPS
def RETARGET_TARGET_MAX_STEPS : Nat :=
  SETCOMPACT_MAX_STEPS + MUL32_STEPS + ARITH_WIDTH + DIV256_MAX_STEPS + BYTES_CONV_STEPS + CMP256_STEPS
def CALC_NEXT_WORK_MAX_STEPS : Nat := 4 + RETARGET_TARGET_MAX_STEPS + GETCOMPACT_MAX_STEPS
def GET_NEXT_WORK_NON_RETARGET_STEPS : Nat := GETCOMPACT_MAX_STEPS + BYTES_CONV_STEPS + 2
def GET_NEXT_WORK_RETARGET_STEPS : Nat :=
  GETCOMPACT_MAX_STEPS + BYTES_CONV_STEPS + 2 + CALC_NEXT_WORK_MAX_STEPS
def PERMITTED_DIFF_NON_RETARGET_STEPS : Nat := 3
def PERMITTED_DIFF_RETARGET_STEPS : Nat :=
  3 + SETCOMPACT_MAX_STEPS +
    2 * (RETARGET_TARGET_MAX_STEPS + GETCOMPACT_MAX_STEPS + SETCOMPACT_MAX_STEPS + CMP256_STEPS)
def BLOCK_PROOF_TARGET_MAX_STEPS : Nat := NOT256_STEPS + 2 * ADD256_STEPS + DIV256_MAX_STEPS
def GET_BLOCK_PROOF_MAX_STEPS : Nat :=
  SETCOMPACT_MAX_STEPS + CMP256_STEPS + 2 + BLOCK_PROOF_TARGET_MAX_STEPS

def ARITH_OP_MAX_STACK_BYTES : Nat := 3 * ARITH_BYTES
def CHECK_POW_STACK_BYTES : Nat := 3 * ARITH_BYTES
def GET_BLOCK_PROOF_STACK_BYTES : Nat := 5 * ARITH_BYTES
def CALC_NEXT_WORK_STACK_BYTES : Nat := 6 * ARITH_BYTES
def PERMITTED_DIFF_STACK_BYTES : Nat := 9 * ARITH_BYTES

def SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS : Nat :=
  CHECK_POW_MAX_STEPS + PERMITTED_DIFF_NON_RETARGET_STEPS
def SINGLE_HEADER_POW_DIFF_RETARGET_STEPS : Nat :=
  CHECK_POW_MAX_STEPS + PERMITTED_DIFF_RETARGET_STEPS
def SINGLE_HEADER_FULL_NON_RETARGET_STEPS : Nat :=
  CHECK_POW_MAX_STEPS + PERMITTED_DIFF_NON_RETARGET_STEPS +
    GET_NEXT_WORK_NON_RETARGET_STEPS + GET_BLOCK_PROOF_MAX_STEPS
def SINGLE_HEADER_FULL_RETARGET_STEPS : Nat :=
  CHECK_POW_MAX_STEPS + PERMITTED_DIFF_RETARGET_STEPS +
    GET_NEXT_WORK_RETARGET_STEPS + GET_BLOCK_PROOF_MAX_STEPS

def MAINNET_BATCH_2000_POW_DIFF_STEPS : Nat :=
  (MAX_HEADERS_RESULTS - 1) * SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS +
    SINGLE_HEADER_POW_DIFF_RETARGET_STEPS
def MAINNET_BATCH_2000_FULL_STEPS : Nat :=
  (MAX_HEADERS_RESULTS - 1) * SINGLE_HEADER_FULL_NON_RETARGET_STEPS +
    SINGLE_HEADER_FULL_RETARGET_STEPS
def MAINNET_BATCH_2000_FULL_DIV_SHIFTS : Nat :=
  (MAX_HEADERS_RESULTS - 1) * DIV256_MAX_SHIFTS + 4 * DIV256_MAX_SHIFTS
def WORST_BATCH_2000_POW_DIFF_STEPS : Nat :=
  MAX_HEADERS_RESULTS * SINGLE_HEADER_POW_DIFF_RETARGET_STEPS
def WORST_BATCH_2000_FULL_STEPS : Nat :=
  MAX_HEADERS_RESULTS * SINGLE_HEADER_FULL_RETARGET_STEPS

structure OpCost where
  limbSteps : Nat
  divShifts : Nat
  stackBytes : Nat
  heapBytes : Nat
  deriving Repr, DecidableEq

def OpCost.seq (c1 c2 : OpCost) : OpCost :=
  { limbSteps := c1.limbSteps + c2.limbSteps
    divShifts := c1.divShifts + c2.divShifts
    stackBytes := max c1.stackBytes c2.stackBytes
    heapBytes := c1.heapBytes + c2.heapBytes }

def OpCost.withFrame (frameBytes : Nat) (c : OpCost) : OpCost :=
  { c with stackBytes := frameBytes + c.stackBytes }

def mainnetConsensusParams (powLimit : Nat) : ConsensusParams :=
  { powLimit := powLimit
    nPowTargetTimespan := Int.ofNat MAINNET_POW_TARGET_TIMESPAN
    nPowTargetSpacing := Int.ofNat MAINNET_POW_TARGET_SPACING
    fPowAllowMinDifficultyBlocks := false
    fPowNoRetargeting := false
    enforceBIP94 := false }

def bits256BitScan (limb : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if (limb >>> (k + 1)) % 2 != 0 then 1
    else 1 + bits256BitScan limb k

def bits256LimbScan (v : Nat) : Nat → Nat
  | 0 => 0
  | pos + 1 =>
    let limb := (v >>> (32 * pos)) % (2 ^ 32)
    if limb != 0 then 1 + bits256BitScan limb 31
    else 1 + bits256LimbScan v pos

def mul256TriangularSteps : Nat → Nat
  | 0 => 0
  | k + 1 => (k + 1) + mul256TriangularSteps k

def div256LoopSteps : Nat → Nat × Nat
  | 0 => (DIV256_ITER_STEPS, 1)
  | k + 1 =>
    let (st, sh) := div256LoopSteps k
    (st + DIV256_ITER_STEPS, sh + 1)

def add256WithSteps (a b : Nat) : Nat × OpCost :=
  (add256 a b,
    { limbSteps := ADD256_STEPS
      divShifts := 0
      stackBytes := 2 * ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def sub256WithSteps (a b : Nat) : Nat × OpCost :=
  (sub256 a b,
    { limbSteps := SUB256_STEPS
      divShifts := 0
      stackBytes := 2 * ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def not256WithSteps (a : Nat) : Nat × OpCost :=
  (not256 a,
    { limbSteps := NOT256_STEPS
      divShifts := 0
      stackBytes := 2 * ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def mul32WithSteps (a : Nat) (b32 : UInt32) : Nat × OpCost :=
  (mul256 a b32.toNat,
    { limbSteps := MUL32_STEPS
      divShifts := 0
      stackBytes := ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def mul256WithSteps (a b : Nat) : Nat × OpCost :=
  (mul256 a b,
    { limbSteps := mul256TriangularSteps ARITH_WIDTH + 2 * ARITH_WIDTH
      divShifts := 0
      stackBytes := ARITH_OP_MAX_STACK_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def shl256WithSteps (a s : Nat) : Nat × OpCost :=
  (shl256 a s,
    { limbSteps := SHL256_STEPS
      divShifts := 0
      stackBytes := 2 * ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def shr256WithSteps (a s : Nat) : Nat × OpCost :=
  (shr256 a s,
    { limbSteps := SHR256_STEPS
      divShifts := 0
      stackBytes := 2 * ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def bits256WithSteps (a : Nat) : Nat × OpCost :=
  (bits256 a,
    { limbSteps := bits256LimbScan (norm256 a) ARITH_WIDTH
      divShifts := 0
      stackBytes := ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES })

def div256WithSteps (a b : Nat) : Nat × OpCost :=
  let (numBits, cNum) := bits256WithSteps a
  let (divBits, cDiv) := bits256WithSteps b
  let baseSteps := 3 * ARITH_WIDTH + cNum.limbSteps + cDiv.limbSteps
  if divBits == 0 then
    (0,
      { limbSteps := baseSteps
        divShifts := 0
        stackBytes := ARITH_OP_MAX_STACK_BYTES
        heapBytes := ARITH_HEAP_BYTES })
  else if divBits > numBits then
    (0,
      { limbSteps := baseSteps
        divShifts := 0
        stackBytes := ARITH_OP_MAX_STACK_BYTES
        heapBytes := ARITH_HEAP_BYTES })
  else
    let shift := numBits - divBits
    let (loopSteps, loopShifts) := div256LoopSteps shift
    (div256 a b,
      { limbSteps := baseSteps + SHL256_STEPS + loopSteps
        divShifts := loopShifts
        stackBytes := ARITH_OP_MAX_STACK_BYTES
        heapBytes := ARITH_HEAP_BYTES })

def setCompactWithSteps (nCompact : UInt32) : CompactResult × OpCost :=
  let nSize : Nat := (nCompact >>> 24).toNat
  let nWord0 : Nat := (nCompact &&& 0x007fffff).toNat
  let (val, nWord, shiftCost) : Nat × Nat × OpCost :=
    if nSize ≤ 3 then
      let w := nWord0 >>> (8 * (3 - nSize))
      (w, w, { limbSteps := ARITH_WIDTH, divShifts := 0, stackBytes := ARITH_BYTES, heapBytes := ARITH_HEAP_BYTES })
    else
      let (sv, cShl) := shl256WithSteps nWord0 (8 * (nSize - 3))
      (sv, nWord0, { cShl with limbSteps := ARITH_WIDTH + cShl.limbSteps })
  let negative := (nWord != 0) && ((nCompact &&& 0x00800000) != 0)
  let overflow := (nWord != 0) &&
    ((nSize > 34) || (nWord > 0xff && nSize > 33) || (nWord > 0xffff && nSize > 32))
  ({ val := val, negative := negative, overflow := overflow },
    { shiftCost with limbSteps := shiftCost.limbSteps + 2 })

def getCompactWithSteps (a : Nat) (fNegative : Bool := false) : UInt32 × OpCost :=
  let v := a % MOD256
  let (b, cBits) := bits256WithSteps v
  let nSize0 := (b + 7) / 8
  let (nCompact0, cBody) : Nat × OpCost :=
    if nSize0 ≤ 3 then
      ((v % (2 ^ 64)) <<< (8 * (3 - nSize0)),
        { limbSteps := cBits.limbSteps + 2
          divShifts := 0
          stackBytes := ARITH_BYTES
          heapBytes := ARITH_HEAP_BYTES })
    else
      let (sv, cShr) := shr256WithSteps v (8 * (nSize0 - 3))
      (sv % (2 ^ 64),
        { limbSteps := cBits.limbSteps + cShr.limbSteps + 2
          divShifts := 0
          stackBytes := cShr.stackBytes
          heapBytes := ARITH_HEAP_BYTES })
  let (nCompact1, nSize1) :=
    if (nCompact0 &&& 0x00800000) != 0 then
      (nCompact0 >>> 8, nSize0 + 1)
    else
      (nCompact0, nSize0)
  let nCompact2 := nCompact1 ||| (nSize1 <<< 24)
  let nCompact3 :=
    if fNegative && ((nCompact2 &&& 0x007fffff) != 0) then
      nCompact2 ||| 0x00800000
    else
      nCompact2
  (UInt32.ofNat nCompact3, { cBody with limbSteps := cBody.limbSteps + 2 })

def deriveTargetWithSteps (nBits : UInt32) (powLimit : Nat) : Option Nat × OpCost :=
  let (r, cSet) := setCompactWithSteps nBits
  let cCheck : OpCost :=
    { limbSteps := BYTES_CONV_STEPS + 2 * CMP256_STEPS + 2
      divShifts := 0
      stackBytes := 2 * ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES }
  let c := OpCost.seq cSet cCheck
  if r.negative || r.val == 0 || r.overflow || r.val > norm256 powLimit then
    (none, c)
  else
    (some r.val, c)

def checkProofOfWorkWithSteps (hash : Nat) (nBits : UInt32) (params : ConsensusParams) : Bool × OpCost :=
  let (dt, cDt) := deriveTargetWithSteps nBits params.powLimit
  match dt with
  | none => (false, cDt)
  | some bnTarget =>
    let cCmp : OpCost :=
      { limbSteps := BYTES_CONV_STEPS + CMP256_STEPS
        divShifts := 0
        stackBytes := CHECK_POW_STACK_BYTES
        heapBytes := ARITH_HEAP_BYTES }
    (norm256 hash ≤ bnTarget, OpCost.seq cDt cCmp)

def retargetTargetWithSteps (baseBits : UInt32) (timespan targetTimespan : Int) (powLimit : Nat) :
    Nat × OpCost :=
  let (r0, cSet) := setCompactWithSteps baseBits
  let mulArg : UInt32 := UInt32.ofNat timespan.toNat
  let (bn1, cMul) := mul32WithSteps r0.val mulArg
  let (bn2, cDiv) := div256WithSteps bn1 (UInt64.ofInt targetTimespan).toNat
  let cTail : OpCost :=
    { limbSteps := ARITH_WIDTH + BYTES_CONV_STEPS + CMP256_STEPS
      divShifts := 0
      stackBytes := ARITH_OP_MAX_STACK_BYTES
      heapBytes := ARITH_HEAP_BYTES }
  let c := OpCost.seq (OpCost.seq (OpCost.seq cSet cMul) cDiv) cTail
  let lim := norm256 powLimit
  (if bn2 > lim then lim else bn2, c)

def calculateNextWorkRequiredWithSteps (lastBits firstBits : UInt32) (lastTime firstBlockTime : Int)
    (params : ConsensusParams) : UInt32 × OpCost :=
  if params.fPowNoRetargeting then
    (lastBits, { limbSteps := 1, divShifts := 0, stackBytes := 0, heapBytes := ARITH_HEAP_BYTES })
  else
    let nActualTimespan := clampTimespan (lastTime - firstBlockTime) params.nPowTargetTimespan
    let baseBits := if params.enforceBIP94 then firstBits else lastBits
    let (bnNew, cRetarget) := retargetTargetWithSteps baseBits nActualTimespan params.nPowTargetTimespan params.powLimit
    let (compact, cGet) := getCompactWithSteps bnNew false
    let cBody := OpCost.seq cRetarget cGet
    let c := OpCost.withFrame (3 * ARITH_BYTES) { cBody with limbSteps := 4 + cBody.limbSteps }
    (compact, c)

def walkNonMinDiffWithSteps (chain : List BlockNode) (interval : Int) (powLimitBits : UInt32) : UInt32 × Nat :=
  match chain with
  | [] => (powLimitBits, 0)
  | [b] => (b.bits, 1)
  | b :: rest =>
    if Int.tmod b.height interval != 0 && b.bits == powLimitBits then
      let (res, st) := walkNonMinDiffWithSteps rest interval powLimitBits
      (res, st + 1)
    else
      (b.bits, 1)

def getNextWorkRequiredWithSteps (chainDesc : List BlockNode) (blockTime : Int) (params : ConsensusParams) :
    UInt32 × OpCost × Nat :=
  let (powLimitBits, cPowLim0) := getCompactWithSteps params.powLimit false
  let cPowLim : OpCost :=
    { cPowLim0 with limbSteps := cPowLim0.limbSteps + BYTES_CONV_STEPS }
  match chainDesc with
  | [] => (powLimitBits, cPowLim, 0)
  | last :: _ =>
    let interval := difficultyAdjustmentInterval params
    if Int.tmod (last.height + 1) interval != 0 then
      if params.fPowAllowMinDifficultyBlocks then
        if blockTime > last.time + params.nPowTargetSpacing * 2 then
          (powLimitBits, { cPowLim with limbSteps := cPowLim.limbSteps + 2 }, 0)
        else
          let (bits, wSteps) := walkNonMinDiffWithSteps chainDesc interval powLimitBits
          (bits, { cPowLim with limbSteps := cPowLim.limbSteps + 2 }, wSteps)
      else
        (last.bits, { cPowLim with limbSteps := cPowLim.limbSteps + 2 }, 0)
    else
      let idx := (interval - 1).toNat
      let first := chainDesc.getD idx last
      let (bits, cCalc) := calculateNextWorkRequiredWithSteps last.bits first.bits last.time first.time params
      let c := OpCost.seq { cPowLim with limbSteps := cPowLim.limbSteps + 2 } cCalc
      (bits, c, 0)

def retargetCompactBoundWithSteps (oldNbits : UInt32) (timespan targetTimespan : Int) (powLimit : Nat) :
    Nat × OpCost :=
  let (t, cRet) := retargetTargetWithSteps oldNbits timespan targetTimespan powLimit
  let (c, cGet) := getCompactWithSteps t false
  let (r, cSet) := setCompactWithSteps c
  let cCmp : OpCost := { limbSteps := CMP256_STEPS, divShifts := 0, stackBytes := ARITH_BYTES, heapBytes := ARITH_HEAP_BYTES }
  (r.val, OpCost.seq (OpCost.seq (OpCost.seq cRet cGet) cSet) cCmp)

def permittedDifficultyTransitionWithSteps (params : ConsensusParams) (height : Int)
    (oldNbits newNbits : UInt32) : Bool × OpCost :=
  if params.fPowAllowMinDifficultyBlocks then
    (true, { limbSteps := 1, divShifts := 0, stackBytes := 0, heapBytes := ARITH_HEAP_BYTES })
  else
    let interval := difficultyAdjustmentInterval params
    if Int.tmod height interval == 0 then
      let smallestTimespan := Int.tdiv params.nPowTargetTimespan 4
      let largestTimespan := params.nPowTargetTimespan * 4
      let (obsRes, cObs) := setCompactWithSteps newNbits
      let (maxNewTarget, cHiBound) :=
        retargetCompactBoundWithSteps oldNbits largestTimespan params.nPowTargetTimespan params.powLimit
      let cHi := OpCost.seq cObs cHiBound
      if maxNewTarget < obsRes.val then
        (false, OpCost.withFrame (6 * ARITH_BYTES) { cHi with limbSteps := 3 + cHi.limbSteps })
      else
        let (minNewTarget, cLoBound) :=
          retargetCompactBoundWithSteps oldNbits smallestTimespan params.nPowTargetTimespan params.powLimit
        let cBoth := OpCost.seq cHi cLoBound
        let cFinal := OpCost.withFrame (6 * ARITH_BYTES) { cBoth with limbSteps := 3 + cBoth.limbSteps }
        if minNewTarget > obsRes.val then
          (false, cFinal)
        else
          (true, cFinal)
    else if oldNbits != newNbits then
      (false, { limbSteps := 3, divShifts := 0, stackBytes := 0, heapBytes := ARITH_HEAP_BYTES })
    else
      (true, { limbSteps := 3, divShifts := 0, stackBytes := 0, heapBytes := ARITH_HEAP_BYTES })

def blockProofTargetWithSteps (bnTarget : Nat) : Nat × OpCost :=
  let (nt, cNot) := not256WithSteps bnTarget
  let (t1, cAdd1) := add256WithSteps bnTarget 1
  let (q, cDiv) := div256WithSteps nt t1
  let (res, cAdd2) := add256WithSteps q 1
  let c := OpCost.withFrame (2 * ARITH_BYTES) (OpCost.seq (OpCost.seq (OpCost.seq cNot cAdd1) cDiv) cAdd2)
  (res, c)

def getBitsProofWithSteps (bits : UInt32) : Nat × OpCost :=
  let (r, cSet) := setCompactWithSteps bits
  let cCheck : OpCost :=
    { limbSteps := CMP256_STEPS + 2
      divShifts := 0
      stackBytes := ARITH_BYTES
      heapBytes := ARITH_HEAP_BYTES }
  let cHead := OpCost.seq cSet cCheck
  if r.negative || r.overflow || r.val == 0 then
    (0, cHead)
  else
    let (proof, cProof) := blockProofTargetWithSteps r.val
    (proof, OpCost.seq cHead cProof)

structure HeaderCheckInput where
  hash : Nat
  height : Nat
  oldBits : UInt32
  newBits : UInt32
  firstBits : UInt32
  lastTime : Int
  firstTime : Int
  blockTime : Int
  deriving Repr, DecidableEq

def validateHeaderPowDiffWithSteps (params : ConsensusParams) (hdr : HeaderCheckInput) : Bool × OpCost :=
  let (okPow, cPow) := checkProofOfWorkWithSteps hdr.hash hdr.newBits params
  let (okDiff, cDiff) := permittedDifficultyTransitionWithSteps params (Int.ofNat hdr.height) hdr.oldBits hdr.newBits
  (okPow && okDiff, OpCost.seq cPow cDiff)

def validateHeaderFullWithSteps (params : ConsensusParams) (hdr : HeaderCheckInput) :
    (Bool × UInt32 × Nat) × OpCost :=
  let (okPd, cPd) := validateHeaderPowDiffWithSteps params hdr
  let prevNode : BlockNode := { height := Int.ofNat hdr.height - 1, time := hdr.lastTime, bits := hdr.oldBits }
  let (nextBits, cNext, _) := getNextWorkRequiredWithSteps [prevNode] hdr.blockTime params
  let (proof, cProof) := getBitsProofWithSteps hdr.newBits
  ((okPd, nextBits, proof), OpCost.seq (OpCost.seq cPd cNext) cProof)

def validateHeadersPowDiffBatchWithSteps (params : ConsensusParams) : List HeaderCheckInput → Bool × OpCost
  | [] => (true, { limbSteps := 0, divShifts := 0, stackBytes := 0, heapBytes := ARITH_HEAP_BYTES })
  | h :: rest =>
    let (okH, cH) := validateHeaderPowDiffWithSteps params h
    let (okR, cR) := validateHeadersPowDiffBatchWithSteps params rest
    (okH && okR, OpCost.seq cH cR)

def validateHeadersFullBatchWithSteps (params : ConsensusParams) : List HeaderCheckInput → Bool × OpCost
  | [] => (true, { limbSteps := 0, divShifts := 0, stackBytes := 0, heapBytes := ARITH_HEAP_BYTES })
  | h :: rest =>
    let ((okH, _, _), cH) := validateHeaderFullWithSteps params h
    let (okR, cR) := validateHeadersFullBatchWithSteps params rest
    (okH && okR, OpCost.seq cH cR)

def AscConsecutiveHeaders : List HeaderCheckInput → Nat → Prop
  | [], _ => True
  | h :: rest, cur => h.height = cur ∧ AscConsecutiveHeaders rest (cur + 1)

def DescConsecutiveNodes : List BlockNode → Nat → Prop
  | [], _ => True
  | b :: rest, cur => b.height = Int.ofNat cur ∧ (cur > 0 → DescConsecutiveNodes rest (cur - 1))

def countRetargets (startHeight n interval : Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 =>
    (if startHeight % interval == 0 then 1 else 0) +
      countRetargets (startHeight + 1) k interval

theorem arith_limb_geometry :
    ARITH_WIDTH * ARITH_LIMB_BITS = ARITH_BITS ∧
    ARITH_WIDTH * ARITH_LIMB_BYTES = ARITH_BYTES ∧
    ARITH_HEAP_BYTES = 0 := by
  decide

theorem bits256_le_256 (a : Nat) : bits256 a ≤ ARITH_BITS := by
  unfold bits256 ARITH_BITS
  dsimp only
  split
  · omega
  · rename_i hne
    have hnz : a % MOD256 ≠ 0 := by
      intro hz
      simp [hz] at hne
    have hlt : a % MOD256 < 2 ^ 256 := Nat.mod_lt a mod256_pos
    have hlog : Nat.log2 (a % MOD256) < 256 := (Nat.log2_lt hnz).mpr hlt
    omega

theorem bits256_eq_zero_iff (a : Nat) : bits256 a = 0 ↔ norm256 a = 0 := by
  unfold bits256 norm256
  dsimp only
  split
  · rename_i hz
    have h : a % MOD256 = 0 := beq_iff_eq.mp hz
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i hne
    have h : a % MOD256 ≠ 0 := by
      intro hz
      simp [hz] at hne
    exact ⟨fun hc => by omega, fun hz => absurd hz h⟩

theorem bits256_lt_implies_mod_lt (a b : Nat) (h : bits256 a < bits256 b) :
    a % MOD256 < b % MOD256 := by
  unfold bits256 at h
  dsimp only at h
  by_cases ha : a % MOD256 = 0
  · by_cases hb : b % MOD256 = 0
    · simp [ha, hb] at h
    · omega
  · by_cases hb : b % MOD256 = 0
    · simp [ha, hb] at h
    · have hba : (a % MOD256 == 0) = false := beq_false_of_ne ha
      have hbb : (b % MOD256 == 0) = false := beq_false_of_ne hb
      rw [hba, hbb] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have h1 : a % MOD256 < 2 ^ (Nat.log2 (a % MOD256) + 1) :=
        (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
      have h2 : 2 ^ (Nat.log2 (a % MOD256) + 1) ≤ 2 ^ (Nat.log2 (b % MOD256)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h3 : 2 ^ (Nat.log2 (b % MOD256)) ≤ b % MOD256 :=
        Nat.log2_self_le hb
      omega

theorem bits256BitScan_le (limb k : Nat) : bits256BitScan limb k ≤ k := by
  induction k with
  | zero => simp [bits256BitScan]
  | succ k ih =>
    unfold bits256BitScan
    split <;> omega

theorem bits256LimbScan_le (v n : Nat) : bits256LimbScan v n ≤ n + 31 := by
  induction n with
  | zero => simp [bits256LimbScan]
  | succ pos ih =>
    unfold bits256LimbScan
    dsimp only
    split
    · have hb := bits256BitScan_le ((v >>> (32 * pos)) % (2 ^ 32)) 31
      omega
    · omega

theorem mul256TriangularSteps_eq :
    mul256TriangularSteps ARITH_WIDTH = MUL256_MAC_STEPS ∧
    MUL256_STEPS = 52 ∧
    MUL256_STEPS ≤ ARITH_WIDTH * ARITH_WIDTH := by
  decide

theorem div256LoopSteps_eq (k : Nat) :
    div256LoopSteps k = ((k + 1) * DIV256_ITER_STEPS, k + 1) := by
  induction k with
  | zero => simp [div256LoopSteps]
  | succ k ih =>
    unfold div256LoopSteps
    rw [ih]
    dsimp only
    apply Prod.ext
    · simp only [Nat.add_mul, Nat.one_mul]
    · rfl

theorem add256WithSteps_spec (a b : Nat) :
    (add256WithSteps a b).1 = add256 a b ∧
    (add256WithSteps a b).2.limbSteps = ADD256_STEPS ∧
    (add256WithSteps a b).2.divShifts = 0 ∧
    (add256WithSteps a b).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (add256WithSteps a b).2.heapBytes = 0 := by
  unfold add256WithSteps ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem sub256WithSteps_spec (a b : Nat) :
    (sub256WithSteps a b).1 = sub256 a b ∧
    (sub256WithSteps a b).2.limbSteps = SUB256_STEPS ∧
    (sub256WithSteps a b).2.divShifts = 0 ∧
    (sub256WithSteps a b).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (sub256WithSteps a b).2.heapBytes = 0 := by
  unfold sub256WithSteps ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem not256WithSteps_spec (a : Nat) :
    (not256WithSteps a).1 = not256 a ∧
    (not256WithSteps a).2.limbSteps = NOT256_STEPS ∧
    (not256WithSteps a).2.divShifts = 0 ∧
    (not256WithSteps a).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (not256WithSteps a).2.heapBytes = 0 := by
  unfold not256WithSteps ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem mul32WithSteps_spec (a : Nat) (b32 : UInt32) :
    (mul32WithSteps a b32).1 = mul256 a b32.toNat ∧
    (mul32WithSteps a b32).2.limbSteps = MUL32_STEPS ∧
    (mul32WithSteps a b32).2.divShifts = 0 ∧
    (mul32WithSteps a b32).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (mul32WithSteps a b32).2.heapBytes = 0 := by
  unfold mul32WithSteps ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem mul256WithSteps_spec (a b : Nat) :
    (mul256WithSteps a b).1 = mul256 a b ∧
    (mul256WithSteps a b).2.limbSteps = MUL256_STEPS ∧
    (mul256WithSteps a b).2.limbSteps ≤ ARITH_WIDTH * ARITH_WIDTH ∧
    (mul256WithSteps a b).2.divShifts = 0 ∧
    (mul256WithSteps a b).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (mul256WithSteps a b).2.heapBytes = 0 := by
  have hm := mul256TriangularSteps_eq
  unfold mul256WithSteps MUL256_STEPS ARITH_OP_MAX_STACK_BYTES ARITH_HEAP_BYTES
  dsimp only
  rw [hm.1]
  refine ⟨rfl, rfl, ?_, rfl, Nat.le_refl _, rfl⟩
  unfold MUL256_MAC_STEPS ARITH_WIDTH
  decide

theorem shl256WithSteps_spec (a s : Nat) :
    (shl256WithSteps a s).1 = shl256 a s ∧
    (shl256WithSteps a s).2.limbSteps = SHL256_STEPS ∧
    (shl256WithSteps a s).2.divShifts = 0 ∧
    (shl256WithSteps a s).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (shl256WithSteps a s).2.heapBytes = 0 := by
  unfold shl256WithSteps ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem shr256WithSteps_spec (a s : Nat) :
    (shr256WithSteps a s).1 = shr256 a s ∧
    (shr256WithSteps a s).2.limbSteps = SHR256_STEPS ∧
    (shr256WithSteps a s).2.divShifts = 0 ∧
    (shr256WithSteps a s).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (shr256WithSteps a s).2.heapBytes = 0 := by
  unfold shr256WithSteps ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, rfl, rfl, by decide, rfl⟩

theorem bits256WithSteps_spec (a : Nat) :
    (bits256WithSteps a).1 = bits256 a ∧
    (bits256WithSteps a).2.limbSteps ≤ BITS256_MAX_STEPS ∧
    (bits256WithSteps a).2.divShifts = 0 ∧
    (bits256WithSteps a).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (bits256WithSteps a).2.heapBytes = 0 := by
  have hscan := bits256LimbScan_le (norm256 a) ARITH_WIDTH
  unfold bits256WithSteps BITS256_MAX_STEPS ARITH_LIMB_BITS ARITH_OP_MAX_STACK_BYTES
    ARITH_BYTES ARITH_HEAP_BYTES
  dsimp only
  exact ⟨rfl, by omega, rfl, by decide, rfl⟩

theorem div256WithSteps_spec (a b : Nat) :
    (div256WithSteps a b).1 = div256 a b ∧
    (div256WithSteps a b).2.divShifts ≤ DIV256_MAX_SHIFTS ∧
    (div256WithSteps a b).2.limbSteps ≤ DIV256_MAX_STEPS ∧
    DIV256_ITER_STEPS ≤ ARITH_WIDTH * ARITH_WIDTH ∧
    (div256WithSteps a b).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (div256WithSteps a b).2.heapBytes = 0 := by
  have hNum := bits256WithSteps_spec a
  have hDiv := bits256WithSteps_spec b
  have hNumLe := bits256_le_256 a
  have hIterLe : DIV256_ITER_STEPS ≤ ARITH_WIDTH * ARITH_WIDTH := by decide
  unfold div256WithSteps
  generalize hn : bits256WithSteps a = pNum at hNum ⊢
  generalize hd : bits256WithSteps b = pDiv at hDiv ⊢
  rcases pNum with ⟨numBits, cNum⟩
  rcases pDiv with ⟨divBits, cDiv⟩
  dsimp only at hNum hDiv ⊢
  have hNumLe' : numBits ≤ ARITH_BITS := by rw [hNum.1]; exact hNumLe
  split
  · rename_i hdiv0
    dsimp only
    have hdb0 : divBits = 0 := beq_iff_eq.mp hdiv0
    have hb0 : b % MOD256 = 0 := (bits256_eq_zero_iff b).mp (by rw [← hDiv.1, hdb0])
    have hdivEq : div256 a b = 0 := by
      unfold div256
      simp [hb0]
    refine ⟨hdivEq.symm, Nat.zero_le _, ?_, hIterLe, Nat.le_refl _, rfl⟩
    unfold DIV256_MAX_STEPS DIV256_SETUP_STEPS
    omega
  · rename_i hdivNz
    split
    · rename_i hgt
      dsimp only
      have hlt : bits256 a < bits256 b := by omega
      have hmodlt : a % MOD256 < b % MOD256 := bits256_lt_implies_mod_lt a b hlt
      have hdivEq : div256 a b = 0 := by
        unfold div256
        split
        · rfl
        · exact Nat.div_eq_of_lt hmodlt
      refine ⟨hdivEq.symm, Nat.zero_le _, ?_, hIterLe, Nat.le_refl _, rfl⟩
      unfold DIV256_MAX_STEPS DIV256_SETUP_STEPS
      omega
    · rename_i hnotgt
      dsimp only
      have hdbPos : 1 ≤ divBits := by
        have : divBits ≠ 0 := by
          intro hz
          simp [hz] at hdivNz
        omega
      have hshLe : numBits - divBits + 1 ≤ DIV256_MAX_SHIFTS := by
        unfold DIV256_MAX_SHIFTS at *
        omega
      rw [div256LoopSteps_eq (numBits - divBits)]
      dsimp only
      refine ⟨rfl, hshLe, ?_, hIterLe, Nat.le_refl _, rfl⟩
      have hmulLe : (numBits - divBits + 1) * DIV256_ITER_STEPS ≤ DIV256_MAX_SHIFTS * DIV256_ITER_STEPS :=
        Nat.mul_le_mul_right DIV256_ITER_STEPS hshLe
      unfold DIV256_MAX_STEPS DIV256_SETUP_STEPS
      omega

theorem setCompactWithSteps_spec (nCompact : UInt32) :
    (setCompactWithSteps nCompact).1 = setCompact nCompact ∧
    (setCompactWithSteps nCompact).2.limbSteps ≤ SETCOMPACT_MAX_STEPS ∧
    (setCompactWithSteps nCompact).2.divShifts = 0 ∧
    (setCompactWithSteps nCompact).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (setCompactWithSteps nCompact).2.heapBytes = 0 := by
  unfold setCompactWithSteps setCompact
  dsimp only
  split
  · dsimp only
    unfold SETCOMPACT_MAX_STEPS SHL256_STEPS ARITH_OP_MAX_STACK_BYTES ARITH_WIDTH ARITH_BYTES ARITH_HEAP_BYTES
    exact ⟨rfl, by decide, rfl, by decide, rfl⟩
  · dsimp only
    unfold shl256WithSteps SETCOMPACT_MAX_STEPS SHL256_STEPS ARITH_OP_MAX_STACK_BYTES ARITH_WIDTH ARITH_BYTES ARITH_HEAP_BYTES
    dsimp only
    exact ⟨rfl, by decide, rfl, by decide, rfl⟩

theorem getCompactWithSteps_spec (a : Nat) (fNegative : Bool) :
    (getCompactWithSteps a fNegative).1 = getCompact a fNegative ∧
    (getCompactWithSteps a fNegative).2.limbSteps ≤ GETCOMPACT_MAX_STEPS ∧
    (getCompactWithSteps a fNegative).2.divShifts = 0 ∧
    (getCompactWithSteps a fNegative).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (getCompactWithSteps a fNegative).2.heapBytes = 0 := by
  have hb := bits256WithSteps_spec (a % MOD256)
  unfold getCompactWithSteps getCompact
  dsimp only
  generalize hbw : bits256WithSteps (a % MOD256) = pb at hb ⊢
  rcases pb with ⟨b, cBits⟩
  dsimp only at hb ⊢
  rw [hb.1]
  split
  · dsimp only
    unfold GETCOMPACT_MAX_STEPS SHR256_STEPS ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
    exact ⟨rfl, by omega, rfl, by decide, rfl⟩
  · dsimp only
    unfold shr256WithSteps GETCOMPACT_MAX_STEPS SHR256_STEPS ARITH_OP_MAX_STACK_BYTES ARITH_BYTES ARITH_HEAP_BYTES
    dsimp only
    exact ⟨rfl, by omega, rfl, by decide, rfl⟩

theorem deriveTargetWithSteps_spec (nBits : UInt32) (powLimit : Nat) :
    (deriveTargetWithSteps nBits powLimit).1 = deriveTarget nBits powLimit ∧
    (deriveTargetWithSteps nBits powLimit).2.limbSteps ≤ DERIVE_TARGET_MAX_STEPS ∧
    (deriveTargetWithSteps nBits powLimit).2.divShifts = 0 ∧
    (deriveTargetWithSteps nBits powLimit).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (deriveTargetWithSteps nBits powLimit).2.heapBytes = 0 := by
  have hs := setCompactWithSteps_spec nBits
  unfold deriveTargetWithSteps deriveTarget
  generalize hsc : setCompactWithSteps nBits = pSet at hs ⊢
  rcases pSet with ⟨r, cSet⟩
  dsimp only at hs ⊢
  rw [hs.1]
  split
  · dsimp only [OpCost.seq, DERIVE_TARGET_MAX_STEPS, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES, ARITH_HEAP_BYTES] at hs ⊢
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩
  · dsimp only [OpCost.seq, DERIVE_TARGET_MAX_STEPS, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES, ARITH_HEAP_BYTES] at hs ⊢
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem checkProofOfWorkWithSteps_spec (hash : Nat) (nBits : UInt32) (params : ConsensusParams) :
    (checkProofOfWorkWithSteps hash nBits params).1 = checkProofOfWorkImpl hash nBits params ∧
    (checkProofOfWorkWithSteps hash nBits params).2.limbSteps ≤ CHECK_POW_MAX_STEPS ∧
    (checkProofOfWorkWithSteps hash nBits params).2.divShifts = 0 ∧
    (checkProofOfWorkWithSteps hash nBits params).2.stackBytes ≤ CHECK_POW_STACK_BYTES ∧
    (checkProofOfWorkWithSteps hash nBits params).2.heapBytes = 0 := by
  have hd := deriveTargetWithSteps_spec nBits params.powLimit
  unfold checkProofOfWorkWithSteps checkProofOfWorkImpl
  generalize hdt : deriveTargetWithSteps nBits params.powLimit = pDt at hd ⊢
  rcases pDt with ⟨dt, cDt⟩
  dsimp only at hd ⊢
  rw [hd.1]
  cases deriveTarget nBits params.powLimit with
  | none =>
    dsimp only [CHECK_POW_MAX_STEPS, CHECK_POW_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES] at hd ⊢
    exact ⟨rfl, by omega, hd.2.2.1, by omega, hd.2.2.2.2⟩
  | some bnTarget =>
    dsimp only [OpCost.seq, CHECK_POW_MAX_STEPS, CHECK_POW_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES, ARITH_HEAP_BYTES] at hd ⊢
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem retargetTargetWithSteps_spec (baseBits : UInt32) (timespan targetTimespan : Int) (powLimit : Nat) :
    (retargetTargetWithSteps baseBits timespan targetTimespan powLimit).1 =
      retargetTarget baseBits timespan targetTimespan powLimit ∧
    (retargetTargetWithSteps baseBits timespan targetTimespan powLimit).2.limbSteps ≤ RETARGET_TARGET_MAX_STEPS ∧
    (retargetTargetWithSteps baseBits timespan targetTimespan powLimit).2.divShifts ≤ DIV256_MAX_SHIFTS ∧
    (retargetTargetWithSteps baseBits timespan targetTimespan powLimit).2.stackBytes ≤ ARITH_OP_MAX_STACK_BYTES ∧
    (retargetTargetWithSteps baseBits timespan targetTimespan powLimit).2.heapBytes = 0 := by
  have hs := setCompactWithSteps_spec baseBits
  unfold retargetTargetWithSteps retargetTarget
  generalize hsc : setCompactWithSteps baseBits = pSet at hs ⊢
  rcases pSet with ⟨r0, cSet⟩
  dsimp only at hs ⊢
  rw [hs.1]
  have hm := mul32WithSteps_spec (setCompact baseBits).val (UInt32.ofNat timespan.toNat)
  generalize hms : mul32WithSteps (setCompact baseBits).val (UInt32.ofNat timespan.toNat) = pMul at hm ⊢
  rcases pMul with ⟨bn1, cMul⟩
  dsimp only at hm ⊢
  rw [hm.1]
  have hd := div256WithSteps_spec (mul256 (setCompact baseBits).val (UInt32.ofNat timespan.toNat).toNat)
    (UInt64.ofInt targetTimespan).toNat
  generalize hds : div256WithSteps (mul256 (setCompact baseBits).val (UInt32.ofNat timespan.toNat).toNat)
    (UInt64.ofInt targetTimespan).toNat = pDiv at hd ⊢
  rcases pDiv with ⟨bn2, cDiv⟩
  dsimp only at hd ⊢
  rw [hd.1]
  dsimp only [OpCost.seq]
  unfold RETARGET_TARGET_MAX_STEPS ARITH_HEAP_BYTES
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem calculateNextWorkRequiredWithSteps_spec (lastBits firstBits : UInt32) (lastTime firstBlockTime : Int)
    (params : ConsensusParams) :
    (calculateNextWorkRequiredWithSteps lastBits firstBits lastTime firstBlockTime params).1 =
      calculateNextWorkRequired lastBits firstBits lastTime firstBlockTime params ∧
    (calculateNextWorkRequiredWithSteps lastBits firstBits lastTime firstBlockTime params).2.limbSteps ≤
      CALC_NEXT_WORK_MAX_STEPS ∧
    (calculateNextWorkRequiredWithSteps lastBits firstBits lastTime firstBlockTime params).2.divShifts ≤
      DIV256_MAX_SHIFTS ∧
    (calculateNextWorkRequiredWithSteps lastBits firstBits lastTime firstBlockTime params).2.stackBytes ≤
      CALC_NEXT_WORK_STACK_BYTES ∧
    (calculateNextWorkRequiredWithSteps lastBits firstBits lastTime firstBlockTime params).2.heapBytes = 0 := by
  unfold calculateNextWorkRequiredWithSteps calculateNextWorkRequired
  split
  · dsimp only
    unfold CALC_NEXT_WORK_MAX_STEPS DIV256_MAX_SHIFTS CALC_NEXT_WORK_STACK_BYTES ARITH_HEAP_BYTES
    exact ⟨rfl, by omega, by omega, by omega, rfl⟩
  · dsimp only
    let ts := clampTimespan (lastTime - firstBlockTime) params.nPowTargetTimespan
    let baseBits := if params.enforceBIP94 then firstBits else lastBits
    have hr := retargetTargetWithSteps_spec baseBits ts params.nPowTargetTimespan params.powLimit
    generalize hrs : retargetTargetWithSteps baseBits ts params.nPowTargetTimespan params.powLimit = pRet at hr ⊢
    rcases pRet with ⟨bnNew, cRet⟩
    dsimp only at hr ⊢
    rw [hr.1]
    have hg := getCompactWithSteps_spec (retargetTarget baseBits ts params.nPowTargetTimespan params.powLimit) false
    generalize hgs : getCompactWithSteps (retargetTarget baseBits ts params.nPowTargetTimespan params.powLimit) false = pGet at hg ⊢
    rcases pGet with ⟨cmp, cGet⟩
    dsimp only at hg ⊢
    rw [hg.1]
    dsimp only [OpCost.withFrame, OpCost.seq, CALC_NEXT_WORK_MAX_STEPS, CALC_NEXT_WORK_STACK_BYTES,
      ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hr hg ⊢
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem mainnet_retarget_params_spec (powLimit : Nat) (actual : Int) :
    difficultyAdjustmentInterval (mainnetConsensusParams powLimit) =
      Int.ofNat MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ∧
    Int.tdiv (mainnetConsensusParams powLimit).nPowTargetTimespan (Int.ofNat DIFFICULTY_CLAMP_FACTOR) ≤
      clampTimespan actual (mainnetConsensusParams powLimit).nPowTargetTimespan ∧
    clampTimespan actual (mainnetConsensusParams powLimit).nPowTargetTimespan ≤
      (mainnetConsensusParams powLimit).nPowTargetTimespan * Int.ofNat DIFFICULTY_CLAMP_FACTOR ∧
    302400 ≤ clampTimespan actual (mainnetConsensusParams powLimit).nPowTargetTimespan ∧
    clampTimespan actual (mainnetConsensusParams powLimit).nPowTargetTimespan ≤ 4838400 ∧
    (mainnetConsensusParams powLimit).nPowTargetTimespan = 1209600 ∧
    (mainnetConsensusParams powLimit).nPowTargetSpacing = 600 ∧
    DIFFICULTY_CLAMP_FACTOR = 4 := by
  have hlo := clampTimespan_ge_lo actual (Int.ofNat MAINNET_POW_TARGET_TIMESPAN) (by decide)
  have hhi := clampTimespan_le_hi actual (Int.ofNat MAINNET_POW_TARGET_TIMESPAN) (by decide)
  have hdiv : Int.tdiv (Int.ofNat MAINNET_POW_TARGET_TIMESPAN) 4 = 302400 := by decide
  have hmul : Int.ofNat MAINNET_POW_TARGET_TIMESPAN * 4 = 4838400 := by decide
  have hint : Int.tdiv (Int.ofNat MAINNET_POW_TARGET_TIMESPAN) (Int.ofNat MAINNET_POW_TARGET_SPACING) =
      Int.ofNat MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL := by decide
  dsimp only [difficultyAdjustmentInterval, mainnetConsensusParams]
  refine ⟨hint, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · exact hlo
  · exact hhi
  · rw [hdiv] at hlo
    exact hlo
  · rw [hmul] at hhi
    exact hhi

theorem walkNonMinDiffWithSteps_spec (chain : List BlockNode) (interval : Int) (powLimitBits : UInt32) :
    (walkNonMinDiffWithSteps chain interval powLimitBits).1 =
      walkNonMinDiff chain interval powLimitBits ∧
    (walkNonMinDiffWithSteps chain interval powLimitBits).2 ≤ chain.length := by
  induction chain with
  | nil => simp [walkNonMinDiffWithSteps, walkNonMinDiff]
  | cons b rest ih =>
    cases rest with
    | nil => simp [walkNonMinDiffWithSteps, walkNonMinDiff]
    | cons b2 rest2 =>
      unfold walkNonMinDiffWithSteps walkNonMinDiff
      dsimp only
      split
      · generalize hw : walkNonMinDiffWithSteps (b2 :: rest2) interval powLimitBits = pw at ih ⊢
        rcases pw with ⟨res, st⟩
        dsimp only at ih ⊢
        exact ⟨ih.1, by simp [List.length_cons] at ih ⊢; omega⟩
      · exact ⟨rfl, by simp [List.length_cons]⟩

theorem walkNonMinDiffWithSteps_bounded_by_interval (chain : List BlockNode) (h interval : Nat)
    (powLimitBits : UInt32) (hint : 0 < interval) (hdesc : DescConsecutiveNodes chain h) :
    (walkNonMinDiffWithSteps chain (Int.ofNat interval) powLimitBits).2 ≤ (h % interval) + 1 ∧
    (walkNonMinDiffWithSteps chain (Int.ofNat interval) powLimitBits).2 ≤ interval := by
  induction chain generalizing h with
  | nil =>
    simp only [walkNonMinDiffWithSteps]
    omega
  | cons b rest ih =>
    cases rest with
    | nil =>
      simp only [walkNonMinDiffWithSteps]
      omega
    | cons b2 rest2 =>
      rcases hdesc with ⟨hb, hrest⟩
      unfold walkNonMinDiffWithSteps
      dsimp only
      rw [hb]
      have htmod : Int.tmod (Int.ofNat h) (Int.ofNat interval) = Int.ofNat (h % interval) :=
        (Int.ofNat_tmod h interval).symm
      rw [htmod]
      by_cases hmod0 : h % interval = 0
      · have hcond : ((Int.ofNat (h % interval) != 0) && (b.bits == powLimitBits)) = false := by
          simp [hmod0]
        rw [hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hpos : 0 < h := by
          cases h with
          | zero => simp at hmod0
          | succ _ => omega
        have hprevMod : (h - 1) % interval + 1 = h % interval := by
          have h1 : h = (h / interval) * interval + h % interval := (Nat.div_add_mod' h interval).symm
          have h2 : h - 1 = (h / interval) * interval + (h % interval - 1) := by omega
          have h3 : h % interval - 1 < interval := by
            have := Nat.mod_lt h hint
            omega
          have h4 : (h - 1) % interval = h % interval - 1 := by
            rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h3]
          omega
        split
        · have ih' := ih (h - 1) (hrest hpos)
          generalize hw : walkNonMinDiffWithSteps (b2 :: rest2) (Int.ofNat interval) powLimitBits = pw at ih' ⊢
          rcases pw with ⟨res, st⟩
          dsimp only at ih' ⊢
          have hltMod : h % interval < interval := Nat.mod_lt h hint
          omega
        · omega

theorem getNextWorkRequiredWithSteps_spec (chainDesc : List BlockNode) (blockTime : Int)
    (params : ConsensusParams) :
    (getNextWorkRequiredWithSteps chainDesc blockTime params).1 =
      getNextWorkRequired chainDesc blockTime params ∧
    (getNextWorkRequiredWithSteps chainDesc blockTime params).2.1.limbSteps ≤ GET_NEXT_WORK_RETARGET_STEPS ∧
    (getNextWorkRequiredWithSteps chainDesc blockTime params).2.1.divShifts ≤ DIV256_MAX_SHIFTS ∧
    (getNextWorkRequiredWithSteps chainDesc blockTime params).2.1.stackBytes ≤ CALC_NEXT_WORK_STACK_BYTES ∧
    (getNextWorkRequiredWithSteps chainDesc blockTime params).2.1.heapBytes = 0 ∧
    (getNextWorkRequiredWithSteps chainDesc blockTime params).2.2 ≤ chainDesc.length ∧
    (params.fPowAllowMinDifficultyBlocks = false →
      (getNextWorkRequiredWithSteps chainDesc blockTime params).2.2 = 0) := by
  have hg := getCompactWithSteps_spec params.powLimit false
  unfold getNextWorkRequiredWithSteps getNextWorkRequired
  generalize hgs : getCompactWithSteps params.powLimit false = pGet at hg ⊢
  rcases pGet with ⟨powLimBits, cPowLim⟩
  dsimp only at hg ⊢
  rw [hg.1]
  cases chainDesc with
  | nil =>
    dsimp only [GET_NEXT_WORK_RETARGET_STEPS, CALC_NEXT_WORK_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hg ⊢
    exact ⟨rfl, by omega, by omega, by omega, hg.2.2.2.2, Nat.le_refl 0, fun _ => rfl⟩
  | cons last rest =>
    dsimp only
    split
    · split
      · rename_i hmin
        split
        · dsimp only [GET_NEXT_WORK_RETARGET_STEPS, CALC_NEXT_WORK_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hg ⊢
          exact ⟨rfl, by omega, by omega, by omega, hg.2.2.2.2, Nat.zero_le _, fun hf => by simp [hf] at hmin⟩
        · have hw := walkNonMinDiffWithSteps_spec (last :: rest) (difficultyAdjustmentInterval params)
            (getCompact params.powLimit false)
          generalize hws : walkNonMinDiffWithSteps (last :: rest) (difficultyAdjustmentInterval params)
            (getCompact params.powLimit false) = pw at hw ⊢
          rcases pw with ⟨bits, wSteps⟩
          dsimp only [GET_NEXT_WORK_RETARGET_STEPS, CALC_NEXT_WORK_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hg hw ⊢
          exact ⟨hw.1, by omega, by omega, by omega, hg.2.2.2.2, hw.2, fun hf => by simp [hf] at hmin⟩
      · dsimp only [GET_NEXT_WORK_RETARGET_STEPS, CALC_NEXT_WORK_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hg ⊢
        exact ⟨rfl, by omega, by omega, by omega, hg.2.2.2.2, Nat.zero_le _, fun _ => rfl⟩
    · let idx := (difficultyAdjustmentInterval params - 1).toNat
      let first := (last :: rest).getD idx last
      have hc := calculateNextWorkRequiredWithSteps_spec last.bits first.bits last.time first.time params
      generalize hcs : calculateNextWorkRequiredWithSteps last.bits first.bits last.time first.time params = pCalc at hc ⊢
      rcases pCalc with ⟨bits, cCalc⟩
      dsimp only [OpCost.seq, GET_NEXT_WORK_RETARGET_STEPS, CALC_NEXT_WORK_STACK_BYTES, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hg hc ⊢
      exact ⟨hc.1, by omega, by omega, by omega, by omega, Nat.zero_le _, fun _ => rfl⟩

theorem getNextWorkRequiredWithSteps_mainnet_nonRetarget (last : BlockNode) (rest : List BlockNode)
    (blockTime : Int) (params : ConsensusParams)
    (hmin : params.fPowAllowMinDifficultyBlocks = false)
    (hmod : Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) ≠ 0) :
    (getNextWorkRequiredWithSteps (last :: rest) blockTime params).2.1.limbSteps ≤
      GET_NEXT_WORK_NON_RETARGET_STEPS ∧
    (getNextWorkRequiredWithSteps (last :: rest) blockTime params).2.1.divShifts = 0 ∧
    (getNextWorkRequiredWithSteps (last :: rest) blockTime params).2.2 = 0 := by
  have hg := getCompactWithSteps_spec params.powLimit false
  unfold getNextWorkRequiredWithSteps
  generalize hgs : getCompactWithSteps params.powLimit false = pGet at hg ⊢
  rcases pGet with ⟨powLimBits, cPowLim⟩
  dsimp only at hg ⊢
  have hne : (Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) != 0) = true :=
    bne_iff_ne.mpr hmod
  simp only [hne, ↓reduceIte, hmin, Bool.false_eq_true]
  unfold GET_NEXT_WORK_NON_RETARGET_STEPS
  exact ⟨by omega, hg.2.2.1, trivial⟩

theorem retargetCompactBoundWithSteps_spec (oldNbits : UInt32) (timespan targetTimespan : Int) (powLimit : Nat) :
    (retargetCompactBoundWithSteps oldNbits timespan targetTimespan powLimit).1 =
      (setCompact (getCompact (retargetTarget oldNbits timespan targetTimespan powLimit) false)).val ∧
    (retargetCompactBoundWithSteps oldNbits timespan targetTimespan powLimit).2.limbSteps ≤
      RETARGET_TARGET_MAX_STEPS + GETCOMPACT_MAX_STEPS + SETCOMPACT_MAX_STEPS + CMP256_STEPS ∧
    (retargetCompactBoundWithSteps oldNbits timespan targetTimespan powLimit).2.divShifts ≤
      DIV256_MAX_SHIFTS ∧
    (retargetCompactBoundWithSteps oldNbits timespan targetTimespan powLimit).2.stackBytes ≤
      ARITH_OP_MAX_STACK_BYTES ∧
    (retargetCompactBoundWithSteps oldNbits timespan targetTimespan powLimit).2.heapBytes = 0 := by
  have hRet := retargetTargetWithSteps_spec oldNbits timespan targetTimespan powLimit
  unfold retargetCompactBoundWithSteps
  generalize hRetS : retargetTargetWithSteps oldNbits timespan targetTimespan powLimit = pRet at hRet ⊢
  rcases pRet with ⟨t, cRet⟩
  dsimp only at hRet ⊢
  rw [hRet.1]
  have hGet := getCompactWithSteps_spec (retargetTarget oldNbits timespan targetTimespan powLimit) false
  generalize hGetS : getCompactWithSteps (retargetTarget oldNbits timespan targetTimespan powLimit) false = pGet at hGet ⊢
  rcases pGet with ⟨c, cGet⟩
  dsimp only at hGet ⊢
  rw [hGet.1]
  have hSet := setCompactWithSteps_spec (getCompact (retargetTarget oldNbits timespan targetTimespan powLimit) false)
  generalize hSetS : setCompactWithSteps (getCompact (retargetTarget oldNbits timespan targetTimespan powLimit) false) = pSet at hSet ⊢
  rcases pSet with ⟨r, cSet⟩
  dsimp only [OpCost.seq, ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES, ARITH_HEAP_BYTES] at hRet hGet hSet ⊢
  rw [hSet.1]
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem permittedDifficultyTransitionWithSteps_spec (params : ConsensusParams) (height : Int)
    (oldNbits newNbits : UInt32) :
    (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).1 =
      permittedDifficultyTransition params height oldNbits newNbits ∧
    (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.limbSteps ≤
      PERMITTED_DIFF_RETARGET_STEPS ∧
    (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.divShifts ≤
      2 * DIV256_MAX_SHIFTS ∧
    (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES ∧
    (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.heapBytes = 0 ∧
    (Int.tmod height (difficultyAdjustmentInterval params) ≠ 0 →
      (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.limbSteps ≤
        PERMITTED_DIFF_NON_RETARGET_STEPS ∧
      (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.divShifts = 0) := by
  unfold permittedDifficultyTransitionWithSteps permittedDifficultyTransition
  split
  · dsimp only [PERMITTED_DIFF_RETARGET_STEPS, PERMITTED_DIFF_NON_RETARGET_STEPS,
      PERMITTED_DIFF_STACK_BYTES, ARITH_HEAP_BYTES]
    exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => ⟨by omega, rfl⟩⟩
  · dsimp only
    split
    · rename_i hmod0
      have hmodEq : Int.tmod height (difficultyAdjustmentInterval params) = 0 := beq_iff_eq.mp hmod0
      have hObs := setCompactWithSteps_spec newNbits
      generalize hObsS : setCompactWithSteps newNbits = pObs at hObs ⊢
      rcases pObs with ⟨obsRes, cObs⟩
      dsimp only at hObs ⊢
      rw [hObs.1]
      have hHi := retargetCompactBoundWithSteps_spec oldNbits (params.nPowTargetTimespan * 4) params.nPowTargetTimespan params.powLimit
      generalize hHiS : retargetCompactBoundWithSteps oldNbits (params.nPowTargetTimespan * 4) params.nPowTargetTimespan params.powLimit = pHi at hHi ⊢
      rcases pHi with ⟨maxNewTarget, cHiBound⟩
      dsimp only at hHi ⊢
      rw [hHi.1]
      split
      · dsimp only [OpCost.withFrame, OpCost.seq, PERMITTED_DIFF_RETARGET_STEPS, PERMITTED_DIFF_STACK_BYTES,
          ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hObs hHi ⊢
        exact ⟨rfl, by omega, by omega, by omega, by omega, fun hne => absurd hmodEq hne⟩
      · have hLo := retargetCompactBoundWithSteps_spec oldNbits (Int.tdiv params.nPowTargetTimespan 4) params.nPowTargetTimespan params.powLimit
        generalize hLoS : retargetCompactBoundWithSteps oldNbits (Int.tdiv params.nPowTargetTimespan 4) params.nPowTargetTimespan params.powLimit = pLo at hLo ⊢
        rcases pLo with ⟨minNewTarget, cLoBound⟩
        dsimp only at hLo ⊢
        rw [hLo.1]
        split
        · dsimp only [OpCost.withFrame, OpCost.seq, PERMITTED_DIFF_RETARGET_STEPS, PERMITTED_DIFF_STACK_BYTES,
            ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hObs hHi hLo ⊢
          exact ⟨rfl, by omega, by omega, by omega, by omega, fun hne => absurd hmodEq hne⟩
        · dsimp only [OpCost.withFrame, OpCost.seq, PERMITTED_DIFF_RETARGET_STEPS, PERMITTED_DIFF_STACK_BYTES,
            ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hObs hHi hLo ⊢
          exact ⟨rfl, by omega, by omega, by omega, by omega, fun hne => absurd hmodEq hne⟩
    · split
      · dsimp only [PERMITTED_DIFF_RETARGET_STEPS, PERMITTED_DIFF_NON_RETARGET_STEPS,
          PERMITTED_DIFF_STACK_BYTES, ARITH_HEAP_BYTES]
        exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => ⟨by omega, rfl⟩⟩
      · dsimp only [PERMITTED_DIFF_RETARGET_STEPS, PERMITTED_DIFF_NON_RETARGET_STEPS,
          PERMITTED_DIFF_STACK_BYTES, ARITH_HEAP_BYTES]
        exact ⟨rfl, by omega, by omega, by omega, rfl, fun _ => ⟨by omega, rfl⟩⟩

theorem blockProofTargetWithSteps_spec (bnTarget : Nat) :
    (blockProofTargetWithSteps bnTarget).1 = blockProofTarget bnTarget ∧
    (blockProofTargetWithSteps bnTarget).2.limbSteps ≤ BLOCK_PROOF_TARGET_MAX_STEPS ∧
    (blockProofTargetWithSteps bnTarget).2.divShifts ≤ DIV256_MAX_SHIFTS ∧
    (blockProofTargetWithSteps bnTarget).2.stackBytes ≤ GET_BLOCK_PROOF_STACK_BYTES ∧
    (blockProofTargetWithSteps bnTarget).2.heapBytes = 0 := by
  have hNot := not256WithSteps_spec bnTarget
  have hAdd1 := add256WithSteps_spec bnTarget 1
  unfold blockProofTargetWithSteps blockProofTarget
  generalize hNotS : not256WithSteps bnTarget = pNot at hNot ⊢
  generalize hAdd1S : add256WithSteps bnTarget 1 = pAdd1 at hAdd1 ⊢
  rcases pNot with ⟨nt, cNot⟩
  rcases pAdd1 with ⟨t1, cAdd1⟩
  dsimp only at hNot hAdd1 ⊢
  rw [hNot.1, hAdd1.1]
  have hDiv := div256WithSteps_spec (not256 bnTarget) (add256 bnTarget 1)
  generalize hDivS : div256WithSteps (not256 bnTarget) (add256 bnTarget 1) = pDiv at hDiv ⊢
  rcases pDiv with ⟨q, cDiv⟩
  dsimp only at hDiv ⊢
  rw [hDiv.1]
  have hAdd2 := add256WithSteps_spec (div256 (not256 bnTarget) (add256 bnTarget 1)) 1
  generalize hAdd2S : add256WithSteps (div256 (not256 bnTarget) (add256 bnTarget 1)) 1 = pAdd2 at hAdd2 ⊢
  rcases pAdd2 with ⟨res, cAdd2⟩
  dsimp only [OpCost.withFrame, OpCost.seq, BLOCK_PROOF_TARGET_MAX_STEPS, GET_BLOCK_PROOF_STACK_BYTES,
    ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES] at hNot hAdd1 hDiv hAdd2 ⊢
  rw [hAdd2.1]
  exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem getBitsProofWithSteps_spec (bits : UInt32) :
    (getBitsProofWithSteps bits).1 = getBitsProof bits ∧
    (getBitsProofWithSteps bits).2.limbSteps ≤ GET_BLOCK_PROOF_MAX_STEPS ∧
    (getBitsProofWithSteps bits).2.divShifts ≤ DIV256_MAX_SHIFTS ∧
    (getBitsProofWithSteps bits).2.stackBytes ≤ GET_BLOCK_PROOF_STACK_BYTES ∧
    (getBitsProofWithSteps bits).2.heapBytes = 0 := by
  have hSet := setCompactWithSteps_spec bits
  unfold getBitsProofWithSteps getBitsProof
  generalize hSetS : setCompactWithSteps bits = pSet at hSet ⊢
  rcases pSet with ⟨r, cSet⟩
  dsimp only at hSet ⊢
  rw [hSet.1]
  split
  · dsimp only [OpCost.seq, GET_BLOCK_PROOF_MAX_STEPS, GET_BLOCK_PROOF_STACK_BYTES,
      ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES, ARITH_HEAP_BYTES] at hSet ⊢
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩
  · have hPrf := blockProofTargetWithSteps_spec (setCompact bits).val
    generalize hPrfS : blockProofTargetWithSteps (setCompact bits).val = pPrf at hPrf ⊢
    rcases pPrf with ⟨prf, cPrf⟩
    dsimp only [OpCost.seq, GET_BLOCK_PROOF_MAX_STEPS, GET_BLOCK_PROOF_STACK_BYTES,
      ARITH_OP_MAX_STACK_BYTES, ARITH_BYTES, ARITH_HEAP_BYTES] at hSet hPrf ⊢
    rw [hPrf.1]
    exact ⟨rfl, by omega, by omega, by omega, by omega⟩

theorem mainnet_single_header_pow_diff_bound (powLimit : Nat) (hdr : HeaderCheckInput) :
    (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
      SINGLE_HEADER_POW_DIFF_RETARGET_STEPS ∧
    (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.divShifts ≤
      2 * DIV256_MAX_SHIFTS ∧
    (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES ∧
    (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.heapBytes = 0 ∧
    (hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≠ 0 →
      (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
        SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS ∧
      (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.divShifts = 0) := by
  let p := mainnetConsensusParams powLimit
  have hPow := checkProofOfWorkWithSteps_spec hdr.hash hdr.newBits p
  have hDiff := permittedDifficultyTransitionWithSteps_spec p (Int.ofNat hdr.height) hdr.oldBits hdr.newBits
  have hInt := (mainnet_retarget_params_spec powLimit 0).1
  unfold validateHeaderPowDiffWithSteps
  generalize hPowS : checkProofOfWorkWithSteps hdr.hash hdr.newBits (mainnetConsensusParams powLimit) = pPow at hPow ⊢
  generalize hDiffS : permittedDifficultyTransitionWithSteps (mainnetConsensusParams powLimit) (Int.ofNat hdr.height) hdr.oldBits hdr.newBits = pDiff at hDiff ⊢
  rcases pPow with ⟨okPow, cPow⟩
  rcases pDiff with ⟨okDiff, cDiff⟩
  dsimp only [OpCost.seq] at hPow hDiff ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold SINGLE_HEADER_POW_DIFF_RETARGET_STEPS
    omega
  · omega
  · dsimp only [CHECK_POW_STACK_BYTES, PERMITTED_DIFF_STACK_BYTES, ARITH_BYTES] at hPow hDiff ⊢
    omega
  · omega
  · intro hne
    have htmod : Int.tmod (Int.ofNat hdr.height) (Int.ofNat MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) =
        Int.ofNat (hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) :=
      (Int.ofNat_tmod hdr.height MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL).symm
    have htmodNe : Int.tmod (Int.ofNat hdr.height) (difficultyAdjustmentInterval p) ≠ 0 := by
      rw [hInt, htmod]
      intro h0
      exact hne (Int.ofNat.inj h0)
    have hnr := hDiff.2.2.2.2.2 htmodNe
    unfold SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS
    exact ⟨by omega, by omega⟩

theorem mainnet_single_header_full_bound (powLimit : Nat) (hdr : HeaderCheckInput) :
    (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
      SINGLE_HEADER_FULL_RETARGET_STEPS ∧
    (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.divShifts ≤
      4 * DIV256_MAX_SHIFTS ∧
    (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES ∧
    (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.heapBytes = 0 ∧
    (hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≠ 0 →
      (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
        SINGLE_HEADER_FULL_NON_RETARGET_STEPS ∧
      (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.divShifts ≤
        DIV256_MAX_SHIFTS) := by
  let p := mainnetConsensusParams powLimit
  let prevNode : BlockNode := { height := Int.ofNat hdr.height - 1, time := hdr.lastTime, bits := hdr.oldBits }
  have hPd := mainnet_single_header_pow_diff_bound powLimit hdr
  have hNext := getNextWorkRequiredWithSteps_spec [prevNode] hdr.blockTime p
  have hPrf := getBitsProofWithSteps_spec hdr.newBits
  have hInt := (mainnet_retarget_params_spec powLimit 0).1
  have hNextNrFn : hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≠ 0 →
      (getNextWorkRequiredWithSteps [prevNode] hdr.blockTime p).2.1.limbSteps ≤
        GET_NEXT_WORK_NON_RETARGET_STEPS ∧
      (getNextWorkRequiredWithSteps [prevNode] hdr.blockTime p).2.1.divShifts = 0 := by
    intro hne
    have hmin : p.fPowAllowMinDifficultyBlocks = false := rfl
    have htmod : Int.tmod (Int.ofNat hdr.height) (Int.ofNat MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) =
        Int.ofNat (hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) :=
      (Int.ofNat_tmod hdr.height MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL).symm
    have htmodNe : Int.tmod (prevNode.height + 1) (difficultyAdjustmentInterval p) ≠ 0 := by
      have hh : prevNode.height + 1 = Int.ofNat hdr.height := by
        dsimp only [prevNode]
        omega
      rw [hh, hInt, htmod]
      intro h0
      exact hne (Int.ofNat.inj h0)
    have hr := getNextWorkRequiredWithSteps_mainnet_nonRetarget prevNode [] hdr.blockTime p hmin htmodNe
    exact ⟨hr.1, hr.2.1⟩
  unfold validateHeaderFullWithSteps
  dsimp only
  dsimp only [prevNode] at hNext hNextNrFn
  generalize hPdS : validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr = pPd at hPd ⊢
  generalize hNextS : getNextWorkRequiredWithSteps [{ height := Int.ofNat hdr.height - 1, time := hdr.lastTime, bits := hdr.oldBits }] hdr.blockTime (mainnetConsensusParams powLimit) = pNext at hNext hNextNrFn ⊢
  generalize hPrfS : getBitsProofWithSteps hdr.newBits = pPrf at hPrf ⊢
  rcases pPd with ⟨okPd, cPd⟩
  rcases pNext with ⟨nextBits, cNext, wNext⟩
  rcases pPrf with ⟨prf, cPrf⟩
  dsimp only [OpCost.seq] at hPd hNext hNextNrFn hPrf ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [SINGLE_HEADER_FULL_RETARGET_STEPS, SINGLE_HEADER_POW_DIFF_RETARGET_STEPS] at hPd ⊢
    omega
  · omega
  · dsimp only [PERMITTED_DIFF_STACK_BYTES, CALC_NEXT_WORK_STACK_BYTES, GET_BLOCK_PROOF_STACK_BYTES, ARITH_BYTES] at hPd hNext hPrf ⊢
    omega
  · omega
  · intro hne
    have hPdNr := hPd.2.2.2.2 hne
    have hNxNr := hNextNrFn hne
    dsimp only [SINGLE_HEADER_FULL_NON_RETARGET_STEPS, SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS] at hPdNr ⊢
    exact ⟨by omega, by omega⟩

theorem countRetargets_le_one_of_lt_interval (startHeight n interval : Nat)
    (hint : 0 < interval) (hn : n ≤ interval) :
    countRetargets startHeight n interval ≤ 1 := by
  induction n generalizing startHeight with
  | zero => simp [countRetargets]
  | succ k ih =>
    unfold countRetargets
    by_cases h0 : startHeight % interval = 0
    · have hrest : countRetargets (startHeight + 1) k interval = 0 := by
        have hzero : ∀ (m : Nat) (s : Nat),
            s % interval ≠ 0 → m ≤ interval - s % interval → countRetargets s m interval = 0 := by
          intro m
          induction m with
          | zero =>
            intro s _ _
            simp [countRetargets]
          | succ m' ihm =>
            intro s hs hle
            unfold countRetargets
            have hbeq : (s % interval == 0) = false := beq_false_of_ne hs
            rw [hbeq]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            cases m' with
            | zero => simp [countRetargets]
            | succ m'' =>
              have hlt : s % interval < interval := Nat.mod_lt s hint
              have hs1 : (s + 1) % interval = s % interval + 1 := by
                have h1 : s = (s / interval) * interval + s % interval := (Nat.div_add_mod' s interval).symm
                have h2 : s + 1 = (s / interval) * interval + (s % interval + 1) := by omega
                have h3 : s % interval + 1 < interval := by omega
                rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h3]
              exact ihm (s + 1) (by omega) (by omega)
        cases k with
        | zero => simp [countRetargets]
        | succ k' =>
          have hs1 : (startHeight + 1) % interval = 1 := by
            have h1 : startHeight = (startHeight / interval) * interval := by
              have := Nat.div_add_mod' startHeight interval
              omega
            have h2 : startHeight + 1 = (startHeight / interval) * interval + 1 := by omega
            have h3 : 1 < interval := by omega
            rw [h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h3]
          exact hzero (k' + 1) (startHeight + 1) (by omega) (by omega)
      rw [hrest]
      simp [h0]
    · have hbeq : (startHeight % interval == 0) = false := beq_false_of_ne h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact ih (startHeight + 1) (by omega)

theorem contiguous_headers_at_most_one_retarget (startHeight n : Nat) (hn : n ≤ MAX_HEADERS_RESULTS) :
    countRetargets startHeight n MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≤ 1 := by
  apply countRetargets_le_one_of_lt_interval startHeight n MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL
  · unfold MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL; omega
  · unfold MAX_HEADERS_RESULTS MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL at *; omega

theorem mainnet_headers_pow_diff_batch_aux (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (hasc : AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      (hdrs.length - countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
        SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS +
      countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
        SINGLE_HEADER_POW_DIFF_RETARGET_STEPS ∧
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.divShifts ≤
      countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
        (2 * DIV256_MAX_SHIFTS) ∧
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES ∧
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.heapBytes = 0 := by
  induction hdrs generalizing startHeight with
  | nil =>
    simp [validateHeadersPowDiffBatchWithSteps, countRetargets, ARITH_HEAP_BYTES]
  | cons h rest ih =>
    rcases hasc with ⟨hh, hrest⟩
    have hOne := mainnet_single_header_pow_diff_bound powLimit h
    have hRest := ih (startHeight + 1) hrest
    have hCountLe : countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≤ rest.length := by
      clear ih hOne hRest hh hrest h
      induction rest generalizing startHeight with
      | nil => simp [countRetargets]
      | cons _ tl ihtl =>
        simp only [List.length_cons, countRetargets]
        have := ihtl (startHeight + 1)
        split <;> omega
    unfold validateHeadersPowDiffBatchWithSteps OpCost.seq
    simp only [List.length_cons, countRetargets]
    by_cases h0 : startHeight % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL = 0
    · have hbeq : (startHeight % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL == 0) = true := beq_iff_eq.mpr h0
      rw [hbeq]
      simp only [↓reduceIte]
      have hsub : rest.length + 1 - (1 + countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) =
          rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL := by omega
      rw [hsub]
      refine ⟨?_, ?_, by omega, by omega⟩
      · have hmul : (1 + countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
            SINGLE_HEADER_POW_DIFF_RETARGET_STEPS =
            SINGLE_HEADER_POW_DIFF_RETARGET_STEPS +
            countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
              SINGLE_HEADER_POW_DIFF_RETARGET_STEPS := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega
      · have hmul : (1 + countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
            (2 * DIV256_MAX_SHIFTS) =
            2 * DIV256_MAX_SHIFTS +
            countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
              (2 * DIV256_MAX_SHIFTS) := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega
    · have hbeq : (startHeight % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL == 0) = false := beq_false_of_ne h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hNr := hOne.2.2.2.2 (by rw [hh]; exact h0)
      have hsub : rest.length + 1 - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL =
          1 + (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) := by omega
      rw [hsub]
      refine ⟨?_, ?_, by omega, by omega⟩
      · have hmul : (1 + (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL)) *
            SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS =
            SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS +
            (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
              SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega
      · omega

theorem mainnet_headers_full_batch_aux (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (hasc : AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      (hdrs.length - countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
        SINGLE_HEADER_FULL_NON_RETARGET_STEPS +
      countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
        SINGLE_HEADER_FULL_RETARGET_STEPS ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.divShifts ≤
      (hdrs.length - countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
        DIV256_MAX_SHIFTS +
      countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
        (4 * DIV256_MAX_SHIFTS) ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.heapBytes = 0 := by
  induction hdrs generalizing startHeight with
  | nil =>
    simp [validateHeadersFullBatchWithSteps, countRetargets, ARITH_HEAP_BYTES]
  | cons h rest ih =>
    rcases hasc with ⟨hh, hrest⟩
    have hOne := mainnet_single_header_full_bound powLimit h
    have hRest := ih (startHeight + 1) hrest
    have hCountLe : countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≤ rest.length := by
      clear ih hOne hRest hh hrest h
      induction rest generalizing startHeight with
      | nil => simp [countRetargets]
      | cons _ tl ihtl =>
        simp only [List.length_cons, countRetargets]
        have := ihtl (startHeight + 1)
        split <;> omega
    unfold validateHeadersFullBatchWithSteps OpCost.seq
    simp only [List.length_cons, countRetargets]
    by_cases h0 : startHeight % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL = 0
    · have hbeq : (startHeight % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL == 0) = true := beq_iff_eq.mpr h0
      rw [hbeq]
      simp only [↓reduceIte]
      have hsub : rest.length + 1 - (1 + countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) =
          rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL := by omega
      rw [hsub]
      refine ⟨?_, ?_, by omega, by omega⟩
      · have hmul : (1 + countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
            SINGLE_HEADER_FULL_RETARGET_STEPS =
            SINGLE_HEADER_FULL_RETARGET_STEPS +
            countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
              SINGLE_HEADER_FULL_RETARGET_STEPS := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega
      · have hmul : (1 + countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
            (4 * DIV256_MAX_SHIFTS) =
            4 * DIV256_MAX_SHIFTS +
            countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL *
              (4 * DIV256_MAX_SHIFTS) := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega
    · have hbeq : (startHeight % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL == 0) = false := beq_false_of_ne h0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      have hNr := hOne.2.2.2.2 (by rw [hh]; exact h0)
      have hsub : rest.length + 1 - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL =
          1 + (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) := by omega
      rw [hsub]
      refine ⟨?_, ?_, by omega, by omega⟩
      · have hmul : (1 + (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL)) *
            SINGLE_HEADER_FULL_NON_RETARGET_STEPS =
            SINGLE_HEADER_FULL_NON_RETARGET_STEPS +
            (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
              SINGLE_HEADER_FULL_NON_RETARGET_STEPS := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega
      · have hmul : (1 + (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL)) *
            DIV256_MAX_SHIFTS =
            DIV256_MAX_SHIFTS +
            (rest.length - countRetargets (startHeight + 1) rest.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL) *
              DIV256_MAX_SHIFTS := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hmul]
        omega

theorem mainnet_headers_batch_2000_bound (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (hlen : hdrs.length ≤ MAX_HEADERS_RESULTS)
    (hasc : AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      MAINNET_BATCH_2000_POW_DIFF_STEPS ∧
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.divShifts ≤
      2 * DIV256_MAX_SHIFTS ∧
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.heapBytes = 0 ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      MAINNET_BATCH_2000_FULL_STEPS ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.divShifts ≤
      MAINNET_BATCH_2000_FULL_DIV_SHIFTS ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.heapBytes = 0 := by
  have hRetLe := contiguous_headers_at_most_one_retarget startHeight hdrs.length hlen
  have hPd := mainnet_headers_pow_diff_batch_aux powLimit startHeight hdrs hasc
  have hFull := mainnet_headers_full_batch_aux powLimit startHeight hdrs hasc
  generalize hr : countRetargets startHeight hdrs.length MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL = r at hRetLe hPd hFull
  have hrCase : r = 0 ∨ r = 1 := by omega
  rcases hrCase with hr0 | hr1
  · rw [hr0] at hPd hFull
    simp only [Nat.sub_zero, Nat.zero_mul, Nat.add_zero] at hPd hFull
    refine ⟨?_, ?_, hPd.2.2.2, ?_, ?_, hFull.2.2.1, hFull.2.2.2⟩
    · have h1 : hdrs.length * SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS ≤
          MAX_HEADERS_RESULTS * SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS :=
        Nat.mul_le_mul_right _ hlen
      have h2 : MAX_HEADERS_RESULTS * SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS ≤
          MAINNET_BATCH_2000_POW_DIFF_STEPS := by decide
      omega
    · omega
    · have h1 : hdrs.length * SINGLE_HEADER_FULL_NON_RETARGET_STEPS ≤
          MAX_HEADERS_RESULTS * SINGLE_HEADER_FULL_NON_RETARGET_STEPS :=
        Nat.mul_le_mul_right _ hlen
      have h2 : MAX_HEADERS_RESULTS * SINGLE_HEADER_FULL_NON_RETARGET_STEPS ≤
          MAINNET_BATCH_2000_FULL_STEPS := by decide
      omega
    · have h1 : hdrs.length * DIV256_MAX_SHIFTS ≤ MAX_HEADERS_RESULTS * DIV256_MAX_SHIFTS :=
        Nat.mul_le_mul_right _ hlen
      have h2 : MAX_HEADERS_RESULTS * DIV256_MAX_SHIFTS ≤ MAINNET_BATCH_2000_FULL_DIV_SHIFTS := by decide
      omega
  · rw [hr1] at hPd hFull
    simp only [Nat.one_mul] at hPd hFull
    have hsubLe : hdrs.length - 1 ≤ MAX_HEADERS_RESULTS - 1 := by omega
    refine ⟨?_, ?_, hPd.2.2.2, ?_, ?_, hFull.2.2.1, hFull.2.2.2⟩
    · have h1 : (hdrs.length - 1) * SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS ≤
          (MAX_HEADERS_RESULTS - 1) * SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS :=
        Nat.mul_le_mul_right _ hsubLe
      unfold MAINNET_BATCH_2000_POW_DIFF_STEPS
      omega
    · omega
    · have h1 : (hdrs.length - 1) * SINGLE_HEADER_FULL_NON_RETARGET_STEPS ≤
          (MAX_HEADERS_RESULTS - 1) * SINGLE_HEADER_FULL_NON_RETARGET_STEPS :=
        Nat.mul_le_mul_right _ hsubLe
      unfold MAINNET_BATCH_2000_FULL_STEPS
      omega
    · have h1 : (hdrs.length - 1) * DIV256_MAX_SHIFTS ≤ (MAX_HEADERS_RESULTS - 1) * DIV256_MAX_SHIFTS :=
        Nat.mul_le_mul_right _ hsubLe
      unfold MAINNET_BATCH_2000_FULL_DIV_SHIFTS
      omega

theorem worst_headers_batch_2000_bound (powLimit : Nat) (hdrs : List HeaderCheckInput)
    (hlen : hdrs.length ≤ MAX_HEADERS_RESULTS) :
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      WORST_BATCH_2000_POW_DIFF_STEPS ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      WORST_BATCH_2000_FULL_STEPS ∧
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.heapBytes = 0 ∧
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.heapBytes = 0 := by
  have haux : ∀ (l : List HeaderCheckInput),
      (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) l).2.limbSteps ≤
        l.length * SINGLE_HEADER_POW_DIFF_RETARGET_STEPS ∧
      (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) l).2.limbSteps ≤
        l.length * SINGLE_HEADER_FULL_RETARGET_STEPS ∧
      (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) l).2.heapBytes = 0 ∧
      (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) l).2.heapBytes = 0 := by
    intro l
    induction l with
    | nil => simp [validateHeadersPowDiffBatchWithSteps, validateHeadersFullBatchWithSteps, ARITH_HEAP_BYTES]
    | cons h rest ih =>
      have hPd := mainnet_single_header_pow_diff_bound powLimit h
      have hFull := mainnet_single_header_full_bound powLimit h
      unfold validateHeadersPowDiffBatchWithSteps validateHeadersFullBatchWithSteps OpCost.seq
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hl := haux hdrs
  have h1 := Nat.mul_le_mul_right SINGLE_HEADER_POW_DIFF_RETARGET_STEPS hlen
  have h2 := Nat.mul_le_mul_right SINGLE_HEADER_FULL_RETARGET_STEPS hlen
  unfold WORST_BATCH_2000_POW_DIFF_STEPS WORST_BATCH_2000_FULL_STEPS
  exact ⟨Nat.le_trans hl.1 h1, Nat.le_trans hl.2.1 h2, hl.2.2.1, hl.2.2.2⟩

theorem concrete_mainnet_cost_values :
    DIV256_MAX_SHIFTS = 256 ∧
    DIV256_MAX_STEPS = 14718 ∧
    CHECK_POW_MAX_STEPS = 76 ∧
    CALC_NEXT_WORK_MAX_STEPS = 14855 ∧
    GET_NEXT_WORK_NON_RETARGET_STEPS = 77 ∧
    GET_NEXT_WORK_RETARGET_STEPS = 14932 ∧
    PERMITTED_DIFF_NON_RETARGET_STEPS = 3 ∧
    PERMITTED_DIFF_RETARGET_STEPS = 29823 ∧
    GET_BLOCK_PROOF_MAX_STEPS = 14786 ∧
    SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS = 79 ∧
    SINGLE_HEADER_POW_DIFF_RETARGET_STEPS = 29899 ∧
    SINGLE_HEADER_FULL_NON_RETARGET_STEPS = 14942 ∧
    SINGLE_HEADER_FULL_RETARGET_STEPS = 59617 ∧
    MAINNET_BATCH_2000_POW_DIFF_STEPS = 187820 ∧
    MAINNET_BATCH_2000_FULL_STEPS = 29928675 ∧
    MAINNET_BATCH_2000_FULL_DIV_SHIFTS = 512768 ∧
    WORST_BATCH_2000_POW_DIFF_STEPS = 59798000 ∧
    WORST_BATCH_2000_FULL_STEPS = 119234000 := by
  decide

theorem permittedDifficultyTransitionWithSteps_nonRetarget_witness :
    ∃ x : ConsensusParams × Int × UInt32 × UInt32,
      Int.tmod x.2.1 (difficultyAdjustmentInterval x.1) ≠ 0 ∧
      (permittedDifficultyTransitionWithSteps x.1 x.2.1 x.2.2.1 x.2.2.2).2.limbSteps =
        PERMITTED_DIFF_NON_RETARGET_STEPS :=
  ⟨(mainnetConsensusParams 0, 1, 0, 0), by decide, by decide⟩

theorem contiguous_headers_at_most_one_retarget_witness :
    ∃ startHeight n : Nat, n ≤ MAX_HEADERS_RESULTS ∧
      countRetargets startHeight n MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL = 1 :=
  ⟨0, 1, by decide, by decide⟩

theorem permittedDifficultyTransitionWithSteps_stack_witness :
    ∃ x : ConsensusParams × Int × UInt32 × UInt32,
      (permittedDifficultyTransitionWithSteps x.1 x.2.1 x.2.2.1 x.2.2.2).2.stackBytes =
        PERMITTED_DIFF_STACK_BYTES :=
  ⟨(mainnetConsensusParams 0, 0, 0, 0), by decide⟩

theorem arith_heap_bytes_eq_zero : ARITH_HEAP_BYTES = 0 :=
  arith_limb_geometry.2.2

theorem deriveTargetWithSteps_limbSteps_le (nBits : UInt32) (powLimit : Nat) :
    (deriveTargetWithSteps nBits powLimit).2.limbSteps ≤ DERIVE_TARGET_MAX_STEPS :=
  (deriveTargetWithSteps_spec nBits powLimit).2.1

theorem checkProofOfWorkWithSteps_limbSteps_le (hash : Nat) (nBits : UInt32) (params : ConsensusParams) :
    (checkProofOfWorkWithSteps hash nBits params).2.limbSteps ≤ CHECK_POW_MAX_STEPS :=
  (checkProofOfWorkWithSteps_spec hash nBits params).2.1

theorem retargetTargetWithSteps_limbSteps_le (baseBits : UInt32) (timespan targetTimespan : Int) (powLimit : Nat) :
    (retargetTargetWithSteps baseBits timespan targetTimespan powLimit).2.limbSteps ≤ RETARGET_TARGET_MAX_STEPS :=
  (retargetTargetWithSteps_spec baseBits timespan targetTimespan powLimit).2.1

theorem calculateNextWorkRequiredWithSteps_limbSteps_le
    (x : UInt32 × UInt32 × Int × Int × ConsensusParams) :
    (calculateNextWorkRequiredWithSteps x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.limbSteps ≤
      CALC_NEXT_WORK_MAX_STEPS :=
  (calculateNextWorkRequiredWithSteps_spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2.1

theorem getNextWorkRequiredWithSteps_mainnet_nonRetarget_limbSteps_le
    (last : BlockNode) (rest : List BlockNode) (blockTime : Int) (params : ConsensusParams)
    (h : params.fPowAllowMinDifficultyBlocks = false ∧
      Int.tmod (last.height + 1) (difficultyAdjustmentInterval params) ≠ 0) :
    (getNextWorkRequiredWithSteps (last :: rest) blockTime params).2.1.limbSteps ≤
      GET_NEXT_WORK_NON_RETARGET_STEPS :=
  (getNextWorkRequiredWithSteps_mainnet_nonRetarget last rest blockTime params h.1 h.2).1

theorem getNextWorkRequiredWithSteps_limbSteps_le
    (chainDesc : List BlockNode) (blockTime : Int) (params : ConsensusParams) :
    (getNextWorkRequiredWithSteps chainDesc blockTime params).2.1.limbSteps ≤
      GET_NEXT_WORK_RETARGET_STEPS :=
  (getNextWorkRequiredWithSteps_spec chainDesc blockTime params).2.1

theorem permittedDifficultyTransitionWithSteps_nonRetarget_limbSteps_le
    (x : ConsensusParams × Int × UInt32 × UInt32)
    (h : Int.tmod x.2.1 (difficultyAdjustmentInterval x.1) ≠ 0) :
    (permittedDifficultyTransitionWithSteps x.1 x.2.1 x.2.2.1 x.2.2.2).2.limbSteps ≤
      PERMITTED_DIFF_NON_RETARGET_STEPS :=
  ((permittedDifficultyTransitionWithSteps_spec x.1 x.2.1 x.2.2.1 x.2.2.2).2.2.2.2.2 h).1

theorem permittedDifficultyTransitionWithSteps_limbSteps_le
    (params : ConsensusParams) (height : Int) (oldNbits newNbits : UInt32) :
    (permittedDifficultyTransitionWithSteps params height oldNbits newNbits).2.limbSteps ≤
      PERMITTED_DIFF_RETARGET_STEPS :=
  (permittedDifficultyTransitionWithSteps_spec params height oldNbits newNbits).2.1

theorem blockProofTargetWithSteps_limbSteps_le (bnTarget : Nat) :
    (blockProofTargetWithSteps bnTarget).2.limbSteps ≤ BLOCK_PROOF_TARGET_MAX_STEPS :=
  (blockProofTargetWithSteps_spec bnTarget).2.1

theorem getBitsProofWithSteps_limbSteps_le (bits : UInt32) :
    (getBitsProofWithSteps bits).2.limbSteps ≤ GET_BLOCK_PROOF_MAX_STEPS :=
  (getBitsProofWithSteps_spec bits).2.1

theorem mainnet_single_header_pow_diff_nonRetarget_limbSteps_le
    (powLimit : Nat) (hdr : HeaderCheckInput)
    (h : hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≠ 0) :
    (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
      SINGLE_HEADER_POW_DIFF_NON_RETARGET_STEPS :=
  ((mainnet_single_header_pow_diff_bound powLimit hdr).2.2.2.2 h).1

theorem mainnet_single_header_pow_diff_retarget_limbSteps_le
    (powLimit : Nat) (hdr : HeaderCheckInput) :
    (validateHeaderPowDiffWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
      SINGLE_HEADER_POW_DIFF_RETARGET_STEPS :=
  (mainnet_single_header_pow_diff_bound powLimit hdr).1

theorem mainnet_single_header_full_nonRetarget_limbSteps_le
    (powLimit : Nat) (hdr : HeaderCheckInput)
    (h : hdr.height % MAINNET_DIFFICULTY_ADJUSTMENT_INTERVAL ≠ 0) :
    (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
      SINGLE_HEADER_FULL_NON_RETARGET_STEPS :=
  ((mainnet_single_header_full_bound powLimit hdr).2.2.2.2 h).1

theorem mainnet_single_header_full_retarget_limbSteps_le
    (powLimit : Nat) (hdr : HeaderCheckInput) :
    (validateHeaderFullWithSteps (mainnetConsensusParams powLimit) hdr).2.limbSteps ≤
      SINGLE_HEADER_FULL_RETARGET_STEPS :=
  (mainnet_single_header_full_bound powLimit hdr).1

theorem mainnet_headers_batch_2000_pow_diff_limbSteps_le
    (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (h : hdrs.length ≤ MAX_HEADERS_RESULTS ∧ AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      MAINNET_BATCH_2000_POW_DIFF_STEPS :=
  (mainnet_headers_batch_2000_bound powLimit startHeight hdrs h.1 h.2).1

theorem mainnet_headers_batch_2000_pow_diff_divShifts_le
    (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (h : hdrs.length ≤ MAX_HEADERS_RESULTS ∧ AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.divShifts ≤
      2 * DIV256_MAX_SHIFTS :=
  (mainnet_headers_batch_2000_bound powLimit startHeight hdrs h.1 h.2).2.1

theorem mainnet_headers_batch_2000_full_limbSteps_le
    (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (h : hdrs.length ≤ MAX_HEADERS_RESULTS ∧ AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      MAINNET_BATCH_2000_FULL_STEPS :=
  (mainnet_headers_batch_2000_bound powLimit startHeight hdrs h.1 h.2).2.2.2.1

theorem mainnet_headers_batch_2000_full_divShifts_le
    (powLimit startHeight : Nat) (hdrs : List HeaderCheckInput)
    (h : hdrs.length ≤ MAX_HEADERS_RESULTS ∧ AscConsecutiveHeaders hdrs startHeight) :
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.divShifts ≤
      MAINNET_BATCH_2000_FULL_DIV_SHIFTS :=
  (mainnet_headers_batch_2000_bound powLimit startHeight hdrs h.1 h.2).2.2.2.2.1

theorem worst_headers_batch_2000_pow_diff_limbSteps_le
    (powLimit : Nat) (hdrs : List HeaderCheckInput)
    (hlen : hdrs.length ≤ MAX_HEADERS_RESULTS) :
    (validateHeadersPowDiffBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      WORST_BATCH_2000_POW_DIFF_STEPS :=
  (worst_headers_batch_2000_bound powLimit hdrs hlen).1

theorem worst_headers_batch_2000_full_limbSteps_le
    (powLimit : Nat) (hdrs : List HeaderCheckInput)
    (hlen : hdrs.length ≤ MAX_HEADERS_RESULTS) :
    (validateHeadersFullBatchWithSteps (mainnetConsensusParams powLimit) hdrs).2.limbSteps ≤
      WORST_BATCH_2000_FULL_STEPS :=
  (worst_headers_batch_2000_bound powLimit hdrs hlen).2.1

theorem permittedDifficultyTransitionWithSteps_stackBytes_le
    (x : ConsensusParams × Int × UInt32 × UInt32) :
    (permittedDifficultyTransitionWithSteps x.1 x.2.1 x.2.2.1 x.2.2.2).2.stackBytes ≤
      PERMITTED_DIFF_STACK_BYTES :=
  (permittedDifficultyTransitionWithSteps_spec x.1 x.2.1 x.2.2.1 x.2.2.2).2.2.2.1

end PowCost
