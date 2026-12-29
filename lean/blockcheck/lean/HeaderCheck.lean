import BlockTypes
import Common.Bytes
import Common.Sha256

namespace BlockCheck

/-- Maximum allowed timewarp on difficulty adjustment boundaries under BIP 94 (10 minutes).
    Matches `MAX_TIMEWARP` in `src/consensus/consensus.h`. -/
def MAX_TIMEWARP : Int := 600

/-- Context-free header check matching `CheckBlockHeader` (`src/validation.cpp`).
    Checks proof-of-work when `fCheckPow` is enabled. -/
def checkBlockHeader (hdr : BlockHeaderInfo) (fCheckPow : Bool) : Bool :=
  !fCheckPow || hdr.powValid

/-- Context-dependent header validation matching `ContextualCheckBlockHeader` (`src/validation.cpp`).
    Verifies:
    - difficulty bits (`nBits == expectedBits`)
    - strict median-time-past lower bound (`time > prevMtp`, BIP 113)
    - BIP 94 timewarp protection on retarget boundaries (`time ≥ periodFirstTime - MAX_TIMEWARP`)
    - future timestamp upper bound (`time ≤ adjustedTime + MAX_FUTURE_BLOCK_TIME`)
    - BIP 34 / BIP 66 / BIP 65 minimum block version gates. -/
def contextualCheckBlockHeader (hdr : BlockHeaderInfo) (ctx : HeaderCtx) : Bool :=
  let bitsOk := hdr.bits == ctx.expectedBits
  let mtpOk := decide (hdr.time > ctx.prevMtp)
  let timewarpOk :=
    if ctx.enforceBip94 && ctx.isRetargetBoundary then
      decide (hdr.time ≥ ctx.periodFirstTime - MAX_TIMEWARP)
    else
      true
  let futureOk := decide (hdr.time ≤ ctx.adjustedTime + MAX_FUTURE_BLOCK_TIME)
  let bip34VerOk := !(decide (hdr.version < 2) && ctx.bip34Active)
  let bip66VerOk := !(decide (hdr.version < 3) && ctx.bip66Active)
  let bip65VerOk := !(decide (hdr.version < 4) && ctx.bip65Active)
  bitsOk && mtpOk && timewarpOk && futureOk && bip34VerOk && bip66VerOk && bip65VerOk

theorem checkBlockHeader_pow_required (hdr : BlockHeaderInfo)
    (h : checkBlockHeader hdr true = true) :
    hdr.powValid = true := by
  simpa [checkBlockHeader] using h

theorem checkBlockHeader_skip_pow (hdr : BlockHeaderInfo) :
    checkBlockHeader hdr false = true := by
  simp [checkBlockHeader]

theorem contextualHeader_requires_expected_bits (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.bits = ctx.expectedBits := by
  simp only [contextualCheckBlockHeader, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1

theorem contextualHeader_requires_strict_mtp (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.time > ctx.prevMtp := by
  simp only [contextualCheckBlockHeader, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.1.2

theorem contextualHeader_bounded_future_time (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.time ≤ ctx.adjustedTime + MAX_FUTURE_BLOCK_TIME := by
  simp only [contextualCheckBlockHeader, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.2

theorem contextualHeader_bip94_timewarp (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (henf : ctx.enforceBip94 = true)
    (hret : ctx.isRetargetBoundary = true)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.time ≥ ctx.periodFirstTime - 600 := by
  simp only [contextualCheckBlockHeader, henf, hret, Bool.and_true, ↓reduceIte,
    Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1.2

theorem contextualHeader_version_gates (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    (ctx.bip34Active = true → hdr.version ≥ 2) ∧
    (ctx.bip66Active = true → hdr.version ≥ 3) ∧
    (ctx.bip65Active = true → hdr.version ≥ 4) := by
  simp only [contextualCheckBlockHeader, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
  refine ⟨?_, ?_, ?_⟩
  · intro hb34
    rcases h.1.1.2 with hge | hfalse
    · omega
    · simp [hb34] at hfalse
  · intro hb66
    rcases h.1.2 with hge | hfalse
    · omega
    · simp [hb66] at hfalse
  · intro hb65
    rcases h.2 with hge | hfalse
    · omega
    · simp [hb65] at hfalse

theorem contextualHeader_bip34_version (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (hb34 : ctx.bip34Active = true)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.version ≥ 2 :=
  (contextualHeader_version_gates hdr ctx h).1 hb34

theorem contextualHeader_bip66_version (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (hb66 : ctx.bip66Active = true)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.version ≥ 3 :=
  (contextualHeader_version_gates hdr ctx h).2.1 hb66

theorem contextualHeader_bip65_version (hdr : BlockHeaderInfo) (ctx : HeaderCtx)
    (hb65 : ctx.bip65Active = true)
    (h : contextualCheckBlockHeader hdr ctx = true) :
    hdr.version ≥ 4 :=
  (contextualHeader_version_gates hdr ctx h).2.2 hb65

end BlockCheck
