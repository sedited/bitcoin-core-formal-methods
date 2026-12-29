namespace Miniscript

inductive MsContext where
  | p2wsh
  | tapscript
  deriving Repr, DecidableEq

def isTapscript : MsContext → Bool
  | .p2wsh => false
  | .tapscript => true

inductive Fragment where
  | just0
  | just1
  | pkK
  | pkH
  | older
  | after
  | sha256
  | hash256
  | ripemd160
  | hash160
  | wrapA
  | wrapS
  | wrapC
  | wrapD
  | wrapV
  | wrapJ
  | wrapN
  | andV
  | andB
  | orB
  | orC
  | orD
  | orI
  | andOr
  | thresh
  | multi
  | multiA
  deriving Repr, DecidableEq

abbrev MsType := UInt32

def tB : MsType := 0x000001
def tV : MsType := 0x000002
def tK : MsType := 0x000004
def tW : MsType := 0x000008
def tz : MsType := 0x000010
def to : MsType := 0x000020
def tn : MsType := 0x000040
def td : MsType := 0x000080
def tu : MsType := 0x000100
def te : MsType := 0x000200
def tf : MsType := 0x000400
def ts : MsType := 0x000800
def tm : MsType := 0x001000
def tx : MsType := 0x002000
def tg : MsType := 0x004000
def th : MsType := 0x008000
def ti : MsType := 0x010000
def tj : MsType := 0x020000
def tk : MsType := 0x040000

def tBKV : MsType := tB ||| tK ||| tV
def tBKW : MsType := tB ||| tK ||| tW
def tGHIJ : MsType := tg ||| th ||| ti ||| tj
def tGHIJK : MsType := tg ||| th ||| ti ||| tj ||| tk

def has (e props : MsType) : Bool :=
  (props &&& (~~~e)) == 0

def ifFlag (props : MsType) (cond : Bool) : MsType :=
  if cond then props else 0

def numBaseTypes (e : MsType) : Nat :=
  (if has e tK then 1 else 0) +
  (if has e tV then 1 else 0) +
  (if has e tB then 1 else 0) +
  (if has e tW then 1 else 0)

def sanitizeType (e : MsType) : MsType :=
  if numBaseTypes e == 0 then 0 else e

def typeLaws (e : MsType) : Bool :=
  if numBaseTypes e == 0 then e == 0
  else
    (numBaseTypes e == 1) &&
    (!(has e tz) || !(has e to)) &&
    (!(has e tn) || !(has e tz)) &&
    (!(has e tn) || !(has e tW)) &&
    (!(has e tV) || !(has e td)) &&
    (!(has e tK) || has e tu) &&
    (!(has e tV) || !(has e tu)) &&
    (!(has e te) || !(has e tf)) &&
    (!(has e te) || has e td) &&
    (!(has e tV) || !(has e te)) &&
    (!(has e td) || !(has e tf)) &&
    (!(has e tV) || has e tf) &&
    (!(has e tK) || has e ts) &&
    (!(has e tz) || has e tm)

def hasTimelockConflict (x y : MsType) : Bool :=
  (has x tg && has y th) ||
  (has x th && has y tg) ||
  (has x ti && has y tj) ||
  (has x tj && has y ti)

def SEQUENCE_LOCKTIME_TYPE_FLAG : UInt32 := 0x00400000
def LOCKTIME_THRESHOLD : UInt32 := 500000000

def threshTypeAux (k : UInt32) (nSubs : Nat) :
    List MsType → Bool → Bool → Nat → Nat → MsType → Nat → MsType
  | [], allE, allM, args, numS, accTl, _ =>
    (tB ||| td ||| tu) |||
    ifFlag tz (args == 0) |||
    ifFlag to (args == 1) |||
    ifFlag te (allE && numS == nSubs) |||
    ifFlag tm (allE && allM && numS ≥ nSubs - k.toNat) |||
    ifFlag ts (numS ≥ nSubs - k.toNat + 1) |||
    accTl
  | t :: rest, allE, allM, args, numS, accTl, i =>
    let req := if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu)
    if !has t req then 0
    else
      let allE' := allE && has t te
      let allM' := allM && has t tm
      let numS' := numS + (if has t ts then 1 else 0)
      let args' := args + (if has t tz then 0 else if has t to then 1 else 2)
      let okK := has (accTl &&& t) tk && (k ≤ 1 || !hasTimelockConflict accTl t)
      let accTl' := ((accTl ||| t) &&& tGHIJ) ||| ifFlag tk okK
      threshTypeAux k nSubs rest allE' allM' args' numS' accTl' (i + 1)

def computeType (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext) : MsType :=
  match frag with
  | .pkK => tK ||| to ||| tn ||| tu ||| td ||| te ||| tm ||| ts ||| tx ||| tk
  | .pkH => tK ||| tn ||| tu ||| td ||| te ||| tm ||| ts ||| tx ||| tk
  | .older =>
    ifFlag tg ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) != 0) |||
    ifFlag th ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) == 0) |||
    tB ||| tz ||| tf ||| tm ||| tx ||| tk
  | .after =>
    ifFlag ti (k ≥ LOCKTIME_THRESHOLD) |||
    ifFlag tj (k < LOCKTIME_THRESHOLD) |||
    tB ||| tz ||| tf ||| tm ||| tx ||| tk
  | .sha256 | .ripemd160 | .hash256 | .hash160 =>
    tB ||| to ||| tn ||| tu ||| td ||| tm ||| tk
  | .just1 => tB ||| tz ||| tu ||| tf ||| tm ||| tx ||| tk
  | .just0 => tB ||| tz ||| tu ||| td ||| te ||| tm ||| ts ||| tx ||| tk
  | .wrapA =>
    ifFlag tW (has x tB) |||
    (x &&& tGHIJK) |||
    (x &&& (tu ||| td ||| tf ||| te ||| tm ||| ts)) |||
    tx
  | .wrapS =>
    ifFlag tW (has x (tB ||| to)) |||
    (x &&& tGHIJK) |||
    (x &&& (tu ||| td ||| tf ||| te ||| tm ||| ts ||| tx))
  | .wrapC =>
    ifFlag tB (has x tK) |||
    (x &&& tGHIJK) |||
    (x &&& (to ||| tn ||| td ||| tf ||| te ||| tm)) |||
    tu ||| ts
  | .wrapD =>
    ifFlag tB (has x (tV ||| tz)) |||
    ifFlag to (has x tz) |||
    ifFlag te (has x tf) |||
    (x &&& tGHIJK) |||
    (x &&& (tm ||| ts)) |||
    ifFlag tu (isTapscript ctx) |||
    tn ||| td ||| tx
  | .wrapV =>
    ifFlag tV (has x tB) |||
    (x &&& tGHIJK) |||
    (x &&& (tz ||| to ||| tn ||| tm ||| ts)) |||
    tf ||| tx
  | .wrapJ =>
    ifFlag tB (has x (tB ||| tn)) |||
    ifFlag te (has x tf) |||
    (x &&& tGHIJK) |||
    (x &&& (to ||| tu ||| tm ||| ts)) |||
    tn ||| td ||| tx
  | .wrapN =>
    (x &&& tGHIJK) |||
    (x &&& (tB ||| tz ||| to ||| tn ||| td ||| tf ||| te ||| tm ||| ts)) |||
    tu ||| tx
  | .andV =>
    ifFlag (y &&& tBKV) (has x tV) |||
    (x &&& tn) ||| ifFlag (y &&& tn) (has x tz) |||
    ifFlag ((x ||| y) &&& to) (has (x ||| y) tz) |||
    (x &&& y &&& (tm ||| tz)) |||
    ((x ||| y) &&& ts) |||
    ifFlag tf (has y tf || has x ts) |||
    (y &&& (tu ||| tx)) |||
    ((x ||| y) &&& tGHIJ) |||
    ifFlag tk (has (x &&& y) tk && !hasTimelockConflict x y)
  | .andB =>
    ifFlag (x &&& tB) (has y tW) |||
    ifFlag ((x ||| y) &&& to) (has (x ||| y) tz) |||
    (x &&& tn) ||| ifFlag (y &&& tn) (has x tz) |||
    ifFlag (x &&& y &&& te) (has (x &&& y) ts) |||
    (x &&& y &&& (td ||| tz ||| tm)) |||
    ifFlag tf (has (x &&& y) tf || has x (ts ||| tf) || has y (ts ||| tf)) |||
    ((x ||| y) &&& ts) |||
    tu ||| tx |||
    ((x ||| y) &&& tGHIJ) |||
    ifFlag tk (has (x &&& y) tk && !hasTimelockConflict x y)
  | .orB =>
    ifFlag tB (has x (tB ||| td) && has y (tW ||| td)) |||
    ifFlag ((x ||| y) &&& to) (has (x ||| y) tz) |||
    ifFlag (x &&& y &&& tm) (has (x ||| y) ts && has (x &&& y) te) |||
    (x &&& y &&& (tz ||| ts ||| te)) |||
    td ||| tu ||| tx |||
    ((x ||| y) &&& tGHIJ) |||
    (x &&& y &&& tk)
  | .orD =>
    ifFlag (y &&& tB) (has x (tB ||| td ||| tu)) |||
    ifFlag (x &&& to) (has y tz) |||
    ifFlag (x &&& y &&& tm) (has x te && has (x ||| y) ts) |||
    (x &&& y &&& (tz ||| ts)) |||
    (y &&& (tu ||| tf ||| td ||| te)) |||
    tx |||
    ((x ||| y) &&& tGHIJ) |||
    (x &&& y &&& tk)
  | .orC =>
    ifFlag (y &&& tV) (has x (tB ||| td ||| tu)) |||
    ifFlag (x &&& to) (has y tz) |||
    ifFlag (x &&& y &&& tm) (has x te && has (x ||| y) ts) |||
    (x &&& y &&& (tz ||| ts)) |||
    tf ||| tx |||
    ((x ||| y) &&& tGHIJ) |||
    (x &&& y &&& tk)
  | .orI =>
    (x &&& y &&& (tV ||| tB ||| tK ||| tu ||| tf ||| ts)) |||
    ifFlag to (has (x &&& y) tz) |||
    ifFlag ((x ||| y) &&& te) (has (x ||| y) tf) |||
    ifFlag (x &&& y &&& tm) (has (x ||| y) ts) |||
    ((x ||| y) &&& td) |||
    tx |||
    ((x ||| y) &&& tGHIJ) |||
    (x &&& y &&& tk)
  | .andOr =>
    ifFlag (y &&& z &&& tBKV) (has x (tB ||| td ||| tu)) |||
    (x &&& y &&& z &&& tz) |||
    ifFlag ((x ||| (y &&& z)) &&& to) (has (x ||| (y &&& z)) tz) |||
    (y &&& z &&& tu) |||
    ifFlag (z &&& tf) (has x ts || has y tf) |||
    (z &&& td) |||
    ifFlag (z &&& te) (has x ts || has y tf) |||
    ifFlag (x &&& y &&& z &&& tm) (has x te && has (x ||| y ||| z) ts) |||
    (z &&& (x ||| y) &&& ts) |||
    tx |||
    ((x ||| y ||| z) &&& tGHIJ) |||
    ifFlag tk (has (x &&& y &&& z) tk && !hasTimelockConflict x y)
  | .multi => tB ||| tn ||| tu ||| td ||| te ||| tm ||| ts ||| tk
  | .multiA => tB ||| tu ||| td ||| te ||| tm ||| ts ||| tk
  | .thresh => threshTypeAux k nSubs subTypes true true 0 0 tk 0

def calcType (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext) : MsType :=
  sanitizeType (computeType frag x y z subTypes k nSubs ctx)

theorem sanitizeType_zero : sanitizeType 0 = 0 := by
  decide

theorem sanitizeType_idempotent (e : MsType) : sanitizeType (sanitizeType e) = sanitizeType e := by
  unfold sanitizeType
  split
  · decide
  · simp

theorem leaf_pkK_laws (ctx : MsContext) :
    typeLaws (calcType .pkK 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_pkH_laws (ctx : MsContext) :
    typeLaws (calcType .pkH 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_just0_laws (ctx : MsContext) :
    typeLaws (calcType .just0 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_just1_laws (ctx : MsContext) :
    typeLaws (calcType .just1 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_sha256_laws (ctx : MsContext) :
    typeLaws (calcType .sha256 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_hash256_laws (ctx : MsContext) :
    typeLaws (calcType .hash256 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_ripemd160_laws (ctx : MsContext) :
    typeLaws (calcType .ripemd160 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_hash160_laws (ctx : MsContext) :
    typeLaws (calcType .hash160 0 0 0 [] 0 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_multi_laws (ctx : MsContext) :
    typeLaws (calcType .multi 0 0 0 [] 1 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_multiA_laws (ctx : MsContext) :
    typeLaws (calcType .multiA 0 0 0 [] 1 0 ctx) = true := by
  cases ctx <;> decide

theorem leaf_older_laws (k : UInt32) (ctx : MsContext) :
    typeLaws (calcType .older 0 0 0 [] k 0 ctx) = true := by
  dsimp only [calcType, computeType]
  by_cases h : (k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) = 0
  · rw [h]
    decide
  · have h1 : ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) != 0) = true := bne_iff_ne.mpr h
    have h2 : ((k &&& SEQUENCE_LOCKTIME_TYPE_FLAG) == 0) = false := beq_false_of_ne h
    rw [h1, h2]
    decide

theorem leaf_after_laws (k : UInt32) (ctx : MsContext) :
    typeLaws (calcType .after 0 0 0 [] k 0 ctx) = true := by
  dsimp only [calcType, computeType]
  by_cases h : k ≥ LOCKTIME_THRESHOLD
  · have h1 : decide (k ≥ LOCKTIME_THRESHOLD) = true := decide_eq_true h
    have h2 : decide (k < LOCKTIME_THRESHOLD) = false := by
      apply decide_eq_false
      intro hlt
      exact Nat.not_lt_of_ge h hlt
    rw [h1, h2]
    decide
  · have h1 : decide (k ≥ LOCKTIME_THRESHOLD) = false := decide_eq_false h
    have h2 : decide (k < LOCKTIME_THRESHOLD) = true := by
      apply decide_eq_true
      exact Nat.lt_of_not_ge h
    rw [h1, h2]
    decide

theorem ifFlag_elem (p : MsType) (c : Bool) (i : Nat) (h : i < 32) :
    (ifFlag p c).toBitVec[i] = (c && p.toBitVec[i]) := by
  cases c <;> simp [ifFlag]

theorem has_single_bit (e : MsType) (i : Nat) (hi : i < 32) (m : MsType)
    (hm : ∀ j : Fin 32, m.toBitVec[j.val] = decide (j.val = i)) :
    has e m = true ↔ e.toBitVec[i] = true := by
  unfold has
  simp only [beq_iff_eq]
  constructor
  · intro h
    have hget := congrArg (fun u : UInt32 => u.toBitVec[i]) h
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getElem_and, BitVec.getElem_not,
      hm ⟨i, hi⟩, decide_true, Bool.true_and] at hget
    cases hx : e.toBitVec[i] <;> simp_all
  · intro hx
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro j hj
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_not, BitVec.getElem_and, BitVec.getElem_not,
      hm ⟨j, hj⟩]
    by_cases hji : j = i
    · subst hji; simp [hx]
    · simp [hji]

theorem has_or_iff (e a b : MsType) :
    has e (a ||| b) = true ↔ has e a = true ∧ has e b = true := by
  unfold has
  simp only [beq_iff_eq]
  constructor
  · intro h
    constructor
    · apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro j hj
      have hget := congrArg (fun u : UInt32 => u.toBitVec[j]) h
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
        BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at hget ⊢
      cases ha0 : a.toBitVec[j] <;> cases hb0 : b.toBitVec[j] <;> cases he0 : e.toBitVec[j] <;> simp_all
    · apply UInt32.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro j hj
      have hget := congrArg (fun u : UInt32 => u.toBitVec[j]) h
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
        BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at hget ⊢
      cases ha0 : a.toBitVec[j] <;> cases hb0 : b.toBitVec[j] <;> cases he0 : e.toBitVec[j] <;> simp_all
  · rintro ⟨ha, hb⟩
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getElem_eq
    intro j hj
    have hga := congrArg (fun u : UInt32 => u.toBitVec[j]) ha
    have hgb := congrArg (fun u : UInt32 => u.toBitVec[j]) hb
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, UInt32.toBitVec_not,
      BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_not] at hga hgb ⊢
    cases ha0 : a.toBitVec[j] <;> cases hb0 : b.toBitVec[j] <;> cases he0 : e.toBitVec[j] <;> simp_all

theorem has_tB_bit (e : MsType) : has e tB = true ↔ e.toBitVec[0] = true :=
  has_single_bit e 0 (by decide) tB (by decide)
theorem has_tV_bit (e : MsType) : has e tV = true ↔ e.toBitVec[1] = true :=
  has_single_bit e 1 (by decide) tV (by decide)
theorem has_tK_bit (e : MsType) : has e tK = true ↔ e.toBitVec[2] = true :=
  has_single_bit e 2 (by decide) tK (by decide)
theorem has_tW_bit (e : MsType) : has e tW = true ↔ e.toBitVec[3] = true :=
  has_single_bit e 3 (by decide) tW (by decide)
theorem has_tu_bit (e : MsType) : has e tu = true ↔ e.toBitVec[8] = true :=
  has_single_bit e 8 (by decide) tu (by decide)
theorem has_te_bit (e : MsType) : has e te = true ↔ e.toBitVec[9] = true :=
  has_single_bit e 9 (by decide) te (by decide)
theorem has_tf_bit (e : MsType) : has e tf = true ↔ e.toBitVec[10] = true :=
  has_single_bit e 10 (by decide) tf (by decide)
theorem has_ts_bit (e : MsType) : has e ts = true ↔ e.toBitVec[11] = true :=
  has_single_bit e 11 (by decide) ts (by decide)
theorem has_tm_bit (e : MsType) : has e tm = true ↔ e.toBitVec[12] = true :=
  has_single_bit e 12 (by decide) tm (by decide)
theorem has_tx_bit (e : MsType) : has e tx = true ↔ e.toBitVec[13] = true :=
  has_single_bit e 13 (by decide) tx (by decide)
theorem has_tk_bit (e : MsType) : has e tk = true ↔ e.toBitVec[18] = true :=
  has_single_bit e 18 (by decide) tk (by decide)

theorem numBaseTypes_ne_zero_of_tB (e : MsType) (h : has e tB = true) : numBaseTypes e ≠ 0 := by
  unfold numBaseTypes
  rw [h]
  simp

theorem numBaseTypes_ne_zero_of_tV (e : MsType) (h : has e tV = true) : numBaseTypes e ≠ 0 := by
  unfold numBaseTypes
  rw [h]
  simp

theorem wrapD_unit_iff_tapscript (x : MsType) (ctx : MsContext)
    (h : has x (tV ||| tz) = true) :
    has (calcType .wrapD x 0 0 [] 0 1 ctx) tu = isTapscript ctx := by
  have hb : has (computeType .wrapD x 0 0 [] 0 1 ctx) tB = true := by
    rw [has_tB_bit]
    unfold computeType
    simp [ifFlag_elem, h, UInt32.toBitVec_or, tB]
  have hnb := numBaseTypes_ne_zero_of_tB _ hb
  unfold calcType sanitizeType
  have hbf : (numBaseTypes (computeType .wrapD x 0 0 [] 0 1 ctx) == 0) = false := by
    simp [hnb]
  rw [hbf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases ctx
  · apply Bool.eq_false_iff.mpr
    intro htu
    rw [has_tu_bit] at htu
    unfold computeType isTapscript at htu
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tB, to, te, tGHIJK, tg, th, ti, tj, tk, tm, ts, tu, tn, td, tx] at htu
  · rw [isTapscript, has_tu_bit]
    unfold computeType isTapscript
    simp [ifFlag_elem, UInt32.toBitVec_or, tu]

theorem wrapV_sets_f_and_x (x : MsType) (ctx : MsContext) (hb : has x tB = true) :
    has (calcType .wrapV x 0 0 [] 0 1 ctx) (tV ||| tf ||| tx) = true := by
  have hv : has (computeType .wrapV x 0 0 [] 0 1 ctx) tV = true := by
    rw [has_tV_bit]
    unfold computeType
    simp [ifFlag_elem, hb, UInt32.toBitVec_or, tV]
  have hnb := numBaseTypes_ne_zero_of_tV _ hv
  unfold calcType sanitizeType
  have hbf : (numBaseTypes (computeType .wrapV x 0 0 [] 0 1 ctx) == 0) = false := by
    simp [hnb]
  rw [hbf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [has_or_iff, has_or_iff]
  refine ⟨⟨hv, ?_⟩, ?_⟩
  · rw [has_tf_bit]; unfold computeType; simp [UInt32.toBitVec_or, tf]
  · rw [has_tx_bit]; unfold computeType; simp [UInt32.toBitVec_or, tx]

theorem andV_k_implies_no_conflict (x y : MsType) (ctx : MsContext)
    (hk : has (calcType .andV x y 0 [] 0 2 ctx) tk = true) :
    has x tk = true ∧ has y tk = true ∧ hasTimelockConflict x y = false := by
  unfold calcType sanitizeType at hk
  by_cases hbase : numBaseTypes (computeType .andV x y 0 [] 0 2 ctx) == 0
  · rw [hbase] at hk
    simp only [↓reduceIte] at hk
    exact absurd hk (by decide)
  · have hbf : (numBaseTypes (computeType .andV x y 0 [] 0 2 ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf] at hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    rw [has_tk_bit] at hk
    unfold computeType at hk
    by_cases hcond : has (x &&& y) tk && !hasTimelockConflict x y
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hxy := hcond.1
      rw [has_tk_bit] at hxy
      simp only [UInt32.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at hxy
      exact ⟨(has_tk_bit x).mpr hxy.1, (has_tk_bit y).mpr hxy.2, hcond.2⟩
    · have hcf : (has (x &&& y) tk && !hasTimelockConflict x y) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcf] at hk
      simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj] at hk

theorem andB_k_implies_no_conflict (x y : MsType) (ctx : MsContext)
    (hk : has (calcType .andB x y 0 [] 0 2 ctx) tk = true) :
    has x tk = true ∧ has y tk = true ∧ hasTimelockConflict x y = false := by
  unfold calcType sanitizeType at hk
  by_cases hbase : numBaseTypes (computeType .andB x y 0 [] 0 2 ctx) == 0
  · rw [hbase] at hk
    simp only [↓reduceIte] at hk
    exact absurd hk (by decide)
  · have hbf : (numBaseTypes (computeType .andB x y 0 [] 0 2 ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf] at hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    rw [has_tk_bit] at hk
    unfold computeType at hk
    by_cases hcond : has (x &&& y) tk && !hasTimelockConflict x y
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      have hxy := hcond.1
      rw [has_tk_bit] at hxy
      simp only [UInt32.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at hxy
      exact ⟨(has_tk_bit x).mpr hxy.1, (has_tk_bit y).mpr hxy.2, hcond.2⟩
    · have hcf : (has (x &&& y) tk && !hasTimelockConflict x y) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcf] at hk
      simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tB, tW, tn, to, tz, te, td, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj] at hk

theorem orI_s_implies_both_s (x y : MsType) (ctx : MsContext)
    (hs : has (calcType .orI x y 0 [] 0 2 ctx) ts = true) :
    has x ts = true ∧ has y ts = true := by
  unfold calcType sanitizeType at hs
  by_cases hbase : numBaseTypes (computeType .orI x y 0 [] 0 2 ctx) == 0
  · rw [hbase] at hs
    simp only [↓reduceIte] at hs
    exact absurd hs (by decide)
  · have hbf : (numBaseTypes (computeType .orI x y 0 [] 0 2 ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf] at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [has_ts_bit] at hs
    unfold computeType at hs
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tV, tB, tK, tu, tf, ts, to, tz, te, tm, td, tx, tGHIJ, tg, th, ti, tj, tk] at hs
    exact ⟨(has_ts_bit x).mpr hs.1, (has_ts_bit y).mpr hs.2⟩

theorem orB_m_implies_both_e (x y : MsType) (ctx : MsContext)
    (hm : has (calcType .orB x y 0 [] 0 2 ctx) tm = true) :
    has x te = true ∧ has y te = true := by
  unfold calcType sanitizeType at hm
  by_cases hbase : numBaseTypes (computeType .orB x y 0 [] 0 2 ctx) == 0
  · rw [hbase] at hm
    simp only [↓reduceIte] at hm
    exact absurd hm (by decide)
  · have hbf : (numBaseTypes (computeType .orB x y 0 [] 0 2 ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf] at hm
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [has_tm_bit] at hm
    unfold computeType at hm
    by_cases hcond : has (x ||| y) ts && has (x &&& y) te
    · simp only [Bool.and_eq_true] at hcond
      have hxy := hcond.2
      rw [has_te_bit] at hxy
      simp only [UInt32.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at hxy
      exact ⟨(has_te_bit x).mpr hxy.1, (has_te_bit y).mpr hxy.2⟩
    · have hcf : (has (x ||| y) ts && has (x &&& y) te) = false :=
        Bool.eq_false_iff.mpr hcond
      rw [hcf] at hm
      simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tB, tW, td, to, tz, ts, te, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hm

def countTs : List MsType → Nat
  | [] => 0
  | t :: rest => (if has t ts then 1 else 0) + countTs rest

theorem sanitizeType_has_iff (e m : MsType) (h0 : has 0 m = false) :
    has (sanitizeType e) m = true → numBaseTypes e ≠ 0 ∧ has e m = true := by
  intro h
  unfold sanitizeType at h
  by_cases hbase : numBaseTypes e == 0
  · rw [hbase] at h
    simp only [↓reduceIte] at h
    rw [h0] at h
    exact absurd h (by decide)
  · have hbf : (numBaseTypes e == 0) = false := Bool.eq_false_iff.mpr hbase
    rw [hbf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact ⟨fun hz => hbase (beq_iff_eq.mpr hz), h⟩

theorem threshTypeAux_bit2_false (k : UInt32) (nSubs : Nat)
    (l : List MsType) (allE allM : Bool) (args numS : Nat) (accTl : MsType) (i : Nat)
    (hacc : accTl.toBitVec[2] = false) :
    (threshTypeAux k nSubs l allE allM args numS accTl i).toBitVec[2] = false := by
  induction l generalizing allE allM args numS accTl i with
  | nil =>
    unfold threshTypeAux
    simp [ifFlag_elem, UInt32.toBitVec_or, tB, td, tu, tz, to, te, tm, ts, hacc]
  | cons t rest ih =>
    unfold threshTypeAux
    by_cases hreq : !has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))
    · simp only [hreq, ↓reduceIte]
      simp
    · simp only [hreq, Bool.false_eq_true, ↓reduceIte]
      apply ih
      simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]

theorem threshTypeAux_ts_implies_count (k : UInt32) (nSubs : Nat)
    (l : List MsType) (allE allM : Bool) (args numS : Nat) (accTl : MsType) (i : Nat)
    (hacc : accTl.toBitVec[11] = false)
    (hts : has (threshTypeAux k nSubs l allE allM args numS accTl i) ts = true) :
    numS + countTs l ≥ nSubs - k.toNat + 1 := by
  induction l generalizing allE allM args numS accTl i with
  | nil =>
    rw [has_ts_bit] at hts
    unfold threshTypeAux at hts
    simp [ifFlag_elem, UInt32.toBitVec_or, tB, td, tu, tz, to, te, tm, ts, hacc] at hts
    simpa [countTs] using hts
  | cons t rest ih =>
    unfold threshTypeAux at hts
    by_cases hreq : !has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))
    · simp only [hreq, ↓reduceIte] at hts
      exact absurd hts (by decide)
    · simp only [hreq, Bool.false_eq_true, ↓reduceIte] at hts
      have hacc' : (((accTl ||| t) &&& tGHIJ) |||
          ifFlag tk (has (accTl &&& t) tk && (k ≤ 1 || !hasTimelockConflict accTl t))).toBitVec[11] = false := by
        simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]
      have hres := ih _ _ _ _ _ _ hacc' hts
      dsimp only [countTs]
      omega

theorem calcType_tK_implies_ts_step (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hx : has x tK = true → has x ts = true)
    (hy : has y tK = true → has y ts = true)
    (hz : has z tK = true → has z ts = true)
    (hk : has (calcType frag x y z subTypes k nSubs ctx) tK = true) :
    has (calcType frag x y z subTypes k nSubs ctx) ts = true := by
  unfold calcType at hk ⊢
  obtain ⟨hnb, hck⟩ := sanitizeType_has_iff _ tK (by decide) hk
  unfold sanitizeType
  have hbf : (numBaseTypes (computeType frag x y z subTypes k nSubs ctx) == 0) = false := by
    simp [hnb]
  rw [hbf]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [has_tK_bit] at hck
  rw [has_ts_bit]
  cases frag with
  | pkK | pkH =>
    unfold computeType; simp [UInt32.toBitVec_or, ts]
  | older | after | sha256 | ripemd160 | hash256 | hash160 | just1 | just0
  | wrapA | wrapS | wrapC | wrapD | wrapV | wrapJ | wrapN
  | andB | orB | orD | orC | multi | multiA =>
    unfold computeType at hck
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tW, tz, to, tn, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk,
      tGHIJ, tGHIJK] at hck
  | thresh =>
    unfold computeType at hck
    have h0 := threshTypeAux_bit2_false k nSubs subTypes true true 0 0 tk 0 (by decide)
    rw [h0] at hck
    exact absurd hck (by decide)
  | andV =>
    unfold computeType at hck ⊢
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tz, to, tn, tu, tf, ts, tm, tx, tg, th, ti, tj, tk,
      tBKV, tGHIJ] at hck
    have hys : has y ts = true := hy ((has_tK_bit y).mpr hck.2)
    have hysb : y.toBitVec[11] = true := (has_ts_bit y).mp hys
    simp [UInt32.toBitVec_or, UInt32.toBitVec_and, ts, hysb]
  | orI =>
    unfold computeType at hck ⊢
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tz, to, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk,
      tGHIJ] at hck
    have hxsb : x.toBitVec[11] = true := (has_ts_bit x).mp (hx ((has_tK_bit x).mpr hck.1))
    have hysb : y.toBitVec[11] = true := (has_ts_bit y).mp (hy ((has_tK_bit y).mpr hck.2))
    simp [UInt32.toBitVec_or, UInt32.toBitVec_and, ts, hxsb, hysb]
  | andOr =>
    unfold computeType at hck ⊢
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tz, to, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk,
      tBKV, tGHIJ] at hck
    have hysb : y.toBitVec[11] = true := (has_ts_bit y).mp (hy ((has_tK_bit y).mpr hck.2.1))
    have hzsb : z.toBitVec[11] = true := (has_ts_bit z).mp (hz ((has_tK_bit z).mpr hck.2.2))
    simp [UInt32.toBitVec_or, UInt32.toBitVec_and, ts, hysb, hzsb]

theorem calcType_wrapC_ts_implies_tK (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hs : has (calcType .wrapC x y z subTypes k nSubs ctx) ts = true) :
    has x tK = true := by
  unfold calcType at hs
  obtain ⟨hnb, _⟩ := sanitizeType_has_iff _ ts (by decide) hs
  by_cases hk : has x tK = true
  · exact hk
  · exfalso
    have hkf : has x tK = false := Bool.eq_false_iff.mpr hk
    have h0 : numBaseTypes (computeType .wrapC x y z subTypes k nSubs ctx) = 0 := by
      unfold numBaseTypes
      have hb : has (computeType .wrapC x y z subTypes k nSubs ctx) tB = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [has_tB_bit] at h
        unfold computeType at h
        simp [ifFlag_elem, hkf, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tB, tGHIJK, tg, th, ti, tj, tk, to, tn, td, tf, te, tm, tu, ts] at h
      have hv : has (computeType .wrapC x y z subTypes k nSubs ctx) tV = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [has_tV_bit] at h
        unfold computeType at h
        simp [ifFlag_elem, hkf, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tB, tGHIJK, tg, th, ti, tj, tk, to, tn, td, tf, te, tm, tu, ts] at h
      have htk : has (computeType .wrapC x y z subTypes k nSubs ctx) tK = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [has_tK_bit] at h
        unfold computeType at h
        simp [ifFlag_elem, hkf, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tB, tGHIJK, tg, th, ti, tj, tk, to, tn, td, tf, te, tm, tu, ts] at h
      have hw : has (computeType .wrapC x y z subTypes k nSubs ctx) tW = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        rw [has_tW_bit] at h
        unfold computeType at h
        simp [ifFlag_elem, hkf, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tB, tGHIJK, tg, th, ti, tj, tk, to, tn, td, tf, te, tm, tu, ts] at h
      rw [htk, hv, hb, hw]
      rfl
    exact hnb h0

theorem calcType_nosig_leaf_ts_false (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .just1 ∨ frag = .older ∨ frag = .after ∨
          frag = .sha256 ∨ frag = .ripemd160 ∨ frag = .hash256 ∨ frag = .hash160) :
    has (calcType frag x y z subTypes k nSubs ctx) ts = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  unfold calcType at hs
  obtain ⟨_, hcs⟩ := sanitizeType_has_iff _ ts (by decide) hs
  rw [has_ts_bit] at hcs
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold computeType at hcs
    simp [ifFlag_elem, UInt32.toBitVec_or, tB, tz, to, tn, td, tu, tf, tm, tx, tg, th, ti, tj, tk] at hcs

theorem calcType_wrap_ts_implies (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .wrapA ∨ frag = .wrapS ∨ frag = .wrapD ∨
          frag = .wrapV ∨ frag = .wrapJ ∨ frag = .wrapN)
    (hs : has (calcType frag x y z subTypes k nSubs ctx) ts = true) :
    has x ts = true := by
  unfold calcType at hs
  obtain ⟨_, hcs⟩ := sanitizeType_has_iff _ ts (by decide) hs
  rw [has_ts_bit] at hcs ⊢
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold computeType at hcs
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tW, tz, to, tn, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tGHIJK] at hcs
    exact hcs

theorem calcType_and_ts_implies (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .andV ∨ frag = .andB)
    (hs : has (calcType frag x y z subTypes k nSubs ctx) ts = true) :
    has x ts = true ∨ has y ts = true := by
  unfold calcType at hs
  obtain ⟨_, hcs⟩ := sanitizeType_has_iff _ ts (by decide) hs
  rw [has_ts_bit] at hcs
  rw [has_ts_bit, has_ts_bit]
  rcases hf with rfl | rfl <;>
  · unfold computeType at hcs
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tW, tz, to, tn, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tBKV, tGHIJ] at hcs
    exact hcs

theorem calcType_or_ts_implies (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .orB ∨ frag = .orD ∨ frag = .orC ∨ frag = .orI)
    (hs : has (calcType frag x y z subTypes k nSubs ctx) ts = true) :
    has x ts = true ∧ has y ts = true := by
  unfold calcType at hs
  obtain ⟨_, hcs⟩ := sanitizeType_has_iff _ ts (by decide) hs
  rw [has_ts_bit] at hcs
  rw [has_ts_bit, has_ts_bit]
  rcases hf with rfl | rfl | rfl | rfl <;>
  · unfold computeType at hcs
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tW, tz, to, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tGHIJ] at hcs
    exact hcs

theorem calcType_andOr_ts_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hs : has (calcType .andOr x y z subTypes k nSubs ctx) ts = true) :
    has z ts = true ∧ (has x ts = true ∨ has y ts = true) := by
  unfold calcType at hs
  obtain ⟨_, hcs⟩ := sanitizeType_has_iff _ ts (by decide) hs
  rw [has_ts_bit] at hcs
  rw [has_ts_bit, has_ts_bit, has_ts_bit]
  unfold computeType at hcs
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tV, tK, tz, to, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tBKV, tGHIJ] at hcs
  exact hcs

theorem calcType_thresh_ts_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hs : has (calcType .thresh x y z subTypes k nSubs ctx) ts = true) :
    countTs subTypes ≥ nSubs - k.toNat + 1 := by
  unfold calcType at hs
  obtain ⟨_, hcs⟩ := sanitizeType_has_iff _ ts (by decide) hs
  unfold computeType at hcs
  have h := threshTypeAux_ts_implies_count k nSubs subTypes true true 0 0 tk 0 (by decide) hcs
  omega

theorem has_tg_bit (e : MsType) : has e tg = true ↔ e.toBitVec[14] = true :=
  has_single_bit e 14 (by decide) tg (by decide)
theorem has_th_bit (e : MsType) : has e th = true ↔ e.toBitVec[15] = true :=
  has_single_bit e 15 (by decide) th (by decide)
theorem has_ti_bit (e : MsType) : has e ti = true ↔ e.toBitVec[16] = true :=
  has_single_bit e 16 (by decide) ti (by decide)
theorem has_tj_bit (e : MsType) : has e tj = true ↔ e.toBitVec[17] = true :=
  has_single_bit e 17 (by decide) tj (by decide)

theorem hasTimelockConflict_symm (x y : MsType) :
    hasTimelockConflict x y = hasTimelockConflict y x := by
  unfold hasTimelockConflict
  cases has x tg <;> cases has x th <;> cases has x ti <;> cases has x tj <;>
    cases has y tg <;> cases has y th <;> cases has y ti <;> cases has y tj <;> rfl

theorem hasTimelockConflict_false_iff (x y : MsType) :
    hasTimelockConflict x y = false ↔
      ¬(has x tg = true ∧ has y th = true) ∧
      ¬(has x th = true ∧ has y tg = true) ∧
      ¬(has x ti = true ∧ has y tj = true) ∧
      ¬(has x tj = true ∧ has y ti = true) := by
  unfold hasTimelockConflict
  cases has x tg <;> cases has x th <;> cases has x ti <;> cases has x tj <;>
    cases has y tg <;> cases has y th <;> cases has y ti <;> cases has y tj <;> decide

private theorem has_threshAcc_timelock_bits (accTl t : MsType) (okK : Bool) :
    let acc' := ((accTl ||| t) &&& tGHIJ) ||| ifFlag tk okK
    has acc' tg = (has accTl tg || has t tg) ∧
    has acc' th = (has accTl th || has t th) ∧
    has acc' ti = (has accTl ti || has t ti) ∧
    has acc' tj = (has accTl tj || has t tj) ∧
    has acc' tk = okK := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [has_tg_bit, Bool.or_eq_true, has_tg_bit, has_tg_bit]
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [has_th_bit, Bool.or_eq_true, has_th_bit, has_th_bit]
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [has_ti_bit, Bool.or_eq_true, has_ti_bit, has_ti_bit]
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [has_tj_bit, Bool.or_eq_true, has_tj_bit, has_tj_bit]
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]
  · apply Bool.eq_iff_iff.mpr
    rw [has_tk_bit]
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]

private theorem no_conflict_of_threshAcc (accTl t u : MsType) (okK : Bool)
    (h : hasTimelockConflict (((accTl ||| t) &&& tGHIJ) ||| ifFlag tk okK) u = false) :
    hasTimelockConflict accTl u = false ∧ hasTimelockConflict t u = false := by
  have hb := has_threshAcc_timelock_bits accTl t okK
  rw [hasTimelockConflict_false_iff] at h
  rw [hasTimelockConflict_false_iff, hasTimelockConflict_false_iff]
  rw [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1] at h
  simp only [Bool.or_eq_true] at h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩; exact h.1 ⟨Or.inl h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.2.1 ⟨Or.inl h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.2.2.1 ⟨Or.inl h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.2.2.2 ⟨Or.inl h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.1 ⟨Or.inr h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.2.1 ⟨Or.inr h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.2.2.1 ⟨Or.inr h1, h2⟩
  · rintro ⟨h1, h2⟩; exact h.2.2.2 ⟨Or.inr h1, h2⟩

theorem threshTypeAux_tk_spec (k : UInt32) (nSubs : Nat) :
    ∀ (l : List MsType) (allE allM : Bool) (args numS : Nat) (accTl : MsType) (i : Nat),
    has (threshTypeAux k nSubs l allE allM args numS accTl i) tk = true →
    has accTl tk = true ∧
    (∀ t ∈ l, has t tk = true) ∧
    (k > 1 → (∀ t ∈ l, hasTimelockConflict accTl t = false) ∧
      ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a ≠ b →
        hasTimelockConflict l[a] l[b] = false) := by
  intro l
  induction l with
  | nil =>
    intro allE allM args numS accTl i htk
    unfold threshTypeAux at htk
    rw [has_tk_bit] at htk
    simp [ifFlag_elem, UInt32.toBitVec_or, tB, td, tu, tz, to, te, tm, ts] at htk
    refine ⟨(has_tk_bit accTl).mpr htk, (fun _ h => nomatch h),
      fun _ => ⟨(fun _ h => nomatch h), fun _ _ ha _ _ => absurd ha (Nat.not_lt_zero _)⟩⟩
  | cons t rest ih =>
    intro allE allM args numS accTl i htk
    unfold threshTypeAux at htk
    dsimp only at htk
    by_cases hreq : !has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))
    · rw [hreq] at htk
      simp only [↓reduceIte] at htk
      exact absurd htk (by decide)
    · have hreqf : (!has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))) = false :=
        Bool.eq_false_iff.mpr hreq
      rw [hreqf] at htk
      simp only [Bool.false_eq_true, ↓reduceIte] at htk
      let okK := has (accTl &&& t) tk && (k ≤ 1 || !hasTimelockConflict accTl t)
      let accTl' := ((accTl ||| t) &&& tGHIJ) ||| ifFlag tk okK
      obtain ⟨hacc', hall_rest, hconf_rest⟩ := ih _ _ _ _ accTl' (i + 1) htk
      have hbits := has_threshAcc_timelock_bits accTl t okK
      have hok : okK = true := by
        rw [← hbits.2.2.2.2]
        exact hacc'
      have hok' : has (accTl &&& t) tk = true ∧ (k ≤ 1 || !hasTimelockConflict accTl t) = true := by
        simpa [okK, Bool.and_eq_true] using hok
      have hacc_t : has accTl tk = true ∧ has t tk = true := by
        have h1 := hok'.1
        rw [has_tk_bit] at h1
        simp only [UInt32.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at h1
        exact ⟨(has_tk_bit accTl).mpr h1.1, (has_tk_bit t).mpr h1.2⟩
      refine ⟨hacc_t.1, ?_, ?_⟩
      · intro u hu
        cases hu with
        | head => exact hacc_t.2
        | tail _ hmem => exact hall_rest u hmem
      · intro hk1
        obtain ⟨hacc'_rest, hpair_rest⟩ := hconf_rest hk1
        have hnotle : ¬(k ≤ 1) := by
          intro hle
          have h1 : k.toNat ≤ 1 := hle
          have h2 : 1 < k.toNat := hk1
          omega
        have hacc_t_nc : hasTimelockConflict accTl t = false := by
          have h2 := hok'.2
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h2
          rcases h2 with hle | hnc
          · exact absurd hle hnotle
          · exact hnc
        have hrest_nc : ∀ u ∈ rest, hasTimelockConflict accTl u = false ∧ hasTimelockConflict t u = false :=
          fun u hu => no_conflict_of_threshAcc accTl t u okK (hacc'_rest u hu)
        refine ⟨?_, ?_⟩
        · intro u hu
          cases hu with
          | head => exact hacc_t_nc
          | tail _ hmem => exact (hrest_nc u hmem).1
        · intro a b ha hb hne
          cases a with
          | zero =>
            cases b with
            | zero => exact absurd rfl hne
            | succ b' =>
              have hb' : b' < rest.length := Nat.lt_of_succ_lt_succ hb
              exact (hrest_nc rest[b'] (List.getElem_mem hb')).2
          | succ a' =>
            cases b with
            | zero =>
              have ha' : a' < rest.length := Nat.lt_of_succ_lt_succ ha
              rw [hasTimelockConflict_symm]
              exact (hrest_nc rest[a'] (List.getElem_mem ha')).2
            | succ b' =>
              have ha' : a' < rest.length := Nat.lt_of_succ_lt_succ ha
              have hb' : b' < rest.length := Nat.lt_of_succ_lt_succ hb
              exact hpair_rest a' b' ha' hb' (fun heq => hne (congrArg Nat.succ heq))

theorem threshTypeAux_reqs (k : UInt32) (nSubs : Nat) :
    ∀ (l : List MsType) (allE allM : Bool) (args numS : Nat) (accTl : MsType) (i : Nat),
    threshTypeAux k nSubs l allE allM args numS accTl i ≠ 0 →
    (i > 0 → ∀ t ∈ l, has t (tW ||| td ||| tu) = true) ∧
    (i = 0 → match l with
      | [] => True
      | t0 :: rest => has t0 (tB ||| td ||| tu) = true ∧ ∀ t ∈ rest, has t (tW ||| td ||| tu) = true) := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _ _ _ _
    exact ⟨(fun _ _ h => nomatch h), fun _ => trivial⟩
  | cons t rest ih =>
    intro allE allM args numS accTl i hne
    unfold threshTypeAux at hne
    dsimp only at hne
    by_cases hreq : !has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))
    · rw [hreq] at hne
      simp only [↓reduceIte] at hne
      exact absurd rfl hne
    · have hreqf : (!has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))) = false :=
        Bool.eq_false_iff.mpr hreq
      rw [hreqf] at hne
      simp only [Bool.false_eq_true, ↓reduceIte] at hne
      have hhas : has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu)) = true := by
        simpa [Bool.not_eq_false'] using hreqf
      have hrec := (ih _ _ _ _ _ (i + 1) hne).1 (Nat.succ_pos i)
      refine ⟨?_, ?_⟩
      · intro hi
        have hi0 : (i == 0) = false := by
          cases i with
          | zero => omega
          | succ _ => rfl
        rw [hi0] at hhas
        simp only [Bool.false_eq_true, ↓reduceIte] at hhas
        intro u hu
        cases hu with
        | head => exact hhas
        | tail _ hmem => exact hrec u hmem
      · intro hi0
        subst hi0
        simp only [beq_self_eq_true, ↓reduceIte] at hhas
        exact ⟨hhas, hrec⟩

theorem calcType_wrap_tk_implies (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .wrapA ∨ frag = .wrapS ∨ frag = .wrapC ∨ frag = .wrapD ∨
          frag = .wrapV ∨ frag = .wrapJ ∨ frag = .wrapN)
    (hk : has (calcType frag x y z subTypes k nSubs ctx) tk = true) :
    has x tk = true := by
  unfold calcType at hk
  obtain ⟨_, hck⟩ := sanitizeType_has_iff _ tk (by decide) hk
  rw [has_tk_bit] at hck ⊢
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold computeType at hck
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tW, tz, to, tn, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tGHIJK] at hck
    exact hck

theorem calcType_or_tk_implies (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .orB ∨ frag = .orD ∨ frag = .orC ∨ frag = .orI)
    (hk : has (calcType frag x y z subTypes k nSubs ctx) tk = true) :
    has x tk = true ∧ has y tk = true := by
  unfold calcType at hk
  obtain ⟨_, hck⟩ := sanitizeType_has_iff _ tk (by decide) hk
  rw [has_tk_bit] at hck
  rw [has_tk_bit, has_tk_bit]
  rcases hf with rfl | rfl | rfl | rfl <;>
  · unfold computeType at hck
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tW, tz, to, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tGHIJ] at hck
    exact hck

theorem calcType_andOr_tk_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hk : has (calcType .andOr x y z subTypes k nSubs ctx) tk = true) :
    has x tk = true ∧ has y tk = true ∧ has z tk = true ∧ hasTimelockConflict x y = false := by
  unfold calcType at hk
  obtain ⟨_, hck⟩ := sanitizeType_has_iff _ tk (by decide) hk
  rw [has_tk_bit] at hck
  unfold computeType at hck
  by_cases hcond : has (x &&& y &&& z) tk && !hasTimelockConflict x y
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
    have hxyz := hcond.1
    rw [has_tk_bit] at hxyz
    simp only [UInt32.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at hxyz
    exact ⟨(has_tk_bit x).mpr hxyz.1.1, (has_tk_bit y).mpr hxyz.1.2, (has_tk_bit z).mpr hxyz.2, hcond.2⟩
  · have hcf : (has (x &&& y &&& z) tk && !hasTimelockConflict x y) = false :=
      Bool.eq_false_iff.mpr hcond
    rw [hcf] at hck
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tBKV, tB, tK, tV, tz, to, td, tu, te, tf, ts, tm, tx, tGHIJ, tg, th, ti, tj] at hck

theorem calcType_non_B_frags_tB_false (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .pkK ∨ frag = .pkH ∨ frag = .wrapA ∨ frag = .wrapS ∨ frag = .wrapV ∨ frag = .orC) :
    has (calcType frag x y z subTypes k nSubs ctx) tB = false := by
  apply Bool.eq_false_iff.mpr
  intro hb
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · unfold computeType at hcb
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tV, tK, tW, tz, to, tn, td, tu, te, tf, ts, tm, tx, tg, th, ti, tj, tk, tGHIJ, tGHIJK] at hcb

theorem calcType_andV_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .andV x y z subTypes k nSubs ctx) tB = true) :
    has x tV = true ∧ has y tB = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hcb
  exact ⟨hcb.1, (has_tB_bit y).mpr hcb.2⟩

theorem calcType_andB_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .andB x y z subTypes k nSubs ctx) tB = true) :
    has x tB = true ∧ has y tW = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tW, tn, to, tz, te, td, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hcb
  exact ⟨(has_tB_bit x).mpr hcb.2, hcb.1⟩

theorem calcType_orD_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .orD x y z subTypes k nSubs ctx) tB = true) :
    has x (tB ||| td ||| tu) = true ∧ has y tB = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, td, tu, to, tz, tm, ts, tf, te, tx, tGHIJ, tg, th, ti, tj, tk] at hcb
  exact ⟨hcb.1, (has_tB_bit y).mpr hcb.2⟩

theorem calcType_wrapC_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .wrapC x y z subTypes k nSubs ctx) tB = true) :
    has x tK = true ∧
    has (calcType .wrapC x y z subTypes k nSubs ctx) tu = true ∧
    has (calcType .wrapC x y z subTypes k nSubs ctx) ts = true := by
  unfold calcType at hb ⊢
  obtain ⟨hnb, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  have hxk : has x tK = true := by
    rw [has_tB_bit] at hcb
    unfold computeType at hcb
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tGHIJK, tg, th, ti, tj, tk, to, tn, td, tf, te, tm, tu, ts] at hcb
    exact hcb
  have hbf : (numBaseTypes (computeType .wrapC x y z subTypes k nSubs ctx) == 0) = false := by
    simp [hnb]
  refine ⟨hxk, ?_, ?_⟩
  · unfold sanitizeType
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [has_tu_bit]
    unfold computeType
    simp [UInt32.toBitVec_or, tu]
  · unfold sanitizeType
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [has_ts_bit]
    unfold computeType
    simp [UInt32.toBitVec_or, ts]

theorem calcType_orB_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .orB x y z subTypes k nSubs ctx) tB = true) :
    has x (tB ||| td) = true ∧ has y (tW ||| td) = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tW, td, to, tz, tm, ts, te, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hcb
  exact hcb

theorem calcType_orI_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .orI x y z subTypes k nSubs ctx) tB = true) :
    has x tB = true ∧ has y tB = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tV, tK, td, to, tz, tm, ts, tf, te, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hcb
  exact ⟨(has_tB_bit x).mpr hcb.1, (has_tB_bit y).mpr hcb.2⟩

theorem calcType_andOr_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .andOr x y z subTypes k nSubs ctx) tB = true) :
    has x (tB ||| td ||| tu) = true ∧ has y tB = true ∧ has z tB = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tBKV, tB, tV, tK, td, to, tz, tm, ts, tf, te, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hcb
  exact ⟨hcb.1, (has_tB_bit y).mpr hcb.2.1, (has_tB_bit z).mpr hcb.2.2⟩

theorem calcType_wrapD_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .wrapD x y z subTypes k nSubs ctx) tB = true) :
    has x (tV ||| tz) = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tV, tz, to, tn, td, te, tf, tm, ts, tu, tx, tGHIJK, tg, th, ti, tj, tk] at hcb
  exact hcb

theorem calcType_wrapJ_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .wrapJ x y z subTypes k nSubs ctx) tB = true) :
    has x (tB ||| tn) = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tn, to, td, te, tf, tm, ts, tu, tx, tGHIJK, tg, th, ti, tj, tk] at hcb
  exact hcb

theorem calcType_wrapN_tB_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hb : has (calcType .wrapN x y z subTypes k nSubs ctx) tB = true) :
    has x tB = true := by
  unfold calcType at hb
  obtain ⟨_, hcb⟩ := sanitizeType_has_iff _ tB (by decide) hb
  rw [has_tB_bit] at hcb
  unfold computeType at hcb
  simp [UInt32.toBitVec_or, UInt32.toBitVec_and,
    tB, tz, to, tn, td, te, tf, tm, ts, tu, tx, tGHIJK, tg, th, ti, tj, tk] at hcb
  exact (has_tB_bit x).mpr hcb

private theorem threshTypeAux_bit13_false (k : UInt32) (nSubs : Nat)
    (l : List MsType) (allE allM : Bool) (args numS : Nat) (accTl : MsType) (i : Nat)
    (hacc : accTl.toBitVec[13] = false) :
    (threshTypeAux k nSubs l allE allM args numS accTl i).toBitVec[13] = false := by
  induction l generalizing allE allM args numS accTl i with
  | nil =>
    unfold threshTypeAux
    simp [ifFlag_elem, UInt32.toBitVec_or, tB, td, tu, tz, to, te, tm, ts, hacc]
  | cons t rest ih =>
    unfold threshTypeAux
    by_cases hreq : !has t (if i == 0 then (tB ||| td ||| tu) else (tW ||| td ||| tu))
    · simp only [hreq, ↓reduceIte]
      simp
    · simp only [hreq, Bool.false_eq_true, ↓reduceIte]
      apply ih
      simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and, tGHIJ, tg, th, ti, tj, tk]

theorem calcType_fusable_tx_false (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .sha256 ∨ frag = .ripemd160 ∨ frag = .hash256 ∨ frag = .hash160 ∨
          frag = .wrapC ∨ frag = .multi ∨ frag = .multiA ∨ frag = .thresh) :
    has (calcType frag x y z subTypes k nSubs ctx) tx = false := by
  apply Bool.eq_false_iff.mpr
  intro hx
  unfold calcType at hx
  obtain ⟨_, hcx⟩ := sanitizeType_has_iff _ tx (by decide) hx
  rw [has_tx_bit] at hcx
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · unfold computeType at hcx
    simp [tB, to, tn, tu, td, tm, tk] at hcx
  · unfold computeType at hcx
    simp [tB, to, tn, tu, td, tm, tk] at hcx
  · unfold computeType at hcx
    simp [tB, to, tn, tu, td, tm, tk] at hcx
  · unfold computeType at hcx
    simp [tB, to, tn, tu, td, tm, tk] at hcx
  · unfold computeType at hcx
    simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
      tB, tGHIJK, tg, th, ti, tj, tk, to, tn, td, tf, te, tm, tu, ts] at hcx
  · unfold computeType at hcx
    simp [tB, tn, tu, td, te, tm, ts, tk] at hcx
  · unfold computeType at hcx
    simp [tB, tu, td, te, tm, ts, tk] at hcx
  · unfold computeType at hcx
    have h0 := threshTypeAux_bit13_false k nSubs subTypes true true 0 0 tk 0 (by decide)
    rw [h0] at hcx
    exact absurd hcx (by decide)

theorem calcType_wrapS_tx_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hx : has (calcType .wrapS x y z subTypes k nSubs ctx) tx = true) :
    has x tx = true := by
  unfold calcType at hx
  obtain ⟨_, hcx⟩ := sanitizeType_has_iff _ tx (by decide) hx
  rw [has_tx_bit] at hcx ⊢
  unfold computeType at hcx
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tW, tGHIJK, tg, th, ti, tj, tk, tu, td, tf, te, tm, ts, tx] at hcx
  exact hcx

theorem calcType_andV_tx_implies (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hx : has (calcType .andV x y z subTypes k nSubs ctx) tx = true) :
    has y tx = true := by
  unfold calcType at hx
  obtain ⟨_, hcx⟩ := sanitizeType_has_iff _ tx (by decide) hx
  rw [has_tx_bit] at hcx ⊢
  unfold computeType at hcx
  simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
    tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at hcx
  exact hcx

theorem calcType_nonfusable_tx_true (frag : Fragment) (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hf : frag = .pkK ∨ frag = .pkH ∨ frag = .older ∨ frag = .after ∨
          frag = .just1 ∨ frag = .just0 ∨ frag = .wrapA ∨ frag = .wrapD ∨
          frag = .wrapV ∨ frag = .wrapJ ∨ frag = .wrapN ∨ frag = .andB ∨
          frag = .orB ∨ frag = .orD ∨ frag = .orC ∨ frag = .orI ∨ frag = .andOr)
    (hne : calcType frag x y z subTypes k nSubs ctx ≠ 0) :
    has (calcType frag x y z subTypes k nSubs ctx) tx = true := by
  unfold calcType sanitizeType at hne ⊢
  by_cases hbase : numBaseTypes (computeType frag x y z subTypes k nSubs ctx) == 0
  · simp [hbase] at hne
  · have hbf : (numBaseTypes (computeType frag x y z subTypes k nSubs ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [has_tx_bit]
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · unfold computeType
      simp [UInt32.toBitVec_or, tx]

theorem calcType_wrapS_ne_zero_tx_false (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hne : calcType .wrapS x y z subTypes k nSubs ctx ≠ 0)
    (hnx : has (calcType .wrapS x y z subTypes k nSubs ctx) tx = false) :
    x ≠ 0 ∧ has x tx = false := by
  unfold calcType sanitizeType at hne hnx
  by_cases hbase : numBaseTypes (computeType .wrapS x y z subTypes k nSubs ctx) == 0
  · simp [hbase] at hne
  · have hbf : (numBaseTypes (computeType .wrapS x y z subTypes k nSubs ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf] at hnx
    simp only [Bool.false_eq_true, ↓reduceIte] at hnx
    have hnb : numBaseTypes (computeType .wrapS x y z subTypes k nSubs ctx) ≠ 0 :=
      fun hz => hbase (beq_iff_eq.mpr hz)
    refine ⟨?_, ?_⟩
    · intro hx0
      subst hx0
      apply hnb
      dsimp only [computeType]
      decide
    · apply Bool.eq_false_iff.mpr
      intro hx
      have hxb := (has_tx_bit x).mp hx
      have hcx : has (computeType .wrapS x y z subTypes k nSubs ctx) tx = true := by
        rw [has_tx_bit]
        unfold computeType
        simp [UInt32.toBitVec_or, UInt32.toBitVec_and, tx, hxb]
      rw [hcx] at hnx
      exact Bool.noConfusion hnx

theorem calcType_andV_ne_zero_tx_false (x y z : MsType) (subTypes : List MsType)
    (k : UInt32) (nSubs : Nat) (ctx : MsContext)
    (hne : calcType .andV x y z subTypes k nSubs ctx ≠ 0)
    (hnx : has (calcType .andV x y z subTypes k nSubs ctx) tx = false) :
    y ≠ 0 ∧ has y tx = false := by
  unfold calcType sanitizeType at hne hnx
  by_cases hbase : numBaseTypes (computeType .andV x y z subTypes k nSubs ctx) == 0
  · simp [hbase] at hne
  · have hbf : (numBaseTypes (computeType .andV x y z subTypes k nSubs ctx) == 0) = false :=
      Bool.eq_false_iff.mpr hbase
    rw [hbf] at hnx
    simp only [Bool.false_eq_true, ↓reduceIte] at hnx
    have hnb : numBaseTypes (computeType .andV x y z subTypes k nSubs ctx) ≠ 0 :=
      fun hz => hbase (beq_iff_eq.mpr hz)
    refine ⟨?_, ?_⟩
    · intro hy0
      subst hy0
      apply hnb
      unfold numBaseTypes
      have hb : has (computeType .andV x 0 z subTypes k nSubs ctx) tB = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [has_tB_bit] at h; unfold computeType at h
        simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at h
      have hv : has (computeType .andV x 0 z subTypes k nSubs ctx) tV = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [has_tV_bit] at h; unfold computeType at h
        simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at h
      have hk : has (computeType .andV x 0 z subTypes k nSubs ctx) tK = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [has_tK_bit] at h; unfold computeType at h
        simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at h
      have hw : has (computeType .andV x 0 z subTypes k nSubs ctx) tW = false := by
        apply Bool.eq_false_iff.mpr; intro h; rw [has_tW_bit] at h; unfold computeType at h
        simp [ifFlag_elem, UInt32.toBitVec_or, UInt32.toBitVec_and,
          tBKV, tB, tK, tV, tn, to, tz, tm, ts, tf, tu, tx, tGHIJ, tg, th, ti, tj, tk] at h
      rw [hb, hv, hk, hw]; rfl
    · apply Bool.eq_false_iff.mpr
      intro hy
      have hyb := (has_tx_bit y).mp hy
      have hcy : has (computeType .andV x y z subTypes k nSubs ctx) tx = true := by
        rw [has_tx_bit]
        unfold computeType
        simp [UInt32.toBitVec_or, UInt32.toBitVec_and, tx, hyb]
      rw [hcy] at hnx
      exact Bool.noConfusion hnx

end Miniscript
