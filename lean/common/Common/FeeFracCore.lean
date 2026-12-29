import Common.FeeFrac

namespace Common

def InI64 (x : Int) : Prop := -2^63 ≤ x ∧ x < 2^63

def InI32 (x : Int) : Prop := -2^31 ≤ x ∧ x < 2^31

def FeeFrac.InRange (f : FeeFrac) : Prop := InI64 f.fee ∧ InI32 f.size

structure FeeFracC where
  fee : Int64
  size : Int32
  deriving DecidableEq, Repr

namespace FeeFracC

def toFeeFrac (a : FeeFracC) : FeeFrac := ⟨a.fee.toInt, a.size.toInt⟩

def ofFeeFrac (f : FeeFrac) : FeeFracC := ⟨Int64.ofInt f.fee, Int32.ofInt f.size⟩

def empty : FeeFracC := ⟨0, 0⟩

def make (f : Int64) (s : Int32) : FeeFracC := ⟨f, s⟩

def isEmpty (a : FeeFracC) : Bool := a.size == 0

def addAssign (self other : FeeFracC) : FeeFracC :=
  let self := { self with fee := self.fee + other.fee }
  { self with size := self.size + other.size }

def subAssign (self other : FeeFracC) : FeeFracC :=
  let self := { self with fee := self.fee - other.fee }
  { self with size := self.size - other.size }

def add (a b : FeeFracC) : FeeFracC := ⟨a.fee + b.fee, a.size + b.size⟩

def sub (a b : FeeFracC) : FeeFracC := ⟨a.fee - b.fee, a.size - b.size⟩

def beq (a b : FeeFracC) : Bool := a.fee == b.fee && a.size == b.size

def mul128 (a : Int64) (b : Int32) : Int := (a.toInt * b.toInt).bmod (2^128)

def boolToInt (b : Bool) : Int32 := if b then 1 else 0

def div128 (n : Int) (d : Int32) (roundDown : Bool) : Int64 :=
  let quot : Int64 := Int64.ofInt (n.tdiv d.toInt)
  let md : Int32 := Int32.ofInt (n.tmod d.toInt)
  quot + (boolToInt (decide (0 < md)) - boolToInt (md != 0 && roundDown)).toInt64

def ceilDiv (dividend divisor : UInt64) : UInt64 :=
  dividend / divisor + (if dividend % divisor != 0 then 1 else 0)

def evaluateFee (roundDown : Bool) (a : FeeFracC) (atSize : Int32) : Int64 :=
  if 0 ≤ a.fee ∧ a.fee < 0x200000000 then
    if roundDown then
      (a.fee.toUInt64 * atSize.toInt64.toUInt64 / a.size.toUInt32.toUInt64).toInt64
    else
      (ceilDiv (a.fee.toUInt64 * atSize.toInt64.toUInt64) a.size.toUInt32.toUInt64).toInt64
  else
    div128 (mul128 a.fee atSize) a.size roundDown

def evaluateFeeDown (a : FeeFracC) (atSize : Int32) : Int64 := evaluateFee true a atSize

def evaluateFeeUp (a : FeeFracC) (atSize : Int32) : Int64 := evaluateFee false a atSize

def byRatioCmp (a b : FeeFracC) : Ordering :=
  compare (mul128 a.fee b.size) (mul128 b.fee a.size)

def byRatioNegSizeCmp (a b : FeeFracC) : Ordering :=
  match byRatioCmp a b with
  | .eq => compare b.size.toInt a.size.toInt
  | o => o

theorem bmod64_of_in {x : Int} (h : InI64 x) : x.bmod (2^64) = x := by
  unfold InI64 at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem bmod32_of_in {x : Int} (h : InI32 x) : x.bmod (2^32) = x := by
  unfold InI32 at h
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem inI64_toInt (x : Int64) : InI64 x.toInt := ⟨x.le_toInt, x.toInt_lt⟩

theorem inI32_toInt (x : Int32) : InI32 x.toInt := ⟨x.le_toInt, x.toInt_lt⟩

theorem toFeeFrac_inRange (a : FeeFracC) : a.toFeeFrac.InRange :=
  ⟨inI64_toInt a.fee, inI32_toInt a.size⟩

theorem toFeeFrac_injective {a b : FeeFracC} (h : a.toFeeFrac = b.toFeeFrac) : a = b := by
  cases a; cases b
  simp only [toFeeFrac, FeeFrac.mk.injEq] at h
  rw [Int64.toInt_inj.1 h.1, Int32.toInt_inj.1 h.2]

theorem toFeeFrac_ofFeeFrac {f : FeeFrac} (h : f.InRange) : (ofFeeFrac f).toFeeFrac = f := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  simp only [ofFeeFrac, toFeeFrac, Int64.toInt_ofInt_of_le h1 h2, Int32.toInt_ofInt_of_le h3 h4]

theorem ofFeeFrac_toFeeFrac (a : FeeFracC) : ofFeeFrac a.toFeeFrac = a :=
  toFeeFrac_injective (toFeeFrac_ofFeeFrac (toFeeFrac_inRange a))

theorem empty_toFeeFrac : empty.toFeeFrac = FeeFrac.empty := by
  simp [empty, toFeeFrac, FeeFrac.empty]

theorem make_toFeeFrac (f : Int64) (s : Int32) : (make f s).toFeeFrac = ⟨f.toInt, s.toInt⟩ := rfl

theorem isEmpty_eq (a : FeeFracC) : a.isEmpty = a.toFeeFrac.isEmpty := by
  unfold isEmpty FeeFrac.isEmpty toFeeFrac
  have : (a.size = 0) ↔ (a.size.toInt = 0) := by
    rw [← Int32.toInt_zero]; exact Int32.toInt_inj.symm
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact this

theorem empty_isEmpty : empty.isEmpty = true := by decide

theorem beq_eq (a b : FeeFracC) : a.beq b = decide (a.toFeeFrac = b.toFeeFrac) := by
  unfold beq toFeeFrac
  by_cases h1 : a.fee = b.fee <;> by_cases h2 : a.size = b.size <;>
    simp [h1, h2, Int64.toInt_inj, Int32.toInt_inj]

theorem beq_iff (a b : FeeFracC) : a.beq b = true ↔ a = b := by
  rw [beq_eq]
  exact ⟨fun h => toFeeFrac_injective (of_decide_eq_true h), fun h => by simp [h]⟩

theorem add_toFeeFrac (a b : FeeFracC) : (add a b).toFeeFrac =
    ⟨(a.fee.toInt + b.fee.toInt).bmod (2^64), (a.size.toInt + b.size.toInt).bmod (2^32)⟩ := by
  simp [add, toFeeFrac]

theorem sub_toFeeFrac (a b : FeeFracC) : (sub a b).toFeeFrac =
    ⟨(a.fee.toInt - b.fee.toInt).bmod (2^64), (a.size.toInt - b.size.toInt).bmod (2^32)⟩ := by
  simp [sub, toFeeFrac]

theorem addAssign_eq_add (a b : FeeFracC) : addAssign a b = add a b := rfl

theorem subAssign_eq_sub (a b : FeeFracC) : subAssign a b = sub a b := rfl

theorem add_exact (a b : FeeFracC) (h : (a.toFeeFrac.add b.toFeeFrac).InRange) :
    (add a b).toFeeFrac = a.toFeeFrac.add b.toFeeFrac := by
  have h1 : InI64 (a.fee.toInt + b.fee.toInt) := h.1
  have h2 : InI32 (a.size.toInt + b.size.toInt) := h.2
  rw [add_toFeeFrac, bmod64_of_in h1, bmod32_of_in h2]; rfl

theorem sub_exact (a b : FeeFracC) (h : (a.toFeeFrac.sub b.toFeeFrac).InRange) :
    (sub a b).toFeeFrac = a.toFeeFrac.sub b.toFeeFrac := by
  have h1 : InI64 (a.fee.toInt - b.fee.toInt) := h.1
  have h2 : InI32 (a.size.toInt - b.size.toInt) := h.2
  rw [sub_toFeeFrac, bmod64_of_in h1, bmod32_of_in h2]; rfl

theorem addAssign_exact (a b : FeeFracC) (h : (a.toFeeFrac.add b.toFeeFrac).InRange) :
    (addAssign a b).toFeeFrac = a.toFeeFrac.add b.toFeeFrac := add_exact a b h

theorem subAssign_exact (a b : FeeFracC) (h : (a.toFeeFrac.sub b.toFeeFrac).InRange) :
    (subAssign a b).toFeeFrac = a.toFeeFrac.sub b.toFeeFrac := sub_exact a b h

theorem mul_bound (x : Int64) (y : Int32) :
    -2^94 ≤ x.toInt * y.toInt ∧ x.toInt * y.toInt ≤ 2^94 := by
  have hx1 := x.le_toInt
  have hx2 := x.toInt_lt
  have hy1 := y.le_toInt
  have hy2 := y.toInt_lt
  have hab : (x.toInt * y.toInt).natAbs ≤ 2^63 * 2^31 := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (by omega) (by omega)
  omega

theorem mul128_exact (x : Int64) (y : Int32) : mul128 x y = x.toInt * y.toInt := by
  have := mul_bound x y
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem byRatioCmp_eq (a b : FeeFracC) :
    byRatioCmp a b = feeRateCompare a.toFeeFrac b.toFeeFrac := by
  simp [byRatioCmp, feeRateCompare, mul128_exact, toFeeFrac]

theorem byRatioNegSizeCmp_eq (a b : FeeFracC) :
    byRatioNegSizeCmp a b = byRatioNegSizeCompare a.toFeeFrac b.toFeeFrac := by
  unfold byRatioNegSizeCmp byRatioNegSizeCompare
  rw [byRatioCmp_eq]; rfl

theorem floor_unique {n d q : Int} (hd : 0 < d) (h1 : q * d ≤ n) (h2 : n < q * d + d) :
    n / d = q := by
  have a1 : q ≤ n / d := (Int.le_ediv_iff_mul_le hd).2 h1
  have a2 : n / d < q + 1 := (Int.ediv_lt_iff_lt_mul hd).2 (by rw [Int.add_mul]; omega)
  omega

theorem ceil_unique {n d q : Int} (hd : 0 < d) (h1 : n ≤ q * d) (h2 : q * d < n + d) :
    -((-n) / d) = q := by
  have : (-n) / d = -q := floor_unique hd (by rw [Int.neg_mul]; omega) (by rw [Int.neg_mul]; omega)
  omega

theorem tdiv_tmod_facts (n d : Int) (hd : 0 < d) :
    d * n.tdiv d + n.tmod d = n ∧ -d < n.tmod d ∧ n.tmod d < d ∧
    (0 ≤ n → 0 ≤ n.tmod d ∧ 0 ≤ n.tdiv d) ∧ (n ≤ 0 → n.tmod d ≤ 0 ∧ n.tdiv d ≤ 0) := by
  refine ⟨Int.mul_tdiv_add_tmod n d, Int.lt_tmod_of_pos n hd, Int.tmod_lt_of_pos n hd,
    fun h => ⟨Int.tmod_nonneg d h, Int.tdiv_nonneg h (by omega)⟩, fun h => ?_⟩
  have e1 := Int.tmod_nonneg d (a := -n) (by omega)
  have e2 := Int.tdiv_nonneg (a := -n) (b := d) (by omega) (by omega)
  rw [Int.neg_tmod] at e1
  rw [Int.neg_tdiv] at e2
  omega

theorem floor_eq_tdiv (n d : Int) (hd : 0 < d) :
    n / d = n.tdiv d - (if n.tmod d < 0 then 1 else 0) := by
  obtain ⟨e, l1, l2, -, -⟩ := tdiv_tmod_facts n d hd
  have e' : n.tdiv d * d = n - n.tmod d := by rw [Int.mul_comm]; omega
  apply floor_unique hd
  · split
    · rw [Int.sub_mul, Int.one_mul]; omega
    · rw [Int.sub_zero]; omega
  · split
    · rw [Int.sub_mul, Int.one_mul]; omega
    · rw [Int.sub_zero]; omega

theorem ceil_eq_tdiv (n d : Int) (hd : 0 < d) :
    -((-n) / d) = n.tdiv d + (if 0 < n.tmod d then 1 else 0) := by
  obtain ⟨e, l1, l2, -, -⟩ := tdiv_tmod_facts n d hd
  have e' : n.tdiv d * d = n - n.tmod d := by rw [Int.mul_comm]; omega
  apply ceil_unique hd
  · split
    · rw [Int.add_mul, Int.one_mul]; omega
    · rw [Int.add_zero]; omega
  · split
    · rw [Int.add_mul, Int.one_mul]; omega
    · rw [Int.add_zero]; omega

theorem adj_toInt (p q : Bool) :
    (boolToInt p - boolToInt q).toInt64.toInt = (if p then 1 else 0) - (if q then 1 else 0) := by
  cases p <;> cases q <;> decide

theorem div128_toInt (n : Int) (d : Int32) (rd : Bool) (hd : 0 < d.toInt)
    (ht : InI64 (n.tdiv d.toInt))
    (hr : InI64 (n.tdiv d.toInt + (if 0 < n.tmod d.toInt then 1 else 0) -
      (if n.tmod d.toInt ≠ 0 ∧ rd = true then 1 else 0))) :
    (div128 n d rd).toInt = n.tdiv d.toInt + (if 0 < n.tmod d.toInt then 1 else 0) -
      (if n.tmod d.toInt ≠ 0 ∧ rd = true then 1 else 0) := by
  obtain ⟨-, l1, l2, -, -⟩ := tdiv_tmod_facts n d.toInt hd
  have hd2 := d.toInt_lt
  have hm : (Int32.ofInt (n.tmod d.toInt)).toInt = n.tmod d.toInt :=
    Int32.toInt_ofInt_of_le (by omega) (by omega)
  have hp : decide (0 < Int32.ofInt (n.tmod d.toInt)) = decide (0 < n.tmod d.toInt) := by
    rw [decide_eq_decide, Int32.lt_iff_toInt_lt, hm, Int32.toInt_zero]
  have hq : (Int32.ofInt (n.tmod d.toInt) != 0 && rd) =
      decide (n.tmod d.toInt ≠ 0 ∧ rd = true) := by
    have : (Int32.ofInt (n.tmod d.toInt) = 0) ↔ (n.tmod d.toInt = 0) := by
      rw [← Int32.toInt_inj, hm, Int32.toInt_zero]
    by_cases h0 : n.tmod d.toInt = 0 <;> cases rd <;> simp [h0, this]
  unfold div128
  simp only []
  rw [hp, hq, Int64.toInt_add, adj_toInt, Int64.toInt_ofInt_of_le ht.1 ht.2]
  have : ((if decide (0 < n.tmod d.toInt) = true then (1 : Int) else 0) -
      if decide (n.tmod d.toInt ≠ 0 ∧ rd = true) = true then 1 else 0) =
      ((if 0 < n.tmod d.toInt then 1 else 0) - if n.tmod d.toInt ≠ 0 ∧ rd = true then 1 else 0) := by
    simp only [decide_eq_true_eq]
  rw [this, ← Int.add_sub_assoc, bmod64_of_in hr]

theorem u64_toInt64_toInt (x : UInt64) (h : x.toNat < 2^63) : x.toInt64.toInt = x.toNat := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64,
    BitVec.toInt_eq_toNat_of_lt (by simp only [UInt64.toNat_toBitVec]; omega)]
  rfl

theorem i64_toUInt64_toNat (x : Int64) (h : 0 ≤ x.toInt) : (x.toUInt64.toNat : Int) = x.toInt := by
  rw [Int64.toNat_toUInt64_of_le (Int64.le_iff_toInt_le.2 (by rw [Int64.toInt_zero]; exact h))]
  show ((x.toInt.toNat : Nat) : Int) = x.toInt
  omega

theorem i32_toUInt32_toNat (x : Int32) (h : 0 ≤ x.toInt) : (x.toUInt32.toNat : Int) = x.toInt := by
  rw [Int32.toNat_toUInt32_of_le (Int32.le_iff_toInt_le.2 (by rw [Int32.toInt_zero]; exact h))]
  show ((x.toInt.toNat : Nat) : Int) = x.toInt
  omega

theorem fast_operands (a : FeeFracC) (atSize : Int32) (hs : 0 < a.size.toInt)
    (ha : 0 ≤ atSize.toInt) (hf0 : 0 ≤ a.fee.toInt) :
    (a.fee.toUInt64.toNat : Int) = a.fee.toInt ∧
    (atSize.toInt64.toUInt64.toNat : Int) = atSize.toInt ∧
    (a.size.toUInt32.toUInt64.toNat : Int) = a.size.toInt := by
  refine ⟨i64_toUInt64_toNat _ hf0, ?_, ?_⟩
  · rw [i64_toUInt64_toNat _ (by rw [Int32.toInt_toInt64]; exact ha), Int32.toInt_toInt64]
  · rw [UInt32.toNat_toUInt64, i32_toUInt32_toNat _ (by omega)]

theorem fast_mul_exact (a : FeeFracC) (atSize : Int32) (hs : 0 < a.size.toInt)
    (ha : 0 ≤ atSize.toInt) (hf0 : 0 ≤ a.fee.toInt) (hf1 : a.fee.toInt < 0x200000000) :
    ((a.fee.toUInt64 * atSize.toInt64.toUInt64).toNat : Int) = a.fee.toInt * atSize.toInt ∧
    a.fee.toInt * atSize.toInt < 2^64 := by
  obtain ⟨e1, e2, -⟩ := fast_operands a atSize hs ha hf0
  have hat := atSize.toInt_lt
  have hlt : a.fee.toUInt64.toNat * atSize.toInt64.toUInt64.toNat < 2^64 := by
    have : a.fee.toUInt64.toNat * atSize.toInt64.toUInt64.toNat ≤ (2^33 - 1) * (2^31 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt hlt, Int.natCast_mul, e1, e2]
  refine ⟨rfl, ?_⟩
  rw [← e1, ← e2, ← Int.natCast_mul]
  omega

theorem ceilDiv_toNat (P D : UInt64) (hD0 : 0 < D.toNat) :
    (ceilDiv P D).toNat = P.toNat / D.toNat + (if P.toNat % D.toNat = 0 then 0 else 1) := by
  have dm := Nat.div_add_mod P.toNat D.toNat
  have hPlt := P.toNat_lt
  have hmul : P.toNat / D.toNat ≤ D.toNat * (P.toNat / D.toNat) := Nat.le_mul_of_pos_left _ hD0
  have hmod : (P % D != 0) = !(decide (P.toNat % D.toNat = 0)) := by
    by_cases h : P % D = 0
    · have : P.toNat % D.toNat = 0 := by rw [← UInt64.toNat_mod, h]; rfl
      simp [h, this]
    · have : P.toNat % D.toNat ≠ 0 := by
        rw [← UInt64.toNat_mod]; exact fun e => h (UInt64.toNat_inj.1 (by rw [e]; rfl))
      simp [h, this]
  unfold ceilDiv
  rw [hmod]
  by_cases h0 : P.toNat % D.toNat = 0
  · simp only [h0, decide_true, Bool.not_true, ite_true]
    rw [UInt64.toNat_add, UInt64.toNat_div]
    simp only [Bool.false_eq_true, ite_false, UInt64.toNat_zero, Nat.add_zero]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [h0, decide_false, Bool.not_false, ite_true, ite_false]
    rw [UInt64.toNat_add, UInt64.toNat_div, UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)

theorem ceil_nat (x d : Nat) (hd : 0 < d) :
    -((-(x : Int)) / (d : Int)) = ((x / d + (if x % d = 0 then 0 else 1) : Nat) : Int) := by
  have dm := Nat.div_add_mod x d
  have ml := Nat.mod_lt x hd
  have : ((d * (x / d) : Nat) : Int) + ((x % d : Nat) : Int) = (x : Int) := by
    rw [← Int.natCast_add, dm]
  rw [Int.natCast_mul] at this
  apply ceil_unique (by omega)
  · split
    · rw [Int.natCast_add, Int.add_mul, Int.mul_comm]; simp only [Int.natCast_zero, Int.zero_mul]; omega
    · rw [Int.natCast_add, Int.add_mul, Int.mul_comm]; simp only [Int.natCast_one, Int.one_mul]; omega
  · split
    · rw [Int.natCast_add, Int.add_mul, Int.mul_comm]; simp only [Int.natCast_zero, Int.zero_mul]; omega
    · rw [Int.natCast_add, Int.add_mul, Int.mul_comm]; simp only [Int.natCast_one, Int.one_mul]; omega

theorem fast_cond_iff (a : FeeFracC) :
    (0 ≤ a.fee ∧ a.fee < 0x200000000) ↔ (0 ≤ a.fee.toInt ∧ a.fee.toInt < 0x200000000) := by
  rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  exact Iff.rfl

theorem slow_tdiv_fits (n d : Int) (hd : 0 < d) (rd : Bool)
    (hfit : InI64 (if rd then n / d else -((-n) / d))) : InI64 (n.tdiv d) := by
  obtain ⟨-, -, -, hpos, hneg⟩ := tdiv_tmod_facts n d hd
  cases rd
  · simp only [Bool.false_eq_true, ite_false] at hfit
    rw [ceil_eq_tdiv n d hd] at hfit
    unfold InI64 at *
    split at hfit
    · have : 0 ≤ n := by
        by_cases h : 0 ≤ n
        · exact h
        · have := (hneg (by omega)).1; omega
      have := (hpos this).2; omega
    · omega
  · simp only [ite_true] at hfit
    rw [floor_eq_tdiv n d hd] at hfit
    unfold InI64 at *
    split at hfit
    · have : n ≤ 0 := by
        by_cases h : n ≤ 0
        · exact h
        · have := (hpos (by omega)).1; omega
      have := (hneg this).2; omega
    · omega

theorem evaluateFee_correct (rd : Bool) (a : FeeFracC) (atSize : Int32)
    (hs : 0 < a.size.toInt) (ha : 0 ≤ atSize.toInt)
    (hfit : InI64 (if rd then a.toFeeFrac.evalFeeDown atSize.toInt
      else a.toFeeFrac.evalFeeUp atSize.toInt)) :
    (evaluateFee rd a atSize).toInt =
      if rd then a.toFeeFrac.evalFeeDown atSize.toInt else a.toFeeFrac.evalFeeUp atSize.toInt := by
  unfold evaluateFee
  simp only [FeeFrac.evalFeeDown, FeeFrac.evalFeeUp, toFeeFrac] at hfit ⊢
  split
  · rename_i hc
    rw [fast_cond_iff] at hc
    obtain ⟨-, -, e3⟩ := fast_operands a atSize hs ha hc.1
    obtain ⟨m1, -⟩ := fast_mul_exact a atSize hs ha hc.1 hc.2
    generalize hP : a.fee.toUInt64 * atSize.toInt64.toUInt64 = P at m1
    generalize hD : a.size.toUInt32.toUInt64 = D at e3
    have hD0 : 0 < D.toNat := by omega
    have hq : ((P / D).toNat : Int) = (a.fee.toInt * atSize.toInt) / a.size.toInt := by
      rw [UInt64.toNat_div, Int.natCast_ediv, m1, e3]
    cases rd
    · simp only [Bool.false_eq_true, ite_false] at hfit ⊢
      have hc' : ((ceilDiv P D).toNat : Int) = -((-(a.fee.toInt * atSize.toInt)) / a.size.toInt) := by
        rw [← m1, ← e3, ceilDiv_toNat P D hD0]
        exact (ceil_nat P.toNat D.toNat hD0).symm
      rw [← hc'] at hfit ⊢
      exact u64_toInt64_toInt _ (by unfold InI64 at hfit; omega)
    · simp only [ite_true] at hfit ⊢
      rw [← hq] at hfit ⊢
      exact u64_toInt64_toInt _ (by unfold InI64 at hfit; omega)
  · rw [mul128_exact]
    have hfit' : InI64 (if rd then (a.fee.toInt * atSize.toInt) / a.size.toInt
        else -((-(a.fee.toInt * atSize.toInt)) / a.size.toInt)) := hfit
    have ht := slow_tdiv_fits _ _ hs rd hfit'
    cases rd
    · simp only [Bool.false_eq_true, ite_false] at hfit ⊢
      rw [ceil_eq_tdiv _ _ hs] at hfit ⊢
      rw [div128_toInt _ _ _ hs ht (by simpa using hfit)]
      simp
    · simp only [ite_true] at hfit ⊢
      rw [floor_eq_tdiv _ _ hs] at hfit ⊢
      have key : (if 0 < (a.fee.toInt * atSize.toInt).tmod a.size.toInt then (1 : Int) else 0) -
          (if (a.fee.toInt * atSize.toInt).tmod a.size.toInt ≠ 0 ∧ true = true then 1 else 0) =
          -(if (a.fee.toInt * atSize.toInt).tmod a.size.toInt < 0 then 1 else 0) := by
        by_cases h1 : 0 < (a.fee.toInt * atSize.toInt).tmod a.size.toInt
        · have h2 : ¬ (a.fee.toInt * atSize.toInt).tmod a.size.toInt < 0 := by omega
          have h3 : (a.fee.toInt * atSize.toInt).tmod a.size.toInt ≠ 0 := by omega
          simp [h1, h2, h3]
        · by_cases h2 : (a.fee.toInt * atSize.toInt).tmod a.size.toInt < 0
          · have h3 : (a.fee.toInt * atSize.toInt).tmod a.size.toInt ≠ 0 := by omega
            simp [h1, h2, h3]
          · have h3 : (a.fee.toInt * atSize.toInt).tmod a.size.toInt = 0 := by omega
            simp [h3]
      have hr : InI64 ((a.fee.toInt * atSize.toInt).tdiv a.size.toInt +
          (if 0 < (a.fee.toInt * atSize.toInt).tmod a.size.toInt then 1 else 0) -
          (if (a.fee.toInt * atSize.toInt).tmod a.size.toInt ≠ 0 ∧ true = true then 1 else 0)) := by
        rw [Int.add_sub_assoc, key]; unfold InI64 at hfit ⊢; omega
      rw [div128_toInt _ _ _ hs ht hr, Int.add_sub_assoc, key]
      omega

theorem evaluateFeeDown_correct (a : FeeFracC) (atSize : Int32)
    (hs : 0 < a.size.toInt) (ha : 0 ≤ atSize.toInt)
    (hfit : InI64 (a.toFeeFrac.evalFeeDown atSize.toInt)) :
    (a.evaluateFeeDown atSize).toInt = a.toFeeFrac.evalFeeDown atSize.toInt :=
  evaluateFee_correct true a atSize hs ha hfit

theorem evaluateFeeUp_correct (a : FeeFracC) (atSize : Int32)
    (hs : 0 < a.size.toInt) (ha : 0 ≤ atSize.toInt)
    (hfit : InI64 (a.toFeeFrac.evalFeeUp atSize.toInt)) :
    (a.evaluateFeeUp atSize).toInt = a.toFeeFrac.evalFeeUp atSize.toInt :=
  evaluateFee_correct false a atSize hs ha hfit

theorem evalFee_between (f : FeeFrac) (atSize : Int) (hs : 0 < f.size) (ha : 0 ≤ atSize)
    (hle : atSize ≤ f.size) :
    min f.fee 0 ≤ f.evalFeeDown atSize ∧ f.evalFeeDown atSize ≤ max f.fee 0 ∧
    min f.fee 0 ≤ f.evalFeeUp atSize ∧ f.evalFeeUp atSize ≤ max f.fee 0 := by
  have hb : min f.fee 0 * f.size ≤ f.fee * atSize ∧ f.fee * atSize ≤ max f.fee 0 * f.size := by
    by_cases hf : 0 ≤ f.fee
    · rw [Int.min_eq_right hf, Int.max_eq_left hf, Int.zero_mul]
      exact ⟨Int.mul_nonneg hf ha, Int.mul_le_mul_of_nonneg_left hle hf⟩
    · have hf' : f.fee ≤ 0 := by omega
      rw [Int.min_eq_left hf', Int.max_eq_right hf', Int.zero_mul]
      exact ⟨Int.mul_le_mul_of_nonpos_left hf' hle, Int.mul_nonpos_of_nonpos_of_nonneg hf' ha⟩
  unfold FeeFrac.evalFeeDown FeeFrac.evalFeeUp
  refine ⟨(Int.le_ediv_iff_mul_le hs).2 hb.1, ?_, ?_, ?_⟩
  · have : (f.fee * atSize) / f.size < max f.fee 0 + 1 :=
      (Int.ediv_lt_iff_lt_mul hs).2 (by rw [Int.add_mul, Int.one_mul]; omega)
    omega
  · have : (-(f.fee * atSize)) / f.size < -(min f.fee 0) + 1 :=
      (Int.ediv_lt_iff_lt_mul hs).2 (by rw [Int.add_mul, Int.one_mul, Int.neg_mul]; omega)
    omega
  · have : -(max f.fee 0) ≤ (-(f.fee * atSize)) / f.size :=
      (Int.le_ediv_iff_mul_le hs).2 (by rw [Int.neg_mul]; omega)
    omega

theorem evalFee_fits (a : FeeFracC) (atSize : Int32) (hs : 0 < a.size.toInt)
    (ha : 0 ≤ atSize.toInt) (hle : atSize.toInt ≤ a.size.toInt) :
    InI64 (a.toFeeFrac.evalFeeDown atSize.toInt) ∧ InI64 (a.toFeeFrac.evalFeeUp atSize.toInt) := by
  have := evalFee_between a.toFeeFrac atSize.toInt hs ha hle
  have h1 := a.fee.le_toInt
  have h2 := a.fee.toInt_lt
  have e : a.toFeeFrac.fee = a.fee.toInt := rfl
  rw [e] at this
  unfold InI64
  omega

theorem evaluateFeeDown_of_le (a : FeeFracC) (atSize : Int32) (hs : 0 < a.size.toInt)
    (ha : 0 ≤ atSize.toInt) (hle : atSize.toInt ≤ a.size.toInt) :
    (a.evaluateFeeDown atSize).toInt = a.toFeeFrac.evalFeeDown atSize.toInt :=
  evaluateFeeDown_correct a atSize hs ha (evalFee_fits a atSize hs ha hle).1

theorem evaluateFeeUp_of_le (a : FeeFracC) (atSize : Int32) (hs : 0 < a.size.toInt)
    (ha : 0 ≤ atSize.toInt) (hle : atSize.toInt ≤ a.size.toInt) :
    (a.evaluateFeeUp atSize).toInt = a.toFeeFrac.evalFeeUp atSize.toInt :=
  evaluateFeeUp_correct a atSize hs ha (evalFee_fits a atSize hs ha hle).2

def sum (xs : List FeeFracC) : FeeFracC := xs.foldl add empty

theorem foldl_add_exact (acc : FeeFracC) (xs : List FeeFracC)
    (h : ∀ k, k ≤ xs.length →
      (((xs.take k).map toFeeFrac).foldl FeeFrac.add acc.toFeeFrac).InRange) :
    (xs.foldl add acc).toFeeFrac = (xs.map toFeeFrac).foldl FeeFrac.add acc.toFeeFrac := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have h1 := h 1 (by simp)
    simp only [List.take, List.map, List.foldl] at h1
    have e : (add acc x).toFeeFrac = acc.toFeeFrac.add x.toFeeFrac := add_exact acc x h1
    simp only [List.foldl, List.map]
    rw [ih (add acc x), e]
    intro k hk
    have := h (k + 1) (by simp; omega)
    simpa [List.take, List.map, List.foldl, e] using this

theorem foldl_add_fields (acc : FeeFrac) (l : List FeeFrac) :
    l.foldl FeeFrac.add acc =
      ⟨acc.fee + (l.map (·.fee)).sum, acc.size + (l.map (·.size)).sum⟩ := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl, List.map, List.sum_cons]
    rw [ih]
    simp only [FeeFrac.add, Int.add_assoc]

theorem sublist_sum_le {α : Type} (g : α → Int) {ys xs : List α} (h : ys.Sublist xs)
    (hn : ∀ x ∈ xs, 0 ≤ g x) : 0 ≤ (ys.map g).sum ∧ (ys.map g).sum ≤ (xs.map g).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih =>
    have := ih (fun x hx => hn x (List.mem_cons_of_mem a hx))
    have := hn a List.mem_cons_self
    simp only [List.map, List.sum_cons]
    omega
  | cons_cons a _ ih =>
    have := ih (fun x hx => hn x (List.mem_cons_of_mem a hx))
    have := hn a List.mem_cons_self
    simp only [List.map, List.sum_cons]
    omega

theorem sum_sublist_exact (xs : List FeeFracC)
    (hn : ∀ x ∈ xs, 0 ≤ x.fee.toInt ∧ 0 ≤ x.size.toInt)
    (hfee : (xs.map (·.fee.toInt)).sum < 2^63) (hsize : (xs.map (·.size.toInt)).sum < 2^31)
    (ys : List FeeFracC) (hys : ys.Sublist xs) :
    (sum ys).toFeeFrac = (ys.map toFeeFrac).foldl FeeFrac.add FeeFrac.empty := by
  unfold sum
  rw [foldl_add_exact empty ys, empty_toFeeFrac]
  · intro k _
    rw [empty_toFeeFrac, foldl_add_fields]
    have hs : (ys.take k).Sublist xs := (List.take_sublist k ys).trans hys
    have b1 := sublist_sum_le (·.fee.toInt) hs (fun x hx => (hn x hx).1)
    have b2 := sublist_sum_le (·.size.toInt) hs (fun x hx => (hn x hx).2)
    simp only [List.map_map]
    rw [show ((fun x : FeeFrac => x.fee) ∘ toFeeFrac) = (fun x : FeeFracC => x.fee.toInt) from rfl,
      show ((fun x : FeeFrac => x.size) ∘ toFeeFrac) = (fun x : FeeFracC => x.size.toInt) from rfl]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [FeeFrac.empty, Int.zero_add] <;>
      (try rfl) <;> omega

end FeeFracC

end Common
