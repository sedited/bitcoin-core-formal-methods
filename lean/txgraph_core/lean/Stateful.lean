import Common.FeeFrac
import Common.ChunkLinearize
import Linearize

open Common
open Common.ChunkLinearize

namespace TxGraph

@[inline] def clearBitNat (m k : Nat) : Nat :=
  if m == 0 then 0 else if m.testBit k then m ^^^ (1 <<< k) else m

@[inline] def popcountU64 (x : UInt64) : Nat :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  ((x * (0x0101010101010101 : UInt64)) >>> 56).toNat

def popcountNat (n : Nat) : Nat :=
  if h0 : n = 0 then 0
  else if n = 1 then 1
  else (n % 2) + popcountNat (n / 2)
termination_by n

def foldU64Aux {α : Type} (base : Nat) (f : α → Nat → α) : Nat → UInt64 → α → α
  | 0, _, acc => acc
  | fuel + 1, x, acc =>
    if x == 0 then acc
    else
      let lsb := x &&& (0 - x)
      let bit := base + popcountU64 (lsb - 1)
      foldU64Aux base f fuel (x &&& (x - 1)) (f acc bit)

def foldNatAux {α : Type} (base : Nat) (f : α → Nat → α) (n : Nat) (acc : α) : α :=
  if h0 : n = 0 then acc
  else
    let acc' := if n % 2 == 1 then f acc base else acc
    foldNatAux (base + 1) f (n / 2) acc'
termination_by n

structure Mask128 where
  lo : UInt64
  hi : UInt64
  ext : Nat
  deriving DecidableEq, Repr, BEq

def Mask128.empty : Mask128 := ⟨0, 0, 0⟩

@[inline] def Mask128.singleton (k : Nat) : Mask128 :=
  if k < 64 then ⟨(1 : UInt64) <<< k.toUInt64, 0, 0⟩
  else if k < 128 then ⟨0, (1 : UInt64) <<< (k - 64).toUInt64, 0⟩
  else ⟨0, 0, 1 <<< (k - 128)⟩

@[inline] def Mask128.test (m : Mask128) (k : Nat) : Bool :=
  if k < 64 then (m.lo &&& ((1 : UInt64) <<< k.toUInt64)) != 0
  else if k < 128 then (m.hi &&& ((1 : UInt64) <<< (k - 64).toUInt64)) != 0
  else if m.ext == 0 then false else m.ext.testBit (k - 128)

@[inline] def Mask128.set (m : Mask128) (k : Nat) : Mask128 :=
  if k < 64 then ⟨m.lo ||| ((1 : UInt64) <<< k.toUInt64), m.hi, m.ext⟩
  else if k < 128 then ⟨m.lo, m.hi ||| ((1 : UInt64) <<< (k - 64).toUInt64), m.ext⟩
  else ⟨m.lo, m.hi, m.ext ||| (1 <<< (k - 128))⟩

@[inline] def Mask128.clear (m : Mask128) (k : Nat) : Mask128 :=
  if k < 64 then ⟨m.lo &&& ~~~((1 : UInt64) <<< k.toUInt64), m.hi, m.ext⟩
  else if k < 128 then ⟨m.lo, m.hi &&& ~~~((1 : UInt64) <<< (k - 64).toUInt64), m.ext⟩
  else ⟨m.lo, m.hi, clearBitNat m.ext (k - 128)⟩

@[inline] def Mask128.or (a b : Mask128) : Mask128 :=
  ⟨a.lo ||| b.lo, a.hi ||| b.hi,
    if a.ext == 0 then b.ext else if b.ext == 0 then a.ext else a.ext ||| b.ext⟩

@[inline] def Mask128.and (a b : Mask128) : Mask128 :=
  ⟨a.lo &&& b.lo, a.hi &&& b.hi,
    if a.ext == 0 || b.ext == 0 then 0 else a.ext &&& b.ext⟩

@[inline] def Mask128.diff (a b : Mask128) : Mask128 :=
  ⟨a.lo &&& ~~~b.lo, a.hi &&& ~~~b.hi,
    if a.ext == 0 then 0 else if b.ext == 0 then a.ext else a.ext ^^^ (a.ext &&& b.ext)⟩

@[inline] def Mask128.isEmpty (m : Mask128) : Bool :=
  m.lo == 0 && m.hi == 0 && m.ext == 0

@[inline] def Mask128.isSingleton (m : Mask128) (k : Nat) : Bool :=
  if k < 64 then m.lo == ((1 : UInt64) <<< k.toUInt64) && m.hi == 0 && m.ext == 0
  else if k < 128 then m.lo == 0 && m.hi == ((1 : UInt64) <<< (k - 64).toUInt64) && m.ext == 0
  else m.lo == 0 && m.hi == 0 && m.ext == (1 <<< (k - 128))

@[inline] def Mask128.isSubsetOf (a b : Mask128) : Bool :=
  (a.lo &&& b.lo) == a.lo && (a.hi &&& b.hi) == a.hi &&
  (a.ext == 0 || (a.ext &&& b.ext) == a.ext)

@[inline] def Mask128.overlaps (a b : Mask128) : Bool :=
  (a.lo &&& b.lo) != 0 || (a.hi &&& b.hi) != 0 ||
  (a.ext != 0 && b.ext != 0 && (a.ext &&& b.ext) != 0)

@[inline] def Mask128.popcount (m : Mask128) : Nat :=
  popcountU64 m.lo + popcountU64 m.hi + (if m.ext == 0 then 0 else popcountNat m.ext)

def Mask128.fold {α : Type} (m : Mask128) (init : α) (f : α → Nat → α) : α :=
  let a1 := foldU64Aux 0 f 64 m.lo init
  let a2 := foldU64Aux 64 f 64 m.hi a1
  if m.ext == 0 then a2 else foldNatAux 128 f m.ext a2

def Mask128.toList (m : Mask128) : List Nat :=
  (m.fold [] (fun acc k => k :: acc)).reverse

theorem nat_testBit_one_shiftLeft (k i : Nat) : (1 <<< k).testBit i = decide (i = k) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : i = k
  · subst h
    simp
  · by_cases hle : k ≤ i
    · have h1 : Nat.testBit 1 (i - k) = false := by
        cases hsub : i - k with
        | zero => omega
        | succ m =>
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ≤ 2 ^ (m + 1) := by
            have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
            rw [Nat.pow_succ]
            omega
          have hdiv : 1 / 2 ^ (m + 1) = 0 := Nat.div_eq_of_lt (by omega)
          rw [hdiv]
      simp [hle, h, h1]
    · simp [hle, h]

theorem testBit_clearBitNat (m k i : Nat) :
    (clearBitNat m k).testBit i = (decide (i ≠ k) && m.testBit i) := by
  unfold clearBitNat
  by_cases hm0 : m = 0
  · subst hm0
    simp
  · simp only [beq_iff_eq, hm0, ↓reduceIte]
    by_cases hm : m.testBit k = true
    · simp only [hm, ↓reduceIte, Nat.testBit_xor, nat_testBit_one_shiftLeft]
      by_cases h : i = k
      · subst h; simp [hm]
      · simp [h]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      by_cases h : i = k
      · subst h; simp [hm]
      · simp [h]

theorem u64_shiftOne_getLsbD (j i : Nat) (hj : j < 64) (hi : i < 64) :
    (((1 : UInt64) <<< j.toUInt64).toBitVec).getLsbD i = decide (i = j) := by
  have hmod : (j.toUInt64.toBitVec % 64#64).toNat = j := by
    simp [Nat.mod_eq_of_lt (by omega : j < 2 ^ 64), Nat.mod_eq_of_lt hj]
  rw [UInt64.toBitVec_shiftLeft]
  change (UInt64.toBitVec 1 <<< (j.toUInt64.toBitVec % 64#64).toNat).getLsbD i = decide (i = j)
  rw [hmod, BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i = j
  · subst h
    simp
  · by_cases hle : j ≤ i
    · have hpos : i - j ≠ 0 := by omega
      simp [h, hpos]
    · simp [hle, h]

theorem u64_test_eq_getLsbD (w : UInt64) (j : Nat) (hj : j < 64) :
    ((w &&& ((1 : UInt64) <<< j.toUInt64)) != 0) = w.toBitVec.getLsbD j := by
  cases hbit : w.toBitVec.getLsbD j with
  | false =>
    simp only [bne_iff_ne, ne_eq, Bool.eq_false_iff]
    intro hne
    apply hne
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_shiftOne_getLsbD j i hj hi]
    simp only [UInt64.toBitVec_zero, BitVec.getLsbD_zero]
    by_cases hij : i = j
    · subst hij; simp [hbit]
    · simp [hij]
  | true =>
    simp only [bne_iff_ne, ne_eq]
    intro heq
    have hbv := congrArg (fun x : UInt64 => x.toBitVec.getLsbD j) heq
    rw [UInt64.toBitVec_and, BitVec.getLsbD_and, u64_shiftOne_getLsbD j j hj hj, hbit] at hbv
    simp at hbv

theorem Mask128.test_empty (i : Nat) : Mask128.empty.test i = false := by
  unfold Mask128.empty Mask128.test
  split
  · simp
  · split <;> simp

theorem Mask128.test_singleton (k i : Nat) :
    (Mask128.singleton k).test i = decide (i = k) := by
  unfold Mask128.singleton Mask128.test
  by_cases hk1 : k < 64
  · simp only [hk1, ↓reduceIte]
    by_cases hi1 : i < 64
    · simp only [hi1, ↓reduceIte, u64_test_eq_getLsbD _ i hi1, u64_shiftOne_getLsbD k i hk1 hi1]
    · simp only [hi1, ↓reduceIte]
      by_cases hi2 : i < 128
      · simp only [hi2, ↓reduceIte, UInt64.zero_and, bne_self_eq_false]
        have : i ≠ k := by omega
        simp [this]
      · simp only [hi2, ↓reduceIte, beq_self_eq_true]
        have : i ≠ k := by omega
        simp [this]
  · by_cases hk2 : k < 128
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hi1 : i < 64
      · simp only [hi1, ↓reduceIte, UInt64.zero_and, bne_self_eq_false]
        have : i ≠ k := by omega
        simp [this]
      · by_cases hi2 : i < 128
        · simp only [hi1, hi2, ↓reduceIte, u64_test_eq_getLsbD _ (i - 64) (by omega),
            u64_shiftOne_getLsbD (k - 64) (i - 64) (by omega) (by omega)]
          by_cases h : i = k <;> simp [h] <;> omega
        · simp only [hi1, hi2, ↓reduceIte, beq_self_eq_true]
          have : i ≠ k := by omega
          simp [this]
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hi1 : i < 64
      · simp only [hi1, ↓reduceIte, UInt64.zero_and, bne_self_eq_false]
        have : i ≠ k := by omega
        simp [this]
      · by_cases hi2 : i < 128
        · simp only [hi1, hi2, ↓reduceIte, UInt64.zero_and, bne_self_eq_false]
          have : i ≠ k := by omega
          simp [this]
        · simp only [hi1, hi2, ↓reduceIte]
          have hne0 : (1 <<< (k - 128)) ≠ 0 := by
            intro h0
            have := congrArg (fun x => Nat.testBit x (k - 128)) h0
            rw [nat_testBit_one_shiftLeft] at this
            simp at this
          simp only [beq_iff_eq, hne0, ↓reduceIte, nat_testBit_one_shiftLeft]
          by_cases h : i = k <;> simp [h] <;> omega

theorem Mask128.test_set (m : Mask128) (k i : Nat) :
    (m.set k).test i = (m.test i || decide (i = k)) := by
  unfold Mask128.set Mask128.test
  by_cases hk1 : k < 64
  · simp only [hk1, ↓reduceIte]
    by_cases hi1 : i < 64
    · simp only [hi1, ↓reduceIte, u64_test_eq_getLsbD _ i hi1, UInt64.toBitVec_or,
        BitVec.getLsbD_or, u64_shiftOne_getLsbD k i hk1 hi1]
    · by_cases hi2 : i < 128
      · have : i ≠ k := by omega
        simp [hi1, hi2, this]
      · have : i ≠ k := by omega
        simp [hi1, hi2, this]
  · by_cases hk2 : k < 128
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hi1 : i < 64
      · have : i ≠ k := by omega
        simp [hi1, this]
      · by_cases hi2 : i < 128
        · simp only [hi1, hi2, ↓reduceIte, u64_test_eq_getLsbD _ (i - 64) (by omega),
            UInt64.toBitVec_or, BitVec.getLsbD_or,
            u64_shiftOne_getLsbD (k - 64) (i - 64) (by omega) (by omega)]
          by_cases h : i = k <;> simp [h] <;> omega
        · have : i ≠ k := by omega
          simp [hi1, hi2, this]
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hi1 : i < 64
      · have : i ≠ k := by omega
        simp [hi1, this]
      · by_cases hi2 : i < 128
        · have : i ≠ k := by omega
          simp [hi1, hi2, this]
        · simp only [hi1, hi2, ↓reduceIte]
          have hne0 : (m.ext ||| (1 <<< (k - 128))) ≠ 0 := by
            intro h0
            have := congrArg (fun x => Nat.testBit x (k - 128)) h0
            rw [Nat.testBit_or, nat_testBit_one_shiftLeft] at this
            simp at this
          simp only [beq_iff_eq, hne0, ↓reduceIte, Nat.testBit_or, nat_testBit_one_shiftLeft]
          by_cases hm0 : m.ext = 0
          · rw [hm0]
            by_cases h : i = k <;> simp [h] <;> omega
          · simp only [hm0, ↓reduceIte]
            by_cases h : i = k <;> simp [h] <;> omega

theorem Mask128.test_clear (m : Mask128) (k i : Nat) :
    (m.clear k).test i = (decide (i ≠ k) && m.test i) := by
  unfold Mask128.clear Mask128.test
  by_cases hk1 : k < 64
  · simp only [hk1, ↓reduceIte]
    by_cases hi1 : i < 64
    · simp only [hi1, ↓reduceIte, u64_test_eq_getLsbD _ i hi1, UInt64.toBitVec_and,
        UInt64.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not,
        decide_true, Bool.true_and, u64_shiftOne_getLsbD k i hk1 hi1]
      by_cases h : i = k <;> simp [h]
    · by_cases hi2 : i < 128
      · have : i ≠ k := by omega
        simp [hi1, hi2, this]
      · have : i ≠ k := by omega
        simp [hi1, hi2, this]
  · by_cases hk2 : k < 128
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hi1 : i < 64
      · have : i ≠ k := by omega
        simp [hi1, this]
      · by_cases hi2 : i < 128
        · have hi' : i - 64 < 64 := by omega
          simp only [hi1, hi2, ↓reduceIte, u64_test_eq_getLsbD _ (i - 64) hi',
            UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
            BitVec.getLsbD_not, hi', decide_true, Bool.true_and,
            u64_shiftOne_getLsbD (k - 64) (i - 64) (by omega) hi']
          by_cases h : i = k <;> simp [h] <;> omega
        · have : i ≠ k := by omega
          simp [hi1, hi2, this]
    · simp only [hk1, hk2, ↓reduceIte]
      by_cases hi1 : i < 64
      · have : i ≠ k := by omega
        simp [hi1, this]
      · by_cases hi2 : i < 128
        · have : i ≠ k := by omega
          simp [hi1, hi2, this]
        · simp only [hi1, hi2, ↓reduceIte]
          have h1 : (if (clearBitNat m.ext (k - 128) == 0) = true then false
              else (clearBitNat m.ext (k - 128)).testBit (i - 128))
              = (clearBitNat m.ext (k - 128)).testBit (i - 128) := by
            split
            · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0]; simp
            · rfl
          have h2 : (if (m.ext == 0) = true then false else m.ext.testBit (i - 128))
              = m.ext.testBit (i - 128) := by
            split
            · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0]; simp
            · rfl
          rw [h1, h2, testBit_clearBitNat]
          by_cases h : i = k <;> simp [h] <;> omega

theorem Mask128.test_or (a b : Mask128) (i : Nat) :
    (a.or b).test i = (a.test i || b.test i) := by
  unfold Mask128.or Mask128.test
  by_cases hi1 : i < 64
  · simp only [hi1, ↓reduceIte, u64_test_eq_getLsbD _ i hi1, UInt64.toBitVec_or, BitVec.getLsbD_or]
  · by_cases hi2 : i < 128
    · simp only [hi1, hi2, ↓reduceIte, u64_test_eq_getLsbD _ (i - 64) (by omega),
        UInt64.toBitVec_or, BitVec.getLsbD_or]
    · simp only [hi1, hi2, ↓reduceIte]
      have hzero : ∀ x : Nat, (if (x == 0) = true then false else x.testBit (i - 128)) = x.testBit (i - 128) := by
        intro x
        split
        · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0]; simp
        · rfl
      rw [hzero, hzero, hzero]
      by_cases ha : a.ext = 0
      · simp [ha]
      · by_cases hb : b.ext = 0
        · simp [ha, hb]
        · simp [ha, hb, Nat.testBit_or]

theorem Mask128.test_and (a b : Mask128) (i : Nat) :
    (a.and b).test i = (a.test i && b.test i) := by
  unfold Mask128.and Mask128.test
  by_cases hi1 : i < 64
  · simp only [hi1, ↓reduceIte, u64_test_eq_getLsbD _ i hi1, UInt64.toBitVec_and, BitVec.getLsbD_and]
  · by_cases hi2 : i < 128
    · simp only [hi1, hi2, ↓reduceIte, u64_test_eq_getLsbD _ (i - 64) (by omega),
        UInt64.toBitVec_and, BitVec.getLsbD_and]
    · simp only [hi1, hi2, ↓reduceIte]
      have hzero : ∀ x : Nat, (if (x == 0) = true then false else x.testBit (i - 128)) = x.testBit (i - 128) := by
        intro x
        split
        · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0]; simp
        · rfl
      rw [hzero, hzero, hzero]
      by_cases ha : a.ext = 0
      · simp [ha]
      · by_cases hb : b.ext = 0
        · simp [hb]
        · simp [ha, hb, Nat.testBit_and]

theorem Mask128.test_diff (a b : Mask128) (i : Nat) :
    (a.diff b).test i = (a.test i && !b.test i) := by
  unfold Mask128.diff Mask128.test
  by_cases hi1 : i < 64
  · simp only [hi1, ↓reduceIte, u64_test_eq_getLsbD _ i hi1, UInt64.toBitVec_and,
      UInt64.toBitVec_not, BitVec.getLsbD_and, BitVec.getLsbD_not, decide_true, Bool.true_and]
  · by_cases hi2 : i < 128
    · have hi' : i - 64 < 64 := by omega
      simp only [hi1, hi2, ↓reduceIte, u64_test_eq_getLsbD _ (i - 64) hi',
        UInt64.toBitVec_and, UInt64.toBitVec_not, BitVec.getLsbD_and,
        BitVec.getLsbD_not, hi', decide_true, Bool.true_and]
    · simp only [hi1, hi2, ↓reduceIte]
      have hzero : ∀ x : Nat, (if (x == 0) = true then false else x.testBit (i - 128)) = x.testBit (i - 128) := by
        intro x
        split
        · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0]; simp
        · rfl
      rw [hzero, hzero, hzero]
      by_cases ha : a.ext = 0
      · simp [ha]
      · by_cases hb : b.ext = 0
        · simp [ha, hb]
        · simp only [beq_iff_eq, ha, hb, ↓reduceIte, Nat.testBit_xor, Nat.testBit_and]
          cases a.ext.testBit (i - 128) <;> cases b.ext.testBit (i - 128) <;> rfl

theorem Mask128.eq_of_test_eq {a b : Mask128} (h : ∀ i, a.test i = b.test i) : a = b := by
  cases a with
  | mk alo ahi aext =>
    cases b with
    | mk blo bhi bext =>
      congr 1
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hti := h i
        simp only [Mask128.test, hi, ↓reduceIte, u64_test_eq_getLsbD _ i hi] at hti
        exact hti
      · apply UInt64.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        have hti := h (64 + i)
        have hge : ¬ (64 + i < 64) := by omega
        have hlt : 64 + i < 128 := by omega
        simp only [Mask128.test, hge, hlt, ↓reduceIte, show 64 + i - 64 = i by omega,
          u64_test_eq_getLsbD _ i hi] at hti
        exact hti
      · apply Nat.eq_of_testBit_eq
        intro i
        have hti := h (128 + i)
        have hge1 : ¬ (128 + i < 64) := by omega
        have hge2 : ¬ (128 + i < 128) := by omega
        simp only [Mask128.test, hge1, hge2, ↓reduceIte, show 128 + i - 128 = i by omega] at hti
        have hz : ∀ x : Nat, (if (x == 0) = true then false else x.testBit i) = x.testBit i := by
          intro x
          split
          · rename_i h0; simp only [beq_iff_eq] at h0; rw [h0]; simp
          · rfl
        rw [hz, hz] at hti
        exact hti

structure TxNode where
  id : Nat
  fr : FeeFrac
  anc : Mask128
  desc : Mask128
  deriving DecidableEq, Repr, BEq

structure LevelState where
  txs : List TxNode
  deriving DecidableEq, Repr, BEq

def LevelState.empty : LevelState := ⟨[]⟩

def LevelState.findNode (g : LevelState) (id : Nat) : Option TxNode :=
  g.txs.find? (fun n => n.id == id)

def LevelState.existsTx (g : LevelState) (id : Nat) : Bool :=
  (g.findNode id).isSome

def LevelState.txCount (g : LevelState) : Nat :=
  g.txs.length

def LevelState.feeOf (g : LevelState) (id : Nat) : FeeFrac :=
  match g.findNode id with
  | some n => n.fr
  | none => FeeFrac.empty

def LevelState.ancMask (g : LevelState) (id : Nat) : Mask128 :=
  match g.findNode id with
  | some n => n.anc
  | none => Mask128.empty

def LevelState.descMask (g : LevelState) (id : Nat) : Mask128 :=
  match g.findNode id with
  | some n => n.desc
  | none => Mask128.empty

def LevelState.sumAll (g : LevelState) : FeeFrac :=
  g.txs.foldl (fun acc n => FeeFrac.add acc n.fr) FeeFrac.empty

def LevelState.addTransaction (g : LevelState) (id : Nat) (fr : FeeFrac) : LevelState :=
  if g.existsTx id || decide (fr.size ≤ 0) then g
  else
    let b := Mask128.singleton id
    ⟨⟨id, fr, b, b⟩ :: g.txs⟩

def LevelState.removeTransaction (g : LevelState) (id : Nat) : LevelState :=
  ⟨(g.txs.filter (fun n => n.id != id)).map (fun n =>
    { n with anc := n.anc.clear id, desc := n.desc.clear id })⟩

def LevelState.removeMask (g : LevelState) (del : Mask128) : LevelState :=
  ⟨(g.txs.filter (fun n => !del.test n.id)).map (fun n =>
    { n with anc := n.anc.diff del, desc := n.desc.diff del })⟩

def LevelState.addDependency (g : LevelState) (p c : Nat) : LevelState :=
  match g.findNode p, g.findNode c with
  | some pn, some cn =>
    if p == c || pn.anc.test c || cn.anc.test p then g
    else
      let parAnc := pn.anc
      let chlDesc := cn.desc
      ⟨g.txs.map (fun n =>
        let newAnc := if chlDesc.test n.id then n.anc.or parAnc else n.anc
        let newDesc := if parAnc.test n.id then n.desc.or chlDesc else n.desc
        { n with anc := newAnc, desc := newDesc })⟩
  | _, _ => g

def LevelState.setTransactionFee (g : LevelState) (id : Nat) (fee : Int) : LevelState :=
  ⟨g.txs.map (fun n => if n.id == id then { n with fr := ⟨fee, n.fr.size⟩ } else n)⟩

def LevelState.canAddDep (g : LevelState) (p c : Nat) : Bool :=
  if p == c then true
  else match g.findNode p, g.findNode c with
  | some pn, some _ => !pn.anc.test c
  | _, _ => true

def expandCompLoop (g : LevelState) (fuel : Nat) (seen frontier : Mask128) : Mask128 :=
  match fuel with
  | 0 => seen
  | k + 1 =>
    if frontier.isEmpty then seen
    else
      let next := g.txs.foldl (fun acc n =>
        if frontier.test n.id then (acc.or n.anc).or n.desc else acc) seen
      let newFrontier := next.diff seen
      if newFrontier.isEmpty then next
      else expandCompLoop g k next newFrontier

def LevelState.clusterMaskOfNode (g : LevelState) (n : TxNode) : Mask128 :=
  if n.anc.isSingleton n.id && n.desc.isSingleton n.id then n.anc
  else
    let init := n.anc.or n.desc
    expandCompLoop g g.txs.length init (init.clear n.id)

def LevelState.clusterMask (g : LevelState) (id : Nat) : Mask128 :=
  match g.findNode id with
  | none => Mask128.empty
  | some n => g.clusterMaskOfNode n

def LevelState.componentsAux (g : LevelState) (visited : Mask128) : List TxNode → List Mask128
  | [] => []
  | n :: rest =>
    if visited.test n.id then g.componentsAux visited rest
    else
      let comp := g.clusterMaskOfNode n
      comp :: g.componentsAux (visited.or comp) rest

def LevelState.components (g : LevelState) : List Mask128 :=
  g.componentsAux Mask128.empty g.txs

def LevelState.maskCount (_g : LevelState) (m : Mask128) : Nat :=
  m.popcount

def LevelState.maskSize (g : LevelState) (m : Mask128) : Nat :=
  g.txs.foldl (fun acc n => if m.test n.id then acc + n.fr.size.toNat else acc) 0

def LevelState.isCompOversized (g : LevelState) (maxCount maxSize : Nat) (comp : Mask128) : Bool :=
  decide (g.maskCount comp > maxCount) || decide (g.maskSize comp > maxSize)

def LevelState.isOversizedAux (g : LevelState) (maxCount maxSize : Nat)
    (visited : Mask128) : List TxNode → Bool
  | [] => false
  | n :: rest =>
    if visited.test n.id then g.isOversizedAux maxCount maxSize visited rest
    else if n.anc.isSingleton n.id && n.desc.isSingleton n.id then
      if decide (1 > maxCount) || decide (n.fr.size.toNat > maxSize) then true
      else g.isOversizedAux maxCount maxSize (visited.set n.id) rest
    else
      let comp := g.clusterMaskOfNode n
      if g.isCompOversized maxCount maxSize comp then true
      else g.isOversizedAux maxCount maxSize (visited.or comp) rest

def LevelState.isOversized (g : LevelState) (maxCount maxSize : Nat) : Bool :=
  g.isOversizedAux maxCount maxSize Mask128.empty g.txs

def LevelState.isConnectedSubgraph (g : LevelState) (subMask : Mask128) : Bool :=
  match g.txs.find? (fun n => subMask.test n.id) with
  | none => true
  | some first =>
    let subNodes := g.txs.filter (fun n => subMask.test n.id)
    let subG : LevelState := ⟨subNodes.map (fun n =>
      { n with anc := n.anc.and subMask, desc := n.desc.and subMask })⟩
    let init := (first.anc.and subMask).or (first.desc.and subMask)
    let reached := expandCompLoop subG subNodes.length init (init.clear first.id)
    subNodes.all (fun n => reached.test n.id)

def LevelState.WellFormed (g : LevelState) : Prop :=
  (g.txs.map TxNode.id).Nodup ∧
  (∀ n ∈ g.txs, 0 < n.fr.size) ∧
  (∀ n ∈ g.txs, n.anc.test n.id = true ∧ n.desc.test n.id = true) ∧
  (∀ n ∈ g.txs, ∀ k, n.anc.test k = true → ∃ m ∈ g.txs, m.id = k) ∧
  (∀ n ∈ g.txs, ∀ k, n.desc.test k = true → ∃ m ∈ g.txs, m.id = k) ∧
  (∀ n ∈ g.txs, ∀ m ∈ g.txs, n.anc.test m.id = m.desc.test n.id) ∧
  (∀ n ∈ g.txs, ∀ m ∈ g.txs, n.anc.test m.id = true → m.anc.test n.id = true → n.id = m.id) ∧
  (∀ a ∈ g.txs, ∀ b ∈ g.txs, ∀ c ∈ g.txs,
    b.anc.test a.id = true → c.anc.test b.id = true → c.anc.test a.id = true)

theorem findNode_mem {g : LevelState} {id : Nat} {n : TxNode}
    (h : g.findNode id = some n) : n ∈ g.txs ∧ n.id = id := by
  unfold LevelState.findNode at h
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  simp only [beq_iff_eq] at h2
  exact ⟨h1, h2⟩

theorem findNode_none_iff {g : LevelState} {id : Nat} :
    g.findNode id = none ↔ ∀ n ∈ g.txs, n.id ≠ id := by
  unfold LevelState.findNode
  rw [List.find?_eq_none]
  constructor
  · intro h n hn heq
    exact h n hn (by simp [heq])
  · intro h n hn
    simp [h n hn]

theorem existsTx_false_iff {g : LevelState} {id : Nat} :
    g.existsTx id = false ↔ ∀ n ∈ g.txs, n.id ≠ id := by
  unfold LevelState.existsTx
  cases hf : g.findNode id with
  | none =>
    simp only [Option.isSome_none, true_iff]
    exact findNode_none_iff.mp hf
  | some n =>
    simp only [Option.isSome_some, Bool.true_eq_false, false_iff]
    have ⟨hn, hid⟩ := findNode_mem hf
    intro h
    exact h n hn hid

theorem LevelState.empty_wf : LevelState.empty.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [LevelState.empty]

theorem LevelState.addTransaction_wf (g : LevelState) (id : Nat) (fr : FeeFrac)
    (hwf : g.WellFormed) : (g.addTransaction id fr).WellFormed := by
  unfold LevelState.addTransaction
  split
  · exact hwf
  · rename_i hcond
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hcond
    have hfresh : ∀ n ∈ g.txs, n.id ≠ id :=
      existsTx_false_iff.mp (Bool.eq_false_iff.mpr hcond.1)
    have hpos : 0 < fr.size := by omega
    rcases hwf with ⟨hnd, hsz, hrefl, hancl, hdescl, hdual, hanti, htrans⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hxeq⟩
      exact hfresh x hx hxeq
    · intro n hn
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn'
      · exact hpos
      · exact hsz n hn'
    · intro n hn
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn'
      · simp [Mask128.test_singleton]
      · exact hrefl n hn'
    · intro n hn k hk
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn'
      · rw [Mask128.test_singleton] at hk
        simp only [decide_eq_true_eq] at hk
        subst hk
        exact ⟨⟨k, fr, Mask128.singleton k, Mask128.singleton k⟩, List.mem_cons_self, rfl⟩
      · rcases hancl n hn' k hk with ⟨m, hm, hmk⟩
        exact ⟨m, List.mem_cons_of_mem _ hm, hmk⟩
    · intro n hn k hk
      simp only [List.mem_cons] at hn
      rcases hn with rfl | hn'
      · rw [Mask128.test_singleton] at hk
        simp only [decide_eq_true_eq] at hk
        subst hk
        exact ⟨⟨k, fr, Mask128.singleton k, Mask128.singleton k⟩, List.mem_cons_self, rfl⟩
      · rcases hdescl n hn' k hk with ⟨m, hm, hmk⟩
        exact ⟨m, List.mem_cons_of_mem _ hm, hmk⟩
    · intro n hn m hm
      simp only [List.mem_cons] at hn hm
      rcases hn with rfl | hn' <;> rcases hm with rfl | hm'
      · simp [Mask128.test_singleton]
      · have hne : m.id ≠ id := hfresh m hm'
        have h1 : (Mask128.singleton id).test m.id = false := by
          rw [Mask128.test_singleton]; simp [hne]
        have h2 : m.desc.test id = false := by
          cases hd : m.desc.test id with
          | false => rfl
          | true =>
            rcases hdescl m hm' id hd with ⟨w, hw, hwid⟩
            exact False.elim (hfresh w hw hwid)
        rw [h1, h2]
      · have hne : n.id ≠ id := hfresh n hn'
        have h1 : (Mask128.singleton id).test n.id = false := by
          rw [Mask128.test_singleton]; simp [hne]
        have h2 : n.anc.test id = false := by
          cases ha : n.anc.test id with
          | false => rfl
          | true =>
            rcases hancl n hn' id ha with ⟨w, hw, hwid⟩
            exact False.elim (hfresh w hw hwid)
        rw [h2, h1]
      · exact hdual n hn' m hm'
    · intro n hn m hm h1 h2
      simp only [List.mem_cons] at hn hm
      rcases hn with rfl | hn' <;> rcases hm with rfl | hm'
      · rfl
      · rw [Mask128.test_singleton] at h1
        simp only [decide_eq_true_eq] at h1
        exact h1.symm
      · rw [Mask128.test_singleton] at h2
        simp only [decide_eq_true_eq] at h2
        exact h2
      · exact hanti n hn' m hm' h1 h2
    · intro a ha b hb c hc hab hbc
      simp only [List.mem_cons] at ha hb hc
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb' <;> rcases hc with rfl | hc'
      · simp [Mask128.test_singleton]
      · exact hbc
      · exfalso
        rcases hancl b hb' id hab with ⟨w, hw, hwid⟩
        exact hfresh w hw hwid
      · exfalso
        rcases hancl b hb' id hab with ⟨w, hw, hwid⟩
        exact hfresh w hw hwid
      · rw [Mask128.test_singleton] at hab
        simp only [decide_eq_true_eq] at hab
        exact False.elim (hfresh a ha' hab)
      · rw [Mask128.test_singleton] at hab
        simp only [decide_eq_true_eq] at hab
        exact False.elim (hfresh a ha' hab)
      · rw [Mask128.test_singleton] at hbc
        simp only [decide_eq_true_eq] at hbc
        exact False.elim (hfresh b hb' hbc)
      · exact htrans a ha' b hb' c hc' hab hbc

theorem nodup_filter_map {α β : Type} (f : α → β) (p : α → Bool) (xs : List α)
    (h : (xs.map f).Nodup) : ((xs.filter p).map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    simp only [List.filter_cons]
    cases hp : p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih h.2
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih h.2⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨y, hy, hyf⟩
      have hy' : y ∈ xs := (List.mem_filter.mp hy).1
      exact h.1 (List.mem_map.mpr ⟨y, hy', hyf⟩)

theorem LevelState.removeMask_wf (g : LevelState) (del : Mask128) (hwf : g.WellFormed) :
    (g.removeMask del).WellFormed := by
  rcases hwf with ⟨hnd, hsz, hrefl, hancl, hdescl, hdual, hanti, htrans⟩
  unfold LevelState.removeMask
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmap : ((g.txs.filter (fun n => !del.test n.id)).map
      (fun n => { n with anc := n.anc.diff del, desc := n.desc.diff del })).map TxNode.id
      = (g.txs.filter (fun n => !del.test n.id)).map TxNode.id := by
      rw [List.map_map]
      rfl
    rw [hmap]
    exact nodup_filter_map TxNode.id _ g.txs hnd
  · intro n hn
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    exact hsz x (List.mem_filter.mp hx).1
  · intro n hn
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    have ⟨hxmem, hxnd⟩ := List.mem_filter.mp hx
    have ⟨hxa, hxd⟩ := hrefl x hxmem
    simp only [Mask128.test_diff, hxa, hxd, hxnd, Bool.and_self, and_self]
  · intro n hn k hk
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    have ⟨hxmem, _⟩ := List.mem_filter.mp hx
    simp only [Mask128.test_diff, Bool.and_eq_true] at hk
    rcases hancl x hxmem k hk.1 with ⟨m, hm, hmk⟩
    refine ⟨{ m with anc := m.anc.diff del, desc := m.desc.diff del }, ?_, hmk⟩
    exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by rw [hmk]; exact hk.2⟩, rfl⟩
  · intro n hn k hk
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    have ⟨hxmem, _⟩ := List.mem_filter.mp hx
    simp only [Mask128.test_diff, Bool.and_eq_true] at hk
    rcases hdescl x hxmem k hk.1 with ⟨m, hm, hmk⟩
    refine ⟨{ m with anc := m.anc.diff del, desc := m.desc.diff del }, ?_, hmk⟩
    exact List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, by rw [hmk]; exact hk.2⟩, rfl⟩
  · intro n hn m hm
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
    have ⟨hxmem, hxnd⟩ := List.mem_filter.mp hx
    have ⟨hymem, hynd⟩ := List.mem_filter.mp hy
    simp only [Mask128.test_diff, hxnd, hynd, Bool.and_true]
    exact hdual x hxmem y hymem
  · intro n hn m hm h1 h2
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
    have ⟨hxmem, _⟩ := List.mem_filter.mp hx
    have ⟨hymem, _⟩ := List.mem_filter.mp hy
    simp only [Mask128.test_diff, Bool.and_eq_true] at h1 h2
    exact hanti x hxmem y hymem h1.1 h2.1
  · intro a ha b hb c hc hab hbc
    rcases List.mem_map.mp ha with ⟨xa, hxa, rfl⟩
    rcases List.mem_map.mp hb with ⟨xb, hxb, rfl⟩
    rcases List.mem_map.mp hc with ⟨xc, hxc, rfl⟩
    have ⟨hxam, hxand⟩ := List.mem_filter.mp hxa
    have ⟨hxbm, _⟩ := List.mem_filter.mp hxb
    have ⟨hxcm, _⟩ := List.mem_filter.mp hxc
    simp only [Mask128.test_diff, Bool.and_eq_true] at hab hbc ⊢
    exact ⟨htrans xa hxam xb hxbm xc hxcm hab.1 hbc.1, hxand⟩

theorem LevelState.removeTransaction_eq_removeMask (g : LevelState) (id : Nat) :
    g.removeTransaction id = g.removeMask (Mask128.singleton id) := by
  unfold LevelState.removeTransaction LevelState.removeMask
  congr 1
  have hfilt : g.txs.filter (fun n => n.id != id) =
      g.txs.filter (fun n => !(Mask128.singleton id).test n.id) := by
    congr 1
    funext n
    rw [Mask128.test_singleton]
    by_cases h : n.id = id <;> simp [h]
  rw [hfilt]
  apply List.map_congr_left
  intro n _
  congr 1
  · apply Mask128.eq_of_test_eq
    intro i
    rw [Mask128.test_clear, Mask128.test_diff, Mask128.test_singleton]
    by_cases h : i = id <;> simp [h]
  · apply Mask128.eq_of_test_eq
    intro i
    rw [Mask128.test_clear, Mask128.test_diff, Mask128.test_singleton]
    by_cases h : i = id <;> simp [h]

theorem LevelState.removeTransaction_wf (g : LevelState) (id : Nat) (hwf : g.WellFormed) :
    (g.removeTransaction id).WellFormed := by
  rw [LevelState.removeTransaction_eq_removeMask]
  exact g.removeMask_wf (Mask128.singleton id) hwf

theorem LevelState.setTransactionFee_wf (g : LevelState) (id : Nat) (fee : Int)
    (hwf : g.WellFormed) : (g.setTransactionFee id fee).WellFormed := by
  rcases hwf with ⟨hnd, hsz, hrefl, hancl, hdescl, hdual, hanti, htrans⟩
  unfold LevelState.setTransactionFee
  have hmem_id : ∀ x ∈ g.txs, (if x.id == id then { x with fr := ⟨fee, x.fr.size⟩ } else x).id = x.id := by
    intro x _; split <;> rfl
  have hmem_sz : ∀ x ∈ g.txs, (if x.id == id then { x with fr := ⟨fee, x.fr.size⟩ } else x).fr.size = x.fr.size := by
    intro x _; split <;> rfl
  have hmem_anc : ∀ x ∈ g.txs, (if x.id == id then { x with fr := ⟨fee, x.fr.size⟩ } else x).anc = x.anc := by
    intro x _; split <;> rfl
  have hmem_desc : ∀ x ∈ g.txs, (if x.id == id then { x with fr := ⟨fee, x.fr.size⟩ } else x).desc = x.desc := by
    intro x _; split <;> rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmap : (g.txs.map (fun n => if n.id == id then { n with fr := ⟨fee, n.fr.size⟩ } else n)).map TxNode.id
        = g.txs.map TxNode.id := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      exact hmem_id x hx
    rw [hmap]; exact hnd
  · intro n hn
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rw [hmem_sz x hx]; exact hsz x hx
  · intro n hn
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rw [hmem_id x hx, hmem_anc x hx, hmem_desc x hx]; exact hrefl x hx
  · intro n hn k hk
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rw [hmem_anc x hx] at hk
    rcases hancl x hx k hk with ⟨m, hm, hmk⟩
    exact ⟨if m.id == id then { m with fr := ⟨fee, m.fr.size⟩ } else m,
      List.mem_map.mpr ⟨m, hm, rfl⟩, by rw [hmem_id m hm]; exact hmk⟩
  · intro n hn k hk
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rw [hmem_desc x hx] at hk
    rcases hdescl x hx k hk with ⟨m, hm, hmk⟩
    exact ⟨if m.id == id then { m with fr := ⟨fee, m.fr.size⟩ } else m,
      List.mem_map.mpr ⟨m, hm, rfl⟩, by rw [hmem_id m hm]; exact hmk⟩
  · intro n hn m hm
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
    rw [hmem_id x hx, hmem_id y hy, hmem_anc x hx, hmem_desc y hy]
    exact hdual x hx y hy
  · intro n hn m hm h1 h2
    rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
    rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
    rw [hmem_anc x hx, hmem_id y hy] at h1
    rw [hmem_anc y hy, hmem_id x hx] at h2
    rw [hmem_id x hx, hmem_id y hy]
    exact hanti x hx y hy h1 h2
  · intro a ha b hb c hc hab hbc
    rcases List.mem_map.mp ha with ⟨xa, hxa, rfl⟩
    rcases List.mem_map.mp hb with ⟨xb, hxb, rfl⟩
    rcases List.mem_map.mp hc with ⟨xc, hxc, rfl⟩
    rw [hmem_anc xb hxb, hmem_id xa hxa] at hab
    rw [hmem_anc xc hxc, hmem_id xb hxb] at hbc
    rw [hmem_anc xc hxc, hmem_id xa hxa]
    exact htrans xa hxa xb hxb xc hxc hab hbc

theorem LevelState.addDependency_wf (g : LevelState) (p c : Nat) (hwf : g.WellFormed) :
    (g.addDependency p c).WellFormed := by
  unfold LevelState.addDependency
  cases hfp : g.findNode p with
  | none => exact hwf
  | some pn =>
    cases hfc : g.findNode c with
    | none => exact hwf
    | some cn =>
      dsimp only
      split
      · exact hwf
      · rename_i hcond
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hcond
        have hp_no_c : pn.anc.test c = false := Bool.eq_false_iff.mpr hcond.1.2
        have ⟨hpn_mem, _⟩ := findNode_mem hfp
        have ⟨hcn_mem, hcn_id⟩ := findNode_mem hfc
        rcases hwf with ⟨hnd, hsz, hrefl, hancl, hdescl, hdual, hanti, htrans⟩
        let upd := fun (n : TxNode) =>
          let newAnc := if cn.desc.test n.id then n.anc.or pn.anc else n.anc
          let newDesc := if pn.anc.test n.id then n.desc.or cn.desc else n.desc
          { n with anc := newAnc, desc := newDesc }
        have hanc_tb : ∀ n k, (upd n).anc.test k = (n.anc.test k || (cn.desc.test n.id && pn.anc.test k)) := by
          intro n k
          dsimp only [upd]
          cases cn.desc.test n.id <;> simp [Mask128.test_or]
        have hdesc_tb : ∀ n k, (upd n).desc.test k = (n.desc.test k || (pn.anc.test n.id && cn.desc.test k)) := by
          intro n k
          dsimp only [upd]
          cases pn.anc.test n.id <;> simp [Mask128.test_or]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have hmap : (g.txs.map upd).map TxNode.id = g.txs.map TxNode.id := by
            rw [List.map_map]; rfl
          rw [hmap]; exact hnd
        · intro n hn
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          exact hsz x hx
        · intro n hn
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          have ⟨ha, hd⟩ := hrefl x hx
          constructor
          · rw [show (upd x).id = x.id from rfl, hanc_tb, ha]; rfl
          · rw [show (upd x).id = x.id from rfl, hdesc_tb, hd]; rfl
        · intro n hn k hk
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          rw [hanc_tb] at hk
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
          rcases hk with hk1 | ⟨_, hk2⟩
          · rcases hancl x hx k hk1 with ⟨m, hm, hmk⟩
            exact ⟨upd m, List.mem_map.mpr ⟨m, hm, rfl⟩, hmk⟩
          · rcases hancl pn hpn_mem k hk2 with ⟨m, hm, hmk⟩
            exact ⟨upd m, List.mem_map.mpr ⟨m, hm, rfl⟩, hmk⟩
        · intro n hn k hk
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          rw [hdesc_tb] at hk
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hk
          rcases hk with hk1 | ⟨_, hk2⟩
          · rcases hdescl x hx k hk1 with ⟨m, hm, hmk⟩
            exact ⟨upd m, List.mem_map.mpr ⟨m, hm, rfl⟩, hmk⟩
          · rcases hdescl cn hcn_mem k hk2 with ⟨m, hm, hmk⟩
            exact ⟨upd m, List.mem_map.mpr ⟨m, hm, rfl⟩, hmk⟩
        · intro n hn m hm
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
          change (upd x).anc.test y.id = (upd y).desc.test x.id
          rw [hanc_tb, hdesc_tb, hdual x hx y hy, Bool.and_comm]
        · intro n hn m hm h1 h2
          rcases List.mem_map.mp hn with ⟨x, hx, rfl⟩
          rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
          change (upd x).anc.test y.id = true at h1
          change (upd y).anc.test x.id = true at h2
          change x.id = y.id
          rw [hanc_tb] at h1 h2
          simp only [Bool.or_eq_true, Bool.and_eq_true] at h1 h2
          rcases h1 with h1old | ⟨hx_cd, hy_pa⟩ <;> rcases h2 with h2old | ⟨hy_cd, hx_pa⟩
          · exact hanti x hx y hy h1old h2old
          · have hyc : y.anc.test cn.id = true := by
              rw [hdual y hy cn hcn_mem]; exact hy_cd
            have hxc : x.anc.test cn.id = true := htrans cn hcn_mem y hy x hx hyc h1old
            have hpc : pn.anc.test cn.id = true := htrans cn hcn_mem x hx pn hpn_mem hxc hx_pa
            rw [hcn_id, hp_no_c] at hpc
            exact absurd hpc (by decide)
          · have hxc : x.anc.test cn.id = true := by
              rw [hdual x hx cn hcn_mem]; exact hx_cd
            have hyc : y.anc.test cn.id = true := htrans cn hcn_mem x hx y hy hxc h2old
            have hpc : pn.anc.test cn.id = true := htrans cn hcn_mem y hy pn hpn_mem hyc hy_pa
            rw [hcn_id, hp_no_c] at hpc
            exact absurd hpc (by decide)
          · have hxc : x.anc.test cn.id = true := by
              rw [hdual x hx cn hcn_mem]; exact hx_cd
            have hpc : pn.anc.test cn.id = true := htrans cn hcn_mem x hx pn hpn_mem hxc hx_pa
            rw [hcn_id, hp_no_c] at hpc
            exact absurd hpc (by decide)
        · intro a ha b hb c' hc' hab hbc
          rcases List.mem_map.mp ha with ⟨xa, hxa, rfl⟩
          rcases List.mem_map.mp hb with ⟨xb, hxb, rfl⟩
          rcases List.mem_map.mp hc' with ⟨xc, hxc, rfl⟩
          change (upd xb).anc.test xa.id = true at hab
          change (upd xc).anc.test xb.id = true at hbc
          change (upd xc).anc.test xa.id = true
          rw [hanc_tb] at hab hbc ⊢
          simp only [Bool.or_eq_true, Bool.and_eq_true] at hab hbc ⊢
          rcases hab with hab1 | ⟨hxb_cd, hxa_pa⟩ <;> rcases hbc with hbc1 | ⟨hxc_cd, hxb_pa⟩
          · exact Or.inl (htrans xa hxa xb hxb xc hxc hab1 hbc1)
          · exact Or.inr ⟨hxc_cd, htrans xa hxa xb hxb pn hpn_mem hab1 hxb_pa⟩
          · have hxb_c : xb.anc.test cn.id = true := by
              rw [hdual xb hxb cn hcn_mem]; exact hxb_cd
            have hxc_c : xc.anc.test cn.id = true := htrans cn hcn_mem xb hxb xc hxc hxb_c hbc1
            have hxc_cd2 : cn.desc.test xc.id = true := by
              rw [← hdual xc hxc cn hcn_mem]; exact hxc_c
            exact Or.inr ⟨hxc_cd2, hxa_pa⟩
          · exact Or.inr ⟨hxc_cd, hxa_pa⟩

inductive SameCluster (g : LevelState) : Nat → Nat → Prop where
  | refl (u : Nat) : SameCluster g u u
  | step {u v w : Nat} : SameCluster g u v →
      (∃ x ∈ g.txs, ∃ y ∈ g.txs, x.id = v ∧ y.id = w ∧
        (x.anc.test y.id = true ∨ y.anc.test x.id = true)) →
      SameCluster g u w

theorem sameCluster_trans {g : LevelState} {u v w : Nat}
    (h1 : SameCluster g u v) (h2 : SameCluster g v w) : SameCluster g u w := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact SameCluster.step ih hstep

theorem sameCluster_symm {g : LevelState} {u v : Nat}
    (h : SameCluster g u v) : SameCluster g v u := by
  induction h with
  | refl => exact SameCluster.refl _
  | step hprev hstep ih =>
    rcases hstep with ⟨x, hx, y, hy, hxv, hyw, hrel⟩
    have hback : SameCluster g _ _ :=
      SameCluster.step (SameCluster.refl _) ⟨y, hy, x, hx, hyw, hxv, hrel.symm⟩
    exact sameCluster_trans hback ih

theorem anc_in_sameCluster {g : LevelState}
    {x y : TxNode} (hx : x ∈ g.txs) (hy : y ∈ g.txs) (hanc : x.anc.test y.id = true) :
    SameCluster g x.id y.id :=
  SameCluster.step (SameCluster.refl x.id) ⟨x, hx, y, hy, rfl, rfl, Or.inl hanc⟩

theorem desc_in_sameCluster {g : LevelState} (hwf : g.WellFormed)
    {x y : TxNode} (hx : x ∈ g.txs) (hy : y ∈ g.txs) (hdesc : x.desc.test y.id = true) :
    SameCluster g x.id y.id := by
  have hanc : y.anc.test x.id = true := by
    rw [hwf.2.2.2.2.2.1 y hy x hx]; exact hdesc
  exact SameCluster.step (SameCluster.refl x.id) ⟨x, hx, y, hy, rfl, rfl, Or.inr hanc⟩

structure TxGraphState where
  maxClusterCount : Nat
  maxClusterSize : Nat
  main : LevelState
  staging : Option LevelState
  mainOversizedSticky : Bool
  deriving DecidableEq, Repr, BEq

def TxGraphState.init (maxCount maxSize : Nat) : TxGraphState :=
  { maxClusterCount := maxCount
    maxClusterSize := maxSize
    main := LevelState.empty
    staging := none
    mainOversizedSticky := false }

def TxGraphState.haveStaging (s : TxGraphState) : Bool :=
  s.staging.isSome

def TxGraphState.topLevel (s : TxGraphState) : LevelState :=
  match s.staging with
  | some stg => stg
  | none => s.main

def TxGraphState.levelState (s : TxGraphState) (isTop : Bool) : LevelState :=
  if isTop then s.topLevel else s.main

def TxGraphState.isOversized (s : TxGraphState) (isTop : Bool) : Bool :=
  if isTop then
    match s.staging with
    | some stg => stg.isOversized s.maxClusterCount s.maxClusterSize
    | none => s.mainOversizedSticky || s.main.isOversized s.maxClusterCount s.maxClusterSize
  else
    s.mainOversizedSticky || s.main.isOversized s.maxClusterCount s.maxClusterSize

def TxGraphState.existsTx (s : TxGraphState) (isTop : Bool) (id : Nat) : Bool :=
  (s.levelState isTop).existsTx id

def TxGraphState.txCount (s : TxGraphState) (isTop : Bool) : Nat :=
  (s.levelState isTop).txCount

def TxGraphState.individualFeerate (s : TxGraphState) (id : Nat) : FeeFrac :=
  match s.main.findNode id with
  | some n => n.fr
  | none =>
    match s.staging with
    | some stg => stg.feeOf id
    | none => FeeFrac.empty

def TxGraphState.applyTop (s : TxGraphState) (f : LevelState → LevelState) : TxGraphState :=
  match s.staging with
  | some stg => { s with staging := some (f stg) }
  | none => { s with main := f s.main }

def TxGraphState.addTransaction (s : TxGraphState) (id : Nat) (fr : FeeFrac) : TxGraphState :=
  s.applyTop (fun g => g.addTransaction id fr)

def TxGraphState.removeTransaction (s : TxGraphState) (id : Nat) : TxGraphState :=
  s.applyTop (fun g => g.removeTransaction id)

def TxGraphState.removeMaskTop (s : TxGraphState) (del : Mask128) : TxGraphState :=
  s.applyTop (fun g => g.removeMask del)

def TxGraphState.addDependency (s : TxGraphState) (p c : Nat) : TxGraphState :=
  s.applyTop (fun g => g.addDependency p c)

def TxGraphState.setTransactionFee (s : TxGraphState) (id : Nat) (fee : Int) : TxGraphState :=
  { s with
    main := s.main.setTransactionFee id fee
    staging := s.staging.map (fun stg => stg.setTransactionFee id fee) }

def TxGraphState.destroyRef (s : TxGraphState) (id : Nat) : TxGraphState :=
  { s with
    main := s.main.removeTransaction id
    staging := s.staging.map (fun stg => stg.removeTransaction id) }

def TxGraphState.startStaging (s : TxGraphState) : TxGraphState :=
  match s.staging with
  | some _ => s
  | none =>
    { s with
      staging := some s.main
      mainOversizedSticky := s.main.isOversized s.maxClusterCount s.maxClusterSize }

def TxGraphState.abortStaging (s : TxGraphState) : TxGraphState :=
  match s.staging with
  | none => s
  | some _ =>
    { s with
      staging := none
      mainOversizedSticky := false }

def TxGraphState.commitStaging (s : TxGraphState) : TxGraphState :=
  match s.staging with
  | none => s
  | some stg =>
    { s with
      main := stg
      staging := none
      mainOversizedSticky := false }

def TxGraphState.WellFormed (s : TxGraphState) : Prop :=
  s.main.WellFormed ∧
  (∀ stg, s.staging = some stg → stg.WellFormed) ∧
  (s.staging = none → s.mainOversizedSticky = false)

theorem TxGraphState.init_wf (mc ms : Nat) : (TxGraphState.init mc ms).WellFormed :=
  ⟨LevelState.empty_wf, fun _ h => by simp [TxGraphState.init] at h, fun _ => rfl⟩

theorem TxGraphState.startStaging_wf (s : TxGraphState) (hwf : s.WellFormed) :
    s.startStaging.WellFormed := by
  unfold TxGraphState.startStaging
  cases h : s.staging with
  | some stg => exact hwf
  | none =>
    refine ⟨hwf.1, ?_, fun hnone => by simp at hnone⟩
    intro stg hstg
    simp only [Option.some.injEq] at hstg
    subst hstg
    exact hwf.1

theorem TxGraphState.abortStaging_wf (s : TxGraphState) (hwf : s.WellFormed) :
    s.abortStaging.WellFormed := by
  unfold TxGraphState.abortStaging
  cases h : s.staging with
  | none => exact hwf
  | some stg => exact ⟨hwf.1, fun _ hnone => by simp at hnone, fun _ => rfl⟩

theorem TxGraphState.commitStaging_wf (s : TxGraphState) (hwf : s.WellFormed) :
    s.commitStaging.WellFormed := by
  unfold TxGraphState.commitStaging
  cases h : s.staging with
  | none => exact hwf
  | some stg => exact ⟨hwf.2.1 stg h, fun _ hnone => by simp at hnone, fun _ => rfl⟩

theorem TxGraphState.applyTop_wf (s : TxGraphState) (f : LevelState → LevelState)
    (hf : ∀ g, g.WellFormed → (f g).WellFormed) (hwf : s.WellFormed) :
    (s.applyTop f).WellFormed := by
  unfold TxGraphState.applyTop
  cases h : s.staging with
  | none => exact ⟨hf s.main hwf.1, fun _ hs => by simp at hs, fun _ => hwf.2.2 h⟩
  | some stg =>
    refine ⟨hwf.1, ?_, fun hn => by simp at hn⟩
    intro stg' hstg'
    simp only [Option.some.injEq] at hstg'
    subst hstg'
    exact hf stg (hwf.2.1 stg h)

theorem TxGraphState.addTransaction_wf (s : TxGraphState) (id : Nat) (fr : FeeFrac)
    (hwf : s.WellFormed) : (s.addTransaction id fr).WellFormed :=
  s.applyTop_wf _ (fun g hg => g.addTransaction_wf id fr hg) hwf

theorem TxGraphState.removeTransaction_wf (s : TxGraphState) (id : Nat)
    (hwf : s.WellFormed) : (s.removeTransaction id).WellFormed :=
  s.applyTop_wf _ (fun g hg => g.removeTransaction_wf id hg) hwf

theorem TxGraphState.removeMaskTop_wf (s : TxGraphState) (del : Mask128)
    (hwf : s.WellFormed) : (s.removeMaskTop del).WellFormed :=
  s.applyTop_wf _ (fun g hg => g.removeMask_wf del hg) hwf

theorem TxGraphState.addDependency_wf (s : TxGraphState) (p c : Nat)
    (hwf : s.WellFormed) : (s.addDependency p c).WellFormed :=
  s.applyTop_wf _ (fun g hg => g.addDependency_wf p c hg) hwf

theorem TxGraphState.setTransactionFee_wf (s : TxGraphState) (id : Nat) (fee : Int)
    (hwf : s.WellFormed) : (s.setTransactionFee id fee).WellFormed := by
  unfold TxGraphState.setTransactionFee
  refine ⟨LevelState.setTransactionFee_wf s.main id fee hwf.1, ?_, ?_⟩
  · intro stg hstg
    cases hs : s.staging with
    | none => simp [hs] at hstg
    | some stg0 =>
      simp only [hs, Option.map_some, Option.some.injEq] at hstg
      subst hstg
      exact LevelState.setTransactionFee_wf stg0 id fee (hwf.2.1 stg0 hs)
  · intro hnone
    cases hs : s.staging with
    | none => exact hwf.2.2 hs
    | some stg0 => simp [hs] at hnone

theorem TxGraphState.destroyRef_wf (s : TxGraphState) (id : Nat)
    (hwf : s.WellFormed) : (s.destroyRef id).WellFormed := by
  unfold TxGraphState.destroyRef
  refine ⟨LevelState.removeTransaction_wf s.main id hwf.1, ?_, ?_⟩
  · intro stg hstg
    cases hs : s.staging with
    | none => simp [hs] at hstg
    | some stg0 =>
      simp only [hs, Option.map_some, Option.some.injEq] at hstg
      subst hstg
      exact LevelState.removeTransaction_wf stg0 id (hwf.2.1 stg0 hs)
  · intro hnone
    cases hs : s.staging with
    | none => exact hwf.2.2 hs
    | some stg0 => simp [hs] at hnone

inductive StagingOp where
  | addTx (id : Nat) (fr : FeeFrac)
  | remTx (id : Nat)
  | remMask (del : Mask128)
  | addDep (p c : Nat)

def TxGraphState.applyStagingOp (s : TxGraphState) : StagingOp → TxGraphState
  | .addTx id fr => s.addTransaction id fr
  | .remTx id => s.removeTransaction id
  | .remMask del => s.removeMaskTop del
  | .addDep p c => s.addDependency p c

def TxGraphState.applyStagingOps (s : TxGraphState) (ops : List StagingOp) : TxGraphState :=
  ops.foldl TxGraphState.applyStagingOp s

theorem applyStagingOp_preserves_main (s : TxGraphState) (op : StagingOp) (stg : LevelState)
    (hst : s.staging = some stg) :
    (s.applyStagingOp op).main = s.main ∧
    (s.applyStagingOp op).maxClusterCount = s.maxClusterCount ∧
    (s.applyStagingOp op).maxClusterSize = s.maxClusterSize ∧
    ∃ stg', (s.applyStagingOp op).staging = some stg' := by
  cases op <;> simp [TxGraphState.applyStagingOp, TxGraphState.addTransaction,
    TxGraphState.removeTransaction, TxGraphState.removeMaskTop, TxGraphState.addDependency,
    TxGraphState.applyTop, hst]

theorem applyStagingOps_preserves_main (s : TxGraphState) (ops : List StagingOp) (stg : LevelState)
    (hst : s.staging = some stg) :
    (s.applyStagingOps ops).main = s.main ∧
    (s.applyStagingOps ops).maxClusterCount = s.maxClusterCount ∧
    (s.applyStagingOps ops).maxClusterSize = s.maxClusterSize ∧
    ∃ stg', (s.applyStagingOps ops).staging = some stg' := by
  induction ops generalizing s stg with
  | nil => exact ⟨rfl, rfl, rfl, stg, hst⟩
  | cons op rest ih =>
    simp only [TxGraphState.applyStagingOps, List.foldl_cons]
    have ⟨hm, hmc, hms, stg1, hst1⟩ := applyStagingOp_preserves_main s op stg hst
    have ⟨hm2, hmc2, hms2, stg2, hst2⟩ := ih (s.applyStagingOp op) stg1 hst1
    exact ⟨hm2.trans hm, hmc2.trans hmc, hms2.trans hms, stg2, hst2⟩

theorem startStaging_applyStagingOps_abortStaging (s : TxGraphState) (ops : List StagingOp)
    (hnone : s.staging = none) (hsticky : s.mainOversizedSticky = false) :
    ((s.startStaging).applyStagingOps ops).abortStaging = s := by
  have hst : s.startStaging.staging = some s.main := by
    simp [TxGraphState.startStaging, hnone]
  have ⟨hm, hmc, hms, stg', hst'⟩ := applyStagingOps_preserves_main s.startStaging ops s.main hst
  have hm0 : s.startStaging.main = s.main := by simp [TxGraphState.startStaging, hnone]
  have hmc0 : s.startStaging.maxClusterCount = s.maxClusterCount := by simp [TxGraphState.startStaging, hnone]
  have hms0 : s.startStaging.maxClusterSize = s.maxClusterSize := by simp [TxGraphState.startStaging, hnone]
  unfold TxGraphState.abortStaging
  rw [hst']
  cases s
  simp only [TxGraphState.mk.injEq]
  exact ⟨hmc.trans hmc0, hms.trans hms0, hm.trans hm0, hnone.symm, hsticky.symm⟩

theorem commitStaging_eq (s : TxGraphState) (stg : LevelState) (h : s.staging = some stg) :
    s.commitStaging.main = stg ∧
    s.commitStaging.staging = none ∧
    s.commitStaging.mainOversizedSticky = false := by
  simp [TxGraphState.commitStaging, h]

def listToMaskChecked (ids : List Nat) : Option Mask128 :=
  ids.foldl (fun acc id =>
    match acc with
    | none => none
    | some m => if m.test id then none else some (m.set id)) (some Mask128.empty)

def closureOnLevel (g : LevelState) (mask : Mask128) (isDesc : Bool) : Mask128 :=
  g.txs.foldl (fun acc n =>
    if mask.test n.id then acc.or (if isDesc then n.desc else n.anc) else acc) mask

def closureBothLevelsLoop (s : TxGraphState) (fuel : Nat) (mask : Mask128) (isDesc : Bool) : Mask128 :=
  match fuel with
  | 0 => mask
  | k + 1 =>
    let m1 := closureOnLevel s.main mask isDesc
    let m2 := match s.staging with | some stg => closureOnLevel stg m1 isDesc | none => m1
    if m2 == mask then mask else closureBothLevelsLoop s k m2 isDesc

def TxGraphState.removalClosure (s : TxGraphState) (id : Nat) (isDesc : Bool) (bothLevels : Bool) : List Nat :=
  if bothLevels then
    let hasAny :=
      s.main.existsTx id ||
      (match s.staging with | some stg => stg.existsTx id | none => false)
    if !hasAny then [id]
    else
      let initMask := Mask128.singleton id
      let fuel := s.main.txCount + (match s.staging with | some stg => stg.txCount | none => 0) + 1
      let finalMask := closureBothLevelsLoop s fuel initMask isDesc
      finalMask.toList
  else
    let g := s.topLevel
    match g.findNode id with
    | none => [id]
    | some n => (if isDesc then n.desc else n.anc).toList

def absorbChunkWithMask (cur : Mask128 × FeeFrac) : List (Mask128 × FeeFrac) → List (Mask128 × FeeFrac)
  | [] => [cur]
  | top :: rest =>
    if feeRateLt top.2 cur.2 then
      absorbChunkWithMask (top.1.or cur.1, FeeFrac.add top.2 cur.2) rest
    else
      cur :: top :: rest

def chunkWithMaskRev : List (Mask128 × FeeFrac) → List (Mask128 × FeeFrac) → List (Mask128 × FeeFrac)
  | [], acc => acc
  | x :: rest, acc => chunkWithMaskRev rest (absorbChunkWithMask x acc)

def chunkWithMask (xs : List (Mask128 × FeeFrac)) : List (Mask128 × FeeFrac) :=
  (chunkWithMaskRev xs []).reverse

theorem absorbChunkWithMask_snd (cur : Mask128 × FeeFrac) (acc : List (Mask128 × FeeFrac)) :
    (absorbChunkWithMask cur acc).map Prod.snd = absorbChunk cur.2 (acc.map Prod.snd) := by
  induction acc generalizing cur with
  | nil => rfl
  | cons top rest ih =>
    simp only [absorbChunkWithMask, List.map_cons, absorbChunk]
    split
    · exact ih (top.1.or cur.1, FeeFrac.add top.2 cur.2)
    · rfl

theorem chunkWithMaskRev_snd (xs acc : List (Mask128 × FeeFrac)) :
    (chunkWithMaskRev xs acc).map Prod.snd = chunkListRev (xs.map Prod.snd) (acc.map Prod.snd) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [chunkWithMaskRev, List.map_cons, chunkListRev]
    rw [ih, absorbChunkWithMask_snd]

theorem chunkWithMask_snd (xs : List (Mask128 × FeeFrac)) :
    (chunkWithMask xs).map Prod.snd = chunkList (xs.map Prod.snd) := by
  unfold chunkWithMask chunkList
  rw [List.map_reverse, chunkWithMaskRev_snd]
  rfl

theorem chunkWithMask_monotone (xs : List (Mask128 × FeeFrac)) :
    MonotoneChunks ((chunkWithMask xs).map Prod.snd) := by
  rw [chunkWithMask_snd]
  exact chunkList_monotone (xs.map Prod.snd)

theorem chunkWithMask_sum (xs : List (Mask128 × FeeFrac)) :
    sumFeeFrac ((chunkWithMask xs).map Prod.snd) = sumFeeFrac (xs.map Prod.snd) := by
  rw [chunkWithMask_snd]
  exact chunkList_sum (xs.map Prod.snd)

def isMonotoneChunks : List FeeFrac → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => feeRateLe b a && isMonotoneChunks (b :: rest)

def isAllPos (xs : List FeeFrac) : Bool :=
  xs.all (fun f => decide (0 < f.size))

theorem isMonotoneChunks_iff (xs : List FeeFrac) :
    isMonotoneChunks xs = true ↔ MonotoneChunks xs := by
  induction xs with
  | nil => simp [isMonotoneChunks, MonotoneChunks]
  | cons a rest ih =>
    cases rest with
    | nil => simp [isMonotoneChunks, MonotoneChunks]
    | cons b tail =>
      simp only [isMonotoneChunks, MonotoneChunks, Bool.and_eq_true]
      rw [ih]

def isTopoOrderLevel (g : LevelState) (lin : List Nat) (initSeen : Mask128) : Bool :=
  let rec go : List Nat → Mask128 → Bool
    | [], _ => true
    | tx :: rest, seen =>
      let seen' := seen.set tx
      let a := g.ancMask tx
      if !a.isSubsetOf seen' then false
      else go rest seen'
  go lin initSeen

def isRevTopoOrderLevel (g : LevelState) (lin : List Nat) : Bool :=
  let rec go : List Nat → Mask128 → Bool
    | [], _ => true
    | tx :: rest, seen =>
      let seen' := seen.set tx
      let d := g.descMask tx
      if !d.isSubsetOf seen' then false
      else go rest seen'
  go lin Mask128.empty

def verifyAncestors (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat) : Bool :=
  match listToMaskChecked got with
  | none => false
  | some m => m == (s.levelState isTop).ancMask id

def verifyDescendants (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat) : Bool :=
  match listToMaskChecked got with
  | none => false
  | some m => m == (s.levelState isTop).descMask id

def verifyAncestorsUnion (s : TxGraphState) (isTop : Bool) (args got : List Nat) : Bool :=
  match listToMaskChecked got with
  | none => false
  | some m =>
    let g := s.levelState isTop
    let exp := args.foldl (fun acc id => acc.or (g.ancMask id)) Mask128.empty
    m == exp

def verifyDescendantsUnion (s : TxGraphState) (isTop : Bool) (args got : List Nat) : Bool :=
  match listToMaskChecked got with
  | none => false
  | some m =>
    let g := s.levelState isTop
    let exp := args.foldl (fun acc id => acc.or (g.descMask id)) Mask128.empty
    m == exp

def verifyCountDistinctClusters (s : TxGraphState) (isTop : Bool) (args : List Nat) (got : Nat) : Bool :=
  let g := s.levelState isTop
  let touched := args.foldl (fun acc id => if g.existsTx id then acc.set id else acc) Mask128.empty
  if touched.isEmpty then got == 0
  else
    let comps := g.components
    let exp := (comps.filter (fun comp => comp.overlaps touched)).length
    got == exp

def flowBfs (n : Nat) (res : Array Int) (adj : Array (Array Nat)) (src snk : Nat) : Option (Array Nat) := Id.run do
  let mut par : Array Nat := (Array.replicate n n).set! src src
  let mut queue : Array Nat := #[src]
  let mut head := 0
  for _ in [0:n] do
    if head < queue.size then
      let u := queue[head]!
      head := head + 1
      for v in adj[u]! do
        if par[v]! == n && res[u * n + v]! > 0 then
          par := par.set! v u
          queue := queue.push v
  if par[snk]! == n then none else some par

def flowAugment (n : Nat) (res : Array Int) (par : Array Nat) (src snk : Nat) : Int × Array Int := Id.run do
  let mut bn : Option Int := none
  let mut v := snk
  for _ in [0:n] do
    if v != src then
      let u := par[v]!
      let c := res[u * n + v]!
      bn := some (match bn with | none => c | some x => min x c)
      v := u
  let b := bn.getD 0
  let mut r := res
  v := snk
  for _ in [0:n] do
    if v != src then
      let u := par[v]!
      r := r.modify (u * n + v) (· - b)
      r := r.modify (v * n + u) (· + b)
      v := u
  (b, r)

def maxFlowAux (n : Nat) (adj : Array (Array Nat)) (src snk : Nat) : Nat → Array Int → Int → Option Int
  | 0, _, _ => none
  | fuel + 1, res, acc =>
    match flowBfs n res adj src snk with
    | none => some acc
    | some par =>
      let (b, r) := flowAugment n res par src snk
      maxFlowAux n adj src snk fuel r (acc + b)

def closureWeight (g : LevelState) (fr : FeeFrac) (tx : Nat) : Int :=
  let f := g.feeOf tx
  f.fee * fr.size - f.size * fr.fee

def hasHigherFeerateClosure (g : LevelState) (rem : List Nat) (fr : FeeFrac) : Option Bool := Id.run do
  let arr := rem.toArray
  let m := arr.size
  let n := m + 2
  let src := m
  let snk := m + 1
  let ws := arr.map (closureWeight g fr)
  let posSum := ws.foldl (fun acc w => if w > 0 then acc + w else acc) 0
  if posSum == 0 then return some false
  let inf := posSum + 1
  let mut cap : Array Int := Array.replicate (n * n) 0
  let mut adj : Array (Array Nat) := Array.replicate n #[]
  for i in [0:m] do
    let w := ws[i]!
    if w > 0 then
      cap := cap.set! (src * n + i) w
      adj := (adj.modify src (·.push i)).modify i (·.push src)
    else if w < 0 then
      cap := cap.set! (i * n + snk) (-w)
      adj := (adj.modify i (·.push snk)).modify snk (·.push i)
    let a := g.ancMask arr[i]!
    for j in [0:m] do
      if j != i && a.test arr[j]! then
        cap := cap.set! (i * n + j) inf
        adj := (adj.modify i (·.push j)).modify j (·.push i)
  match maxFlowAux n adj src snk (n * n * n + 1) cap 0 with
  | none => return none
  | some flow => return some (decide (flow < posSum))

def isOptimalLin (g : LevelState) (lin : List Nat) : Bool :=
  let chunks := chunkWithMask (lin.map (fun tx => (Mask128.singleton tx, g.feeOf tx)))
  let rec go : List (Mask128 × FeeFrac) → List Nat → Bool
    | [], _ => true
    | ch :: rest, rem =>
      match hasHigherFeerateClosure g rem ch.2 with
      | some false => go rest (rem.filter (fun tx => !ch.1.test tx))
      | _ => false
  go chunks lin

def verifyCluster (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat) (requireOpt : Bool) : Bool :=
  let g := s.levelState isTop
  if !g.existsTx id then got.isEmpty
  else
    match listToMaskChecked got with
    | none => false
    | some m =>
      let comp := g.clusterMask id
      if m != comp then false
      else if decide (got.length > s.maxClusterCount) then false
      else if decide (g.maskSize m > s.maxClusterSize) then false
      else if !isTopoOrderLevel g got Mask128.empty then false
      else
        let items := got.map (fun tx => (Mask128.singleton tx, g.feeOf tx))
        let chunks := chunkWithMask items
        chunks.all (fun ch => g.isConnectedSubgraph ch.1) &&
        (!requireOpt || isOptimalLin g got)

def verifyClusterChunkFeerates (s : TxGraphState) (clusterTxs : List Nat) (gotFeerates : List FeeFrac) : Bool :=
  if clusterTxs.length != gotFeerates.length then false
  else
    let items := clusterTxs.map (fun tx => (Mask128.singleton tx, s.main.feeOf tx))
    let chunks := chunkWithMask items
    let findChunkFr (tx : Nat) : FeeFrac :=
      match chunks.find? (fun ch => ch.1.test tx) with
      | some ch => ch.2
      | none => FeeFrac.empty
    (clusterTxs.zip gotFeerates).all (fun (tx, got) => findChunkFr tx == got)

def verifyWorstMainChunk (s : TxGraphState) (gotTxs : List Nat) (gotFr : FeeFrac) : Bool :=
  if s.main.txCount == 0 then
    gotTxs.isEmpty && gotFr == FeeFrac.empty
  else if gotTxs.isEmpty then false
  else
    match listToMaskChecked gotTxs with
    | none => false
    | some m =>
      if !gotTxs.all s.main.existsTx then false
      else
        let sumFr := gotTxs.foldl (fun acc tx => FeeFrac.add acc (s.main.feeOf tx)) FeeFrac.empty
        let clMask := match gotTxs with | h :: _ => s.main.clusterMask h | [] => Mask128.empty
        sumFr == gotFr &&
        isRevTopoOrderLevel s.main gotTxs &&
        m.isSubsetOf clMask &&
        s.main.isConnectedSubgraph m

def verifyMainStagingDiagrams (s : TxGraphState) (mainDiag stgDiag : List FeeFrac) : Bool :=
  if !s.haveStaging then false
  else if !isAllPos mainDiag || !isAllPos stgDiag then false
  else if !isMonotoneChunks mainDiag || !isMonotoneChunks stgDiag then false
  else
    let realGain := FeeFrac.sub (sumFeeFrac stgDiag) (sumFeeFrac mainDiag)
    let expGain := FeeFrac.sub s.topLevel.sumAll s.main.sumAll
    realGain == expGain

def sortFeeFracsDesc (xs : List FeeFrac) : List FeeFrac :=
  (xs.toArray.qsort (fun a b => byRatioNegSizeCompare a b == .gt)).toList

def multisetDiffSorted : List FeeFrac → List FeeFrac → Option (List FeeFrac)
  | full, [] => some full
  | [], _ :: _ => none
  | f :: fs, sub :: subs =>
    if f == sub then multisetDiffSorted fs subs
    else
      match multisetDiffSorted fs (sub :: subs) with
      | some rest => some (f :: rest)
      | none => none

def verifyFullDiagrams (s : TxGraphState) (mainDiag stgDiag fullMainDiag fullStgDiag : List FeeFrac) : Bool :=
  if !verifyMainStagingDiagrams s mainDiag stgDiag then false
  else
    let sm := sortFeeFracsDesc mainDiag
    let ss := sortFeeFracsDesc stgDiag
    let fm := sortFeeFracsDesc fullMainDiag
    let fs := sortFeeFracsDesc fullStgDiag
    match multisetDiffSorted fm sm, multisetDiffSorted fs ss with
    | some missM, some missS =>
      let nonNeg := fm.all (fun f => decide (0 ≤ f.fee)) && fs.all (fun f => decide (0 ≤ f.fee))
      let cmpOk := !nonNeg || (compareChunks sm ss == compareChunks fm fs)
      missM == missS && cmpOk
    | _, _ => false

def verifyAndApplyTrim (s : TxGraphState) (removed : List Nat) : Option TxGraphState :=
  match listToMaskChecked removed with
  | none => none
  | some delMask =>
    let g := s.topLevel
    let wasOver := s.isOversized true
    if removed.isEmpty != !wasOver then none
    else if !wasOver then some s
    else if !removed.all g.existsTx then none
    else if !removed.all (fun id => (g.descMask id).isSubsetOf delMask) then none
    else if !let comps := g.components
      comps.all (fun comp =>
        g.isCompOversized s.maxClusterCount s.maxClusterSize comp == comp.overlaps delMask) then none
    else
      let g' := g.removeMask delMask
      if g'.isOversized s.maxClusterCount s.maxClusterSize then none
      else some (s.removeMaskTop delMask)

theorem verifyAndApplyTrim_wf (s s' : TxGraphState) (removed : List Nat)
    (hwf : s.WellFormed) (h : verifyAndApplyTrim s removed = some s') :
    s'.WellFormed := by
  unfold verifyAndApplyTrim at h
  cases hm : listToMaskChecked removed with
  | none => simp [hm] at h
  | some delMask =>
    simp only [hm] at h
    split at h
    · contradiction
    · split at h
      · injection h with hs; subst hs; exact hwf
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · split at h
              · contradiction
              · injection h with hs; subst hs
                exact s.removeMaskTop_wf delMask hwf

structure BlockBuilderState where
  included : Mask128
  done : Mask128
  excludedClusters : Mask128
  lastFeerate : Option FeeFrac
  deriving DecidableEq, Repr, BEq

def BlockBuilderState.empty : BlockBuilderState :=
  ⟨Mask128.empty, Mask128.empty, Mask128.empty, none⟩

def verifyBlockBuilderStep (s : TxGraphState) (bb : BlockBuilderState)
    (chunkOpt : Option (List Nat × FeeFrac)) (action : UInt8) : Option BlockBuilderState :=
  match chunkOpt with
  | none =>
    let allAccounted := s.main.txs.all (fun n => bb.done.test n.id || bb.excludedClusters.test n.id)
    if allAccounted then some bb else none
  | some (txs, fr) =>
    if txs.isEmpty then none
    else
      match listToMaskChecked txs with
      | none => none
      | some m =>
        if !txs.all s.main.existsTx then none
        else if m.overlaps bb.done then none
        else if m.overlaps bb.excludedClusters then none
        else
          let sumFr := txs.foldl (fun acc tx => FeeFrac.add acc (s.main.feeOf tx)) FeeFrac.empty
          let monoOk := match bb.lastFeerate with
            | none => true
            | some prev => feeRateLe fr prev
          let clMask := match txs with | h :: _ => s.main.clusterMask h | [] => Mask128.empty
          if sumFr != fr || !monoOk || !isTopoOrderLevel s.main txs bb.included ||
             !m.isSubsetOf clMask || !s.main.isConnectedSubgraph m then none
          else if action == 0 then some bb
          else if action == 1 then
            some { included := bb.included.or m
                   done := bb.done.or m
                   excludedClusters := bb.excludedClusters
                   lastFeerate := some fr }
          else
            some { included := bb.included
                   done := bb.done.or m
                   excludedClusters := bb.excludedClusters.or clMask
                   lastFeerate := some fr }

def verifyFullBlockBuilderDrain (s : TxGraphState) (chunks : List (List Nat × FeeFrac))
    (worstTxs : List Nat) (worstFr : FeeFrac) : Bool :=
  let rec go (bb : BlockBuilderState) : List (List Nat × FeeFrac) → Option BlockBuilderState
    | [] => verifyBlockBuilderStep s bb none 0
    | ch :: rest =>
      match verifyBlockBuilderStep s bb (some ch) 1 with
      | none => none
      | some bb' => go bb' rest
  match go BlockBuilderState.empty chunks with
  | none => false
  | some _ =>
    match chunks.getLast? with
    | none => s.main.txCount == 0 && worstTxs.isEmpty && worstFr == FeeFrac.empty
    | some (lastTxs, lastFr) =>
      lastFr == worstFr && lastTxs.reverse == worstTxs && verifyWorstMainChunk s worstTxs worstFr

theorem verifyCluster_opt_strengthens (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat)
    (h : verifyCluster s isTop id got true = true) : verifyCluster s isTop id got false = true := by
  unfold verifyCluster at *
  dsimp only at *
  split
  · simp_all
  · split
    · simp_all
    · rename_i hm
      simp only [hm] at h
      split at h <;> simp_all
      exact h.2.2.2.2.1

structure OracleState where
  graph : TxGraphState
  builders : List (Nat × BlockBuilderState)
  acceptableCost : Nat
  optMain : Bool
  optStg : Bool
  txids : List (Nat × Nat)
  deriving DecidableEq, Repr, BEq

def OracleState.init (mc ms ac : Nat) : OracleState :=
  ⟨TxGraphState.init mc ms, [], ac, false, false, []⟩

def OracleState.txidOf (os : OracleState) (id : Nat) : Nat :=
  match os.txids.find? (fun p => p.1 == id) with
  | some p => p.2
  | none => 0

def OracleState.clearTop (os : OracleState) : OracleState :=
  if os.graph.haveStaging then { os with optStg := false } else { os with optMain := false }

def OracleState.clearWhere (os : OracleState) (id : Nat) : OracleState :=
  { os with
    optMain := os.optMain && !os.graph.main.existsTx id
    optStg := os.optStg && !(match os.graph.staging with | some stg => stg.existsTx id | none => false) }

def OracleState.levelOptimal (os : OracleState) (isTop : Bool) : Bool :=
  if isTop && os.graph.haveStaging then os.optStg && os.optMain else os.optMain

def OracleState.addTransaction (os : OracleState) (id : Nat) (fr : FeeFrac) (txid : Nat) : OracleState :=
  let os := os.clearTop
  { os with
    graph := os.graph.addTransaction id fr
    txids := (id, txid) :: os.txids.filter (fun p => p.1 != id) }

def OracleState.addDependency (os : OracleState) (p c : Nat) : OracleState :=
  let os := os.clearTop
  { os with graph := os.graph.addDependency p c }

def OracleState.removeTransaction (os : OracleState) (id : Nat) : OracleState :=
  let os := if os.graph.topLevel.existsTx id then os.clearTop else os
  { os with graph := os.graph.removeTransaction id }

def OracleState.destroyRef (os : OracleState) (id : Nat) : OracleState :=
  let os := os.clearWhere id
  { os with graph := os.graph.destroyRef id }

def OracleState.setTransactionFee (os : OracleState) (id : Nat) (fee : Int) : OracleState :=
  let os := os.clearWhere id
  { os with graph := os.graph.setTransactionFee id fee }

def OracleState.startStaging (os : OracleState) : OracleState :=
  if os.graph.haveStaging then os
  else { os with graph := os.graph.startStaging, optStg := os.optMain }

def OracleState.commitStaging (os : OracleState) : OracleState :=
  if os.graph.haveStaging then
    { os with graph := os.graph.commitStaging, optMain := os.optMain && os.optStg, optStg := false }
  else os

def OracleState.abortStaging (os : OracleState) : OracleState :=
  { os with graph := os.graph.abortStaging, optStg := false }

def OracleState.applyTrim (os : OracleState) (removed : List Nat) : Option OracleState :=
  match verifyAndApplyTrim os.graph removed with
  | none => none
  | some g' =>
    let os := if removed.isEmpty then os else os.clearTop
    some { os with graph := g' }

def OracleState.verifyLins (os : OracleState) (isTop : Bool) (pairs : List (Nat × List Nat))
    (cover : Bool) : Option (List (List Nat)) :=
  let g := os.graph.levelState isTop
  let reqOpt := os.levelOptimal isTop
  let step (acc : Option (List (List Nat))) (p : Nat × List Nat) : Option (List (List Nat)) :=
    match acc with
    | none => none
    | some ls =>
      let (id, lin) := p
      if !g.existsTx id then (if lin.isEmpty then some ls else none)
      else
        match ls.find? (fun l => l.contains id) with
        | some l => if l == lin then some ls else none
        | none => if verifyCluster os.graph isTop id lin reqOpt then some (lin :: ls) else none
  match pairs.foldl step (some []) with
  | none => none
  | some ls =>
    if cover && !g.txs.all (fun n => ls.any (fun l => l.contains n.id)) then none
    else some ls.reverse

def maxOptimalLinearizationCostTable : List Nat :=
  [0,
   0, 545, 928, 1633, 2647, 4065, 5598, 8258,
   9505, 11471, 14137, 19553, 20460, 26191, 28397, 32599,
   41631, 47419, 56329, 57767, 72196, 63652, 95366, 96537,
   115653, 125407, 131734, 145090, 156349, 164665, 194224, 203953,
   207710, 225878, 239971, 252284, 256534, 222142, 251332, 357098,
   325788, 295867, 410053, 497483, 533892, 576572, 577845, 572400,
   592536, 455082, 609249, 659130, 714091, 544507, 718788, 562378,
   601926, 1025081, 732725, 708896, 738224, 900445, 1092519, 1139946]

def maxOptimalLinearizationCost (count : Nat) : Nat :=
  2 * maxOptimalLinearizationCostTable.getD count 0

def levelCostForOptimal (g : LevelState) (acceptableCost : Nat) : Nat :=
  g.components.foldl (fun acc comp =>
    let c := maxOptimalLinearizationCost comp.popcount
    acc + (if c > acceptableCost then c + acceptableCost else c)) 0

def OracleState.doWorkLevels (os : OracleState) : List Bool :=
  (if os.graph.haveStaging && !os.graph.isOversized true then [true] else []) ++
  (if !os.graph.isOversized false && os.builders.isEmpty then [false] else [])

def OracleState.doWork (os : OracleState) (ret : Bool) (maxCost : Nat)
    (pairs : List (Bool × Nat × List Nat)) : Option OracleState :=
  let levels := os.doWorkLevels
  if !ret then
    let noWork := levels.all (fun lvl => (os.graph.levelState lvl).components.all (fun c => c.popcount ≤ 1))
    let bound := levels.foldl (fun acc lvl => acc + levelCostForOptimal (os.graph.levelState lvl) os.acceptableCost) 0
    if !pairs.isEmpty || noWork || maxCost > bound then none else some os
  else
    let os' := { os with
      optMain := os.optMain || levels.contains false
      optStg := os.optStg || levels.contains true }
    if pairs.any (fun p => !levels.contains p.1) then none
    else if levels.all (fun lvl =>
        (os'.verifyLins lvl ((pairs.filter (fun p => p.1 == lvl)).map Prod.snd) true).isSome) then some os'
    else none

structure MainKey where
  chunkFr : FeeFrac
  eqPrefix : Int
  maxTxid : Nat
  cluster : Nat
  chunkIdx : Nat
  linIdx : Nat
  deriving DecidableEq, Repr, BEq

def OracleState.linKeys (os : OracleState) (lin : List Nat) : List (Nat × MainKey) :=
  let g := os.graph.main
  let chunks := chunkWithMask (lin.map (fun tx => (Mask128.singleton tx, g.feeOf tx)))
  let clusterId := lin.foldl min (lin.headD 0)
  let rec chunkInfo : List (Mask128 × FeeFrac) → FeeFrac → Nat → List (Mask128 × FeeFrac × Int × Nat × Nat)
    | [], _, _ => []
    | ch :: rest, eqAcc, k =>
      let eqAcc' := if feeRateLt ch.2 eqAcc then ch.2 else FeeFrac.add eqAcc ch.2
      let mx := lin.foldl (fun acc tx => if ch.1.test tx then max acc (os.txidOf tx) else acc) 0
      (ch.1, ch.2, eqAcc'.size, mx, k) :: chunkInfo rest eqAcc' (k + 1)
  let infos := chunkInfo chunks FeeFrac.empty 0
  (lin.zipIdx).filterMap (fun (tx, i) =>
    match infos.find? (fun inf => inf.1.test tx) with
    | some (_, fr, eq, mx, k) => some (tx, ⟨fr, eq, mx, clusterId, k, i⟩)
    | none => none)

def mainOrderCmp (a : Nat × MainKey) (b : Nat × MainKey) : Ordering :=
  if a.1 == b.1 then .eq
  else
    let ka := a.2
    let kb := b.2
    match feeRateCompare kb.chunkFr ka.chunkFr with
    | .lt => .lt
    | .gt => .gt
    | .eq =>
      if ka.eqPrefix != kb.eqPrefix then compare ka.eqPrefix kb.eqPrefix
      else if ka.cluster != kb.cluster then
        if ka.maxTxid != kb.maxTxid then compare ka.maxTxid kb.maxTxid
        else compare ka.cluster kb.cluster
      else compare ka.linIdx kb.linIdx

def OracleState.keysOf (os : OracleState) (lins : List (List Nat)) : List (Nat × MainKey) :=
  lins.flatMap os.linKeys

def lookupKey (keys : List (Nat × MainKey)) (id : Nat) : Option (Nat × MainKey) :=
  keys.find? (fun p => p.1 == id)

def OracleState.verifyCompareMainOrder (os : OracleState) (a b : Nat) (gotOrd : Ordering)
    (linA linB : List Nat) : Bool :=
  if !os.graph.main.existsTx a || !os.graph.main.existsTx b then false
  else
    match os.verifyLins false [(a, linA), (b, linB)] false with
    | none => false
    | some lins =>
      let keys := os.keysOf lins
      match lookupKey keys a, lookupKey keys b with
      | some ka, some kb => mainOrderCmp ka kb == gotOrd
      | _, _ => false

def OracleState.verifyMainChunkFeerate (os : OracleState) (id : Nat) (got : FeeFrac) (lin : List Nat) : Bool :=
  if !os.graph.main.existsTx id then got == FeeFrac.empty && lin.isEmpty
  else
    match os.verifyLins false [(id, lin)] false with
    | none => false
    | some lins =>
      match lookupKey (os.keysOf lins) id with
      | some k => k.2.chunkFr == got
      | none => false

def OracleState.worstMainChunk (os : OracleState) (lins : List (List Nat)) : Option (List Nat × FeeFrac) :=
  let keys := os.keysOf lins
  match keys with
  | [] => none
  | k0 :: rest =>
    let worst := rest.foldl (fun w k => if mainOrderCmp k w == .gt then k else w) k0
    let lin := (lins.find? (fun l => l.contains worst.1)).getD []
    let inChunk := lin.filter (fun tx =>
      match lookupKey keys tx with
      | some k => k.2.chunkIdx == worst.2.chunkIdx
      | none => false)
    some (inChunk.reverse, worst.2.chunkFr)

def OracleState.verifyWorstMainChunk (os : OracleState) (gotTxs : List Nat) (gotFr : FeeFrac)
    (pairs : List (Nat × List Nat)) : Bool :=
  match os.verifyLins false pairs true with
  | none => false
  | some lins =>
    match os.worstMainChunk lins with
    | none => os.graph.main.txCount == 0 && gotTxs.isEmpty && gotFr == FeeFrac.empty
    | some (txs, fr) => txs == gotTxs && fr == gotFr

def OracleState.verifyFullMainOrder (os : OracleState) (pairs : List (Nat × List Nat))
    (cfrs : List FeeFrac) (live : List Nat) (ords : List Ordering) : Bool :=
  match os.verifyLins false pairs true with
  | none => false
  | some lins =>
    let keys := os.keysOf lins
    let cfrOk := pairs.length == cfrs.length &&
      (pairs.zip cfrs).all (fun (p, got) =>
        match lookupKey keys p.1 with
        | some k => k.2.chunkFr == got
        | none => got == FeeFrac.empty)
    let liveOk := (listToMaskChecked live).isSome &&
      live.all os.graph.main.existsTx && live.length == os.graph.main.txCount
    let liveKeys := live.filterMap (lookupKey keys)
    let expected := liveKeys.flatMap (fun ka => liveKeys.map (fun kb => mainOrderCmp ka kb))
    cfrOk && liveOk && liveKeys.length == live.length && expected == ords

def OracleState.linsDiagram (os : OracleState) (isTop : Bool) (lins : List (List Nat)) : List FeeFrac :=
  let g := os.graph.levelState isTop
  lins.flatMap (fun lin => (chunkWithMask (lin.map (fun tx => (Mask128.singleton tx, g.feeOf tx)))).map Prod.snd)

def OracleState.verifyFullDiagrams (os : OracleState) (mainDiag stgDiag : List FeeFrac)
    (mainPairs topPairs : List (Nat × List Nat)) : Bool :=
  match os.verifyLins false mainPairs true, os.verifyLins true topPairs true with
  | some ml, some tl =>
    TxGraph.verifyFullDiagrams os.graph mainDiag stgDiag (os.linsDiagram false ml) (os.linsDiagram true tl)
  | _, _ => false

theorem OracleState.addTransaction_wf (os : OracleState) (id : Nat) (fr : FeeFrac) (txid : Nat)
    (h : os.graph.WellFormed) : (os.addTransaction id fr txid).graph.WellFormed := by
  unfold OracleState.addTransaction OracleState.clearTop
  split <;> exact TxGraphState.addTransaction_wf _ id fr h

theorem OracleState.addDependency_wf (os : OracleState) (p c : Nat)
    (h : os.graph.WellFormed) : (os.addDependency p c).graph.WellFormed := by
  unfold OracleState.addDependency OracleState.clearTop
  split <;> exact TxGraphState.addDependency_wf _ p c h

theorem OracleState.removeTransaction_wf (os : OracleState) (id : Nat)
    (h : os.graph.WellFormed) : (os.removeTransaction id).graph.WellFormed := by
  unfold OracleState.removeTransaction OracleState.clearTop
  split
  · split <;> exact TxGraphState.removeTransaction_wf _ id h
  · exact TxGraphState.removeTransaction_wf _ id h

theorem OracleState.destroyRef_wf (os : OracleState) (id : Nat)
    (h : os.graph.WellFormed) : (os.destroyRef id).graph.WellFormed :=
  TxGraphState.destroyRef_wf _ id h

theorem OracleState.setTransactionFee_wf (os : OracleState) (id : Nat) (fee : Int)
    (h : os.graph.WellFormed) : (os.setTransactionFee id fee).graph.WellFormed :=
  TxGraphState.setTransactionFee_wf _ id fee h

theorem OracleState.applyTrim_wf (os os' : OracleState) (removed : List Nat)
    (h : os.graph.WellFormed) (ht : os.applyTrim removed = some os') : os'.graph.WellFormed := by
  unfold OracleState.applyTrim at ht
  cases hv : verifyAndApplyTrim os.graph removed with
  | none => simp [hv] at ht
  | some g' =>
    simp only [hv] at ht
    have hg' := verifyAndApplyTrim_wf os.graph g' removed h hv
    split at ht <;> (injection ht with ht; subst ht; exact hg')

theorem OracleState.doWork_graph (os os' : OracleState) (ret : Bool) (maxCost : Nat)
    (pairs : List (Bool × Nat × List Nat)) (h : os.doWork ret maxCost pairs = some os') :
    os'.graph = os.graph ∧ os'.builders = os.builders := by
  unfold OracleState.doWork at h
  dsimp only at h
  split at h
  · split at h
    · contradiction
    · injection h with h; subst h; exact ⟨rfl, rfl⟩
  · split at h
    · contradiction
    · split at h
      · injection h with h; subst h; exact ⟨rfl, rfl⟩
      · contradiction

theorem mainOrderCmp_self (a : Nat × MainKey) : mainOrderCmp a a = .eq := by
  simp [mainOrderCmp]

end TxGraph
