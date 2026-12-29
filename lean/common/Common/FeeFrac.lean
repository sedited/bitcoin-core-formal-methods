import Common.Wire

namespace Common

structure FeeFrac where
  fee : Int
  size : Int
  deriving DecidableEq, Repr, BEq

def FeeFrac.empty : FeeFrac := ⟨0, 0⟩

def FeeFrac.isEmpty (a : FeeFrac) : Bool := a.size == 0

def FeeFrac.add (a b : FeeFrac) : FeeFrac := ⟨a.fee + b.fee, a.size + b.size⟩

def FeeFrac.sub (a b : FeeFrac) : FeeFrac := ⟨a.fee - b.fee, a.size - b.size⟩

def FeeFrac.negFee (a : FeeFrac) : FeeFrac := ⟨-a.fee, a.size⟩

def FeeFrac.evalFeeDown (a : FeeFrac) (atSize : Int) : Int :=
  (a.fee * atSize) / a.size

def FeeFrac.evalFeeUp (a : FeeFrac) (atSize : Int) : Int :=
  -((-(a.fee * atSize)) / a.size)

def feeRateCompare (a b : FeeFrac) : Ordering :=
  compare (a.fee * b.size) (b.fee * a.size)

def feeRateLt (a b : FeeFrac) : Bool :=
  decide (a.fee * b.size < b.fee * a.size)

def feeRateLe (a b : FeeFrac) : Bool :=
  decide (a.fee * b.size ≤ b.fee * a.size)

def byRatioNegSizeCompare (a b : FeeFrac) : Ordering :=
  match feeRateCompare a b with
  | .eq => compare b.size a.size
  | o => o

inductive PartOrd where
  | lt
  | eq
  | gt
  | unordered
  deriving DecidableEq, Repr, BEq

instance : LawfulBEq PartOrd where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

def PartOrd.flip : PartOrd → PartOrd
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt
  | .unordered => .unordered

def PartOrd.isGe : PartOrd → Bool
  | .gt => true
  | .eq => true
  | _ => false

def AllPos (cs : List FeeFrac) : Prop :=
  ∀ c ∈ cs, 0 < c.size

def allPosB (cs : List FeeFrac) : Bool :=
  cs.all (fun c => decide (0 < c.size))

theorem allPosB_iff_AllPos (cs : List FeeFrac) : allPosB cs = true ↔ AllPos cs := by
  unfold allPosB AllPos
  simp [List.all_eq_true]

def sumFeeFrac : List FeeFrac → FeeFrac
  | [] => FeeFrac.empty
  | c :: cs => FeeFrac.add c (sumFeeFrac cs)

theorem sumFeeFrac_append (a b : List FeeFrac) :
    sumFeeFrac (a ++ b) = FeeFrac.add (sumFeeFrac a) (sumFeeFrac b) := by
  induction a with
  | nil =>
    simp only [List.nil_append, sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    cases sumFeeFrac b; simp
  | cons x xs ih =>
    simp only [List.cons_append, sumFeeFrac, ih, FeeFrac.add]
    congr 1 <;> omega

theorem sumFeeFrac_nonneg_size (cs : List FeeFrac) (h : AllPos cs) :
    0 ≤ (sumFeeFrac cs).size := by
  induction cs with
  | nil => simp [sumFeeFrac, FeeFrac.empty]
  | cons c rest ih =>
    have hc : 0 < c.size := h c (by simp)
    have hr : 0 ≤ (sumFeeFrac rest).size := ih (fun x hx => h x (by simp [hx]))
    simp only [sumFeeFrac, FeeFrac.add]
    omega

def buildDiagramFrom (acc : FeeFrac) : List FeeFrac → List FeeFrac
  | [] => [acc]
  | c :: rest => acc :: buildDiagramFrom (FeeFrac.add acc c) rest

def buildDiagram (cs : List FeeFrac) : List FeeFrac :=
  buildDiagramFrom FeeFrac.empty cs

theorem buildDiagramFrom_length (acc : FeeFrac) (cs : List FeeFrac) :
    (buildDiagramFrom acc cs).length = cs.length + 1 := by
  induction cs generalizing acc with
  | nil => simp [buildDiagramFrom]
  | cons c rest ih =>
    simp [buildDiagramFrom, ih]

theorem buildDiagramFrom_last (acc : FeeFrac) (cs : List FeeFrac) :
    (buildDiagramFrom acc cs).getLast (by
      cases cs <;> simp [buildDiagramFrom]) = FeeFrac.add acc (sumFeeFrac cs) := by
  induction cs generalizing acc with
  | nil =>
    simp only [buildDiagramFrom, List.getLast_singleton, sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    cases acc
    simp
  | cons c rest ih =>
    simp only [buildDiagramFrom, sumFeeFrac]
    have hne : buildDiagramFrom (FeeFrac.add acc c) rest ≠ [] := by
      cases rest <;> simp [buildDiagramFrom]
    rw [List.getLast_cons hne, ih (FeeFrac.add acc c)]
    simp only [FeeFrac.add]
    congr 1 <;> omega

def compareChunksLoop (c0 c1 : List FeeFrac) (acc0 acc1 : FeeFrac) (b0 b1 : Bool) : PartOrd :=
  match c0, c1 with
  | [], [] =>
    if b0 && b1 then .unordered
    else if b0 then .gt
    else if b1 then .lt
    else .eq
  | x0 :: r0, [] =>
    let pointP := FeeFrac.add acc0 x0
    let slopeAp := FeeFrac.sub pointP acc1
    let cmp := feeRateCompare slopeAp ⟨0, 1⟩
    let b0' := b0 || (cmp == .gt)
    let b1' := b1 || (cmp == .lt)
    if b0' && b1' then .unordered
    else compareChunksLoop r0 [] pointP acc1 b0' b1'
  | [], x1 :: r1 =>
    let pointP := FeeFrac.add acc1 x1
    let slopeAp := FeeFrac.sub pointP acc0
    let cmp := feeRateCompare slopeAp ⟨0, 1⟩
    let b1' := b1 || (cmp == .gt)
    let b0' := b0 || (cmp == .lt)
    if b0' && b1' then .unordered
    else compareChunksLoop [] r1 acc0 pointP b0' b1'
  | x0 :: r0, x1 :: r1 =>
    let p0 := FeeFrac.add acc0 x0
    let p1 := FeeFrac.add acc1 x1
    if p0.size > p1.size then
      let slopeAp := FeeFrac.sub p1 acc0
      let slopeAb := FeeFrac.sub p0 acc0
      let cmp := feeRateCompare slopeAp slopeAb
      let b1' := b1 || (cmp == .gt)
      let b0' := b0 || (cmp == .lt)
      if b0' && b1' then .unordered
      else compareChunksLoop (x0 :: r0) r1 acc0 p1 b0' b1'
    else
      let slopeAp := FeeFrac.sub p0 acc1
      let slopeAb := FeeFrac.sub p1 acc1
      let cmp := feeRateCompare slopeAp slopeAb
      let b0' := b0 || (cmp == .gt)
      let b1' := b1 || (cmp == .lt)
      if b0' && b1' then .unordered
      else if p1.size == p0.size then
        compareChunksLoop r0 r1 p0 p1 b0' b1'
      else
        compareChunksLoop r0 (x1 :: r1) p0 acc1 b0' b1'
termination_by c0.length + c1.length

def compareChunks (c0 c1 : List FeeFrac) : PartOrd :=
  compareChunksLoop c0 c1 FeeFrac.empty FeeFrac.empty false false

def compareChunksStepsLoop (c0 c1 : List FeeFrac) (acc0 acc1 : FeeFrac) (b0 b1 : Bool) : Nat :=
  match c0, c1 with
  | [], [] => 0
  | x0 :: r0, [] =>
    let pointP := FeeFrac.add acc0 x0
    let slopeAp := FeeFrac.sub pointP acc1
    let cmp := feeRateCompare slopeAp ⟨0, 1⟩
    let b0' := b0 || (cmp == .gt)
    let b1' := b1 || (cmp == .lt)
    if b0' && b1' then 1
    else 1 + compareChunksStepsLoop r0 [] pointP acc1 b0' b1'
  | [], x1 :: r1 =>
    let pointP := FeeFrac.add acc1 x1
    let slopeAp := FeeFrac.sub pointP acc0
    let cmp := feeRateCompare slopeAp ⟨0, 1⟩
    let b1' := b1 || (cmp == .gt)
    let b0' := b0 || (cmp == .lt)
    if b0' && b1' then 1
    else 1 + compareChunksStepsLoop [] r1 acc0 pointP b0' b1'
  | x0 :: r0, x1 :: r1 =>
    let p0 := FeeFrac.add acc0 x0
    let p1 := FeeFrac.add acc1 x1
    if p0.size > p1.size then
      let slopeAp := FeeFrac.sub p1 acc0
      let slopeAb := FeeFrac.sub p0 acc0
      let cmp := feeRateCompare slopeAp slopeAb
      let b1' := b1 || (cmp == .gt)
      let b0' := b0 || (cmp == .lt)
      if b0' && b1' then 1
      else 1 + compareChunksStepsLoop (x0 :: r0) r1 acc0 p1 b0' b1'
    else
      let slopeAp := FeeFrac.sub p0 acc1
      let slopeAb := FeeFrac.sub p1 acc1
      let cmp := feeRateCompare slopeAp slopeAb
      let b0' := b0 || (cmp == .gt)
      let b1' := b1 || (cmp == .lt)
      if b0' && b1' then 1
      else if p1.size == p0.size then
        1 + compareChunksStepsLoop r0 r1 p0 p1 b0' b1'
      else
        1 + compareChunksStepsLoop r0 (x1 :: r1) p0 acc1 b0' b1'
termination_by c0.length + c1.length

def compareChunksSteps (c0 c1 : List FeeFrac) : Nat :=
  compareChunksStepsLoop c0 c1 FeeFrac.empty FeeFrac.empty false false

theorem compareChunksStepsLoop_le :
    ∀ n c0 c1 acc0 acc1 b0 b1,
      c0.length + c1.length = n →
      compareChunksStepsLoop c0 c1 acc0 acc1 b0 b1 ≤ n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih c0 c1 acc0 acc1 b0 b1 hn
  rw [compareChunksStepsLoop.eq_def]
  cases c0 with
  | nil =>
    cases c1 with
    | nil => dsimp only; omega
    | cons x1 r1 =>
      dsimp only
      split
      · simp at hn; omega
      · have hrec := ih r1.length (by simp at hn; omega) [] r1 acc0 (FeeFrac.add acc1 x1)
          (b0 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc1 x1) acc0) ⟨0, 1⟩ == .lt))
          (b1 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc1 x1) acc0) ⟨0, 1⟩ == .gt))
          (by simp)
        simp at hn; omega
  | cons x0 r0 =>
    cases c1 with
    | nil =>
      dsimp only
      split
      · simp at hn; omega
      · have hrec := ih r0.length (by simp at hn; omega) r0 [] (FeeFrac.add acc0 x0) acc1
          (b0 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc0 x0) acc1) ⟨0, 1⟩ == .gt))
          (b1 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc0 x0) acc1) ⟨0, 1⟩ == .lt))
          (by simp)
        simp at hn; omega
    | cons x1 r1 =>
      dsimp only
      split
      · split
        · simp at hn; omega
        · have hrec := ih ((x0 :: r0).length + r1.length) (by simp at hn ⊢; omega)
            (x0 :: r0) r1 acc0 (FeeFrac.add acc1 x1)
            (b0 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc1 x1) acc0) (FeeFrac.sub (FeeFrac.add acc0 x0) acc0) == .lt))
            (b1 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc1 x1) acc0) (FeeFrac.sub (FeeFrac.add acc0 x0) acc0) == .gt))
            rfl
          simp only [List.length_cons] at hn hrec ⊢; omega
      · split
        · simp at hn; omega
        · split
          · have hrec := ih (r0.length + r1.length) (by simp at hn; omega)
              r0 r1 (FeeFrac.add acc0 x0) (FeeFrac.add acc1 x1)
              (b0 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc0 x0) acc1) (FeeFrac.sub (FeeFrac.add acc1 x1) acc1) == .gt))
              (b1 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc0 x0) acc1) (FeeFrac.sub (FeeFrac.add acc1 x1) acc1) == .lt))
              rfl
            simp at hn; omega
          · have hrec := ih (r0.length + (x1 :: r1).length) (by simp at hn ⊢; omega)
              r0 (x1 :: r1) (FeeFrac.add acc0 x0) acc1
              (b0 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc0 x0) acc1) (FeeFrac.sub (FeeFrac.add acc1 x1) acc1) == .gt))
              (b1 || (feeRateCompare (FeeFrac.sub (FeeFrac.add acc0 x0) acc1) (FeeFrac.sub (FeeFrac.add acc1 x1) acc1) == .lt))
              rfl
            simp only [List.length_cons] at hn hrec ⊢; omega

theorem compareChunksSteps_le (c0 c1 : List FeeFrac) :
    compareChunksSteps c0 c1 ≤ c0.length + c1.length :=
  compareChunksStepsLoop_le (c0.length + c1.length) c0 c1 FeeFrac.empty FeeFrac.empty false false rfl

def improvesFeerateDiagram (oldChunks newChunks : List FeeFrac) : Bool :=
  compareChunks newChunks oldChunks == .gt

theorem int_mul_le_of_pos {a b k : Int} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have hgt : b < a := by omega
    have : b * k < a * k := Int.mul_lt_mul_of_pos_right hgt hk
    omega

theorem int_mul_lt_of_pos {a b k : Int} (hk : 0 < k) (h : a * k < b * k) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · have hge : b ≤ a := by omega
    have : b * k ≤ a * k := Int.mul_le_mul_of_nonneg_right hge (by omega)
    omega

theorem compare_int_eq_gt_iff (a b : Int) : compare a b = .gt ↔ b < a := by
  simp only [compare, compareOfLessAndEq]
  split
  · constructor
    · intro h; contradiction
    · intro h; omega
  · split
    · constructor
      · intro h; contradiction
      · intro h; omega
    · constructor
      · intro _; omega
      · intro _; rfl

theorem compare_int_eq_lt_iff (a b : Int) : compare a b = .lt ↔ a < b := by
  simp only [compare, compareOfLessAndEq]
  split
  · constructor
    · intro _; assumption
    · intro _; rfl
  · split
    · constructor
      · intro h; contradiction
      · intro h; omega
    · constructor
      · intro h; contradiction
      · intro h; omega

theorem compare_int_eq_eq_iff (a b : Int) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  split
  · constructor
    · intro h; contradiction
    · intro h; omega
  · split
    · constructor
      · intro _; assumption
      · intro _; rfl
    · constructor
      · intro h; contradiction
      · intro h; omega

theorem feeRateLt_trans (a b c : FeeFrac) (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (hab : feeRateLt a b = true) (hbc : feeRateLt b c = true) :
    feeRateLt a c = true := by
  simp only [feeRateLt, decide_eq_true_eq] at hab hbc ⊢
  have h1 : a.fee * b.size * c.size < b.fee * a.size * c.size :=
    Int.mul_lt_mul_of_pos_right hab hc
  have h2 : b.fee * c.size * a.size < c.fee * b.size * a.size :=
    Int.mul_lt_mul_of_pos_right hbc ha
  have hmid : b.fee * a.size * c.size = b.fee * c.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size c.size, ← Int.mul_assoc]
  have hl : a.fee * b.size * c.size = (a.fee * c.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size c.size, ← Int.mul_assoc]
  have hr : c.fee * b.size * a.size = (c.fee * a.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size a.size, ← Int.mul_assoc]
  exact int_mul_lt_of_pos hb (by omega)

theorem feeRateLe_refl (a : FeeFrac) : feeRateLe a a = true := by
  simp [feeRateLe]

theorem feeRateLe_trans (a b c : FeeFrac) (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (hab : feeRateLe a b = true) (hbc : feeRateLe b c = true) :
    feeRateLe a c = true := by
  simp only [feeRateLe, decide_eq_true_eq] at hab hbc ⊢
  have h1 : a.fee * b.size * c.size ≤ b.fee * a.size * c.size :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.fee * c.size * a.size ≤ c.fee * b.size * a.size :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have hmid : b.fee * a.size * c.size = b.fee * c.size * a.size := by
    rw [Int.mul_assoc, Int.mul_comm a.size c.size, ← Int.mul_assoc]
  have hl : a.fee * b.size * c.size = (a.fee * c.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size c.size, ← Int.mul_assoc]
  have hr : c.fee * b.size * a.size = (c.fee * a.size) * b.size := by
    rw [Int.mul_assoc, Int.mul_comm b.size a.size, ← Int.mul_assoc]
  exact int_mul_le_of_pos hb (by omega)

theorem feeRateLe_add_left (a b : FeeFrac) (h : feeRateLe a b = true) :
    feeRateLe a (FeeFrac.add a b) = true := by
  simp only [feeRateLe, decide_eq_true_eq] at h ⊢
  simp only [FeeFrac.add]
  rw [Int.mul_add, Int.add_mul]
  omega

theorem feeRateLe_add_right (a b : FeeFrac) (h : feeRateLe a b = true) :
    feeRateLe (FeeFrac.add a b) b = true := by
  simp only [feeRateLe, decide_eq_true_eq] at h ⊢
  simp only [FeeFrac.add]
  rw [Int.add_mul, Int.mul_add]
  omega

theorem feeRateLt_add_left (a b : FeeFrac) (h : feeRateLt a b = true) :
    feeRateLt a (FeeFrac.add a b) = true := by
  simp only [feeRateLt, decide_eq_true_eq] at h ⊢
  simp only [FeeFrac.add]
  rw [Int.mul_add, Int.add_mul]
  omega

theorem feeRateLt_add_right (a b : FeeFrac) (h : feeRateLt a b = true) :
    feeRateLt (FeeFrac.add a b) b = true := by
  simp only [feeRateLt, decide_eq_true_eq] at h ⊢
  simp only [FeeFrac.add]
  rw [Int.add_mul, Int.mul_add]
  omega

structure QVal where
  num : Int
  den : Int
  hden : 0 < den

def QVal.le (a b : QVal) : Prop := a.num * b.den ≤ b.num * a.den
def QVal.lt (a b : QVal) : Prop := a.num * b.den < b.num * a.den
def QVal.eqv (a b : QVal) : Prop := a.num * b.den = b.num * a.den

theorem QVal.le_refl (a : QVal) : QVal.le a a := by
  unfold QVal.le; omega

theorem QVal.le_trans {a b c : QVal} (hab : QVal.le a b) (hbc : QVal.le b c) : QVal.le a c := by
  unfold QVal.le at *
  have ha := a.hden
  have hc := c.hden
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_mul_le_of_pos b.hden (by omega)

theorem QVal.lt_of_lt_of_le {a b c : QVal} (hab : QVal.lt a b) (hbc : QVal.le b c) : QVal.lt a c := by
  unfold QVal.lt QVal.le at *
  have ha := a.hden
  have h1 : a.num * b.den * c.den < b.num * a.den * c.den :=
    Int.mul_lt_mul_of_pos_right hab c.hden
  have h2 : b.num * c.den * a.den ≤ c.num * b.den * a.den :=
    Int.mul_le_mul_of_nonneg_right hbc (by omega)
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_mul_lt_of_pos b.hden (by omega)

theorem QVal.lt_of_le_of_lt {a b c : QVal} (hab : QVal.le a b) (hbc : QVal.lt b c) : QVal.lt a c := by
  unfold QVal.lt QVal.le at *
  have hc := c.hden
  have h1 : a.num * b.den * c.den ≤ b.num * a.den * c.den :=
    Int.mul_le_mul_of_nonneg_right hab (by omega)
  have h2 : b.num * c.den * a.den < c.num * b.den * a.den :=
    Int.mul_lt_mul_of_pos_right hbc a.hden
  have hmid : b.num * a.den * c.den = b.num * c.den * a.den := by
    rw [Int.mul_assoc, Int.mul_comm a.den c.den, ← Int.mul_assoc]
  have hl : a.num * b.den * c.den = (a.num * c.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den c.den, ← Int.mul_assoc]
  have hr : c.num * b.den * a.den = (c.num * a.den) * b.den := by
    rw [Int.mul_assoc, Int.mul_comm b.den a.den, ← Int.mul_assoc]
  exact int_mul_lt_of_pos b.hden (by omega)

theorem QVal.eqv_iff (a b : QVal) : QVal.eqv a b ↔ QVal.le a b ∧ QVal.le b a := by
  unfold QVal.eqv QVal.le
  omega

theorem QVal.eqv_symm {a b : QVal} (h : QVal.eqv a b) : QVal.eqv b a := by
  unfold QVal.eqv at *; omega

theorem QVal.eqv_trans {a b c : QVal} (h1 : QVal.eqv a b) (h2 : QVal.eqv b c) : QVal.eqv a c := by
  rw [QVal.eqv_iff] at h1 h2 ⊢
  exact ⟨QVal.le_trans h1.1 h2.1, QVal.le_trans h2.2 h1.2⟩

theorem QVal.le_of_eqv_left {a a' b : QVal} (he : QVal.eqv a a') (h : QVal.le a' b) : QVal.le a b :=
  QVal.le_trans ((QVal.eqv_iff a a').mp he).1 h

theorem QVal.le_of_eqv_right {a b b' : QVal} (he : QVal.eqv b b') (h : QVal.le a b') : QVal.le a b :=
  QVal.le_trans h ((QVal.eqv_iff b b').mp he).2

theorem QVal.lt_of_eqv_left {a a' b : QVal} (he : QVal.eqv a a') (h : QVal.lt a' b) : QVal.lt a b :=
  QVal.lt_of_le_of_lt ((QVal.eqv_iff a a').mp he).1 h

theorem QVal.lt_of_eqv_right {a b b' : QVal} (he : QVal.eqv b b') (h : QVal.lt a b') : QVal.lt a b :=
  QVal.lt_of_lt_of_le h ((QVal.eqv_iff b b').mp he).2

theorem affine_le_on_interval (C M xL xR p d : Int) (hd : 0 < d)
    (hL : xL * d ≤ p) (hR : p ≤ xR * d)
    (hEndL : C + M * xL ≤ 0) (hEndR : C + M * xR ≤ 0) :
    C * d + M * p ≤ 0 := by
  by_cases hM : 0 ≤ M
  · have h1 : M * p ≤ M * (xR * d) := Int.mul_le_mul_of_nonneg_left hR hM
    have h2 : (C + M * xR) * d ≤ 0 := by
      have := Int.mul_le_mul_of_nonneg_right hEndR (by omega : 0 ≤ d)
      rw [Int.zero_mul] at this
      exact this
    rw [Int.add_mul, Int.mul_assoc] at h2
    omega
  · have hneg : 0 ≤ -M := by omega
    have h1 : (-M) * (xL * d) ≤ (-M) * p := Int.mul_le_mul_of_nonneg_left hL hneg
    rw [Int.neg_mul, Int.neg_mul] at h1
    have h2 : (C + M * xL) * d ≤ 0 := by
      have := Int.mul_le_mul_of_nonneg_right hEndL (by omega : 0 ≤ d)
      rw [Int.zero_mul] at this
      exact this
    rw [Int.add_mul, Int.mul_assoc] at h2
    omega

theorem linear_seg_le_of_endpoints (A0 B0 S0 A1 B1 S1 xL xR p d : Int)
    (hd : 0 < d) (hL : xL * d ≤ p) (hR : p ≤ xR * d)
    (hEndL : (A0 + B0 * xL) * S1 ≤ (A1 + B1 * xL) * S0)
    (hEndR : (A0 + B0 * xR) * S1 ≤ (A1 + B1 * xR) * S0) :
    (A0 * d + B0 * p) * (S1 * d) ≤ (A1 * d + B1 * p) * (S0 * d) := by
  let C := A0 * S1 - A1 * S0
  let M := B0 * S1 - B1 * S0
  have h1 : C + M * xL ≤ 0 := by
    dsimp only [C, M]
    rw [Int.add_mul, Int.add_mul] at hEndL
    rw [Int.sub_mul]
    have e1 : B0 * xL * S1 = B0 * S1 * xL := by rw [Int.mul_assoc, Int.mul_comm xL S1, ← Int.mul_assoc]
    have e2 : B1 * xL * S0 = B1 * S0 * xL := by rw [Int.mul_assoc, Int.mul_comm xL S0, ← Int.mul_assoc]
    omega
  have h2 : C + M * xR ≤ 0 := by
    dsimp only [C, M]
    rw [Int.add_mul, Int.add_mul] at hEndR
    rw [Int.sub_mul]
    have e1 : B0 * xR * S1 = B0 * S1 * xR := by rw [Int.mul_assoc, Int.mul_comm xR S1, ← Int.mul_assoc]
    have e2 : B1 * xR * S0 = B1 * S0 * xR := by rw [Int.mul_assoc, Int.mul_comm xR S0, ← Int.mul_assoc]
    omega
  have hmid := affine_le_on_interval C M xL xR p d hd hL hR h1 h2
  have hmul : (C * d + M * p) * d ≤ 0 := by
    have := Int.mul_le_mul_of_nonneg_right hmid (by omega : 0 ≤ d)
    rw [Int.zero_mul] at this
    exact this
  have hrew : (A0 * d + B0 * p) * (S1 * d) - (A1 * d + B1 * p) * (S0 * d) = (C * d + M * p) * d := by
    dsimp only [C, M]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.sub_mul]
    have e1 : A0 * d * (S1 * d) = A0 * S1 * d * d := by
      rw [← Int.mul_assoc (A0 * d) S1 d, Int.mul_assoc A0 d S1, Int.mul_comm d S1, ← Int.mul_assoc A0 S1 d]
    have e2 : B0 * p * (S1 * d) = B0 * S1 * p * d := by
      rw [← Int.mul_assoc (B0 * p) S1 d, Int.mul_assoc B0 p S1, Int.mul_comm p S1, ← Int.mul_assoc B0 S1 p]
    have e3 : A1 * d * (S0 * d) = A1 * S0 * d * d := by
      rw [← Int.mul_assoc (A1 * d) S0 d, Int.mul_assoc A1 d S0, Int.mul_comm d S0, ← Int.mul_assoc A1 S0 d]
    have e4 : B1 * p * (S0 * d) = B1 * S0 * p * d := by
      rw [← Int.mul_assoc (B1 * p) S0 d, Int.mul_assoc B1 p S0, Int.mul_comm p S0, ← Int.mul_assoc B1 S0 p]
    omega
  omega

def evalDiagramFrom : (cs : List FeeFrac) → AllPos cs → FeeFrac → (p d : Int) → 0 < d → QVal
  | [], _, acc, _, _, _ => ⟨acc.fee, 1, by omega⟩
  | c :: rest, hpos, acc, p, d, hd =>
    if p ≤ (acc.size + c.size) * d then
      ⟨(acc.fee * c.size - c.fee * acc.size) * d + c.fee * p,
       c.size * d,
       Int.mul_pos (hpos c (by simp)) hd⟩
    else
      evalDiagramFrom rest (fun x hx => hpos x (by simp [hx])) (FeeFrac.add acc c) p d hd

def evalDiagram (cs : List FeeFrac) (hpos : AllPos cs) (p d : Int) (hd : 0 < d) : QVal :=
  evalDiagramFrom cs hpos FeeFrac.empty p d hd

theorem evalDiagramFrom_at_start (cs : List FeeFrac) (hpos : AllPos cs) (acc : FeeFrac)
    (d : Int) (hd : 0 < d) :
    QVal.eqv (evalDiagramFrom cs hpos acc (acc.size * d) d hd) ⟨acc.fee, 1, by omega⟩ := by
  cases cs with
  | nil => simp [evalDiagramFrom, QVal.eqv]
  | cons c rest =>
    have hc : 0 < c.size := hpos c (by simp)
    have hle : acc.size * d ≤ (acc.size + c.size) * d := by
      rw [Int.add_mul]
      have : 0 < c.size * d := Int.mul_pos hc hd
      omega
    simp only [evalDiagramFrom, hle, ite_true, QVal.eqv]
    rw [Int.mul_one, Int.sub_mul, ← Int.mul_assoc c.fee acc.size d]
    have h1 : acc.fee * c.size * d = acc.fee * (c.size * d) := Int.mul_assoc _ _ _
    omega

theorem evalDiagramFrom_at_end_cons (c : FeeFrac) (rest : List FeeFrac)
    (hpos : AllPos (c :: rest)) (acc : FeeFrac) (d : Int) (hd : 0 < d) :
    QVal.eqv (evalDiagramFrom (c :: rest) hpos acc ((acc.size + c.size) * d) d hd)
             ⟨acc.fee + c.fee, 1, by omega⟩ := by
  simp only [evalDiagramFrom, Int.le_refl, ite_true, QVal.eqv]
  rw [Int.mul_one, Int.sub_mul, Int.add_mul, Int.mul_add]
  have e1 : c.fee * (acc.size * d) = c.fee * acc.size * d := (Int.mul_assoc _ _ _).symm
  have e2 : (acc.fee + c.fee) * (c.size * d) = acc.fee * c.size * d + c.fee * (c.size * d) := by
    rw [Int.add_mul, Int.mul_assoc]
  omega

theorem evalDiagramFrom_cons_eq_end_point (c : FeeFrac) (rest : List FeeFrac)
    (hpos : AllPos (c :: rest)) (acc : FeeFrac) (p d : Int) (hd : 0 < d)
    (hge : (acc.size + c.size) * d ≤ p) :
    QVal.eqv (evalDiagramFrom (c :: rest) hpos acc p d hd)
             (evalDiagramFrom rest (fun x hx => hpos x (by simp [hx])) (FeeFrac.add acc c) p d hd) := by
  cases Int.lt_or_eq_of_le hge with
  | inl hlt =>
    have hnot : ¬ p ≤ (acc.size + c.size) * d := by omega
    simp only [evalDiagramFrom, hnot, ite_false, QVal.eqv]
  | inr heq =>
    subst heq
    have h1 := evalDiagramFrom_at_end_cons c rest hpos acc d hd
    have h2 := evalDiagramFrom_at_start rest (fun x hx => hpos x (by simp [hx])) (FeeFrac.add acc c) d hd
    simp only [FeeFrac.add] at h2
    exact QVal.eqv_trans h1 (QVal.eqv_symm h2)

theorem evalDiagramFrom_ge_end (cs : List FeeFrac) (hpos : AllPos cs) (acc : FeeFrac)
    (p d : Int) (hd : 0 < d) (hge : (acc.size + (sumFeeFrac cs).size) * d ≤ p) :
    QVal.eqv (evalDiagramFrom cs hpos acc p d hd) ⟨acc.fee + (sumFeeFrac cs).fee, 1, by omega⟩ := by
  induction cs generalizing acc with
  | nil =>
    simp [evalDiagramFrom, sumFeeFrac, FeeFrac.empty, QVal.eqv]
  | cons c rest ih =>
    have hrest : AllPos rest := fun x hx => hpos x (by simp [hx])
    have hrsize : 0 ≤ (sumFeeFrac rest).size := sumFeeFrac_nonneg_size rest hrest
    have hstep : (acc.size + c.size) * d ≤ p := by
      simp only [sumFeeFrac, FeeFrac.add] at hge
      have hmul : (acc.size + c.size) * d ≤ (acc.size + (c.size + (sumFeeFrac rest).size)) * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have h1 := evalDiagramFrom_cons_eq_end_point c rest hpos acc p d hd hstep
    have hge' : ((FeeFrac.add acc c).size + (sumFeeFrac rest).size) * d ≤ p := by
      simp only [sumFeeFrac, FeeFrac.add] at hge ⊢
      have : acc.size + c.size + (sumFeeFrac rest).size = acc.size + (c.size + (sumFeeFrac rest).size) := by omega
      rw [this]
      exact hge
    have h2 := ih hrest (FeeFrac.add acc c) hge'
    have h3 := QVal.eqv_trans h1 h2
    simp only [sumFeeFrac, FeeFrac.add] at h3 ⊢
    have hfee : acc.fee + c.fee + (sumFeeFrac rest).fee = acc.fee + (c.fee + (sumFeeFrac rest).fee) := by omega
    rw [← hfee]
    exact h3

theorem evalDiagram_ge_total (cs : List FeeFrac) (hpos : AllPos cs)
    (p d : Int) (hd : 0 < d) (hge : (sumFeeFrac cs).size * d ≤ p) :
    QVal.eqv (evalDiagram cs hpos p d hd) ⟨(sumFeeFrac cs).fee, 1, by omega⟩ := by
  have h := evalDiagramFrom_ge_end cs hpos FeeFrac.empty p d hd (by simpa [FeeFrac.empty] using hge)
  simpa [evalDiagram, FeeFrac.empty] using h

def LoopInv (c0 c1 : List FeeFrac) (h0 : AllPos c0) (h1 : AllPos c1)
    (acc0 acc1 : FeeFrac) (b0 b1 : Bool) : Prop :=
  (match c0 with | [] => True | x0 :: _ => acc1.size < acc0.size + x0.size) ∧
  (match c1 with | [] => True | x1 :: _ => acc0.size < acc1.size + x1.size) ∧
  (let xL := max acc0.size acc1.size
   (b0 = false → QVal.le (evalDiagramFrom c0 h0 acc0 xL 1 (by omega))
                         (evalDiagramFrom c1 h1 acc1 xL 1 (by omega))) ∧
   (b1 = false → QVal.le (evalDiagramFrom c1 h1 acc1 xL 1 (by omega))
                         (evalDiagramFrom c0 h0 acc0 xL 1 (by omega))))

def LoopSpec (c0 c1 : List FeeFrac) (h0 : AllPos c0) (h1 : AllPos c1)
    (acc0 acc1 : FeeFrac) (b0 b1 : Bool) (res : PartOrd) : Prop :=
  let xL := max acc0.size acc1.size
  match res with
  | .eq =>
    b0 = false ∧ b1 = false ∧
    (∀ p d (hd : 0 < d), xL * d ≤ p →
      QVal.eqv (evalDiagramFrom c0 h0 acc0 p d hd) (evalDiagramFrom c1 h1 acc1 p d hd))
  | .gt =>
    b1 = false ∧
    (∀ p d (hd : 0 < d), xL * d ≤ p →
      QVal.le (evalDiagramFrom c1 h1 acc1 p d hd) (evalDiagramFrom c0 h0 acc0 p d hd)) ∧
    (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, xL * d ≤ p ∧
      QVal.lt (evalDiagramFrom c1 h1 acc1 p d hd) (evalDiagramFrom c0 h0 acc0 p d hd))
  | .lt =>
    b0 = false ∧
    (∀ p d (hd : 0 < d), xL * d ≤ p →
      QVal.le (evalDiagramFrom c0 h0 acc0 p d hd) (evalDiagramFrom c1 h1 acc1 p d hd)) ∧
    (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, xL * d ≤ p ∧
      QVal.lt (evalDiagramFrom c0 h0 acc0 p d hd) (evalDiagramFrom c1 h1 acc1 p d hd))
  | .unordered =>
    (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, xL * d ≤ p ∧
      QVal.lt (evalDiagramFrom c1 h1 acc1 p d hd) (evalDiagramFrom c0 h0 acc0 p d hd)) ∧
    (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, xL * d ≤ p ∧
      QVal.lt (evalDiagramFrom c0 h0 acc0 p d hd) (evalDiagramFrom c1 h1 acc1 p d hd))

theorem seg_le_const_on_interval (x0 : FeeFrac) (r0 : List FeeFrac) (h0 : AllPos (x0 :: r0))
    (acc0 acc1 : FeeFrac) (xL p d : Int) (hd : 0 < d)
    (hL : xL * d ≤ p) (hR : p ≤ (acc0.size + x0.size) * d)
    (hEndL : QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 xL 1 (by omega)) ⟨acc1.fee, 1, by omega⟩)
    (hEndR : acc0.fee + x0.fee ≤ acc1.fee) (hxL : xL ≤ acc0.size + x0.size) :
    QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) ⟨acc1.fee, 1, by omega⟩ := by
  simp only [evalDiagramFrom, QVal.le, Int.mul_one, hxL, ite_true] at hEndL
  simp only [evalDiagramFrom, hR, ite_true, QVal.le]
  have hEndR' : (acc0.fee * x0.size - x0.fee * acc0.size + x0.fee * (acc0.size + x0.size)) * 1 ≤
                (acc1.fee + 0 * (acc0.size + x0.size)) * x0.size := by
    rw [Int.mul_add, Int.mul_one, Int.zero_mul, Int.add_zero]
    have hmul : (acc0.fee + x0.fee) * x0.size ≤ acc1.fee * x0.size :=
      Int.mul_le_mul_of_nonneg_right hEndR (by have := h0 x0 (by simp); omega)
    rw [Int.add_mul] at hmul
    omega
  have hEndL' : (acc0.fee * x0.size - x0.fee * acc0.size + x0.fee * xL) * 1 ≤
                (acc1.fee + 0 * xL) * x0.size := by
    rw [Int.mul_one, Int.zero_mul, Int.add_zero]
    exact hEndL
  have hseg := linear_seg_le_of_endpoints
    (acc0.fee * x0.size - x0.fee * acc0.size) x0.fee x0.size
    acc1.fee 0 1 xL (acc0.size + x0.size) p d hd hL hR hEndL' hEndR'
  simp only [Int.zero_mul, Int.add_zero, Int.one_mul] at hseg
  have heq1 : ((acc0.fee * x0.size - x0.fee * acc0.size) * d + x0.fee * p) * 1 * d =
              ((acc0.fee * x0.size - x0.fee * acc0.size) * d + x0.fee * p) * d := by
    rw [Int.mul_one]
  have heq2 : (acc1.fee * d) * (x0.size * d) = (acc1.fee * (x0.size * d)) * d := by
    rw [Int.mul_assoc acc1.fee d (x0.size * d), Int.mul_comm d (x0.size * d), ← Int.mul_assoc acc1.fee (x0.size * d) d]
  exact int_mul_le_of_pos hd (by omega)

theorem const_le_seg_on_interval (x0 : FeeFrac) (r0 : List FeeFrac) (h0 : AllPos (x0 :: r0))
    (acc0 acc1 : FeeFrac) (xL p d : Int) (hd : 0 < d)
    (hL : xL * d ≤ p) (hR : p ≤ (acc0.size + x0.size) * d)
    (hEndL : QVal.le ⟨acc1.fee, 1, by omega⟩ (evalDiagramFrom (x0 :: r0) h0 acc0 xL 1 (by omega)))
    (hEndR : acc1.fee ≤ acc0.fee + x0.fee) (hxL : xL ≤ acc0.size + x0.size) :
    QVal.le ⟨acc1.fee, 1, by omega⟩ (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) := by
  simp only [evalDiagramFrom, QVal.le, Int.mul_one, hxL, ite_true] at hEndL
  simp only [evalDiagramFrom, hR, ite_true, QVal.le]
  have hEndR' : (acc1.fee + 0 * (acc0.size + x0.size)) * x0.size ≤
                (acc0.fee * x0.size - x0.fee * acc0.size + x0.fee * (acc0.size + x0.size)) * 1 := by
    rw [Int.zero_mul, Int.add_zero, Int.mul_one, Int.mul_add]
    have hmul : acc1.fee * x0.size ≤ (acc0.fee + x0.fee) * x0.size :=
      Int.mul_le_mul_of_nonneg_right hEndR (by have := h0 x0 (by simp); omega)
    rw [Int.add_mul] at hmul
    omega
  have hEndL' : (acc1.fee + 0 * xL) * x0.size ≤
                (acc0.fee * x0.size - x0.fee * acc0.size + x0.fee * xL) * 1 := by
    rw [Int.mul_one, Int.zero_mul, Int.add_zero]
    exact hEndL
  have hseg := linear_seg_le_of_endpoints
    acc1.fee 0 1
    (acc0.fee * x0.size - x0.fee * acc0.size) x0.fee x0.size
    xL (acc0.size + x0.size) p d hd hL hR hEndL' hEndR'
  simp only [Int.zero_mul, Int.add_zero, Int.one_mul] at hseg
  have heq1 : (acc1.fee * d) * (x0.size * d) = (acc1.fee * (x0.size * d)) * d := by
    rw [Int.mul_assoc acc1.fee d (x0.size * d), Int.mul_comm d (x0.size * d), ← Int.mul_assoc acc1.fee (x0.size * d) d]
  have heq2 : ((acc0.fee * x0.size - x0.fee * acc0.size) * d + x0.fee * p) * d =
              ((acc0.fee * x0.size - x0.fee * acc0.size) * d + x0.fee * p) * 1 * d := by
    rw [Int.mul_one]
  exact int_mul_le_of_pos hd (by omega)

theorem seg_le_seg_on_interval (x0 : FeeFrac) (r0 : List FeeFrac) (h0 : AllPos (x0 :: r0))
    (x1 : FeeFrac) (r1 : List FeeFrac) (h1 : AllPos (x1 :: r1))
    (acc0 acc1 : FeeFrac) (xL xR p d : Int) (hd : 0 < d)
    (hL : xL * d ≤ p) (hR : p ≤ xR * d)
    (hxR0 : xR ≤ acc0.size + x0.size) (hxR1 : xR ≤ acc1.size + x1.size)
    (hxL : xL ≤ xR)
    (hEndL : QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 xL 1 (by omega))
                     (evalDiagramFrom (x1 :: r1) h1 acc1 xL 1 (by omega)))
    (hEndR : QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 xR 1 (by omega))
                     (evalDiagramFrom (x1 :: r1) h1 acc1 xR 1 (by omega))) :
    QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)
            (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) := by
  have hp0 : p ≤ (acc0.size + x0.size) * d := by
    have := Int.mul_le_mul_of_nonneg_right hxR0 (by omega : 0 ≤ d); omega
  have hp1 : p ≤ (acc1.size + x1.size) * d := by
    have := Int.mul_le_mul_of_nonneg_right hxR1 (by omega : 0 ≤ d); omega
  have hxL0 : xL ≤ acc0.size + x0.size := by omega
  have hxL1 : xL ≤ acc1.size + x1.size := by omega
  simp only [evalDiagramFrom, QVal.le, Int.mul_one, hxL0, hxL1, ite_true] at hEndL
  simp only [evalDiagramFrom, QVal.le, Int.mul_one, hxR0, hxR1, ite_true] at hEndR
  simp only [evalDiagramFrom, hp0, hp1, ite_true, QVal.le]
  exact linear_seg_le_of_endpoints
    (acc0.fee * x0.size - x0.fee * acc0.size) x0.fee x0.size
    (acc1.fee * x1.size - x1.fee * acc1.size) x1.fee x1.size
    xL xR p d hd hL hR hEndL hEndR

theorem eval_cmp_at_p0 (x0 : FeeFrac) (r0 : List FeeFrac) (h0 : AllPos (x0 :: r0))
    (x1 : FeeFrac) (r1 : List FeeFrac) (h1 : AllPos (x1 :: r1))
    (acc0 acc1 : FeeFrac) (hle : acc0.size + x0.size ≤ acc1.size + x1.size) :
    let p0 := FeeFrac.add acc0 x0
    let p1 := FeeFrac.add acc1 x1
    let v0 := evalDiagramFrom (x0 :: r0) h0 acc0 p0.size 1 (by omega)
    let v1 := evalDiagramFrom (x1 :: r1) h1 acc1 p0.size 1 (by omega)
    let cmp := feeRateCompare (FeeFrac.sub p0 acc1) (FeeFrac.sub p1 acc1)
    (cmp = .gt ↔ QVal.lt v1 v0) ∧
    (cmp = .lt ↔ QVal.lt v0 v1) ∧
    (cmp = .eq ↔ QVal.eqv v0 v1) := by
  intro p0 p1 v0 v1 cmp
  have hx0 : 0 < x0.size := h0 x0 (by simp)
  have hx1 : 0 < x1.size := h1 x1 (by simp)
  have hv0 : QVal.eqv v0 ⟨acc0.fee + x0.fee, 1, by omega⟩ := by
    have := evalDiagramFrom_at_end_cons x0 r0 h0 acc0 1 (by omega)
    simp only [Int.mul_one] at this
    exact this
  have h1le : (acc0.size + x0.size) ≤ (acc1.size + x1.size) * 1 := by omega
  have hv1eq : v1 = ⟨(acc1.fee * x1.size - x1.fee * acc1.size) * 1 + x1.fee * (acc0.size + x0.size),
                     x1.size * 1, Int.mul_pos hx1 (by omega)⟩ := by
    simp only [v1, p0, FeeFrac.add, evalDiagramFrom, h1le, ite_true]
  have hcross : (FeeFrac.sub p0 acc1).fee * (FeeFrac.sub p1 acc1).size -
                (FeeFrac.sub p1 acc1).fee * (FeeFrac.sub p0 acc1).size =
                (acc0.fee + x0.fee) * x1.size -
                ((acc1.fee * x1.size - x1.fee * acc1.size) + x1.fee * (acc0.size + x0.size)) := by
    simp only [FeeFrac.sub, FeeFrac.add, p0, p1]
    have hsz : acc1.size + x1.size - acc1.size = x1.size := by omega
    have hfe : acc1.fee + x1.fee - acc1.fee = x1.fee := by omega
    rw [hsz, hfe, Int.sub_mul, Int.mul_sub]
    omega
  have hcmp_gt : cmp = .gt ↔ (FeeFrac.sub p1 acc1).fee * (FeeFrac.sub p0 acc1).size <
                              (FeeFrac.sub p0 acc1).fee * (FeeFrac.sub p1 acc1).size :=
    compare_int_eq_gt_iff _ _
  have hcmp_lt : cmp = .lt ↔ (FeeFrac.sub p0 acc1).fee * (FeeFrac.sub p1 acc1).size <
                              (FeeFrac.sub p1 acc1).fee * (FeeFrac.sub p0 acc1).size :=
    compare_int_eq_lt_iff _ _
  have hcmp_eq : cmp = .eq ↔ (FeeFrac.sub p0 acc1).fee * (FeeFrac.sub p1 acc1).size =
                              (FeeFrac.sub p1 acc1).fee * (FeeFrac.sub p0 acc1).size :=
    compare_int_eq_eq_iff _ _
  have hqv_gt : QVal.lt v1 v0 ↔
      (acc1.fee * x1.size - x1.fee * acc1.size) + x1.fee * (acc0.size + x0.size) <
      (acc0.fee + x0.fee) * x1.size := by
    constructor
    · intro h
      have h' := QVal.lt_of_eqv_right (QVal.eqv_symm hv0) h
      rw [hv1eq] at h'
      unfold QVal.lt at h'
      simp only [Int.mul_one] at h'
      exact h'
    · intro h
      apply QVal.lt_of_eqv_right hv0
      rw [hv1eq]
      unfold QVal.lt
      simp only [Int.mul_one]
      exact h
  have hqv_lt : QVal.lt v0 v1 ↔
      (acc0.fee + x0.fee) * x1.size <
      (acc1.fee * x1.size - x1.fee * acc1.size) + x1.fee * (acc0.size + x0.size) := by
    constructor
    · intro h
      have h' := QVal.lt_of_eqv_left (QVal.eqv_symm hv0) h
      rw [hv1eq] at h'
      unfold QVal.lt at h'
      simp only [Int.mul_one] at h'
      exact h'
    · intro h
      apply QVal.lt_of_eqv_left hv0
      rw [hv1eq]
      unfold QVal.lt
      simp only [Int.mul_one]
      exact h
  have hqv_eq : QVal.eqv v0 v1 ↔
      (acc0.fee + x0.fee) * x1.size =
      (acc1.fee * x1.size - x1.fee * acc1.size) + x1.fee * (acc0.size + x0.size) := by
    constructor
    · intro h
      have h' := QVal.eqv_trans (QVal.eqv_symm hv0) h
      rw [hv1eq] at h'
      unfold QVal.eqv at h'
      simp only [Int.mul_one] at h'
      exact h'
    · intro h
      apply QVal.eqv_trans hv0
      rw [hv1eq]
      unfold QVal.eqv
      simp only [Int.mul_one]
      exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [hcmp_gt, hqv_gt]; omega
  · rw [hcmp_lt, hqv_lt]; omega
  · rw [hcmp_eq, hqv_eq]; omega

theorem compareChunksLoop_spec :
    ∀ n c0 c1 (h0 : AllPos c0) (h1 : AllPos c1) acc0 acc1 b0 b1,
      c0.length + c1.length = n →
      LoopInv c0 c1 h0 h1 acc0 acc1 b0 b1 →
      LoopSpec c0 c1 h0 h1 acc0 acc1 b0 b1 (compareChunksLoop c0 c1 acc0 acc1 b0 b1) := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih c0 c1 h0 h1 acc0 acc1 b0 b1 hn hinv
  rcases hinv with ⟨hinv0, hinv1, hEnd0, hEnd1⟩
  rw [compareChunksLoop.eq_def]
  cases c0 with
  | nil =>
    cases c1 with
    | nil =>
      dsimp only
      simp only [LoopSpec]
      have h0le : b0 = false → acc0.fee ≤ acc1.fee := by
        intro hb; have := hEnd0 hb; simp [evalDiagramFrom, QVal.le] at this; omega
      have h1le : b1 = false → acc1.fee ≤ acc0.fee := by
        intro hb; have := hEnd1 hb; simp [evalDiagramFrom, QVal.le] at this; omega
      cases b0 <;> cases b1 <;> simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      · refine ⟨trivial, trivial, ?_⟩
        intro p d hd _
        have := h0le rfl; have := h1le rfl
        simp [evalDiagramFrom, QVal.eqv]; omega
      · refine ⟨trivial, ?_, Or.inl trivial⟩
        intro p d hd _
        have := h0le rfl
        simp [evalDiagramFrom, QVal.le]; omega
      · refine ⟨trivial, ?_, Or.inl trivial⟩
        intro p d hd _
        have := h1le rfl
        simp [evalDiagramFrom, QVal.le]; omega
      · exact ⟨Or.inl trivial, Or.inl trivial⟩
    | cons x1 r1 =>
      dsimp only
      have hx1 : 0 < x1.size := h1 x1 (by simp)
      have h1' : AllPos r1 := fun x hx => h1 x (by simp [hx])
      let p1 := FeeFrac.add acc1 x1
      let cmp := feeRateCompare (FeeFrac.sub p1 acc0) ⟨0, 1⟩
      have hcmp_gt : cmp = .gt ↔ acc0.fee < acc1.fee + x1.fee := by
        unfold cmp feeRateCompare
        rw [compare_int_eq_gt_iff]
        simp only [FeeFrac.sub, FeeFrac.add, p1, Int.mul_one, Int.zero_mul]
        omega
      have hcmp_lt : cmp = .lt ↔ acc1.fee + x1.fee < acc0.fee := by
        unfold cmp feeRateCompare
        rw [compare_int_eq_lt_iff]
        simp only [FeeFrac.sub, FeeFrac.add, p1, Int.mul_one, Int.zero_mul]
        omega
      have hcmp_eq : cmp = .eq ↔ acc1.fee + x1.fee = acc0.fee := by
        unfold cmp feeRateCompare
        rw [compare_int_eq_eq_iff]
        simp only [FeeFrac.sub, FeeFrac.add, p1, Int.mul_one, Int.zero_mul]
        omega
      let b1' := b1 || (cmp == .gt)
      let b0' := b0 || (cmp == .lt)
      have hxL_le : max acc0.size acc1.size ≤ p1.size := by
        simp only [p1, FeeFrac.add]; omega
      have hvp1 : QVal.eqv (evalDiagramFrom (x1 :: r1) h1 acc1 p1.size 1 (by omega)) ⟨acc1.fee + x1.fee, 1, by omega⟩ := by
        have := evalDiagramFrom_at_end_cons x1 r1 h1 acc1 1 (by omega)
        simp only [Int.mul_one] at this; exact this
      have hwit0 : b0' = true → (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
          QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom [] h0 acc0 p d hd)) := by
        intro hb
        cases hb0 : b0
        · right
          simp only [b0', hb0, Bool.false_or, beq_iff_eq] at hb
          have hlt : acc1.fee + x1.fee < acc0.fee := hcmp_lt.mp hb
          refine ⟨p1.size, 1, by omega, by omega, ?_⟩
          apply QVal.lt_of_eqv_left hvp1
          simp [evalDiagramFrom, QVal.lt]; omega
        · exact Or.inl rfl
      have hwit1 : b1' = true → (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
          QVal.lt (evalDiagramFrom [] h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
        intro hb
        cases hb1 : b1
        · right
          simp only [b1', hb1, Bool.false_or, beq_iff_eq] at hb
          have hlt : acc0.fee < acc1.fee + x1.fee := hcmp_gt.mp hb
          refine ⟨p1.size, 1, by omega, by omega, ?_⟩
          apply QVal.lt_of_eqv_right hvp1
          simp [evalDiagramFrom, QVal.lt]; omega
        · exact Or.inl rfl
      by_cases hboth : b0' && b1'
      · have hb0t : b0' = true := (Bool.and_eq_true _ _).mp hboth |>.1
        have hb1t : b1' = true := (Bool.and_eq_true _ _).mp hboth |>.2
        simp only [b0', b1', cmp, p1] at hboth ⊢
        simp only [hboth, ite_true, LoopSpec]
        exact ⟨hwit0 hb0t, hwit1 hb1t⟩
      · simp only [b0', b1', cmp, p1] at hboth ⊢
        rw [ite_eq_right (fun h => absurd h hboth)]
        have hinv' : LoopInv [] r1 h0 h1' acc0 p1 b0' b1' := by
          refine ⟨trivial, ?_, ?_, ?_⟩
          · cases r1 with
            | nil => trivial
            | cons y ys =>
              have hy : 0 < y.size := h1' y (by simp)
              simp only [p1, FeeFrac.add]; omega
          · intro hb0f
            have hcmp_ne_lt : cmp ≠ .lt := by
              intro h; simp [b0', h] at hb0f
            have hle : acc0.fee ≤ acc1.fee + x1.fee := by
              cases hcmp : cmp with
              | lt => exact absurd hcmp hcmp_ne_lt
              | eq => have := hcmp_eq.mp hcmp; omega
              | gt => have := hcmp_gt.mp hcmp; omega
            have hmax : max acc0.size p1.size = p1.size := by simp only [p1, FeeFrac.add]; omega
            rw [hmax]
            have hst := evalDiagramFrom_at_start r1 h1' p1 1 (by omega)
            simp only [Int.mul_one] at hst
            apply QVal.le_of_eqv_right hst
            simp [evalDiagramFrom, p1, FeeFrac.add, QVal.le]; omega
          · intro hb1f
            have hcmp_ne_gt : cmp ≠ .gt := by
              intro h; simp [b1', h] at hb1f
            have hle : acc1.fee + x1.fee ≤ acc0.fee := by
              cases hcmp : cmp with
              | gt => exact absurd hcmp hcmp_ne_gt
              | eq => have := hcmp_eq.mp hcmp; omega
              | lt => have := hcmp_lt.mp hcmp; omega
            have hmax : max acc0.size p1.size = p1.size := by simp only [p1, FeeFrac.add]; omega
            rw [hmax]
            have hst := evalDiagramFrom_at_start r1 h1' p1 1 (by omega)
            simp only [Int.mul_one] at hst
            apply QVal.le_of_eqv_left hst
            simp [evalDiagramFrom, p1, FeeFrac.add, QVal.le]; omega
        have hrec := ih r1.length (by simp at hn; omega) [] r1 h0 h1' acc0 p1 b0' b1' (by simp) hinv'
        have hmax' : max acc0.size p1.size = p1.size := by simp only [p1, FeeFrac.add]; omega
        have hlift0 : b0' = false →
            (∀ p d (hd : 0 < d), p1.size * d ≤ p →
              QVal.le (evalDiagramFrom [] h0 acc0 p d hd) (evalDiagramFrom r1 h1' p1 p d hd)) →
            (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
              QVal.le (evalDiagramFrom [] h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
          intro hb0f htail p d hd hp
          have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
          have hcmp_ne_lt : cmp ≠ .lt := by intro h; simp [b0', h] at hb0f
          have hEndR : acc0.fee ≤ acc1.fee + x1.fee := by
            cases hcmp : cmp with
            | lt => exact absurd hcmp hcmp_ne_lt
            | eq => have := hcmp_eq.mp hcmp; omega
            | gt => have := hcmp_gt.mp hcmp; omega
          by_cases hle : p ≤ p1.size * d
          · exact const_le_seg_on_interval x1 r1 h1 acc1 acc0 (max acc0.size acc1.size) p d hd hp hle (hEnd0 hb0_old) hEndR hxL_le
          · have hge : (acc1.size + x1.size) * d ≤ p := by simp only [p1, FeeFrac.add] at hle; omega
            have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge
            exact QVal.le_of_eqv_right heqv (htail p d hd hge)
        have hlift1 : b1' = false →
            (∀ p d (hd : 0 < d), p1.size * d ≤ p →
              QVal.le (evalDiagramFrom r1 h1' p1 p d hd) (evalDiagramFrom [] h0 acc0 p d hd)) →
            (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
              QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom [] h0 acc0 p d hd)) := by
          intro hb1f htail p d hd hp
          have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
          have hcmp_ne_gt : cmp ≠ .gt := by intro h; simp [b1', h] at hb1f
          have hEndR : acc1.fee + x1.fee ≤ acc0.fee := by
            cases hcmp : cmp with
            | gt => exact absurd hcmp hcmp_ne_gt
            | eq => have := hcmp_eq.mp hcmp; omega
            | lt => have := hcmp_lt.mp hcmp; omega
          by_cases hle : p ≤ p1.size * d
          · exact seg_le_const_on_interval x1 r1 h1 acc1 acc0 (max acc0.size acc1.size) p d hd hp hle (hEnd1 hb1_old) hEndR hxL_le
          · have hge : (acc1.size + x1.size) * d ≤ p := by simp only [p1, FeeFrac.add] at hle; omega
            have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge
            exact QVal.le_of_eqv_left heqv (htail p d hd hge)
        have hliftW0 : (b0' = true ∨ ∃ p d, ∃ hd : 0 < d, p1.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom r1 h1' p1 p d hd) (evalDiagramFrom [] h0 acc0 p d hd)) →
            (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
              QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom [] h0 acc0 p d hd)) := by
          intro h
          rcases h with hb | ⟨p, d, hd, hp, hlt⟩
          · exact hwit0 hb
          · right
            have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hp
            have hp' : max acc0.size acc1.size * d ≤ p := by
              have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
            exact ⟨p, d, hd, hp', QVal.lt_of_eqv_left heqv hlt⟩
        have hliftW1 : (b1' = true ∨ ∃ p d, ∃ hd : 0 < d, p1.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom [] h0 acc0 p d hd) (evalDiagramFrom r1 h1' p1 p d hd)) →
            (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
              QVal.lt (evalDiagramFrom [] h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
          intro h
          rcases h with hb | ⟨p, d, hd, hp, hlt⟩
          · exact hwit1 hb
          · right
            have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hp
            have hp' : max acc0.size acc1.size * d ≤ p := by
              have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
            exact ⟨p, d, hd, hp', QVal.lt_of_eqv_right heqv hlt⟩
        cases hres : compareChunksLoop [] r1 acc0 p1 b0' b1' <;> simp only [hres, LoopSpec, hmax'] at hrec ⊢
        · rcases hrec with ⟨hb0f, hle, hw⟩
          have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
          exact ⟨hb0_old, hlift0 hb0f hle, hliftW1 hw⟩
        · rcases hrec with ⟨hb0f, hb1f, heqv⟩
          have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
          have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
          refine ⟨hb0_old, hb1_old, ?_⟩
          intro p d hd hp
          rw [QVal.eqv_iff]
          exact ⟨hlift0 hb0f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).1) p d hd hp,
                 hlift1 hb1f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).2) p d hd hp⟩
        · rcases hrec with ⟨hb1f, hle, hw⟩
          have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
          exact ⟨hb1_old, hlift1 hb1f hle, hliftW0 hw⟩
        · rcases hrec with ⟨hw0, hw1⟩
          exact ⟨hliftW0 hw0, hliftW1 hw1⟩
  | cons x0 r0 =>
    cases c1 with
    | nil =>
      dsimp only
      have hx0 : 0 < x0.size := h0 x0 (by simp)
      have h0' : AllPos r0 := fun x hx => h0 x (by simp [hx])
      let p0 := FeeFrac.add acc0 x0
      let cmp := feeRateCompare (FeeFrac.sub p0 acc1) ⟨0, 1⟩
      have hcmp_gt : cmp = .gt ↔ acc1.fee < acc0.fee + x0.fee := by
        unfold cmp feeRateCompare
        rw [compare_int_eq_gt_iff]
        simp only [FeeFrac.sub, FeeFrac.add, p0, Int.mul_one, Int.zero_mul]
        omega
      have hcmp_lt : cmp = .lt ↔ acc0.fee + x0.fee < acc1.fee := by
        unfold cmp feeRateCompare
        rw [compare_int_eq_lt_iff]
        simp only [FeeFrac.sub, FeeFrac.add, p0, Int.mul_one, Int.zero_mul]
        omega
      have hcmp_eq : cmp = .eq ↔ acc0.fee + x0.fee = acc1.fee := by
        unfold cmp feeRateCompare
        rw [compare_int_eq_eq_iff]
        simp only [FeeFrac.sub, FeeFrac.add, p0, Int.mul_one, Int.zero_mul]
        omega
      let b0' := b0 || (cmp == .gt)
      let b1' := b1 || (cmp == .lt)
      have hxL_le : max acc0.size acc1.size ≤ p0.size := by
        simp only [p0, FeeFrac.add]; omega
      have hvp0 : QVal.eqv (evalDiagramFrom (x0 :: r0) h0 acc0 p0.size 1 (by omega)) ⟨acc0.fee + x0.fee, 1, by omega⟩ := by
        have := evalDiagramFrom_at_end_cons x0 r0 h0 acc0 1 (by omega)
        simp only [Int.mul_one] at this; exact this
      have hwit0 : b0' = true → (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
          QVal.lt (evalDiagramFrom [] h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
        intro hb
        cases hb0 : b0
        · right
          simp only [b0', hb0, Bool.false_or, beq_iff_eq] at hb
          have hlt : acc1.fee < acc0.fee + x0.fee := hcmp_gt.mp hb
          refine ⟨p0.size, 1, by omega, by omega, ?_⟩
          apply QVal.lt_of_eqv_right hvp0
          simp [evalDiagramFrom, QVal.lt]; omega
        · exact Or.inl rfl
      have hwit1 : b1' = true → (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
          QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom [] h1 acc1 p d hd)) := by
        intro hb
        cases hb1 : b1
        · right
          simp only [b1', hb1, Bool.false_or, beq_iff_eq] at hb
          have hlt : acc0.fee + x0.fee < acc1.fee := hcmp_lt.mp hb
          refine ⟨p0.size, 1, by omega, by omega, ?_⟩
          apply QVal.lt_of_eqv_left hvp0
          simp [evalDiagramFrom, QVal.lt]; omega
        · exact Or.inl rfl
      by_cases hboth : b0' && b1'
      · have hb0t : b0' = true := (Bool.and_eq_true _ _).mp hboth |>.1
        have hb1t : b1' = true := (Bool.and_eq_true _ _).mp hboth |>.2
        simp only [b0', b1', cmp, p0] at hboth ⊢
        simp only [hboth, ite_true, LoopSpec]
        exact ⟨hwit0 hb0t, hwit1 hb1t⟩
      · simp only [b0', b1', cmp, p0] at hboth ⊢
        rw [ite_eq_right (fun h => absurd h hboth)]
        have hinv' : LoopInv r0 [] h0' h1 p0 acc1 b0' b1' := by
          refine ⟨?_, trivial, ?_, ?_⟩
          · cases r0 with
            | nil => trivial
            | cons y ys =>
              have hy : 0 < y.size := h0' y (by simp)
              simp only [p0, FeeFrac.add]; omega
          · intro hb0f
            have hcmp_ne_gt : cmp ≠ .gt := by intro h; simp [b0', h] at hb0f
            have hle : acc0.fee + x0.fee ≤ acc1.fee := by
              cases hcmp : cmp with
              | gt => exact absurd hcmp hcmp_ne_gt
              | eq => have := hcmp_eq.mp hcmp; omega
              | lt => have := hcmp_lt.mp hcmp; omega
            have hmax : max p0.size acc1.size = p0.size := by simp only [p0, FeeFrac.add]; omega
            rw [hmax]
            have hst := evalDiagramFrom_at_start r0 h0' p0 1 (by omega)
            simp only [Int.mul_one] at hst
            apply QVal.le_of_eqv_left hst
            simp [evalDiagramFrom, p0, FeeFrac.add, QVal.le]; omega
          · intro hb1f
            have hcmp_ne_lt : cmp ≠ .lt := by intro h; simp [b1', h] at hb1f
            have hle : acc1.fee ≤ acc0.fee + x0.fee := by
              cases hcmp : cmp with
              | lt => exact absurd hcmp hcmp_ne_lt
              | eq => have := hcmp_eq.mp hcmp; omega
              | gt => have := hcmp_gt.mp hcmp; omega
            have hmax : max p0.size acc1.size = p0.size := by simp only [p0, FeeFrac.add]; omega
            rw [hmax]
            have hst := evalDiagramFrom_at_start r0 h0' p0 1 (by omega)
            simp only [Int.mul_one] at hst
            apply QVal.le_of_eqv_right hst
            simp [evalDiagramFrom, p0, FeeFrac.add, QVal.le]; omega
        have hrec := ih r0.length (by simp at hn; omega) r0 [] h0' h1 p0 acc1 b0' b1' (by simp) hinv'
        have hmax' : max p0.size acc1.size = p0.size := by simp only [p0, FeeFrac.add]; omega
        have hlift0 : b0' = false →
            (∀ p d (hd : 0 < d), p0.size * d ≤ p →
              QVal.le (evalDiagramFrom r0 h0' p0 p d hd) (evalDiagramFrom [] h1 acc1 p d hd)) →
            (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
              QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom [] h1 acc1 p d hd)) := by
          intro hb0f htail p d hd hp
          have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
          have hcmp_ne_gt : cmp ≠ .gt := by intro h; simp [b0', h] at hb0f
          have hEndR : acc0.fee + x0.fee ≤ acc1.fee := by
            cases hcmp : cmp with
            | gt => exact absurd hcmp hcmp_ne_gt
            | eq => have := hcmp_eq.mp hcmp; omega
            | lt => have := hcmp_lt.mp hcmp; omega
          by_cases hle : p ≤ p0.size * d
          · exact seg_le_const_on_interval x0 r0 h0 acc0 acc1 (max acc0.size acc1.size) p d hd hp hle (hEnd0 hb0_old) hEndR hxL_le
          · have hge : (acc0.size + x0.size) * d ≤ p := by simp only [p0, FeeFrac.add] at hle; omega
            have heqv := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hge
            exact QVal.le_of_eqv_left heqv (htail p d hd hge)
        have hlift1 : b1' = false →
            (∀ p d (hd : 0 < d), p0.size * d ≤ p →
              QVal.le (evalDiagramFrom [] h1 acc1 p d hd) (evalDiagramFrom r0 h0' p0 p d hd)) →
            (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
              QVal.le (evalDiagramFrom [] h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
          intro hb1f htail p d hd hp
          have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
          have hcmp_ne_lt : cmp ≠ .lt := by intro h; simp [b1', h] at hb1f
          have hEndR : acc1.fee ≤ acc0.fee + x0.fee := by
            cases hcmp : cmp with
            | lt => exact absurd hcmp hcmp_ne_lt
            | eq => have := hcmp_eq.mp hcmp; omega
            | gt => have := hcmp_gt.mp hcmp; omega
          by_cases hle : p ≤ p0.size * d
          · exact const_le_seg_on_interval x0 r0 h0 acc0 acc1 (max acc0.size acc1.size) p d hd hp hle (hEnd1 hb1_old) hEndR hxL_le
          · have hge : (acc0.size + x0.size) * d ≤ p := by simp only [p0, FeeFrac.add] at hle; omega
            have heqv := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hge
            exact QVal.le_of_eqv_right heqv (htail p d hd hge)
        have hliftW0 : (b0' = true ∨ ∃ p d, ∃ hd : 0 < d, p0.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom [] h1 acc1 p d hd) (evalDiagramFrom r0 h0' p0 p d hd)) →
            (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
              QVal.lt (evalDiagramFrom [] h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
          intro h
          rcases h with hb | ⟨p, d, hd, hp, hlt⟩
          · exact hwit0 hb
          · right
            have heqv := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hp
            have hp' : max acc0.size acc1.size * d ≤ p := by
              have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
            exact ⟨p, d, hd, hp', QVal.lt_of_eqv_right heqv hlt⟩
        have hliftW1 : (b1' = true ∨ ∃ p d, ∃ hd : 0 < d, p0.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom r0 h0' p0 p d hd) (evalDiagramFrom [] h1 acc1 p d hd)) →
            (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
              QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom [] h1 acc1 p d hd)) := by
          intro h
          rcases h with hb | ⟨p, d, hd, hp, hlt⟩
          · exact hwit1 hb
          · right
            have heqv := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hp
            have hp' : max acc0.size acc1.size * d ≤ p := by
              have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
            exact ⟨p, d, hd, hp', QVal.lt_of_eqv_left heqv hlt⟩
        cases hres : compareChunksLoop r0 [] p0 acc1 b0' b1' <;> simp only [hres, LoopSpec, hmax'] at hrec ⊢
        · rcases hrec with ⟨hb0f, hle, hw⟩
          have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
          exact ⟨hb0_old, hlift0 hb0f hle, hliftW1 hw⟩
        · rcases hrec with ⟨hb0f, hb1f, heqv⟩
          have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
          have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
          refine ⟨hb0_old, hb1_old, ?_⟩
          intro p d hd hp
          rw [QVal.eqv_iff]
          exact ⟨hlift0 hb0f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).1) p d hd hp,
                 hlift1 hb1f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).2) p d hd hp⟩
        · rcases hrec with ⟨hb1f, hle, hw⟩
          have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
          exact ⟨hb1_old, hlift1 hb1f hle, hliftW0 hw⟩
        · rcases hrec with ⟨hw0, hw1⟩
          exact ⟨hliftW0 hw0, hliftW1 hw1⟩
    | cons x1 r1 =>
      dsimp only
      have hx0 : 0 < x0.size := h0 x0 (by simp)
      have hx1 : 0 < x1.size := h1 x1 (by simp)
      have h0' : AllPos r0 := fun x hx => h0 x (by simp [hx])
      have h1' : AllPos r1 := fun x hx => h1 x (by simp [hx])
      let p0 := FeeFrac.add acc0 x0
      let p1 := FeeFrac.add acc1 x1
      by_cases hgt : p0.size > p1.size
      · simp only [p0, p1] at hgt ⊢
        simp only [hgt, ite_true]
        let cmp := feeRateCompare (FeeFrac.sub p1 acc0) (FeeFrac.sub p0 acc0)
        let b1' := b1 || (cmp == .gt)
        let b0' := b0 || (cmp == .lt)
        have hle10 : acc1.size + x1.size ≤ acc0.size + x0.size := by
          simp only [FeeFrac.add] at hgt; omega
        have heval := eval_cmp_at_p0 x1 r1 h1 x0 r0 h0 acc1 acc0 hle10
        have hxL_le : max acc0.size acc1.size ≤ p1.size := by
          simp only [p1, FeeFrac.add]; omega
        have hwit0 : b0' = true → (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
          intro hb
          cases hb0 : b0
          · right
            simp only [b0', hb0, Bool.false_or, beq_iff_eq] at hb
            exact ⟨p1.size, 1, by omega, by omega, heval.2.1.mp hb⟩
          · exact Or.inl rfl
        have hwit1 : b1' = true → (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
          intro hb
          cases hb1 : b1
          · right
            simp only [b1', hb1, Bool.false_or, beq_iff_eq] at hb
            exact ⟨p1.size, 1, by omega, by omega, heval.1.mp hb⟩
          · exact Or.inl rfl
        by_cases hboth : b0' && b1'
        · have hb0t : b0' = true := (Bool.and_eq_true _ _).mp hboth |>.1
          have hb1t : b1' = true := (Bool.and_eq_true _ _).mp hboth |>.2
          simp only [b0', b1', cmp, p0, p1] at hboth ⊢
          simp only [hboth, ite_true, LoopSpec]
          exact ⟨hwit0 hb0t, hwit1 hb1t⟩
        · simp only [b0', b1', cmp, p0, p1] at hboth ⊢
          rw [ite_eq_right (fun h => absurd h hboth)]
          have hEndR0 : b0' = false →
              QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p1.size 1 (by omega))
                      (evalDiagramFrom (x1 :: r1) h1 acc1 p1.size 1 (by omega)) := by
            intro hb0f
            have hne : cmp ≠ .lt := by intro h; simp [b0', h] at hb0f
            cases hcmp : cmp with
            | lt => exact absurd hcmp hne
            | eq => exact ((QVal.eqv_iff _ _).mp (heval.2.2.mp hcmp)).2
            | gt => exact Int.le_of_lt (heval.1.mp hcmp)
          have hEndR1 : b1' = false →
              QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p1.size 1 (by omega))
                      (evalDiagramFrom (x0 :: r0) h0 acc0 p1.size 1 (by omega)) := by
            intro hb1f
            have hne : cmp ≠ .gt := by intro h; simp [b1', h] at hb1f
            cases hcmp : cmp with
            | gt => exact absurd hcmp hne
            | eq => exact ((QVal.eqv_iff _ _).mp (heval.2.2.mp hcmp)).1
            | lt => exact Int.le_of_lt (heval.2.1.mp hcmp)
          have hmax' : max acc0.size p1.size = p1.size := by simp only [p1, FeeFrac.add]; omega
          have heqvAtP1 : QVal.eqv (evalDiagramFrom (x1 :: r1) h1 acc1 p1.size 1 (by omega))
                                   (evalDiagramFrom r1 h1' p1 p1.size 1 (by omega)) := by
            have := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p1.size 1 (by omega)
              (by simp [p1, FeeFrac.add])
            exact this
          have hinv' : LoopInv (x0 :: r0) r1 h0 h1' acc0 p1 b0' b1' := by
            refine ⟨?_, ?_, ?_, ?_⟩
            · simp only [p1, FeeFrac.add] at hgt ⊢; omega
            · cases r1 with
              | nil => trivial
              | cons y ys =>
                have hy : 0 < y.size := h1' y (by simp)
                simp only [p1, FeeFrac.add]; omega
            · intro hb0f
              rw [hmax']
              exact QVal.le_of_eqv_right (QVal.eqv_symm heqvAtP1) (hEndR0 hb0f)
            · intro hb1f
              rw [hmax']
              exact QVal.le_of_eqv_left (QVal.eqv_symm heqvAtP1) (hEndR1 hb1f)
          have hrec := ih ((x0 :: r0).length + r1.length) (by simp at hn ⊢; omega) (x0 :: r0) r1 h0 h1' acc0 p1 b0' b1' rfl hinv'
          have hlift0 : b0' = false →
              (∀ p d (hd : 0 < d), p1.size * d ≤ p →
                QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom r1 h1' p1 p d hd)) →
              (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
                QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
            intro hb0f htail p d hd hp
            have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
            by_cases hle : p ≤ p1.size * d
            · exact seg_le_seg_on_interval x0 r0 h0 x1 r1 h1 acc0 acc1 (max acc0.size acc1.size) p1.size p d hd hp hle hle10 (by simp [p1, FeeFrac.add]) hxL_le (hEnd0 hb0_old) (hEndR0 hb0f)
            · have hge : (acc1.size + x1.size) * d ≤ p := by simp only [p1, FeeFrac.add] at hle; omega
              have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge
              exact QVal.le_of_eqv_right heqv (htail p d hd hge)
          have hlift1 : b1' = false →
              (∀ p d (hd : 0 < d), p1.size * d ≤ p →
                QVal.le (evalDiagramFrom r1 h1' p1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) →
              (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
                QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
            intro hb1f htail p d hd hp
            have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
            by_cases hle : p ≤ p1.size * d
            · exact seg_le_seg_on_interval x1 r1 h1 x0 r0 h0 acc1 acc0 (max acc0.size acc1.size) p1.size p d hd hp hle (by simp [p1, FeeFrac.add]) hle10 hxL_le (hEnd1 hb1_old) (hEndR1 hb1f)
            · have hge : (acc1.size + x1.size) * d ≤ p := by simp only [p1, FeeFrac.add] at hle; omega
              have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge
              exact QVal.le_of_eqv_left heqv (htail p d hd hge)
          have hliftW0 : (b0' = true ∨ ∃ p d, ∃ hd : 0 < d, p1.size * d ≤ p ∧
              QVal.lt (evalDiagramFrom r1 h1' p1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) →
              (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
                QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
            intro h
            rcases h with hb | ⟨p, d, hd, hp, hlt⟩
            · exact hwit0 hb
            · right
              have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hp
              have hp' : max acc0.size acc1.size * d ≤ p := by
                have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
              exact ⟨p, d, hd, hp', QVal.lt_of_eqv_left heqv hlt⟩
          have hliftW1 : (b1' = true ∨ ∃ p d, ∃ hd : 0 < d, p1.size * d ≤ p ∧
              QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom r1 h1' p1 p d hd)) →
              (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
                QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
            intro h
            rcases h with hb | ⟨p, d, hd, hp, hlt⟩
            · exact hwit1 hb
            · right
              have heqv := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hp
              have hp' : max acc0.size acc1.size * d ≤ p := by
                have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
              exact ⟨p, d, hd, hp', QVal.lt_of_eqv_right heqv hlt⟩
          cases hres : compareChunksLoop (x0 :: r0) r1 acc0 p1 b0' b1' <;> simp only [hres, LoopSpec, hmax'] at hrec ⊢
          · rcases hrec with ⟨hb0f, hle, hw⟩
            have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
            exact ⟨hb0_old, hlift0 hb0f hle, hliftW1 hw⟩
          · rcases hrec with ⟨hb0f, hb1f, heqv⟩
            have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
            have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
            refine ⟨hb0_old, hb1_old, ?_⟩
            intro p d hd hp
            rw [QVal.eqv_iff]
            exact ⟨hlift0 hb0f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).1) p d hd hp,
                   hlift1 hb1f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).2) p d hd hp⟩
          · rcases hrec with ⟨hb1f, hle, hw⟩
            have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
            exact ⟨hb1_old, hlift1 hb1f hle, hliftW0 hw⟩
          · rcases hrec with ⟨hw0, hw1⟩
            exact ⟨hliftW0 hw0, hliftW1 hw1⟩
      · simp only [p0, p1] at hgt ⊢
        simp only [hgt, ite_false]
        let cmp := feeRateCompare (FeeFrac.sub p0 acc1) (FeeFrac.sub p1 acc1)
        let b0' := b0 || (cmp == .gt)
        let b1' := b1 || (cmp == .lt)
        have hle01 : acc0.size + x0.size ≤ acc1.size + x1.size := by
          simp only [FeeFrac.add] at hgt; omega
        have heval := eval_cmp_at_p0 x0 r0 h0 x1 r1 h1 acc0 acc1 hle01
        have hxL_le : max acc0.size acc1.size ≤ p0.size := by
          simp only [p0, FeeFrac.add]; omega
        have hwit0 : b0' = true → (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
          intro hb
          cases hb0 : b0
          · right
            simp only [b0', hb0, Bool.false_or, beq_iff_eq] at hb
            exact ⟨p0.size, 1, by omega, by omega, heval.1.mp hb⟩
          · exact Or.inl rfl
        have hwit1 : b1' = true → (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
            QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
          intro hb
          cases hb1 : b1
          · right
            simp only [b1', hb1, Bool.false_or, beq_iff_eq] at hb
            exact ⟨p0.size, 1, by omega, by omega, heval.2.1.mp hb⟩
          · exact Or.inl rfl
        by_cases hboth : b0' && b1'
        · have hb0t : b0' = true := (Bool.and_eq_true _ _).mp hboth |>.1
          have hb1t : b1' = true := (Bool.and_eq_true _ _).mp hboth |>.2
          simp only [b0', b1', cmp, p0, p1] at hboth ⊢
          simp only [hboth, ite_true, LoopSpec]
          exact ⟨hwit0 hb0t, hwit1 hb1t⟩
        · simp only [b0', b1', cmp, p0, p1] at hboth ⊢
          rw [ite_eq_right (fun h => absurd h hboth)]
          have hEndR0 : b0' = false →
              QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p0.size 1 (by omega))
                      (evalDiagramFrom (x1 :: r1) h1 acc1 p0.size 1 (by omega)) := by
            intro hb0f
            have hne : cmp ≠ .gt := by intro h; simp [b0', h] at hb0f
            cases hcmp : cmp with
            | gt => exact absurd hcmp hne
            | eq => exact ((QVal.eqv_iff _ _).mp (heval.2.2.mp hcmp)).1
            | lt => exact Int.le_of_lt (heval.2.1.mp hcmp)
          have hEndR1 : b1' = false →
              QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p0.size 1 (by omega))
                      (evalDiagramFrom (x0 :: r0) h0 acc0 p0.size 1 (by omega)) := by
            intro hb1f
            have hne : cmp ≠ .lt := by intro h; simp [b1', h] at hb1f
            cases hcmp : cmp with
            | lt => exact absurd hcmp hne
            | eq => exact ((QVal.eqv_iff _ _).mp (heval.2.2.mp hcmp)).2
            | gt => exact Int.le_of_lt (heval.1.mp hcmp)
          have heqvAtP0 : QVal.eqv (evalDiagramFrom (x0 :: r0) h0 acc0 p0.size 1 (by omega))
                                   (evalDiagramFrom r0 h0' p0 p0.size 1 (by omega)) := by
            exact evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p0.size 1 (by omega) (by simp [p0, FeeFrac.add])
          by_cases heqsz : (p1.size == p0.size) = true
          · simp only [p0, p1] at heqsz ⊢
            simp only [heqsz, ite_true]
            have hszEq : p1.size = p0.size := by simp at heqsz; exact heqsz
            have hszEqAdd : acc1.size + x1.size = acc0.size + x0.size := by
              simpa [p0, p1, FeeFrac.add] using hszEq
            have heqvAtP1 : QVal.eqv (evalDiagramFrom (x1 :: r1) h1 acc1 p0.size 1 (by omega))
                                     (evalDiagramFrom r1 h1' p1 p0.size 1 (by omega)) := by
              have hge1 : (acc1.size + x1.size) * 1 ≤ p0.size := by simp only [p1, FeeFrac.add] at hszEq; omega
              exact evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p0.size 1 (by omega) hge1
            have hmax' : max p0.size p1.size = p0.size := by omega
            have hinv' : LoopInv r0 r1 h0' h1' p0 p1 b0' b1' := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · cases r0 with
                | nil => trivial
                | cons y ys =>
                  have hy : 0 < y.size := h0' y (by simp); omega
              · cases r1 with
                | nil => trivial
                | cons y ys =>
                  have hy : 0 < y.size := h1' y (by simp); omega
              · intro hb0f
                rw [hmax']
                exact QVal.le_of_eqv_left (QVal.eqv_symm heqvAtP0) (QVal.le_of_eqv_right (QVal.eqv_symm heqvAtP1) (hEndR0 hb0f))
              · intro hb1f
                rw [hmax']
                exact QVal.le_of_eqv_left (QVal.eqv_symm heqvAtP1) (QVal.le_of_eqv_right (QVal.eqv_symm heqvAtP0) (hEndR1 hb1f))
            have hrec := ih (r0.length + r1.length) (by simp at hn ⊢; omega) r0 r1 h0' h1' p0 p1 b0' b1' rfl hinv'
            have hlift0 : b0' = false →
                (∀ p d (hd : 0 < d), p0.size * d ≤ p →
                  QVal.le (evalDiagramFrom r0 h0' p0 p d hd) (evalDiagramFrom r1 h1' p1 p d hd)) →
                (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
                  QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
              intro hb0f htail p d hd hp
              have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
              by_cases hle : p ≤ p0.size * d
              · exact seg_le_seg_on_interval x0 r0 h0 x1 r1 h1 acc0 acc1 (max acc0.size acc1.size) p0.size p d hd hp hle (by simp [p0, FeeFrac.add]) hle01 hxL_le (hEnd0 hb0_old) (hEndR0 hb0f)
              · have hge0 : (acc0.size + x0.size) * d ≤ p := by simp only [p0, FeeFrac.add] at hle; omega
                have hge1 : (acc1.size + x1.size) * d ≤ p := by rw [hszEqAdd]; exact hge0
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hge0
                have he1 := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge1
                exact QVal.le_of_eqv_left he0 (QVal.le_of_eqv_right he1 (htail p d hd hge0))
            have hlift1 : b1' = false →
                (∀ p d (hd : 0 < d), p0.size * d ≤ p →
                  QVal.le (evalDiagramFrom r1 h1' p1 p d hd) (evalDiagramFrom r0 h0' p0 p d hd)) →
                (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
                  QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
              intro hb1f htail p d hd hp
              have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
              by_cases hle : p ≤ p0.size * d
              · exact seg_le_seg_on_interval x1 r1 h1 x0 r0 h0 acc1 acc0 (max acc0.size acc1.size) p0.size p d hd hp hle hle01 (by simp [p0, FeeFrac.add]) hxL_le (hEnd1 hb1_old) (hEndR1 hb1f)
              · have hge0 : (acc0.size + x0.size) * d ≤ p := by simp only [p0, FeeFrac.add] at hle; omega
                have hge1 : (acc1.size + x1.size) * d ≤ p := by rw [hszEqAdd]; exact hge0
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hge0
                have he1 := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge1
                exact QVal.le_of_eqv_left he1 (QVal.le_of_eqv_right he0 (htail p d hd hge0))
            have hliftW0 : (b0' = true ∨ ∃ p d, ∃ hd : 0 < d, p0.size * d ≤ p ∧
                QVal.lt (evalDiagramFrom r1 h1' p1 p d hd) (evalDiagramFrom r0 h0' p0 p d hd)) →
                (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
                  QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
              intro h
              rcases h with hb | ⟨p, d, hd, hp, hlt⟩
              · exact hwit0 hb
              · right
                have hge1 : (acc1.size + x1.size) * d ≤ p := by rw [hszEqAdd]; exact hp
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hp
                have he1 := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge1
                have hp' : max acc0.size acc1.size * d ≤ p := by
                  have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
                exact ⟨p, d, hd, hp', QVal.lt_of_eqv_left he1 (QVal.lt_of_eqv_right he0 hlt)⟩
            have hliftW1 : (b1' = true ∨ ∃ p d, ∃ hd : 0 < d, p0.size * d ≤ p ∧
                QVal.lt (evalDiagramFrom r0 h0' p0 p d hd) (evalDiagramFrom r1 h1' p1 p d hd)) →
                (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
                  QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
              intro h
              rcases h with hb | ⟨p, d, hd, hp, hlt⟩
              · exact hwit1 hb
              · right
                have hge1 : (acc1.size + x1.size) * d ≤ p := by rw [hszEqAdd]; exact hp
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hp
                have he1 := evalDiagramFrom_cons_eq_end_point x1 r1 h1 acc1 p d hd hge1
                have hp' : max acc0.size acc1.size * d ≤ p := by
                  have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
                exact ⟨p, d, hd, hp', QVal.lt_of_eqv_left he0 (QVal.lt_of_eqv_right he1 hlt)⟩
            cases hres : compareChunksLoop r0 r1 p0 p1 b0' b1' <;> simp only [hres, LoopSpec, hmax'] at hrec ⊢
            · rcases hrec with ⟨hb0f, hle, hw⟩
              have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
              exact ⟨hb0_old, hlift0 hb0f hle, hliftW1 hw⟩
            · rcases hrec with ⟨hb0f, hb1f, heqv⟩
              have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
              have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
              refine ⟨hb0_old, hb1_old, ?_⟩
              intro p d hd hp
              rw [QVal.eqv_iff]
              exact ⟨hlift0 hb0f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).1) p d hd hp,
                     hlift1 hb1f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).2) p d hd hp⟩
            · rcases hrec with ⟨hb1f, hle, hw⟩
              have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
              exact ⟨hb1_old, hlift1 hb1f hle, hliftW0 hw⟩
            · rcases hrec with ⟨hw0, hw1⟩
              exact ⟨hliftW0 hw0, hliftW1 hw1⟩
          · simp only [p0, p1] at heqsz ⊢
            rw [ite_eq_right (fun h => absurd h heqsz)]
            have hlt01 : p0.size < p1.size := by
              simp only [beq_iff_eq] at heqsz
              simp only [p0, p1, FeeFrac.add] at hgt heqsz ⊢; omega
            have hmax' : max p0.size acc1.size = p0.size := by simp only [p0, FeeFrac.add]; omega
            have hinv' : LoopInv r0 (x1 :: r1) h0' h1 p0 acc1 b0' b1' := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · cases r0 with
                | nil => trivial
                | cons y ys =>
                  have hy : 0 < y.size := h0' y (by simp)
                  simp only [p0, FeeFrac.add]; omega
              · simp only [p0, p1, FeeFrac.add] at hlt01 ⊢; omega
              · intro hb0f
                rw [hmax']
                exact QVal.le_of_eqv_left (QVal.eqv_symm heqvAtP0) (hEndR0 hb0f)
              · intro hb1f
                rw [hmax']
                exact QVal.le_of_eqv_right (QVal.eqv_symm heqvAtP0) (hEndR1 hb1f)
            have hrec := ih (r0.length + (x1 :: r1).length) (by simp at hn ⊢; omega) r0 (x1 :: r1) h0' h1 p0 acc1 b0' b1' rfl hinv'
            have hlift0 : b0' = false →
                (∀ p d (hd : 0 < d), p0.size * d ≤ p →
                  QVal.le (evalDiagramFrom r0 h0' p0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) →
                (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
                  QVal.le (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
              intro hb0f htail p d hd hp
              have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
              by_cases hle : p ≤ p0.size * d
              · exact seg_le_seg_on_interval x0 r0 h0 x1 r1 h1 acc0 acc1 (max acc0.size acc1.size) p0.size p d hd hp hle (by simp [p0, FeeFrac.add]) hle01 hxL_le (hEnd0 hb0_old) (hEndR0 hb0f)
              · have hge0 : (acc0.size + x0.size) * d ≤ p := by simp only [p0, FeeFrac.add] at hle; omega
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hge0
                exact QVal.le_of_eqv_left he0 (htail p d hd hge0)
            have hlift1 : b1' = false →
                (∀ p d (hd : 0 < d), p0.size * d ≤ p →
                  QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom r0 h0' p0 p d hd)) →
                (∀ p d (hd : 0 < d), max acc0.size acc1.size * d ≤ p →
                  QVal.le (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
              intro hb1f htail p d hd hp
              have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
              by_cases hle : p ≤ p0.size * d
              · exact seg_le_seg_on_interval x1 r1 h1 x0 r0 h0 acc1 acc0 (max acc0.size acc1.size) p0.size p d hd hp hle hle01 (by simp [p0, FeeFrac.add]) hxL_le (hEnd1 hb1_old) (hEndR1 hb1f)
              · have hge0 : (acc0.size + x0.size) * d ≤ p := by simp only [p0, FeeFrac.add] at hle; omega
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hge0
                exact QVal.le_of_eqv_right he0 (htail p d hd hge0)
            have hliftW0 : (b0' = true ∨ ∃ p d, ∃ hd : 0 < d, p0.size * d ≤ p ∧
                QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom r0 h0' p0 p d hd)) →
                (b0 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
                  QVal.lt (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd) (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd)) := by
              intro h
              rcases h with hb | ⟨p, d, hd, hp, hlt⟩
              · exact hwit0 hb
              · right
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hp
                have hp' : max acc0.size acc1.size * d ≤ p := by
                  have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
                exact ⟨p, d, hd, hp', QVal.lt_of_eqv_right he0 hlt⟩
            have hliftW1 : (b1' = true ∨ ∃ p d, ∃ hd : 0 < d, p0.size * d ≤ p ∧
                QVal.lt (evalDiagramFrom r0 h0' p0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) →
                (b1 = true ∨ ∃ p d, ∃ hd : 0 < d, max acc0.size acc1.size * d ≤ p ∧
                  QVal.lt (evalDiagramFrom (x0 :: r0) h0 acc0 p d hd) (evalDiagramFrom (x1 :: r1) h1 acc1 p d hd)) := by
              intro h
              rcases h with hb | ⟨p, d, hd, hp, hlt⟩
              · exact hwit1 hb
              · right
                have he0 := evalDiagramFrom_cons_eq_end_point x0 r0 h0 acc0 p d hd hp
                have hp' : max acc0.size acc1.size * d ≤ p := by
                  have := Int.mul_le_mul_of_nonneg_right hxL_le (by omega : 0 ≤ d); omega
                exact ⟨p, d, hd, hp', QVal.lt_of_eqv_left he0 hlt⟩
            cases hres : compareChunksLoop r0 (x1 :: r1) p0 acc1 b0' b1' <;> simp only [hres, LoopSpec, hmax'] at hrec ⊢
            · rcases hrec with ⟨hb0f, hle, hw⟩
              have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
              exact ⟨hb0_old, hlift0 hb0f hle, hliftW1 hw⟩
            · rcases hrec with ⟨hb0f, hb1f, heqv⟩
              have hb0_old : b0 = false := by cases b0; rfl; simp [b0'] at hb0f
              have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
              refine ⟨hb0_old, hb1_old, ?_⟩
              intro p d hd hp
              rw [QVal.eqv_iff]
              exact ⟨hlift0 hb0f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).1) p d hd hp,
                     hlift1 hb1f (fun p' d' hd' hp' => ((QVal.eqv_iff _ _).mp (heqv p' d' hd' hp')).2) p d hd hp⟩
            · rcases hrec with ⟨hb1f, hle, hw⟩
              have hb1_old : b1 = false := by cases b1; rfl; simp [b1'] at hb1f
              exact ⟨hb1_old, hlift1 hb1f hle, hliftW0 hw⟩
            · rcases hrec with ⟨hw0, hw1⟩
              exact ⟨hliftW0 hw0, hliftW1 hw1⟩

theorem compareChunks_spec (c0 c1 : List FeeFrac) (h0 : AllPos c0) (h1 : AllPos c1) :
    match compareChunks c0 c1 with
    | .eq =>
      ∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.eqv (evalDiagram c0 h0 p d hd) (evalDiagram c1 h1 p d hd)
    | .gt =>
      (∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram c1 h1 p d hd) (evalDiagram c0 h0 p d hd)) ∧
      (∃ p d, ∃ hd : 0 < d, 0 ≤ p ∧
        QVal.lt (evalDiagram c1 h1 p d hd) (evalDiagram c0 h0 p d hd))
    | .lt =>
      (∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram c0 h0 p d hd) (evalDiagram c1 h1 p d hd)) ∧
      (∃ p d, ∃ hd : 0 < d, 0 ≤ p ∧
        QVal.lt (evalDiagram c0 h0 p d hd) (evalDiagram c1 h1 p d hd))
    | .unordered =>
      (∃ p d, ∃ hd : 0 < d, 0 ≤ p ∧
        QVal.lt (evalDiagram c1 h1 p d hd) (evalDiagram c0 h0 p d hd)) ∧
      (∃ p d, ∃ hd : 0 < d, 0 ≤ p ∧
        QVal.lt (evalDiagram c0 h0 p d hd) (evalDiagram c1 h1 p d hd)) := by
  have hinv : LoopInv c0 c1 h0 h1 FeeFrac.empty FeeFrac.empty false false := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases c0 with
      | nil => trivial
      | cons x _ => have := h0 x (by simp); simp [FeeFrac.empty]; omega
    · cases c1 with
      | nil => trivial
      | cons x _ => have := h1 x (by simp); simp [FeeFrac.empty]; omega
    · intro _
      have ha := evalDiagramFrom_at_start c0 h0 FeeFrac.empty 1 (by omega)
      have hb := evalDiagramFrom_at_start c1 h1 FeeFrac.empty 1 (by omega)
      have hmax0 : max (0 : Int) 0 = 0 := rfl
      simp only [FeeFrac.empty, Int.zero_mul, hmax0] at ha hb ⊢
      exact ((QVal.eqv_iff _ _).mp (QVal.eqv_trans ha (QVal.eqv_symm hb))).1
    · intro _
      have ha := evalDiagramFrom_at_start c0 h0 FeeFrac.empty 1 (by omega)
      have hb := evalDiagramFrom_at_start c1 h1 FeeFrac.empty 1 (by omega)
      have hmax0 : max (0 : Int) 0 = 0 := rfl
      simp only [FeeFrac.empty, Int.zero_mul, hmax0] at ha hb ⊢
      exact ((QVal.eqv_iff _ _).mp (QVal.eqv_trans hb (QVal.eqv_symm ha))).1
  have hspec := compareChunksLoop_spec (c0.length + c1.length) c0 c1 h0 h1 FeeFrac.empty FeeFrac.empty false false rfl hinv
  have hmax0 : max (0 : Int) 0 = 0 := rfl
  unfold compareChunks evalDiagram
  cases hres : compareChunksLoop c0 c1 FeeFrac.empty FeeFrac.empty false false <;>
    (rw [hres] at hspec; simp only [LoopSpec, FeeFrac.empty, hmax0, Int.zero_mul] at hspec ⊢)
  · rcases hspec with ⟨_, hle, hw⟩
    rcases hw with hfalse | hw
    · contradiction
    · exact ⟨hle, hw⟩
  · exact hspec.2.2
  · rcases hspec with ⟨_, hle, hw⟩
    rcases hw with hfalse | hw
    · contradiction
    · exact ⟨hle, hw⟩
  · rcases hspec with ⟨hw0, hw1⟩
    rcases hw0 with hfalse | hw0
    · contradiction
    · rcases hw1 with hfalse | hw1
      · contradiction
      · exact ⟨hw0, hw1⟩

theorem compareChunks_isGe_iff (c0 c1 : List FeeFrac) (h0 : AllPos c0) (h1 : AllPos c1) :
    (compareChunks c0 c1).isGe = true ↔
      ∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram c1 h1 p d hd) (evalDiagram c0 h0 p d hd) := by
  have hs := compareChunks_spec c0 c1 h0 h1
  cases hres : compareChunks c0 c1 <;> simp only [hres, PartOrd.isGe] at hs ⊢
  · constructor
    · intro h; contradiction
    · intro hall
      rcases hs.2 with ⟨p, d, hd, hp, hlt⟩
      have hle := hall p d hd hp
      unfold QVal.le QVal.lt at *; omega
  · constructor
    · intro _ p d hd hp; exact ((QVal.eqv_iff _ _).mp (hs p d hd hp)).2
    · intro _; trivial
  · constructor
    · intro _; exact hs.1
    · intro _; trivial
  · constructor
    · intro h; contradiction
    · intro hall
      rcases hs.2 with ⟨p, d, hd, hp, hlt⟩
      have hle := hall p d hd hp
      unfold QVal.le QVal.lt at *; omega

theorem compareChunks_refl (cs : List FeeFrac) (h : AllPos cs) :
    compareChunks cs cs = .eq := by
  have hs := compareChunks_spec cs cs h h
  cases hres : compareChunks cs cs <;> simp only [hres] at hs
  · rcases hs.2 with ⟨p, d, hd, _, hlt⟩; unfold QVal.lt at hlt; omega
  · rfl
  · rcases hs.2 with ⟨p, d, hd, _, hlt⟩; unfold QVal.lt at hlt; omega
  · rcases hs.1 with ⟨p, d, hd, _, hlt⟩; unfold QVal.lt at hlt; omega

theorem compareChunks_flip (c0 c1 : List FeeFrac) (h0 : AllPos c0) (h1 : AllPos c1) :
    compareChunks c0 c1 = (compareChunks c1 c0).flip := by
  have hs01 := compareChunks_spec c0 c1 h0 h1
  have hs10 := compareChunks_spec c1 c0 h1 h0
  cases h01 : compareChunks c0 c1 <;> cases h10 : compareChunks c1 c0 <;>
    simp only [h01, h10, PartOrd.flip] at hs01 hs10 ⊢
  · rcases hs01.2 with ⟨p, d, hd, hp, hlt⟩
    have hle := hs10.1 p d hd hp; unfold QVal.lt QVal.le at *; omega
  · rcases hs01.2 with ⟨p, d, hd, hp, hlt⟩
    have heq := hs10 p d hd hp; unfold QVal.lt QVal.eqv at *; omega
  · rcases hs10.2 with ⟨p, d, hd, hp, hlt⟩
    have hle := hs01.1 p d hd hp; unfold QVal.lt QVal.le at *; omega
  · rcases hs10.2 with ⟨p, d, hd, hp, hlt⟩
    have heq := hs01 p d hd hp; unfold QVal.lt QVal.eqv at *; omega
  · rcases hs10.2 with ⟨p, d, hd, hp, hlt⟩
    have heq := hs01 p d hd hp; unfold QVal.lt QVal.eqv at *; omega
  · rcases hs10.1 with ⟨p, d, hd, hp, hlt⟩
    have heq := hs01 p d hd hp; unfold QVal.lt QVal.eqv at *; omega
  · rcases hs01.2 with ⟨p, d, hd, hp, hlt⟩
    have heq := hs10 p d hd hp; unfold QVal.lt QVal.eqv at *; omega
  · rcases hs01.2 with ⟨p, d, hd, hp, hlt⟩
    have hle := hs10.1 p d hd hp; unfold QVal.lt QVal.le at *; omega
  · rcases hs10.1 with ⟨p, d, hd, hp, hlt⟩
    have hle := hs01.1 p d hd hp; unfold QVal.lt QVal.le at *; omega
  · rcases hs01.2 with ⟨p, d, hd, hp, hlt⟩
    have hle := hs10.1 p d hd hp; unfold QVal.lt QVal.le at *; omega
  · rcases hs01.1 with ⟨p, d, hd, hp, hlt⟩
    have heq := hs10 p d hd hp; unfold QVal.lt QVal.eqv at *; omega
  · rcases hs01.1 with ⟨p, d, hd, hp, hlt⟩
    have hle := hs10.1 p d hd hp; unfold QVal.lt QVal.le at *; omega

theorem compareChunks_antisym (c0 c1 : List FeeFrac) (h0 : AllPos c0) (h1 : AllPos c1)
    (hge : (compareChunks c0 c1).isGe = true) (hle : (compareChunks c1 c0).isGe = true) :
    compareChunks c0 c1 = .eq := by
  have hf := compareChunks_flip c0 c1 h0 h1
  cases h01 : compareChunks c0 c1 with
  | lt => rw [h01] at hge; simp [PartOrd.isGe] at hge
  | eq => rfl
  | gt =>
    rw [h01] at hf
    cases h10 : compareChunks c1 c0 <;> rw [h10] at hf hle <;> simp [PartOrd.flip, PartOrd.isGe] at hf hle
  | unordered => rw [h01] at hge; simp [PartOrd.isGe] at hge

theorem compareChunks_trans_ge (c0 c1 c2 : List FeeFrac)
    (h0 : AllPos c0) (h1 : AllPos c1) (h2 : AllPos c2)
    (h01 : (compareChunks c0 c1).isGe = true)
    (h12 : (compareChunks c1 c2).isGe = true) :
    (compareChunks c0 c2).isGe = true := by
  rw [compareChunks_isGe_iff c0 c2 h0 h2]
  rw [compareChunks_isGe_iff c0 c1 h0 h1] at h01
  rw [compareChunks_isGe_iff c1 c2 h1 h2] at h12
  intro p d hd hp
  exact QVal.le_trans (h12 p d hd hp) (h01 p d hd hp)

theorem compareChunks_trans_gt (c0 c1 c2 : List FeeFrac)
    (h0 : AllPos c0) (h1 : AllPos c1) (h2 : AllPos c2)
    (h01 : compareChunks c0 c1 = .gt)
    (h12 : (compareChunks c1 c2).isGe = true) :
    compareChunks c0 c2 = .gt := by
  have hs01 := compareChunks_spec c0 c1 h0 h1
  rw [h01] at hs01
  have h12' := (compareChunks_isGe_iff c1 c2 h1 h2).mp h12
  have h02ge : (compareChunks c0 c2).isGe = true :=
    compareChunks_trans_ge c0 c1 c2 h0 h1 h2 (by simp [h01, PartOrd.isGe]) h12
  have hs02 := compareChunks_spec c0 c2 h0 h2
  cases h02 : compareChunks c0 c2 with
  | lt => rw [h02] at h02ge; simp [PartOrd.isGe] at h02ge
  | eq =>
    rw [h02] at hs02
    rcases hs01.2 with ⟨p, d, hd, hp, hlt⟩
    have hlt2 := QVal.lt_of_le_of_lt (h12' p d hd hp) hlt
    have heq := hs02 p d hd hp
    unfold QVal.lt QVal.eqv at *; omega
  | gt => rfl
  | unordered => rw [h02] at h02ge; simp [PartOrd.isGe] at h02ge

def partOrdToU8 : PartOrd → UInt8
  | .lt => 0
  | .eq => 1
  | .gt => 2
  | .unordered => 3

def _root_.Wire.Rd.feefrac (r : Wire.Rd) : FeeFrac × Wire.Rd :=
  let (f, r1) := r.i64
  let (s, r2) := r1.i32
  (⟨f, s⟩, r2)

def _root_.Wire.Rd.feeFracList (r : Wire.Rd) : List FeeFrac × Wire.Rd :=
  r.list Wire.Rd.feefrac

def _root_.Wire.Wr.feefrac (w : Wire.Wr) (f : FeeFrac) : Wire.Wr :=
  (w.i64 f.fee).i32 f.size

end Common
