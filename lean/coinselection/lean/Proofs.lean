import Types
import BnB
import CoinGrinder
import Knapsack

namespace CoinSelection

private theorem bnbCmp_asymm {a b : OutputGroup} (h : bnbCmp a b = true) : bnbCmp b a = false := by
  unfold bnbCmp at h ⊢
  by_cases heq : a.selectionAmount = b.selectionAmount
  · have h1 : (a.selectionAmount == b.selectionAmount) = true := beq_iff_eq.mpr heq
    have h2 : (b.selectionAmount == a.selectionAmount) = true := beq_iff_eq.mpr heq.symm
    rw [h1] at h; rw [h2]
    simp only [↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega
  · have h1 : (a.selectionAmount == b.selectionAmount) = false := beq_false_of_ne heq
    have h2 : (b.selectionAmount == a.selectionAmount) = false := beq_false_of_ne (Ne.symm heq)
    rw [h1] at h; rw [h2]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega

private theorem bnbCmp_false_trans {a b c : OutputGroup}
    (h1 : bnbCmp b a = false) (h2 : bnbCmp c b = false) : bnbCmp c a = false := by
  unfold bnbCmp at h1 h2 ⊢
  by_cases hab : b.selectionAmount = a.selectionAmount <;>
  by_cases hbc : c.selectionAmount = b.selectionAmount <;>
  by_cases hca : c.selectionAmount = a.selectionAmount <;>
  simp_all <;> omega

private theorem cgCmp_asymm {a b : OutputGroup} (h : cgCmp a b = true) : cgCmp b a = false := by
  unfold cgCmp at h ⊢
  by_cases heq : a.selectionAmount = b.selectionAmount
  · have h1 : (a.selectionAmount == b.selectionAmount) = true := beq_iff_eq.mpr heq
    have h2 : (b.selectionAmount == a.selectionAmount) = true := beq_iff_eq.mpr heq.symm
    rw [h1] at h; rw [h2]
    simp only [↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega
  · have h1 : (a.selectionAmount == b.selectionAmount) = false := beq_false_of_ne heq
    have h2 : (b.selectionAmount == a.selectionAmount) = false := beq_false_of_ne (Ne.symm heq)
    rw [h1] at h; rw [h2]
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    omega

private theorem cgCmp_false_trans {a b c : OutputGroup}
    (h1 : cgCmp b a = false) (h2 : cgCmp c b = false) : cgCmp c a = false := by
  unfold cgCmp at h1 h2 ⊢
  by_cases hab : b.selectionAmount = a.selectionAmount <;>
  by_cases hbc : c.selectionAmount = b.selectionAmount <;>
  by_cases hca : c.selectionAmount = a.selectionAmount <;>
  simp_all <;> omega

private theorem insertBy_perm {α : Type} (lt : α → α → Bool) (x : α) (xs : List α) :
    (insertBy lt x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [insertBy]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sortBy_perm {α : Type} (lt : α → α → Bool) (xs : List α) :
    (sortBy lt xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insertBy_perm lt x (sortBy lt xs)).trans (List.Perm.cons x ih)

private theorem insertBy_pairwise {α : Type} (lt : α → α → Bool)
    (hasymm : ∀ a b, lt a b = true → lt b a = false)
    (htrans : ∀ a b c, lt b a = false → lt c b = false → lt c a = false)
    (x : α) (xs : List α) (hp : List.Pairwise (fun a b => lt b a = false) xs) :
    List.Pairwise (fun a b => lt b a = false) (insertBy lt x xs) := by
  induction xs with
  | nil => simp [insertBy]
  | cons y ys ih =>
    simp only [insertBy]
    cases hxy : lt x y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hp with
      | cons hy hpys =>
        refine List.Pairwise.cons ?_ (ih hpys)
        intro z hz
        have hmem : z ∈ x :: ys := (insertBy_perm lt x ys).mem_iff.mp hz
        rcases List.mem_cons.mp hmem with rfl | hzy
        · exact hxy
        · exact hy z hzy
    · simp only [↓reduceIte]
      have hyx : lt y x = false := hasymm x y hxy
      refine List.Pairwise.cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hyx
      · cases hp with
        | cons hy _ => exact htrans x y z hyx (hy z hzy)

theorem sortBy_bnb_sorted (xs : List OutputGroup) :
    List.Pairwise (fun a b => bnbCmp b a = false) (sortBy bnbCmp xs) := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih =>
    exact insertBy_pairwise bnbCmp (fun _ _ h => bnbCmp_asymm h)
      (fun _ _ _ h1 h2 => bnbCmp_false_trans h1 h2) x (sortBy bnbCmp xs) ih

theorem sortBy_cg_sorted (xs : List OutputGroup) :
    List.Pairwise (fun a b => cgCmp b a = false) (sortBy cgCmp xs) := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih =>
    exact insertBy_pairwise cgCmp (fun _ _ h => cgCmp_asymm h)
      (fun _ _ _ h1 h2 => cgCmp_false_trans h1 h2) x (sortBy cgCmp xs) ih

theorem sortBy_pairwise {α : Type} (lt : α → α → Bool)
    (hasymm : ∀ a b, lt a b = true → lt b a = false)
    (htrans : ∀ a b c, lt b a = false → lt c b = false → lt c a = false)
    (xs : List α) :
    List.Pairwise (fun a b => lt b a = false) (sortBy lt xs) := by
  induction xs with
  | nil => simp [sortBy]
  | cons x xs ih => exact insertBy_pairwise lt hasymm htrans x (sortBy lt xs) ih

def ValidSorter (srt : GroupSorter) : Prop :=
  ∀ cmp xs, (srt cmp xs).Perm xs ∧
    ((∀ a b, cmp a b = true → cmp b a = false) →
      (∀ a b c, cmp b a = false → cmp c b = false → cmp c a = false) →
      List.Pairwise (fun a b => cmp b a = false) (srt cmp xs))

theorem insSorter_valid : ValidSorter insSorter :=
  fun cmp xs => ⟨sortBy_perm cmp xs, fun hasymm htrans => sortBy_pairwise cmp hasymm htrans xs⟩

theorem sortedAdj_pairwise (cmp : OutputGroup → OutputGroup → Bool)
    (htrans : ∀ a b c, cmp b a = false → cmp c b = false → cmp c a = false) :
    ∀ l : List OutputGroup, sortedAdj cmp l = true → List.Pairwise (fun a b => cmp b a = false) l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [sortedAdj, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := sortedAdj_pairwise cmp htrans (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact htrans a b y h.1 ((List.pairwise_cons.mp ih).1 y hy')

theorem stdSorter_valid : ValidSorter stdSorter := by
  intro cmp xs
  unfold stdSorter
  dsimp only
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact ⟨List.isPerm_iff.mp h.1, fun _ htrans => sortedAdj_pairwise cmp htrans _ h.2⟩
  · exact ⟨sortBy_perm cmp xs, fun hasymm htrans => sortBy_pairwise cmp hasymm htrans xs⟩

theorem validSorter_bnb_sorted {srt : GroupSorter} (hsrt : ValidSorter srt) (xs : List OutputGroup) :
    List.Pairwise (fun a b => bnbCmp b a = false) (srt bnbCmp xs) :=
  (hsrt bnbCmp xs).2 (fun _ _ h => bnbCmp_asymm h) (fun _ _ _ h1 h2 => bnbCmp_false_trans h1 h2)

theorem validSorter_cg_sorted {srt : GroupSorter} (hsrt : ValidSorter srt) (xs : List OutputGroup) :
    List.Pairwise (fun a b => cgCmp b a = false) (srt cgCmp xs) :=
  (hsrt cgCmp xs).2 (fun _ _ h => cgCmp_asymm h) (fun _ _ _ h1 h2 => cgCmp_false_trans h1 h2)

theorem recalculateWaste_withChange (r : SelectionResult) (minViableChange changeCost changeFee : Int)
    (hchg : r.getChange minViableChange changeFee ≠ 0) :
    r.recalculateWaste minViableChange changeCost changeFee =
      r.inputWaste - r.bumpFeeDiscount + changeCost := by
  unfold SelectionResult.recalculateWaste
  have hne : (r.getChange minViableChange changeFee != 0) = true := by simp [hchg]
  simp [hne]

theorem recalculateWaste_noChange (r : SelectionResult) (minViableChange changeCost changeFee : Int)
    (hchg : r.getChange minViableChange changeFee = 0) :
    r.recalculateWaste minViableChange changeCost changeFee =
      r.inputWaste - r.bumpFeeDiscount +
        ((if r.useEffective then r.effectiveWithDiscount else r.selectedValue) - r.target) := by
  unfold SelectionResult.recalculateWaste
  simp [hchg]

theorem recalculateWaste_nonneg_withChange (r : SelectionResult) (minViableChange changeCost changeFee : Int)
    (hchg : r.getChange minViableChange changeFee ≠ 0)
    (hw : r.inputWaste ≥ r.bumpFeeDiscount) (hc : changeCost ≥ 0) :
    r.recalculateWaste minViableChange changeCost changeFee ≥ 0 := by
  rw [recalculateWaste_withChange r minViableChange changeCost changeFee hchg]
  omega

theorem recalculateWaste_nonneg_noChange (r : SelectionResult) (minViableChange changeCost changeFee : Int)
    (hchg : r.getChange minViableChange changeFee = 0)
    (hw : r.inputWaste ≥ r.bumpFeeDiscount)
    (hsel : (if r.useEffective then r.effectiveWithDiscount else r.selectedValue) ≥ r.target) :
    r.recalculateWaste minViableChange changeCost changeFee ≥ 0 := by
  rw [recalculateWaste_noChange r minViableChange changeCost changeFee hchg]
  omega

theorem recalculateWaste_mono_changeCost (r : SelectionResult) (minViableChange c1 c2 changeFee : Int)
    (hle : c1 ≤ c2) :
    r.recalculateWaste minViableChange c1 changeFee ≤ r.recalculateWaste minViableChange c2 changeFee := by
  unfold SelectionResult.recalculateWaste
  by_cases h : (r.getChange minViableChange changeFee != 0) = true
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact Int.le_refl _

theorem betterThan_tie_prefers_more_inputs (a b : SelectionResult) (w : Int) :
    a.betterThan b w w = decide (a.selectedInputCount > b.selectedInputCount) := by
  simp [SelectionResult.betterThan]

theorem betterThan_asymm (a b : SelectionResult) (wa wb : Int)
    (h : a.betterThan b wa wb = true) :
    b.betterThan a wb wa = false := by
  unfold SelectionResult.betterThan at h ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at h ⊢
  rcases h with hlt | ⟨heq, hcnt⟩
  · exact ⟨by omega, Or.inl (by omega)⟩
  · exact ⟨by omega, Or.inr (by omega)⟩

theorem recalculateWaste_bounds (r : SelectionResult) (minViableChange changeCost changeFee B D C E : Int)
    (hW1 : -B ≤ r.inputWaste) (hW2 : r.inputWaste ≤ B)
    (hD1 : 0 ≤ r.bumpFeeDiscount) (hD2 : r.bumpFeeDiscount ≤ D)
    (hC1 : 0 ≤ changeCost) (hC2 : changeCost ≤ C)
    (hE1 : 0 ≤ (if r.useEffective then r.effectiveWithDiscount else r.selectedValue) - r.target)
    (hE2 : (if r.useEffective then r.effectiveWithDiscount else r.selectedValue) - r.target ≤ E) :
    -B - D ≤ r.recalculateWaste minViableChange changeCost changeFee ∧
      r.recalculateWaste minViableChange changeCost changeFee ≤ B + max C E := by
  unfold SelectionResult.recalculateWaste
  by_cases h : (r.getChange minViableChange changeFee != 0) = true
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, Bool.false_eq_true, ↓reduceIte]; omega

theorem generateChangeTarget_lower (paymentValue changeFee randVal : Int) :
    changeFee + CHANGE_LOWER ≤ generateChangeTarget paymentValue changeFee randVal := by
  unfold generateChangeTarget CHANGE_LOWER CHANGE_UPPER
  by_cases h1 : paymentValue ≤ 50000 / 2
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    have hspan : min (paymentValue * 2) 1000000 - 50000 > 0 := by omega
    simp only [hspan, ↓reduceIte]
    have hmod : 0 ≤ randVal % (min (paymentValue * 2) 1000000 - 50000) :=
      Int.emod_nonneg randVal (by omega)
    omega

theorem generateChangeTarget_upper (paymentValue changeFee randVal : Int) :
    generateChangeTarget paymentValue changeFee randVal ≤
      changeFee + max CHANGE_LOWER (min (paymentValue * 2) CHANGE_UPPER) := by
  unfold generateChangeTarget CHANGE_LOWER CHANGE_UPPER
  by_cases h1 : paymentValue ≤ 50000 / 2
  · simp only [h1, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]
    have hspan : min (paymentValue * 2) 1000000 - 50000 > 0 := by omega
    simp only [hspan, ↓reduceIte]
    have hmod : randVal % (min (paymentValue * 2) 1000000 - 50000) < min (paymentValue * 2) 1000000 - 50000 :=
      Int.emod_lt_of_pos randVal hspan
    omega

private theorem sumAmount_append (pool : Array OutputGroup) (a b : List Nat) :
    sumAmount pool (a ++ b) = sumAmount pool a + sumAmount pool b := by
  induction a with
  | nil => simp [sumAmount]
  | cons x xs ih => simp [sumAmount, ih, Int.add_assoc]

private theorem sumWeight_append (pool : Array OutputGroup) (a b : List Nat) :
    sumWeight pool (a ++ b) = sumWeight pool a + sumWeight pool b := by
  induction a with
  | nil => simp [sumWeight]
  | cons x xs ih => simp [sumWeight, ih, Int.add_assoc]

private theorem sumWaste_append (pool : Array OutputGroup) (a b : List Nat) :
    sumWaste pool (a ++ b) = sumWaste pool a + sumWaste pool b := by
  induction a with
  | nil => simp [sumWaste]
  | cons x xs ih => simp [sumWaste, ih, Int.add_assoc]

private theorem sumAmount_reverse (pool : Array OutputGroup) (l : List Nat) :
    sumAmount pool l.reverse = sumAmount pool l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, sumAmount_append, sumAmount, ih, Int.add_comm]

private theorem sumWeight_reverse (pool : Array OutputGroup) (l : List Nat) :
    sumWeight pool l.reverse = sumWeight pool l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, sumWeight_append, sumWeight, ih, Int.add_comm]

private theorem sumWaste_reverse (pool : Array OutputGroup) (l : List Nat) :
    sumWaste pool l.reverse = sumWaste pool l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, sumWaste_append, sumWaste, ih, Int.add_comm]

private def strictlyDec : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a > b ∧ strictlyDec (b :: rest)

private theorem strictlyInc_append_singleton {l : List Nat} {x : Nat}
    (hinc : strictlyInc l) (hlt : ∀ y ∈ l, y < x) :
    strictlyInc (l ++ [x]) := by
  induction l with
  | nil => simp [strictlyInc]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, strictlyInc]
      exact ⟨hlt a (by simp), trivial⟩
    | cons b bs =>
      simp only [List.cons_append, strictlyInc] at hinc ⊢
      exact ⟨hinc.1, ih hinc.2 (fun y hy => hlt y (List.mem_cons_of_mem a hy))⟩

private theorem strictlyDec_mem_lt {a : Nat} {rest : List Nat}
    (hdec : strictlyDec (a :: rest)) : ∀ y ∈ rest, y < a := by
  induction rest generalizing a with
  | nil => intro y hy; cases hy
  | cons b bs ih =>
    intro y hy
    simp only [strictlyDec] at hdec
    rcases List.mem_cons.mp hy with rfl | hybs
    · exact hdec.1
    · exact Nat.lt_trans (ih hdec.2 y hybs) hdec.1

private theorem strictlyInc_reverse_of_strictlyDec {l : List Nat} (h : strictlyDec l) :
    strictlyInc l.reverse := by
  induction l with
  | nil => simp [strictlyInc]
  | cons a rest ih =>
    rw [List.reverse_cons]
    have hrest : strictlyDec rest := by
      cases rest with
      | nil => trivial
      | cons b bs => exact h.2
    refine strictlyInc_append_singleton (ih hrest) ?_
    intro y hy
    exact strictlyDec_mem_lt h y (List.mem_reverse.mp hy)

private theorem allLt_append {n : Nat} {a b : List Nat} (ha : allLt n a) (hb : allLt n b) :
    allLt n (a ++ b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih => exact ⟨ha.1, ih ha.2⟩

private theorem allLt_reverse {n : Nat} {l : List Nat} (h : allLt n l) :
    allLt n l.reverse := by
  induction l with
  | nil => trivial
  | cons x xs ih =>
    rw [List.reverse_cons]
    exact allLt_append (ih h.2) ⟨h.1, trivial⟩

private theorem allLt_of_mem {n : Nat} {l : List Nat} (h : ∀ x ∈ l, x < n) : allLt n l := by
  induction l with
  | nil => trivial
  | cons a as ih => exact ⟨h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))⟩

private theorem mem_lt_of_allLt {n : Nat} {l : List Nat} (h : allLt n l) : ∀ x ∈ l, x < n := by
  induction l with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact h.1
    · exact ih h.2 x hmem

private theorem strictlyInc_mem_gt {a : Nat} {rest : List Nat}
    (hinc : strictlyInc (a :: rest)) : ∀ y ∈ rest, a < y := by
  induction rest generalizing a with
  | nil => intro y hy; cases hy
  | cons b bs ih =>
    intro y hy
    simp only [strictlyInc] at hinc
    rcases List.mem_cons.mp hy with rfl | hybs
    · exact hinc.1
    · exact Nat.lt_trans hinc.1 (ih hinc.2 y hybs)

private theorem strictlyInc_tail {a : Nat} {rest : List Nat}
    (hinc : strictlyInc (a :: rest)) : strictlyInc rest := by
  cases rest with
  | nil => trivial
  | cons b bs => exact hinc.2

private theorem strictlyInc_of_append_right {a b : List Nat} (h : strictlyInc (a ++ b)) :
    strictlyInc b := by
  induction a with
  | nil => exact h
  | cons x xs ih => exact ih (strictlyInc_tail h)

private theorem strictlyInc_append_lt {a b : List Nat} (h : strictlyInc (a ++ b)) :
    ∀ x ∈ a, ∀ y ∈ b, x < y := by
  induction a with
  | nil => intro x hx; cases hx
  | cons u us ih =>
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | hxus
    · exact strictlyInc_mem_gt h y (List.mem_append_right us hy)
    · exact ih (strictlyInc_tail h) x hxus y hy

private theorem strictlyInc_append_two {p q : List Nat}
    (hp : strictlyInc p) (hq : strictlyInc q) (hxy : ∀ x ∈ p, ∀ y ∈ q, x < y) :
    strictlyInc (p ++ q) := by
  induction p with
  | nil => exact hq
  | cons a as ih =>
    cases as with
    | nil =>
      cases q with
      | nil => trivial
      | cons b bs => exact ⟨hxy a (by simp) b (by simp), hq⟩
    | cons b bs =>
      simp only [List.cons_append, strictlyInc] at hp ⊢
      exact ⟨hp.1, ih hp.2 (fun x hx y hy => hxy x (List.mem_cons_of_mem a hx) y hy)⟩

private theorem listLexLt_trans {a b c : List Nat}
    (h1 : listLexLt a b) (h2 : listLexLt b c) : listLexLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases h1
    | cons _ _ =>
      cases c with
      | nil => cases h2
      | cons _ _ => trivial
  | cons x xs ih =>
    cases b with
    | nil => cases h1
    | cons y ys =>
      cases c with
      | nil => cases h2
      | cons z zs =>
        simp only [listLexLt] at h1 h2 ⊢
        rcases h1 with hxy | ⟨rfl, h1t⟩
        · rcases h2 with hyz | ⟨rfl, _⟩
          · exact Or.inl (Nat.lt_trans hxy hyz)
          · exact Or.inl hxy
        · rcases h2 with hyz | ⟨rfl, h2t⟩
          · exact Or.inl hyz
          · exact Or.inr ⟨rfl, ih h1t h2t⟩

private theorem listLexLt_append_cancel {p a b : List Nat} :
    listLexLt (p ++ a) (p ++ b) ↔ listLexLt a b := by
  induction p with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, listLexLt, Nat.lt_irrefl, false_or, true_and]
    exact ih

private theorem listLexLt_prefix_cons (p : List Nat) (x : Nat) (xs : List Nat) :
    listLexLt p (p ++ x :: xs) := by
  have h := (listLexLt_append_cancel (p := p) (a := []) (b := x :: xs)).mpr trivial
  simpa using h

private theorem listLexLt_split_at_append {p L : List Nat} {m : Nat}
    (h : listLexLt L (p ++ [m])) :
    listLexLt L p ∨ L = p ∨ ∃ j tail, L = p ++ j :: tail ∧ j < m := by
  induction p generalizing L with
  | nil =>
    cases L with
    | nil => exact Or.inr (Or.inl rfl)
    | cons j tail =>
      simp only [List.nil_append, listLexLt] at h
      rcases h with hlt | ⟨_, hfalse⟩
      · exact Or.inr (Or.inr ⟨j, tail, rfl, hlt⟩)
      · cases tail <;> cases hfalse
  | cons a as ih =>
    cases L with
    | nil => exact Or.inl trivial
    | cons x xs =>
      simp only [List.cons_append, listLexLt] at h
      rcases h with hlt | ⟨rfl, htail⟩
      · exact Or.inl (Or.inl hlt)
      · rcases ih htail with h1 | rfl | ⟨j, tail, rfl, hjm⟩
        · exact Or.inl (Or.inr ⟨rfl, h1⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨j, tail, rfl, hjm⟩)

private theorem listLexLt_between_step {p L : List Nat} {idx : Nat}
    (hinc : strictlyInc L) (h : listLexLt L (p ++ [idx, idx + 1])) :
    listLexLt L (p ++ [idx]) ∨ L = p ++ [idx] := by
  have hrew : p ++ [idx, idx + 1] = (p ++ [idx]) ++ [idx + 1] := by simp
  rw [hrew] at h
  rcases listLexLt_split_at_append h with hlt | heq | ⟨j, tail, rfl, hjm⟩
  · exact Or.inl hlt
  · exact Or.inr heq
  · exfalso
    have hgt : idx < j :=
      strictlyInc_append_lt hinc idx (by simp) j (by simp)
    omega

private theorem listLexLt_between_shift {p L : List Nat} {idx m : Nat}
    (h : listLexLt L (p ++ [m])) :
    listLexLt L (p ++ [idx]) ∨ ∃ j tail, L = p ++ j :: tail ∧ idx ≤ j ∧ j < m := by
  rcases listLexLt_split_at_append h with hlt | heq | ⟨j, tail, rfl, hjm⟩
  · exact Or.inl (listLexLt_trans hlt (listLexLt_prefix_cons p idx []))
  · exact Or.inl (by simpa [heq] using listLexLt_prefix_cons p idx [])
  · by_cases hji : j < idx
    · left
      rw [listLexLt_append_cancel]
      exact Or.inl hji
    · exact Or.inr ⟨j, tail, rfl, Nat.le_of_not_lt hji, hjm⟩

private theorem listLexLt_nonempty_zero (L : List Nat) (hne : L ≠ []) :
    ¬ listLexLt L [0] := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a as =>
    intro h
    simp only [listLexLt] at h
    rcases h with hlt | ⟨_, hfalse⟩
    · omega
    · cases as <;> cases hfalse

private theorem sumAmount_pos_tail (pool : Array OutputGroup)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (L : List Nat) (hlt : allLt pool.size L) : sumAmount pool L ≥ 0 := by
  induction L with
  | nil => simp [sumAmount]
  | cons x xs ih =>
    simp only [sumAmount]
    have hx := hpos x hlt.1
    have hxs := ih hlt.2
    omega

private theorem sumWeight_nonneg_tail (pool : Array OutputGroup)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (L : List Nat) (hlt : allLt pool.size L) : sumWeight pool L ≥ 0 := by
  induction L with
  | nil => simp [sumWeight]
  | cons x xs ih =>
    simp only [sumWeight]
    have hx := hwt x hlt.1
    have hxs := ih hlt.2
    omega

private theorem sumWaste_nonneg_tail (pool : Array OutputGroup)
    (hw : ∀ i, i < pool.size → pool[i]!.waste ≥ 0)
    (L : List Nat) (hlt : allLt pool.size L) : sumWaste pool L ≥ 0 := by
  induction L with
  | nil => simp [sumWaste]
  | cons x xs ih =>
    simp only [sumWaste]
    have hx := hw x hlt.1
    have hxs := ih hlt.2
    omega

private theorem sumAmount_plus_waste_nonneg (pool : Array OutputGroup)
    (h : ∀ i, i < pool.size → pool[i]!.selectionAmount + pool[i]!.waste ≥ 0)
    (L : List Nat) (hlt : allLt pool.size L) :
    sumAmount pool L + sumWaste pool L ≥ 0 := by
  induction L with
  | nil => simp [sumAmount, sumWaste]
  | cons x xs ih =>
    simp only [sumAmount, sumWaste]
    have hx := h x hlt.1
    have hxs := ih hlt.2
    omega

private def suffixSumFrom (pool : Array OutputGroup) (start : Nat) : Int :=
  if h : start < pool.size then
    pool[start].selectionAmount + suffixSumFrom pool (start + 1)
  else
    0
termination_by pool.size - start

private theorem suffixSumFrom_eq_zero {pool : Array OutputGroup} {start : Nat}
    (h : pool.size ≤ start) : suffixSumFrom pool start = 0 := by
  unfold suffixSumFrom
  have hnot : ¬ start < pool.size := by omega
  simp [hnot]

private theorem suffixSumFrom_step {pool : Array OutputGroup} {start : Nat}
    (h : start < pool.size) :
    suffixSumFrom pool start = pool[start]!.selectionAmount + suffixSumFrom pool (start + 1) := by
  conv => lhs; unfold suffixSumFrom
  simp [h]

private theorem suffixSumFrom_nonneg (pool : Array OutputGroup)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0) (k : Nat) :
    0 ≤ suffixSumFrom pool k := by
  induction hk : pool.size - k generalizing k with
  | zero =>
    rw [suffixSumFrom_eq_zero (by omega)]
    exact Int.le_refl 0
  | succ d ih =>
    have hks : k < pool.size := by omega
    rw [suffixSumFrom_step hks]
    have hp := hpos k hks
    have hrest := ih (k + 1) (by omega)
    omega

private theorem suffixSumFrom_anti (pool : Array OutputGroup)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0) {a b : Nat} (hab : a ≤ b) :
    suffixSumFrom pool b ≤ suffixSumFrom pool a := by
  have : ∀ d, suffixSumFrom pool (a + d) ≤ suffixSumFrom pool a := by
    intro d
    induction d with
    | zero => exact Int.le_refl _
    | succ d' ih =>
      by_cases hlt : a + d' < pool.size
      · have h1 := suffixSumFrom_step hlt
        have h2 := hpos (a + d') hlt
        rw [show a + (d' + 1) = (a + d') + 1 by omega]
        omega
      · rw [suffixSumFrom_eq_zero (by omega)]
        exact suffixSumFrom_nonneg pool hpos a
  have h := this (b - a)
  rwa [show a + (b - a) = b by omega] at h

private theorem buildLookaheadAux_spec (pool : Array OutputGroup) (k : Nat) (hk : k ≤ pool.size)
    (acc : Int) (arr : Array Int)
    (hsize : arr.size = pool.size)
    (hacc : acc = suffixSumFrom pool k)
    (harr : ∀ j, k ≤ j → j < pool.size → arr[j]! = suffixSumFrom pool (j + 1)) :
    let res := buildLookaheadAux pool k acc arr
    res.1.size = pool.size ∧
    res.2 = suffixSumFrom pool 0 ∧
    (∀ j, j < pool.size → res.1[j]! = suffixSumFrom pool (j + 1)) := by
  induction k generalizing acc arr with
  | zero =>
    simp only [buildLookaheadAux]
    exact ⟨hsize, hacc, fun j hj => harr j (Nat.zero_le j) hj⟩
  | succ i ih =>
    simp only [buildLookaheadAux]
    have hi : i < pool.size := by omega
    have hsize' : (arr.set! i acc).size = pool.size := by simp [hsize]
    have hacc' : acc + pool[i]!.selectionAmount = suffixSumFrom pool i := by
      rw [suffixSumFrom_step hi, hacc, Int.add_comm]
    have harr' : ∀ j, i ≤ j → j < pool.size → (arr.set! i acc)[j]! = suffixSumFrom pool (j + 1) := by
      intro j hij hj
      have hj' : j < arr.size := by omega
      have hi' : i < arr.size := by omega
      have hjs : j < (arr.set! i acc).size := by omega
      rw [getElem!_pos (arr.set! i acc) j hjs]
      simp only [Array.set!_eq_setIfInBounds]
      by_cases hje : j = i
      · subst hje
        rw [Array.getElem_setIfInBounds_self]
        exact hacc
      · rw [Array.getElem_setIfInBounds_ne hj' (Ne.symm hje)]
        rw [← getElem!_pos arr j hj']
        exact harr j (by omega) hj
    exact ih (by omega) (acc + pool[i]!.selectionAmount) (arr.set! i acc) hsize' hacc' harr'

private theorem computeLookahead_spec (pool : Array OutputGroup) :
    let res := computeLookahead pool
    res.1.size = pool.size ∧
    res.2 = suffixSumFrom pool 0 ∧
    (∀ j, j < pool.size → res.1[j]! = suffixSumFrom pool (j + 1)) := by
  unfold computeLookahead
  refine buildLookaheadAux_spec pool pool.size (Nat.le_refl _) 0 (Array.replicate pool.size 0)
    (by simp) (by rw [suffixSumFrom_eq_zero (Nat.le_refl _)]) ?_
  intro j hj1 hj2
  omega

private theorem sumAmount_le_suffixSumFrom (pool : Array OutputGroup)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (L : List Nat) (start : Nat)
    (hinc : strictlyInc L) (hlt : allLt pool.size L) (hge : ∀ x ∈ L, start ≤ x) :
    sumAmount pool L ≤ suffixSumFrom pool start := by
  induction L generalizing start with
  | nil =>
    simp only [sumAmount]
    exact suffixSumFrom_nonneg pool hpos start
  | cons x xs ih =>
    have hxs : start ≤ x := hge x (by simp)
    have hxlt : x < pool.size := hlt.1
    have hsub := suffixSumFrom_anti pool hpos hxs
    have hstep := suffixSumFrom_step hxlt
    have htail := ih (x + 1) (strictlyInc_tail hinc) hlt.2 (fun y hy => by
      have := strictlyInc_mem_gt hinc y hy; omega)
    simp only [sumAmount]
    omega

private def suffixMinWeightFrom (pool : Array OutputGroup) (start : Nat) : Int :=
  if h : start < pool.size then
    min (suffixMinWeightFrom pool (start + 1)) pool[start].weight
  else
    INT_MAX
termination_by pool.size - start

private theorem suffixMinWeightFrom_eq_max {pool : Array OutputGroup} {start : Nat}
    (h : pool.size ≤ start) : suffixMinWeightFrom pool start = INT_MAX := by
  unfold suffixMinWeightFrom
  have hnot : ¬ start < pool.size := by omega
  simp [hnot]

private theorem suffixMinWeightFrom_step {pool : Array OutputGroup} {start : Nat}
    (h : start < pool.size) :
    suffixMinWeightFrom pool start = min (suffixMinWeightFrom pool (start + 1)) pool[start]!.weight := by
  conv => lhs; unfold suffixMinWeightFrom
  simp [h]

private theorem buildMinTailAux_spec (pool : Array OutputGroup) (k : Nat) (hk : k ≤ pool.size)
    (minW : Int) (arr : Array Int)
    (hsize : arr.size = pool.size)
    (hmin : minW = suffixMinWeightFrom pool k)
    (harr : ∀ j, k ≤ j → j < pool.size → arr[j]! = suffixMinWeightFrom pool (j + 1)) :
    let res := buildMinTailAux pool k minW arr
    res.size = pool.size ∧
    (∀ j, j < pool.size → res[j]! = suffixMinWeightFrom pool (j + 1)) := by
  induction k generalizing minW arr with
  | zero =>
    simp only [buildMinTailAux]
    exact ⟨hsize, fun j hj => harr j (Nat.zero_le j) hj⟩
  | succ i ih =>
    simp only [buildMinTailAux]
    have hi : i < pool.size := by omega
    have hsize' : (arr.set! i minW).size = pool.size := by simp [hsize]
    have hmin' : min minW pool[i]!.weight = suffixMinWeightFrom pool i := by
      rw [suffixMinWeightFrom_step hi, hmin]
    have harr' : ∀ j, i ≤ j → j < pool.size → (arr.set! i minW)[j]! = suffixMinWeightFrom pool (j + 1) := by
      intro j hij hj
      have hj' : j < arr.size := by omega
      have hi' : i < arr.size := by omega
      have hjs : j < (arr.set! i minW).size := by omega
      rw [getElem!_pos (arr.set! i minW) j hjs]
      simp only [Array.set!_eq_setIfInBounds]
      by_cases hje : j = i
      · subst hje
        rw [Array.getElem_setIfInBounds_self]
        exact hmin
      · rw [Array.getElem_setIfInBounds_ne hj' (Ne.symm hje)]
        rw [← getElem!_pos arr j hj']
        exact harr j (by omega) hj
    exact ih (by omega) (min minW pool[i]!.weight) (arr.set! i minW) hsize' hmin' harr'

private theorem computeMinTailWeight_spec (pool : Array OutputGroup) :
    let res := computeMinTailWeight pool
    res.size = pool.size ∧
    (∀ j, j < pool.size → res[j]! = suffixMinWeightFrom pool (j + 1)) := by
  unfold computeMinTailWeight
  refine buildMinTailAux_spec pool pool.size (Nat.le_refl _) INT_MAX (Array.replicate pool.size INT_MAX)
    (by simp) (by rw [suffixMinWeightFrom_eq_max (Nat.le_refl _)]) ?_
  intro j hj1 hj2
  omega

private theorem suffixMinWeightFrom_le_elem (pool : Array OutputGroup) (start j : Nat)
    (hsj : start ≤ j) (hj : j < pool.size) :
    suffixMinWeightFrom pool start ≤ pool[j]!.weight := by
  have : ∀ d, start + d = j → suffixMinWeightFrom pool start ≤ pool[start + d]!.weight := by
    intro d
    induction d generalizing start with
    | zero =>
      intro heq
      have hs : start < pool.size := by omega
      rw [suffixMinWeightFrom_step hs]
      simp only [Nat.add_zero]
      exact Int.min_le_right _ _
    | succ d' ih =>
      intro heq
      have hs : start < pool.size := by omega
      rw [suffixMinWeightFrom_step hs]
      have h1 : suffixMinWeightFrom pool (start + 1) ≤ pool[(start + 1) + d']!.weight :=
        ih (start + 1) (by omega) (by omega)
      rw [show (start + 1) + d' = start + (d' + 1) by omega] at h1
      exact Int.le_trans (Int.min_le_left _ _) h1
  have := this (j - start) (by omega)
  rwa [show start + (j - start) = j by omega] at this

private theorem suffixMinWeightFrom_nonneg (pool : Array OutputGroup)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0) (start : Nat) :
    0 ≤ suffixMinWeightFrom pool start := by
  induction h : pool.size - start generalizing start with
  | zero =>
    rw [suffixMinWeightFrom_eq_max (by omega)]
    unfold INT_MAX
    omega
  | succ d ih =>
    have hs : start < pool.size := by omega
    rw [suffixMinWeightFrom_step hs]
    have h1 := ih (start + 1) (by omega)
    have h2 := hwt start hs
    omega

private theorem sumWeight_ge_len_mul_minTail (pool : Array OutputGroup) (start : Nat) (L : List Nat)
    (hlt : allLt pool.size L) (hge : ∀ x ∈ L, start ≤ x) :
    (L.length : Int) * suffixMinWeightFrom pool start ≤ sumWeight pool L := by
  induction L with
  | nil => simp [sumWeight]
  | cons x xs ih =>
    simp only [List.length_cons, sumWeight]
    have hx : suffixMinWeightFrom pool start ≤ pool[x]!.weight :=
      suffixMinWeightFrom_le_elem pool start x (hge x (by simp)) hlt.1
    have hxs := ih hlt.2 (fun y hy => hge y (List.mem_cons_of_mem x hy))
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem sumAmount_le_len_mul_bound (pool : Array OutputGroup) (bound : Int) (L : List Nat)
    (hle : ∀ x ∈ L, pool[x]!.selectionAmount ≤ bound) :
    sumAmount pool L ≤ (L.length : Int) * bound := by
  induction L with
  | nil => simp [sumAmount]
  | cons x xs ih =>
    simp only [List.length_cons, sumAmount]
    have hx := hle x (by simp)
    have hxs := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

private theorem ceil_div_le_of_mul_ge {a b k : Int} (ha : a > 0) (hb : b > 0) (h : k * b ≥ a) :
    Int.tdiv (a + b - 1) b ≤ k := by
  have hnum : a + b - 1 ≥ 0 := by omega
  have h1 : Int.tdiv (a + b - 1) b = (a + b - 1) / b := Int.tdiv_eq_ediv_of_nonneg hnum
  rw [h1]
  have h2 : a + b - 1 < (k + 1) * b := by
    have : (k + 1) * b = k * b + b := by rw [Int.add_mul, Int.one_mul]
    omega
  have h3 : (a + b - 1) / b < k + 1 := (Int.ediv_lt_iff_lt_mul hb).mpr h2
  omega

private theorem skipClones_spec (pool : Array OutputGroup) (start : Nat) (hstart : 0 < start) :
    match skipClones pool start with
    | none => ∀ j, start - 1 ≤ j → j < pool.size → pool[j]!.selectionAmount = pool[start - 1]!.selectionAmount
    | some m =>
      start ≤ m ∧ m < pool.size ∧
      ∀ j, start - 1 ≤ j → j < m → pool[j]!.selectionAmount = pool[start - 1]!.selectionAmount := by
  unfold skipClones
  by_cases hlt : start < pool.size
  · simp only [hlt, ↓reduceDIte]
    by_cases heq : (pool[start - 1]!.selectionAmount == pool[start].selectionAmount) = true
    · simp only [heq, ↓reduceIte]
      have heq' : pool[start - 1]!.selectionAmount = pool[start]!.selectionAmount := by
        have h1 := eq_of_beq heq
        rw [getElem!_pos pool start hlt]
        exact h1
      by_cases hend : start + 1 ≥ pool.size
      · simp only [hend, ↓reduceIte]
        intro j hj1 hj2
        by_cases hjs : j = start - 1
        · subst hjs; rfl
        · have hjs2 : j = start := by omega
          subst hjs2; exact heq'.symm
      · simp only [hend, ↓reduceIte]
        have ih := skipClones_spec pool (start + 1) (by omega)
        cases hsc : skipClones pool (start + 1) with
        | none =>
          rw [hsc] at ih
          intro j hj1 hj2
          by_cases hjs : j = start - 1
          · subst hjs; rfl
          · have h1 := ih j (by omega) hj2
            simpa [Nat.add_sub_cancel, ← heq'] using h1
        | some m =>
          rw [hsc] at ih
          refine ⟨by omega, ih.2.1, ?_⟩
          intro j hj1 hj2
          by_cases hjs : j = start - 1
          · subst hjs; rfl
          · have h1 := ih.2.2 j (by omega) hj2
            simpa [Nat.add_sub_cancel, ← heq'] using h1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, hlt, ?_⟩
      intro j hj1 hj2
      have hjs : j = start - 1 := by omega
      subst hjs; rfl
  · simp only [hlt, ↓reduceDIte]
    intro j hj1 hj2
    have hjs : j = start - 1 := by omega
    subst hjs; rfl
termination_by pool.size - start

private theorem pairwise_array_order {α : Type} [Inhabited α] {R : α → α → Prop} {xs : List α}
    (hp : List.Pairwise R xs) {i j : Nat} (hij : i < j) (hj : j < xs.toArray.size) :
    R xs.toArray[i]! xs.toArray[j]! := by
  have hj' : j < xs.length := by simpa using hj
  have hi' : i < xs.length := Nat.lt_trans hij hj'
  have h1 : xs.toArray[i]! = xs[i] := by
    rw [getElem!_pos xs.toArray i (by simpa using hi')]
    simp
  have h2 : xs.toArray[j]! = xs[j] := by
    rw [getElem!_pos xs.toArray j (by simpa using hj')]
    simp
  rw [h1, h2]
  exact List.pairwise_iff_getElem.mp hp i j hi' hj' hij

private theorem bnb_sorted_order {pool : Array OutputGroup}
    (hsorted : ∀ i j, i < j → j < pool.size → bnbCmp pool[j]! pool[i]! = false)
    {i j : Nat} (hij : i < j) (hj : j < pool.size) :
    pool[i]!.selectionAmount > pool[j]!.selectionAmount ∨
    (pool[i]!.selectionAmount = pool[j]!.selectionAmount ∧ pool[i]!.waste ≤ pool[j]!.waste) := by
  have h := hsorted i j hij hj
  unfold bnbCmp at h
  by_cases heq : pool[j]!.selectionAmount = pool[i]!.selectionAmount
  · simp only [heq, beq_self_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
    exact Or.inr ⟨heq.symm, by omega⟩
  · have hne : (pool[j]!.selectionAmount == pool[i]!.selectionAmount) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
    exact Or.inl (by omega)

private theorem cg_sorted_order {pool : Array OutputGroup}
    (hsorted : ∀ i j, i < j → j < pool.size → cgCmp pool[j]! pool[i]! = false)
    {i j : Nat} (hij : i < j) (hj : j < pool.size) :
    pool[i]!.selectionAmount > pool[j]!.selectionAmount ∨
    (pool[i]!.selectionAmount = pool[j]!.selectionAmount ∧ pool[i]!.weight ≤ pool[j]!.weight) := by
  have h := hsorted i j hij hj
  unfold cgCmp at h
  by_cases heq : pool[j]!.selectionAmount = pool[i]!.selectionAmount
  · simp only [heq, beq_self_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
    exact Or.inr ⟨heq.symm, by omega⟩
  · have hne : (pool[j]!.selectionAmount == pool[i]!.selectionAmount) = false := beq_false_of_ne heq
    simp only [hne, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not] at h
    exact Or.inl (by omega)

private theorem bnbStep_currTry_le (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (st : BnBState) :
    (bnbStep pool lookahead target coc maxW totalTries isHigh st).currTry ≤ st.currTry + 1 := by
  unfold bnbStep
  by_cases hd : st.isDone = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases htr : st.currTry + 1 ≥ totalTries
    · simp only [htr, ↓reduceIte]; exact Nat.le_refl _
    · simp only [htr, ↓reduceIte]
      by_cases hc : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hc, ↓reduceIte]
        cases shiftLoopBnB pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste <;> exact Nat.le_refl _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true
        · simp only [hs, ↓reduceIte]
          cases shiftLoopBnB pool (st.nextUtxo :: st.currSelection)
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
            (st.currWeight + pool[st.nextUtxo]!.weight)
            (st.currSelectionWaste + pool[st.nextUtxo]!.waste) <;> exact Nat.le_refl _
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

private theorem bnbLoop_currTry_le (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState) :
    (bnbLoop pool lookahead target coc maxW totalTries isHigh fuel st).currTry ≤ st.currTry + fuel := by
  induction fuel generalizing st with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    unfold bnbLoop
    split
    · omega
    · have h1 := ih (bnbStep pool lookahead target coc maxW totalTries isHigh st)
      have h2 := bnbStep_currTry_le pool lookahead target coc maxW totalTries isHigh st
      omega

theorem bnb_hard_iteration_bound (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    (selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).selectionsEvaluated ≤ totalTries := by
  unfold selectCoinsBnB selectCoinsBnBSorted
  dsimp only
  split
  · exact Nat.zero_le _
  · have h := bnbLoop_currTry_le (sortBy bnbCmp utxoPool).toArray
      (computeLookahead (sortBy bnbCmp utxoPool).toArray).1
      selectionTarget costOfChange maxSelectionWeight totalTries
      ((sortBy bnbCmp utxoPool).toArray[0]!.fee > (sortBy bnbCmp utxoPool).toArray[0]!.longTermFee)
      totalTries bnbInitState
    simp only [bnbInitState, Nat.zero_add] at h
    split <;> exact h

theorem bnb_default_iteration_bound (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) :
    (selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight).selectionsEvaluated ≤ TOTAL_TRIES :=
  bnb_hard_iteration_bound utxoPool selectionTarget costOfChange maxSelectionWeight TOTAL_TRIES

private structure BnBSoundInv (pool : Array OutputGroup) (target coc maxW : Int) (st : BnBState) : Prop where
  currDec : strictlyDec st.currSelection
  currAllLt : allLt pool.size st.currSelection
  currAmtEq : st.currAmount = sumAmount pool st.currSelection
  currWtEq : st.currWeight = sumWeight pool st.currSelection
  currWasteEq : st.currSelectionWaste = sumWaste pool st.currSelection
  nextLt : st.isDone = false → st.nextUtxo < pool.size
  currLtNext : st.isDone = false → ∀ x ∈ st.currSelection, x < st.nextUtxo
  bestEmptyWaste : st.bestSelection = [] → st.bestWaste = MAX_MONEY
  bestValid : st.bestSelection ≠ [] →
    strictlyDec st.bestSelection ∧
    allLt pool.size st.bestSelection ∧
    target ≤ sumAmount pool st.bestSelection ∧
    sumAmount pool st.bestSelection ≤ target + coc ∧
    sumWeight pool st.bestSelection ≤ maxW ∧
    st.bestWaste = sumWaste pool st.bestSelection + (sumAmount pool st.bestSelection - target)

private theorem shiftLoopBnB_sound (pool : Array OutputGroup) (sel : List Nat) (amt wt wst : Int)
    (hdec : strictlyDec sel) (hlt : allLt pool.size sel)
    (hamt : amt = sumAmount pool sel) (hwt : wt = sumWeight pool sel) (hwst : wst = sumWaste pool sel) :
    match shiftLoopBnB pool sel amt wt wst with
    | none => True
    | some (sel', amt', wt', wst', next') =>
      strictlyDec sel' ∧ allLt pool.size sel' ∧
      amt' = sumAmount pool sel' ∧ wt' = sumWeight pool sel' ∧ wst' = sumWaste pool sel' ∧
      next' < pool.size ∧ (∀ x ∈ sel', x < next') := by
  induction sel generalizing amt wt wst with
  | nil => simp [shiftLoopBnB]
  | cons idx rest ih =>
    simp only [shiftLoopBnB]
    have hrestDec : strictlyDec rest := by
      cases rest with
      | nil => trivial
      | cons b bs => exact hdec.2
    have hrestLt : allLt pool.size rest := hlt.2
    have hamt' : amt - pool[idx]!.selectionAmount = sumAmount pool rest := by
      simp only [sumAmount] at hamt; omega
    have hwt' : wt - pool[idx]!.weight = sumWeight pool rest := by
      simp only [sumWeight] at hwt; omega
    have hwst' : wst - pool[idx]!.waste = sumWaste pool rest := by
      simp only [sumWaste] at hwst; omega
    have hsc := skipClones_spec pool (idx + 1) (by omega)
    cases h : skipClones pool (idx + 1) with
    | none => exact ih _ _ _ hrestDec hrestLt hamt' hwt' hwst'
    | some m =>
      rw [h] at hsc
      refine ⟨hrestDec, hrestLt, hamt', hwt', hwst', hsc.2.1, ?_⟩
      intro x hx
      have hxlt : x < idx := strictlyDec_mem_lt hdec x hx
      omega

private theorem bnbEval_sound (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (isHigh : Bool) (st : BnBState)
    (hinv : BnBSoundInv pool target coc maxW st) (hnd : st.isDone = false) :
    let ev := bnbEval pool lookahead target coc maxW isHigh st
    (ev.2.2.2.1 = [] → ev.2.2.2.2 = MAX_MONEY) ∧
    (ev.2.2.2.1 ≠ [] →
      strictlyDec ev.2.2.2.1 ∧
      allLt pool.size ev.2.2.2.1 ∧
      target ≤ sumAmount pool ev.2.2.2.1 ∧
      sumAmount pool ev.2.2.2.1 ≤ target + coc ∧
      sumWeight pool ev.2.2.2.1 ≤ maxW ∧
      ev.2.2.2.2 = sumWaste pool ev.2.2.2.1 + (sumAmount pool ev.2.2.2.1 - target)) := by
  have hidxLt : st.nextUtxo < pool.size := hinv.nextLt hnd
  have hltNext : ∀ x ∈ st.currSelection, x < st.nextUtxo := hinv.currLtNext hnd
  have hcurrDec1 : strictlyDec (st.nextUtxo :: st.currSelection) := by
    cases hs : st.currSelection with
    | nil => trivial
    | cons b bs => exact ⟨hltNext b (by simp [hs]), by rw [← hs]; exact hinv.currDec⟩
  have hcurrLt1 : allLt pool.size (st.nextUtxo :: st.currSelection) := ⟨hidxLt, hinv.currAllLt⟩
  have hamt1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount = sumAmount pool (st.nextUtxo :: st.currSelection) := by
    simp only [sumAmount, hinv.currAmtEq, Int.add_comm]
  have hwt1 : st.currWeight + pool[st.nextUtxo]!.weight = sumWeight pool (st.nextUtxo :: st.currSelection) := by
    simp only [sumWeight, hinv.currWtEq, Int.add_comm]
  have hwst1 : st.currSelectionWaste + pool[st.nextUtxo]!.waste = sumWaste pool (st.nextUtxo :: st.currSelection) := by
    simp only [sumWaste, hinv.currWasteEq, Int.add_comm]
  dsimp only
  unfold bnbEval
  by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < target
  · simp only [h1, ↓reduceIte]; exact ⟨hinv.bestEmptyWaste, hinv.bestValid⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > maxW
    · simp only [h2, ↓reduceIte]; exact ⟨hinv.bestEmptyWaste, hinv.bestValid⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount > target + coc
      · simp only [h3, ↓reduceIte]; exact ⟨hinv.bestEmptyWaste, hinv.bestValid⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : (isHigh && decide (st.currSelectionWaste + pool[st.nextUtxo]!.waste > st.bestWaste)) = true
        · simp only [h4, ↓reduceIte]; exact ⟨hinv.bestEmptyWaste, hinv.bestValid⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ target
          · simp only [h5, ↓reduceIte]
            by_cases h6 : st.currSelectionWaste + pool[st.nextUtxo]!.waste +
                (st.currAmount + pool[st.nextUtxo]!.selectionAmount - target) ≤ st.bestWaste
            · simp only [h6, ↓reduceIte]
              refine ⟨fun h => (by cases h), fun _ => ?_⟩
              refine ⟨hcurrDec1, hcurrLt1, ?_, ?_, ?_, ?_⟩
              · rw [← hamt1]; exact h5
              · rw [← hamt1]; omega
              · rw [← hwt1]; omega
              · rw [← hamt1, ← hwst1]
            · simp only [h6, ↓reduceIte]; exact ⟨hinv.bestEmptyWaste, hinv.bestValid⟩
          · simp only [h5, ↓reduceIte]; exact ⟨hinv.bestEmptyWaste, hinv.bestValid⟩

private theorem bnbStep_sound (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (st : BnBState)
    (hinv : BnBSoundInv pool target coc maxW st) :
    BnBSoundInv pool target coc maxW (bnbStep pool lookahead target coc maxW totalTries isHigh st) := by
  unfold bnbStep
  by_cases hd : st.isDone = true
  · simp [hd, hinv]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
    have hidxLt : st.nextUtxo < pool.size := hinv.nextLt hnd
    have hltNext : ∀ x ∈ st.currSelection, x < st.nextUtxo := hinv.currLtNext hnd
    have hcurrDec1 : strictlyDec (st.nextUtxo :: st.currSelection) := by
      cases hs : st.currSelection with
      | nil => trivial
      | cons b bs => exact ⟨hltNext b (by simp [hs]), by rw [← hs]; exact hinv.currDec⟩
    have hcurrLt1 : allLt pool.size (st.nextUtxo :: st.currSelection) := ⟨hidxLt, hinv.currAllLt⟩
    have hamt1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount = sumAmount pool (st.nextUtxo :: st.currSelection) := by
      simp only [sumAmount, hinv.currAmtEq, Int.add_comm]
    have hwt1 : st.currWeight + pool[st.nextUtxo]!.weight = sumWeight pool (st.nextUtxo :: st.currSelection) := by
      simp only [sumWeight, hinv.currWtEq, Int.add_comm]
    have hwst1 : st.currSelectionWaste + pool[st.nextUtxo]!.waste = sumWaste pool (st.nextUtxo :: st.currSelection) := by
      simp only [sumWaste, hinv.currWasteEq, Int.add_comm]
    have hev := bnbEval_sound pool lookahead target coc maxW isHigh st hinv hnd
    by_cases htr : st.currTry + 1 ≥ totalTries
    · simp only [htr, ↓reduceIte]
      exact {
        currDec := hcurrDec1, currAllLt := hcurrLt1, currAmtEq := hamt1, currWtEq := hwt1,
        currWasteEq := hwst1, nextLt := fun h => (by cases h), currLtNext := fun h => (by cases h),
        bestEmptyWaste := hev.1, bestValid := hev.2 }
    · simp only [htr, ↓reduceIte]
      by_cases hcut : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hcut, ↓reduceIte]
        have hsh := shiftLoopBnB_sound pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste
          hinv.currDec hinv.currAllLt hinv.currAmtEq hinv.currWtEq hinv.currWasteEq
        cases hm : shiftLoopBnB pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste with
        | none =>
          exact {
            currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
            currWasteEq := rfl, nextLt := fun h => (by cases h), currLtNext := fun h => (by cases h),
            bestEmptyWaste := hev.1, bestValid := hev.2 }
        | some res =>
          rcases res with ⟨sel', amt', wt', wst', next'⟩
          rw [hm] at hsh
          exact {
            currDec := hsh.1, currAllLt := hsh.2.1, currAmtEq := hsh.2.2.1, currWtEq := hsh.2.2.2.1,
            currWasteEq := hsh.2.2.2.2.1, nextLt := fun _ => hsh.2.2.2.2.2.1,
            currLtNext := fun _ => hsh.2.2.2.2.2.2, bestEmptyWaste := hev.1, bestValid := hev.2 }
      · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
        have hnextLtPool : st.nextUtxo + 1 < pool.size := by
          have hne : (st.nextUtxo + 1 == pool.size) = false := by
            cases hbeq : (st.nextUtxo + 1 == pool.size)
            · rfl
            · exfalso; apply hcut; simp [hbeq]
          have : st.nextUtxo + 1 ≠ pool.size := fun heq => by simp [heq] at hne
          omega
        by_cases hsh0 : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true
        · simp only [hsh0, ↓reduceIte]
          have hsh := shiftLoopBnB_sound pool (st.nextUtxo :: st.currSelection)
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
            (st.currWeight + pool[st.nextUtxo]!.weight)
            (st.currSelectionWaste + pool[st.nextUtxo]!.waste)
            hcurrDec1 hcurrLt1 hamt1 hwt1 hwst1
          cases hm : shiftLoopBnB pool (st.nextUtxo :: st.currSelection)
              (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
              (st.currWeight + pool[st.nextUtxo]!.weight)
              (st.currSelectionWaste + pool[st.nextUtxo]!.waste) with
          | none =>
            exact {
              currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
              currWasteEq := rfl, nextLt := fun h => (by cases h), currLtNext := fun h => (by cases h),
              bestEmptyWaste := hev.1, bestValid := hev.2 }
          | some res =>
            rcases res with ⟨sel', amt', wt', wst', next'⟩
            rw [hm] at hsh
            exact {
              currDec := hsh.1, currAllLt := hsh.2.1, currAmtEq := hsh.2.2.1, currWtEq := hsh.2.2.2.1,
              currWasteEq := hsh.2.2.2.2.1, nextLt := fun _ => hsh.2.2.2.2.2.1,
              currLtNext := fun _ => hsh.2.2.2.2.2.2, bestEmptyWaste := hev.1, bestValid := hev.2 }
        · simp only [hsh0, Bool.false_eq_true, ↓reduceIte]
          exact {
            currDec := hcurrDec1, currAllLt := hcurrLt1, currAmtEq := hamt1, currWtEq := hwt1,
            currWasteEq := hwst1, nextLt := fun _ => hnextLtPool,
            currLtNext := fun _ x hx => by
              rcases List.mem_cons.mp hx with rfl | hxm
              · exact Nat.lt_succ_self _
              · exact Nat.lt_trans (hltNext x hxm) (Nat.lt_succ_self _),
            bestEmptyWaste := hev.1, bestValid := hev.2 }

private theorem bnbLoop_sound (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState)
    (hinv : BnBSoundInv pool target coc maxW st) :
    BnBSoundInv pool target coc maxW (bnbLoop pool lookahead target coc maxW totalTries isHigh fuel st) := by
  induction fuel generalizing st with
  | zero => exact hinv
  | succ f ih =>
    unfold bnbLoop
    split
    · exact hinv
    · exact ih _ (bnbStep_sound pool lookahead target coc maxW totalTries isHigh st hinv)

theorem bnb_exactness_and_weight_sound (pool : Array OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hok : (selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries).status = .ok) :
    let res := selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries
    selectionTarget ≤ res.selectedAmount ∧
    res.selectedAmount ≤ selectionTarget + costOfChange ∧
    res.selectedWeight ≤ maxSelectionWeight ∧
    res.totalWaste = res.inputWaste + (res.selectedAmount - selectionTarget) ∧
    isValidSubset pool.size res.selectedIndices := by
  unfold selectCoinsBnBSorted at hok ⊢
  dsimp only at hok ⊢
  by_cases hfail : ((computeLookahead pool).2 < selectionTarget || pool.size == 0) = true
  · simp [hfail] at hok
  · simp only [hfail, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hpsize : 0 < pool.size := by
      by_cases h0 : pool.size = 0
      · exfalso; apply hfail; simp [h0]
      · omega
    have hinit : BnBSoundInv pool selectionTarget costOfChange maxSelectionWeight bnbInitState := {
      currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
      currWasteEq := rfl, nextLt := fun _ => hpsize, currLtNext := fun _ _ hx => (by cases hx),
      bestEmptyWaste := fun _ => rfl, bestValid := fun h => absurd rfl h }
    have hfin := bnbLoop_sound pool (computeLookahead pool).1
      selectionTarget costOfChange maxSelectionWeight totalTries
      (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState hinit
    by_cases hemp : (bnbLoop pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight totalTries
        (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState).bestSelection.isEmpty = true
    · simp [hemp] at hok
      split at hok <;> cases hok
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hne' : (bnbLoop pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight totalTries
          (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState).bestSelection ≠ [] := by
        intro hc; simp [hc] at hemp
      obtain ⟨hdec, hlt, hge, hle, hwt, hwst⟩ := hfin.bestValid hne'
      rw [sumAmount_reverse, sumWeight_reverse, sumWaste_reverse]
      refine ⟨hge, hle, hwt, hwst, ?_, strictlyInc_reverse_of_strictlyDec hdec, allLt_reverse hlt⟩
      intro hrev
      exact hne' (List.reverse_eq_nil_iff.mp hrev)

theorem bnb_exactness_and_weight_sound_unsorted (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hok : (selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).status = .ok) :
    let res := selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    selectionTarget ≤ res.selectedAmount ∧
    res.selectedAmount ≤ selectionTarget + costOfChange ∧
    res.selectedWeight ≤ maxSelectionWeight ∧
    res.totalWaste = res.inputWaste + (res.selectedAmount - selectionTarget) := by
  have h := bnb_exactness_and_weight_sound (sortBy bnbCmp utxoPool).toArray
    selectionTarget costOfChange maxSelectionWeight totalTries hok
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

def cloneMaxWeight (pool : Array OutputGroup) (j : Nat) : Int :=
  (List.range (j + 1)).foldl
    (fun m i => if pool[i]!.selectionAmount = pool[j]!.selectionAmount then max m pool[i]!.weight else m)
    pool[j]!.weight

def sumCloneMaxWeight (pool : Array OutputGroup) : List Nat → Int
  | [] => 0
  | i :: is => cloneMaxWeight pool i + sumCloneMaxWeight pool is

private theorem cloneFold_spec (pool : Array OutputGroup) (a : Int) :
    ∀ (l : List Nat) (init : Int),
    init ≤ l.foldl (fun m i => if pool[i]!.selectionAmount = a then max m pool[i]!.weight else m) init ∧
    (∀ i ∈ l, pool[i]!.selectionAmount = a →
      pool[i]!.weight ≤ l.foldl (fun m i => if pool[i]!.selectionAmount = a then max m pool[i]!.weight else m) init) ∧
    (∀ B, init ≤ B → (∀ i ∈ l, pool[i]!.selectionAmount = a → pool[i]!.weight ≤ B) →
      l.foldl (fun m i => if pool[i]!.selectionAmount = a then max m pool[i]!.weight else m) init ≤ B)
  | [], init => ⟨Int.le_refl _, fun _ h _ => absurd h List.not_mem_nil, fun _ h _ => h⟩
  | i :: l, init => by
    simp only [List.foldl_cons]
    let init' := if pool[i]!.selectionAmount = a then max init pool[i]!.weight else init
    have ih := cloneFold_spec pool a l init'
    have hle : init ≤ init' := by
      simp only [init']
      split
      · exact Int.le_max_left _ _
      · exact Int.le_refl _
    refine ⟨Int.le_trans hle ih.1, ?_, ?_⟩
    · intro x hx hxa
      rcases List.mem_cons.mp hx with rfl | hx'
      · have : pool[x]!.weight ≤ init' := by
          simp only [init', hxa, ↓reduceIte]
          exact Int.le_max_right _ _
        exact Int.le_trans this ih.1
      · exact ih.2.1 x hx' hxa
    · intro B hB hall
      apply ih.2.2 B
      · simp only [init']
        split
        · rename_i hia
          exact Int.max_le.mpr ⟨hB, hall i (List.mem_cons_self ..) hia⟩
        · exact hB
      · exact fun x hx hxa => hall x (List.mem_cons_of_mem _ hx) hxa

theorem weight_le_cloneMaxWeight (pool : Array OutputGroup) (j : Nat) :
    pool[j]!.weight ≤ cloneMaxWeight pool j :=
  (cloneFold_spec pool pool[j]!.selectionAmount (List.range (j + 1)) pool[j]!.weight).1

theorem cloneMaxWeight_mono (pool : Array OutputGroup) {i j : Nat} (hij : i ≤ j)
    (heq : pool[i]!.selectionAmount = pool[j]!.selectionAmount) :
    cloneMaxWeight pool i ≤ cloneMaxWeight pool j := by
  have hj := cloneFold_spec pool pool[j]!.selectionAmount (List.range (j + 1)) pool[j]!.weight
  have hi := cloneFold_spec pool pool[i]!.selectionAmount (List.range (i + 1)) pool[i]!.weight
  unfold cloneMaxWeight
  apply hi.2.2
  · exact hj.2.1 i (List.mem_range.mpr (by omega)) heq
  · intro x hx hxa
    have hxj : x < j + 1 := by have := List.mem_range.mp hx; omega
    exact hj.2.1 x (List.mem_range.mpr hxj) (hxa.trans heq)

theorem cloneMaxWeight_eq_weight (pool : Array OutputGroup) (j : Nat)
    (hclone : ∀ i, i < j → pool[i]!.selectionAmount = pool[j]!.selectionAmount →
      pool[i]!.weight ≤ pool[j]!.weight) :
    cloneMaxWeight pool j = pool[j]!.weight := by
  have hj := cloneFold_spec pool pool[j]!.selectionAmount (List.range (j + 1)) pool[j]!.weight
  apply Int.le_antisymm _ (weight_le_cloneMaxWeight pool j)
  apply hj.2.2 _ (Int.le_refl _)
  intro x hx hxa
  have hxj : x < j + 1 := List.mem_range.mp hx
  by_cases hxe : x = j
  · subst hxe; exact Int.le_refl _
  · exact hclone x (by omega) hxa

private theorem sumCloneMaxWeight_append (pool : Array OutputGroup) (a b : List Nat) :
    sumCloneMaxWeight pool (a ++ b) = sumCloneMaxWeight pool a + sumCloneMaxWeight pool b := by
  induction a with
  | nil => simp [sumCloneMaxWeight]
  | cons x xs ih => simp only [List.cons_append, sumCloneMaxWeight, ih]; omega

theorem sumWeight_le_sumCloneMaxWeight (pool : Array OutputGroup) (L : List Nat) :
    sumWeight pool L ≤ sumCloneMaxWeight pool L := by
  induction L with
  | nil => simp [sumWeight, sumCloneMaxWeight]
  | cons x xs ih =>
    simp only [sumWeight, sumCloneMaxWeight]
    have := weight_le_cloneMaxWeight pool x
    omega

theorem sumCloneMaxWeight_eq_sumWeight (pool : Array OutputGroup)
    (hcloneWt : ∀ i j, i < j → j < pool.size →
      pool[i]!.selectionAmount = pool[j]!.selectionAmount → pool[i]!.weight ≤ pool[j]!.weight)
    (L : List Nat) (hL : ∀ x ∈ L, x < pool.size) :
    sumCloneMaxWeight pool L = sumWeight pool L := by
  induction L with
  | nil => simp [sumWeight, sumCloneMaxWeight]
  | cons x xs ih =>
    simp only [sumWeight, sumCloneMaxWeight]
    rw [cloneMaxWeight_eq_weight pool x (fun i hi heq => hcloneWt i x hi (hL x (List.mem_cons_self ..)) heq),
      ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]

private def bnbFeasible (pool : Array OutputGroup) (target coc maxW : Int) (L : List Nat) : Prop :=
  isValidSubset pool.size L ∧
  target ≤ sumAmount pool L ∧
  sumAmount pool L ≤ target + coc ∧
  sumCloneMaxWeight pool L ≤ maxW ∧
  sumWaste pool L + (sumAmount pool L - target) ≤ MAX_MONEY

private def bnbDominated (pool : Array OutputGroup) (target : Int)
    (bestSel : List Nat) (bestWaste : Int) (L : List Nat) : Prop :=
  bestSel ≠ [] ∧ bestWaste ≤ sumWaste pool L + (sumAmount pool L - target)

private def bnbOptInv (pool : Array OutputGroup) (target coc maxW : Int) (st : BnBState) : Prop :=
  (st.isDone = false →
    ∀ L, bnbFeasible pool target coc maxW L →
      listLexLt L (st.currSelection.reverse ++ [st.nextUtxo]) →
      bnbDominated pool target st.bestSelection st.bestWaste L) ∧
  (st.isDone = true → st.algoCompleted = true →
    ∀ L, bnbFeasible pool target coc maxW L →
      bnbDominated pool target st.bestSelection st.bestWaste L)

private theorem shiftLoopBnB_opt (pool : Array OutputGroup) (target coc maxW : Int)
    (hsorted : ∀ i j, i < j → j < pool.size → bnbCmp pool[j]! pool[i]! = false)
    (bestSel : List Nat) (bestWaste : Int)
    (sel : List Nat) (amt wt wst : Int)
    (hdec : strictlyDec sel) (hlt : allLt pool.size sel)
    (hcov : ∀ L, bnbFeasible pool target coc maxW L →
      (listLexLt L sel.reverse ∨ L = sel.reverse ∨ ∃ j tail, L = sel.reverse ++ j :: tail) →
      bnbDominated pool target bestSel bestWaste L) :
    match shiftLoopBnB pool sel amt wt wst with
    | none =>
      ∀ L, bnbFeasible pool target coc maxW L → bnbDominated pool target bestSel bestWaste L
    | some (sel', _, _, _, next') =>
      ∀ L, bnbFeasible pool target coc maxW L →
        listLexLt L (sel'.reverse ++ [next']) → bnbDominated pool target bestSel bestWaste L := by
  induction sel generalizing amt wt wst with
  | nil =>
    simp only [shiftLoopBnB]
    intro L hfeas
    apply hcov L hfeas
    cases hL : L with
    | nil => exact absurd hL hfeas.1.1
    | cons j tail => exact Or.inr (Or.inr ⟨j, tail, by simp⟩)
  | cons idx rest ih =>
    simp only [shiftLoopBnB]
    have hrestDec : strictlyDec rest := by
      cases rest with
      | nil => trivial
      | cons b bs => exact hdec.2
    have hrestLt : allLt pool.size rest := hlt.2
    have hsc := skipClones_spec pool (idx + 1) (by omega)
    have hidxDom : ∀ j tail, idx < j → j < pool.size →
        pool[j]!.selectionAmount = pool[idx]!.selectionAmount →
        bnbFeasible pool target coc maxW (rest.reverse ++ j :: tail) →
        bnbDominated pool target bestSel bestWaste (rest.reverse ++ j :: tail) := by
      intro j tail hij hj heq hfeas
      have hord := bnb_sorted_order hsorted hij hj
      have hwasteLe : pool[idx]!.waste ≤ pool[j]!.waste := by
        rcases hord with hgt | ⟨_, hwl⟩
        · omega
        · exact hwl
      have hwtLe : cloneMaxWeight pool idx ≤ cloneMaxWeight pool j :=
        cloneMaxWeight_mono pool (Nat.le_of_lt hij) heq.symm
      let L' := rest.reverse ++ idx :: tail
      have hfeas' : bnbFeasible pool target coc maxW L' := by
        have hincL : strictlyInc (rest.reverse ++ j :: tail) := hfeas.1.2.1
        have hltL : allLt pool.size (rest.reverse ++ j :: tail) := hfeas.1.2.2
        have hincRest : strictlyInc rest.reverse := strictlyInc_reverse_of_strictlyDec hrestDec
        have hincTail : strictlyInc tail := strictlyInc_tail (strictlyInc_of_append_right hincL)
        have htailGtJ : ∀ y ∈ tail, j < y := strictlyInc_mem_gt (strictlyInc_of_append_right hincL)
        have hincIdxTail : strictlyInc (idx :: tail) := by
          cases tail with
          | nil => trivial
          | cons y ys => exact ⟨Nat.lt_trans hij (htailGtJ y (by simp)), hincTail⟩
        have hincL' : strictlyInc L' :=
          strictlyInc_append_two hincRest hincIdxTail (fun x hx y hy => by
            have hxlt : x < idx := strictlyDec_mem_lt hdec x (List.mem_reverse.mp hx)
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact hxlt
            · exact Nat.lt_trans hxlt (Nat.lt_trans hij (htailGtJ y hyt)))
        have hltL' : allLt pool.size L' := by
          apply allLt_of_mem
          intro x hx
          rcases List.mem_append.mp hx with hxr | hxrt
          · exact mem_lt_of_allLt (allLt_reverse hrestLt) x hxr
          · rcases List.mem_cons.mp hxrt with rfl | hxt
            · exact hlt.1
            · exact mem_lt_of_allLt hltL x (List.mem_append_right _ (List.mem_cons_of_mem j hxt))
        have hamtEq : sumAmount pool L' = sumAmount pool (rest.reverse ++ j :: tail) := by
          simp only [L', sumAmount_append, sumAmount, heq]
        have hwtL' : sumCloneMaxWeight pool L' ≤ sumCloneMaxWeight pool (rest.reverse ++ j :: tail) := by
          simp only [L', sumCloneMaxWeight_append, sumCloneMaxWeight]; omega
        have hwstL' : sumWaste pool L' ≤ sumWaste pool (rest.reverse ++ j :: tail) := by
          simp only [L', sumWaste_append, sumWaste]; omega
        refine ⟨⟨by simp [L'], hincL', hltL'⟩, ?_, ?_, ?_, ?_⟩
        · rw [hamtEq]; exact hfeas.2.1
        · rw [hamtEq]; exact hfeas.2.2.1
        · exact Int.le_trans hwtL' hfeas.2.2.2.1
        · have := hfeas.2.2.2.2; rw [hamtEq]; omega
      have hdom' : bnbDominated pool target bestSel bestWaste L' := by
        apply hcov L' hfeas'
        cases tail with
        | nil => exact Or.inr (Or.inl (by simp [L']))
        | cons t ts => exact Or.inr (Or.inr ⟨t, ts, by simp [L']⟩)
      refine ⟨hdom'.1, ?_⟩
      have hamtEq : sumAmount pool L' = sumAmount pool (rest.reverse ++ j :: tail) := by
        simp only [L', sumAmount_append, sumAmount, heq]
      have hwstL' : sumWaste pool L' ≤ sumWaste pool (rest.reverse ++ j :: tail) := by
        simp only [L', sumWaste_append, sumWaste]; omega
      have := hdom'.2
      rw [hamtEq] at this
      omega
    cases h : skipClones pool (idx + 1) with
    | none =>
      rw [h] at hsc
      apply ih _ _ _ hrestDec hrestLt
      intro L hfeas hcase
      rcases hcase with hlt1 | heq1 | ⟨j, tail, rfl⟩
      · apply hcov L hfeas
        exact Or.inl (listLexLt_trans hlt1 (by simpa using listLexLt_prefix_cons rest.reverse idx []))
      · apply hcov L hfeas
        exact Or.inl (by simpa [heq1] using listLexLt_prefix_cons rest.reverse idx [])
      · by_cases hji : j < idx
        · apply hcov _ hfeas
          left
          rw [List.reverse_cons, listLexLt_append_cancel]
          exact Or.inl hji
        · by_cases hje : j = idx
          · subst hje
            apply hcov _ hfeas
            cases tail with
            | nil => exact Or.inr (Or.inl (by simp))
            | cons t ts => exact Or.inr (Or.inr ⟨t, ts, by simp⟩)
          · have hij : idx < j := by omega
            have hjlt : j < pool.size :=
              mem_lt_of_allLt hfeas.1.2.2 j (List.mem_append_right _ (by simp))
            have heq := hsc j (by omega) hjlt
            simpa [Nat.add_sub_cancel] using hidxDom j tail hij hjlt (by simpa [Nat.add_sub_cancel] using heq) hfeas
    | some m =>
      rw [h] at hsc
      intro L hfeas hlex
      rcases listLexLt_between_shift (idx := idx) hlex with hlt1 | ⟨j, tail, rfl, hge, hjm⟩
      · apply hcov L hfeas
        left
        simpa [List.reverse_cons] using hlt1
      · by_cases hje : j = idx
        · subst hje
          apply hcov _ hfeas
          cases tail with
          | nil => exact Or.inr (Or.inl (by simp))
          | cons t ts => exact Or.inr (Or.inr ⟨t, ts, by simp⟩)
        · have hij : idx < j := by omega
          have hjlt : j < pool.size :=
            mem_lt_of_allLt hfeas.1.2.2 j (List.mem_append_right _ (by simp))
          have heq := hsc.2.2 j (by omega) hjm
          exact hidxDom j tail hij hjlt (by simpa [Nat.add_sub_cancel] using heq) hfeas

private theorem bnbEval_mono (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (isHigh : Bool) (st : BnBState) (hne : st.bestSelection ≠ []) :
    let ev := bnbEval pool lookahead target coc maxW isHigh st
    ev.2.2.2.1 ≠ [] ∧ ev.2.2.2.2 ≤ st.bestWaste := by
  dsimp only
  unfold bnbEval
  by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < target
  · simp only [h1, ↓reduceIte]; exact ⟨hne, Int.le_refl _⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > maxW
    · simp only [h2, ↓reduceIte]; exact ⟨hne, Int.le_refl _⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount > target + coc
      · simp only [h3, ↓reduceIte]; exact ⟨hne, Int.le_refl _⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : (isHigh && decide (st.currSelectionWaste + pool[st.nextUtxo]!.waste > st.bestWaste)) = true
        · simp only [h4, ↓reduceIte]; exact ⟨hne, Int.le_refl _⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ target
          · simp only [h5, ↓reduceIte]
            by_cases h6 : st.currSelectionWaste + pool[st.nextUtxo]!.waste +
                (st.currAmount + pool[st.nextUtxo]!.selectionAmount - target) ≤ st.bestWaste
            · rw [ite_eq_left_of_eq_true _ _ (eq_true h6)]; exact ⟨List.cons_ne_nil _ _, h6⟩
            · rw [ite_eq_right_of_eq_false _ _ (eq_false h6)]; exact ⟨hne, Int.le_refl _⟩
          · simp only [h5, ↓reduceIte]; exact ⟨hne, Int.le_refl _⟩

private theorem bnbStep_opt (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (st : BnBState)
    (hlook : ∀ j, j < pool.size → lookahead[j]! = suffixSumFrom pool (j + 1))
    (hsorted : ∀ i j, i < j → j < pool.size → bnbCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hadd : ∀ i, i < pool.size → pool[i]!.selectionAmount + pool[i]!.waste ≥ 0)
    (hhigh : isHigh = true → ∀ i, i < pool.size → pool[i]!.waste ≥ 0)
    (hsnd : BnBSoundInv pool target coc maxW st)
    (hopt : bnbOptInv pool target coc maxW st) :
    bnbOptInv pool target coc maxW (bnbStep pool lookahead target coc maxW totalTries isHigh st) := by
  unfold bnbStep
  by_cases hd : st.isDone = true
  · simp [hd, hopt]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
    have hidxLt : st.nextUtxo < pool.size := hsnd.nextLt hnd
    have hltNext : ∀ x ∈ st.currSelection, x < st.nextUtxo := hsnd.currLtNext hnd
    have hcurrDec1 : strictlyDec (st.nextUtxo :: st.currSelection) := by
      cases hs : st.currSelection with
      | nil => trivial
      | cons b bs => exact ⟨hltNext b (by simp [hs]), by rw [← hs]; exact hsnd.currDec⟩
    have hcurrLt1 : allLt pool.size (st.nextUtxo :: st.currSelection) := ⟨hidxLt, hsnd.currAllLt⟩
    let pfx := st.currSelection.reverse
    let idx := st.nextUtxo
    let sel1 := idx :: st.currSelection
    let currAmount := st.currAmount + pool[idx]!.selectionAmount
    let currWeight := st.currWeight + pool[idx]!.weight
    let currSelectionWaste := st.currSelectionWaste + pool[idx]!.waste
    have hamt1 : currAmount = sumAmount pool (pfx ++ [idx]) := by
      simp only [currAmount, pfx, sumAmount_append, sumAmount, sumAmount_reverse, hsnd.currAmtEq]
      omega
    have hwt1 : currWeight = sumWeight pool (pfx ++ [idx]) := by
      simp only [currWeight, pfx, sumWeight_append, sumWeight, sumWeight_reverse, hsnd.currWtEq]
      omega
    have hwst1 : currSelectionWaste = sumWaste pool (pfx ++ [idx]) := by
      simp only [currSelectionWaste, pfx, sumWaste_append, sumWaste, sumWaste_reverse, hsnd.currWasteEq]
      omega
    have hprev : ∀ L, bnbFeasible pool target coc maxW L →
        listLexLt L (pfx ++ [idx]) → bnbDominated pool target st.bestSelection st.bestWaste L :=
      hopt.1 hnd
    have hmonoBest : ∀ L, bnbDominated pool target st.bestSelection st.bestWaste L →
        bnbDominated pool target
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2 L := by
      intro L hdom
      have ⟨h1, h2⟩ := bnbEval_mono pool lookahead target coc maxW isHigh st hdom.1
      exact ⟨h1, Int.le_trans h2 hdom.2⟩
    have hselfDom : bnbFeasible pool target coc maxW (pfx ++ [idx]) →
        bnbDominated pool target
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2 (pfx ++ [idx]) := by
      intro hfeas
      unfold bnbEval
      dsimp only
      have hlook0 : 0 ≤ suffixSumFrom pool (idx + 1) := suffixSumFrom_nonneg pool hpos (idx + 1)
      have hnot1 : ¬ st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < target := by
        change ¬ currAmount + lookahead[idx]! < target
        rw [hlook idx hidxLt, hamt1]; have := hfeas.2.1; omega
      have hnot2 : ¬ st.currWeight + pool[st.nextUtxo]!.weight > maxW := by
        change ¬ currWeight > maxW
        rw [hwt1]; have := Int.le_trans (sumWeight_le_sumCloneMaxWeight pool _) hfeas.2.2.2.1; omega
      have hnot3 : ¬ st.currAmount + pool[st.nextUtxo]!.selectionAmount > target + coc := by
        change ¬ currAmount > target + coc
        rw [hamt1]; have := hfeas.2.2.1; omega
      simp only [hnot1, hnot2, hnot3, ↓reduceIte]
      by_cases h4 : (isHigh && decide (st.currSelectionWaste + pool[st.nextUtxo]!.waste > st.bestWaste)) = true
      · simp only [h4, ↓reduceIte]
        have hgt : currSelectionWaste > st.bestWaste := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h4).2
        have hne : st.bestSelection ≠ [] := by
          intro hemp
          have hinitW := hsnd.bestEmptyWaste hemp
          have h1 := hfeas.2.1
          have h2 := hfeas.2.2.2.2
          omega
        refine ⟨hne, ?_⟩
        have := hfeas.2.1
        omega
      · simp only [h4, Bool.false_eq_true, ↓reduceIte]
        have hge : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ target := by
          change currAmount ≥ target; rw [hamt1]; exact hfeas.2.1
        simp only [hge, ↓reduceIte]
        by_cases hle : st.currSelectionWaste + pool[st.nextUtxo]!.waste +
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount - target) ≤ st.bestWaste
        · simp only [hle, ↓reduceIte]
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          change currSelectionWaste + (currAmount - target) ≤ _
          omega
        · simp only [hle, ↓reduceIte]
          have hne : st.bestSelection ≠ [] := by
            intro hemp
            have hinitW := hsnd.bestEmptyWaste hemp
            have h2 := hfeas.2.2.2.2
            change ¬ currSelectionWaste + (currAmount - target) ≤ st.bestWaste at hle
            omega
          refine ⟨hne, ?_⟩
          change ¬ currSelectionWaste + (currAmount - target) ≤ st.bestWaste at hle
          omega
    have hshiftDom : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true →
        ∀ t ts, bnbFeasible pool target coc maxW ((pfx ++ [idx]) ++ t :: ts) →
        bnbDominated pool target
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2 ((pfx ++ [idx]) ++ t :: ts) := by
      intro hsh t ts hfeas
      unfold bnbEval at hsh ⊢
      dsimp only at hsh ⊢
      have htall : allLt pool.size (t :: ts) :=
        allLt_of_mem (fun x hx => mem_lt_of_allLt hfeas.1.2.2 x (List.mem_append_right _ hx))
      by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < target
      · simp [h1] at hsh
      · simp only [h1, ↓reduceIte] at hsh ⊢
        by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > maxW
        · exfalso
          have hwtTail := sumWeight_nonneg_tail pool hwt (t :: ts) htall
          have hwtTot : sumWeight pool ((pfx ++ [idx]) ++ t :: ts) = currWeight + sumWeight pool (t :: ts) := by
            rw [sumWeight_append, hwt1]
          have := Int.le_trans (sumWeight_le_sumCloneMaxWeight pool _) hfeas.2.2.2.1
          change currWeight > maxW at h2
          omega
        · simp only [h2, ↓reduceIte] at hsh ⊢
          by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount > target + coc
          · exfalso
            have hamtTail := sumAmount_pos_tail pool hpos (t :: ts) htall
            have hamtTot : sumAmount pool ((pfx ++ [idx]) ++ t :: ts) = currAmount + sumAmount pool (t :: ts) := by
              rw [sumAmount_append, hamt1]
            have := hfeas.2.2.1
            change currAmount > target + coc at h3
            omega
          · simp only [h3, ↓reduceIte] at hsh ⊢
            by_cases h4 : (isHigh && decide (st.currSelectionWaste + pool[st.nextUtxo]!.waste > st.bestWaste)) = true
            · simp only [h4, ↓reduceIte]
              have h4a : isHigh = true := ((Bool.and_eq_true _ _).mp h4).1
              have h4b : currSelectionWaste > st.bestWaste := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h4).2
              have hwTail := sumWaste_nonneg_tail pool (hhigh h4a) (t :: ts) htall
              have hwTot : sumWaste pool ((pfx ++ [idx]) ++ t :: ts) = currSelectionWaste + sumWaste pool (t :: ts) := by
                rw [sumWaste_append, hwst1]
              have hne : st.bestSelection ≠ [] := by
                intro hemp
                have hinitW := hsnd.bestEmptyWaste hemp
                have := hfeas.2.1
                have := hfeas.2.2.2.2
                omega
              refine ⟨hne, ?_⟩
              have := hfeas.2.1
              omega
            · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hsh ⊢
              by_cases h5 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ target
              · simp only [h5, ↓reduceIte]
                have haddTail := sumAmount_plus_waste_nonneg pool hadd (t :: ts) htall
                have hamtTot : sumAmount pool ((pfx ++ [idx]) ++ t :: ts) = currAmount + sumAmount pool (t :: ts) := by
                  rw [sumAmount_append, hamt1]
                have hwTot : sumWaste pool ((pfx ++ [idx]) ++ t :: ts) = currSelectionWaste + sumWaste pool (t :: ts) := by
                  rw [sumWaste_append, hwst1]
                by_cases hle : st.currSelectionWaste + pool[st.nextUtxo]!.waste +
                    (st.currAmount + pool[st.nextUtxo]!.selectionAmount - target) ≤ st.bestWaste
                · simp only [hle, ↓reduceIte]
                  refine ⟨List.cons_ne_nil _ _, ?_⟩
                  change currSelectionWaste + (currAmount - target) ≤ _
                  omega
                · simp only [hle, ↓reduceIte]
                  have hne : st.bestSelection ≠ [] := by
                    intro hemp
                    have hinitW := hsnd.bestEmptyWaste hemp
                    have := hfeas.2.2.2.2
                    change ¬ currSelectionWaste + (currAmount - target) ≤ st.bestWaste at hle
                    omega
                  refine ⟨hne, ?_⟩
                  change ¬ currSelectionWaste + (currAmount - target) ≤ st.bestWaste at hle
                  omega
              · simp [h5] at hsh
    have hcutDom : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (idx + 1 == pool.size)) = true →
        ∀ j tail, idx ≤ j → bnbFeasible pool target coc maxW (pfx ++ j :: tail) →
        bnbDominated pool target
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2 (pfx ++ j :: tail) := by
      intro hcut j tail hij hfeas
      by_cases hend : (idx + 1 == pool.size) = true
      · have heqEnd : idx + 1 = pool.size := eq_of_beq hend
        have hjlt : j < pool.size := mem_lt_of_allLt hfeas.1.2.2 j (List.mem_append_right _ (by simp))
        have hji : j = idx := by omega
        subst hji
        cases tail with
        | nil => exact hselfDom hfeas
        | cons t ts =>
          exfalso
          have htlt : t < pool.size := mem_lt_of_allLt hfeas.1.2.2 t (List.mem_append_right _ (by simp))
          have hgt : idx < t := strictlyInc_mem_gt (strictlyInc_of_append_right hfeas.1.2.1) t (by simp)
          omega
      · have hcut0 : (bnbEval pool lookahead target coc maxW isHigh st).1 = true := by
          cases he1 : (bnbEval pool lookahead target coc maxW isHigh st).1
          · simp [he1, hend] at hcut
          · rfl
        have hlookLt : currAmount + lookahead[idx]! < target := by
          unfold bnbEval at hcut0
          dsimp only at hcut0
          by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < target
          · exact h1
          · simp only [h1, ↓reduceIte] at hcut0
            by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > maxW
            · simp [h2] at hcut0
            · simp only [h2, ↓reduceIte] at hcut0
              by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount > target + coc
              · simp [h3] at hcut0
              · simp only [h3, ↓reduceIte] at hcut0
                by_cases h4 : (isHigh && decide (st.currSelectionWaste + pool[st.nextUtxo]!.waste > st.bestWaste)) = true
                · simp [h4] at hcut0
                · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hcut0
                  by_cases h5 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ target
                  · simp only [h5, ↓reduceIte] at hcut0
                    by_cases h6 : st.currSelectionWaste + pool[st.nextUtxo]!.waste +
                        (st.currAmount + pool[st.nextUtxo]!.selectionAmount - target) ≤ st.bestWaste <;> simp [h6] at hcut0
                  · simp [h5] at hcut0
        exfalso
        have hlookEq := hlook idx hidxLt
        have hincR : strictlyInc (j :: tail) := strictlyInc_of_append_right hfeas.1.2.1
        have hltR : allLt pool.size (j :: tail) :=
          allLt_of_mem (fun x hx => mem_lt_of_allLt hfeas.1.2.2 x (List.mem_append_right _ hx))
        by_cases hje : j = idx
        · subst hje
          have htailGt : ∀ y ∈ tail, idx + 1 ≤ y := fun y hy => by
            have := strictlyInc_mem_gt hincR y hy; omega
          have hbound := sumAmount_le_suffixSumFrom pool hpos tail (idx + 1) (strictlyInc_tail hincR) hltR.2 htailGt
          have hamtL : sumAmount pool (pfx ++ idx :: tail) = currAmount + sumAmount pool tail := by
            rw [sumAmount_append, sumAmount]
            have : sumAmount pool pfx = st.currAmount := by rw [sumAmount_reverse, hsnd.currAmtEq]
            dsimp only [currAmount]; omega
          have := hfeas.2.1
          omega
        · have hge1 : ∀ y ∈ j :: tail, idx + 1 ≤ y := fun y hy => by
            rcases List.mem_cons.mp hy with rfl | hyt
            · omega
            · have := strictlyInc_mem_gt hincR y hyt; omega
          have hbound := sumAmount_le_suffixSumFrom pool hpos (j :: tail) (idx + 1) hincR hltR hge1
          have hamtL : sumAmount pool (pfx ++ j :: tail) = st.currAmount + sumAmount pool (j :: tail) := by
            rw [sumAmount_append, sumAmount_reverse, hsnd.currAmtEq]
          have hupos := hpos idx hidxLt
          have := hfeas.2.1
          dsimp only [currAmount] at hlookLt
          omega
    by_cases htr : st.currTry + 1 ≥ totalTries
    · simp only [htr, ↓reduceIte]
      exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
    · simp only [htr, ↓reduceIte]
      by_cases hcut : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hcut, ↓reduceIte]
        have hcov : ∀ L, bnbFeasible pool target coc maxW L →
            (listLexLt L pfx ∨ L = pfx ∨ ∃ j tail, L = pfx ++ j :: tail) →
            bnbDominated pool target
              (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
              (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2 L := by
          intro L hfeas hcase
          rcases hcase with hlt1 | heq1 | ⟨j, tail, rfl⟩
          · exact hmonoBest L (hprev L hfeas (listLexLt_trans hlt1 (listLexLt_prefix_cons pfx idx [])))
          · exact hmonoBest L (hprev L hfeas (by simpa [heq1] using listLexLt_prefix_cons pfx idx []))
          · by_cases hji : j < idx
            · apply hmonoBest _ (hprev _ hfeas ?_)
              rw [listLexLt_append_cancel]
              exact Or.inl hji
            · exact hcutDom hcut j tail (Nat.le_of_not_lt hji) hfeas
        have hsh := shiftLoopBnB_opt pool target coc maxW hsorted
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
          (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2
          st.currSelection st.currAmount st.currWeight st.currSelectionWaste hsnd.currDec hsnd.currAllLt hcov
        cases hm : shiftLoopBnB pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste with
        | none =>
          rw [hm] at hsh
          exact ⟨fun h => (by cases h), fun _ _ => hsh⟩
        | some res =>
          rcases res with ⟨sel', amt', wt', wst', next'⟩
          rw [hm] at hsh
          exact ⟨fun _ => hsh, fun h => (by cases h)⟩
      · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
        by_cases hsh0 : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true
        · simp only [hsh0, ↓reduceIte]
          have hcov : ∀ L, bnbFeasible pool target coc maxW L →
              (listLexLt L sel1.reverse ∨ L = sel1.reverse ∨ ∃ t ts, L = sel1.reverse ++ t :: ts) →
              bnbDominated pool target
                (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
                (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2 L := by
            intro L hfeas hcase
            have hsel1Rev : sel1.reverse = pfx ++ [idx] := by simp [sel1, pfx]
            rw [hsel1Rev] at hcase
            rcases hcase with hlt1 | rfl | ⟨t, ts, rfl⟩
            · exact hmonoBest L (hprev L hfeas hlt1)
            · exact hselfDom hfeas
            · exact hshiftDom hsh0 t ts hfeas
          have hsh := shiftLoopBnB_opt pool target coc maxW hsorted
            (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.1
            (bnbEval pool lookahead target coc maxW isHigh st).2.2.2.2
            sel1 currAmount currWeight currSelectionWaste hcurrDec1 hcurrLt1 hcov
          cases hm : shiftLoopBnB pool sel1 currAmount currWeight currSelectionWaste with
          | none =>
            rw [hm] at hsh
            exact ⟨fun h => (by cases h), fun _ _ => hsh⟩
          | some res =>
            rcases res with ⟨sel', amt', wt', wst', next'⟩
            rw [hm] at hsh
            exact ⟨fun _ => hsh, fun h => (by cases h)⟩
        · simp only [hsh0, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ L hfeas hlex => ?_, fun h => (by cases h)⟩
          have hrew : (sel1.reverse ++ [idx + 1]) = pfx ++ [idx, idx + 1] := by simp [sel1, pfx]
          rw [hrew] at hlex
          rcases listLexLt_between_step hfeas.1.2.1 hlex with hlt1 | rfl
          · exact hmonoBest L (hprev L hfeas hlt1)
          · exact hselfDom hfeas

private theorem bnbLoop_opt (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState)
    (hlook : ∀ j, j < pool.size → lookahead[j]! = suffixSumFrom pool (j + 1))
    (hsorted : ∀ i j, i < j → j < pool.size → bnbCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hadd : ∀ i, i < pool.size → pool[i]!.selectionAmount + pool[i]!.waste ≥ 0)
    (hhigh : isHigh = true → ∀ i, i < pool.size → pool[i]!.waste ≥ 0)
    (hsnd : BnBSoundInv pool target coc maxW st)
    (hopt : bnbOptInv pool target coc maxW st) :
    bnbOptInv pool target coc maxW (bnbLoop pool lookahead target coc maxW totalTries isHigh fuel st) := by
  induction fuel generalizing st with
  | zero => exact hopt
  | succ f ih =>
    unfold bnbLoop
    split
    · exact hopt
    · exact ih _
        (bnbStep_sound pool lookahead target coc maxW totalTries isHigh st hsnd)
        (bnbStep_opt pool lookahead target coc maxW totalTries isHigh st
          hlook hsorted hpos hwt hadd hhigh hsnd hopt)

private theorem bnbStep_notDone_notComp (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (st : BnBState)
    (hnd : st.isDone = false) :
    (bnbStep pool lookahead target coc maxW totalTries isHigh st).isDone = false →
    (bnbStep pool lookahead target coc maxW totalTries isHigh st).algoCompleted = false := by
  unfold bnbStep
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  by_cases htr : st.currTry + 1 ≥ totalTries
  · simp [htr]
  · simp only [htr, ↓reduceIte]
    by_cases hcut : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (st.nextUtxo + 1 == pool.size)) = true
    · simp only [hcut, ↓reduceIte]
      cases shiftLoopBnB pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste <;> simp
    · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
      by_cases hsh : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true
      · simp only [hsh, ↓reduceIte]
        cases shiftLoopBnB pool (st.nextUtxo :: st.currSelection)
          (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
          (st.currWeight + pool[st.nextUtxo]!.weight)
          (st.currSelectionWaste + pool[st.nextUtxo]!.waste) <;> simp
      · simp [hsh]

private theorem bnbLoop_done_of_comp (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState)
    (hinit : st.isDone = false → st.algoCompleted = false) :
    (bnbLoop pool lookahead target coc maxW totalTries isHigh fuel st).algoCompleted = true →
    (bnbLoop pool lookahead target coc maxW totalTries isHigh fuel st).isDone = true := by
  induction fuel generalizing st with
  | zero =>
    unfold bnbLoop
    intro hcomp
    by_cases hd : st.isDone = true
    · exact hd
    · have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
      have := hinit hnd
      rw [hcomp] at this; cases this
  | succ f ih =>
    unfold bnbLoop
    by_cases hd : st.isDone = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]; intro _; exact hd
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
      have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
      exact ih _ (bnbStep_notDone_notComp pool lookahead target coc maxW totalTries isHigh st hnd)

theorem bnb_optimality_when_completed_cloneMax (pool : Array OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hsorted : ∀ i j, i < j → j < pool.size → bnbCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hadd : ∀ i, i < pool.size → pool[i]!.selectionAmount + pool[i]!.waste ≥ 0)
    (hhigh : pool.size > 0 → pool[0]!.fee > pool[0]!.longTermFee → ∀ i, i < pool.size → pool[i]!.waste ≥ 0)
    (hcomp : (selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset pool.size L)
    (hge : selectionTarget ≤ sumAmount pool L)
    (hle : sumAmount pool L ≤ selectionTarget + costOfChange)
    (hwtL : sumCloneMaxWeight pool L ≤ maxSelectionWeight)
    (hwMax : sumWaste pool L + (sumAmount pool L - selectionTarget) ≤ MAX_MONEY) :
    let res := selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries
    res.status = .ok ∧ res.totalWaste ≤ sumWaste pool L + (sumAmount pool L - selectionTarget) := by
  have hlookSpec := computeLookahead_spec pool
  have hfeas : bnbFeasible pool selectionTarget costOfChange maxSelectionWeight L :=
    ⟨hvalid, hge, hle, hwtL, hwMax⟩
  have hpsize : 0 < pool.size := by
    cases hL : L with
    | nil => exact absurd hL hvalid.1
    | cons a as =>
      rw [hL] at hvalid
      have := hvalid.2.2.1
      omega
  have htotGe : selectionTarget ≤ (computeLookahead pool).2 := by
    rw [hlookSpec.2.1]
    have hsumLe := sumAmount_le_suffixSumFrom pool hpos L 0 hvalid.2.1 hvalid.2.2 (fun _ _ => Nat.zero_le _)
    omega
  have hnotFail : ((computeLookahead pool).2 < selectionTarget || pool.size == 0) = false := by
    have h1 : ¬ (computeLookahead pool).2 < selectionTarget := by omega
    have h2 : (pool.size == 0) = false := beq_false_of_ne (by omega)
    simp [h1, h2]
  unfold selectCoinsBnBSorted at hcomp ⊢
  dsimp only at hcomp ⊢
  rw [hnotFail] at hcomp ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hcomp ⊢
  let isHigh := decide (pool[0]!.fee > pool[0]!.longTermFee)
  have hinitSnd : BnBSoundInv pool selectionTarget costOfChange maxSelectionWeight bnbInitState := {
    currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
    currWasteEq := rfl, nextLt := fun _ => hpsize, currLtNext := fun _ _ hx => (by cases hx),
    bestEmptyWaste := fun _ => rfl, bestValid := fun h => absurd rfl h }
  have hinitOpt : bnbOptInv pool selectionTarget costOfChange maxSelectionWeight bnbInitState := by
    refine ⟨fun _ L' hf hlex => ?_, fun h => by cases h⟩
    exfalso
    exact listLexLt_nonempty_zero L' hf.1.1 (by simpa [bnbInitState] using hlex)
  have hhigh' : isHigh = true → ∀ i, i < pool.size → pool[i]!.waste ≥ 0 := fun hh =>
    hhigh hpsize (decide_eq_true_eq.mp hh)
  have hfinOpt := bnbLoop_opt pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
    totalTries isHigh totalTries bnbInitState hlookSpec.2.2 hsorted hpos hwt hadd hhigh' hinitSnd hinitOpt
  have hcompFin : (bnbLoop pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
      totalTries isHigh totalTries bnbInitState).algoCompleted = true := by
    split at hcomp <;> exact hcomp
  have hfinDone : (bnbLoop pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
      totalTries isHigh totalTries bnbInitState).isDone = true := by
    cases htr : totalTries with
    | zero => omega
    | succ t' =>
      rw [htr] at hcompFin
      unfold bnbLoop at hcompFin ⊢
      have hnd0 : bnbInitState.isDone = false := rfl
      simp only [hnd0, Bool.false_eq_true, ↓reduceIte] at hcompFin ⊢
      exact bnbLoop_done_of_comp pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
        (t' + 1) isHigh t' _
        (bnbStep_notDone_notComp pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
          (t' + 1) isHigh bnbInitState hnd0)
        hcompFin
  have hdom := hfinOpt.2 hfinDone hcompFin L hfeas
  have hnotEmp : (bnbLoop pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
      totalTries isHigh totalTries bnbInitState).bestSelection.isEmpty = false := by
    cases hbe : (bnbLoop pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
        totalTries isHigh totalTries bnbInitState).bestSelection with
    | nil => exact absurd hbe hdom.1
    | cons _ _ => rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnotEmp]; decide))]
  exact ⟨rfl, hdom.2⟩

theorem bnb_optimality_when_completed (pool : Array OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hsorted : ∀ i j, i < j → j < pool.size → bnbCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hadd : ∀ i, i < pool.size → pool[i]!.selectionAmount + pool[i]!.waste ≥ 0)
    (hhigh : pool.size > 0 → pool[0]!.fee > pool[0]!.longTermFee → ∀ i, i < pool.size → pool[i]!.waste ≥ 0)
    (hcloneWt : ∀ i j, i < j → j < pool.size →
      pool[i]!.selectionAmount = pool[j]!.selectionAmount → pool[i]!.weight ≤ pool[j]!.weight)
    (hcomp : (selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset pool.size L)
    (hge : selectionTarget ≤ sumAmount pool L)
    (hle : sumAmount pool L ≤ selectionTarget + costOfChange)
    (hwtL : sumWeight pool L ≤ maxSelectionWeight)
    (hwMax : sumWaste pool L + (sumAmount pool L - selectionTarget) ≤ MAX_MONEY) :
    let res := selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries
    res.status = .ok ∧ res.totalWaste ≤ sumWaste pool L + (sumAmount pool L - selectionTarget) := by
  have hcm : sumCloneMaxWeight pool L = sumWeight pool L :=
    sumCloneMaxWeight_eq_sumWeight pool hcloneWt L (mem_lt_of_allLt hvalid.2.2)
  exact bnb_optimality_when_completed_cloneMax pool selectionTarget costOfChange maxSelectionWeight
    totalTries htries hsorted hpos hwt hadd hhigh hcomp L hvalid hge hle (hcm ▸ hwtL) hwMax

theorem bnb_unsorted_optimality_when_completed (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hpos : ∀ g ∈ utxoPool, g.selectionAmount > 0)
    (hwt : ∀ g ∈ utxoPool, g.weight ≥ 0)
    (hadd : ∀ g ∈ utxoPool, g.selectionAmount + g.waste ≥ 0)
    (hhigh : ∀ g1 ∈ utxoPool, g1.fee > g1.longTermFee → ∀ g2 ∈ utxoPool, g2.waste ≥ 0)
    (hcloneWt : ∀ g1 ∈ utxoPool, ∀ g2 ∈ utxoPool,
      g1.selectionAmount = g2.selectionAmount → g1.weight = g2.weight)
    (hcomp : (selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset (sortBy bnbCmp utxoPool).toArray.size L)
    (hge : selectionTarget ≤ sumAmount (sortBy bnbCmp utxoPool).toArray L)
    (hle : sumAmount (sortBy bnbCmp utxoPool).toArray L ≤ selectionTarget + costOfChange)
    (hwtL : sumWeight (sortBy bnbCmp utxoPool).toArray L ≤ maxSelectionWeight)
    (hwMax : sumWaste (sortBy bnbCmp utxoPool).toArray L + (sumAmount (sortBy bnbCmp utxoPool).toArray L - selectionTarget) ≤ MAX_MONEY) :
    let res := selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    res.status = .ok ∧ res.totalWaste ≤ sumWaste (sortBy bnbCmp utxoPool).toArray L + (sumAmount (sortBy bnbCmp utxoPool).toArray L - selectionTarget) := by
  let sp := sortBy bnbCmp utxoPool
  have hperm := sortBy_perm bnbCmp utxoPool
  have hmem : ∀ i, i < sp.toArray.size → sp.toArray[i]! ∈ utxoPool := by
    intro i hi
    have hi' : i < sp.length := by simpa using hi
    have heq : sp.toArray[i]! = sp[i] := by rw [getElem!_pos sp.toArray i hi]; simp
    rw [heq]
    exact hperm.mem_iff.mp (List.getElem_mem hi')
  exact bnb_optimality_when_completed sp.toArray selectionTarget costOfChange maxSelectionWeight totalTries htries
    (fun i j hij hj => pairwise_array_order (sortBy_bnb_sorted utxoPool) hij hj)
    (fun i hi => hpos _ (hmem i hi))
    (fun i hi => hwt _ (hmem i hi))
    (fun i hi => hadd _ (hmem i hi))
    (fun h0 hf i hi => hhigh _ (hmem 0 h0) hf _ (hmem i hi))
    (fun i j hij hj heq => Int.le_of_eq (hcloneWt _ (hmem i (Nat.lt_trans hij hj)) _ (hmem j hj) heq))
    hcomp L hvalid hge hle hwtL hwMax

private theorem cgStep_currTry_le (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (st : CGState) :
    (cgStep pool lookahead minTail totalTarget maxW totalTries st).currTry ≤ st.currTry + 1 := by
  unfold cgStep
  by_cases hd : st.isDone = true
  · simp [hd]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases htr : st.currTry + 1 ≥ totalTries
    · simp only [htr, ↓reduceIte]; exact Nat.le_refl _
    · simp only [htr, ↓reduceIte]
      by_cases hc : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hc, ↓reduceIte]
        cases shiftLoopCG pool st.currSelection st.currAmount st.currWeight <;> exact Nat.le_refl _
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true
        · simp only [hs, ↓reduceIte]
          cases shiftLoopCG pool (st.nextUtxo :: st.currSelection)
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
            (st.currWeight + pool[st.nextUtxo]!.weight) <;> exact Nat.le_refl _
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

private theorem cgLoop_currTry_le (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState) :
    (cgLoop pool lookahead minTail totalTarget maxW totalTries fuel st).currTry ≤ st.currTry + fuel := by
  induction fuel generalizing st with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    unfold cgLoop
    split
    · omega
    · have h1 := ih (cgStep pool lookahead minTail totalTarget maxW totalTries st)
      have h2 := cgStep_currTry_le pool lookahead minTail totalTarget maxW totalTries st
      omega

theorem cg_hard_iteration_bound (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    (coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).selectionsEvaluated ≤ totalTries := by
  unfold coinGrinder coinGrinderSorted
  dsimp only
  split
  · exact Nat.zero_le _
  · have h := cgLoop_currTry_le (sortBy cgCmp utxoPool).toArray
      (computeLookahead (sortBy cgCmp utxoPool).toArray).1
      (computeMinTailWeight (sortBy cgCmp utxoPool).toArray)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries
      totalTries (cgInitState maxSelectionWeight)
    simp only [cgInitState, Nat.zero_add] at h
    split <;> exact h

theorem cg_default_iteration_bound (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) :
    (coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight).selectionsEvaluated ≤ TOTAL_TRIES :=
  cg_hard_iteration_bound utxoPool selectionTarget changeTarget maxSelectionWeight TOTAL_TRIES

private structure CGSoundInv (pool : Array OutputGroup) (totalTarget maxW : Int) (st : CGState) : Prop where
  currDec : strictlyDec st.currSelection
  currAllLt : allLt pool.size st.currSelection
  currAmtEq : st.currAmount = sumAmount pool st.currSelection
  currWtEq : st.currWeight = sumWeight pool st.currSelection
  nextLt : st.isDone = false → st.nextUtxo < pool.size
  currLtNext : st.isDone = false → ∀ x ∈ st.currSelection, x < st.nextUtxo
  bestWtLeMax : st.bestSelectionWeight ≤ maxW
  bestEmpty : st.bestSelection = [] → st.bestSelectionWeight = maxW ∧ st.bestSelectionAmount = MAX_MONEY
  bestValid : st.bestSelection ≠ [] →
    strictlyDec st.bestSelection ∧
    allLt pool.size st.bestSelection ∧
    totalTarget ≤ sumAmount pool st.bestSelection ∧
    sumWeight pool st.bestSelection ≤ maxW ∧
    st.bestSelectionWeight = sumWeight pool st.bestSelection ∧
    st.bestSelectionAmount = sumAmount pool st.bestSelection

private theorem shiftLoopCG_sound (pool : Array OutputGroup) (sel : List Nat) (amt wt : Int)
    (hdec : strictlyDec sel) (hlt : allLt pool.size sel)
    (hamt : amt = sumAmount pool sel) (hwt : wt = sumWeight pool sel) :
    match shiftLoopCG pool sel amt wt with
    | none => True
    | some (sel', amt', wt', next') =>
      strictlyDec sel' ∧ allLt pool.size sel' ∧
      amt' = sumAmount pool sel' ∧ wt' = sumWeight pool sel' ∧
      next' < pool.size ∧ (∀ x ∈ sel', x < next') := by
  induction sel generalizing amt wt with
  | nil => simp [shiftLoopCG]
  | cons idx rest ih =>
    simp only [shiftLoopCG]
    have hrestDec : strictlyDec rest := by
      cases rest with
      | nil => trivial
      | cons b bs => exact hdec.2
    have hrestLt : allLt pool.size rest := hlt.2
    have hamt' : amt - pool[idx]!.selectionAmount = sumAmount pool rest := by
      simp only [sumAmount] at hamt; omega
    have hwt' : wt - pool[idx]!.weight = sumWeight pool rest := by
      simp only [sumWeight] at hwt; omega
    have hsc := skipClones_spec pool (idx + 1) (by omega)
    cases h : skipClones pool (idx + 1) with
    | none => exact ih _ _ hrestDec hrestLt hamt' hwt'
    | some m =>
      rw [h] at hsc
      refine ⟨hrestDec, hrestLt, hamt', hwt', hsc.2.1, ?_⟩
      intro x hx
      have hxlt : x < idx := strictlyDec_mem_lt hdec x hx
      omega

private theorem cgEval_sound (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (st : CGState)
    (hinv : CGSoundInv pool totalTarget maxW st) (hnd : st.isDone = false) :
    let ev := cgEval pool lookahead minTail totalTarget maxW st
    ev.2.2.2.2.1 ≤ maxW ∧
    (ev.2.2.2.1 = [] → ev.2.2.2.2.1 = maxW ∧ ev.2.2.2.2.2 = MAX_MONEY) ∧
    (ev.2.2.2.1 ≠ [] →
      strictlyDec ev.2.2.2.1 ∧
      allLt pool.size ev.2.2.2.1 ∧
      totalTarget ≤ sumAmount pool ev.2.2.2.1 ∧
      sumWeight pool ev.2.2.2.1 ≤ maxW ∧
      ev.2.2.2.2.1 = sumWeight pool ev.2.2.2.1 ∧
      ev.2.2.2.2.2 = sumAmount pool ev.2.2.2.1) := by
  have hidxLt : st.nextUtxo < pool.size := hinv.nextLt hnd
  have hltNext : ∀ x ∈ st.currSelection, x < st.nextUtxo := hinv.currLtNext hnd
  have hcurrDec1 : strictlyDec (st.nextUtxo :: st.currSelection) := by
    cases hs : st.currSelection with
    | nil => trivial
    | cons b bs => exact ⟨hltNext b (by simp [hs]), by rw [← hs]; exact hinv.currDec⟩
  have hcurrLt1 : allLt pool.size (st.nextUtxo :: st.currSelection) := ⟨hidxLt, hinv.currAllLt⟩
  have hamt1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount = sumAmount pool (st.nextUtxo :: st.currSelection) := by
    simp only [sumAmount, hinv.currAmtEq, Int.add_comm]
  have hwt1 : st.currWeight + pool[st.nextUtxo]!.weight = sumWeight pool (st.nextUtxo :: st.currSelection) := by
    simp only [sumWeight, hinv.currWtEq, Int.add_comm]
  dsimp only
  unfold cgEval
  by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < totalTarget
  · simp only [h1, ↓reduceIte]; exact ⟨hinv.bestWtLeMax, hinv.bestEmpty, hinv.bestValid⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > st.bestSelectionWeight
    · simp only [h2, ↓reduceIte]
      split <;> exact ⟨hinv.bestWtLeMax, hinv.bestEmpty, hinv.bestValid⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ totalTarget
      · simp only [h3, ↓reduceIte]
        by_cases h4 : (decide (st.currWeight + pool[st.nextUtxo]!.weight < st.bestSelectionWeight) ||
            (st.currWeight + pool[st.nextUtxo]!.weight == st.bestSelectionWeight &&
             decide (st.currAmount + pool[st.nextUtxo]!.selectionAmount < st.bestSelectionAmount))) = true
        · simp only [h4, ↓reduceIte]
          have hwtLe : st.currWeight + pool[st.nextUtxo]!.weight ≤ maxW := by
            have := hinv.bestWtLeMax; omega
          refine ⟨hwtLe, fun h => (by cases h), fun _ => ?_⟩
          refine ⟨hcurrDec1, hcurrLt1, ?_, ?_, ?_, ?_⟩
          · rw [← hamt1]; exact h3
          · rw [← hwt1]; exact hwtLe
          · rw [← hwt1]
          · rw [← hamt1]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hinv.bestWtLeMax, hinv.bestEmpty, hinv.bestValid⟩
      · simp only [h3, ↓reduceIte]
        split
        · split <;> exact ⟨hinv.bestWtLeMax, hinv.bestEmpty, hinv.bestValid⟩
        · exact ⟨hinv.bestWtLeMax, hinv.bestEmpty, hinv.bestValid⟩

private theorem cgStep_sound (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (st : CGState)
    (hinv : CGSoundInv pool totalTarget maxW st) :
    CGSoundInv pool totalTarget maxW (cgStep pool lookahead minTail totalTarget maxW totalTries st) := by
  unfold cgStep
  by_cases hd : st.isDone = true
  · simp [hd, hinv]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
    have hidxLt : st.nextUtxo < pool.size := hinv.nextLt hnd
    have hltNext : ∀ x ∈ st.currSelection, x < st.nextUtxo := hinv.currLtNext hnd
    have hcurrDec1 : strictlyDec (st.nextUtxo :: st.currSelection) := by
      cases hs : st.currSelection with
      | nil => trivial
      | cons b bs => exact ⟨hltNext b (by simp [hs]), by rw [← hs]; exact hinv.currDec⟩
    have hcurrLt1 : allLt pool.size (st.nextUtxo :: st.currSelection) := ⟨hidxLt, hinv.currAllLt⟩
    have hamt1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount = sumAmount pool (st.nextUtxo :: st.currSelection) := by
      simp only [sumAmount, hinv.currAmtEq, Int.add_comm]
    have hwt1 : st.currWeight + pool[st.nextUtxo]!.weight = sumWeight pool (st.nextUtxo :: st.currSelection) := by
      simp only [sumWeight, hinv.currWtEq, Int.add_comm]
    have hev := cgEval_sound pool lookahead minTail totalTarget maxW st hinv hnd
    by_cases htr : st.currTry + 1 ≥ totalTries
    · simp only [htr, ↓reduceIte]
      exact {
        currDec := hcurrDec1, currAllLt := hcurrLt1, currAmtEq := hamt1, currWtEq := hwt1,
        nextLt := fun h => (by cases h), currLtNext := fun h => (by cases h),
        bestWtLeMax := hev.1, bestEmpty := hev.2.1, bestValid := hev.2.2 }
    · simp only [htr, ↓reduceIte]
      by_cases hcut : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hcut, ↓reduceIte]
        have hsh := shiftLoopCG_sound pool st.currSelection st.currAmount st.currWeight
          hinv.currDec hinv.currAllLt hinv.currAmtEq hinv.currWtEq
        cases hm : shiftLoopCG pool st.currSelection st.currAmount st.currWeight with
        | none =>
          exact {
            currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
            nextLt := fun h => (by cases h), currLtNext := fun h => (by cases h),
            bestWtLeMax := hev.1, bestEmpty := hev.2.1, bestValid := hev.2.2 }
        | some res =>
          rcases res with ⟨sel', amt', wt', next'⟩
          rw [hm] at hsh
          exact {
            currDec := hsh.1, currAllLt := hsh.2.1, currAmtEq := hsh.2.2.1, currWtEq := hsh.2.2.2.1,
            nextLt := fun _ => hsh.2.2.2.2.1, currLtNext := fun _ => hsh.2.2.2.2.2,
            bestWtLeMax := hev.1, bestEmpty := hev.2.1, bestValid := hev.2.2 }
      · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
        have hnextLtPool : st.nextUtxo + 1 < pool.size := by
          have hne : (st.nextUtxo + 1 == pool.size) = false := by
            cases hbeq : (st.nextUtxo + 1 == pool.size)
            · rfl
            · exfalso; apply hcut; simp [hbeq]
          have : st.nextUtxo + 1 ≠ pool.size := fun heq => by simp [heq] at hne
          omega
        by_cases hsh0 : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true
        · simp only [hsh0, ↓reduceIte]
          have hsh := shiftLoopCG_sound pool (st.nextUtxo :: st.currSelection)
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
            (st.currWeight + pool[st.nextUtxo]!.weight)
            hcurrDec1 hcurrLt1 hamt1 hwt1
          cases hm : shiftLoopCG pool (st.nextUtxo :: st.currSelection)
              (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
              (st.currWeight + pool[st.nextUtxo]!.weight) with
          | none =>
            exact {
              currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
              nextLt := fun h => (by cases h), currLtNext := fun h => (by cases h),
              bestWtLeMax := hev.1, bestEmpty := hev.2.1, bestValid := hev.2.2 }
          | some res =>
            rcases res with ⟨sel', amt', wt', next'⟩
            rw [hm] at hsh
            exact {
              currDec := hsh.1, currAllLt := hsh.2.1, currAmtEq := hsh.2.2.1, currWtEq := hsh.2.2.2.1,
              nextLt := fun _ => hsh.2.2.2.2.1, currLtNext := fun _ => hsh.2.2.2.2.2,
              bestWtLeMax := hev.1, bestEmpty := hev.2.1, bestValid := hev.2.2 }
        · simp only [hsh0, Bool.false_eq_true, ↓reduceIte]
          exact {
            currDec := hcurrDec1, currAllLt := hcurrLt1, currAmtEq := hamt1, currWtEq := hwt1,
            nextLt := fun _ => hnextLtPool,
            currLtNext := fun _ x hx => by
              rcases List.mem_cons.mp hx with rfl | hxm
              · exact Nat.lt_succ_self _
              · exact Nat.lt_trans (hltNext x hxm) (Nat.lt_succ_self _),
            bestWtLeMax := hev.1, bestEmpty := hev.2.1, bestValid := hev.2.2 }

private theorem cgLoop_sound (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState)
    (hinv : CGSoundInv pool totalTarget maxW st) :
    CGSoundInv pool totalTarget maxW (cgLoop pool lookahead minTail totalTarget maxW totalTries fuel st) := by
  induction fuel generalizing st with
  | zero => exact hinv
  | succ f ih =>
    unfold cgLoop
    split
    · exact hinv
    · exact ih _ (cgStep_sound pool lookahead minTail totalTarget maxW totalTries st hinv)

theorem cg_feasibility_and_weight_sound (pool : Array OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hok : (coinGrinderSorted pool selectionTarget changeTarget maxSelectionWeight totalTries).status = .ok) :
    let res := coinGrinderSorted pool selectionTarget changeTarget maxSelectionWeight totalTries
    selectionTarget + changeTarget ≤ res.selectedAmount ∧
    res.selectedWeight ≤ maxSelectionWeight ∧
    isValidSubset pool.size res.selectedIndices := by
  unfold coinGrinderSorted at hok ⊢
  dsimp only at hok ⊢
  by_cases hfail : ((computeLookahead pool).2 < selectionTarget + changeTarget || pool.size == 0) = true
  · simp [hfail] at hok
  · simp only [hfail, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    have hpsize : 0 < pool.size := by
      by_cases h0 : pool.size = 0
      · exfalso; apply hfail; simp [h0]
      · omega
    have hinit : CGSoundInv pool (selectionTarget + changeTarget) maxSelectionWeight (cgInitState maxSelectionWeight) := {
      currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
      nextLt := fun _ => hpsize, currLtNext := fun _ _ hx => (by cases hx),
      bestWtLeMax := Int.le_refl _, bestEmpty := fun _ => ⟨rfl, rfl⟩,
      bestValid := fun h => absurd rfl h }
    have hfin := cgLoop_sound pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight) hinit
    by_cases hemp : (cgLoop pool (computeLookahead pool).1 (computeMinTailWeight pool)
        (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries
        (cgInitState maxSelectionWeight)).bestSelection.isEmpty = true
    · simp [hemp] at hok
      split at hok <;> cases hok
    · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
      have hne' : (cgLoop pool (computeLookahead pool).1 (computeMinTailWeight pool)
          (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries
          (cgInitState maxSelectionWeight)).bestSelection ≠ [] := by
        intro hc; simp [hc] at hemp
      obtain ⟨hdec, hlt, hge, hwt, _, _⟩ := hfin.bestValid hne'
      rw [sumAmount_reverse, sumWeight_reverse]
      refine ⟨hge, hwt, ?_, strictlyInc_reverse_of_strictlyDec hdec, allLt_reverse hlt⟩
      intro hrev
      exact hne' (List.reverse_eq_nil_iff.mp hrev)

theorem cg_feasibility_and_weight_sound_unsorted (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hok : (coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).status = .ok) :
    let res := coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    selectionTarget + changeTarget ≤ res.selectedAmount ∧
    res.selectedWeight ≤ maxSelectionWeight := by
  have h := cg_feasibility_and_weight_sound (sortBy cgCmp utxoPool).toArray
    selectionTarget changeTarget maxSelectionWeight totalTries hok
  exact ⟨h.1, h.2.1⟩

private def cgFeasible (pool : Array OutputGroup) (totalTarget maxW : Int) (L : List Nat) : Prop :=
  isValidSubset pool.size L ∧
  totalTarget ≤ sumAmount pool L ∧
  sumWeight pool L ≤ maxW ∧
  sumAmount pool L < MAX_MONEY

private def cgDominated (pool : Array OutputGroup) (bestSel : List Nat) (bestWt bestAmt : Int) (L : List Nat) : Prop :=
  bestSel ≠ [] ∧ (bestWt < sumWeight pool L ∨ (bestWt = sumWeight pool L ∧ bestAmt ≤ sumAmount pool L))

private def cgOptInv (pool : Array OutputGroup) (totalTarget maxW : Int) (st : CGState) : Prop :=
  (st.isDone = false →
    ∀ L, cgFeasible pool totalTarget maxW L →
      listLexLt L (st.currSelection.reverse ++ [st.nextUtxo]) →
      cgDominated pool st.bestSelection st.bestSelectionWeight st.bestSelectionAmount L) ∧
  (st.isDone = true → st.algoCompleted = true →
    ∀ L, cgFeasible pool totalTarget maxW L →
      cgDominated pool st.bestSelection st.bestSelectionWeight st.bestSelectionAmount L)

private theorem shiftLoopCG_opt (pool : Array OutputGroup) (totalTarget maxW : Int)
    (hsorted : ∀ i j, i < j → j < pool.size → cgCmp pool[j]! pool[i]! = false)
    (bestSel : List Nat) (bestWt bestAmt : Int)
    (sel : List Nat) (amt wt : Int)
    (hdec : strictlyDec sel) (hlt : allLt pool.size sel)
    (hcov : ∀ L, cgFeasible pool totalTarget maxW L →
      (listLexLt L sel.reverse ∨ L = sel.reverse ∨ ∃ j tail, L = sel.reverse ++ j :: tail) →
      cgDominated pool bestSel bestWt bestAmt L) :
    match shiftLoopCG pool sel amt wt with
    | none =>
      ∀ L, cgFeasible pool totalTarget maxW L → cgDominated pool bestSel bestWt bestAmt L
    | some (sel', _, _, next') =>
      ∀ L, cgFeasible pool totalTarget maxW L →
        listLexLt L (sel'.reverse ++ [next']) → cgDominated pool bestSel bestWt bestAmt L := by
  induction sel generalizing amt wt with
  | nil =>
    simp only [shiftLoopCG]
    intro L hfeas
    apply hcov L hfeas
    cases hL : L with
    | nil => exact absurd hL hfeas.1.1
    | cons j tail => exact Or.inr (Or.inr ⟨j, tail, by simp⟩)
  | cons idx rest ih =>
    simp only [shiftLoopCG]
    have hrestDec : strictlyDec rest := by
      cases rest with
      | nil => trivial
      | cons b bs => exact hdec.2
    have hrestLt : allLt pool.size rest := hlt.2
    have hsc := skipClones_spec pool (idx + 1) (by omega)
    have hidxDom : ∀ j tail, idx < j → j < pool.size →
        pool[j]!.selectionAmount = pool[idx]!.selectionAmount →
        cgFeasible pool totalTarget maxW (rest.reverse ++ j :: tail) →
        cgDominated pool bestSel bestWt bestAmt (rest.reverse ++ j :: tail) := by
      intro j tail hij hj heq hfeas
      have hord := cg_sorted_order hsorted hij hj
      have hwtLe : pool[idx]!.weight ≤ pool[j]!.weight := by
        rcases hord with hgt | ⟨_, hwl⟩
        · omega
        · exact hwl
      let L' := rest.reverse ++ idx :: tail
      have hfeas' : cgFeasible pool totalTarget maxW L' := by
        have hincL : strictlyInc (rest.reverse ++ j :: tail) := hfeas.1.2.1
        have hltL : allLt pool.size (rest.reverse ++ j :: tail) := hfeas.1.2.2
        have hincRest : strictlyInc rest.reverse := strictlyInc_reverse_of_strictlyDec hrestDec
        have hincTail : strictlyInc tail := strictlyInc_tail (strictlyInc_of_append_right hincL)
        have htailGtJ : ∀ y ∈ tail, j < y := strictlyInc_mem_gt (strictlyInc_of_append_right hincL)
        have hincIdxTail : strictlyInc (idx :: tail) := by
          cases tail with
          | nil => trivial
          | cons y ys => exact ⟨Nat.lt_trans hij (htailGtJ y (by simp)), hincTail⟩
        have hincL' : strictlyInc L' :=
          strictlyInc_append_two hincRest hincIdxTail (fun x hx y hy => by
            have hxlt : x < idx := strictlyDec_mem_lt hdec x (List.mem_reverse.mp hx)
            rcases List.mem_cons.mp hy with rfl | hyt
            · exact hxlt
            · exact Nat.lt_trans hxlt (Nat.lt_trans hij (htailGtJ y hyt)))
        have hltL' : allLt pool.size L' := by
          apply allLt_of_mem
          intro x hx
          rcases List.mem_append.mp hx with hxr | hxrt
          · exact mem_lt_of_allLt (allLt_reverse hrestLt) x hxr
          · rcases List.mem_cons.mp hxrt with rfl | hxt
            · exact hlt.1
            · exact mem_lt_of_allLt hltL x (List.mem_append_right _ (List.mem_cons_of_mem j hxt))
        have hamtEq : sumAmount pool L' = sumAmount pool (rest.reverse ++ j :: tail) := by
          simp only [L', sumAmount_append, sumAmount, heq]
        have hwtL' : sumWeight pool L' ≤ sumWeight pool (rest.reverse ++ j :: tail) := by
          simp only [L', sumWeight_append, sumWeight]; omega
        refine ⟨⟨by simp [L'], hincL', hltL'⟩, ?_, ?_, ?_⟩
        · rw [hamtEq]; exact hfeas.2.1
        · exact Int.le_trans hwtL' hfeas.2.2.1
        · rw [hamtEq]; exact hfeas.2.2.2
      have hdom' : cgDominated pool bestSel bestWt bestAmt L' := by
        apply hcov L' hfeas'
        cases tail with
        | nil => exact Or.inr (Or.inl (by simp [L']))
        | cons t ts => exact Or.inr (Or.inr ⟨t, ts, by simp [L']⟩)
      refine ⟨hdom'.1, ?_⟩
      have hamtEq : sumAmount pool L' = sumAmount pool (rest.reverse ++ j :: tail) := by
        simp only [L', sumAmount_append, sumAmount, heq]
      have hwtL' : sumWeight pool L' ≤ sumWeight pool (rest.reverse ++ j :: tail) := by
        simp only [L', sumWeight_append, sumWeight]; omega
      rcases hdom'.2 with hltW | ⟨heqW, hleA⟩
      · exact Or.inl (by omega)
      · by_cases hwtEq : sumWeight pool L' = sumWeight pool (rest.reverse ++ j :: tail)
        · exact Or.inr ⟨by omega, by rw [← hamtEq]; exact hleA⟩
        · exact Or.inl (by omega)
    cases h : skipClones pool (idx + 1) with
    | none =>
      rw [h] at hsc
      apply ih _ _ hrestDec hrestLt
      intro L hfeas hcase
      rcases hcase with hlt1 | heq1 | ⟨j, tail, rfl⟩
      · apply hcov L hfeas
        exact Or.inl (listLexLt_trans hlt1 (by simpa using listLexLt_prefix_cons rest.reverse idx []))
      · apply hcov L hfeas
        exact Or.inl (by simpa [heq1] using listLexLt_prefix_cons rest.reverse idx [])
      · by_cases hji : j < idx
        · apply hcov _ hfeas
          left
          rw [List.reverse_cons, listLexLt_append_cancel]
          exact Or.inl hji
        · by_cases hje : j = idx
          · subst hje
            apply hcov _ hfeas
            cases tail with
            | nil => exact Or.inr (Or.inl (by simp))
            | cons t ts => exact Or.inr (Or.inr ⟨t, ts, by simp⟩)
          · have hij : idx < j := by omega
            have hjlt : j < pool.size :=
              mem_lt_of_allLt hfeas.1.2.2 j (List.mem_append_right _ (by simp))
            have heq := hsc j (by omega) hjlt
            simpa [Nat.add_sub_cancel] using hidxDom j tail hij hjlt (by simpa [Nat.add_sub_cancel] using heq) hfeas
    | some m =>
      rw [h] at hsc
      intro L hfeas hlex
      rcases listLexLt_between_shift (idx := idx) hlex with hlt1 | ⟨j, tail, rfl, hge, hjm⟩
      · apply hcov L hfeas
        left
        simpa [List.reverse_cons] using hlt1
      · by_cases hje : j = idx
        · subst hje
          apply hcov _ hfeas
          cases tail with
          | nil => exact Or.inr (Or.inl (by simp))
          | cons t ts => exact Or.inr (Or.inr ⟨t, ts, by simp⟩)
        · have hij : idx < j := by omega
          have hjlt : j < pool.size :=
            mem_lt_of_allLt hfeas.1.2.2 j (List.mem_append_right _ (by simp))
          have heq := hsc.2.2 j (by omega) hjm
          exact hidxDom j tail hij hjlt (by simpa [Nat.add_sub_cancel] using heq) hfeas

private theorem cgEval_mono (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (st : CGState) (hne : st.bestSelection ≠ []) :
    let ev := cgEval pool lookahead minTail totalTarget maxW st
    ev.2.2.2.1 ≠ [] ∧
    (ev.2.2.2.2.1 < st.bestSelectionWeight ∨
      (ev.2.2.2.2.1 = st.bestSelectionWeight ∧ ev.2.2.2.2.2 ≤ st.bestSelectionAmount)) := by
  dsimp only
  unfold cgEval
  by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < totalTarget
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; exact ⟨hne, Or.inr ⟨rfl, Int.le_refl _⟩⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > st.bestSelectionWeight
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      split <;> exact ⟨hne, Or.inr ⟨rfl, Int.le_refl _⟩⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ totalTarget
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]
        by_cases h4 : (decide (st.currWeight + pool[st.nextUtxo]!.weight < st.bestSelectionWeight) ||
            (st.currWeight + pool[st.nextUtxo]!.weight == st.bestSelectionWeight &&
             decide (st.currAmount + pool[st.nextUtxo]!.selectionAmount < st.bestSelectionAmount))) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4)]
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          rcases Bool.or_eq_true_iff.mp h4 with h4a | h4b
          · exact Or.inl (decide_eq_true_eq.mp h4a)
          · have ⟨h4b1, h4b2⟩ := (Bool.and_eq_true _ _).mp h4b
            exact Or.inr ⟨eq_of_beq h4b1, Int.le_of_lt (decide_eq_true_eq.mp h4b2)⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4)]
          exact ⟨hne, Or.inr ⟨rfl, Int.le_refl _⟩⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
        split
        · split <;> exact ⟨hne, Or.inr ⟨rfl, Int.le_refl _⟩⟩
        · exact ⟨hne, Or.inr ⟨rfl, Int.le_refl _⟩⟩

private theorem cgStep_opt (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (st : CGState)
    (hlook : ∀ j, j < pool.size → lookahead[j]! = suffixSumFrom pool (j + 1))
    (hmin : ∀ j, j < pool.size → minTail[j]! = suffixMinWeightFrom pool (j + 1))
    (hsorted : ∀ i j, i < j → j < pool.size → cgCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hsnd : CGSoundInv pool totalTarget maxW st)
    (hopt : cgOptInv pool totalTarget maxW st) :
    cgOptInv pool totalTarget maxW (cgStep pool lookahead minTail totalTarget maxW totalTries st) := by
  unfold cgStep
  by_cases hd : st.isDone = true
  · simp [hd, hopt]
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
    have hidxLt : st.nextUtxo < pool.size := hsnd.nextLt hnd
    have hltNext : ∀ x ∈ st.currSelection, x < st.nextUtxo := hsnd.currLtNext hnd
    have hcurrDec1 : strictlyDec (st.nextUtxo :: st.currSelection) := by
      cases hs : st.currSelection with
      | nil => trivial
      | cons b bs => exact ⟨hltNext b (by simp [hs]), by rw [← hs]; exact hsnd.currDec⟩
    have hcurrLt1 : allLt pool.size (st.nextUtxo :: st.currSelection) := ⟨hidxLt, hsnd.currAllLt⟩
    let pfx := st.currSelection.reverse
    let idx := st.nextUtxo
    let sel1 := idx :: st.currSelection
    let currAmount := st.currAmount + pool[idx]!.selectionAmount
    let currWeight := st.currWeight + pool[idx]!.weight
    have hamt1 : currAmount = sumAmount pool (pfx ++ [idx]) := by
      simp only [currAmount, pfx, sumAmount_append, sumAmount, sumAmount_reverse, hsnd.currAmtEq]; omega
    have hwt1 : currWeight = sumWeight pool (pfx ++ [idx]) := by
      simp only [currWeight, pfx, sumWeight_append, sumWeight, sumWeight_reverse, hsnd.currWtEq]; omega
    have hprev : ∀ L, cgFeasible pool totalTarget maxW L →
        listLexLt L (pfx ++ [idx]) →
        cgDominated pool st.bestSelection st.bestSelectionWeight st.bestSelectionAmount L :=
      hopt.1 hnd
    have hmonoBest : ∀ L, cgDominated pool st.bestSelection st.bestSelectionWeight st.bestSelectionAmount L →
        cgDominated pool
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2 L := by
      intro L hdom
      have ⟨h1, h2⟩ := cgEval_mono pool lookahead minTail totalTarget maxW st hdom.1
      refine ⟨h1, ?_⟩
      rcases h2 with hltW | ⟨heqW, hleA⟩
      · rcases hdom.2 with hlt2 | ⟨heq2, _⟩
        · exact Or.inl (Int.lt_trans hltW hlt2)
        · exact Or.inl (by omega)
      · rcases hdom.2 with hlt2 | ⟨heq2, hle2⟩
        · exact Or.inl (by omega)
        · exact Or.inr ⟨by omega, Int.le_trans hleA hle2⟩
    have hselfDom : cgFeasible pool totalTarget maxW (pfx ++ [idx]) →
        cgDominated pool
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2 (pfx ++ [idx]) := by
      intro hfeas
      unfold cgEval
      dsimp only
      have hlook0 : 0 ≤ suffixSumFrom pool (idx + 1) := suffixSumFrom_nonneg pool hpos (idx + 1)
      have hnot1 : ¬ st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < totalTarget := by
        change ¬ currAmount + lookahead[idx]! < totalTarget
        rw [hlook idx hidxLt, hamt1]; have := hfeas.2.1; omega
      simp only [hnot1, ↓reduceIte]
      by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > st.bestSelectionWeight
      · simp only [h2, ↓reduceIte]
        have hne : st.bestSelection ≠ [] := by
          intro hemp
          have ⟨hw, _⟩ := hsnd.bestEmpty hemp
          have := hfeas.2.2.1
          change currWeight > st.bestSelectionWeight at h2
          omega
        split <;> exact ⟨hne, Or.inl (by change st.bestSelectionWeight < sumWeight pool (pfx ++ [idx]); rw [← hwt1]; exact h2)⟩
      · simp only [h2, ↓reduceIte]
        have hge : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ totalTarget := by
          change currAmount ≥ totalTarget; rw [hamt1]; exact hfeas.2.1
        simp only [hge, ↓reduceIte]
        by_cases h4 : (decide (st.currWeight + pool[st.nextUtxo]!.weight < st.bestSelectionWeight) ||
            (st.currWeight + pool[st.nextUtxo]!.weight == st.bestSelectionWeight &&
             decide (st.currAmount + pool[st.nextUtxo]!.selectionAmount < st.bestSelectionAmount))) = true
        · simp only [h4, ↓reduceIte]
          exact ⟨List.cons_ne_nil _ _, Or.inr ⟨hwt1, Int.le_of_eq hamt1⟩⟩
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]
          have hne : st.bestSelection ≠ [] := by
            intro hemp
            have ⟨hw, ha⟩ := hsnd.bestEmpty hemp
            have hf1 := hfeas.2.2.1
            have hf2 := hfeas.2.2.2
            apply h4
            by_cases hltW : currWeight < maxW
            · have hltW' : st.currWeight + pool[st.nextUtxo]!.weight < maxW := hltW
              simp [hw, hltW']
            · have heqW : st.currWeight + pool[st.nextUtxo]!.weight = maxW := by
                change currWeight = maxW; omega
              have hltM : st.currAmount + pool[st.nextUtxo]!.selectionAmount < MAX_MONEY := by
                change currAmount < MAX_MONEY; omega
              simp [hw, ha, heqW, hltM]
          refine ⟨hne, ?_⟩
          have hnotLt : ¬ currWeight < st.bestSelectionWeight := fun hc => by
            apply h4
            have hc' : st.currWeight + pool[st.nextUtxo]!.weight < st.bestSelectionWeight := hc
            simp [hc']
          have heqW : st.bestSelectionWeight = currWeight :=
            Int.le_antisymm (Int.not_lt.mp hnotLt) (Int.not_lt.mp h2)
          have hleA : st.bestSelectionAmount ≤ currAmount := by
            apply Classical.byContradiction
            intro hgtA
            apply h4
            have heqW' : st.currWeight + pool[st.nextUtxo]!.weight = st.bestSelectionWeight := heqW.symm
            have hltA' : st.currAmount + pool[st.nextUtxo]!.selectionAmount < st.bestSelectionAmount := by
              change currAmount < st.bestSelectionAmount; omega
            simp [heqW', hltA']
          exact Or.inr ⟨by rw [← hwt1]; exact heqW, by rw [← hamt1]; exact hleA⟩
    have htailBound : ∀ t ts,
        currAmount < totalTarget →
        st.bestSelection ≠ [] →
        currWeight + minTail[idx]! * Int.tdiv (totalTarget - currAmount + pool[idx]!.selectionAmount - 1) pool[idx]!.selectionAmount > st.bestSelectionWeight →
        cgFeasible pool totalTarget maxW ((pfx ++ [idx]) ++ t :: ts) →
        st.bestSelectionWeight < sumWeight pool ((pfx ++ [idx]) ++ t :: ts) := by
      intro t ts hltT _ hbound hfeas
      have hincL := hfeas.1.2.1
      have hltL := hfeas.1.2.2
      have htailAll : allLt pool.size (t :: ts) :=
        allLt_of_mem (fun x hx => mem_lt_of_allLt hltL x (List.mem_append_right _ hx))
      have htailGt : ∀ y ∈ t :: ts, idx + 1 ≤ y := fun y hy => by
        have := strictlyInc_append_lt hincL idx (by simp) y hy; omega
      have htailAmtLe : ∀ y ∈ t :: ts, pool[y]!.selectionAmount ≤ pool[idx]!.selectionAmount := fun y hy => by
        have hij : idx < y := by have := htailGt y hy; omega
        have hylt : y < pool.size := mem_lt_of_allLt htailAll y hy
        rcases cg_sorted_order hsorted hij hylt with hgt | ⟨heq, _⟩ <;> omega
      have hsumAmtTail : sumAmount pool (t :: ts) ≤ ((t :: ts).length : Int) * pool[idx]!.selectionAmount :=
        sumAmount_le_len_mul_bound pool pool[idx]!.selectionAmount (t :: ts) htailAmtLe
      have htotAmt : sumAmount pool ((pfx ++ [idx]) ++ t :: ts) = currAmount + sumAmount pool (t :: ts) := by
        rw [sumAmount_append, hamt1]
      have hdef : ((t :: ts).length : Int) * pool[idx]!.selectionAmount ≥ totalTarget - currAmount := by
        have := hfeas.2.1; omega
      have hceil := ceil_div_le_of_mul_ge (by omega) (hpos idx hidxLt) hdef
      have hminNn : 0 ≤ suffixMinWeightFrom pool (idx + 1) := suffixMinWeightFrom_nonneg pool hwt (idx + 1)
      have hmulLe : suffixMinWeightFrom pool (idx + 1) * Int.tdiv (totalTarget - currAmount + pool[idx]!.selectionAmount - 1) pool[idx]!.selectionAmount ≤
          ((t :: ts).length : Int) * suffixMinWeightFrom pool (idx + 1) := by
        rw [Int.mul_comm ((t :: ts).length : Int)]
        exact Int.mul_le_mul_of_nonneg_left hceil hminNn
      have hwtTail := sumWeight_ge_len_mul_minTail pool (idx + 1) (t :: ts) htailAll htailGt
      have htotWt : sumWeight pool ((pfx ++ [idx]) ++ t :: ts) = currWeight + sumWeight pool (t :: ts) := by
        rw [sumWeight_append, hwt1]
      rw [hmin idx hidxLt] at hbound
      omega
    have hshiftDom : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true →
        ∀ t ts, cgFeasible pool totalTarget maxW ((pfx ++ [idx]) ++ t :: ts) →
        cgDominated pool
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2 ((pfx ++ [idx]) ++ t :: ts) := by
      intro hsh t ts hfeas
      unfold cgEval at hsh ⊢
      dsimp only at hsh ⊢
      have htall : allLt pool.size (t :: ts) :=
        allLt_of_mem (fun x hx => mem_lt_of_allLt hfeas.1.2.2 x (List.mem_append_right _ hx))
      by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < totalTarget
      · simp [h1] at hsh
      · simp only [h1, ↓reduceIte] at hsh ⊢
        by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > st.bestSelectionWeight
        · simp only [h2, ↓reduceIte] at hsh ⊢
          have hwtTail := sumWeight_nonneg_tail pool hwt (t :: ts) htall
          have hwtTot : sumWeight pool ((pfx ++ [idx]) ++ t :: ts) = currWeight + sumWeight pool (t :: ts) := by
            rw [sumWeight_append, hwt1]
          have hne : st.bestSelection ≠ [] := by
            intro hemp
            have ⟨hw, _⟩ := hsnd.bestEmpty hemp
            have := hfeas.2.2.1
            change currWeight > st.bestSelectionWeight at h2
            omega
          have h2' : currWeight > st.bestSelectionWeight := h2
          split <;> exact ⟨hne, Or.inl (by rw [hwtTot]; dsimp only [currWeight, idx] at h2' ⊢; omega)⟩
        · simp only [h2, ↓reduceIte] at hsh ⊢
          by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ totalTarget
          · simp only [h3, ↓reduceIte] at hsh ⊢
            have hwtTail := sumWeight_nonneg_tail pool hwt (t :: ts) htall
            have hamtTail := sumAmount_pos_tail pool hpos (t :: ts) htall
            have hwtTot : sumWeight pool ((pfx ++ [idx]) ++ t :: ts) = currWeight + sumWeight pool (t :: ts) := by
              rw [sumWeight_append, hwt1]
            have hamtTot : sumAmount pool ((pfx ++ [idx]) ++ t :: ts) = currAmount + sumAmount pool (t :: ts) := by
              rw [sumAmount_append, hamt1]
            by_cases h4 : (decide (st.currWeight + pool[st.nextUtxo]!.weight < st.bestSelectionWeight) ||
                (st.currWeight + pool[st.nextUtxo]!.weight == st.bestSelectionWeight &&
                 decide (st.currAmount + pool[st.nextUtxo]!.selectionAmount < st.bestSelectionAmount))) = true
            · simp only [h4, ↓reduceIte]
              refine ⟨List.cons_ne_nil _ _, ?_⟩
              by_cases hw0 : sumWeight pool (t :: ts) = 0
              · exact Or.inr ⟨by change currWeight = _; omega, by change currAmount ≤ _; omega⟩
              · exact Or.inl (by change currWeight < _; omega)
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              have hne : st.bestSelection ≠ [] := by
                intro hemp
                have ⟨hw, ha⟩ := hsnd.bestEmpty hemp
                have hf1 := hfeas.2.2.1
                have hf2 := hfeas.2.2.2
                apply h4
                by_cases hltW : currWeight < maxW
                · have hltW' : st.currWeight + pool[st.nextUtxo]!.weight < maxW := hltW
                  simp [hw, hltW']
                · have heqW : st.currWeight + pool[st.nextUtxo]!.weight = maxW := by
                    change currWeight = maxW; omega
                  have hltM : st.currAmount + pool[st.nextUtxo]!.selectionAmount < MAX_MONEY := by
                    change currAmount < MAX_MONEY; omega
                  simp [hw, ha, heqW, hltM]
              refine ⟨hne, ?_⟩
              have hnotLt : ¬ currWeight < st.bestSelectionWeight := fun hc => by
                apply h4
                have hc' : st.currWeight + pool[st.nextUtxo]!.weight < st.bestSelectionWeight := hc
                simp [hc']
              have heqW : st.bestSelectionWeight = currWeight :=
                Int.le_antisymm (Int.not_lt.mp hnotLt) (Int.not_lt.mp h2)
              have hleA : st.bestSelectionAmount ≤ currAmount := by
                apply Classical.byContradiction
                intro hgtA
                apply h4
                have heqW' : st.currWeight + pool[st.nextUtxo]!.weight = st.bestSelectionWeight := heqW.symm
                have hltA' : st.currAmount + pool[st.nextUtxo]!.selectionAmount < st.bestSelectionAmount := by
                  change currAmount < st.bestSelectionAmount; omega
                simp [heqW', hltA']
              by_cases hw0 : sumWeight pool (t :: ts) = 0
              · exact Or.inr ⟨by rw [hwtTot, hw0, Int.add_zero]; exact heqW, by rw [hamtTot]; omega⟩
              · exact Or.inl (by rw [hwtTot]; omega)
          · simp only [h3, ↓reduceIte] at hsh ⊢
            by_cases h4 : (!st.bestSelection.isEmpty &&
                decide (st.currWeight + pool[st.nextUtxo]!.weight +
                  minTail[st.nextUtxo]! * Int.tdiv (totalTarget - (st.currAmount + pool[st.nextUtxo]!.selectionAmount) + pool[st.nextUtxo]!.selectionAmount - 1) pool[st.nextUtxo]!.selectionAmount > st.bestSelectionWeight)) = true
            · simp only [h4, ↓reduceIte] at hsh ⊢
              have ⟨h4a, h4b⟩ := (Bool.and_eq_true _ _).mp h4
              have hne : st.bestSelection ≠ [] := by intro hc; simp [hc] at h4a
              have hltW := htailBound t ts (by change ¬ currAmount ≥ totalTarget at h3; omega) hne (decide_eq_true_eq.mp h4b) hfeas
              split <;> exact ⟨hne, Or.inl hltW⟩
            · simp [h4] at hsh
    have hcutDom : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true →
        ∀ j tail, idx ≤ j → cgFeasible pool totalTarget maxW (pfx ++ j :: tail) →
        cgDominated pool
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2 (pfx ++ j :: tail) := by
      intro hcut j tail hij hfeas
      by_cases hend : (st.nextUtxo + 1 == pool.size) = true
      · have heqEnd : idx + 1 = pool.size := eq_of_beq hend
        have hjlt : j < pool.size := mem_lt_of_allLt hfeas.1.2.2 j (List.mem_append_right _ (by simp))
        have hji : j = idx := by omega
        subst hji
        cases tail with
        | nil => exact hselfDom hfeas
        | cons t ts =>
          exfalso
          have htlt : t < pool.size := mem_lt_of_allLt hfeas.1.2.2 t (List.mem_append_right _ (by simp))
          have hgt : idx < t := strictlyInc_mem_gt (strictlyInc_of_append_right hfeas.1.2.1) t (by simp)
          omega
      · have hcut0 : (cgEval pool lookahead minTail totalTarget maxW st).1 = true := by
          cases he1 : (cgEval pool lookahead minTail totalTarget maxW st).1
          · simp [he1, hend] at hcut
          · rfl
        have hincR : strictlyInc (j :: tail) := strictlyInc_of_append_right hfeas.1.2.1
        have hltR : allLt pool.size (j :: tail) :=
          allLt_of_mem (fun x hx => mem_lt_of_allLt hfeas.1.2.2 x (List.mem_append_right _ hx))
        unfold cgEval at hcut0 ⊢
        dsimp only at hcut0 ⊢
        by_cases h1 : st.currAmount + pool[st.nextUtxo]!.selectionAmount + lookahead[st.nextUtxo]! < totalTarget
        · exfalso
          have hlookEq := hlook idx hidxLt
          change currAmount + lookahead[idx]! < totalTarget at h1
          by_cases hje : j = idx
          · subst hje
            have htailGt : ∀ y ∈ tail, idx + 1 ≤ y := fun y hy => by
              have := strictlyInc_mem_gt hincR y hy; omega
            have hbound := sumAmount_le_suffixSumFrom pool hpos tail (idx + 1) (strictlyInc_tail hincR) hltR.2 htailGt
            have hamtL : sumAmount pool (pfx ++ idx :: tail) = currAmount + sumAmount pool tail := by
              rw [sumAmount_append, sumAmount]
              have : sumAmount pool pfx = st.currAmount := by rw [sumAmount_reverse, hsnd.currAmtEq]
              dsimp only [currAmount]; omega
            have := hfeas.2.1; omega
          · have hge1 : ∀ y ∈ j :: tail, idx + 1 ≤ y := fun y hy => by
              rcases List.mem_cons.mp hy with rfl | hyt
              · omega
              · have := strictlyInc_mem_gt hincR y hyt; omega
            have hbound := sumAmount_le_suffixSumFrom pool hpos (j :: tail) (idx + 1) hincR hltR hge1
            have hamtL : sumAmount pool (pfx ++ j :: tail) = st.currAmount + sumAmount pool (j :: tail) := by
              rw [sumAmount_append, sumAmount_reverse, hsnd.currAmtEq]
            have hupos := hpos idx hidxLt
            have := hfeas.2.1; dsimp only [currAmount] at h1; omega
        · simp only [h1, ↓reduceIte] at hcut0 ⊢
          by_cases h2 : st.currWeight + pool[st.nextUtxo]!.weight > st.bestSelectionWeight
          · simp only [h2, ↓reduceIte] at hcut0 ⊢
            by_cases hminLe : pool[st.nextUtxo]!.weight ≤ minTail[st.nextUtxo]!
            · simp only [hminLe, ↓reduceIte]
              change currWeight > st.bestSelectionWeight at h2
              have hwtGe : currWeight ≤ sumWeight pool (pfx ++ j :: tail) := by
                by_cases hje : j = idx
                · subst hje
                  have ht := sumWeight_nonneg_tail pool hwt tail hltR.2
                  rw [sumWeight_append, sumWeight]
                  have : sumWeight pool pfx = st.currWeight := by rw [sumWeight_reverse, hsnd.currWtEq]
                  dsimp only [currWeight]; omega
                · have hjmin : suffixMinWeightFrom pool (idx + 1) ≤ pool[j]!.weight :=
                    suffixMinWeightFrom_le_elem pool (idx + 1) j (by omega) hltR.1
                  have ht := sumWeight_nonneg_tail pool hwt tail hltR.2
                  rw [sumWeight_append, sumWeight]
                  have : sumWeight pool pfx = st.currWeight := by rw [sumWeight_reverse, hsnd.currWtEq]
                  change pool[idx]!.weight ≤ minTail[idx]! at hminLe
                  rw [hmin idx hidxLt] at hminLe
                  dsimp only [currWeight]; omega
              have hne : st.bestSelection ≠ [] := by
                intro hemp
                have ⟨hw, _⟩ := hsnd.bestEmpty hemp
                have := hfeas.2.2.1; omega
              exact ⟨hne, Or.inl (by omega)⟩
            · simp [hminLe] at hcut0
          · simp only [h2, ↓reduceIte] at hcut0 ⊢
            by_cases h3 : st.currAmount + pool[st.nextUtxo]!.selectionAmount ≥ totalTarget
            · simp only [h3, ↓reduceIte] at hcut0
              split at hcut0 <;> simp at hcut0
            · simp only [h3, ↓reduceIte] at hcut0 ⊢
              by_cases h4 : (!st.bestSelection.isEmpty &&
                  decide (st.currWeight + pool[st.nextUtxo]!.weight +
                    minTail[st.nextUtxo]! * Int.tdiv (totalTarget - (st.currAmount + pool[st.nextUtxo]!.selectionAmount) + pool[st.nextUtxo]!.selectionAmount - 1) pool[st.nextUtxo]!.selectionAmount > st.bestSelectionWeight)) = true
              · simp only [h4, ↓reduceIte] at hcut0 ⊢
                by_cases hminLe : pool[st.nextUtxo]!.weight ≤ minTail[st.nextUtxo]!
                · simp only [hminLe, ↓reduceIte]
                  have ⟨h4a, h4b⟩ := (Bool.and_eq_true _ _).mp h4
                  have hne : st.bestSelection ≠ [] := by intro hc; simp [hc] at h4a
                  have hbound : currWeight + minTail[idx]! * Int.tdiv (totalTarget - currAmount + pool[idx]!.selectionAmount - 1) pool[idx]!.selectionAmount > st.bestSelectionWeight :=
                    decide_eq_true_eq.mp h4b
                  refine ⟨hne, Or.inl ?_⟩
                  by_cases hje : j = idx
                  · subst hje
                    cases tail with
                    | nil =>
                      exfalso
                      have := hfeas.2.1
                      have : sumAmount pool (pfx ++ [idx]) = currAmount := hamt1.symm
                      change ¬ currAmount ≥ totalTarget at h3
                      omega
                    | cons t ts =>
                      have hrew : pfx ++ idx :: t :: ts = (pfx ++ [idx]) ++ t :: ts := by simp
                      rw [hrew] at hfeas ⊢
                      exact htailBound t ts (by change ¬ currAmount ≥ totalTarget at h3; omega) hne hbound hfeas
                  · have hge1 : ∀ y ∈ j :: tail, idx + 1 ≤ y := fun y hy => by
                      rcases List.mem_cons.mp hy with rfl | hyt
                      · omega
                      · have := strictlyInc_mem_gt hincR y hyt; omega
                    have hamtLe : ∀ y ∈ j :: tail, pool[y]!.selectionAmount ≤ pool[idx]!.selectionAmount := fun y hy => by
                      have hij' : idx < y := by have := hge1 y hy; omega
                      have hylt : y < pool.size := mem_lt_of_allLt hltR y hy
                      rcases cg_sorted_order hsorted hij' hylt with hgt | ⟨heq, _⟩ <;> omega
                    have hsumAmtR := sumAmount_le_len_mul_bound pool pool[idx]!.selectionAmount (j :: tail) hamtLe
                    have htotAmt : sumAmount pool (pfx ++ j :: tail) = st.currAmount + sumAmount pool (j :: tail) := by
                      rw [sumAmount_append, sumAmount_reverse, hsnd.currAmtEq]
                    have hlen1 : ((j :: tail).length : Int) = (tail.length : Int) + 1 := by simp
                    have hdef : (tail.length : Int) * pool[idx]!.selectionAmount ≥ totalTarget - currAmount := by
                      rw [hlen1, Int.add_mul, Int.one_mul] at hsumAmtR
                      have := hfeas.2.1
                      dsimp only [currAmount]; omega
                    have hceil := ceil_div_le_of_mul_ge (by change ¬ currAmount ≥ totalTarget at h3; omega) (hpos idx hidxLt) hdef
                    have hminNn : 0 ≤ suffixMinWeightFrom pool (idx + 1) := suffixMinWeightFrom_nonneg pool hwt (idx + 1)
                    have hmulLe : suffixMinWeightFrom pool (idx + 1) * Int.tdiv (totalTarget - currAmount + pool[idx]!.selectionAmount - 1) pool[idx]!.selectionAmount ≤
                        (tail.length : Int) * suffixMinWeightFrom pool (idx + 1) := by
                      rw [Int.mul_comm (tail.length : Int)]
                      exact Int.mul_le_mul_of_nonneg_left hceil hminNn
                    have hwtR := sumWeight_ge_len_mul_minTail pool (idx + 1) (j :: tail) hltR hge1
                    rw [hlen1, Int.add_mul, Int.one_mul] at hwtR
                    have htotWt : sumWeight pool (pfx ++ j :: tail) = st.currWeight + sumWeight pool (j :: tail) := by
                      rw [sumWeight_append, sumWeight_reverse, hsnd.currWtEq]
                    change pool[idx]!.weight ≤ minTail[idx]! at hminLe
                    rw [hmin idx hidxLt] at hbound hminLe
                    dsimp only [currWeight] at hbound
                    omega
                · simp [hminLe] at hcut0
              · simp [h4] at hcut0
    by_cases htr : st.currTry + 1 ≥ totalTries
    · simp only [htr, ↓reduceIte]
      exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
    · simp only [htr, ↓reduceIte]
      by_cases hcut : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hcut, ↓reduceIte]
        have hcov : ∀ L, cgFeasible pool totalTarget maxW L →
            (listLexLt L pfx ∨ L = pfx ∨ ∃ j tail, L = pfx ++ j :: tail) →
            cgDominated pool
              (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
              (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
              (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2 L := by
          intro L hfeas hcase
          rcases hcase with hlt1 | heq1 | ⟨j, tail, rfl⟩
          · exact hmonoBest L (hprev L hfeas (listLexLt_trans hlt1 (listLexLt_prefix_cons pfx idx [])))
          · exact hmonoBest L (hprev L hfeas (by simpa [heq1] using listLexLt_prefix_cons pfx idx []))
          · by_cases hji : j < idx
            · apply hmonoBest _ (hprev _ hfeas ?_)
              rw [listLexLt_append_cancel]
              exact Or.inl hji
            · exact hcutDom hcut j tail (Nat.le_of_not_lt hji) hfeas
        have hsh := shiftLoopCG_opt pool totalTarget maxW hsorted
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
          (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2
          st.currSelection st.currAmount st.currWeight hsnd.currDec hsnd.currAllLt hcov
        cases hm : shiftLoopCG pool st.currSelection st.currAmount st.currWeight with
        | none =>
          rw [hm] at hsh
          exact ⟨fun h => (by cases h), fun _ _ => hsh⟩
        | some res =>
          rcases res with ⟨sel', amt', wt', next'⟩
          rw [hm] at hsh
          exact ⟨fun _ => hsh, fun h => (by cases h)⟩
      · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
        by_cases hsh0 : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true
        · simp only [hsh0, ↓reduceIte]
          have hcov : ∀ L, cgFeasible pool totalTarget maxW L →
              (listLexLt L sel1.reverse ∨ L = sel1.reverse ∨ ∃ t ts, L = sel1.reverse ++ t :: ts) →
              cgDominated pool
                (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
                (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
                (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2 L := by
            intro L hfeas hcase
            have hsel1Rev : sel1.reverse = pfx ++ [idx] := by simp [sel1, pfx]
            rw [hsel1Rev] at hcase
            rcases hcase with hlt1 | rfl | ⟨t, ts, rfl⟩
            · exact hmonoBest L (hprev L hfeas hlt1)
            · exact hselfDom hfeas
            · exact hshiftDom hsh0 t ts hfeas
          have hsh := shiftLoopCG_opt pool totalTarget maxW hsorted
            (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.1
            (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.1
            (cgEval pool lookahead minTail totalTarget maxW st).2.2.2.2.2
            sel1 currAmount currWeight hcurrDec1 hcurrLt1 hcov
          cases hm : shiftLoopCG pool sel1 currAmount currWeight with
          | none =>
            rw [hm] at hsh
            exact ⟨fun h => (by cases h), fun _ _ => hsh⟩
          | some res =>
            rcases res with ⟨sel', amt', wt', next'⟩
            rw [hm] at hsh
            exact ⟨fun _ => hsh, fun h => (by cases h)⟩
        · simp only [hsh0, Bool.false_eq_true, ↓reduceIte]
          refine ⟨fun _ L hfeas hlex => ?_, fun h => (by cases h)⟩
          have hrew : (sel1.reverse ++ [idx + 1]) = pfx ++ [idx, idx + 1] := by simp [sel1, pfx]
          rw [hrew] at hlex
          rcases listLexLt_between_step hfeas.1.2.1 hlex with hlt1 | rfl
          · exact hmonoBest L (hprev L hfeas hlt1)
          · exact hselfDom hfeas

private theorem cgLoop_opt (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState)
    (hlook : ∀ j, j < pool.size → lookahead[j]! = suffixSumFrom pool (j + 1))
    (hmin : ∀ j, j < pool.size → minTail[j]! = suffixMinWeightFrom pool (j + 1))
    (hsorted : ∀ i j, i < j → j < pool.size → cgCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hsnd : CGSoundInv pool totalTarget maxW st)
    (hopt : cgOptInv pool totalTarget maxW st) :
    cgOptInv pool totalTarget maxW (cgLoop pool lookahead minTail totalTarget maxW totalTries fuel st) := by
  induction fuel generalizing st with
  | zero => exact hopt
  | succ f ih =>
    unfold cgLoop
    split
    · exact hopt
    · exact ih _
        (cgStep_sound pool lookahead minTail totalTarget maxW totalTries st hsnd)
        (cgStep_opt pool lookahead minTail totalTarget maxW totalTries st
          hlook hmin hsorted hpos hwt hsnd hopt)

private theorem cgStep_notDone_notComp (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (st : CGState)
    (hnd : st.isDone = false) :
    (cgStep pool lookahead minTail totalTarget maxW totalTries st).isDone = false →
    (cgStep pool lookahead minTail totalTarget maxW totalTries st).algoCompleted = false := by
  unfold cgStep
  simp only [hnd, Bool.false_eq_true, ↓reduceIte]
  by_cases htr : st.currTry + 1 ≥ totalTries
  · simp [htr]
  · simp only [htr, ↓reduceIte]
    by_cases hcut : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true
    · simp only [hcut, ↓reduceIte]
      cases shiftLoopCG pool st.currSelection st.currAmount st.currWeight <;> simp
    · simp only [hcut, Bool.false_eq_true, ↓reduceIte]
      by_cases hsh : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true
      · simp only [hsh, ↓reduceIte]
        cases shiftLoopCG pool (st.nextUtxo :: st.currSelection)
          (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
          (st.currWeight + pool[st.nextUtxo]!.weight) <;> simp
      · simp [hsh]

private theorem cgLoop_done_of_comp (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState)
    (hinit : st.isDone = false → st.algoCompleted = false) :
    (cgLoop pool lookahead minTail totalTarget maxW totalTries fuel st).algoCompleted = true →
    (cgLoop pool lookahead minTail totalTarget maxW totalTries fuel st).isDone = true := by
  induction fuel generalizing st with
  | zero =>
    unfold cgLoop
    intro hcomp
    by_cases hd : st.isDone = true
    · exact hd
    · have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
      have := hinit hnd
      rw [hcomp] at this; cases this
  | succ f ih =>
    unfold cgLoop
    by_cases hd : st.isDone = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]; intro _; exact hd
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
      have hnd : st.isDone = false := Bool.eq_false_iff.mpr hd
      exact ih _ (cgStep_notDone_notComp pool lookahead minTail totalTarget maxW totalTries st hnd)

theorem cg_optimality_when_completed (pool : Array OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hsorted : ∀ i j, i < j → j < pool.size → cgCmp pool[j]! pool[i]! = false)
    (hpos : ∀ i, i < pool.size → pool[i]!.selectionAmount > 0)
    (hwt : ∀ i, i < pool.size → pool[i]!.weight ≥ 0)
    (hcomp : (coinGrinderSorted pool selectionTarget changeTarget maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset pool.size L)
    (hge : selectionTarget + changeTarget ≤ sumAmount pool L)
    (hwtL : sumWeight pool L ≤ maxSelectionWeight)
    (hamtMax : sumAmount pool L < MAX_MONEY) :
    let res := coinGrinderSorted pool selectionTarget changeTarget maxSelectionWeight totalTries
    res.status = .ok ∧
    (res.selectedWeight < sumWeight pool L ∨
      (res.selectedWeight = sumWeight pool L ∧ res.selectedAmount ≤ sumAmount pool L)) := by
  have hlookSpec := computeLookahead_spec pool
  have hminSpec := computeMinTailWeight_spec pool
  have hfeas : cgFeasible pool (selectionTarget + changeTarget) maxSelectionWeight L :=
    ⟨hvalid, hge, hwtL, hamtMax⟩
  have hpsize : 0 < pool.size := by
    cases hL : L with
    | nil => exact absurd hL hvalid.1
    | cons a as =>
      rw [hL] at hvalid
      have := hvalid.2.2.1
      omega
  have htotGe : selectionTarget + changeTarget ≤ (computeLookahead pool).2 := by
    rw [hlookSpec.2.1]
    have hsumLe := sumAmount_le_suffixSumFrom pool hpos L 0 hvalid.2.1 hvalid.2.2 (fun _ _ => Nat.zero_le _)
    omega
  have hnotFail : ((computeLookahead pool).2 < selectionTarget + changeTarget || pool.size == 0) = false := by
    have h1 : ¬ (computeLookahead pool).2 < selectionTarget + changeTarget := by omega
    have h2 : (pool.size == 0) = false := beq_false_of_ne (by omega)
    simp [h1, h2]
  unfold coinGrinderSorted at hcomp ⊢
  dsimp only at hcomp ⊢
  rw [hnotFail] at hcomp ⊢
  simp only [Bool.false_eq_true, ↓reduceIte] at hcomp ⊢
  have hinitSnd : CGSoundInv pool (selectionTarget + changeTarget) maxSelectionWeight (cgInitState maxSelectionWeight) := {
    currDec := trivial, currAllLt := trivial, currAmtEq := rfl, currWtEq := rfl,
    nextLt := fun _ => hpsize, currLtNext := fun _ _ hx => (by cases hx),
    bestWtLeMax := Int.le_refl _, bestEmpty := fun _ => ⟨rfl, rfl⟩,
    bestValid := fun h => absurd rfl h }
  have hinitOpt : cgOptInv pool (selectionTarget + changeTarget) maxSelectionWeight (cgInitState maxSelectionWeight) := by
    refine ⟨fun _ L' hf hlex => ?_, fun h => by cases h⟩
    exfalso
    exact listLexLt_nonempty_zero L' hf.1.1 (by simpa [cgInitState] using hlex)
  have hfinSnd := cgLoop_sound pool (computeLookahead pool).1 (computeMinTailWeight pool)
    (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight) hinitSnd
  have hfinOpt := cgLoop_opt pool (computeLookahead pool).1 (computeMinTailWeight pool)
    (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)
    hlookSpec.2.2 hminSpec.2 hsorted hpos hwt hinitSnd hinitOpt
  have hcompFin : (cgLoop pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries
      (cgInitState maxSelectionWeight)).algoCompleted = true := by
    split at hcomp <;> exact hcomp
  have hfinDone : (cgLoop pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries
      (cgInitState maxSelectionWeight)).isDone = true := by
    cases htr : totalTries with
    | zero => omega
    | succ t' =>
      rw [htr] at hcompFin
      unfold cgLoop at hcompFin ⊢
      have hnd0 : (cgInitState maxSelectionWeight).isDone = false := rfl
      simp only [hnd0, Bool.false_eq_true, ↓reduceIte] at hcompFin ⊢
      exact cgLoop_done_of_comp pool (computeLookahead pool).1 (computeMinTailWeight pool)
        (selectionTarget + changeTarget) maxSelectionWeight (t' + 1) t' _
        (cgStep_notDone_notComp pool (computeLookahead pool).1 (computeMinTailWeight pool)
          (selectionTarget + changeTarget) maxSelectionWeight (t' + 1) (cgInitState maxSelectionWeight) hnd0)
        hcompFin
  have hdom := hfinOpt.2 hfinDone hcompFin L hfeas
  have hnotEmp : (cgLoop pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries
      (cgInitState maxSelectionWeight)).bestSelection.isEmpty = false := by
    cases hbe : (cgLoop pool (computeLookahead pool).1 (computeMinTailWeight pool)
        (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries
        (cgInitState maxSelectionWeight)).bestSelection with
    | nil => exact absurd hbe hdom.1
    | cons _ _ => rfl
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnotEmp]; decide))]
  obtain ⟨_, _, _, _, hbw, hba⟩ := hfinSnd.bestValid hdom.1
  rw [sumAmount_reverse, sumWeight_reverse, ← hbw, ← hba]
  exact ⟨rfl, hdom.2⟩

theorem cg_unsorted_min_weight_when_completed (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hpos : ∀ g ∈ utxoPool, g.selectionAmount > 0)
    (hwt : ∀ g ∈ utxoPool, g.weight ≥ 0)
    (hcomp : (coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset (sortBy cgCmp utxoPool).toArray.size L)
    (hge : selectionTarget + changeTarget ≤ sumAmount (sortBy cgCmp utxoPool).toArray L)
    (hwtL : sumWeight (sortBy cgCmp utxoPool).toArray L ≤ maxSelectionWeight)
    (hamtMax : sumAmount (sortBy cgCmp utxoPool).toArray L < MAX_MONEY) :
    let res := coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    res.status = .ok ∧ res.selectedWeight ≤ sumWeight (sortBy cgCmp utxoPool).toArray L := by
  let sp := sortBy cgCmp utxoPool
  have hperm := sortBy_perm cgCmp utxoPool
  have hmem : ∀ i, i < sp.toArray.size → sp.toArray[i]! ∈ utxoPool := by
    intro i hi
    have hi' : i < sp.length := by simpa using hi
    have heq : sp.toArray[i]! = sp[i] := by rw [getElem!_pos sp.toArray i hi]; simp
    rw [heq]
    exact hperm.mem_iff.mp (List.getElem_mem hi')
  have h := cg_optimality_when_completed sp.toArray selectionTarget changeTarget maxSelectionWeight totalTries htries
    (fun i j hij hj => pairwise_array_order (sortBy_cg_sorted utxoPool) hij hj)
    (fun i hi => hpos _ (hmem i hi))
    (fun i hi => hwt _ (hmem i hi))
    hcomp L hvalid hge hwtL hamtMax
  refine ⟨h.1, ?_⟩
  rcases h.2 with hlt | ⟨heq, _⟩
  · exact Int.le_of_lt hlt
  · exact Int.le_of_eq heq

private theorem approxLoop_reps_le (groups : Array OutputGroup) (nTargetValue maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool) (rem : Nat) (st : ApproxState) :
    (approxLoop groups nTargetValue maxSelectionWeight randOracle rem st).repsRun ≤ st.repsRun + rem := by
  induction rem generalizing st with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    unfold approxLoop
    by_cases hdone : (st.nBest == nTargetValue) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hdone)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hdone)]
      dsimp only
      have h := ih { vfBest := (approxOneRep groups nTargetValue maxSelectionWeight (randOracle st.repsRun) st.vfBest st.nBest).1
                     nBest := (approxOneRep groups nTargetValue maxSelectionWeight (randOracle st.repsRun) st.vfBest st.nBest).2
                     repsRun := st.repsRun + 1 }
      dsimp only at h
      omega

theorem approximateBestSubset_iteration_bound (groups : Array OutputGroup)
    (nTotalLower nTargetValue maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool) (iterations : Nat := KNAPSACK_ITERATIONS) :
    (approximateBestSubset groups nTotalLower nTargetValue maxSelectionWeight randOracle iterations).repsRun ≤ iterations := by
  unfold approximateBestSubset
  have h := approxLoop_reps_le groups nTargetValue maxSelectionWeight randOracle iterations
    { vfBest := Array.replicate groups.size true, nBest := nTotalLower, repsRun := 0 }
  simpa using h

private theorem selectedFromMask_go_sumAmount (groups : Array OutputGroup) (mask : Array Bool)
    (k : Nat) (acc : List Nat) :
    sumAmount groups (selectedFromMask.go mask k acc) =
      sumAmount groups (selectedFromMask.go mask k []) + sumAmount groups acc := by
  induction k generalizing acc with
  | zero => simp [selectedFromMask.go, sumAmount]
  | succ i ih =>
    unfold selectedFromMask.go
    split
    · rw [ih (i :: acc), ih [i]]
      simp only [sumAmount]
      omega
    · exact ih acc

private theorem selectedFromMask_allTrue_sumAmount (groups : Array OutputGroup) :
    sumAmount groups (selectedFromMask groups (Array.replicate groups.size true)) =
      sumAmount groups (List.range groups.size) := by
  unfold selectedFromMask
  suffices h : ∀ k, k ≤ groups.size →
      selectedFromMask.go (Array.replicate groups.size true) k [] = List.range k by
    rw [h groups.size (Nat.le_refl _)]
  intro k hk
  have : ∀ m (acc : List Nat), m ≤ groups.size →
      selectedFromMask.go (Array.replicate groups.size true) m acc = List.range m ++ acc := by
    intro m
    induction m with
    | zero => intro acc _; simp [selectedFromMask.go]
    | succ i ih =>
      intro acc hi
      unfold selectedFromMask.go
      have hget : (Array.replicate groups.size true).getD i false = true := by
        simp [Array.getD, show i < groups.size by omega]
      simp only [hget, ↓reduceIte]
      rw [ih (i :: acc) (by omega), List.range_succ, List.append_assoc]
      rfl
  simpa using this k [] hk

private theorem selectedFromMask_go_set_true (groups : Array OutputGroup) (mask : Array Bool)
    (i k : Nat) (hsz : mask.size = groups.size) (hi : i < k) (hk : k ≤ groups.size)
    (hfalse : mask.getD i false = false) :
    sumAmount groups (selectedFromMask.go (mask.set! i true) k []) =
      sumAmount groups (selectedFromMask.go mask k []) + groups[i]!.selectionAmount := by
  induction k with
  | zero => omega
  | succ m ih =>
    unfold selectedFromMask.go
    have him : i < mask.size := by omega
    have hms : m < mask.size := by omega
    by_cases hme : m = i
    · subst hme
      have h1 : (mask.set! m true).getD m false = true := by
        simp [Array.getD, Array.set!_eq_setIfInBounds, hms]
      simp only [h1, hfalse, ↓reduceIte, Bool.false_eq_true]
      rw [selectedFromMask_go_sumAmount]
      have hsame : ∀ j (acc : List Nat), j ≤ m →
          selectedFromMask.go (mask.set! m true) j acc = selectedFromMask.go mask j acc := by
        intro j
        induction j with
        | zero => intro acc _; rfl
        | succ r ihr =>
          intro acc hr
          unfold selectedFromMask.go
          have hrs : r < mask.size := by omega
          have hget : (mask.set! m true).getD r false = mask.getD r false := by
            simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hrs, ↓reduceDIte]
            exact Array.getElem_setIfInBounds_ne hrs (by omega)
          rw [hget]
          by_cases hmr : mask.getD r false = true
          · simp only [hmr, ↓reduceIte]; exact ihr (r :: acc) (by omega)
          · simp only [hmr, Bool.false_eq_true, ↓reduceIte]; exact ihr acc (by omega)
      rw [hsame m [] (Nat.le_refl _)]
      simp only [sumAmount]
      omega
    · have hget : (mask.set! i true).getD m false = mask.getD m false := by
        simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hms, ↓reduceDIte]
        exact Array.getElem_setIfInBounds_ne hms (by omega)
      rw [hget]
      have ih' := ih (by omega) (by omega)
      by_cases hmm : mask.getD m false = true
      · simp only [hmm, ↓reduceIte]
        rw [selectedFromMask_go_sumAmount groups (mask.set! i true) m [m],
            selectedFromMask_go_sumAmount groups mask m [m]]
        omega
      · simp only [hmm, Bool.false_eq_true, ↓reduceIte]
        exact ih'

private theorem selectedFromMask_go_all_false (mask : Array Bool) (k : Nat)
    (h : ∀ j, j < k → mask.getD j false = false) :
    selectedFromMask.go mask k [] = [] := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold selectedFromMask.go
    rw [h m (Nat.lt_succ_self m)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m)))

private structure PassInv (groups : Array OutputGroup) (target : Int) (rem : Nat) (st : PassState) : Prop where
  incSize : st.vfIncluded.size = groups.size
  bestSize : st.vfBest.size = groups.size
  incTotal : st.nTotal = sumAmount groups (selectedFromMask groups st.vfIncluded)
  bestAmt : st.nBest = sumAmount groups (selectedFromMask groups st.vfBest)
  bestGe : target ≤ st.nBest
  aboveFalse : ∀ j, groups.size - rem ≤ j → j < groups.size → st.vfIncluded.getD j false = false

private theorem array_set_true_false_eq (mask : Array Bool) (i : Nat)
    (hi : i < mask.size) (hfalse : mask.getD i false = false) :
    (mask.set! i true).set! i false = mask := by
  apply Array.ext
  · simp [Array.set!_eq_setIfInBounds]
  · intro j hj1 hj2
    simp only [Array.set!_eq_setIfInBounds]
    by_cases hji : j = i
    · subst hji
      rw [Array.getElem_setIfInBounds_self]
      have : mask[j] = mask.getD j false := by simp [Array.getD, hj2]
      rw [this, hfalse]
    · rw [Array.getElem_setIfInBounds_ne (by simp [hj2]) (Ne.symm hji)]
      rw [Array.getElem_setIfInBounds_ne hj2 (Ne.symm hji)]

private theorem approxPassLoop_inv (groups : Array OutputGroup) (target maxW : Int)
    (randBit : Nat → Bool) (isFirst : Bool) (rem : Nat) (hrem : rem ≤ groups.size) (st : PassState)
    (hinv : PassInv groups target rem st) :
    let fin := approxPassLoop groups target maxW randBit isFirst rem st
    fin.vfIncluded.size = groups.size ∧
    fin.vfBest.size = groups.size ∧
    fin.nTotal = sumAmount groups (selectedFromMask groups fin.vfIncluded) ∧
    fin.nBest = sumAmount groups (selectedFromMask groups fin.vfBest) ∧
    target ≤ fin.nBest := by
  induction rem generalizing st with
  | zero =>
    unfold approxPassLoop
    exact ⟨hinv.incSize, hinv.bestSize, hinv.incTotal, hinv.bestAmt, hinv.bestGe⟩
  | succ r ih =>
    unfold approxPassLoop
    dsimp only
    have hi : groups.size - (r + 1) < groups.size := by omega
    by_cases htake : (if isFirst then randBit (groups.size - (r + 1)) else !(st.vfIncluded.getD (groups.size - (r + 1)) false)) = true
    · simp only [htake, ↓reduceIte]
      have hfalseI : st.vfIncluded.getD (groups.size - (r + 1)) false = false := by
        by_cases hf : isFirst = true
        · exact hinv.aboveFalse (groups.size - (r + 1)) (Nat.le_refl _) hi
        · simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at htake
          exact htake
      have hinc1Amt : sumAmount groups (selectedFromMask groups (st.vfIncluded.set! (groups.size - (r + 1)) true)) =
          st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount := by
        unfold selectedFromMask
        rw [selectedFromMask_go_set_true groups st.vfIncluded (groups.size - (r + 1)) groups.size hinv.incSize hi (Nat.le_refl _) hfalseI]
        rw [hinv.incTotal]; rfl
      have hinc2Eq : (st.vfIncluded.set! (groups.size - (r + 1)) true).set! (groups.size - (r + 1)) false = st.vfIncluded :=
        array_set_true_false_eq st.vfIncluded (groups.size - (r + 1)) (by rw [hinv.incSize]; exact hi) hfalseI
      by_cases hreach : (decide (st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount ≥ target) &&
          decide (st.selectedWeight + groups[groups.size - (r + 1)]!.weight ≤ maxW)) = true
      · simp only [hreach, ↓reduceIte]
        have hgeT : st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount ≥ target :=
          decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hreach).1
        apply ih (by omega)
        by_cases hltB : st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount < st.nBest
        · simp only [hltB, ↓reduceIte]
          exact {
            incSize := by simp [hinv.incSize]
            bestSize := by simp [hinv.incSize]
            incTotal := by rw [hinc2Eq]; exact hinv.incTotal
            bestAmt := hinc1Amt.symm
            bestGe := hgeT
            aboveFalse := fun j hj1 hj2 => by
              rw [hinc2Eq]; exact hinv.aboveFalse j (by omega) hj2 }
        · simp only [hltB, ↓reduceIte]
          exact {
            incSize := by simp [hinv.incSize]
            bestSize := hinv.bestSize
            incTotal := by rw [hinc2Eq]; exact hinv.incTotal
            bestAmt := hinv.bestAmt
            bestGe := hinv.bestGe
            aboveFalse := fun j hj1 hj2 => by
              rw [hinc2Eq]; exact hinv.aboveFalse j (by omega) hj2 }
      · simp only [hreach, Bool.false_eq_true, ↓reduceIte]
        apply ih (by omega)
        exact {
          incSize := by simp [hinv.incSize]
          bestSize := hinv.bestSize
          incTotal := hinc1Amt.symm
          bestAmt := hinv.bestAmt
          bestGe := hinv.bestGe
          aboveFalse := fun j hj1 hj2 => by
            have hjne : groups.size - (r + 1) ≠ j := by omega
            have hj' : j < st.vfIncluded.size := by rw [hinv.incSize]; exact hj2
            have hget : (st.vfIncluded.set! (groups.size - (r + 1)) true).getD j false = st.vfIncluded.getD j false := by
              simp only [Array.getD, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hj', ↓reduceDIte]
              exact Array.getElem_setIfInBounds_ne hj' hjne
            rw [hget]
            exact hinv.aboveFalse j (by omega) hj2 }
    · simp only [htake, Bool.false_eq_true, ↓reduceIte]
      apply ih (by omega)
      exact {
        incSize := hinv.incSize
        bestSize := hinv.bestSize
        incTotal := hinv.incTotal
        bestAmt := hinv.bestAmt
        bestGe := hinv.bestGe
        aboveFalse := fun j hj1 hj2 => hinv.aboveFalse j (by omega) hj2 }

private theorem approxPassLoop_inv_pass1 (groups : Array OutputGroup) (target maxW : Int)
    (randBit : Nat → Bool) (rem : Nat) (hrem : rem ≤ groups.size) (st : PassState)
    (hincSize : st.vfIncluded.size = groups.size)
    (hbestSize : st.vfBest.size = groups.size)
    (hincTotal : st.nTotal = sumAmount groups (selectedFromMask groups st.vfIncluded))
    (hbestAmt : st.nBest = sumAmount groups (selectedFromMask groups st.vfBest))
    (hbestGe : target ≤ st.nBest) :
    let fin := approxPassLoop groups target maxW randBit false rem st
    fin.vfBest.size = groups.size ∧
    fin.nBest = sumAmount groups (selectedFromMask groups fin.vfBest) ∧
    target ≤ fin.nBest := by
  induction rem generalizing st with
  | zero =>
    unfold approxPassLoop
    exact ⟨hbestSize, hbestAmt, hbestGe⟩
  | succ r ih =>
    unfold approxPassLoop
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hi : groups.size - (r + 1) < groups.size := by omega
    by_cases htake : (!(st.vfIncluded.getD (groups.size - (r + 1)) false)) = true
    · simp only [htake, ↓reduceIte]
      have hfalseI : st.vfIncluded.getD (groups.size - (r + 1)) false = false := by
        simpa [Bool.not_eq_true'] using htake
      have hinc1Amt : sumAmount groups (selectedFromMask groups (st.vfIncluded.set! (groups.size - (r + 1)) true)) =
          st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount := by
        unfold selectedFromMask
        rw [selectedFromMask_go_set_true groups st.vfIncluded (groups.size - (r + 1)) groups.size hincSize hi (Nat.le_refl _) hfalseI]
        rw [hincTotal]; rfl
      have hinc2Eq : (st.vfIncluded.set! (groups.size - (r + 1)) true).set! (groups.size - (r + 1)) false = st.vfIncluded :=
        array_set_true_false_eq st.vfIncluded (groups.size - (r + 1)) (by rw [hincSize]; exact hi) hfalseI
      by_cases hreach : (decide (st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount ≥ target) &&
          decide (st.selectedWeight + groups[groups.size - (r + 1)]!.weight ≤ maxW)) = true
      · simp only [hreach, ↓reduceIte]
        have hgeT : st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount ≥ target :=
          decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hreach).1
        by_cases hltB : st.nTotal + groups[groups.size - (r + 1)]!.selectionAmount < st.nBest
        · simp only [hltB, ↓reduceIte]
          exact ih (by omega) _ (by simp [hincSize]) (by simp [hincSize]) (by rw [hinc2Eq]; exact hincTotal)
            hinc1Amt.symm hgeT
        · simp only [hltB, ↓reduceIte]
          exact ih (by omega) _ (by simp [hincSize]) hbestSize (by rw [hinc2Eq]; exact hincTotal)
            hbestAmt hbestGe
      · simp only [hreach, Bool.false_eq_true, ↓reduceIte]
        exact ih (by omega) _ (by simp [hincSize]) hbestSize hinc1Amt.symm hbestAmt hbestGe
    · rw [ite_eq_right_of_eq_false _ _ (eq_false htake)]
      exact ih (by omega) st hincSize hbestSize hincTotal hbestAmt hbestGe

private theorem approxOneRep_inv (groups : Array OutputGroup) (target maxW : Int)
    (randBit : Nat → Bool) (vfBest : Array Bool) (nBest : Int)
    (hsz : vfBest.size = groups.size)
    (hamt : nBest = sumAmount groups (selectedFromMask groups vfBest))
    (hge : target ≤ nBest) :
    let res := approxOneRep groups target maxW randBit vfBest nBest
    res.1.size = groups.size ∧
    res.2 = sumAmount groups (selectedFromMask groups res.1) ∧
    target ≤ res.2 := by
  unfold approxOneRep
  dsimp only
  let initP : PassState :=
    { vfIncluded := Array.replicate groups.size false, nTotal := 0, selectedWeight := 0,
      fReachedTarget := false, vfBest := vfBest, nBest := nBest }
  have hinit0 : PassInv groups target groups.size initP := {
    incSize := by simp [initP]
    bestSize := hsz
    incTotal := by
      unfold selectedFromMask
      rw [selectedFromMask_go_all_false (Array.replicate groups.size false) groups.size
        (fun j hj => by simp [Array.getD, hj])]
      rfl
    bestAmt := hamt
    bestGe := hge
    aboveFalse := fun j _ hj => by simp [initP, Array.getD, hj] }
  have hp0 := approxPassLoop_inv groups target maxW randBit true groups.size (Nat.le_refl _) initP hinit0
  by_cases hr : (approxPassLoop groups target maxW randBit true groups.size initP).fReachedTarget = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
    exact ⟨hp0.2.1, hp0.2.2.2.1, hp0.2.2.2.2⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)]
    exact approxPassLoop_inv_pass1 groups target maxW randBit groups.size (Nat.le_refl _) _
      hp0.1 hp0.2.1 hp0.2.2.1 hp0.2.2.2.1 hp0.2.2.2.2

private theorem approxLoop_inv (groups : Array OutputGroup) (target maxW : Int)
    (randOracle : Nat → Nat → Bool) (rem : Nat) (st : ApproxState)
    (hsz : st.vfBest.size = groups.size)
    (hamt : st.nBest = sumAmount groups (selectedFromMask groups st.vfBest))
    (hge : target ≤ st.nBest) :
    let fin := approxLoop groups target maxW randOracle rem st
    fin.vfBest.size = groups.size ∧
    fin.nBest = sumAmount groups (selectedFromMask groups fin.vfBest) ∧
    target ≤ fin.nBest := by
  induction rem generalizing st with
  | zero => exact ⟨hsz, hamt, hge⟩
  | succ r ih =>
    unfold approxLoop
    split
    · exact ⟨hsz, hamt, hge⟩
    · have h1 := approxOneRep_inv groups target maxW (randOracle st.repsRun) st.vfBest st.nBest hsz hamt hge
      exact ih _ h1.1 h1.2.1 h1.2.2

private theorem sumAmount_list_eq_sumRange (xs : List OutputGroup) :
    sumAmount xs.toArray (List.range xs.length) = (xs.map OutputGroup.selectionAmount).sum := by
  suffices h : ∀ k, k ≤ xs.length →
      sumAmount xs.toArray (List.range k) = ((xs.take k).map OutputGroup.selectionAmount).sum by
    simpa [List.take_length] using h xs.length (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => simp [sumAmount]
  | succ i ih =>
    rw [List.range_succ, sumAmount_append, sumAmount, ih (by omega)]
    have hi : i < xs.length := by omega
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero]
    rw [getElem!_pos xs.toArray i (by simpa using hi)]
    simp [sumAmount]

private theorem perm_sum_int {l1 l2 : List Int} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

private theorem partitionGroups_inv (target chg maxW : Int) (gs : List OutputGroup) (acc : KnapsackPartition)
    (hex : acc.exactMatch = none)
    (hlow : acc.nTotalLower = (acc.applicable.map OutputGroup.selectionAmount).sum)
    (hll : ∀ ll, acc.lowestLarger = some ll → ll.weight ≤ maxW ∧ target + chg ≤ ll.selectionAmount) :
    (∀ g, (partitionGroups target chg maxW gs acc).exactMatch = some g → g.weight ≤ maxW ∧ g.selectionAmount = target) ∧
    ((partitionGroups target chg maxW gs acc).exactMatch = none →
      (partitionGroups target chg maxW gs acc).nTotalLower = ((partitionGroups target chg maxW gs acc).applicable.map OutputGroup.selectionAmount).sum ∧
      (∀ ll, (partitionGroups target chg maxW gs acc).lowestLarger = some ll → ll.weight ≤ maxW ∧ target + chg ≤ ll.selectionAmount)) := by
  induction gs generalizing acc with
  | nil =>
    unfold partitionGroups
    refine ⟨fun g hg => (by rw [hex] at hg; cases hg), fun _ => ⟨?_, hll⟩⟩
    rw [hlow, List.map_reverse, List.sum_reverse]
  | cons g rest ih =>
    unfold partitionGroups
    have hnotSome : acc.exactMatch.isSome = false := by rw [hex]; rfl
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hnotSome]; decide))]
    by_cases hw : g.weight > maxW
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hw)]
      exact ih { acc with maxWeightExceeded := true } hex hlow hll
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hw)]
      by_cases heq : (g.selectionAmount == target) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true heq)]
        refine ⟨fun g' hg' => ?_, fun h => (by cases h)⟩
        cases hg'
        exact ⟨by omega, eq_of_beq heq⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false heq)]
        by_cases hlt : g.selectionAmount < target + chg
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
          apply ih { acc with applicable := g :: acc.applicable, nTotalLower := acc.nTotalLower + g.selectionAmount } hex
          · simp only [List.map_cons, List.sum_cons, hlow, Int.add_comm]
          · exact hll
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
          apply ih { acc with lowestLarger := match acc.lowestLarger with
              | none => some g
              | some cur => if g.selectionAmount < cur.selectionAmount then some g else some cur } hex hlow
          intro ll hll'
          cases hcur : acc.lowestLarger with
          | none =>
            rw [hcur] at hll'; cases hll'
            exact ⟨by omega, by omega⟩
          | some cur =>
            rw [hcur] at hll'
            by_cases hltc : g.selectionAmount < cur.selectionAmount
            · simp only [hltc, ↓reduceIte] at hll'; cases hll'
              exact ⟨by omega, by omega⟩
            · simp only [hltc, ↓reduceIte] at hll'; cases hll'
              exact hll ll hcur

private theorem knapsackSelect_sound (sortedArr : Array OutputGroup) (lowestLarger : Option OutputGroup)
    (nTargetValue changeTarget maxSelectionWeight : Int)
    (hchg : 0 ≤ changeTarget)
    (stFinal : ApproxState) (totalReps : Nat)
    (hstF : stFinal.nBest = sumAmount sortedArr (selectedFromMask sortedArr stFinal.vfBest) ∧ nTargetValue ≤ stFinal.nBest)
    (hll : ∀ ll, lowestLarger = some ll → ll.weight ≤ maxSelectionWeight ∧ nTargetValue + changeTarget ≤ ll.selectionAmount) :
    let res := match lowestLarger with
      | some ll =>
        if (stFinal.nBest != nTargetValue && stFinal.nBest < nTargetValue + changeTarget) ||
            ll.selectionAmount ≤ stFinal.nBest then
          makeSingleResult ll nTargetValue totalReps
        else
          let chosen := selectedFromMask sortedArr stFinal.vfBest
          let chosenWt := sumWeight sortedArr chosen
          if chosenWt > maxSelectionWeight then
            makeSingleResult ll nTargetValue totalReps
          else
            makeListResult sortedArr chosen nTargetValue totalReps
      | none =>
        let chosen := selectedFromMask sortedArr stFinal.vfBest
        let chosenWt := sumWeight sortedArr chosen
        if chosenWt > maxSelectionWeight then
          makeErrorResult .errMaxWeight nTargetValue totalReps
        else
          makeListResult sortedArr chosen nTargetValue totalReps
    res.status = .ok → nTargetValue ≤ res.selectedAmount ∧ res.selectedWeight ≤ maxSelectionWeight := by
  dsimp only
  intro hok
  cases lowestLarger with
  | some ll =>
    dsimp only at hok ⊢
    have ⟨hw, ha⟩ := hll ll rfl
    by_cases hpick : ((stFinal.nBest != nTargetValue && decide (stFinal.nBest < nTargetValue + changeTarget)) ||
        decide (ll.selectionAmount ≤ stFinal.nBest)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hpick)]
      simp only [makeSingleResult]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hpick)]
      by_cases hwt : sumWeight sortedArr (selectedFromMask sortedArr stFinal.vfBest) > maxSelectionWeight
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hwt)]
        simp only [makeSingleResult]; omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hwt)]
        simp only [makeListResult]
        exact ⟨by rw [← hstF.1]; exact hstF.2, by omega⟩
  | none =>
    dsimp only at hok ⊢
    by_cases hwt : sumWeight sortedArr (selectedFromMask sortedArr stFinal.vfBest) > maxSelectionWeight
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwt)] at hok
      simp only [makeErrorResult] at hok; cases hok
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwt)]
      simp only [makeListResult]
      exact ⟨by rw [← hstF.1]; exact hstF.2, by omega⟩

theorem knapsackSolverWith_sound {srt : GroupSorter} (hsrt : ValidSorter srt) (groups : List OutputGroup)
    (nTargetValue changeTarget maxSelectionWeight : Int)
    (hchg : 0 ≤ changeTarget)
    (randOracle : Nat → Nat → Bool := detRandOracle 1)
    (iterations : Nat := KNAPSACK_ITERATIONS)
    (hok : (knapsackSolverWith srt groups nTargetValue changeTarget maxSelectionWeight randOracle iterations).status = .ok) :
    let res := knapsackSolverWith srt groups nTargetValue changeTarget maxSelectionWeight randOracle iterations
    nTargetValue ≤ res.selectedAmount ∧ res.selectedWeight ≤ maxSelectionWeight := by
  unfold knapsackSolverWith at hok ⊢
  dsimp only at hok ⊢
  have hp := partitionGroups_inv nTargetValue changeTarget maxSelectionWeight groups
    { exactMatch := none, applicable := [], nTotalLower := 0, lowestLarger := none, maxWeightExceeded := false }
    rfl rfl (fun _ h => by cases h)
  generalize hpart : partitionGroups nTargetValue changeTarget maxSelectionWeight groups
      { exactMatch := none, applicable := [], nTotalLower := 0, lowestLarger := none, maxWeightExceeded := false } = part at hp hok ⊢
  cases hex : part.exactMatch with
  | some g =>
    simp only [hex] at hok ⊢
    have ⟨hw, ha⟩ := hp.1 g hex
    simp only [makeSingleResult]
    omega
  | none =>
    simp only [hex] at hok ⊢
    obtain ⟨hlow, hll⟩ := hp.2 hex
    by_cases hall : (part.nTotalLower == nTargetValue && decide (sumWeight part.applicable.toArray (List.range part.applicable.toArray.size) ≤ maxSelectionWeight)) = true
    · simp only [hall, ↓reduceIte]
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hall
      simp only [makeListResult]
      refine ⟨?_, decide_eq_true_eq.mp h2⟩
      have hsum : sumAmount part.applicable.toArray (List.range part.applicable.toArray.size) = part.nTotalLower := by
        rw [hlow]
        simpa using sumAmount_list_eq_sumRange part.applicable
      rw [hsum, eq_of_beq h1]
      exact Int.le_refl _
    · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      by_cases hlt : part.nTotalLower < nTargetValue
      · simp only [hlt, ↓reduceIte] at hok ⊢
        cases hllv : part.lowestLarger with
        | none =>
          simp only [hllv, makeErrorResult] at hok
          split at hok <;> cases hok
        | some ll =>
          have ⟨hw, ha⟩ := hll ll hllv
          simp only [makeSingleResult]
          omega
      · simp only [hlt, ↓reduceIte] at hok ⊢
        let sortedArr := (srt bnbCmp part.applicable).toArray
        have hpermSum : (part.applicable.map OutputGroup.selectionAmount).sum =
            ((srt bnbCmp part.applicable).map OutputGroup.selectionAmount).sum :=
          (perm_sum_int ((hsrt bnbCmp part.applicable).1.map OutputGroup.selectionAmount)).symm
        have htotArr : part.nTotalLower = sumAmount sortedArr (selectedFromMask sortedArr (Array.replicate sortedArr.size true)) := by
          rw [selectedFromMask_allTrue_sumAmount]
          have h1 := (sumAmount_list_eq_sumRange (srt bnbCmp part.applicable)).symm
          rw [hlow, hpermSum]
          simpa [sortedArr] using h1
        have hst1 := approxLoop_inv sortedArr nTargetValue maxSelectionWeight randOracle iterations
          { vfBest := Array.replicate sortedArr.size true, nBest := part.nTotalLower, repsRun := 0 }
          (by simp) htotArr (by dsimp only; omega)
        by_cases h2 : ((approximateBestSubset (srt bnbCmp part.applicable).toArray part.nTotalLower nTargetValue maxSelectionWeight randOracle iterations).nBest != nTargetValue &&
            decide (part.nTotalLower ≥ nTargetValue + changeTarget)) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hok ⊢
          have hge2 : part.nTotalLower ≥ nTargetValue + changeTarget :=
            decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp h2).2
          have hst2 := approxLoop_inv sortedArr (nTargetValue + changeTarget) maxSelectionWeight
            (fun rep idx => randOracle ((approximateBestSubset sortedArr part.nTotalLower nTargetValue maxSelectionWeight randOracle iterations).repsRun + rep) idx) iterations
            { vfBest := Array.replicate sortedArr.size true, nBest := part.nTotalLower, repsRun := 0 }
            (by simp) htotArr hge2
          exact knapsackSelect_sound sortedArr part.lowestLarger nTargetValue changeTarget maxSelectionWeight hchg
            (approximateBestSubset sortedArr part.nTotalLower (nTargetValue + changeTarget) maxSelectionWeight
              (fun rep idx => randOracle ((approximateBestSubset sortedArr part.nTotalLower nTargetValue maxSelectionWeight randOracle iterations).repsRun + rep) idx) iterations)
            _ ⟨hst2.2.1, Int.le_trans (by omega : nTargetValue ≤ nTargetValue + changeTarget) hst2.2.2⟩ hll hok
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hok ⊢
          exact knapsackSelect_sound sortedArr part.lowestLarger nTargetValue changeTarget maxSelectionWeight hchg
            (approximateBestSubset sortedArr part.nTotalLower nTargetValue maxSelectionWeight randOracle iterations)
            _ ⟨hst1.2.1, hst1.2.2⟩ hll hok

theorem knapsackSolver_sound (groups : List OutputGroup)
    (nTargetValue changeTarget maxSelectionWeight : Int)
    (hchg : 0 ≤ changeTarget)
    (randOracle : Nat → Nat → Bool := detRandOracle 1)
    (iterations : Nat := KNAPSACK_ITERATIONS)
    (hok : (knapsackSolver groups nTargetValue changeTarget maxSelectionWeight randOracle iterations).status = .ok) :
    let res := knapsackSolver groups nTargetValue changeTarget maxSelectionWeight randOracle iterations
    nTargetValue ≤ res.selectedAmount ∧ res.selectedWeight ≤ maxSelectionWeight :=
  knapsackSolverWith_sound insSorter_valid groups nTargetValue changeTarget maxSelectionWeight hchg
    randOracle iterations hok

theorem skipClonesSteps_le (pool : Array OutputGroup) (nextUtxo : Nat) :
    skipClonesSteps pool nextUtxo ≤ pool.size - nextUtxo := by
  unfold skipClonesSteps
  split
  · rename_i hlt
    split
    · split
      · omega
      · have ih := skipClonesSteps_le pool (nextUtxo + 1)
        omega
    · omega
  · omega
termination_by pool.size - nextUtxo

private theorem shiftLoopBnBPops_spec (pool : Array OutputGroup) (sel : List Nat) (amt wt wst : Int) :
    match shiftLoopBnB pool sel amt wt wst with
    | none => shiftLoopBnBPops pool sel = sel.length
    | some (sel', _, _, _, _) => shiftLoopBnBPops pool sel + sel'.length = sel.length := by
  induction sel generalizing amt wt wst with
  | nil => simp [shiftLoopBnB, shiftLoopBnBPops]
  | cons idx rest ih =>
    simp only [shiftLoopBnB, shiftLoopBnBPops, List.length_cons]
    cases hsc : skipClones pool (idx + 1) with
    | some n => simp; omega
    | none =>
      have h := ih (amt - pool[idx]!.selectionAmount) (wt - pool[idx]!.weight) (wst - pool[idx]!.waste)
      cases hsh : shiftLoopBnB pool rest (amt - pool[idx]!.selectionAmount) (wt - pool[idx]!.weight) (wst - pool[idx]!.waste) with
      | none => rw [hsh] at h; simp; omega
      | some res => rw [hsh] at h; rcases res with ⟨sel', a, w, ws, nu⟩; simp at h ⊢; omega

private theorem shiftLoopBnBCloneSteps_le (pool : Array OutputGroup) (sel : List Nat) :
    shiftLoopBnBCloneSteps pool sel ≤ shiftLoopBnBPops pool sel * pool.size := by
  induction sel with
  | nil => simp [shiftLoopBnBCloneSteps, shiftLoopBnBPops]
  | cons idx rest ih =>
    simp only [shiftLoopBnBCloneSteps, shiftLoopBnBPops]
    have hsc := skipClonesSteps_le pool (idx + 1)
    cases skipClones pool (idx + 1) with
    | some _ => dsimp only; rw [Nat.one_mul]; omega
    | none => dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem bnbStepPops_conservation (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (st : BnBState) :
    bnbStepPops pool lookahead target coc maxW totalTries isHigh st +
      (bnbStep pool lookahead target coc maxW totalTries isHigh st).currSelection.length ≤
      st.currSelection.length + 1 := by
  unfold bnbStepPops bnbStep
  by_cases hd : st.isDone = true
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : st.currTry + 1 ≥ totalTries
    · simp only [ht, ↓reduceIte, List.length_cons]; omega
    · simp only [ht, ↓reduceIte]
      by_cases hc : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hc, ↓reduceIte]
        have hsp := shiftLoopBnBPops_spec pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste
        cases hsh : shiftLoopBnB pool st.currSelection st.currAmount st.currWeight st.currSelectionWaste with
        | none => rw [hsh] at hsp; simp only [List.length_nil]; omega
        | some res => rw [hsh] at hsp; rcases res with ⟨sel', a, w, ws, nu⟩; dsimp only at hsp ⊢; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true
        · simp only [hs, ↓reduceIte]
          have hsp := shiftLoopBnBPops_spec pool (st.nextUtxo :: st.currSelection)
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
            (st.currWeight + pool[st.nextUtxo]!.weight)
            (st.currSelectionWaste + pool[st.nextUtxo]!.waste)
          cases hsh : shiftLoopBnB pool (st.nextUtxo :: st.currSelection)
              (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
              (st.currWeight + pool[st.nextUtxo]!.weight)
              (st.currSelectionWaste + pool[st.nextUtxo]!.waste) with
          | none => rw [hsh] at hsp; simp only [List.length_nil, List.length_cons] at hsp ⊢; omega
          | some res => rw [hsh] at hsp; rcases res with ⟨sel', a, w, ws, nu⟩; simp only [List.length_cons] at hsp ⊢; omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem bnbStepCloneSteps_le (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (st : BnBState) :
    bnbStepCloneSteps pool lookahead target coc maxW totalTries isHigh st ≤
      bnbStepPops pool lookahead target coc maxW totalTries isHigh st * pool.size := by
  unfold bnbStepCloneSteps bnbStepPops
  by_cases hd : st.isDone = true
  · simp only [hd, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : st.currTry + 1 ≥ totalTries
    · simp only [ht, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _
    · simp only [ht, ↓reduceIte]
      by_cases hc : ((bnbEval pool lookahead target coc maxW isHigh st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hc, ↓reduceIte]
        have h := shiftLoopBnBCloneSteps_le pool st.currSelection
        rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (bnbEval pool lookahead target coc maxW isHigh st).2.1 = true
        · simp only [hs, ↓reduceIte]
          exact shiftLoopBnBCloneSteps_le pool (st.nextUtxo :: st.currSelection)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _

private theorem bnbLoopPops_bound (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState) :
    bnbLoopPops pool lookahead target coc maxW totalTries isHigh fuel st +
      (bnbLoop pool lookahead target coc maxW totalTries isHigh fuel st).currSelection.length ≤
      st.currSelection.length + fuel := by
  induction fuel generalizing st with
  | zero => simp [bnbLoopPops, bnbLoop]
  | succ f ih =>
    unfold bnbLoopPops bnbLoop
    by_cases hd : st.isDone = true
    · simp only [hd, ↓reduceIte]; omega
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h1 := bnbStepPops_conservation pool lookahead target coc maxW totalTries isHigh st
      have h2 := ih (bnbStep pool lookahead target coc maxW totalTries isHigh st)
      omega

private theorem bnbLoopCloneSteps_le (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState) :
    bnbLoopCloneSteps pool lookahead target coc maxW totalTries isHigh fuel st ≤
      bnbLoopPops pool lookahead target coc maxW totalTries isHigh fuel st * pool.size := by
  induction fuel generalizing st with
  | zero => simp [bnbLoopCloneSteps, bnbLoopPops]
  | succ f ih =>
    unfold bnbLoopCloneSteps bnbLoopPops
    by_cases hd : st.isDone = true
    · simp only [hd, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h1 := bnbStepCloneSteps_le pool lookahead target coc maxW totalTries isHigh st
      have h2 := ih (bnbStep pool lookahead target coc maxW totalTries isHigh st)
      rw [Nat.add_mul]
      omega

private theorem bnbLoopWork_le (pool : Array OutputGroup) (lookahead : Array Int)
    (target coc maxW : Int) (totalTries : Nat) (isHigh : Bool) (fuel : Nat) (st : BnBState) :
    bnbLoopWork pool lookahead target coc maxW totalTries isHigh fuel st ≤
      fuel + bnbLoopPops pool lookahead target coc maxW totalTries isHigh fuel st +
        bnbLoopCloneSteps pool lookahead target coc maxW totalTries isHigh fuel st := by
  induction fuel generalizing st with
  | zero => simp [bnbLoopWork, bnbLoopPops, bnbLoopCloneSteps]
  | succ f ih =>
    unfold bnbLoopWork bnbLoopPops bnbLoopCloneSteps bnbStepWork
    by_cases hd : st.isDone = true
    · simp only [hd, ↓reduceIte]; omega
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h := ih (bnbStep pool lookahead target coc maxW totalTries isHigh st)
      omega

theorem bnb_total_work_bound (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    selectCoinsBnBWork utxoPool selectionTarget costOfChange maxSelectionWeight totalTries ≤
      totalTries * (utxoPool.length + 2) := by
  unfold selectCoinsBnBWork
  dsimp only
  split
  · exact Nat.zero_le _
  · generalize hpool : (sortBy bnbCmp utxoPool).toArray = pool
    have hsz : pool.size = utxoPool.length := by
      rw [← hpool]
      simp [(sortBy_perm bnbCmp utxoPool).length_eq]
    have hpops := bnbLoopPops_bound pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
      totalTries (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState
    have hcl := bnbLoopCloneSteps_le pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
      totalTries (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState
    have hwk := bnbLoopWork_le pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
      totalTries (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState
    have hlen0 : bnbInitState.currSelection.length = 0 := rfl
    have hpopsLe : bnbLoopPops pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
        totalTries (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState ≤ totalTries := by
      rw [hlen0] at hpops
      omega
    have hclLe : bnbLoopCloneSteps pool (computeLookahead pool).1 selectionTarget costOfChange maxSelectionWeight
        totalTries (pool[0]!.fee > pool[0]!.longTermFee) totalTries bnbInitState ≤ totalTries * pool.size :=
      Nat.le_trans hcl (Nat.mul_le_mul_right pool.size hpopsLe)
    have hmul : totalTries * (utxoPool.length + 2) = totalTries * pool.size + totalTries + totalTries := by
      rw [← hsz, Nat.mul_add, Nat.mul_two]
      omega
    omega

theorem bnb_default_total_work_bound (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) :
    selectCoinsBnBWork utxoPool selectionTarget costOfChange maxSelectionWeight ≤
      TOTAL_TRIES * (utxoPool.length + 2) :=
  bnb_total_work_bound utxoPool selectionTarget costOfChange maxSelectionWeight TOTAL_TRIES

private theorem shiftLoopCGPops_spec (pool : Array OutputGroup) (sel : List Nat) (amt wt : Int) :
    match shiftLoopCG pool sel amt wt with
    | none => shiftLoopCGPops pool sel = sel.length
    | some (sel', _, _, _) => shiftLoopCGPops pool sel + sel'.length = sel.length := by
  induction sel generalizing amt wt with
  | nil => simp [shiftLoopCG, shiftLoopCGPops]
  | cons idx rest ih =>
    simp only [shiftLoopCG, shiftLoopCGPops, List.length_cons]
    cases hsc : skipClones pool (idx + 1) with
    | some n => simp; omega
    | none =>
      have h := ih (amt - pool[idx]!.selectionAmount) (wt - pool[idx]!.weight)
      cases hsh : shiftLoopCG pool rest (amt - pool[idx]!.selectionAmount) (wt - pool[idx]!.weight) with
      | none => rw [hsh] at h; simp; omega
      | some res => rw [hsh] at h; rcases res with ⟨sel', a, w, nu⟩; simp at h ⊢; omega

private theorem shiftLoopCGCloneSteps_le (pool : Array OutputGroup) (sel : List Nat) :
    shiftLoopCGCloneSteps pool sel ≤ shiftLoopCGPops pool sel * pool.size := by
  induction sel with
  | nil => simp [shiftLoopCGCloneSteps, shiftLoopCGPops]
  | cons idx rest ih =>
    simp only [shiftLoopCGCloneSteps, shiftLoopCGPops]
    have hsc := skipClonesSteps_le pool (idx + 1)
    cases skipClones pool (idx + 1) with
    | some _ => dsimp only; rw [Nat.one_mul]; omega
    | none => dsimp only; rw [Nat.add_mul, Nat.one_mul]; omega

private theorem cgStepPops_conservation (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (st : CGState) :
    cgStepPops pool lookahead minTail totalTarget maxW totalTries st +
      (cgStep pool lookahead minTail totalTarget maxW totalTries st).currSelection.length ≤
      st.currSelection.length + 1 := by
  unfold cgStepPops cgStep
  by_cases hd : st.isDone = true
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : st.currTry + 1 ≥ totalTries
    · simp only [ht, ↓reduceIte, List.length_cons]; omega
    · simp only [ht, ↓reduceIte]
      by_cases hc : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hc, ↓reduceIte]
        have hsp := shiftLoopCGPops_spec pool st.currSelection st.currAmount st.currWeight
        cases hsh : shiftLoopCG pool st.currSelection st.currAmount st.currWeight with
        | none => rw [hsh] at hsp; simp only [List.length_nil]; omega
        | some res => rw [hsh] at hsp; rcases res with ⟨sel', a, w, nu⟩; dsimp only at hsp ⊢; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true
        · simp only [hs, ↓reduceIte]
          have hsp := shiftLoopCGPops_spec pool (st.nextUtxo :: st.currSelection)
            (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
            (st.currWeight + pool[st.nextUtxo]!.weight)
          cases hsh : shiftLoopCG pool (st.nextUtxo :: st.currSelection)
              (st.currAmount + pool[st.nextUtxo]!.selectionAmount)
              (st.currWeight + pool[st.nextUtxo]!.weight) with
          | none => rw [hsh] at hsp; simp only [List.length_nil, List.length_cons] at hsp ⊢; omega
          | some res => rw [hsh] at hsp; rcases res with ⟨sel', a, w, nu⟩; simp only [List.length_cons] at hsp ⊢; omega
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega

private theorem cgStepCloneSteps_le (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (st : CGState) :
    cgStepCloneSteps pool lookahead minTail totalTarget maxW totalTries st ≤
      cgStepPops pool lookahead minTail totalTarget maxW totalTries st * pool.size := by
  unfold cgStepCloneSteps cgStepPops
  by_cases hd : st.isDone = true
  · simp only [hd, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _
  · simp only [hd, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : st.currTry + 1 ≥ totalTries
    · simp only [ht, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _
    · simp only [ht, ↓reduceIte]
      by_cases hc : ((cgEval pool lookahead minTail totalTarget maxW st).1 || (st.nextUtxo + 1 == pool.size)) = true
      · simp only [hc, ↓reduceIte]
        have h := shiftLoopCGCloneSteps_le pool st.currSelection
        rw [Nat.add_mul, Nat.one_mul]; omega
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        by_cases hs : (cgEval pool lookahead minTail totalTarget maxW st).2.1 = true
        · simp only [hs, ↓reduceIte]
          exact shiftLoopCGCloneSteps_le pool (st.nextUtxo :: st.currSelection)
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _

private theorem cgLoopPops_bound (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState) :
    cgLoopPops pool lookahead minTail totalTarget maxW totalTries fuel st +
      (cgLoop pool lookahead minTail totalTarget maxW totalTries fuel st).currSelection.length ≤
      st.currSelection.length + fuel := by
  induction fuel generalizing st with
  | zero => simp [cgLoopPops, cgLoop]
  | succ f ih =>
    unfold cgLoopPops cgLoop
    by_cases hd : st.isDone = true
    · simp only [hd, ↓reduceIte]; omega
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h1 := cgStepPops_conservation pool lookahead minTail totalTarget maxW totalTries st
      have h2 := ih (cgStep pool lookahead minTail totalTarget maxW totalTries st)
      omega

private theorem cgLoopCloneSteps_le (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState) :
    cgLoopCloneSteps pool lookahead minTail totalTarget maxW totalTries fuel st ≤
      cgLoopPops pool lookahead minTail totalTarget maxW totalTries fuel st * pool.size := by
  induction fuel generalizing st with
  | zero => simp [cgLoopCloneSteps, cgLoopPops]
  | succ f ih =>
    unfold cgLoopCloneSteps cgLoopPops
    by_cases hd : st.isDone = true
    · simp only [hd, ↓reduceIte, Nat.zero_mul]; exact Nat.le_refl _
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h1 := cgStepCloneSteps_le pool lookahead minTail totalTarget maxW totalTries st
      have h2 := ih (cgStep pool lookahead minTail totalTarget maxW totalTries st)
      rw [Nat.add_mul]
      omega

private theorem cgLoopWork_le (pool : Array OutputGroup) (lookahead minTail : Array Int)
    (totalTarget maxW : Int) (totalTries : Nat) (fuel : Nat) (st : CGState) :
    cgLoopWork pool lookahead minTail totalTarget maxW totalTries fuel st ≤
      fuel + cgLoopPops pool lookahead minTail totalTarget maxW totalTries fuel st +
        cgLoopCloneSteps pool lookahead minTail totalTarget maxW totalTries fuel st := by
  induction fuel generalizing st with
  | zero => simp [cgLoopWork, cgLoopPops, cgLoopCloneSteps]
  | succ f ih =>
    unfold cgLoopWork cgLoopPops cgLoopCloneSteps cgStepWork
    by_cases hd : st.isDone = true
    · simp only [hd, ↓reduceIte]; omega
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have h := ih (cgStep pool lookahead minTail totalTarget maxW totalTries st)
      omega

theorem cg_total_work_bound (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    coinGrinderWork utxoPool selectionTarget changeTarget maxSelectionWeight totalTries ≤
      totalTries * (utxoPool.length + 2) := by
  unfold coinGrinderWork
  dsimp only
  split
  · exact Nat.zero_le _
  · generalize hpool : (sortBy cgCmp utxoPool).toArray = pool
    have hsz : pool.size = utxoPool.length := by
      rw [← hpool]
      simp [(sortBy_perm cgCmp utxoPool).length_eq]
    have hpops := cgLoopPops_bound pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)
    have hcl := cgLoopCloneSteps_le pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)
    have hwk := cgLoopWork_le pool (computeLookahead pool).1 (computeMinTailWeight pool)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight)
    have hlen0 : (cgInitState maxSelectionWeight).currSelection.length = 0 := rfl
    have hpopsLe : cgLoopPops pool (computeLookahead pool).1 (computeMinTailWeight pool)
        (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight) ≤ totalTries := by
      rw [hlen0] at hpops
      omega
    have hclLe : cgLoopCloneSteps pool (computeLookahead pool).1 (computeMinTailWeight pool)
        (selectionTarget + changeTarget) maxSelectionWeight totalTries totalTries (cgInitState maxSelectionWeight) ≤ totalTries * pool.size :=
      Nat.le_trans hcl (Nat.mul_le_mul_right pool.size hpopsLe)
    have hmul : totalTries * (utxoPool.length + 2) = totalTries * pool.size + totalTries + totalTries := by
      rw [← hsz, Nat.mul_add, Nat.mul_two]
      omega
    omega

theorem cg_default_total_work_bound (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) :
    coinGrinderWork utxoPool selectionTarget changeTarget maxSelectionWeight ≤
      TOTAL_TRIES * (utxoPool.length + 2) :=
  cg_total_work_bound utxoPool selectionTarget changeTarget maxSelectionWeight TOTAL_TRIES

theorem bnb_with_iteration_bound (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).selectionsEvaluated ≤ totalTries := by
  unfold selectCoinsBnBWith selectCoinsBnBSorted
  dsimp only
  split
  · exact Nat.zero_le _
  · have h := bnbLoop_currTry_le (srt bnbCmp utxoPool).toArray
      (computeLookahead (srt bnbCmp utxoPool).toArray).1
      selectionTarget costOfChange maxSelectionWeight totalTries
      ((srt bnbCmp utxoPool).toArray[0]!.fee > (srt bnbCmp utxoPool).toArray[0]!.longTermFee)
      totalTries bnbInitState
    simp only [bnbInitState, Nat.zero_add] at h
    split <;> exact h

theorem bnb_with_exactness_and_weight_sound (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hok : (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).status = .ok) :
    let res := selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    selectionTarget ≤ res.selectedAmount ∧
    res.selectedAmount ≤ selectionTarget + costOfChange ∧
    res.selectedWeight ≤ maxSelectionWeight ∧
    res.totalWaste = res.inputWaste + (res.selectedAmount - selectionTarget) := by
  have h := bnb_exactness_and_weight_sound (srt bnbCmp utxoPool).toArray
    selectionTarget costOfChange maxSelectionWeight totalTries hok
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem bnb_with_optimality_when_completed {srt : GroupSorter} (hsrt : ValidSorter srt) (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hpos : ∀ g ∈ utxoPool, g.selectionAmount > 0)
    (hwt : ∀ g ∈ utxoPool, g.weight ≥ 0)
    (hadd : ∀ g ∈ utxoPool, g.selectionAmount + g.waste ≥ 0)
    (hhigh : ∀ g1 ∈ utxoPool, g1.fee > g1.longTermFee → ∀ g2 ∈ utxoPool, g2.waste ≥ 0)
    (hcomp : (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset (srt bnbCmp utxoPool).toArray.size L)
    (hge : selectionTarget ≤ sumAmount (srt bnbCmp utxoPool).toArray L)
    (hle : sumAmount (srt bnbCmp utxoPool).toArray L ≤ selectionTarget + costOfChange)
    (hwtL : sumCloneMaxWeight (srt bnbCmp utxoPool).toArray L ≤ maxSelectionWeight)
    (hwMax : sumWaste (srt bnbCmp utxoPool).toArray L + (sumAmount (srt bnbCmp utxoPool).toArray L - selectionTarget) ≤ MAX_MONEY) :
    let res := selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    res.status = .ok ∧ res.totalWaste ≤ sumWaste (srt bnbCmp utxoPool).toArray L + (sumAmount (srt bnbCmp utxoPool).toArray L - selectionTarget) := by
  let sp := srt bnbCmp utxoPool
  have hperm := (hsrt bnbCmp utxoPool).1
  have hmem : ∀ i, i < sp.toArray.size → sp.toArray[i]! ∈ utxoPool := by
    intro i hi
    have hi' : i < sp.length := by simpa using hi
    have heq : sp.toArray[i]! = sp[i] := by rw [getElem!_pos sp.toArray i hi]; simp
    rw [heq]
    exact hperm.mem_iff.mp (List.getElem_mem hi')
  exact bnb_optimality_when_completed_cloneMax sp.toArray selectionTarget costOfChange maxSelectionWeight totalTries htries
    (fun i j hij hj => pairwise_array_order (validSorter_bnb_sorted hsrt utxoPool) hij hj)
    (fun i hi => hpos _ (hmem i hi))
    (fun i hi => hwt _ (hmem i hi))
    (fun i hi => hadd _ (hmem i hi))
    (fun h0 hf i hi => hhigh _ (hmem 0 h0) hf _ (hmem i hi))
    hcomp L hvalid hge hle hwtL hwMax

theorem cg_with_iteration_bound (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).selectionsEvaluated ≤ totalTries := by
  unfold coinGrinderWith coinGrinderSorted
  dsimp only
  split
  · exact Nat.zero_le _
  · have h := cgLoop_currTry_le (srt cgCmp utxoPool).toArray
      (computeLookahead (srt cgCmp utxoPool).toArray).1
      (computeMinTailWeight (srt cgCmp utxoPool).toArray)
      (selectionTarget + changeTarget) maxSelectionWeight totalTries
      totalTries (cgInitState maxSelectionWeight)
    simp only [cgInitState, Nat.zero_add] at h
    split <;> exact h

theorem cg_with_feasibility_and_weight_sound (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hok : (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).status = .ok) :
    let res := coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    selectionTarget + changeTarget ≤ res.selectedAmount ∧
    res.selectedWeight ≤ maxSelectionWeight := by
  have h := cg_feasibility_and_weight_sound (srt cgCmp utxoPool).toArray
    selectionTarget changeTarget maxSelectionWeight totalTries hok
  exact ⟨h.1, h.2.1⟩

theorem cg_with_min_weight_when_completed {srt : GroupSorter} (hsrt : ValidSorter srt) (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (htries : 0 < totalTries)
    (hpos : ∀ g ∈ utxoPool, g.selectionAmount > 0)
    (hwt : ∀ g ∈ utxoPool, g.weight ≥ 0)
    (hcomp : (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).algoCompleted = true)
    (L : List Nat) (hvalid : isValidSubset (srt cgCmp utxoPool).toArray.size L)
    (hge : selectionTarget + changeTarget ≤ sumAmount (srt cgCmp utxoPool).toArray L)
    (hwtL : sumWeight (srt cgCmp utxoPool).toArray L ≤ maxSelectionWeight)
    (hamtMax : sumAmount (srt cgCmp utxoPool).toArray L < MAX_MONEY) :
    let res := coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    res.status = .ok ∧ res.selectedWeight ≤ sumWeight (srt cgCmp utxoPool).toArray L := by
  let sp := srt cgCmp utxoPool
  have hperm := (hsrt cgCmp utxoPool).1
  have hmem : ∀ i, i < sp.toArray.size → sp.toArray[i]! ∈ utxoPool := by
    intro i hi
    have hi' : i < sp.length := by simpa using hi
    have heq : sp.toArray[i]! = sp[i] := by rw [getElem!_pos sp.toArray i hi]; simp
    rw [heq]
    exact hperm.mem_iff.mp (List.getElem_mem hi')
  have h := cg_optimality_when_completed sp.toArray selectionTarget changeTarget maxSelectionWeight totalTries htries
    (fun i j hij hj => pairwise_array_order (validSorter_cg_sorted hsrt utxoPool) hij hj)
    (fun i hi => hpos _ (hmem i hi))
    (fun i hi => hwt _ (hmem i hi))
    hcomp L hvalid hge hwtL hamtMax
  refine ⟨h.1, ?_⟩
  rcases h.2 with hlt | ⟨heq, _⟩
  · exact Int.le_of_lt hlt
  · exact Int.le_of_eq heq

theorem bnb_default_backtrack_pops_bound (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) :
    selectCoinsBnBPops utxoPool selectionTarget costOfChange maxSelectionWeight ≤ TOTAL_TRIES := by
  unfold selectCoinsBnBPops
  dsimp only
  split
  · exact Nat.zero_le _
  · have hpops := bnbLoopPops_bound (sortBy bnbCmp utxoPool).toArray
      (computeLookahead (sortBy bnbCmp utxoPool).toArray).1
      selectionTarget costOfChange maxSelectionWeight TOTAL_TRIES
      ((sortBy bnbCmp utxoPool).toArray[0]!.fee > (sortBy bnbCmp utxoPool).toArray[0]!.longTermFee)
      TOTAL_TRIES bnbInitState
    have hlen0 : bnbInitState.currSelection.length = 0 := rfl
    rw [hlen0] at hpops
    omega

theorem cg_default_backtrack_pops_bound (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) :
    coinGrinderPops utxoPool selectionTarget changeTarget maxSelectionWeight ≤ TOTAL_TRIES := by
  unfold coinGrinderPops
  dsimp only
  split
  · exact Nat.zero_le _
  · have hpops := cgLoopPops_bound (sortBy cgCmp utxoPool).toArray
      (computeLookahead (sortBy cgCmp utxoPool).toArray).1
      (computeMinTailWeight (sortBy cgCmp utxoPool).toArray)
      (selectionTarget + changeTarget) maxSelectionWeight TOTAL_TRIES TOTAL_TRIES
      (cgInitState maxSelectionWeight)
    have hlen0 : (cgInitState maxSelectionWeight).currSelection.length = 0 := rfl
    rw [hlen0] at hpops
    omega

theorem approximateBestSubset_default_iteration_bound (groups : Array OutputGroup)
    (nTotalLower nTargetValue maxSelectionWeight : Int) (randOracle : Nat → Nat → Bool) :
    (approximateBestSubset groups nTotalLower nTargetValue maxSelectionWeight randOracle).repsRun ≤
      KNAPSACK_ITERATIONS :=
  approximateBestSubset_iteration_bound groups nTotalLower nTargetValue maxSelectionWeight randOracle KNAPSACK_ITERATIONS

theorem combined_search_iteration_bound (utxoPool : List OutputGroup)
    (selectionTarget costOfChange changeTarget maxSelectionWeight : Int)
    (groups : Array OutputGroup) (nTotalLower nTargetValue : Int)
    (randOracle : Nat → Nat → Bool) :
    (selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight).selectionsEvaluated +
    (coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight).selectionsEvaluated +
    (approximateBestSubset groups nTotalLower nTargetValue maxSelectionWeight randOracle).repsRun ≤
      TOTAL_TRIES + TOTAL_TRIES + KNAPSACK_ITERATIONS := by
  have h1 := bnb_default_iteration_bound utxoPool selectionTarget costOfChange maxSelectionWeight
  have h2 := cg_default_iteration_bound utxoPool selectionTarget changeTarget maxSelectionWeight
  have h3 := approximateBestSubset_default_iteration_bound groups nTotalLower nTargetValue maxSelectionWeight randOracle
  omega

private def unitWitnessGroup : OutputGroup :=
  { value := 1
    effectiveValue := 1
    fee := 0
    longTermFee := 0
    weight := 1
    subtractFeeOutputs := false }

private theorem insertBy_replicate_of_irrefl {α : Type} (cmp : α → α → Bool) (x : α)
    (hirr : cmp x x = false) : ∀ n, insertBy cmp x (List.replicate n x) = List.replicate (n + 1) x
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, insertBy, hirr, Bool.false_eq_true, ↓reduceIte]
    rw [insertBy_replicate_of_irrefl cmp x hirr n]
    rfl

private theorem sortBy_replicate_of_irrefl {α : Type} (cmp : α → α → Bool) (x : α)
    (hirr : cmp x x = false) : ∀ n, sortBy cmp (List.replicate n x) = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, sortBy, sortBy_replicate_of_irrefl cmp x hirr n]
    exact insertBy_replicate_of_irrefl cmp x hirr n

private theorem suffixSumFrom_unitPool (n : Nat) :
    ∀ k, k ≤ n →
      suffixSumFrom (List.replicate n unitWitnessGroup).toArray k = ((n - k : Nat) : Int) := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero =>
    rw [suffixSumFrom_eq_zero (by simp; omega)]
    rfl
  | succ d ih =>
    have hlt : k < (List.replicate n unitWitnessGroup).toArray.size := by simp; omega
    rw [suffixSumFrom_step hlt]
    have hget : (List.replicate n unitWitnessGroup).toArray[k]! = unitWitnessGroup := by
      rw [getElem!_pos _ k hlt]
      simp
    rw [hget]
    have hih := ih (k + 1) (by omega) (by omega)
    rw [hih]
    simp only [unitWitnessGroup, OutputGroup.selectionAmount]
    omega

private theorem bnbLoop_unit_currTry (N : Nat) (hN : N = TOTAL_TRIES + 1) :
    let pool := (List.replicate N unitWitnessGroup).toArray
    let lookahead := (computeLookahead pool).1
    ∀ (fuel : Nat) (st : BnBState),
      st.currTry + fuel = TOTAL_TRIES →
      st.nextUtxo = st.currTry →
      st.currAmount = (st.currTry : Int) →
      st.currWeight = (st.currTry : Int) →
      st.isDone = false →
      (bnbLoop pool lookahead (N : Int) 0 (N : Int) TOTAL_TRIES false fuel st).currTry = TOTAL_TRIES := by
  intro pool lookahead fuel
  have hsz : pool.size = N := by simp [pool]
  have hla := computeLookahead_spec pool
  induction fuel with
  | zero =>
    intro st hsum _ _ _ _
    simp only [bnbLoop]
    omega
  | succ f ih =>
    intro st hsum hnu hamt hwt hdone
    simp only [bnbLoop, hdone, Bool.false_eq_true, ↓reduceIte]
    have hidxLt : st.nextUtxo < pool.size := by rw [hsz]; omega
    have hget : pool[st.nextUtxo]! = unitWitnessGroup := by
      rw [getElem!_pos pool st.nextUtxo hidxLt]; simp [pool]
    have hlook : lookahead[st.nextUtxo]! = ((N - (st.nextUtxo + 1) : Nat) : Int) := by
      rw [hla.2.2 st.nextUtxo hidxLt]
      exact suffixSumFrom_unitPool N (st.nextUtxo + 1) (by omega)
    have heval : bnbEval pool lookahead (N : Int) 0 (N : Int) false st =
        (false, false, st.maxTxWeightExceeded, st.bestSelection, st.bestWaste) := by
      unfold bnbEval
      simp only [hget, hlook, unitWitnessGroup, OutputGroup.selectionAmount, OutputGroup.waste,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h1 : ¬ (st.currAmount + 1 + ((N - (st.nextUtxo + 1) : Nat) : Int) < (N : Int)) := by omega
      have h2 : ¬ (st.currWeight + 1 > (N : Int)) := by omega
      have h3 : ¬ (st.currAmount + 1 > (N : Int)) := by omega
      have h4 : ¬ (st.currAmount + 1 ≥ (N : Int)) := by omega
      simp [h1, h2, h3, h4]
    by_cases hf0 : f = 0
    · subst hf0
      simp only [bnbLoop]
      unfold bnbStep
      simp only [hdone, Bool.false_eq_true, ↓reduceIte, heval]
      have hge : st.currTry + 1 ≥ TOTAL_TRIES := by omega
      simp only [hge, ↓reduceIte]
      omega
    · have hnotGe : ¬ (st.currTry + 1 ≥ TOTAL_TRIES) := by omega
      have hneSz : (st.nextUtxo + 1 == pool.size) = false := beq_false_of_ne (by rw [hsz]; omega)
      have hstep : bnbStep pool lookahead (N : Int) 0 (N : Int) TOTAL_TRIES false st =
          { currSelection := st.nextUtxo :: st.currSelection
            bestSelection := st.bestSelection
            currAmount := st.currAmount + 1
            currSelectionWaste := st.currSelectionWaste + 0
            bestWaste := st.bestWaste
            currWeight := st.currWeight + 1
            maxTxWeightExceeded := st.maxTxWeightExceeded
            nextUtxo := st.nextUtxo + 1
            currTry := st.currTry + 1
            isDone := false
            algoCompleted := false } := by
        unfold bnbStep
        simp only [hdone, Bool.false_eq_true, ↓reduceIte, hget, heval, hnotGe, hneSz,
          Bool.false_or, unitWitnessGroup, OutputGroup.selectionAmount, OutputGroup.waste, Int.sub_self]
      rw [hstep]
      exact ih _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) rfl

theorem bnb_default_iteration_witness :
    ∃ x : List OutputGroup × Int × Int × Int,
      (selectCoinsBnB x.1 x.2.1 x.2.2.1 x.2.2.2).selectionsEvaluated = TOTAL_TRIES := by
  suffices h : ∀ N : Nat, N = TOTAL_TRIES + 1 →
      (selectCoinsBnB (List.replicate N unitWitnessGroup) (N : Int) 0 (N : Int)).selectionsEvaluated =
        TOTAL_TRIES from
    ⟨(List.replicate (TOTAL_TRIES + 1) unitWitnessGroup,
      ((TOTAL_TRIES + 1 : Nat) : Int), 0, ((TOTAL_TRIES + 1 : Nat) : Int)),
      h (TOTAL_TRIES + 1) rfl⟩
  intro N hN
  unfold selectCoinsBnB selectCoinsBnBSorted
  have hsort : sortBy bnbCmp (List.replicate N unitWitnessGroup) = List.replicate N unitWitnessGroup :=
    sortBy_replicate_of_irrefl bnbCmp unitWitnessGroup (by decide) N
  rw [hsort]
  dsimp +zetaHave only
  have hsz : (List.replicate N unitWitnessGroup).toArray.size = N := by simp
  have hla := computeLookahead_spec (List.replicate N unitWitnessGroup).toArray
  have htot : (computeLookahead (List.replicate N unitWitnessGroup).toArray).2 = (N : Int) := by
    rw [hla.2.1]
    have h0 := suffixSumFrom_unitPool N 0 (Nat.zero_le N)
    simpa only [Nat.sub_zero] using h0
  have hnesz : ((List.replicate N unitWitnessGroup).toArray.size == 0) = false :=
    beq_false_of_ne (by rw [hsz]; omega)
  have h0lt : 0 < (List.replicate N unitWitnessGroup).toArray.size := by rw [hsz]; omega
  have h0 : (List.replicate N unitWitnessGroup).toArray[0]! = unitWitnessGroup := by
    rw [getElem!_pos _ 0 h0lt]; simp
  have hhigh : decide ((List.replicate N unitWitnessGroup).toArray[0]!.fee >
      (List.replicate N unitWitnessGroup).toArray[0]!.longTermFee) = false := by
    rw [h0]; decide
  have hloop := bnbLoop_unit_currTry N hN TOTAL_TRIES bnbInitState
    (by simp [bnbInitState]) rfl rfl rfl rfl
  rcases hcl : computeLookahead (List.replicate N unitWitnessGroup).toArray with ⟨la, tot⟩
  rw [hcl] at htot hloop
  dsimp only at htot hloop ⊢
  have hnotlt : ¬ (tot < (N : Int)) := by omega
  have hcond : (decide (tot < (N : Int)) || ((List.replicate N unitWitnessGroup).toArray.size == 0)) = false := by
    rw [hnesz, Bool.or_false, decide_eq_false hnotlt]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, hhigh]
  split <;> exact hloop

private theorem cgLoop_unit_currTry (N : Nat) (hN : N = TOTAL_TRIES + 1) :
    let pool := (List.replicate N unitWitnessGroup).toArray
    let lookahead := (computeLookahead pool).1
    let minTail := computeMinTailWeight pool
    ∀ (fuel : Nat) (st : CGState),
      st.currTry + fuel = TOTAL_TRIES →
      st.nextUtxo = st.currTry →
      st.currAmount = (st.currTry : Int) →
      st.currWeight = (st.currTry : Int) →
      st.bestSelection = [] →
      st.bestSelectionWeight = (N : Int) →
      st.isDone = false →
      (cgLoop pool lookahead minTail (N : Int) (N : Int) TOTAL_TRIES fuel st).currTry = TOTAL_TRIES := by
  intro pool lookahead minTail fuel
  have hsz : pool.size = N := by simp [pool]
  have hla := computeLookahead_spec pool
  induction fuel with
  | zero =>
    intro st hsum _ _ _ _ _ _
    simp only [cgLoop]
    omega
  | succ f ih =>
    intro st hsum hnu hamt hwt hbest hbw hdone
    simp only [cgLoop, hdone, Bool.false_eq_true, ↓reduceIte]
    have hidxLt : st.nextUtxo < pool.size := by rw [hsz]; omega
    have hget : pool[st.nextUtxo]! = unitWitnessGroup := by
      rw [getElem!_pos pool st.nextUtxo hidxLt]; simp [pool]
    have hlook : lookahead[st.nextUtxo]! = ((N - (st.nextUtxo + 1) : Nat) : Int) := by
      rw [hla.2.2 st.nextUtxo hidxLt]
      exact suffixSumFrom_unitPool N (st.nextUtxo + 1) (by omega)
    have heval : cgEval pool lookahead minTail (N : Int) (N : Int) st =
        (false, false, st.maxTxWeightExceeded, st.bestSelection, st.bestSelectionWeight, st.bestSelectionAmount) := by
      unfold cgEval
      simp only [hget, hlook, hbest, unitWitnessGroup, OutputGroup.selectionAmount,
        List.isEmpty_nil, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have h1 : ¬ (st.currAmount + 1 + ((N - (st.nextUtxo + 1) : Nat) : Int) < (N : Int)) := by omega
      have h2 : ¬ (st.currWeight + 1 > st.bestSelectionWeight) := by omega
      have h3 : ¬ (st.currAmount + 1 ≥ (N : Int)) := by omega
      simp [h1, h2, h3]
    by_cases hf0 : f = 0
    · subst hf0
      simp only [cgLoop]
      unfold cgStep
      simp only [hdone, Bool.false_eq_true, ↓reduceIte, heval]
      have hge : st.currTry + 1 ≥ TOTAL_TRIES := by omega
      simp only [hge, ↓reduceIte]
      omega
    · have hnotGe : ¬ (st.currTry + 1 ≥ TOTAL_TRIES) := by omega
      have hneSz : (st.nextUtxo + 1 == pool.size) = false := beq_false_of_ne (by rw [hsz]; omega)
      have hstep : cgStep pool lookahead minTail (N : Int) (N : Int) TOTAL_TRIES st =
          { currSelection := st.nextUtxo :: st.currSelection
            bestSelection := st.bestSelection
            currAmount := st.currAmount + 1
            bestSelectionAmount := st.bestSelectionAmount
            currWeight := st.currWeight + 1
            bestSelectionWeight := st.bestSelectionWeight
            maxTxWeightExceeded := st.maxTxWeightExceeded
            nextUtxo := st.nextUtxo + 1
            currTry := st.currTry + 1
            isDone := false
            algoCompleted := false } := by
        unfold cgStep
        simp only [hdone, Bool.false_eq_true, ↓reduceIte, hget, heval, hnotGe, hneSz,
          Bool.false_or, unitWitnessGroup, OutputGroup.selectionAmount]
      rw [hstep]
      exact ih _ (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) hbest hbw rfl

theorem cg_default_iteration_witness :
    ∃ x : List OutputGroup × Int × Int × Int,
      (coinGrinder x.1 x.2.1 x.2.2.1 x.2.2.2).selectionsEvaluated = TOTAL_TRIES := by
  suffices h : ∀ N : Nat, N = TOTAL_TRIES + 1 →
      (coinGrinder (List.replicate N unitWitnessGroup) (N : Int) 0 (N : Int)).selectionsEvaluated =
        TOTAL_TRIES from
    ⟨(List.replicate (TOTAL_TRIES + 1) unitWitnessGroup,
      ((TOTAL_TRIES + 1 : Nat) : Int), 0, ((TOTAL_TRIES + 1 : Nat) : Int)),
      h (TOTAL_TRIES + 1) rfl⟩
  intro N hN
  unfold coinGrinder coinGrinderSorted
  have hsort : sortBy cgCmp (List.replicate N unitWitnessGroup) = List.replicate N unitWitnessGroup :=
    sortBy_replicate_of_irrefl cgCmp unitWitnessGroup (by decide) N
  rw [hsort]
  dsimp +zetaHave only
  have hsz : (List.replicate N unitWitnessGroup).toArray.size = N := by simp
  have hla := computeLookahead_spec (List.replicate N unitWitnessGroup).toArray
  have htot : (computeLookahead (List.replicate N unitWitnessGroup).toArray).2 = (N : Int) := by
    rw [hla.2.1]
    have h0 := suffixSumFrom_unitPool N 0 (Nat.zero_le N)
    simpa only [Nat.sub_zero] using h0
  have hnesz : ((List.replicate N unitWitnessGroup).toArray.size == 0) = false :=
    beq_false_of_ne (by rw [hsz]; omega)
  have hloop := cgLoop_unit_currTry N hN TOTAL_TRIES (cgInitState (N : Int))
    (by simp [cgInitState]) rfl rfl rfl rfl rfl rfl
  rcases hcl : computeLookahead (List.replicate N unitWitnessGroup).toArray with ⟨la, tot⟩
  rw [hcl] at htot hloop
  dsimp only at htot hloop ⊢
  have hnotlt : ¬ (tot < (N : Int)) := by omega
  have hcond : (decide (tot < (N : Int)) || ((List.replicate N unitWitnessGroup).toArray.size == 0)) = false := by
    rw [hnesz, Bool.or_false, decide_eq_false hnotlt]
  simp only [Int.add_zero, hcond, Bool.false_eq_true, ↓reduceIte]
  split <;> exact hloop

private theorem approxLoop_empty_reps (oracle : Nat → Nat → Bool) :
    ∀ (rem : Nat) (st : ApproxState),
      st.nBest = 1 →
      (approxLoop #[] 0 0 oracle rem st).repsRun = st.repsRun + rem := by
  intro rem
  induction rem with
  | zero => intro st _; simp [approxLoop]
  | succ r ih =>
    intro st hnb
    simp only [approxLoop, hnb, beq_iff_eq, Int.one_ne_zero, ↓reduceIte]
    have hone : approxOneRep #[] 0 0 (oracle st.repsRun) st.vfBest 1 = (st.vfBest, 1) := by
      simp [approxOneRep, approxPassLoop]
    rw [hone]
    have hrec := ih { vfBest := st.vfBest, nBest := 1, repsRun := st.repsRun + 1 } rfl
    dsimp only at hrec ⊢
    omega

theorem approximateBestSubset_default_iteration_witness :
    ∃ x : Array OutputGroup × Int × Int × Int × (Nat → Nat → Bool),
      (approximateBestSubset x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).repsRun = KNAPSACK_ITERATIONS := by
  refine ⟨(#[] , 1, 0, 0, fun _ _ => false), ?_⟩
  unfold approximateBestSubset
  have h := approxLoop_empty_reps (fun _ _ => false) KNAPSACK_ITERATIONS
    { vfBest := Array.replicate (#[] : Array OutputGroup).size true, nBest := 1, repsRun := 0 } rfl
  simpa using h

theorem bnb_default_iteration_bound_packed (x : List OutputGroup × Int × Int × Int) :
    (selectCoinsBnB x.1 x.2.1 x.2.2.1 x.2.2.2).selectionsEvaluated ≤ TOTAL_TRIES :=
  bnb_default_iteration_bound x.1 x.2.1 x.2.2.1 x.2.2.2

theorem cg_default_iteration_bound_packed (x : List OutputGroup × Int × Int × Int) :
    (coinGrinder x.1 x.2.1 x.2.2.1 x.2.2.2).selectionsEvaluated ≤ TOTAL_TRIES :=
  cg_default_iteration_bound x.1 x.2.1 x.2.2.1 x.2.2.2

theorem approximateBestSubset_default_iteration_bound_packed
    (x : Array OutputGroup × Int × Int × Int × (Nat → Nat → Bool)) :
    (approximateBestSubset x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).repsRun ≤ KNAPSACK_ITERATIONS :=
  approximateBestSubset_default_iteration_bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem combined_search_iteration_bound_packed
    (x : List OutputGroup × Int × Int × Int × Int × Array OutputGroup × Int × Int × (Nat → Nat → Bool)) :
    (selectCoinsBnB x.1 x.2.1 x.2.2.1 x.2.2.2.2.1).selectionsEvaluated +
    (coinGrinder x.1 x.2.1 x.2.2.2.1 x.2.2.2.2.1).selectionsEvaluated +
    (approximateBestSubset x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).repsRun ≤
      TOTAL_TRIES + TOTAL_TRIES + KNAPSACK_ITERATIONS :=
  combined_search_iteration_bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
    x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2

theorem sumInputCount_ge_length (pool : Array OutputGroup) (idxs : List Nat)
    (hpos : ∀ i ∈ idxs, pool[i]!.inputCount ≥ 1) :
    idxs.length ≤ sumInputCount pool idxs := by
  induction idxs with
  | nil => simp [sumInputCount]
  | cons i rest ih =>
    simp only [List.length_cons, sumInputCount]
    have hi := hpos i (List.mem_cons_self)
    have hrest := ih (fun j hj => hpos j (List.mem_cons_of_mem i hj))
    omega

theorem sumInputCount_gt_length_of_multi (pool : Array OutputGroup) (idxs : List Nat)
    (hpos : ∀ i ∈ idxs, pool[i]!.inputCount ≥ 1)
    (hmulti : ∃ i ∈ idxs, pool[i]!.inputCount > 1) :
    idxs.length < sumInputCount pool idxs := by
  induction idxs with
  | nil =>
    rcases hmulti with ⟨_, hmem, _⟩
    cases hmem
  | cons i rest ih =>
    simp only [List.length_cons, sumInputCount]
    rcases hmulti with ⟨j, hj, hgt⟩
    rcases List.mem_cons.mp hj with rfl | hjrest
    · have hrest := sumInputCount_ge_length pool rest (fun k hk => hpos k (List.mem_cons_of_mem j hk))
      omega
    · have hi := hpos i (List.mem_cons_self)
      have hrest := ih (fun k hk => hpos k (List.mem_cons_of_mem i hk)) ⟨j, hjrest, hgt⟩
      omega

theorem bnb_sorted_selectedInputCount (pool : Array OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    let res := selectCoinsBnBSorted pool selectionTarget costOfChange maxSelectionWeight totalTries
    res.selectedInputCount = sumInputCount pool res.selectedIndices := by
  unfold selectCoinsBnBSorted
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem bnb_with_selectedInputCount (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    let res := selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    res.selectedInputCount = sumInputCount (srt bnbCmp utxoPool).toArray res.selectedIndices :=
  bnb_sorted_selectedInputCount (srt bnbCmp utxoPool).toArray
    selectionTarget costOfChange maxSelectionWeight totalTries

theorem bnb_selectedInputCount (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    let res := selectCoinsBnB utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    res.selectedInputCount = sumInputCount (sortBy bnbCmp utxoPool).toArray res.selectedIndices :=
  bnb_sorted_selectedInputCount (sortBy bnbCmp utxoPool).toArray
    selectionTarget costOfChange maxSelectionWeight totalTries

theorem bnb_with_selectedInputCount_ge_length {srt : GroupSorter} (hsrt : ValidSorter srt)
    (utxoPool : List OutputGroup)
    (selectionTarget costOfChange maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hcnt : ∀ g ∈ utxoPool, g.inputCount ≥ 1)
    (hok : (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).status = .ok) :
    let res := selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    res.selectedIndices.length ≤ res.selectedInputCount ∧ 1 ≤ res.selectedInputCount := by
  let sp := srt bnbCmp utxoPool
  have hsound := bnb_exactness_and_weight_sound sp.toArray
    selectionTarget costOfChange maxSelectionWeight totalTries hok
  have heq := bnb_with_selectedInputCount srt utxoPool
    selectionTarget costOfChange maxSelectionWeight totalTries
  have hperm := (hsrt bnbCmp utxoPool).1
  have hge : (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).selectedIndices.length ≤
      (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).selectedInputCount := by
    rw [heq]
    apply sumInputCount_ge_length
    intro i hi
    have hlt : i < sp.toArray.size := mem_lt_of_allLt hsound.2.2.2.2.2.2 i hi
    have hlt' : i < sp.length := by simpa using hlt
    have hget : sp.toArray[i]! = sp[i] := by rw [getElem!_pos sp.toArray i hlt]; simp
    rw [hget]
    exact hcnt _ (hperm.mem_iff.mp (List.getElem_mem hlt'))
  have hne := hsound.2.2.2.2.1
  have hlenPos : 1 ≤ (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).selectedIndices.length := by
    cases h : (selectCoinsBnBWith srt utxoPool selectionTarget costOfChange maxSelectionWeight totalTries).selectedIndices with
    | nil => exact absurd h hne
    | cons _ _ => simp
  exact ⟨hge, Nat.le_trans hlenPos hge⟩

theorem cg_sorted_selectedInputCount (pool : Array OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    let res := coinGrinderSorted pool selectionTarget changeTarget maxSelectionWeight totalTries
    res.selectedInputCount = sumInputCount pool res.selectedIndices := by
  unfold coinGrinderSorted
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem cg_with_selectedInputCount (srt : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    let res := coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    res.selectedInputCount = sumInputCount (srt cgCmp utxoPool).toArray res.selectedIndices :=
  cg_sorted_selectedInputCount (srt cgCmp utxoPool).toArray
    selectionTarget changeTarget maxSelectionWeight totalTries

theorem cg_selectedInputCount (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES) :
    let res := coinGrinder utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    res.selectedInputCount = sumInputCount (sortBy cgCmp utxoPool).toArray res.selectedIndices :=
  cg_sorted_selectedInputCount (sortBy cgCmp utxoPool).toArray
    selectionTarget changeTarget maxSelectionWeight totalTries

theorem cg_with_selectedInputCount_ge_length {srt : GroupSorter} (hsrt : ValidSorter srt)
    (utxoPool : List OutputGroup)
    (selectionTarget changeTarget maxSelectionWeight : Int) (totalTries : Nat := TOTAL_TRIES)
    (hcnt : ∀ g ∈ utxoPool, g.inputCount ≥ 1)
    (hok : (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).status = .ok) :
    let res := coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    res.selectedIndices.length ≤ res.selectedInputCount ∧ 1 ≤ res.selectedInputCount := by
  let sp := srt cgCmp utxoPool
  have hsound := cg_feasibility_and_weight_sound sp.toArray
    selectionTarget changeTarget maxSelectionWeight totalTries hok
  have heq := cg_with_selectedInputCount srt utxoPool
    selectionTarget changeTarget maxSelectionWeight totalTries
  have hperm := (hsrt cgCmp utxoPool).1
  have hge : (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).selectedIndices.length ≤
      (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).selectedInputCount := by
    rw [heq]
    apply sumInputCount_ge_length
    intro i hi
    have hlt : i < sp.toArray.size := mem_lt_of_allLt hsound.2.2.2.2 i hi
    have hlt' : i < sp.length := by simpa using hlt
    have hget : sp.toArray[i]! = sp[i] := by rw [getElem!_pos sp.toArray i hlt]; simp
    rw [hget]
    exact hcnt _ (hperm.mem_iff.mp (List.getElem_mem hlt'))
  have hne := hsound.2.2.1
  have hlenPos : 1 ≤ (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).selectedIndices.length := by
    cases h : (coinGrinderWith srt utxoPool selectionTarget changeTarget maxSelectionWeight totalTries).selectedIndices with
    | nil => exact absurd h hne
    | cons _ _ => simp
  exact ⟨hge, Nat.le_trans hlenPos hge⟩

private theorem partitionGroups_mem (nTargetValue changeTarget maxSelectionWeight : Int)
    (gs : List OutputGroup) (acc : KnapsackPartition)
    (hex : ∀ g, acc.exactMatch = some g → g ∈ gs ∨ acc.exactMatch = some g) :
    let p := partitionGroups nTargetValue changeTarget maxSelectionWeight gs acc
    (∀ g, p.exactMatch = some g → g ∈ gs ∨ acc.exactMatch = some g) ∧
    (∀ g ∈ p.applicable, g ∈ gs ∨ g ∈ acc.applicable) ∧
    (∀ g, p.lowestLarger = some g → g ∈ gs ∨ acc.lowestLarger = some g) := by
  induction gs generalizing acc with
  | nil =>
    simp only [partitionGroups]
    refine ⟨fun g hg => Or.inr hg, fun g hg => Or.inr (List.mem_reverse.mp hg), fun g hg => Or.inr hg⟩
  | cons x xs ih =>
    simp only [partitionGroups]
    split
    · refine ⟨fun g hg => Or.inr hg, fun g hg => Or.inr hg, fun g hg => Or.inr hg⟩
    · split
      · have hrec := ih { acc with maxWeightExceeded := true } (fun g hg => Or.inr hg)
        refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
        · rcases hrec.1 g hg with hmem | hacc
          · exact Or.inl (List.mem_cons_of_mem x hmem)
          · exact Or.inr hacc
        · rcases hrec.2.1 g hg with hmem | hacc
          · exact Or.inl (List.mem_cons_of_mem x hmem)
          · exact Or.inr hacc
        · rcases hrec.2.2 g hg with hmem | hacc
          · exact Or.inl (List.mem_cons_of_mem x hmem)
          · exact Or.inr hacc
      · split
        · refine ⟨fun g hg => ?_, fun g hg => Or.inr hg, fun g hg => Or.inr hg⟩
          injection hg with hgx
          subst hgx
          exact Or.inl List.mem_cons_self
        · split
          · have hrec := ih { acc with applicable := x :: acc.applicable, nTotalLower := acc.nTotalLower + x.selectionAmount }
              (fun g hg => Or.inr hg)
            refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
            · rcases hrec.1 g hg with hmem | hacc
              · exact Or.inl (List.mem_cons_of_mem x hmem)
              · exact Or.inr hacc
            · rcases hrec.2.1 g hg with hmem | hacc
              · exact Or.inl (List.mem_cons_of_mem x hmem)
              · rcases List.mem_cons.mp hacc with rfl | hacc'
                · exact Or.inl List.mem_cons_self
                · exact Or.inr hacc'
            · rcases hrec.2.2 g hg with hmem | hacc
              · exact Or.inl (List.mem_cons_of_mem x hmem)
              · exact Or.inr hacc
          · let ll' := match acc.lowestLarger with
              | none => some x
              | some cur => if x.selectionAmount < cur.selectionAmount then some x else some cur
            have hll' : ∀ g, ll' = some g → g = x ∨ acc.lowestLarger = some g := by
              intro g hg
              dsimp only [ll'] at hg
              cases hcur : acc.lowestLarger with
              | none =>
                rw [hcur] at hg
                injection hg with hgx
                exact Or.inl hgx.symm
              | some cur =>
                rw [hcur] at hg
                dsimp only at hg
                split at hg
                · injection hg with hgx; exact Or.inl hgx.symm
                · injection hg with hgc; subst hgc; exact Or.inr rfl
            have hrec := ih { acc with lowestLarger := ll' } (fun g hg => Or.inr hg)
            refine ⟨fun g hg => ?_, fun g hg => ?_, fun g hg => ?_⟩
            · rcases hrec.1 g hg with hmem | hacc
              · exact Or.inl (List.mem_cons_of_mem x hmem)
              · exact Or.inr hacc
            · rcases hrec.2.1 g hg with hmem | hacc
              · exact Or.inl (List.mem_cons_of_mem x hmem)
              · exact Or.inr hacc
            · rcases hrec.2.2 g hg with hmem | hacc
              · exact Or.inl (List.mem_cons_of_mem x hmem)
              · rcases hll' g hacc with rfl | hprev
                · exact Or.inl List.mem_cons_self
                · exact Or.inr hprev

private theorem selectedFromMask_go_allLt (n : Nat) (mask : Array Bool) :
    ∀ k acc, k ≤ n → allLt n acc → allLt n (selectedFromMask.go mask k acc)
  | 0, acc, _, hacc => hacc
  | k + 1, acc, hk, hacc => by
    unfold selectedFromMask.go
    split
    · exact selectedFromMask_go_allLt n mask k (k :: acc) (by omega) ⟨by omega, hacc⟩
    · exact selectedFromMask_go_allLt n mask k acc (by omega) hacc

private theorem selectedFromMask_allLt (groups : Array OutputGroup) (mask : Array Bool) :
    allLt groups.size (selectedFromMask groups mask) :=
  selectedFromMask_go_allLt groups.size mask groups.size [] (Nat.le_refl _) trivial

private theorem allLt_range (n : Nat) : allLt n (List.range n) :=
  allLt_of_mem (fun _ hx => List.mem_range.mp hx)

theorem knapsack_with_selectedInputCount {srt : GroupSorter} (hsrt : ValidSorter srt)
    (groups : List OutputGroup) (nTargetValue changeTarget maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool := detRandOracle 1)
    (iterations : Nat := KNAPSACK_ITERATIONS) :
    let res := knapsackSolverWith srt groups nTargetValue changeTarget maxSelectionWeight randOracle iterations
    ∃ arr : Array OutputGroup,
      (∀ g ∈ arr.toList, g ∈ groups) ∧
      allLt arr.size res.selectedIndices ∧
      res.selectedInputCount = sumInputCount arr res.selectedIndices ∧
      (res.status ≠ .ok → res.selectedIndices = [] ∧ res.selectedInputCount = 0) := by
  unfold knapsackSolverWith
  dsimp only
  let initP : KnapsackPartition :=
    { exactMatch := none
      applicable := []
      nTotalLower := 0
      lowestLarger := none
      maxWeightExceeded := false }
  have hpm := partitionGroups_mem nTargetValue changeTarget maxSelectionWeight groups initP (fun _ h => by cases h)
  have hexMem : ∀ g, (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).exactMatch = some g → g ∈ groups := by
    intro g hg
    rcases hpm.1 g hg with hmem | hinit
    · exact hmem
    · cases hinit
  have happMem : ∀ g ∈ (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable, g ∈ groups := by
    intro g hg
    rcases hpm.2.1 g hg with hmem | hinit
    · exact hmem
    · cases hinit
  have hllMem : ∀ g, (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).lowestLarger = some g → g ∈ groups := by
    intro g hg
    rcases hpm.2.2 g hg with hmem | hinit
    · exact hmem
    · cases hinit
  have hsingle : ∀ g reps, g ∈ groups →
      ∃ arr : Array OutputGroup,
        (∀ x ∈ arr.toList, x ∈ groups) ∧
        allLt arr.size (makeSingleResult g nTargetValue reps).selectedIndices ∧
        (makeSingleResult g nTargetValue reps).selectedInputCount =
          sumInputCount arr (makeSingleResult g nTargetValue reps).selectedIndices ∧
        ((makeSingleResult g nTargetValue reps).status ≠ .ok →
          (makeSingleResult g nTargetValue reps).selectedIndices = [] ∧
          (makeSingleResult g nTargetValue reps).selectedInputCount = 0) := by
    intro g reps hg
    refine ⟨#[g], ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp at hx
      subst hx
      exact hg
    · simp [makeSingleResult, allLt]
    · simp [makeSingleResult, sumInputCount]
    · intro hne; exact absurd rfl hne
  have herr : ∀ st reps,
      ∃ arr : Array OutputGroup,
        (∀ x ∈ arr.toList, x ∈ groups) ∧
        allLt arr.size (makeErrorResult st nTargetValue reps).selectedIndices ∧
        (makeErrorResult st nTargetValue reps).selectedInputCount =
          sumInputCount arr (makeErrorResult st nTargetValue reps).selectedIndices ∧
        ((makeErrorResult st nTargetValue reps).status ≠ .ok →
          (makeErrorResult st nTargetValue reps).selectedIndices = [] ∧
          (makeErrorResult st nTargetValue reps).selectedInputCount = 0) := by
    intro st reps
    refine ⟨#[], fun x hx => by simp at hx, trivial, rfl, fun _ => ⟨rfl, rfl⟩⟩
  cases hex : (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).exactMatch with
  | some g => exact hsingle g 0 (hexMem g hex)
  | none =>
    dsimp only
    split
    · refine ⟨(partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable.toArray,
        fun x hx => happMem x (by simpa using hx),
        allLt_range _, rfl, fun hne => absurd rfl hne⟩
    · split
      · cases hll : (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).lowestLarger with
        | none => exact herr _ 0
        | some ll => exact hsingle ll 0 (hllMem ll hll)
      · have hsortedMem : ∀ x ∈ (srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray.toList, x ∈ groups := by
          intro x hx
          have hx' : x ∈ srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable := by simpa using hx
          exact happMem x ((hsrt bnbCmp _).1.mem_iff.mp hx')
        have htail : ∀ (stFinal : ApproxState) (totalReps : Nat),
            let sortedArr := (srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray
            let res := match (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).lowestLarger with
              | some ll =>
                if (stFinal.nBest != nTargetValue && stFinal.nBest < nTargetValue + changeTarget) ||
                    ll.selectionAmount ≤ stFinal.nBest then
                  makeSingleResult ll nTargetValue totalReps
                else
                  let chosen := selectedFromMask sortedArr stFinal.vfBest
                  let chosenWt := sumWeight sortedArr chosen
                  if chosenWt > maxSelectionWeight then
                    makeSingleResult ll nTargetValue totalReps
                  else
                    makeListResult sortedArr chosen nTargetValue totalReps
              | none =>
                let chosen := selectedFromMask sortedArr stFinal.vfBest
                let chosenWt := sumWeight sortedArr chosen
                if chosenWt > maxSelectionWeight then
                  makeErrorResult .errMaxWeight nTargetValue totalReps
                else
                  makeListResult sortedArr chosen nTargetValue totalReps
            ∃ arr : Array OutputGroup,
              (∀ g ∈ arr.toList, g ∈ groups) ∧
              allLt arr.size res.selectedIndices ∧
              res.selectedInputCount = sumInputCount arr res.selectedIndices ∧
              (res.status ≠ .ok → res.selectedIndices = [] ∧ res.selectedInputCount = 0) := by
          intro stFinal totalReps
          dsimp only
          cases hll : (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).lowestLarger with
          | some ll =>
            dsimp only
            by_cases hc1 : ((stFinal.nBest != nTargetValue && decide (stFinal.nBest < nTargetValue + changeTarget)) ||
                decide (ll.selectionAmount ≤ stFinal.nBest)) = true
            · simp only [hc1, ↓reduceIte]
              exact hsingle ll totalReps (hllMem ll hll)
            · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
              by_cases hc2 : sumWeight
                  (srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray
                  (selectedFromMask
                    (srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray
                    stFinal.vfBest) > maxSelectionWeight
              · simp only [hc2, ↓reduceIte]
                exact hsingle ll totalReps (hllMem ll hll)
              · simp only [hc2, ↓reduceIte]
                refine ⟨(srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray,
                  hsortedMem, selectedFromMask_allLt _ _, rfl, fun hne => absurd rfl hne⟩
          | none =>
            dsimp only
            by_cases hc2 : sumWeight
                (srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray
                (selectedFromMask
                  (srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray
                  stFinal.vfBest) > maxSelectionWeight
            · simp only [hc2, ↓reduceIte]
              exact herr .errMaxWeight totalReps
            · simp only [hc2, ↓reduceIte]
              refine ⟨(srt bnbCmp (partitionGroups nTargetValue changeTarget maxSelectionWeight groups initP).applicable).toArray,
                hsortedMem, selectedFromMask_allLt _ _, rfl, fun hne => absurd rfl hne⟩
        exact htail _ _

theorem knapsack_with_selectedInputCount_ge_length {srt : GroupSorter} (hsrt : ValidSorter srt)
    (groups : List OutputGroup) (nTargetValue changeTarget maxSelectionWeight : Int)
    (randOracle : Nat → Nat → Bool := detRandOracle 1)
    (iterations : Nat := KNAPSACK_ITERATIONS)
    (hcnt : ∀ g ∈ groups, g.inputCount ≥ 1) :
    let res := knapsackSolverWith srt groups nTargetValue changeTarget maxSelectionWeight randOracle iterations
    res.selectedIndices.length ≤ res.selectedInputCount := by
  obtain ⟨arr, hmem, hall, hsum, _⟩ :=
    knapsack_with_selectedInputCount hsrt groups nTargetValue changeTarget maxSelectionWeight randOracle iterations
  dsimp only
  rw [hsum]
  apply sumInputCount_ge_length
  intro i hi
  have hlt : i < arr.size := mem_lt_of_allLt hall i hi
  have hget : arr[i]! = arr[i] := getElem!_pos arr i hlt
  rw [hget]
  exact hcnt _ (hmem _ (Array.mem_toList_iff.mpr (Array.getElem_mem hlt)))

theorem bnb_vs_cg_betterThan_tie (srtA srtB : GroupSorter) (utxoPool : List OutputGroup)
    (selectionTarget costOfChange changeTarget maxSelectionWeight : Int)
    (totalTries : Nat := TOTAL_TRIES) (w : Int) :
    let resA := selectCoinsBnBWith srtA utxoPool selectionTarget costOfChange maxSelectionWeight totalTries
    let resB := coinGrinderWith srtB utxoPool selectionTarget changeTarget maxSelectionWeight totalTries
    resA.betterThan resB w w =
      decide (sumInputCount (srtA bnbCmp utxoPool).toArray resA.selectedIndices >
              sumInputCount (srtB cgCmp utxoPool).toArray resB.selectedIndices) := by
  dsimp only
  rw [betterThan_tie_prefers_more_inputs]
  rw [bnb_with_selectedInputCount srtA utxoPool selectionTarget costOfChange maxSelectionWeight totalTries]
  rw [cg_with_selectedInputCount srtB utxoPool selectionTarget changeTarget maxSelectionWeight totalTries]

end CoinSelection
