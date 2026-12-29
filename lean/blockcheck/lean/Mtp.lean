import BlockTypes

namespace BlockCheck

/-- Number of ancestor blocks considered for Median Time Past (`CBlockIndex::nMedianTimeSpan`). -/
def nMedianTimeSpan : Nat := 11

/-- Insert an integer into an ascending-sorted list while preserving order. -/
def insertSorted (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Simple insertion sort into ascending order. -/
def insertionSort : List Int → List Int
  | [] => []
  | x :: xs => insertSorted x (insertionSort xs)

/-- Bitcoin Core `CBlockIndex::GetMedianTimePast` (`src/chain.h`).
    Takes up to `nMedianTimeSpan = 11` timestamps starting from the newest ancestor,
    sorts them ascending, and returns the element at index `count / 2` (or `0` if empty). -/
def getMedianTimePast (ancestorsNewestFirst : List Int) : Int :=
  let window := ancestorsNewestFirst.take nMedianTimeSpan
  let sorted := insertionSort window
  sorted.getD (sorted.length / 2) 0

private theorem insertSorted_perm (x : Int) (l : List Int) :
    (insertSorted x l).Perm (x :: l) := by
  induction l with
  | nil =>
    exact List.Perm.refl [x]
  | cons y ys ih =>
    simp only [insertSorted]
    split
    · exact List.Perm.refl (x :: y :: ys)
    · exact List.Perm.trans (List.Perm.cons y ih) (List.Perm.swap x y ys)

/-- `insertionSort l` is a permutation of `l`. -/
theorem insertionSort_perm (l : List Int) :
    (insertionSort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl []
  | cons x xs ih =>
    exact List.Perm.trans (insertSorted_perm x (insertionSort xs)) (List.Perm.cons x ih)

/-- `insertionSort` preserves list length. -/
theorem insertionSort_length (l : List Int) :
    (insertionSort l).length = l.length :=
  (insertionSort_perm l).length_eq

private theorem insertSorted_pairwise (x : Int) (l : List Int) (h : l.Pairwise (· ≤ ·)) :
    (insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil =>
    exact List.Pairwise.cons (by simp) List.Pairwise.nil
  | cons y ys ih =>
    simp only [insertSorted]
    have hy : ∀ z ∈ ys, y ≤ z := (List.pairwise_cons.mp h).1
    have hys : ys.Pairwise (· ≤ ·) := (List.pairwise_cons.mp h).2
    split
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy
      · exact Int.le_trans hxy (hy z hz)
    · rename_i hxy
      refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      have hz' : z ∈ x :: ys := (insertSorted_perm x ys).mem_iff.mp hz
      simp only [List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · omega
      · exact hy z hz'

/-- `insertionSort l` is sorted in non-decreasing (`≤`) order. -/
theorem insertionSort_pairwise (l : List Int) :
    (insertionSort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertSorted_pairwise x (insertionSort xs) ih

private theorem pairwise_getElem_le {l : List Int} (h : l.Pairwise (· ≤ ·))
    {i j : Nat} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i] ≤ l[j] := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Int.le_refl _
  · exact List.pairwise_iff_getElem.mp h i j hi hj hlt

/-- Ancestors older than 11 blocks never affect `getMedianTimePast`. -/
theorem mtp_window_bounded_11 (xs : List Int) :
    getMedianTimePast xs = getMedianTimePast (xs.take 11) := by
  simp [getMedianTimePast, nMedianTimeSpan, List.take_take]

/-- The Median Time Past of a single block is that block's timestamp. -/
theorem mtp_single (t : Int) :
    getMedianTimePast [t] = t := by
  simp [getMedianTimePast, nMedianTimeSpan, insertionSort, insertSorted]

/-- For any non-empty ancestor list, `getMedianTimePast xs` is one of the timestamps in `xs.take 11`. -/
theorem mtp_mem_of_nonempty (xs : List Int) (hNe : xs ≠ []) :
    getMedianTimePast xs ∈ xs.take 11 := by
  simp only [getMedianTimePast, nMedianTimeSpan]
  let window := xs.take 11
  let sorted := insertionSort window
  have hWinPos : 0 < window.length := by
    cases xs with
    | nil => contradiction
    | cons _ _ => simp [window]
  have hLen : sorted.length = window.length := insertionSort_length window
  have hMidLt : sorted.length / 2 < sorted.length := by omega
  have hGetD : sorted.getD (sorted.length / 2) 0 = sorted[sorted.length / 2] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hMidLt]
  change sorted.getD (sorted.length / 2) 0 ∈ window
  rw [hGetD]
  exact (insertionSort_perm window).mem_iff.mp (List.getElem_mem hMidLt)

/-- If all timestamps in the 11-block window lie within `[lo, hi]`, then so does `getMedianTimePast`. -/
theorem mtp_bounds (xs : List Int) (lo hi : Int)
    (hNe : xs ≠ [])
    (hBounds : ∀ t ∈ xs.take 11, lo ≤ t ∧ t ≤ hi) :
    lo ≤ getMedianTimePast xs ∧ getMedianTimePast xs ≤ hi :=
  hBounds (getMedianTimePast xs) (mtp_mem_of_nonempty xs hNe)

private theorem filter_length_eq_length_of_forall {α : Type} (p : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = true) :
    (l.filter p).length = l.length := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have ha : p a = true := h a (by simp)
    have has : ∀ x ∈ as, p x = true := fun x hx => h x (by simp [hx])
    simp [List.filter, ha, ih has]

/-- BIP 113 median majority theorem: if `blockTime > getMedianTimePast xs` (with `xs ≠ []`),
    then at least `(count / 2) + 1` of the last `count = (xs.take 11).length` blocks
    have timestamp strictly less than `blockTime`. -/
theorem mtp_strict_time_check (xs : List Int) (blockTime : Int)
    (hNe : xs ≠ [])
    (hGt : blockTime > getMedianTimePast xs) :
    ((xs.take 11).filter (fun t => decide (t < blockTime))).length ≥
      (xs.take 11).length / 2 + 1 := by
  let window := xs.take 11
  let sorted := insertionSort window
  have hWinPos : 0 < window.length := by
    cases xs with
    | nil => contradiction
    | cons _ _ => simp [window]
  have hPerm : sorted.Perm window := insertionSort_perm window
  have hLen : sorted.length = window.length := hPerm.length_eq
  have hSorted : sorted.Pairwise (· ≤ ·) := insertionSort_pairwise window
  let mid := sorted.length / 2
  have hMidLt : mid < sorted.length := by omega
  have hMtpEq : getMedianTimePast xs = sorted[mid] := by
    change sorted.getD mid 0 = sorted[mid]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hMidLt]
  have hMidLtTime : sorted[mid] < blockTime := by
    rw [hMtpEq] at hGt
    omega
  let p : Int → Bool := fun t => decide (t < blockTime)
  have hPermFilter : (sorted.filter p).length = (window.filter p).length :=
    (hPerm.filter p).length_eq
  change (window.filter p).length ≥ window.length / 2 + 1
  rw [← hPermFilter]
  have hFilterSplit : (sorted.filter p).length =
      ((sorted.take (mid + 1)).filter p).length + ((sorted.drop (mid + 1)).filter p).length := by
    rw [← List.length_append, ← List.filter_append, List.take_append_drop]
  have hTakeAll : ∀ t ∈ sorted.take (mid + 1), p t = true := by
    intro t ht
    rw [List.mem_iff_getElem] at ht
    rcases ht with ⟨i, hi, rfl⟩
    have hiTake : i < mid + 1 := by
      have : (sorted.take (mid + 1)).length = mid + 1 := by
        rw [List.length_take]
        omega
      omega
    have hiSorted : i < sorted.length := by omega
    rw [List.getElem_take]
    have hLe : sorted[i] ≤ sorted[mid] := pairwise_getElem_le hSorted hiSorted hMidLt (by omega)
    simp only [p, decide_eq_true_eq]
    omega
  have hTakeLen : ((sorted.take (mid + 1)).filter p).length = mid + 1 := by
    rw [filter_length_eq_length_of_forall p _ hTakeAll, List.length_take]
    omega
  omega

end BlockCheck
