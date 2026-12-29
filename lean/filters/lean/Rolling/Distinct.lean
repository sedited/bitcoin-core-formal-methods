import Rolling.Core

namespace RollingDistinct

open RollingCore

def distinctSince (keys : List (List UInt8)) (j : Nat) : Nat :=
  ((keys.drop (j + 1)).filter (· ≠ keys.getD j [])).eraseDups.length

def DistinctWindow (ins : CRollingBloomFilter → List UInt8 → CRollingBloomFilter) (nElements : UInt32) : Prop :=
  ∀ (roundedHashFuncs : Int) (nFilterBits randTweak : UInt32) (keys : List (List UInt8)) (j : Nat),
    1 ≤ nElements.toNat → 1 ≤ nFilterBits.toNat → j < keys.length →
    distinctSince keys j ≤ CeilDiv nElements.toNat 2 →
    (keys.foldl ins (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak)).contains
      (keys.getD j []) = true

def repeatKeys : List (List UInt8) := [[1], [2], [2], [2], [2], [2], [2]]

theorem repeatKeys_distinctSince : distinctSince repeatKeys 0 = 1 := by
  decide

theorem CRollingBloomFilter_repeat_evicts :
    (repeatKeys.foldl CRollingBloomFilter.insert (CRollingBloomFilter.new 4 1 1 0)).contains [1] = false := by
  decide +kernel

theorem CRollingBloomFilter_not_distinct_window : ¬ DistinctWindow CRollingBloomFilter.insert 4 := by
  intro h
  have := h 1 1 0 repeatKeys 0 (by decide) (by decide) (by decide) (by rw [repeatKeys_distinctSince]; decide)
  rw [show repeatKeys.getD 0 [] = [1] from rfl, CRollingBloomFilter_repeat_evicts] at this
  exact Bool.false_ne_true this

def repeatKeys2 : List (List UInt8) := [[1], [2], [2], [2]]

theorem repeatKeys2_distinctSince : distinctSince repeatKeys2 0 = 1 := by
  decide

theorem CRollingBloomFilter_repeat_evicts2 :
    (repeatKeys2.foldl CRollingBloomFilter.insert (CRollingBloomFilter.new 2 1 1 0)).contains [1] = false := by
  decide +kernel

theorem CRollingBloomFilter_not_distinct_window2 : ¬ DistinctWindow CRollingBloomFilter.insert 2 := by
  intro h
  have := h 1 1 0 repeatKeys2 0 (by decide) (by decide) (by decide) (by rw [repeatKeys2_distinctSince]; decide)
  rw [show repeatKeys2.getD 0 [] = [1] from rfl, CRollingBloomFilter_repeat_evicts2] at this
  exact Bool.false_ne_true this

end RollingDistinct
