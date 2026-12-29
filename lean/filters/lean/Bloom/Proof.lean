import Bloom.Core

namespace BloomProof

open BloomCore

def bitSet (v : Array UInt8) (n : UInt32) : Prop := (v.getD (n >>> 3).toNat 0 &&& bitMask n) ≠ 0

theorem shift_ne : ∀ j : UInt8, j < 8 → (1 : UInt8) <<< j ≠ 0 := by decide +kernel

theorem mask_ne (n : UInt32) : bitMask n ≠ 0 := by
  apply shift_ne
  rw [UInt8.lt_iff_toNat_lt, UInt32.toNat_toUInt8, UInt32.toNat_and]
  have := Nat.and_le_left (n := (7 : UInt32).toNat) (m := n.toNat)
  simp only [show (7 : UInt32).toNat = 7 from rfl] at this ⊢
  show (7 &&& n.toNat) % 256 < 8
  omega

theorem toNat_ne_zero (a : UInt8) : a ≠ 0 ↔ a.toNat ≠ 0 := by
  constructor
  · intro h e
    exact h (UInt8.toNat_inj.mp (by rw [e]; rfl))
  · intro h e
    exact h (by rw [e]; rfl)

theorem or_and_self_ne (a m : UInt8) (hm : m ≠ 0) : (a ||| m) &&& m ≠ 0 := by
  rw [toNat_ne_zero] at hm ⊢
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hm
  intro e
  rw [UInt8.toNat_and, UInt8.toNat_or] at e
  have := congrArg (fun x => Nat.testBit x i) e
  simp [Nat.testBit_and, Nat.testBit_or, hi] at this

theorem or_mono (a b m : UInt8) (h : a &&& m ≠ 0) : (a ||| b) &&& m ≠ 0 := by
  rw [toNat_ne_zero, UInt8.toNat_and] at h ⊢
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and] at hi
  intro e
  rw [UInt8.toNat_or] at e
  have := congrArg (fun x => Nat.testBit x i) e
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at this
  simp only [Bool.and_eq_true] at hi
  rw [hi.1, hi.2] at this
  simp at this

theorem hash_congr (f g : CBloomFilter) (hs : f.vData.size = g.vData.size) (ht : f.nTweak = g.nTweak) :
    f.Hash = g.Hash := by
  funext n k
  simp only [CBloomFilter.Hash, hs, ht]

theorem hash_idx (f : CBloomFilter) (n : UInt32) (k : List UInt8) (hs : 0 < f.vData.size) :
    ((f.Hash n k) >>> 3).toNat < f.vData.size := by
  unfold CBloomFilter.Hash
  generalize (MurmurCore.MurmurHash3 (n * 0xFBA4C795 + f.nTweak) k).toNat = m
  have hlt : m % (f.vData.size * 8) < f.vData.size * 8 := Nat.mod_lt _ (by omega)
  rw [UInt32.toNat_shiftRight, UInt32.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  simp only [show (3 : UInt32).toNat % 32 = 3 from rfl]
  have : m % (f.vData.size * 8) % 2 ^ 32 ≤ m % (f.vData.size * 8) := Nat.mod_le _ _
  omega

theorem getD_modify (v : Array UInt8) (i j : Nat) (g : UInt8 → UInt8) :
    (v.modify i g).getD j 0 = if i = j ∧ j < v.size then g (v.getD j 0) else v.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h1 : i = j
  · by_cases h2 : j < v.size
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

theorem bitSet_modify_self (v : Array UInt8) (n : UInt32) (h : (n >>> 3).toNat < v.size) :
    bitSet (v.modify (n >>> 3).toNat (· ||| bitMask n)) n := by
  unfold bitSet
  rw [getD_modify, ite_eq_left ⟨rfl, h⟩]
  exact or_and_self_ne _ _ (mask_ne n)

theorem bitSet_modify_mono (v : Array UInt8) (i : Nat) (b : UInt8) (m : UInt32) (h : bitSet v m) :
    bitSet (v.modify i (· ||| b)) m := by
  unfold bitSet at h ⊢
  rw [getD_modify]
  split
  · exact or_mono _ _ _ h
  · exact h

def step (f : CBloomFilter) (vKey : List UInt8) (vData : Array UInt8) (i : Nat) : Array UInt8 :=
  vData.modify ((f.Hash (UInt32.ofNat i) vKey) >>> 3).toNat (· ||| bitMask (f.Hash (UInt32.ofNat i) vKey))

theorem fold_props (f : CBloomFilter) (vKey : List UInt8) (hs : 0 < f.vData.size) (l : List Nat) :
    ∀ (v : Array UInt8), v.size = f.vData.size →
    (l.foldl (step f vKey) v).size = v.size ∧
    (∀ m, bitSet v m → bitSet (l.foldl (step f vKey) v) m) ∧
    (∀ i ∈ l, bitSet (l.foldl (step f vKey) v) (f.Hash (UInt32.ofNat i) vKey)) := by
  induction l with
  | nil => intro v _; exact ⟨rfl, fun _ h => h, fun _ h => by cases h⟩
  | cons i l ih =>
    intro v hv
    have hs1 : (step f vKey v i).size = v.size := Array.size_modify
    obtain ⟨h1, h4, h5⟩ := ih (step f vKey v i) (by omega)
    simp only [List.foldl_cons]
    refine ⟨h1.trans hs1, fun m hm => h4 m (bitSet_modify_mono _ _ _ _ hm), ?_⟩
    intro j hj
    rw [List.mem_cons] at hj
    rcases hj with e | hj
    · rw [e]
      apply h4
      exact bitSet_modify_self _ _ (by rw [hv]; exact hash_idx f _ vKey hs)
    · exact h5 j hj

theorem insert_eq (f : CBloomFilter) (vKey : List UInt8) (he : f.vData.isEmpty = false) :
    f.insert vKey = { f with vData := (List.range f.nHashFuncs.toNat).foldl (step f vKey) f.vData } := by
  unfold CBloomFilter.insert
  rw [he]
  rfl

theorem contains_iff (f : CBloomFilter) (k : List UInt8) (hs : 0 < f.vData.size) :
    f.contains k = true ↔ ∀ i < f.nHashFuncs.toNat, bitSet f.vData (f.Hash (UInt32.ofNat i) k) := by
  unfold CBloomFilter.contains
  have hne : f.vData.isEmpty = false := by
    cases h : f.vData.isEmpty with
    | false => rfl
    | true =>
      have := Array.isEmpty_iff_size_eq_zero.mp h
      omega
  rw [hne]
  simp [List.all_eq_true, bitSet]

theorem CBloomFilter_contains_insert (f : CBloomFilter) (vKey : List UInt8) :
    (f.insert vKey).contains vKey = true := by
  by_cases he : f.vData.isEmpty
  · simp [CBloomFilter.insert, CBloomFilter.contains, he]
  · have hs : 0 < f.vData.size := by
      simp only [Array.isEmpty_iff_size_eq_zero] at he
      omega
    obtain ⟨h1, _, h5⟩ := fold_props f vKey hs (List.range f.nHashFuncs.toNat) f.vData rfl
    rw [insert_eq f vKey (by simpa using he)]
    rw [contains_iff _ _ (Nat.lt_of_lt_of_eq hs h1.symm)]
    have hh : ({ f with vData := (List.range f.nHashFuncs.toNat).foldl (step f vKey) f.vData } : CBloomFilter).Hash
        = f.Hash := hash_congr _ _ h1 rfl
    rw [hh]
    intro i hi'
    exact h5 i (List.mem_range.mpr hi')

theorem CBloomFilter_contains_mono (f : CBloomFilter) (k k' : List UInt8) (h : f.contains k = true) :
    (f.insert k').contains k = true := by
  by_cases he : f.vData.isEmpty
  · simp [CBloomFilter.insert, he, h]
  · have hs : 0 < f.vData.size := by
      simp only [Array.isEmpty_iff_size_eq_zero] at he
      omega
    obtain ⟨h1, h4, _⟩ := fold_props f k' hs (List.range f.nHashFuncs.toNat) f.vData rfl
    rw [contains_iff _ _ hs] at h
    rw [insert_eq f k' (by simpa using he)]
    rw [contains_iff _ _ (Nat.lt_of_lt_of_eq hs h1.symm)]
    have hh : ({ f with vData := (List.range f.nHashFuncs.toNat).foldl (step f k') f.vData } : CBloomFilter).Hash
        = f.Hash := hash_congr _ _ h1 rfl
    rw [hh]
    intro i hi'
    exact h4 _ (h i hi')

theorem CBloomFilter_no_false_negatives (f : CBloomFilter) (vKey : List UInt8) (later : List (List UInt8)) :
    (later.foldl CBloomFilter.insert (f.insert vKey)).contains vKey = true := by
  induction later generalizing f with
  | nil => exact CBloomFilter_contains_insert f vKey
  | cons k ks ih =>
    rw [List.foldl_cons]
    have := ih (f.insert vKey |>.insert k)
    clear ih
    revert this
    generalize hg : (f.insert vKey).insert k = g
    intro _
    have key : g.contains vKey = true := by
      rw [← hg]
      exact CBloomFilter_contains_mono _ _ _ (CBloomFilter_contains_insert f vKey)
    exact fold_keeps ks g vKey key
where
  fold_keeps : ∀ (ks : List (List UInt8)) (g : CBloomFilter) (k : List UInt8), g.contains k = true →
      (ks.foldl CBloomFilter.insert g).contains k = true
    | [], _, _, h => h
    | k' :: ks, g, k, h => fold_keeps ks _ k (CBloomFilter_contains_mono g k k' h)

theorem CBloomFilter_contains_insertOutPoint (f : CBloomFilter) (hash : List UInt8) (n : UInt32) :
    (f.insertOutPoint hash n).containsOutPoint hash n = true :=
  CBloomFilter_contains_insert f _

theorem CBloomFilter_IsWithinSizeConstraints_iff (f : CBloomFilter) :
    f.IsWithinSizeConstraints = true ↔ f.vData.size ≤ 36000 ∧ f.nHashFuncs.toNat ≤ 50 := by
  unfold CBloomFilter.IsWithinSizeConstraints MAX_BLOOM_FILTER_SIZE MAX_HASH_FUNCS
  rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, UInt32.le_iff_toNat_le]
  exact Iff.rfl

theorem CBloomFilter_new_within (nElements : UInt32) (rateIsZero : Bool) (scaledFloor : Nat)
    (hashFuncsTrunc nTweak : UInt32) (nFlags : UInt8) :
    (CBloomFilter.new nElements rateIsZero scaledFloor hashFuncsTrunc nTweak nFlags).IsWithinSizeConstraints = true := by
  rw [CBloomFilter_IsWithinSizeConstraints_iff]
  constructor
  · simp only [CBloomFilter.new, Array.size_replicate, BloomFilterSize, MAX_BLOOM_FILTER_SIZE]
    split
    · omega
    · split
      · omega
      · have := Nat.min_le_right scaledFloor (36000 * 8)
        omega
  · simp only [CBloomFilter.new, MAX_HASH_FUNCS]
    split
    · simp
    · rw [UInt32.min_def]
      split
      · rename_i h
        exact UInt32.le_iff_toNat_le.mp h
      · exact Nat.le_refl _

theorem CBloomFilter_new_zero (rateIsZero : Bool) (scaledFloor : Nat) (hashFuncsTrunc nTweak : UInt32) (nFlags : UInt8)
    (vKey : List UInt8) :
    let f := CBloomFilter.new 0 rateIsZero scaledFloor hashFuncsTrunc nTweak nFlags
    f.vData.size = 0 ∧ f.nHashFuncs = 0 ∧ f.contains vKey = true ∧ f.insert vKey = f := by
  simp [CBloomFilter.new, BloomFilterSize, CBloomFilter.contains, CBloomFilter.insert]

end BloomProof
