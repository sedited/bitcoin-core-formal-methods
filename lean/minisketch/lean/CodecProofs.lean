import GF2Proofs
import Codec

namespace Minisketch

private theorem addToOddSyndromesList_length (bits : Nat) (mod sqr : UInt64) :
    ∀ xs cur, (addToOddSyndromesList bits mod sqr xs cur).length = xs.length
  | [], _ => rfl
  | _ :: xs, cur => by
    simp [addToOddSyndromesList, addToOddSyndromesList_length bits mod sqr xs]

theorem addToOddSyndromes_size (bits : Nat) (mod : UInt64) (os : Array UInt64) (x : UInt64) :
    (addToOddSyndromes bits mod os x).size = os.size := by
  unfold addToOddSyndromes
  simp [addToOddSyndromesList_length]

private theorem addToOddSyndromesList_zero (bits : Nat) (mod sqr : UInt64) :
    ∀ xs, addToOddSyndromesList bits mod sqr xs 0 = xs
  | [] => rfl
  | x :: xs => by
    simp [addToOddSyndromesList, gfMul_zero_left, addToOddSyndromesList_zero bits mod sqr xs]

theorem addToOddSyndromes_zero (bits : Nat) (mod : UInt64) (os : Array UInt64) :
    addToOddSyndromes bits mod os 0 = os := by
  unfold addToOddSyndromes
  simp [fromUint64_zero, addToOddSyndromesList_zero]

private theorem addToOddSyndromesList_comm (bits : Nat) (mod sq1 sq2 : UInt64) :
    ∀ xs c1 c2,
      addToOddSyndromesList bits mod sq2 (addToOddSyndromesList bits mod sq1 xs c1) c2 =
        addToOddSyndromesList bits mod sq1 (addToOddSyndromesList bits mod sq2 xs c2) c1
  | [], _, _ => rfl
  | s :: xs, c1, c2 => by
    simp only [addToOddSyndromesList]
    congr 1
    · rw [UInt64.xor_assoc, UInt64.xor_comm c1 c2, ← UInt64.xor_assoc]
    · exact addToOddSyndromesList_comm bits mod sq1 sq2 xs _ _

private theorem addToOddSyndromesList_cancel (bits : Nat) (mod sq : UInt64) :
    ∀ xs c, addToOddSyndromesList bits mod sq (addToOddSyndromesList bits mod sq xs c) c = xs
  | [], _ => rfl
  | s :: xs, c => by
    simp only [addToOddSyndromesList]
    congr 1
    · rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
    · exact addToOddSyndromesList_cancel bits mod sq xs _

theorem addToOddSyndromes_comm (bits : Nat) (mod : UInt64) (os : Array UInt64) (x y : UInt64) :
    addToOddSyndromes bits mod (addToOddSyndromes bits mod os x) y =
      addToOddSyndromes bits mod (addToOddSyndromes bits mod os y) x := by
  unfold addToOddSyndromes
  dsimp only
  congr 1
  exact addToOddSyndromesList_comm bits mod _ _ os.toList _ _

theorem addToOddSyndromes_cancel (bits : Nat) (mod : UInt64) (os : Array UInt64) (x : UInt64) :
    addToOddSyndromes bits mod (addToOddSyndromes bits mod os x) x = os := by
  unfold addToOddSyndromes
  dsimp only
  simp only [addToOddSyndromesList_cancel, Array.toArray_toList]

theorem addUint64_zero (s : Sketch) : addUint64 s 0 = s := by
  cases s with
  | mk bits mod syndromes =>
    unfold addUint64
    simp [addToOddSyndromes_zero]

theorem addUint64_masked_zero (s : Sketch) (x : UInt64) (hx : fromUint64 s.bits x = 0) :
    addUint64 s x = s := by
  cases s with
  | mk bits mod syndromes =>
    unfold addUint64 addToOddSyndromes
    dsimp only at hx ⊢
    simp [hx, addToOddSyndromesList_zero]

theorem addUint64_comm (s : Sketch) (x y : UInt64) :
    addUint64 (addUint64 s x) y = addUint64 (addUint64 s y) x := by
  cases s with
  | mk bits mod syndromes =>
    unfold addUint64
    dsimp only
    congr 1
    exact addToOddSyndromes_comm bits mod syndromes x y

theorem addUint64_cancel (s : Sketch) (x : UInt64) :
    addUint64 (addUint64 s x) x = s := by
  cases s with
  | mk bits mod syndromes =>
    unfold addUint64
    dsimp only
    congr 1
    exact addToOddSyndromes_cancel bits mod syndromes x

private theorem addToOddSyndromesList_xor (bits : Nat) (mod sq : UInt64) :
    ∀ xs ys c, xs.length = ys.length →
      addToOddSyndromesList bits mod sq (List.zipWith (· ^^^ ·) xs ys) c =
        List.zipWith (· ^^^ ·) (addToOddSyndromesList bits mod sq xs c) ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, c, hlen => by
    simp only [List.zipWith_cons_cons, addToOddSyndromesList]
    congr 1
    · rw [UInt64.xor_assoc, UInt64.xor_comm y c, ← UInt64.xor_assoc]
    · exact addToOddSyndromesList_xor bits mod sq xs ys _ (Nat.succ.inj hlen)

private theorem xorArrays_toList (a b : Array UInt64) :
    (xorArrays a b).toList = List.zipWith (· ^^^ ·) a.toList b.toList := by
  apply List.ext_getElem
  · simp [xorArrays]
  · intro i hi1 hi2
    simp [xorArrays]

theorem addToOddSyndromes_xor_linear (bits : Nat) (mod : UInt64) (a b : Array UInt64) (x : UInt64)
    (hlen : a.size = b.size) :
    addToOddSyndromes bits mod (xorArrays a b) x = xorArrays (addToOddSyndromes bits mod a x) b := by
  apply Array.toList_inj.mp
  unfold addToOddSyndromes
  dsimp only
  rw [List.toList_toArray, xorArrays_toList, xorArrays_toList, List.toList_toArray]
  exact addToOddSyndromesList_xor bits mod _ a.toList b.toList _ (by simpa using hlen)

private theorem addToOddSyndromesList_masked (bits : Nat) (mod sq : UInt64) (h : ValidField bits mod) :
    ∀ xs c,
      (∀ s ∈ xs, s &&& fieldMask bits = s) →
      c &&& fieldMask bits = c →
      ∀ s ∈ addToOddSyndromesList bits mod sq xs c, s &&& fieldMask bits = s
  | [], _, _, _, _, hs => by simp [addToOddSyndromesList] at hs
  | x :: xs, c, hxs, hc, s, hs => by
    simp only [addToOddSyndromesList, List.mem_cons] at hs
    rcases hs with rfl | hmem
    · have hx := fromUint64_xor bits x c
      unfold fromUint64 at hx
      rw [hx, hxs x (List.mem_cons_self ..), hc]
    · exact addToOddSyndromesList_masked bits mod sq h xs (gfMul bits mod c sq)
        (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        (gfMul_masked bits mod c sq h) s hmem

theorem addUint64_preserves_masked (s : Sketch) (x : UInt64) (h : ValidField s.bits s.mod)
    (hmask : ∀ i (hi : i < s.syndromes.size), s.syndromes[i]'hi &&& fieldMask s.bits = s.syndromes[i]'hi) :
    ∀ i (hi : i < (addUint64 s x).syndromes.size),
      (addUint64 s x).syndromes[i]'hi &&& fieldMask s.bits = (addUint64 s x).syndromes[i]'hi := by
  intro i hi
  have hmem : (addUint64 s x).syndromes[i]'hi ∈ (addUint64 s x).syndromes.toList :=
    Array.getElem_mem_toList hi
  have hlist : (addUint64 s x).syndromes.toList =
      addToOddSyndromesList s.bits s.mod (gfSqr s.bits s.mod (fromUint64 s.bits x)) s.syndromes.toList
        (fromUint64 s.bits x) := by
    simp [addUint64, addToOddSyndromes]
  rw [hlist] at hmem
  exact addToOddSyndromesList_masked s.bits s.mod _ h s.syndromes.toList (fromUint64 s.bits x)
    (fun y hy => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
      simpa using hmask j (by simpa using hj))
    (by unfold fromUint64; rw [UInt64.and_assoc, UInt64.and_self])
    _ hmem

theorem xorArrays_comm (a b : Array UInt64) : xorArrays a b = xorArrays b a := by
  apply Array.ext
  · simp [xorArrays, Nat.min_comm]
  · intro i h1 h2
    simp only [xorArrays, Array.getElem_ofFn]
    exact UInt64.xor_comm _ _

theorem xorArrays_assoc (a b c : Array UInt64) :
    xorArrays (xorArrays a b) c = xorArrays a (xorArrays b c) := by
  apply Array.ext
  · simp [xorArrays, Nat.min_assoc]
  · intro i h1 h2
    simp only [xorArrays, Array.getElem_ofFn]
    exact UInt64.xor_assoc _ _ _

theorem xorArrays_self (a : Array UInt64) : xorArrays a a = Array.replicate a.size 0 := by
  apply Array.ext
  · simp [xorArrays]
  · intro i h1 h2
    simp [xorArrays, UInt64.xor_self]

theorem xorArrays_zero_right (a : Array UInt64) :
    xorArrays a (Array.replicate a.size 0) = a := by
  apply Array.ext
  · simp [xorArrays]
  · intro i h1 h2
    simp [xorArrays, UInt64.xor_zero]

theorem xorArrays_zero_left (a : Array UInt64) :
    xorArrays (Array.replicate a.size 0) a = a := by
  rw [xorArrays_comm, xorArrays_zero_right]

theorem merge_comm (s1 s2 : Sketch) (hb : s1.bits = s2.bits) (hm : s1.mod = s2.mod) :
    merge s1 s2 = merge s2 s1 := by
  cases s1; cases s2
  dsimp only at hb hm
  subst hb; subst hm
  simp [merge, xorArrays_comm]

theorem merge_self (s : Sketch) :
    merge s s = some (emptySketch s.bits s.mod s.syndromes.size) := by
  cases s
  simp [merge, emptySketch, xorArrays_self]

theorem merge_empty_right (s : Sketch) :
    merge s (emptySketch s.bits s.mod s.syndromes.size) = some s := by
  cases s
  simp [merge, emptySketch, xorArrays_zero_right]

theorem merge_empty_left (s : Sketch) :
    merge (emptySketch s.bits s.mod s.syndromes.size) s = some s := by
  cases s
  simp [merge, emptySketch, xorArrays_zero_left]

theorem merge_mismatch_bits (s1 s2 : Sketch) (hne : s1.bits ≠ s2.bits) :
    merge s1 s2 = none := by
  unfold merge
  have : (s1.bits != s2.bits) = true := by simp [hne]
  simp [this]

theorem merge_assoc (s1 s2 s3 m12 m23 : Sketch)
    (h12 : merge s1 s2 = some m12) (h23 : merge s2 s3 = some m23) :
    merge m12 s3 = merge s1 m23 := by
  unfold merge at h12 h23 ⊢
  split at h12 <;> try contradiction
  split at h23 <;> try contradiction
  cases h12; cases h23
  rename_i hne1 hne2
  have hb1 : s1.bits = s2.bits := by simp_all
  have hm1 : s1.mod = s2.mod := by simp_all
  have hb2 : s2.bits = s3.bits := by simp_all
  have hm2 : s2.mod = s3.mod := by simp_all
  simp [hb1, hm1, hb2, hm2, xorArrays_assoc]

theorem fromElements_size (bits : Nat) (mod : UInt64) (cap : Nat) (xs : List UInt64) :
    (fromElements bits mod cap xs).syndromes.size = cap := by
  suffices aux : ∀ (s : Sketch) (ys : List UInt64), (ys.foldl addUint64 s).syndromes.size = s.syndromes.size by
    simpa [fromElements, emptySketch] using aux (emptySketch bits mod cap) xs
  intro s ys
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    exact addToOddSyndromes_size s.bits s.mod s.syndromes y

theorem fromElements_bits_mod (bits : Nat) (mod : UInt64) (cap : Nat) (xs : List UInt64) :
    (fromElements bits mod cap xs).bits = bits ∧ (fromElements bits mod cap xs).mod = mod := by
  suffices aux : ∀ (s : Sketch) (ys : List UInt64),
      (ys.foldl addUint64 s).bits = s.bits ∧ (ys.foldl addUint64 s).mod = s.mod by
    simpa [fromElements, emptySketch] using aux (emptySketch bits mod cap) xs
  intro s ys
  induction ys generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact ih (addUint64 s y)

theorem fromElements_append (bits : Nat) (mod : UInt64) (cap : Nat) (A B : List UInt64) :
    fromElements bits mod cap (A ++ B) = B.foldl addUint64 (fromElements bits mod cap A) := by
  unfold fromElements
  exact List.foldl_append

private theorem merge_addUint64_right (s1 s2 m : Sketch) (x : UInt64)
    (hsz : s1.syndromes.size = s2.syndromes.size) (hm : merge s1 s2 = some m) :
    merge s1 (addUint64 s2 x) = some (addUint64 m x) := by
  cases s1 with | mk b1 m1 syn1 =>
  cases s2 with | mk b2 m2 syn2 =>
  unfold merge at hm ⊢
  dsimp only at hsz hm ⊢
  split at hm
  · contradiction
  · rename_i hne
    have hb : b1 = b2 := by simp_all
    have hmo : m1 = m2 := by simp_all
    subst hb; subst hmo
    cases hm
    simp only [addUint64, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    congr 1
    rw [xorArrays_comm syn1 (addToOddSyndromes b1 m1 syn2 x),
      ← addToOddSyndromes_xor_linear b1 m1 syn2 syn1 x hsz.symm,
      xorArrays_comm syn2 syn1]

private theorem merge_foldl_add (xs : List UInt64) :
    ∀ s1 s2 m, s1.syndromes.size = s2.syndromes.size →
      merge s1 s2 = some m →
      merge s1 (xs.foldl addUint64 s2) = some (xs.foldl addUint64 m)
  | s1, s2, m, hsz, hm => by
    induction xs generalizing s2 m with
    | nil => exact hm
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have h1 := merge_addUint64_right s1 s2 m x hsz hm
      have hsz' : s1.syndromes.size = (addUint64 s2 x).syndromes.size := by
        rw [hsz]; exact (addToOddSyndromes_size s2.bits s2.mod s2.syndromes x).symm
      exact ih (addUint64 s2 x) (addUint64 m x) hsz' h1

theorem merge_fromElements_hom (bits : Nat) (mod : UInt64) (cap : Nat) (A B : List UInt64) :
    merge (fromElements bits mod cap A) (fromElements bits mod cap B) =
      some (fromElements bits mod cap (A ++ B)) := by
  rw [fromElements_append]
  have hbm := fromElements_bits_mod bits mod cap A
  have hsz := fromElements_size bits mod cap A
  have hbase : merge (fromElements bits mod cap A) (emptySketch bits mod cap) =
      some (fromElements bits mod cap A) := by
    have h0 := merge_empty_right (fromElements bits mod cap A)
    rw [hbm.1, hbm.2, hsz] at h0
    exact h0
  have hsz0 : (fromElements bits mod cap A).syndromes.size = (emptySketch bits mod cap).syndromes.size := by
    simp [emptySketch, hsz]
  exact merge_foldl_add B (fromElements bits mod cap A) (emptySketch bits mod cap)
    (fromElements bits mod cap A) hsz0 hbase

theorem fromElements_cancel_pair (bits : Nat) (mod : UInt64) (cap : Nat)
    (xs ys : List UInt64) (x : UInt64) :
    fromElements bits mod cap (xs ++ [x, x] ++ ys) = fromElements bits mod cap (xs ++ ys) := by
  unfold fromElements
  simp [List.foldl_append, addUint64_cancel]

theorem fromElements_comm_list (bits : Nat) (mod : UInt64) (cap : Nat) (A B : List UInt64) :
    fromElements bits mod cap (A ++ B) = fromElements bits mod cap (B ++ A) := by
  have h1 := merge_fromElements_hom bits mod cap A B
  have h2 := merge_fromElements_hom bits mod cap B A
  have hbmA := fromElements_bits_mod bits mod cap A
  have hbmB := fromElements_bits_mod bits mod cap B
  rw [merge_comm _ _ (hbmA.1.trans hbmB.1.symm) (hbmA.2.trans hbmB.2.symm), h2] at h1
  exact Option.some.inj h1.symm

theorem merge_fromElements_common_cancel (bits : Nat) (mod : UInt64) (cap : Nat)
    (common diff : List UInt64) :
    merge (fromElements bits mod cap (common ++ diff)) (fromElements bits mod cap common) =
      some (fromElements bits mod cap diff) := by
  rw [merge_fromElements_hom]
  congr 1
  have hswap : fromElements bits mod cap ((common ++ diff) ++ common) =
      fromElements bits mod cap ((common ++ common) ++ diff) := by
    rw [fromElements_comm_list bits mod cap (common ++ diff) common, List.append_assoc]
  rw [hswap]
  have hself := merge_self (fromElements bits mod cap common)
  have hbm := fromElements_bits_mod bits mod cap common
  have hsz := fromElements_size bits mod cap common
  rw [hbm.1, hbm.2, hsz] at hself
  rw [merge_fromElements_hom] at hself
  have hcc : fromElements bits mod cap (common ++ common) = emptySketch bits mod cap :=
    Option.some.inj hself
  rw [fromElements_append, hcc]
  rfl

theorem serializedSize_formula (bits capacity : Nat) :
    serializedSize bits capacity = (bits * capacity + 7) / 8 := rfl

theorem serialize_size (s : Sketch) :
    (serialize s).size = serializedSize s.bits s.syndromes.size := by
  unfold serialize
  simp [ByteArray.size]

private theorem u8_getLsbD_of_bit (b : UInt8) (hb : b = 0 ∨ b = 1) (r : UInt8) (hr : r.toNat < 8) (i : Nat) (hi : i < 8) :
    (b <<< r).toBitVec.getLsbD i = (decide (i = r.toNat) && (b == 1)) := by
  rcases hb with rfl | rfl
  · simp
  · have h1 : ((1 : UInt8) == 1) = true := rfl
    rw [h1, Bool.and_true]
    have hr8 : r.toNat % 8 = r.toNat := Nat.mod_eq_of_lt hr
    have hsh : ((1 : UInt8) <<< r).toBitVec.getLsbD i =
        (decide (i < 8) && !decide (i < r.toNat) && (1 : BitVec 8).getLsbD (i - r.toNat)) := by
      simp [UInt8.toBitVec_shiftLeft, BitVec.getLsbD_shiftLeft, hr8]
    rw [hsh]
    by_cases heq : i = r.toNat
    · subst heq; simp [hi]
    · by_cases hlt : i < r.toNat
      · simp [hi, heq, hlt]
      · have hne : i - r.toNat ≠ 0 := by omega
        simp [hi, heq, hlt, BitVec.getLsbD_one, hne]

private theorem getSyndromeBit_zero_or_one (bits : Nat) (syndromes : Array UInt64) (pos : Nat) :
    getSyndromeBit bits syndromes pos = 0 ∨ getSyndromeBit bits syndromes pos = 1 := by
  unfold getSyndromeBit
  dsimp only
  split
  · exact Or.inl rfl
  · split
    · rename_i h
      let v := ((syndromes[pos / bits]'h) >>> (pos % bits).toUInt64) &&& 1
      have hlt : v.toNat < 2 := by
        have hv : v.toNat = (syndromes[pos / bits]'h >>> (pos % bits).toUInt64).toNat &&& 1 := by
          simp [v]
        rw [hv]
        have := Nat.and_one_is_mod (syndromes[pos / bits]'h >>> (pos % bits).toUInt64).toNat
        omega
      have hv01 : v.toUInt8.toNat < 2 := by
        rw [UInt64.toNat_toUInt8]
        omega
      have : v.toUInt8.toNat = 0 ∨ v.toUInt8.toNat = 1 := by omega
      rcases this with h0 | h1
      · left; exact UInt8.toNat_inj.mp h0
      · right; exact UInt8.toNat_inj.mp h1
    · exact Or.inl rfl

private theorem getSyndromeBit_eq_one_iff (bits : Nat) (hb1 : 1 ≤ bits) (hb64 : bits ≤ 64)
    (syndromes : Array UInt64) (pos : Nat) (hpos : pos < bits * syndromes.size) :
    (getSyndromeBit bits syndromes pos == 1) =
      (syndromes[pos / bits]'(Nat.div_lt_of_lt_mul (Nat.mul_comm bits syndromes.size ▸ hpos))).toBitVec.getLsbD (pos % bits) := by
  unfold getSyndromeBit
  dsimp only
  have hne : (bits == 0) = false := by simp; omega
  have hidx : pos / bits < syndromes.size := Nat.div_lt_of_lt_mul (Nat.mul_comm bits syndromes.size ▸ hpos)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hidx, ↓reduceDIte]
  let x := syndromes[pos / bits]'hidx
  change (((x >>> (pos % bits).toUInt64) &&& 1).toUInt8 == 1) = x.toBitVec.getLsbD (pos % bits)
  have hbit_lt : pos % bits < 64 := Nat.lt_of_lt_of_le (Nat.mod_lt pos (by omega)) hb64
  have hmod64 : (pos % bits) % 64 = pos % bits := Nat.mod_eq_of_lt hbit_lt
  have h0 : ((x >>> (pos % bits).toUInt64) &&& 1).toBitVec.getLsbD 0 = x.toBitVec.getLsbD (pos % bits) := by
    simp [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, hmod64]
  have h01 : ((x >>> (pos % bits).toUInt64) &&& 1).toUInt8 = 0 ∨
      ((x >>> (pos % bits).toUInt64) &&& 1).toUInt8 = 1 := by
    have := getSyndromeBit_zero_or_one bits syndromes pos
    unfold getSyndromeBit at this
    simpa [hne, hidx, x] using this
  have hbit8 : (((x >>> (pos % bits).toUInt64) &&& 1).toUInt8).toBitVec.getLsbD 0 =
      ((x >>> (pos % bits).toUInt64) &&& 1).toBitVec.getLsbD 0 := by
    simp [UInt64.toBitVec_toUInt8]
  rw [h0] at hbit8
  rcases h01 with hEq0 | hEq1
  · rw [hEq0] at hbit8 ⊢
    simpa using hbit8.symm
  · rw [hEq1] at hbit8 ⊢
    simpa using hbit8.symm

private theorem packByte_getLsbD (bits : Nat) (syndromes : Array UInt64) (byteIdx r : Nat) (hr : r < 8) :
    (packByte bits syndromes byteIdx).toBitVec.getLsbD r =
      (if byteIdx * 8 + r < bits * syndromes.size then
        (getSyndromeBit bits syndromes (byteIdx * 8 + r) == 1)
      else false) := by
  unfold packByte
  dsimp only
  have hbit : ∀ k, (if byteIdx * 8 + k < bits * syndromes.size then
      getSyndromeBit bits syndromes (byteIdx * 8 + k) else 0) = 0 ∨
      (if byteIdx * 8 + k < bits * syndromes.size then
      getSyndromeBit bits syndromes (byteIdx * 8 + k) else 0) = 1 := by
    intro k
    split
    · exact getSyndromeBit_zero_or_one bits syndromes _
    · exact Or.inl rfl
  have hbit0 : (if byteIdx * 8 < bits * syndromes.size then
      getSyndromeBit bits syndromes (byteIdx * 8) else 0) = 0 ∨
      (if byteIdx * 8 < bits * syndromes.size then
      getSyndromeBit bits syndromes (byteIdx * 8) else 0) = 1 := by
    simpa using hbit 0
  have hb0_lsb : ∀ (x : UInt8), (x = 0 ∨ x = 1) → x.toBitVec.getLsbD r = (decide (r = 0) && (x == 1)) := by
    intro x hx
    have hsh : x = x <<< (0 : UInt8) := by rcases hx with rfl | rfl <;> decide
    conv => lhs; rw [hsh]
    exact u8_getLsbD_of_bit x hx 0 (by decide) r hr
  simp only [UInt8.toBitVec_or, BitVec.getLsbD_or]
  rw [hb0_lsb _ hbit0,
    u8_getLsbD_of_bit _ (hbit 1) 1 (by decide) r hr,
    u8_getLsbD_of_bit _ (hbit 2) 2 (by decide) r hr,
    u8_getLsbD_of_bit _ (hbit 3) 3 (by decide) r hr,
    u8_getLsbD_of_bit _ (hbit 4) 4 (by decide) r hr,
    u8_getLsbD_of_bit _ (hbit 5) 5 (by decide) r hr,
    u8_getLsbD_of_bit _ (hbit 6) 6 (by decide) r hr,
    u8_getLsbD_of_bit _ (hbit 7) 7 (by decide) r hr]
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp; split <;> (try simp_all) <;> omega)

private theorem getByteBit_serialize (s : Sketch) (hb1 : 1 ≤ s.bits) (hb64 : s.bits ≤ 64)
    (pos : Nat) (hpos : pos < s.bits * s.syndromes.size) :
    getByteBit (serialize s) pos =
      if (s.syndromes[pos / s.bits]'(Nat.div_lt_of_lt_mul (Nat.mul_comm s.bits s.syndromes.size ▸ hpos))).toBitVec.getLsbD (pos % s.bits) then 1 else 0 := by
  unfold getByteBit
  dsimp only
  have hbyte : pos / 8 < (serialize s).size := by
    rw [serialize_size, serializedSize_formula]
    omega
  simp only [hbyte, ↓reduceDIte]
  have hdata : (serialize s).data[pos / 8]'hbyte = packByte s.bits s.syndromes (pos / 8) := by
    simp [serialize]
  rw [hdata]
  have hlt8 : pos % 8 < 8 := Nat.mod_lt pos (by omega)
  have hdivmod : pos / 8 * 8 + pos % 8 = pos := by omega
  have hpb := packByte_getLsbD s.bits s.syndromes (pos / 8) (pos % 8) hlt8
  rw [hdivmod] at hpb
  simp only [hpos, ↓reduceIte] at hpb
  rw [getSyndromeBit_eq_one_iff s.bits hb1 hb64 s.syndromes pos hpos] at hpb
  let byte := packByte s.bits s.syndromes (pos / 8)
  change ((byte >>> (pos % 8).toUInt8) &&& 1).toUInt64 = _
  have hmod8 : (pos % 8) % 8 = pos % 8 := Nat.mod_eq_of_lt hlt8
  have hshr0 : ((byte >>> (pos % 8).toUInt8) &&& 1).toBitVec.getLsbD 0 = byte.toBitVec.getLsbD (pos % 8) := by
    simp [UInt8.toBitVec_and, UInt8.toBitVec_shiftRight, hmod8]
  have hval : ((byte >>> (pos % 8).toUInt8) &&& 1) = 0 ∨ ((byte >>> (pos % 8).toUInt8) &&& 1) = 1 := by
    have hlt2 : ((byte >>> (pos % 8).toUInt8) &&& 1).toNat < 2 := by
      have : ((byte >>> (pos % 8).toUInt8) &&& 1).toNat = (byte >>> (pos % 8).toUInt8).toNat &&& 1 := by simp
      rw [this]
      have := Nat.and_one_is_mod (byte >>> (pos % 8).toUInt8).toNat
      omega
    have : ((byte >>> (pos % 8).toUInt8) &&& 1).toNat = 0 ∨ ((byte >>> (pos % 8).toUInt8) &&& 1).toNat = 1 := by omega
    rcases this with h0 | h1
    · left; exact UInt8.toNat_inj.mp h0
    · right; exact UInt8.toNat_inj.mp h1
  rw [hpb] at hshr0
  rcases hval with h0 | h1
  · rw [h0] at hshr0 ⊢
    simp only [UInt8.toBitVec_zero, BitVec.getLsbD_zero] at hshr0
    rw [← hshr0]
    rfl
  · rw [h1] at hshr0 ⊢
    simp only [UInt8.toBitVec_one, BitVec.getLsbD_one] at hshr0
    rw [← hshr0]
    rfl

private theorem unpackSyndromeLoop_getLsbD (input : ByteArray) (base : Nat) :
    ∀ k acc i, k ≤ 64 → i < 64 →
      (∀ p, getByteBit input p = 0 ∨ getByteBit input p = 1) →
      (unpackSyndromeLoop input base k acc).toBitVec.getLsbD i =
        (acc.toBitVec.getLsbD i || (decide (i < k) && (getByteBit input (base + i) == 1)))
  | 0, acc, i, _, _, _ => by simp [unpackSyndromeLoop]
  | k + 1, acc, i, hk64, hi64, h01 => by
    simp only [unpackSyndromeLoop]
    rw [unpackSyndromeLoop_getLsbD input base k _ i (by omega) hi64 h01]
    rw [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_getLsbD_shl _ k i (by omega) hi64]
    have hb : getByteBit input (base + k) = 0 ∨ getByteBit input (base + k) = 1 := h01 (base + k)
    have hbitk : (decide (k ≤ i) && (getByteBit input (base + k)).toBitVec.getLsbD (i - k)) =
        (decide (i = k) && (getByteBit input (base + k) == 1)) := by
      rcases hb with h0 | h1
      · rw [h0]; simp
      · rw [h1]
        by_cases heq : i = k
        · subst heq; simp
        · by_cases hle : k ≤ i
          · simp [heq, hle, BitVec.getLsbD_one, show i - k ≠ 0 by omega]
          · simp [heq, hle]
    rw [hbitk]
    by_cases hik : i < k
    · have hne : i ≠ k := by omega
      have hik1 : i < k + 1 := by omega
      simp [hik, hne, hik1]
    · by_cases hieq : i = k
      · subst hieq
        simp
      · have hn1 : ¬(i < k + 1) := by omega
        simp [hik, hieq, hn1]

private theorem getByteBit_zero_or_one (input : ByteArray) (pos : Nat) :
    getByteBit input pos = 0 ∨ getByteBit input pos = 1 := by
  unfold getByteBit
  dsimp only
  split
  · rename_i h
    have hlt2 : ((input.data[pos / 8]'h >>> (pos % 8).toUInt8) &&& 1).toNat < 2 := by
      have : ((input.data[pos / 8]'h >>> (pos % 8).toUInt8) &&& 1).toNat =
          (input.data[pos / 8]'h >>> (pos % 8).toUInt8).toNat &&& 1 := by simp
      rw [this]
      have := Nat.and_one_is_mod (input.data[pos / 8]'h >>> (pos % 8).toUInt8).toNat
      omega
    have : ((input.data[pos / 8]'h >>> (pos % 8).toUInt8) &&& 1).toNat = 0 ∨
        ((input.data[pos / 8]'h >>> (pos % 8).toUInt8) &&& 1).toNat = 1 := by omega
    rcases this with h0 | h1
    · left; have h8 : ((input.data[pos / 8]'h >>> (pos % 8).toUInt8) &&& 1) = 0 := UInt8.toNat_inj.mp h0
      rw [h8]; rfl
    · right; have h8 : ((input.data[pos / 8]'h >>> (pos % 8).toUInt8) &&& 1) = 1 := UInt8.toNat_inj.mp h1
      rw [h8]; rfl
  · exact Or.inl rfl

theorem deserialize_serialize (s : Sketch) (hb1 : 1 ≤ s.bits) (hb64 : s.bits ≤ 64)
    (hmask : ∀ i (hi : i < s.syndromes.size), s.syndromes[i]'hi &&& fieldMask s.bits = s.syndromes[i]'hi) :
    deserialize s.bits s.mod s.syndromes.size (serialize s) = s := by
  cases s with
  | mk bits mod syndromes =>
    dsimp only at hb1 hb64 hmask ⊢
    unfold deserialize
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_ofFn]
      unfold unpackSyndrome
      apply u64_ext_bits
      intro j hj64
      rw [unpackSyndromeLoop_getLsbD (serialize { bits, mod, syndromes }) (i * bits) bits 0 j hb64 hj64
        (getByteBit_zero_or_one _)]
      simp only [UInt64.toBitVec_zero, BitVec.getLsbD_zero, Bool.false_or]
      have hmi : (syndromes[i]'h2).toBitVec.getLsbD j =
          ((syndromes[i]'h2).toBitVec.getLsbD j && decide (j < bits)) := by
        have h := congrArg (fun x => x.toBitVec.getLsbD j) (hmask i h2)
        rw [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits j hj64] at h
        exact h.symm
      by_cases hjb : j < bits
      · simp only [hjb, decide_true, Bool.true_and]
        have hpos : i * bits + j < bits * syndromes.size := by
          have hle : i + 1 ≤ syndromes.size := h2
          have hmul : i * bits + bits ≤ syndromes.size * bits := by
            simpa [Nat.succ_mul] using Nat.mul_le_mul_right bits hle
          have hcomm : syndromes.size * bits = bits * syndromes.size := Nat.mul_comm _ _
          omega
        rw [getByteBit_serialize { bits, mod, syndromes } hb1 hb64 (i * bits + j) hpos]
        have hdiv : (i * bits + j) / bits = i := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjb, Nat.add_zero]
        have hmod : (i * bits + j) % bits = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjb]
        simp only [hdiv, hmod]
        cases (syndromes[i]'h2).toBitVec.getLsbD j <;> rfl
      · simp only [hjb, decide_false, Bool.false_and]
        rw [hmi]
        simp [hjb]

theorem serialize_merge_xor (s1 s2 sm : Sketch)
    (hb1 : 1 ≤ s1.bits) (hb64 : s1.bits ≤ 64)
    (hsize : s1.syndromes.size = s2.syndromes.size)
    (hmerge : merge s1 s2 = some sm) :
    serialize sm = xorBytes (serialize s1) (serialize s2) := by
  unfold merge at hmerge
  split at hmerge
  · contradiction
  · rename_i hne
    have hbits : s1.bits = s2.bits := by simp_all
    have hmod : s1.mod = s2.mod := by simp_all
    cases hmerge
    apply ByteArray.ext
    apply Array.ext
    · simp [serialize, xorBytes, xorArrays, serializedSize, ByteArray.size, hbits, hsize]
    · intro k hk1 hk2
      simp only [serialize, xorBytes, Array.getElem_ofFn]
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro r hr
      rw [UInt8.toBitVec_xor, BitVec.getLsbD_xor,
        packByte_getLsbD s1.bits (xorArrays s1.syndromes s2.syndromes) k r hr,
        packByte_getLsbD s1.bits s1.syndromes k r hr,
        packByte_getLsbD s2.bits s2.syndromes k r hr]
      have hszM : (xorArrays s1.syndromes s2.syndromes).size = s1.syndromes.size := by
        simp [xorArrays, hsize]
      rw [hszM, ← hbits, ← hsize]
      by_cases hpos : k * 8 + r < s1.bits * s1.syndromes.size
      · simp only [hpos, ↓reduceIte]
        rw [getSyndromeBit_eq_one_iff s1.bits hb1 hb64 (xorArrays s1.syndromes s2.syndromes) _ (by rwa [hszM]),
          getSyndromeBit_eq_one_iff s1.bits hb1 hb64 s1.syndromes _ hpos,
          getSyndromeBit_eq_one_iff s1.bits hb1 hb64 s2.syndromes _ (by rwa [← hsize])]
        simp [xorArrays]
      · simp [hpos]

end Minisketch
