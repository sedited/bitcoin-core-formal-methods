import GF2Proofs
import CodecProofs
import Decode

namespace Minisketch

private theorem reconstructAllSyndromesLoop_size (bits : Nat) (mod : UInt64) (os : Array UInt64) :
    ∀ rem i acc, (reconstructAllSyndromesLoop bits mod os rem i acc).size = acc.size
  | 0, _, _ => rfl
  | rem + 1, i, acc => by
    simp only [reconstructAllSyndromesLoop]
    rw [reconstructAllSyndromesLoop_size bits mod os rem]
    simp

theorem reconstructAllSyndromes_size (bits : Nat) (mod : UInt64) (os : Array UInt64) :
    (reconstructAllSyndromes bits mod os).size = 2 * os.size := by
  unfold reconstructAllSyndromes
  rw [reconstructAllSyndromesLoop_size]
  simp [Nat.mul_comm]

private theorem reconstructAllSyndromesLoop_zero (bits : Nat) (mod : UInt64) (cap : Nat) :
    ∀ rem i,
      reconstructAllSyndromesLoop bits mod (Array.replicate cap 0) rem i (Array.replicate (cap * 2) 0) =
        Array.replicate (cap * 2) 0
  | 0, _ => rfl
  | rem + 1, i => by
    simp only [reconstructAllSyndromesLoop]
    have hget0 : (Array.replicate cap (0 : UInt64)).getD i 0 = 0 := by
      simp [Array.getD]
    have hset1 : (Array.replicate (cap * 2) (0 : UInt64)).setIfInBounds (2 * i) 0 =
        Array.replicate (cap * 2) 0 := by
      apply Array.ext
      · simp
      · intro j h1 h2
        simp
    rw [hget0, hset1]
    have hget1 : (Array.replicate (cap * 2) (0 : UInt64)).getD i 0 = 0 := by
      simp [Array.getD]
    have hset2 : (Array.replicate (cap * 2) (0 : UInt64)).setIfInBounds (2 * i + 1) 0 =
        Array.replicate (cap * 2) 0 := by
      apply Array.ext
      · simp
      · intro j h1 h2
        simp
    rw [hget1, gfSqr_zero, hset2]
    exact reconstructAllSyndromesLoop_zero bits mod cap rem (i + 1)

theorem reconstructAllSyndromes_zero (bits : Nat) (mod : UInt64) (cap : Nat) :
    reconstructAllSyndromes bits mod (Array.replicate cap 0) = Array.replicate (cap * 2) 0 := by
  unfold reconstructAllSyndromes
  simpa using reconstructAllSyndromesLoop_zero bits mod cap cap 0

private theorem setIfInBounds_xorArrays (a b : Array UInt64) (idx : Nat) (va vb : UInt64)
    (hsz : a.size = b.size) :
    (xorArrays a b).setIfInBounds idx (va ^^^ vb) =
      xorArrays (a.setIfInBounds idx va) (b.setIfInBounds idx vb) := by
  apply Array.ext
  · simp [xorArrays, hsz]
  · intro j h1 h2
    have hjb : j < b.size := by simp [xorArrays, hsz] at h1; omega
    have hja : j < a.size := by omega
    have hjx : j < (xorArrays a b).size := by simp [xorArrays, hsz, hjb]
    rw [Array.getElem_setIfInBounds (hj := hjx)]
    have hxr : (xorArrays (a.setIfInBounds idx va) (b.setIfInBounds idx vb))[j]'h2 =
        (a.setIfInBounds idx va)[j]'(by simpa using hja) ^^^
        (b.setIfInBounds idx vb)[j]'(by simpa using hjb) := by
      simp [xorArrays]
    rw [hxr, Array.getElem_setIfInBounds (hj := hja), Array.getElem_setIfInBounds (hj := hjb)]
    by_cases hjeq : idx = j
    · subst hjeq; simp
    · simp [hjeq, xorArrays]

private theorem getD_xorArrays (a b : Array UInt64) (i : Nat) (hsz : a.size = b.size) :
    (xorArrays a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  unfold Array.getD
  by_cases hi : i < b.size
  · simp [hi, xorArrays, hsz]
  · simp [hi, xorArrays, hsz]

private theorem reconstructAllSyndromesLoop_xor (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b : Array UInt64) (hsz : a.size = b.size) :
    ∀ rem i accA accB, accA.size = accB.size →
      reconstructAllSyndromesLoop bits mod (xorArrays a b) rem i (xorArrays accA accB) =
        xorArrays (reconstructAllSyndromesLoop bits mod a rem i accA)
                  (reconstructAllSyndromesLoop bits mod b rem i accB)
  | 0, _, _, _, _ => rfl
  | rem + 1, i, accA, accB, hacc => by
    simp only [reconstructAllSyndromesLoop]
    rw [getD_xorArrays a b i hsz, setIfInBounds_xorArrays accA accB (2 * i) _ _ hacc]
    have hacc1 : (accA.setIfInBounds (2 * i) (a.getD i 0)).size =
        (accB.setIfInBounds (2 * i) (b.getD i 0)).size := by simp [hacc]
    rw [getD_xorArrays _ _ i hacc1, gfSqr_xor bits mod _ _ h,
      setIfInBounds_xorArrays _ _ (2 * i + 1) _ _ hacc1]
    exact reconstructAllSyndromesLoop_xor bits mod h a b hsz rem (i + 1) _ _ (by simp [hacc])

theorem reconstructAllSyndromes_xor (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b : Array UInt64) (hsz : a.size = b.size) :
    reconstructAllSyndromes bits mod (xorArrays a b) =
      xorArrays (reconstructAllSyndromes bits mod a) (reconstructAllSyndromes bits mod b) := by
  unfold reconstructAllSyndromes
  dsimp only
  have hszM : (xorArrays a b).size = a.size := by simp [xorArrays, hsz]
  rw [hszM]
  have hrep : Array.replicate (a.size * 2) (0 : UInt64) =
      xorArrays (Array.replicate (a.size * 2) 0) (Array.replicate (b.size * 2) 0) := by
    rw [← hsz, xorArrays_self]
    simp
  conv => lhs; arg 6; rw [hrep]
  have h1 := reconstructAllSyndromesLoop_xor bits mod h a b hsz a.size 0
    (Array.replicate (a.size * 2) 0) (Array.replicate (b.size * 2) 0) (by simp [hsz])
  simpa [hsz] using h1

private theorem berlekampMasseyLoop_zero (bits : Nat) (mod : UInt64) (maxDeg total : Nat) :
    ∀ rem n prev b,
      berlekampMasseyLoop bits mod (Array.replicate total 0) maxDeg rem n #[1] prev b = some #[1]
  | 0, _, _, _ => by
    simp [berlekampMasseyLoop, Array.getD]
  | rem + 1, n, prev, b => by
    simp only [berlekampMasseyLoop]
    have hd0 : (Array.replicate total (0 : UInt64)).getD n 0 = 0 := by
      simp [Array.getD]
    simp only [hd0, Array.size_singleton, Nat.sub_self, discrepancyLoop, beq_self_eq_true, ↓reduceIte]
    exact berlekampMasseyLoop_zero bits mod maxDeg total rem (n + 1) prev b

theorem berlekampMassey_zero (bits : Nat) (mod : UInt64) (total maxDeg : Nat) :
    berlekampMassey bits mod (Array.replicate total 0) maxDeg = some #[1] := by
  unfold berlekampMassey
  rw [Array.size_replicate]
  exact berlekampMasseyLoop_zero bits mod maxDeg total total 0 #[1] 1

theorem decode_empty (bits : Nat) (mod : UInt64) (cap maxCount : Nat) :
    decode (emptySketch bits mod cap) maxCount = some [] := by
  unfold decode emptySketch
  dsimp only
  rw [reconstructAllSyndromes_zero, berlekampMassey_zero]
  simp

theorem decode_self_cancel (bits : Nat) (mod : UInt64) (cap maxCount : Nat) (x : UInt64) :
    decode (addUint64 (addUint64 (emptySketch bits mod cap) x) x) maxCount = some [] := by
  rw [addUint64_cancel, decode_empty]

theorem decode_merge_self (s sm : Sketch) (maxCount : Nat) (hm : merge s s = some sm) :
    decode sm maxCount = some [] := by
  rw [merge_self] at hm
  cases hm
  exact decode_empty s.bits s.mod s.syndromes.size maxCount

private def gfPow (bits : Nat) (mod x : UInt64) : Nat → UInt64
  | 0 => fromUint64 bits 1
  | n + 1 => gfMul bits mod (gfPow bits mod x n) x

private theorem gfPow_succ (bits : Nat) (mod x : UInt64) (n : Nat) :
    gfPow bits mod x (n + 1) = gfMul bits mod (gfPow bits mod x n) x := rfl

private theorem gfPow_add (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    ∀ m n, gfPow bits mod x (m + n) = gfMul bits mod (gfPow bits mod x m) (gfPow bits mod x n)
  | m, 0 => by
    rw [Nat.add_zero, gfPow, fromUint64_one bits h.1, gfMul_one_right bits mod _ h]
    cases m with
    | zero => rw [gfPow, fromUint64_one bits h.1, fromUint64_one bits h.1]
    | succ k => unfold fromUint64; exact (gfMul_masked bits mod _ _ h).symm
  | m, n + 1 => by
    rw [← Nat.add_assoc, gfPow_succ, gfPow_add bits mod x h m n, gfPow_succ,
      gfMul_assoc bits mod _ _ _ h]

private theorem gfPow_one (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    gfPow bits mod x 1 = fromUint64 bits x := by
  rw [gfPow, gfPow, fromUint64_one bits h.1, gfMul_one_left bits mod x h]

private theorem gfPow_two (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    gfPow bits mod x 2 = gfSqr bits mod x := by
  rw [gfPow_succ, gfPow_one bits mod x h]
  unfold gfSqr fromUint64 gfMul
  rw [UInt64.and_assoc, UInt64.and_self]

private theorem gfPow_mul2 (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) (n : Nat) :
    gfPow bits mod x (2 * n) = gfSqr bits mod (gfPow bits mod x n) := by
  rw [Nat.two_mul, gfPow_add bits mod x h n n]
  rfl

private theorem addToOddSyndromesList_singleton (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    ∀ cap k,
      addToOddSyndromesList bits mod (gfSqr bits mod (fromUint64 bits x))
        (List.replicate cap 0) (gfPow bits mod x (2 * k + 1)) =
      List.ofFn fun (i : Fin cap) => gfPow bits mod x (2 * (k + i.val) + 1)
  | 0, _ => rfl
  | cap + 1, k => by
    simp only [List.replicate_succ, addToOddSyndromesList, UInt64.zero_xor, List.ofFn_succ]
    congr 1
    have hnext : gfMul bits mod (gfPow bits mod x (2 * k + 1)) (gfSqr bits mod (fromUint64 bits x)) =
        gfPow bits mod x (2 * (k + 1) + 1) := by
      have hsq : gfSqr bits mod (fromUint64 bits x) = gfPow bits mod x 2 := by
        rw [gfPow_two bits mod x h]
        unfold gfSqr fromUint64 gfMul
        rw [UInt64.and_assoc, UInt64.and_self]
      rw [hsq, ← gfPow_add bits mod x h (2 * k + 1) 2]
      congr 1
    rw [hnext, addToOddSyndromesList_singleton bits mod x h cap (k + 1)]
    congr 1
    funext i
    simp only [Fin.val_succ]
    congr 1
    omega

private theorem addUint64_empty_getElem (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) (cap : Nat)
    (i : Nat) (hi : i < cap) :
    (addUint64 (emptySketch bits mod cap) x).syndromes.getD i 0 = gfPow bits mod x (2 * i + 1) := by
  have h1 : (addUint64 (emptySketch bits mod cap) x).syndromes.toList =
      List.ofFn fun (j : Fin cap) => gfPow bits mod x (2 * j.val + 1) := by
    have h0 : (addUint64 (emptySketch bits mod cap) x).syndromes.toList =
        addToOddSyndromesList bits mod (gfSqr bits mod (fromUint64 bits x))
          (List.replicate cap 0) (fromUint64 bits x) := by
      simp [addUint64, emptySketch, addToOddSyndromes]
    rw [h0]
    have hx1 : fromUint64 bits x = gfPow bits mod x (2 * 0 + 1) := (gfPow_one bits mod x h).symm
    conv => lhs; arg 5; rw [hx1]
    rw [addToOddSyndromesList_singleton bits mod x h cap 0]
    simp
  have hsz : (addUint64 (emptySketch bits mod cap) x).syndromes.size = cap := by
    rw [← Array.length_toList, h1, List.length_ofFn]
  have hget : (addUint64 (emptySketch bits mod cap) x).syndromes.getD i 0 =
      (addUint64 (emptySketch bits mod cap) x).syndromes[i]'(by omega) := by
    simp [Array.getD, hsz, hi]
  rw [hget]
  have htol : (addUint64 (emptySketch bits mod cap) x).syndromes[i]'(by omega) =
      (addUint64 (emptySketch bits mod cap) x).syndromes.toList[i]'(by rw [Array.length_toList]; omega) := rfl
  rw [htol]
  simp [h1]

private theorem reconstructAllSyndromes_singleton_getD (bits : Nat) (mod x : UInt64)
    (h : ValidField bits mod) (cap : Nat) :
    ∀ rem i acc,
      rem + i = cap →
      acc.size = 2 * cap →
      (∀ j, j < 2 * i → acc.getD j 0 = gfPow bits mod x (j + 1)) →
      ∀ j, j < 2 * cap →
        (reconstructAllSyndromesLoop bits mod (addUint64 (emptySketch bits mod cap) x).syndromes rem i acc).getD j 0 =
          gfPow bits mod x (j + 1)
  | 0, i, acc, hsum, _, hinv, j, hj => by
    simp only [reconstructAllSyndromesLoop]
    exact hinv j (by omega)
  | rem + 1, i, acc, hsum, hacc, hinv, j, hj => by
    simp only [reconstructAllSyndromesLoop]
    have hi_cap : i < cap := by omega
    have hodd : (addUint64 (emptySketch bits mod cap) x).syndromes.getD i 0 =
        gfPow bits mod x (2 * i + 1) := addUint64_empty_getElem bits mod x h cap i hi_cap
    rw [hodd]
    let acc1 := acc.setIfInBounds (2 * i) (gfPow bits mod x (2 * i + 1))
    have hacc1_sz : acc1.size = 2 * cap := by simp [acc1, hacc]
    have hacc1_get : ∀ k, k < 2 * i + 1 → acc1.getD k 0 = gfPow bits mod x (k + 1) := by
      intro k hk
      by_cases hkeq : k = 2 * i
      · subst hkeq
        simp [acc1, Array.getD, hacc, show 2 * i < 2 * cap by omega]
      · have hkl : k < 2 * i := by omega
        have : acc1.getD k 0 = acc.getD k 0 := by
          simp [acc1, Array.getD, hacc, show k < 2 * cap by omega, Ne.symm hkeq]
        rw [this]
        exact hinv k hkl
    have heven : gfSqr bits mod (acc1.getD i 0) = gfPow bits mod x (2 * i + 2) := by
      rw [hacc1_get i (by omega), ← gfPow_mul2 bits mod x h (i + 1)]
      congr 1
    rw [heven]
    let acc2 := acc1.setIfInBounds (2 * i + 1) (gfPow bits mod x (2 * i + 2))
    apply reconstructAllSyndromes_singleton_getD bits mod x h cap rem (i + 1) acc2 (by omega) (by simp [acc2, hacc1_sz])
    · intro k hk
      by_cases hkeq : k = 2 * i + 1
      · subst hkeq
        simp [acc2, Array.getD, hacc1_sz, show 2 * i + 1 < 2 * cap by omega]
      · have hkl : k < 2 * i + 1 := by omega
        have : acc2.getD k 0 = acc1.getD k 0 := by
          simp [acc2, Array.getD, hacc1_sz, show k < 2 * cap by omega, Ne.symm hkeq]
        rw [this]
        exact hacc1_get k hkl
    · exact hj

private theorem berlekampMasseyLoop_singleton_tail (bits : Nat) (mod x : UInt64)
    (h : ValidField bits mod) (hx : fromUint64 bits x ≠ 0) (syn : Array UInt64) (maxDeg : Nat)
    (hsyn : ∀ j, j < syn.size → syn.getD j 0 = gfPow bits mod x (j + 1)) :
    ∀ rem n prev b,
      1 ≤ n → rem + n = syn.size →
      berlekampMasseyLoop bits mod syn maxDeg rem n #[1, fromUint64 bits x] prev b =
        some #[1, fromUint64 bits x]
  | 0, _, _, _, _, _ => by
    simp only [berlekampMasseyLoop]
    have hsz : (#[1, fromUint64 bits x] : Array UInt64).size = 2 := rfl
    have hget : (#[1, fromUint64 bits x] : Array UInt64).getD 1 0 = fromUint64 bits x := rfl
    have hne : (fromUint64 bits x != 0) = true := by simp [hx]
    simp [hsz, hget, hne]
  | rem + 1, n, prev, b, hn1, hsum => by
    simp only [berlekampMasseyLoop]
    have hsz : (#[1, fromUint64 bits x] : Array UInt64).size = 2 := rfl
    have hget1 : (#[1, fromUint64 bits x] : Array UInt64).getD 1 0 = fromUint64 bits x := rfl
    have hn_lt : n < syn.size := by omega
    have hnm1_lt : n - 1 < syn.size := by omega
    have hdisc : discrepancyLoop bits mod syn #[1, fromUint64 bits x] n 1 (syn.getD n 0) = 0 := by
      simp only [discrepancyLoop, hget1]
      rw [hsyn n hn_lt, hsyn (n - 1) hnm1_lt]
      have hmul : gfMul bits mod (gfPow bits mod x (n - 1 + 1)) (fromUint64 bits x) =
          gfPow bits mod x (n + 1) := by
        have hnp : n - 1 + 1 = n := by omega
        rw [hnp, gfPow_succ]
        unfold fromUint64 gfMul
        rw [UInt64.and_assoc, UInt64.and_self]
      rw [hmul, UInt64.xor_self]
    simp only [hsz, show 2 - 1 = 1 by rfl, hdisc, beq_self_eq_true, ↓reduceIte]
    exact berlekampMasseyLoop_singleton_tail bits mod x h hx syn maxDeg hsyn rem (n + 1) prev b (by omega) (by omega)

theorem decode_singleton (bits : Nat) (mod x : UInt64) (cap maxCount : Nat)
    (h : ValidField bits mod) (h2 : 2 ≤ bits) (hcap : 1 ≤ cap) (hmax : 1 ≤ maxCount)
    (hx : fromUint64 bits x ≠ 0) :
    decode (addUint64 (emptySketch bits mod cap) x) maxCount = some [fromUint64 bits x] := by
  unfold decode
  dsimp only
  let syn := reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) x).syndromes
  have hsyn_sz : syn.size = 2 * cap := by
    simp only [syn, reconstructAllSyndromes_size, addUint64, emptySketch, addToOddSyndromes_size,
      Array.size_replicate]
  have hsyn_get : ∀ j, j < syn.size → syn.getD j 0 = gfPow bits mod x (j + 1) := by
    intro j hj
    unfold syn reconstructAllSyndromes
    have hsz_e : (addUint64 (emptySketch bits mod cap) x).syndromes.size = cap := by
      simp [addUint64, emptySketch, addToOddSyndromes_size]
    rw [hsz_e]
    exact reconstructAllSyndromes_singleton_getD bits mod x h cap cap 0
      (Array.replicate (cap * 2) 0) (by omega) (by simp [Nat.mul_comm])
      (fun k hk => by omega) j (by omega)
  have hbm : berlekampMassey bits mod syn maxCount = some #[1, fromUint64 bits x] := by
    unfold berlekampMassey
    have hpos : syn.size = (2 * cap - 1) + 1 := by omega
    rw [hpos]
    simp only [berlekampMasseyLoop]
    have h0 : syn.getD 0 0 = fromUint64 bits x := by
      rw [hsyn_get 0 (by omega), gfPow_one bits mod x h]
    have hne : (fromUint64 bits x == 0) = false := by simp [hx]
    simp only [h0, Array.size_singleton, Nat.sub_self, discrepancyLoop, hne, Bool.false_eq_true, ↓reduceIte]
    have hinv1 : gfInv bits mod 1 = 1 := gfInv_one bits mod h h2
    have hmul1 : gfMul bits mod (fromUint64 bits x) 1 = fromUint64 bits x := by
      rw [gfMul_one_right bits mod _ h, fromUint64_idem]
    have hnotgt : ¬(1 + 1 - 1 > maxCount) := by omega
    have hupd : bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0)
        #[1] 1 (fromUint64 bits x) = #[1, fromUint64 bits x] := by
      apply Array.ext
      · simp [bmUpdatePoly]
      · intro i h1 h2
        simp only [bmUpdatePoly, Array.getElem_ofFn]
        have hi : i = 0 ∨ i = 1 := by
          simp [bmUpdatePoly] at h1
          omega
        rcases hi with rfl | rfl
        · simp [Array.getD]
        · simp only [Nat.le_refl, decide_true, Nat.sub_self, Array.size_singleton, Nat.zero_lt_one,
            Bool.and_self, ↓reduceIte, Array.getD, show ¬(1 < 1) by omega, ↓reduceDIte, UInt64.zero_xor]
          exact hmul1
    have h01 : (0 : Nat) + 1 = 1 := rfl
    have hx1 : (1 : Nat) - 0 - 0 = 1 := rfl
    simp only [hinv1, hmul1, h01, hx1, show (2 * 0 ≤ 0) = true by decide, decide_true, Bool.true_and,
      hnotgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    change berlekampMasseyLoop bits mod syn maxCount (2 * cap - 1) 1
      (bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0)
        #[1] 1 (fromUint64 bits x)) #[1] (fromUint64 bits x) = some #[1, fromUint64 bits x]
    rw [hupd]
    exact berlekampMasseyLoop_singleton_tail bits mod x h hx syn maxCount hsyn_get
      (2 * cap - 1) 1 #[1] (fromUint64 bits x) (by omega) (by omega)
  have hbits_eq : (addUint64 (emptySketch bits mod cap) x).bits = bits := rfl
  have hmod_eq : (addUint64 (emptySketch bits mod cap) x).mod = mod := rfl
  rw [hbits_eq, hmod_eq]
  change (match berlekampMassey bits mod syn maxCount with
    | none => none
    | some poly =>
      if (poly.size == 0) = true then none
      else if (poly.size == 1) = true then some []
      else if poly.size > 1 + maxCount then none
      else match findRoots bits mod poly.reverse 1 with
        | none => none
        | some roots => if roots.isEmpty = true then none else some roots) = some [fromUint64 bits x]
  rw [hbm]
  have hrev : (#[1, fromUint64 bits x] : Array UInt64).reverse = #[fromUint64 bits x, 1] := by
    apply Array.toList_inj.mp
    simp
  have hrec : recFindRoots bits mod bits #[fromUint64 bits x, 1] false 1 = some [fromUint64 bits x] := by
    unfold recFindRoots
    simp [Array.getD]
  have hfr : findRoots bits mod #[fromUint64 bits x, 1] 1 = some [fromUint64 bits x] := by
    unfold findRoots
    have h10 : ((1 : UInt64) == 0) = false := by decide
    simp [h10, hrec]
  have hsz2 : (#[1, fromUint64 bits x] : Array UInt64).size = 2 := rfl
  have hle : ¬(2 > 1 + maxCount) := by omega
  simp [hsz2, hle, hrev, hfr]

theorem decode_merge_singleton_diff (bits : Nat) (mod x : UInt64) (cap maxCount : Nat)
    (common : List UInt64) (sm : Sketch)
    (h : ValidField bits mod) (h2 : 2 ≤ bits) (hcap : 1 ≤ cap) (hmax : 1 ≤ maxCount)
    (hx : fromUint64 bits x ≠ 0)
    (hmerge : merge (fromElements bits mod cap (common ++ [x])) (fromElements bits mod cap common) = some sm) :
    decode sm maxCount = some [fromUint64 bits x] := by
  rw [merge_fromElements_common_cancel] at hmerge
  cases hmerge
  have h1 : fromElements bits mod cap [x] = addUint64 (emptySketch bits mod cap) x := rfl
  rw [h1]
  exact decode_singleton bits mod x cap maxCount h h2 hcap hmax hx

theorem decode_singleton_reproduces_sketch (bits : Nat) (mod x : UInt64) (cap maxCount : Nat)
    (rs : List UInt64) (h : ValidField bits mod) (h2 : 2 ≤ bits) (hcap : 1 ≤ cap) (hmax : 1 ≤ maxCount)
    (hx : fromUint64 bits x ≠ 0)
    (hdec : decode (addUint64 (emptySketch bits mod cap) x) maxCount = some rs) :
    fromElements bits mod cap rs = addUint64 (emptySketch bits mod cap) x := by
  rw [decode_singleton bits mod x cap maxCount h h2 hcap hmax hx] at hdec
  cases hdec
  unfold fromElements addUint64 addToOddSyndromes emptySketch
  dsimp only
  simp only [List.foldl_cons, List.foldl_nil, fromUint64_idem]

theorem polyEval_linear_root (bits : Nat) (mod c : UInt64) (h : ValidField bits mod)
    (hc : fromUint64 bits c = c) :
    polyEval bits mod #[c, 1] c = 0 := by
  unfold polyEval
  have hsz : (#[c, 1] : Array UInt64).size = 2 := rfl
  have hg0 : (#[c, 1] : Array UInt64).getD 0 0 = c := rfl
  have hg1 : (#[c, 1] : Array UInt64).getD 1 0 = 1 := rfl
  simp only [hsz, polyEvalLoop, hg1, hg0, gfMul_zero_left, UInt64.zero_xor,
    gfMul_one_left bits mod c h, hc, UInt64.xor_self]

theorem polyEval_quad_roots (bits : Nat) (mod c0 c1 r : UInt64) (h : ValidField bits mod)
    (_hc0 : fromUint64 bits c0 = c0) (hc1 : fromUint64 bits c1 = c1) (hr : fromUint64 bits r = r)
    (heq : gfSqr bits mod r ^^^ gfMul bits mod c1 r = c0) :
    polyEval bits mod #[c0, c1, 1] r = 0 ∧ polyEval bits mod #[c0, c1, 1] (r ^^^ c1) = 0 := by
  have heval : ∀ y, fromUint64 bits y = y →
      polyEval bits mod #[c0, c1, 1] y = gfSqr bits mod y ^^^ gfMul bits mod c1 y ^^^ c0 := by
    intro y hy
    unfold polyEval
    have hsz : (#[c0, c1, 1] : Array UInt64).size = 3 := rfl
    have hg0 : (#[c0, c1, 1] : Array UInt64).getD 0 0 = c0 := rfl
    have hg1 : (#[c0, c1, 1] : Array UInt64).getD 1 0 = c1 := rfl
    have hg2 : (#[c0, c1, 1] : Array UInt64).getD 2 0 = 1 := rfl
    simp only [hsz, polyEvalLoop, hg2, hg1, hg0, gfMul_zero_left, UInt64.zero_xor,
      gfMul_one_left bits mod y h, hy, gfMul_xor_left bits mod y c1 y h]
    rfl
  constructor
  · rw [heval r hr, heq, UInt64.xor_self]
  · have hrc1 : fromUint64 bits (r ^^^ c1) = r ^^^ c1 := by rw [fromUint64_xor, hr, hc1]
    rw [heval (r ^^^ c1) hrc1, gfSqr_xor bits mod r c1 h, gfMul_xor_right bits mod c1 r c1]
    have hcancel : (gfSqr bits mod r ^^^ gfSqr bits mod c1) ^^^
        (gfMul bits mod c1 r ^^^ gfMul bits mod c1 c1) =
        gfSqr bits mod r ^^^ gfMul bits mod c1 r := by
      unfold gfSqr
      calc (gfMul bits mod r r ^^^ gfMul bits mod c1 c1) ^^^
            (gfMul bits mod c1 r ^^^ gfMul bits mod c1 c1)
          = gfMul bits mod r r ^^^ (gfMul bits mod c1 c1 ^^^
              (gfMul bits mod c1 r ^^^ gfMul bits mod c1 c1)) := UInt64.xor_assoc _ _ _
        _ = gfMul bits mod r r ^^^ (gfMul bits mod c1 c1 ^^^
              (gfMul bits mod c1 c1 ^^^ gfMul bits mod c1 r)) := by
              rw [UInt64.xor_comm (gfMul bits mod c1 r)]
        _ = gfMul bits mod r r ^^^ ((gfMul bits mod c1 c1 ^^^ gfMul bits mod c1 c1) ^^^
              gfMul bits mod c1 r) := by
              rw [← UInt64.xor_assoc (gfMul bits mod c1 c1)]
        _ = gfMul bits mod r r ^^^ gfMul bits mod c1 r := by
              rw [UInt64.xor_self, UInt64.zero_xor]
    rw [hcancel, heq, UInt64.xor_self]

theorem makeMonic_id_when_monic (bits : Nat) (mod : UInt64) (a : Array UInt64)
    (hpos : a.size > 0) (h1 : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = 1) :
    makeMonic bits mod a = a := by
  unfold makeMonic
  simp [hpos, h1]

theorem polyMod_small (bits : Nat) (mod : UInt64) (divisor val : Array UInt64)
    (hlt : val.size < divisor.size) :
    polyMod bits mod divisor val = polyTrim val := by
  unfold polyMod
  simp [hlt]

theorem divMod_small (bits : Nat) (mod : UInt64) (divisor val : Array UInt64)
    (hlt : val.size < divisor.size) :
    divMod bits mod divisor val = (#[], polyTrim val) := by
  unfold divMod
  simp [hlt]

theorem gcd_zero_right (bits : Nat) (mod : UInt64) (a : Array UInt64) :
    gcd bits mod a #[] = a := by
  unfold gcd
  simp [gcdLoop]

theorem sqr_empty (bits : Nat) (mod : UInt64) : sqr bits mod #[] = #[] := by
  simp [sqr]

theorem sqr_const (bits : Nat) (mod c : UInt64) (hsq : gfSqr bits mod c ≠ 0) :
    sqr bits mod #[c] = #[gfSqr bits mod c] := by
  unfold sqr
  dsimp only
  have hne : (gfSqr bits mod c == 0) = false := by simp [hsq]
  have hof : (Array.ofFn fun (i : Fin ((#[c] : Array UInt64).size * 2 - 1)) =>
      if (i.val % 2 == 1) = true then 0 else gfSqr bits mod ((#[c] : Array UInt64).getD (i.val / 2) 0)) =
      #[gfSqr bits mod c] := by
    apply Array.ext
    · simp
    · intro i h1 h2
      have hi0 : i = 0 := by simp at h1; omega
      subst hi0
      simp [Array.getD]
  simp only [Array.size_singleton, show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hof]
  simp [polyTrim, polyTrimLoop, hne]

theorem traceMod_zero_bits (mod : UInt64) (modulus : Array UInt64) (param : UInt64) :
    traceMod 0 mod modulus param = #[] := by
  simp [traceMod]

theorem recFindRoots_linear (bits : Nat) (mod : UInt64) (d : Nat) (c : UInt64)
    (ff : Bool) (rv : UInt64) :
    recFindRoots bits mod d #[c, 1] ff rv = some [c] := by
  unfold recFindRoots
  simp [Array.getD]

theorem findRoots_const (bits : Nat) (mod basis : UInt64) (hb : basis ≠ 0) :
    findRoots bits mod #[1] basis = some [] := by
  unfold findRoots
  have hne : (basis == 0) = false := by simp [hb]
  simp [hne]

theorem findRoots_linear (bits : Nat) (mod c basis : UInt64) (hb : basis ≠ 0) :
    findRoots bits mod #[c, 1] basis = some [c] := by
  unfold findRoots
  have hne : (basis == 0) = false := by simp [hb]
  simp [hne, recFindRoots_linear]

def IsField (bits : Nat) (mod : UInt64) : Prop :=
  ValidField bits mod ∧ 2 ≤ bits ∧
  ∀ a, fromUint64 bits a = a → a ≠ 0 → gfMul bits mod (gfInv bits mod a) a = 1

theorem gfInvLoop_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k sq acc, fromUint64 bits acc = acc →
      fromUint64 bits (gfInvLoop bits mod k sq acc) = gfInvLoop bits mod k sq acc
  | 0, _, _, hacc => hacc
  | k + 1, sq, acc, _ =>
    gfInvLoop_masked bits mod h k (gfSqr bits mod sq) (gfMul bits mod acc (gfSqr bits mod sq))
      (gfMul_masked bits mod acc (gfSqr bits mod sq) h)

theorem gfInv_masked (bits : Nat) (mod a : UInt64) (h : ValidField bits mod) :
    fromUint64 bits (gfInv bits mod a) = gfInv bits mod a := by
  unfold gfInv
  dsimp only
  split
  · exact fromUint64_zero bits
  · exact gfInvLoop_masked bits mod h (bits - 2) _ _ (gfSqr_masked bits mod _ h)

theorem gfMul_inv_left (bits : Nat) (mod a : UInt64) (hf : IsField bits mod)
    (ha : fromUint64 bits a = a) (hne : a ≠ 0) :
    gfMul bits mod (gfInv bits mod a) a = 1 :=
  hf.2.2 a ha hne

theorem gfMul_inv_right (bits : Nat) (mod a : UInt64) (hf : IsField bits mod)
    (ha : fromUint64 bits a = a) (hne : a ≠ 0) :
    gfMul bits mod a (gfInv bits mod a) = 1 := by
  rw [gfMul_comm bits mod a _ hf.1]
  exact hf.2.2 a ha hne

theorem gfMul_eq_zero_iff (bits : Nat) (mod a b : UInt64) (hf : IsField bits mod)
    (ha : fromUint64 bits a = a) (hb : fromUint64 bits b = b) :
    gfMul bits mod a b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro hmul
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · right
      have h1 : gfMul bits mod (gfInv bits mod a) (gfMul bits mod a b) = 0 := by
        rw [hmul, gfMul_zero_right]
      rw [← gfMul_assoc bits mod _ a b hf.1, gfMul_inv_left bits mod a hf ha ha0,
        gfMul_one_left bits mod b hf.1, hb] at h1
      exact h1
  · intro h0
    rcases h0 with rfl | rfl
    · exact gfMul_zero_left bits mod b
    · exact gfMul_zero_right bits mod a

theorem gfInv_ne_zero (bits : Nat) (mod a : UInt64) (hf : IsField bits mod)
    (ha : fromUint64 bits a = a) (hne : a ≠ 0) :
    gfInv bits mod a ≠ 0 := by
  intro h0
  have h1 := gfMul_inv_left bits mod a hf ha hne
  rw [h0, gfMul_zero_left] at h1
  exact absurd h1 (by decide)

theorem gfSqr_eq_zero_iff (bits : Nat) (mod a : UInt64) (hf : IsField bits mod)
    (ha : fromUint64 bits a = a) :
    gfSqr bits mod a = 0 ↔ a = 0 := by
  unfold gfSqr
  rw [gfMul_eq_zero_iff bits mod a a hf ha ha]
  simp

private theorem gfQrtLoop_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k d ap s y, fromUint64 bits y = y →
      fromUint64 bits (gfQrtLoop bits mod k d ap s y) = gfQrtLoop bits mod k d ap s y
  | 0, _, _, _, _, hy => hy
  | k + 1, d, ap, s, y, hy => by
    simp only [gfQrtLoop]
    apply gfQrtLoop_masked bits mod h k
    rw [fromUint64_xor, hy]
    unfold fromUint64
    rw [gfMul_masked bits mod _ _ h]

theorem gfQrt_spec (bits : Nat) (mod a y : UInt64) (h : ValidField bits mod)
    (hq : gfQrt bits mod a = some y) :
    fromUint64 bits y = y ∧ gfSqr bits mod y ^^^ y = fromUint64 bits a := by
  unfold gfQrt at hq
  dsimp only at hq
  split at hq
  · cases hq
  · cases hft : gfFindTraceOne bits mod with
    | none => simp [hft] at hq
    | some delta =>
      simp only [hft] at hq
      split at hq
      · rename_i heq
        cases hq
        refine ⟨gfQrtLoop_masked bits mod h (bits - 1) delta _ _ 0 (fromUint64_zero bits), ?_⟩
        simpa [fromUint64] using heq
      · cases hq

def PolyMasked (bits : Nat) (p : Array UInt64) : Prop :=
  ∀ i, fromUint64 bits (p.getD i 0) = p.getD i 0

def PolyTrimmed (p : Array UInt64) : Prop :=
  ∀ h : p.size > 0, p[p.size - 1]'(Nat.sub_lt h Nat.zero_lt_one) ≠ 0

def PolyMonic (p : Array UInt64) : Prop :=
  ∃ h : p.size > 0, p[p.size - 1]'(Nat.sub_lt h Nat.zero_lt_one) = 1

theorem PolyMonic.trimmed {p : Array UInt64} (hm : PolyMonic p) : PolyTrimmed p := by
  intro _
  rcases hm with ⟨_, h1⟩
  rw [h1]
  decide

theorem PolyMonic.size_pos {p : Array UInt64} (hm : PolyMonic p) : p.size > 0 := hm.1

theorem PolyMonic.lead_eq_one {p : Array UInt64} (hm : PolyMonic p) :
    p.getD (p.size - 1) 0 = 1 := by
  rcases hm with ⟨hpos, h1⟩
  simp [Array.getD, show p.size - 1 < p.size by omega, h1]

theorem polyMasked_empty (bits : Nat) : PolyMasked bits #[] := by
  intro i
  simp [Array.getD, fromUint64_zero]

theorem polyMasked_singleton (bits : Nat) (c : UInt64) (hc : fromUint64 bits c = c) :
    PolyMasked bits #[c] := by
  intro i
  cases i with
  | zero => simpa [Array.getD] using hc
  | succ _ => simp [Array.getD, fromUint64_zero]

private theorem getD_of_lt (a : Array UInt64) (i : Nat) (hi : i < a.size) :
    a.getD i 0 = a[i]'hi := by
  simp [Array.getD, hi]

private theorem getD_of_ge (a : Array UInt64) (i : Nat) (hi : ¬(i < a.size)) :
    a.getD i 0 = 0 := by
  simp [Array.getD, hi]

private theorem polyTrimLoop_getD : ∀ k (p : Array UInt64) i,
    (polyTrimLoop k p).getD i 0 = p.getD i 0
  | 0, _, _ => rfl
  | k + 1, p, i => by
    unfold polyTrimLoop
    split
    · rename_i hpos
      split
      · rename_i hz
        rw [polyTrimLoop_getD k p.pop i]
        have hlast : p[p.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = 0 := by simpa using hz
        by_cases hi : i < p.size - 1
        · have hip : i < p.pop.size := by simp [hi]
          have hi2 : i < p.size := by omega
          rw [getD_of_lt p.pop i hip, getD_of_lt p i hi2, Array.getElem_pop]
        · by_cases hieq : i = p.size - 1
          · subst hieq
            have hnp : ¬(p.size - 1 < p.pop.size) := by simp
            have hi2 : p.size - 1 < p.size := by omega
            rw [getD_of_ge p.pop (p.size - 1) hnp, getD_of_lt p (p.size - 1) hi2, hlast]
          · have hnp : ¬(i < p.pop.size) := by simp; omega
            have hnp2 : ¬(i < p.size) := by omega
            rw [getD_of_ge p.pop i hnp, getD_of_ge p i hnp2]
      · rfl
    · rfl

theorem polyTrim_getD (p : Array UInt64) (i : Nat) :
    (polyTrim p).getD i 0 = p.getD i 0 :=
  polyTrimLoop_getD p.size p i

private theorem polyTrimLoop_size_le : ∀ k (p : Array UInt64), (polyTrimLoop k p).size ≤ p.size
  | 0, _ => Nat.le_refl _
  | k + 1, p => by
    unfold polyTrimLoop
    split
    · split
      · have h1 := polyTrimLoop_size_le k p.pop
        simp at h1
        omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _

theorem polyTrim_size_le (p : Array UInt64) : (polyTrim p).size ≤ p.size :=
  polyTrimLoop_size_le p.size p

private theorem polyTrimLoop_trimmed : ∀ k (p : Array UInt64), p.size ≤ k → PolyTrimmed (polyTrimLoop k p)
  | 0, p, hle => by
    intro hpos
    simp only [polyTrimLoop] at hpos
    omega
  | k + 1, p, hle => by
    unfold polyTrimLoop
    split
    · rename_i hpos
      split
      · apply polyTrimLoop_trimmed k p.pop
        simp
        omega
      · rename_i hne
        intro _
        simpa using hne
    · rename_i hnp
      intro hpos
      exact absurd hpos hnp

theorem polyTrim_trimmed (p : Array UInt64) : PolyTrimmed (polyTrim p) :=
  polyTrimLoop_trimmed p.size p (Nat.le_refl _)

theorem polyTrim_masked (bits : Nat) (p : Array UInt64) (hp : PolyMasked bits p) :
    PolyMasked bits (polyTrim p) := by
  intro i
  rw [polyTrim_getD]
  exact hp i

theorem polyTrim_eq_of_trimmed_getD (a b : Array UInt64)
    (ha : PolyTrimmed a) (hb : PolyTrimmed b) (hget : ∀ i, a.getD i 0 = b.getD i 0) :
    a = b := by
  have hsz : a.size = b.size := by
    rcases Nat.lt_trichotomy a.size b.size with hlt | heq | hgt
    · exfalso
      have hbpos : b.size > 0 := by omega
      have hbl := hb hbpos
      have hg := hget (b.size - 1)
      have ha0 : a.getD (b.size - 1) 0 = 0 := by
        simp [Array.getD, show ¬(b.size - 1 < a.size) by omega]
      have hb1 : b.getD (b.size - 1) 0 = b[b.size - 1]'(Nat.sub_lt hbpos Nat.zero_lt_one) := by
        simp [Array.getD, show b.size - 1 < b.size by omega]
      rw [ha0, hb1] at hg
      exact hbl hg.symm
    · exact heq
    · exfalso
      have hapos : a.size > 0 := by omega
      have hal := ha hapos
      have hg := hget (a.size - 1)
      have hb0 : b.getD (a.size - 1) 0 = 0 := by
        simp [Array.getD, show ¬(a.size - 1 < b.size) by omega]
      have ha1 : a.getD (a.size - 1) 0 = a[a.size - 1]'(Nat.sub_lt hapos Nat.zero_lt_one) := by
        simp [Array.getD, show a.size - 1 < a.size by omega]
      rw [hb0, ha1] at hg
      exact hal hg
  apply Array.ext
  · exact hsz
  · intro i hi1 hi2
    have hg := hget i
    simp [Array.getD, hi1, hi2] at hg
    exact hg

theorem polyTrim_eq_of_getD (a b : Array UInt64) (hget : ∀ i, a.getD i 0 = b.getD i 0) :
    polyTrim a = polyTrim b := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyTrim_trimmed a) (polyTrim_trimmed b)
  intro i
  rw [polyTrim_getD, polyTrim_getD]
  exact hget i

theorem polyTrim_of_trimmed (p : Array UInt64) (ht : PolyTrimmed p) : polyTrim p = p :=
  polyTrim_eq_of_trimmed_getD (polyTrim p) p (polyTrim_trimmed p) ht (polyTrim_getD p)

theorem polyTrim_idem (p : Array UInt64) : polyTrim (polyTrim p) = polyTrim p :=
  polyTrim_of_trimmed (polyTrim p) (polyTrim_trimmed p)

theorem polyTrim_empty : polyTrim #[] = #[] := rfl

theorem polyTrim_eq_empty_iff (p : Array UInt64) :
    polyTrim p = #[] ↔ ∀ i, p.getD i 0 = 0 := by
  constructor
  · intro he i
    rw [← polyTrim_getD p i, he]
    simp [Array.getD]
  · intro hz
    rw [← polyTrim_empty]
    apply polyTrim_eq_of_getD
    intro i
    rw [hz i]
    simp [Array.getD]

theorem polyAdd_getD (a b : Array UInt64) (i : Nat) :
    (polyAdd a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  unfold polyAdd
  rw [polyTrim_getD]
  by_cases hi : i < max a.size b.size
  · simp [Array.getD, hi]
  · have hna : ¬(i < a.size) := by omega
    have hnb : ¬(i < b.size) := by omega
    simp [Array.getD, hi, hna, hnb]

theorem polyAdd_trimmed (a b : Array UInt64) : PolyTrimmed (polyAdd a b) :=
  polyTrim_trimmed _

theorem polyAdd_masked (bits : Nat) (a b : Array UInt64)
    (ha : PolyMasked bits a) (hb : PolyMasked bits b) :
    PolyMasked bits (polyAdd a b) := by
  intro i
  rw [polyAdd_getD, fromUint64_xor, ha i, hb i]

theorem polyAdd_comm (a b : Array UInt64) : polyAdd a b = polyAdd b a := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyAdd_trimmed a b) (polyAdd_trimmed b a)
  intro i
  rw [polyAdd_getD, polyAdd_getD, UInt64.xor_comm]

theorem polyAdd_assoc (a b c : Array UInt64) : polyAdd (polyAdd a b) c = polyAdd a (polyAdd b c) := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyAdd_trimmed _ _) (polyAdd_trimmed _ _)
  intro i
  simp only [polyAdd_getD, UInt64.xor_assoc]

theorem polyAdd_self (a : Array UInt64) : polyAdd a a = #[] := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyAdd_trimmed a a) (by intro h; simp at h)
  intro i
  rw [polyAdd_getD, UInt64.xor_self]
  rfl

theorem polyAdd_zero_right (a : Array UInt64) : polyAdd a #[] = polyTrim a := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyAdd_trimmed a #[]) (polyTrim_trimmed a)
  intro i
  rw [polyAdd_getD, polyTrim_getD]
  have h0 : (#[] : Array UInt64).getD i 0 = 0 := rfl
  rw [h0, UInt64.xor_zero]

theorem polyAdd_zero_left (a : Array UInt64) : polyAdd #[] a = polyTrim a := by
  rw [polyAdd_comm, polyAdd_zero_right]

theorem polyAdd_trim_left (a b : Array UInt64) : polyAdd (polyTrim a) b = polyAdd a b := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyAdd_trimmed _ _) (polyAdd_trimmed _ _)
  intro i
  rw [polyAdd_getD, polyAdd_getD, polyTrim_getD]

theorem polyAdd_trim_right (a b : Array UInt64) : polyAdd a (polyTrim b) = polyAdd a b := by
  rw [polyAdd_comm, polyAdd_trim_left, polyAdd_comm]

theorem polyAdd_size_le (a b : Array UInt64) : (polyAdd a b).size ≤ max a.size b.size := by
  unfold polyAdd
  have h := polyTrim_size_le (Array.ofFn fun (i : Fin (max a.size b.size)) => a.getD i.val 0 ^^^ b.getD i.val 0)
  simpa using h

def polyMulCoeff (bits : Nat) (mod : UInt64) (a b : Array UInt64) (k : Nat) : Nat → UInt64
  | 0 => 0
  | m + 1 => polyMulCoeff bits mod a b k m ^^^ gfMul bits mod (a.getD m 0) (b.getD (k - m) 0)

def polyMul (bits : Nat) (mod : UInt64) (a b : Array UInt64) : Array UInt64 :=
  if a.size == 0 || b.size == 0 then #[]
  else
    let n := a.size + b.size - 1
    polyTrim (Array.ofFn fun (i : Fin n) => polyMulCoeff bits mod a b i.val (i.val + 1))

private theorem polyMulCoeff_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b : Array UInt64) (k : Nat) :
    ∀ m, fromUint64 bits (polyMulCoeff bits mod a b k m) = polyMulCoeff bits mod a b k m
  | 0 => fromUint64_zero bits
  | m + 1 => by
    simp only [polyMulCoeff, fromUint64_xor, polyMulCoeff_masked bits mod h a b k m]
    congr 1
    exact gfMul_masked bits mod _ _ h

private theorem polyMulCoeff_zero_above (bits : Nat) (mod : UInt64) (a b : Array UInt64) (k : Nat)
    (hk : a.size + b.size ≤ k + 1) :
    ∀ m, m ≤ k + 1 → polyMulCoeff bits mod a b k m = 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp only [polyMulCoeff, polyMulCoeff_zero_above bits mod a b k hk m (by omega), UInt64.zero_xor]
    by_cases hma : m < a.size
    · have hmb : ¬(k - m < b.size) := by omega
      simp [Array.getD, hmb, gfMul_zero_right]
    · simp [Array.getD, hma, gfMul_zero_left]

theorem polyMul_getD (bits : Nat) (mod : UInt64) (a b : Array UInt64) (k : Nat) :
    (polyMul bits mod a b).getD k 0 = polyMulCoeff bits mod a b k (k + 1) := by
  unfold polyMul
  by_cases hab : a.size == 0 || b.size == 0
  · simp only [hab, ↓reduceIte]
    have h0 : a.size = 0 ∨ b.size = 0 := by
      cases ha : a.size == 0 <;> cases hb : b.size == 0 <;> simp_all
    have hz : polyMulCoeff bits mod a b k (k + 1) = 0 := by
      suffices ∀ m, polyMulCoeff bits mod a b k m = 0 from this (k + 1)
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        simp only [polyMulCoeff, ih, UInt64.zero_xor]
        rcases h0 with ha0 | hb0
        · simp [Array.getD, ha0, gfMul_zero_left]
        · simp [Array.getD, hb0, gfMul_zero_right]
    simp [Array.getD, hz]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte, polyTrim_getD]
    have hne : a.size > 0 ∧ b.size > 0 := by
      have ha : a.size ≠ 0 := by intro h; simp [h] at hab
      have hb : b.size ≠ 0 := by intro h; simp [h] at hab
      omega
    by_cases hk : k < a.size + b.size - 1
    · simp [Array.getD, hk]
    · simp only [Array.getD, Array.size_ofFn, hk, ↓reduceDIte]
      exact (polyMulCoeff_zero_above bits mod a b k (by omega) (k + 1) (Nat.le_refl _)).symm

theorem polyMul_trimmed (bits : Nat) (mod : UInt64) (a b : Array UInt64) :
    PolyTrimmed (polyMul bits mod a b) := by
  unfold polyMul
  split
  · intro h; simp at h
  · exact polyTrim_trimmed _

theorem polyMul_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a b : Array UInt64) :
    PolyMasked bits (polyMul bits mod a b) := by
  intro k
  rw [polyMul_getD]
  exact polyMulCoeff_masked bits mod h a b k (k + 1)

private theorem polyMulCoeff_xor_left (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a1 a2 b : Array UInt64) (k : Nat) :
    ∀ m, polyMulCoeff bits mod (polyAdd a1 a2) b k m =
      polyMulCoeff bits mod a1 b k m ^^^ polyMulCoeff bits mod a2 b k m
  | 0 => by simp [polyMulCoeff]
  | m + 1 => by
    simp only [polyMulCoeff, polyMulCoeff_xor_left bits mod h a1 a2 b k m, polyAdd_getD,
      gfMul_xor_left bits mod _ _ _ h]
    calc (polyMulCoeff bits mod a1 b k m ^^^ polyMulCoeff bits mod a2 b k m) ^^^
          (gfMul bits mod (a1.getD m 0) (b.getD (k - m) 0) ^^^
            gfMul bits mod (a2.getD m 0) (b.getD (k - m) 0))
        = polyMulCoeff bits mod a1 b k m ^^^ (polyMulCoeff bits mod a2 b k m ^^^
          (gfMul bits mod (a1.getD m 0) (b.getD (k - m) 0) ^^^
            gfMul bits mod (a2.getD m 0) (b.getD (k - m) 0))) := UInt64.xor_assoc _ _ _
      _ = polyMulCoeff bits mod a1 b k m ^^^ ((polyMulCoeff bits mod a2 b k m ^^^
          gfMul bits mod (a1.getD m 0) (b.getD (k - m) 0)) ^^^
            gfMul bits mod (a2.getD m 0) (b.getD (k - m) 0)) := by rw [UInt64.xor_assoc]
      _ = polyMulCoeff bits mod a1 b k m ^^^ ((gfMul bits mod (a1.getD m 0) (b.getD (k - m) 0) ^^^
          polyMulCoeff bits mod a2 b k m) ^^^
            gfMul bits mod (a2.getD m 0) (b.getD (k - m) 0)) := by rw [UInt64.xor_comm (polyMulCoeff bits mod a2 b k m)]
      _ = polyMulCoeff bits mod a1 b k m ^^^ (gfMul bits mod (a1.getD m 0) (b.getD (k - m) 0) ^^^
          (polyMulCoeff bits mod a2 b k m ^^^
            gfMul bits mod (a2.getD m 0) (b.getD (k - m) 0))) := by rw [UInt64.xor_assoc]
      _ = (polyMulCoeff bits mod a1 b k m ^^^ gfMul bits mod (a1.getD m 0) (b.getD (k - m) 0)) ^^^
          (polyMulCoeff bits mod a2 b k m ^^^ gfMul bits mod (a2.getD m 0) (b.getD (k - m) 0)) := by
            rw [← UInt64.xor_assoc]

theorem polyMul_add_left (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a1 a2 b : Array UInt64) :
    polyMul bits mod (polyAdd a1 a2) b = polyAdd (polyMul bits mod a1 b) (polyMul bits mod a2 b) := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyMul_trimmed _ _ _ _) (polyAdd_trimmed _ _)
  intro k
  rw [polyMul_getD, polyAdd_getD, polyMul_getD, polyMul_getD]
  exact polyMulCoeff_xor_left bits mod h a1 a2 b k (k + 1)

private def xorSum (f : Nat → UInt64) : Nat → UInt64
  | 0 => 0
  | n + 1 => xorSum f n ^^^ f n

private theorem xorSum_congr (f g : Nat → UInt64) :
    ∀ n, (∀ i, i < n → f i = g i) → xorSum f n = xorSum g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [xorSum]
    rw [xorSum_congr f g n (fun i hi => h i (by omega)), h n (by omega)]

private theorem xorSum_zero (f : Nat → UInt64) :
    ∀ n, (∀ i, i < n → f i = 0) → xorSum f n = 0
  | 0, _ => rfl
  | n + 1, h => by
    simp only [xorSum, xorSum_zero f n (fun i hi => h i (by omega)), h n (by omega), UInt64.xor_zero]

private theorem xorSum_xor (f g : Nat → UInt64) :
    ∀ n, xorSum (fun i => f i ^^^ g i) n = xorSum f n ^^^ xorSum g n
  | 0 => by simp [xorSum]
  | n + 1 => by
    simp only [xorSum, xorSum_xor f g n]
    calc (xorSum f n ^^^ xorSum g n) ^^^ (f n ^^^ g n)
        = xorSum f n ^^^ (xorSum g n ^^^ (f n ^^^ g n)) := UInt64.xor_assoc _ _ _
      _ = xorSum f n ^^^ ((xorSum g n ^^^ f n) ^^^ g n) := by rw [UInt64.xor_assoc]
      _ = xorSum f n ^^^ ((f n ^^^ xorSum g n) ^^^ g n) := by rw [UInt64.xor_comm (xorSum g n)]
      _ = xorSum f n ^^^ (f n ^^^ (xorSum g n ^^^ g n)) := by rw [UInt64.xor_assoc]
      _ = (xorSum f n ^^^ f n) ^^^ (xorSum g n ^^^ g n) := by rw [← UInt64.xor_assoc]

private theorem xorSum_gfMul_left (bits : Nat) (mod c : UInt64) (f : Nat → UInt64) :
    ∀ n, gfMul bits mod c (xorSum f n) = xorSum (fun i => gfMul bits mod c (f i)) n
  | 0 => by simp [xorSum, gfMul_zero_right]
  | n + 1 => by
    simp only [xorSum, gfMul_xor_right, xorSum_gfMul_left bits mod c f n]

private theorem xorSum_gfMul_right (bits : Nat) (mod c : UInt64) (h : ValidField bits mod) (f : Nat → UInt64) :
    ∀ n, gfMul bits mod (xorSum f n) c = xorSum (fun i => gfMul bits mod (f i) c) n
  | 0 => by simp [xorSum, gfMul_zero_left]
  | n + 1 => by
    simp only [xorSum, gfMul_xor_left bits mod _ _ c h, xorSum_gfMul_right bits mod c h f n]

private theorem xorSum_single (f : Nat → UInt64) (j : Nat) :
    ∀ n, j < n → (∀ i, i < n → i ≠ j → f i = 0) → xorSum f n = f j
  | 0, hj, _ => by omega
  | n + 1, hj, hzero => by
    simp only [xorSum]
    by_cases hjn : j = n
    · subst hjn
      rw [xorSum_zero f j (fun i hi => hzero i (by omega) (by omega)), UInt64.zero_xor]
    · rw [xorSum_single f j n (by omega) (fun i hi hne => hzero i (by omega) hne),
        hzero n (by omega) (Ne.symm hjn), UInt64.xor_zero]

private theorem xorSum_rev (f : Nat → UInt64) :
    ∀ n, xorSum (fun i => f (n - 1 - i)) n = xorSum f n
  | 0 => rfl
  | n + 1 => by
    have hsplit : ∀ m (g : Nat → UInt64), xorSum g (m + 1) = g 0 ^^^ xorSum (fun i => g (i + 1)) m := by
      intro m g
      induction m with
      | zero => simp [xorSum, UInt64.zero_xor, UInt64.xor_zero]
      | succ p ih =>
        change xorSum g (p + 1) ^^^ g (p + 1) = g 0 ^^^ (xorSum (fun i => g (i + 1)) p ^^^ g (p + 1))
        rw [ih, UInt64.xor_assoc]
    have hcongr : xorSum (fun i => f (n + 1 - 1 - i)) (n + 1) = xorSum (fun i => f (n - i)) (n + 1) := by
      apply xorSum_congr; intro i _; congr 1
    rw [hcongr, hsplit n (fun i => f (n - i))]
    simp only [Nat.sub_zero, xorSum]
    rw [UInt64.xor_comm (f n)]
    congr 1
    have heq : xorSum (fun i => f (n - (i + 1))) n = xorSum (fun i => f (n - 1 - i)) n := by
      apply xorSum_congr
      intro i _
      congr 1
      omega
    rw [heq, xorSum_rev f n]

private theorem xorSum_swap (f : Nat → Nat → UInt64) :
    ∀ m n, xorSum (fun i => xorSum (fun j => f i j) n) m =
      xorSum (fun j => xorSum (fun i => f i j) m) n
  | 0, n => by
    simp only [xorSum]
    exact (xorSum_zero _ n (fun _ _ => rfl)).symm
  | m + 1, n => by
    simp only [xorSum, xorSum_swap f m n, ← xorSum_xor]

private theorem polyMulCoeff_eq_xorSum (bits : Nat) (mod : UInt64) (a b : Array UInt64) (k : Nat) :
    ∀ m, polyMulCoeff bits mod a b k m = xorSum (fun i => gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) m
  | 0 => rfl
  | m + 1 => by simp only [polyMulCoeff, xorSum, polyMulCoeff_eq_xorSum bits mod a b k m]

theorem polyMul_comm (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a b : Array UInt64) :
    polyMul bits mod a b = polyMul bits mod b a := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyMul_trimmed _ _ _ _) (polyMul_trimmed _ _ _ _)
  intro k
  rw [polyMul_getD, polyMul_getD, polyMulCoeff_eq_xorSum, polyMulCoeff_eq_xorSum]
  rw [← xorSum_rev (fun i => gfMul bits mod (b.getD i 0) (a.getD (k - i) 0)) (k + 1)]
  apply xorSum_congr
  intro i hi
  have hsub1 : k + 1 - 1 - i = k - i := by omega
  have hsub2 : k - (k - i) = i := by omega
  rw [hsub1, hsub2, gfMul_comm bits mod _ _ h]

theorem polyMul_add_right (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a b1 b2 : Array UInt64) :
    polyMul bits mod a (polyAdd b1 b2) = polyAdd (polyMul bits mod a b1) (polyMul bits mod a b2) := by
  rw [polyMul_comm bits mod h a _, polyMul_add_left bits mod h,
    polyMul_comm bits mod h b1 a, polyMul_comm bits mod h b2 a]

theorem polyMul_trim_left (bits : Nat) (mod : UInt64) (a b : Array UInt64) :
    polyMul bits mod (polyTrim a) b = polyMul bits mod a b := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyMul_trimmed _ _ _ _) (polyMul_trimmed _ _ _ _)
  intro k
  rw [polyMul_getD, polyMul_getD, polyMulCoeff_eq_xorSum, polyMulCoeff_eq_xorSum]
  apply xorSum_congr
  intro i _
  rw [polyTrim_getD]

theorem polyMul_trim_right (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a b : Array UInt64) :
    polyMul bits mod a (polyTrim b) = polyMul bits mod a b := by
  rw [polyMul_comm bits mod h a _, polyMul_trim_left, polyMul_comm bits mod h b a]

theorem polyMul_zero_left (bits : Nat) (mod : UInt64) (b : Array UInt64) :
    polyMul bits mod #[] b = #[] := by
  simp [polyMul]

theorem polyMul_zero_right (bits : Nat) (mod : UInt64) (a : Array UInt64) :
    polyMul bits mod a #[] = #[] := by
  simp [polyMul]

theorem polyMul_one_left (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (b : Array UInt64) (hb : PolyMasked bits b) :
    polyMul bits mod #[1] b = polyTrim b := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyMul_trimmed _ _ _ _) (polyTrim_trimmed b)
  intro k
  rw [polyMul_getD, polyTrim_getD, polyMulCoeff_eq_xorSum]
  rw [xorSum_single _ 0 (k + 1) (by omega)]
  · have hg0 : (#[(1 : UInt64)]).getD 0 0 = 1 := rfl
    rw [hg0, Nat.sub_zero, gfMul_one_left bits mod _ h, hb k]
  · intro i _ hne
    have h0 : (#[(1 : UInt64)]).getD i 0 = 0 := by
      simp [Array.getD, show ¬(i < 1) by omega]
    rw [h0, gfMul_zero_left]

theorem polyMul_one_right (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) :
    polyMul bits mod a #[1] = polyTrim a := by
  rw [polyMul_comm bits mod h a #[1], polyMul_one_left bits mod h a ha]

private theorem xorSum_shift (f : Nat → UInt64) (s : Nat) :
    ∀ n, xorSum (fun i => if s ≤ i then f (i - s) else 0) (s + n) = xorSum f n
  | 0 => by
    rw [Nat.add_zero]
    apply xorSum_zero
    intro i hi
    simp [show ¬(s ≤ i) by omega]
  | n + 1 => by
    rw [← Nat.add_assoc, xorSum, xorSum, xorSum_shift f s n]
    simp [show s ≤ s + n by omega]

theorem polyMul_assoc (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a b c : Array UInt64) :
    polyMul bits mod (polyMul bits mod a b) c = polyMul bits mod a (polyMul bits mod b c) := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyMul_trimmed _ _ _ _) (polyMul_trimmed _ _ _ _)
  intro k
  rw [polyMul_getD, polyMul_getD, polyMulCoeff_eq_xorSum, polyMulCoeff_eq_xorSum]
  have hlhs : xorSum (fun i => gfMul bits mod ((polyMul bits mod a b).getD i 0) (c.getD (k - i) 0)) (k + 1) =
      xorSum (fun i => xorSum (fun j =>
        if j ≤ i then gfMul bits mod (gfMul bits mod (a.getD j 0) (b.getD (i - j) 0)) (c.getD (k - i) 0) else 0) (k + 1)) (k + 1) := by
    apply xorSum_congr
    intro i hi
    rw [polyMul_getD, polyMulCoeff_eq_xorSum, xorSum_gfMul_right bits mod _ h]
    have hext : ∀ m, i + 1 ≤ m →
        xorSum (fun j => if j ≤ i then gfMul bits mod (gfMul bits mod (a.getD j 0) (b.getD (i - j) 0)) (c.getD (k - i) 0) else 0) m =
        xorSum (fun j => gfMul bits mod (gfMul bits mod (a.getD j 0) (b.getD (i - j) 0)) (c.getD (k - i) 0)) (i + 1) := by
      intro m hm
      obtain ⟨d, rfl⟩ : ∃ d, m = (i + 1) + d := ⟨m - (i + 1), by omega⟩
      induction d with
      | zero =>
        rw [Nat.add_zero]
        apply xorSum_congr
        intro j hj
        simp [show j ≤ i by omega]
      | succ p ih =>
        rw [← Nat.add_assoc, xorSum, ih (by omega)]
        simp [show ¬(i + 1 + p ≤ i) by omega]
    exact (hext (k + 1) (by omega)).symm
  have hrhs : xorSum (fun j => gfMul bits mod (a.getD j 0) ((polyMul bits mod b c).getD (k - j) 0)) (k + 1) =
      xorSum (fun j => xorSum (fun i =>
        if j ≤ i then gfMul bits mod (a.getD j 0) (gfMul bits mod (b.getD (i - j) 0) (c.getD (k - i) 0)) else 0) (k + 1)) (k + 1) := by
    apply xorSum_congr
    intro j hj
    rw [polyMul_getD, polyMulCoeff_eq_xorSum, xorSum_gfMul_left]
    have hlen : k + 1 = j + (k - j + 1) := by omega
    conv => rhs; rw [hlen]
    rw [← xorSum_shift (fun m => gfMul bits mod (a.getD j 0) (gfMul bits mod (b.getD m 0) (c.getD (k - j - m) 0))) j (k - j + 1)]
    apply xorSum_congr
    intro i _
    by_cases hji : j ≤ i
    · simp only [hji, ↓reduceIte]
      have hsub : k - j - (i - j) = k - i := by omega
      rw [hsub]
    · simp [hji]
  rw [hlhs, hrhs, xorSum_swap]
  apply xorSum_congr
  intro j hj
  apply xorSum_congr
  intro i hi
  by_cases hji : j ≤ i
  · simp only [hji, ↓reduceIte]
    exact gfMul_assoc bits mod _ _ _ h
  · simp [hji]

theorem polyMul_lead_coeff (bits : Nat) (mod : UInt64) (a b : Array UInt64)
    (ha : a.size > 0) (hb : b.size > 0) :
    (polyMul bits mod a b).getD (a.size + b.size - 2) 0 =
      gfMul bits mod (a[a.size - 1]'(Nat.sub_lt ha Nat.zero_lt_one))
                     (b[b.size - 1]'(Nat.sub_lt hb Nat.zero_lt_one)) := by
  rw [polyMul_getD, polyMulCoeff_eq_xorSum]
  rw [xorSum_single _ (a.size - 1) (a.size + b.size - 2 + 1) (by omega)]
  · have hsub : a.size + b.size - 2 - (a.size - 1) = b.size - 1 := by omega
    rw [hsub]
    simp [Array.getD, show a.size - 1 < a.size by omega, show b.size - 1 < b.size by omega]
  · intro i _ hne
    by_cases hia : i < a.size
    · have hge : ¬(a.size + b.size - 2 - i < b.size) := by omega
      simp [Array.getD, hge, gfMul_zero_right]
    · simp [Array.getD, hia, gfMul_zero_left]

theorem polyMul_size_le (bits : Nat) (mod : UInt64) (a b : Array UInt64) :
    (polyMul bits mod a b).size ≤ a.size + b.size - 1 := by
  unfold polyMul
  split
  · simp
  · have h := polyTrim_size_le (Array.ofFn fun (i : Fin (a.size + b.size - 1)) => polyMulCoeff bits mod a b i.val (i.val + 1))
    simpa using h

theorem polyMul_size_of_lead_ne_zero (bits : Nat) (mod : UInt64) (a b : Array UInt64)
    (ha : a.size > 0) (hb : b.size > 0)
    (hlead : gfMul bits mod (a[a.size - 1]'(Nat.sub_lt ha Nat.zero_lt_one))
                            (b[b.size - 1]'(Nat.sub_lt hb Nat.zero_lt_one)) ≠ 0) :
    (polyMul bits mod a b).size = a.size + b.size - 1 := by
  have hle := polyMul_size_le bits mod a b
  have hget := polyMul_lead_coeff bits mod a b ha hb
  by_cases hlt : (polyMul bits mod a b).size < a.size + b.size - 1
  · have h0 : (polyMul bits mod a b).getD (a.size + b.size - 2) 0 = 0 := by
      simp [Array.getD, show ¬(a.size + b.size - 2 < (polyMul bits mod a b).size) by omega]
    rw [h0] at hget
    exact absurd hget.symm hlead
  · omega

theorem polyMul_size_of_field (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a b : Array UInt64) (hta : PolyTrimmed a) (htb : PolyTrimmed b)
    (hma : PolyMasked bits a) (hmb : PolyMasked bits b)
    (ha : a.size > 0) (hb : b.size > 0) :
    (polyMul bits mod a b).size = a.size + b.size - 1 := by
  apply polyMul_size_of_lead_ne_zero bits mod a b ha hb
  have ham : fromUint64 bits (a[a.size - 1]'(Nat.sub_lt ha Nat.zero_lt_one)) =
      a[a.size - 1]'(Nat.sub_lt ha Nat.zero_lt_one) := by
    have := hma (a.size - 1)
    simpa [Array.getD, show a.size - 1 < a.size by omega] using this
  have hbm : fromUint64 bits (b[b.size - 1]'(Nat.sub_lt hb Nat.zero_lt_one)) =
      b[b.size - 1]'(Nat.sub_lt hb Nat.zero_lt_one) := by
    have := hmb (b.size - 1)
    simpa [Array.getD, show b.size - 1 < b.size by omega] using this
  intro h0
  rw [gfMul_eq_zero_iff bits mod _ _ hf ham hbm] at h0
  rcases h0 with h1 | h2
  · exact hta ha h1
  · exact htb hb h2

theorem polyMul_monic (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b : Array UInt64) (ha : PolyMonic a) (hb : PolyMonic b) :
    PolyMonic (polyMul bits mod a b) ∧ (polyMul bits mod a b).size = a.size + b.size - 1 := by
  rcases ha with ⟨hap, ha1⟩
  rcases hb with ⟨hbp, hb1⟩
  have h1 : gfMul bits mod (a[a.size - 1]'(Nat.sub_lt hap Nat.zero_lt_one))
      (b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one)) = 1 := by
    rw [ha1, hb1, gfMul_one_left bits mod 1 h, fromUint64_one bits h.1]
  have hsz := polyMul_size_of_lead_ne_zero bits mod a b hap hbp (by rw [h1]; decide)
  refine ⟨⟨by omega, ?_⟩, hsz⟩
  have hget := polyMul_lead_coeff bits mod a b hap hbp
  rw [h1] at hget
  have hidx : (polyMul bits mod a b).size - 1 = a.size + b.size - 2 := by omega
  have hlt : a.size + b.size - 2 < (polyMul bits mod a b).size := by omega
  simp only [Array.getD, hlt, ↓reduceDIte] at hget
  simpa [hidx] using hget

def polyEvalSum (bits : Nat) (mod : UInt64) (p : Array UInt64) (x : UInt64) : Nat → UInt64
  | 0 => 0
  | k + 1 => polyEvalSum bits mod p x k ^^^ gfMul bits mod (p.getD k 0) (gfPow bits mod x k)

private theorem polyEvalLoop_eq (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (x : UInt64) :
    ∀ k acc, fromUint64 bits acc = acc →
      polyEvalLoop bits mod p x k acc =
        gfMul bits mod acc (gfPow bits mod x k) ^^^ polyEvalSum bits mod p x k
  | 0, acc, hacc => by
    simp only [polyEvalLoop, polyEvalSum, gfPow, fromUint64_one bits h.1,
      gfMul_one_right bits mod acc h, hacc, UInt64.xor_zero]
  | k + 1, acc, hacc => by
    simp only [polyEvalLoop]
    have hnext_mask : fromUint64 bits (gfMul bits mod acc x ^^^ p.getD k 0) =
        gfMul bits mod acc x ^^^ p.getD k 0 := by
      rw [fromUint64_xor, hp k]
      congr 1
      exact gfMul_masked bits mod acc x h
    rw [polyEvalLoop_eq bits mod h p hp x k _ hnext_mask, polyEvalSum,
      gfMul_xor_left bits mod _ _ _ h, gfMul_assoc bits mod acc x _ h,
      gfMul_comm bits mod x (gfPow bits mod x k) h, ← gfPow_succ,
      UInt64.xor_assoc, UInt64.xor_comm (gfMul bits mod (p.getD k 0) (gfPow bits mod x k))]

theorem polyEval_eq_sum (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (x : UInt64) :
    polyEval bits mod p x = polyEvalSum bits mod p x p.size := by
  unfold polyEval
  rw [polyEvalLoop_eq bits mod h p hp x p.size 0 (fromUint64_zero bits),
    gfMul_zero_left, UInt64.zero_xor]

private theorem polyEvalSum_eq_xorSum (bits : Nat) (mod : UInt64) (p : Array UInt64) (x : UInt64) :
    ∀ n, polyEvalSum bits mod p x n = xorSum (fun k => gfMul bits mod (p.getD k 0) (gfPow bits mod x k)) n
  | 0 => rfl
  | n + 1 => by simp only [polyEvalSum, xorSum, polyEvalSum_eq_xorSum bits mod p x n]

private theorem polyEvalSum_extend (bits : Nat) (mod : UInt64) (p : Array UInt64) (x : UInt64) :
    ∀ n, p.size ≤ n → polyEvalSum bits mod p x n = polyEvalSum bits mod p x p.size
  | 0, hle => by
    have : p.size = 0 := by omega
    rw [this]
  | n + 1, hle => by
    by_cases heq : p.size = n + 1
    · rw [heq]
    · simp only [polyEvalSum, Array.getD, show ¬(n < p.size) by omega, ↓reduceDIte,
        gfMul_zero_left, UInt64.xor_zero]
      exact polyEvalSum_extend bits mod p x n (by omega)

theorem polyEval_eq_sum_ge (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (x : UInt64) (n : Nat) (hn : p.size ≤ n) :
    polyEval bits mod p x = polyEvalSum bits mod p x n := by
  rw [polyEval_eq_sum bits mod h p hp x, polyEvalSum_extend bits mod p x n hn]

theorem polyEval_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (x : UInt64) :
    fromUint64 bits (polyEval bits mod p x) = polyEval bits mod p x := by
  rw [polyEval_eq_sum bits mod h p hp x]
  suffices ∀ k, fromUint64 bits (polyEvalSum bits mod p x k) = polyEvalSum bits mod p x k from this p.size
  intro k
  induction k with
  | zero => exact fromUint64_zero bits
  | succ m ih =>
    simp only [polyEvalSum, fromUint64_xor, ih]
    congr 1
    exact gfMul_masked bits mod _ _ h

theorem polyEval_empty (bits : Nat) (mod x : UInt64) :
    polyEval bits mod #[] x = 0 := rfl

theorem polyEval_const (bits : Nat) (mod c x : UInt64) (h : ValidField bits mod)
    (hc : fromUint64 bits c = c) :
    polyEval bits mod #[c] x = c := by
  rw [polyEval_eq_sum bits mod h #[c] (polyMasked_singleton bits c hc) x]
  simp [polyEvalSum, gfPow, fromUint64_one bits h.1, gfMul_one_right bits mod c h, hc, Array.getD]

theorem polyEval_polyTrim (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (x : UInt64) :
    polyEval bits mod (polyTrim p) x = polyEval bits mod p x := by
  have hle := polyTrim_size_le p
  rw [polyEval_eq_sum_ge bits mod h (polyTrim p) (polyTrim_masked bits p hp) x p.size hle,
    polyEval_eq_sum bits mod h p hp x, polyEvalSum_eq_xorSum, polyEvalSum_eq_xorSum]
  apply xorSum_congr
  intro k _
  rw [polyTrim_getD]

theorem polyEval_polyAdd (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b : Array UInt64) (ha : PolyMasked bits a) (hb : PolyMasked bits b) (x : UInt64) :
    polyEval bits mod (polyAdd a b) x = polyEval bits mod a x ^^^ polyEval bits mod b x := by
  let n := max a.size b.size
  rw [polyEval_eq_sum_ge bits mod h (polyAdd a b) (polyAdd_masked bits a b ha hb) x n (polyAdd_size_le a b),
    polyEval_eq_sum_ge bits mod h a ha x n (Nat.le_max_left _ _),
    polyEval_eq_sum_ge bits mod h b hb x n (Nat.le_max_right _ _),
    polyEvalSum_eq_xorSum, polyEvalSum_eq_xorSum, polyEvalSum_eq_xorSum, ← xorSum_xor]
  apply xorSum_congr
  intro k _
  rw [polyAdd_getD, gfMul_xor_left bits mod _ _ _ h]

theorem polyEval_polyMul (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b : Array UInt64) (ha : PolyMasked bits a) (hb : PolyMasked bits b) (x : UInt64) :
    polyEval bits mod (polyMul bits mod a b) x =
      gfMul bits mod (polyEval bits mod a x) (polyEval bits mod b x) := by
  by_cases hab : a.size = 0 ∨ b.size = 0
  · rcases hab with ha0 | hb0
    · have hae : a = #[] := Array.eq_empty_of_size_eq_zero ha0
      subst hae
      simp [polyMul_zero_left, polyEval_empty, gfMul_zero_left]
    · have hbe : b = #[] := Array.eq_empty_of_size_eq_zero hb0
      subst hbe
      simp [polyMul_zero_right, polyEval_empty, gfMul_zero_right]
  · have hap : a.size > 0 := by omega
    have hbp : b.size > 0 := by omega
    let n := a.size + b.size - 1
    rw [polyEval_eq_sum_ge bits mod h (polyMul bits mod a b) (polyMul_masked bits mod h a b) x n
        (polyMul_size_le bits mod a b),
      polyEval_eq_sum bits mod h a ha x,
      polyEval_eq_sum bits mod h b hb x,
      polyEvalSum_eq_xorSum, polyEvalSum_eq_xorSum, polyEvalSum_eq_xorSum]
    rw [xorSum_gfMul_right bits mod _ h]
    have hinner : xorSum (fun i => gfMul bits mod (gfMul bits mod (a.getD i 0) (gfPow bits mod x i))
          (xorSum (fun j => gfMul bits mod (b.getD j 0) (gfPow bits mod x j)) b.size)) a.size =
        xorSum (fun i => xorSum (fun j =>
          gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD j 0)) (gfPow bits mod x (i + j))) b.size) a.size := by
      apply xorSum_congr
      intro i _
      rw [xorSum_gfMul_left]
      apply xorSum_congr
      intro j _
      rw [gfPow_add bits mod x h i j]
      calc gfMul bits mod (gfMul bits mod (a.getD i 0) (gfPow bits mod x i))
            (gfMul bits mod (b.getD j 0) (gfPow bits mod x j))
          = gfMul bits mod (a.getD i 0) (gfMul bits mod (gfPow bits mod x i)
            (gfMul bits mod (b.getD j 0) (gfPow bits mod x j))) := gfMul_assoc bits mod _ _ _ h
        _ = gfMul bits mod (a.getD i 0) (gfMul bits mod (gfMul bits mod (gfPow bits mod x i) (b.getD j 0))
            (gfPow bits mod x j)) := by rw [← gfMul_assoc bits mod (gfPow bits mod x i) _ _ h]
        _ = gfMul bits mod (a.getD i 0) (gfMul bits mod (gfMul bits mod (b.getD j 0) (gfPow bits mod x i))
            (gfPow bits mod x j)) := by rw [gfMul_comm bits mod (gfPow bits mod x i) (b.getD j 0) h]
        _ = gfMul bits mod (a.getD i 0) (gfMul bits mod (b.getD j 0)
            (gfMul bits mod (gfPow bits mod x i) (gfPow bits mod x j))) := by rw [gfMul_assoc bits mod (b.getD j 0) _ _ h]
        _ = gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD j 0))
            (gfMul bits mod (gfPow bits mod x i) (gfPow bits mod x j)) := (gfMul_assoc bits mod _ _ _ h).symm
    rw [hinner]
    have hlhs : xorSum (fun k => gfMul bits mod ((polyMul bits mod a b).getD k 0) (gfPow bits mod x k)) n =
        xorSum (fun k => xorSum (fun i =>
          if i ≤ k then gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k) else 0) a.size) n := by
      apply xorSum_congr
      intro k hk
      rw [polyMul_getD, polyMulCoeff_eq_xorSum, xorSum_gfMul_right bits mod _ h]
      by_cases hka : k + 1 ≤ a.size
      · have hex : ∀ d, xorSum (fun i => if i ≤ k then gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k) else 0) ((k + 1) + d) =
            xorSum (fun i => gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k)) (k + 1) := by
          intro d
          induction d with
          | zero =>
            rw [Nat.add_zero]
            apply xorSum_congr
            intro i hi
            simp [show i ≤ k by omega]
          | succ p ih =>
            rw [← Nat.add_assoc, xorSum, ih]
            simp [show ¬(k + 1 + p ≤ k) by omega]
        have hsz : a.size = (k + 1) + (a.size - (k + 1)) := by omega
        rw [hsz, hex]
      · have hex : ∀ d, xorSum (fun i => gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k)) (a.size + d) =
            xorSum (fun i => if i ≤ k then gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k) else 0) a.size := by
          intro d
          induction d with
          | zero =>
            rw [Nat.add_zero]
            apply xorSum_congr
            intro i hi
            simp [show i ≤ k by omega]
          | succ p ih =>
            rw [← Nat.add_assoc, xorSum, ih]
            have hna : ¬(a.size + p < a.size) := by omega
            simp [Array.getD, hna, gfMul_zero_left]
        have hsz : k + 1 = a.size + (k + 1 - a.size) := by omega
        rw [hsz, hex]
    rw [hlhs, xorSum_swap]
    apply xorSum_congr
    intro i hi
    have htail : ∀ m, i + b.size ≤ m →
        xorSum (fun k => if i ≤ k then gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k) else 0) m =
        xorSum (fun k => if i ≤ k then gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD (k - i) 0)) (gfPow bits mod x k) else 0) (i + b.size) := by
      intro m hm
      obtain ⟨d, rfl⟩ : ∃ d, m = (i + b.size) + d := ⟨m - (i + b.size), by omega⟩
      induction d with
      | zero => rfl
      | succ p ih =>
        rw [← Nat.add_assoc, xorSum, ih (by omega)]
        have hnb : ¬(i + b.size + p - i < b.size) := by omega
        simp [Array.getD, hnb, gfMul_zero_right, gfMul_zero_left]
    rw [htail n (by omega)]
    rw [← xorSum_shift (fun j => gfMul bits mod (gfMul bits mod (a.getD i 0) (b.getD j 0)) (gfPow bits mod x (i + j))) i b.size]
    apply xorSum_congr
    intro k _
    by_cases hik : i ≤ k
    · simp only [hik, ↓reduceIte]
      congr 2
      omega
    · simp [hik]

theorem makeMonic_size (bits : Nat) (mod : UInt64) (a : Array UInt64) :
    (makeMonic bits mod a).size = a.size := by
  unfold makeMonic
  split
  · dsimp only
    split <;> simp
  · rfl

theorem makeMonic_monic (bits : Nat) (mod : UInt64) (a : Array UInt64)
    (hpos : a.size > 0) (hlead : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ 0) :
    PolyMonic (makeMonic bits mod a) := by
  unfold makeMonic
  simp only [hpos, ↓reduceDIte]
  by_cases h1 : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = 1
  · simp only [h1, show ((1 : UInt64) == 0) = false by decide, beq_self_eq_true, Bool.false_or, ↓reduceIte]
    exact ⟨hpos, h1⟩
  · have hcond : ((a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) == 0) ||
        (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) == 1)) = false := by
      simp [hlead, h1]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by simp [hpos], ?_⟩
    simp [show a.size - 1 + 1 = a.size by omega]

theorem makeMonic_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) :
    PolyMasked bits (makeMonic bits mod a) := by
  unfold makeMonic
  split
  · dsimp only
    split
    · exact ha
    · intro i
      by_cases hi : i < a.size
      · rw [getD_of_lt _ i (by simp [hi]), Array.getElem_ofFn]
        split
        · exact fromUint64_one bits h.1
        · exact gfMul_masked bits mod _ _ h
      · simp [Array.getD, hi, fromUint64_zero]
  · exact ha

theorem makeMonic_idem (bits : Nat) (mod : UInt64) (a : Array UInt64) :
    makeMonic bits mod (makeMonic bits mod a) = makeMonic bits mod a := by
  by_cases hpos : a.size > 0
  · by_cases h0 : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = 0
    · unfold makeMonic
      simp [hpos, h0]
    · obtain ⟨hp, h1⟩ := makeMonic_monic bits mod a hpos h0
      exact makeMonic_id_when_monic bits mod (makeMonic bits mod a) hp h1
  · unfold makeMonic
    simp [hpos]

theorem makeMonic_eq_scale (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) (hpos : a.size > 0)
    (hlead : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ 0) :
    makeMonic bits mod a =
      polyMul bits mod #[gfInv bits mod (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))] a := by
  have hm := makeMonic_monic bits mod a hpos hlead
  apply polyTrim_eq_of_trimmed_getD _ _ hm.trimmed (polyMul_trimmed _ _ _ _)
  intro k
  rw [polyMul_getD, polyMulCoeff_eq_xorSum]
  rw [xorSum_single _ 0 (k + 1) (by omega)]
  · have hg0 : (#[gfInv bits mod (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))]).getD 0 0 =
        gfInv bits mod (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) := rfl
    rw [hg0, Nat.sub_zero]
    unfold makeMonic
    simp only [hpos, ↓reduceDIte]
    have hlm : fromUint64 bits (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
        a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
      have := ha (a.size - 1)
      simpa [Array.getD, show a.size - 1 < a.size by omega] using this
    by_cases h1 : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = 1
    · simp only [h1, show ((1 : UInt64) == 0) = false by decide, beq_self_eq_true, Bool.false_or, ↓reduceIte]
      rw [gfInv_one bits mod hf.1 hf.2.1, gfMul_one_left bits mod _ hf.1, ha k]
    · have hcond : ((a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) == 0) ||
          (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) == 1)) = false := by
        simp [hlead, h1]
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k < a.size
      · rw [getD_of_lt _ k (by simp [hk]), Array.getElem_ofFn, getD_of_lt a k hk]
        by_cases hlast : k + 1 = a.size
        · have hkeq : k = a.size - 1 := by omega
          subst hkeq
          have hlast' : a.size - 1 + 1 = a.size := by omega
          simp only [hlast', beq_self_eq_true, ↓reduceIte]
          exact (gfMul_inv_left bits mod _ hf hlm hlead).symm
        · have hne : (k + 1 == a.size) = false := by simp [hlast]
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
      · rw [getD_of_ge _ k (by simp [hk]), getD_of_ge a k hk, gfMul_zero_right]
  · intro i _ hne
    have h0 : (#[gfInv bits mod (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))]).getD i 0 = 0 := by
      simp [Array.getD, show ¬(i < 1) by omega]
    rw [h0, gfMul_zero_left]

theorem makeMonic_poly_factor (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) (hpos : a.size > 0)
    (hlead : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ 0) :
    polyTrim a = polyMul bits mod #[a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)] (makeMonic bits mod a) := by
  rw [makeMonic_eq_scale bits mod hf a ha hpos hlead, ← polyMul_assoc bits mod hf.1]
  have hlm : fromUint64 bits (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
      a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
    have := ha (a.size - 1)
    simpa [Array.getD, show a.size - 1 < a.size by omega] using this
  have h1trim : PolyTrimmed #[1] := by
    intro _
    show (1 : UInt64) ≠ 0
    decide
  have hmul1 : polyMul bits mod #[a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)]
      #[gfInv bits mod (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))] = #[1] := by
    apply polyTrim_eq_of_trimmed_getD _ _ (polyMul_trimmed _ _ _ _) h1trim
    intro k
    rw [polyMul_getD, polyMulCoeff_eq_xorSum]
    cases k with
    | zero =>
      simp only [xorSum, UInt64.zero_xor, Nat.sub_zero, Array.getD, Array.size_singleton,
        Nat.zero_lt_one, ↓reduceDIte]
      exact gfMul_inv_right bits mod _ hf hlm hlead
    | succ m =>
      rw [xorSum_zero]
      · simp [Array.getD]
      · intro i hi
        cases i with
        | zero => simp [Array.getD, gfMul_zero_right]
        | succ _ => simp [Array.getD, gfMul_zero_left]
  rw [hmul1, polyMul_one_left bits mod hf.1 a ha]

theorem makeMonic_eval (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) (hpos : a.size > 0)
    (hlead : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ 0) (r : UInt64) :
    polyEval bits mod (makeMonic bits mod a) r =
      gfMul bits mod (gfInv bits mod (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)))
                     (polyEval bits mod a r) := by
  rw [makeMonic_eq_scale bits mod hf a ha hpos hlead,
    polyEval_polyMul bits mod hf.1 _ a
      (polyMasked_singleton bits _ (gfInv_masked bits mod _ hf.1)) ha r,
    polyEval_const bits mod _ r hf.1 (gfInv_masked bits mod _ hf.1)]

theorem makeMonic_root_iff (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) (hpos : a.size > 0)
    (hlead : a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ 0) (r : UInt64) :
    polyEval bits mod (makeMonic bits mod a) r = 0 ↔ polyEval bits mod a r = 0 := by
  rw [makeMonic_eval bits mod hf a ha hpos hlead r]
  have hlm : fromUint64 bits (a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
      a[a.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
    have := ha (a.size - 1)
    simpa [Array.getD, show a.size - 1 < a.size by omega] using this
  rw [gfMul_eq_zero_iff bits mod _ _ hf (gfInv_masked bits mod _ hf.1)
    (polyEval_masked bits mod hf.1 a ha r)]
  have hne := gfInv_ne_zero bits mod _ hf hlm hlead
  simp [hne]

theorem sqr_getD (bits : Nat) (mod : UInt64) (p : Array UInt64) (i : Nat) :
    (sqr bits mod p).getD i 0 =
      if i % 2 == 1 then 0 else gfSqr bits mod (p.getD (i / 2) 0) := by
  unfold sqr
  by_cases hp : p.size = 0
  · simp only [hp, beq_self_eq_true, ↓reduceIte]
    have hpe : p = #[] := Array.eq_empty_of_size_eq_zero hp
    subst hpe
    split <;> simp [Array.getD, gfSqr_zero]
  · have hne : (p.size == 0) = false := by simp [hp]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, polyTrim_getD]
    by_cases hi : i < p.size * 2 - 1
    · simp [Array.getD, hi]
    · simp only [Array.getD, Array.size_ofFn, hi, ↓reduceDIte]
      split
      · rfl
      · rename_i hmod
        have hdiv : ¬(i / 2 < p.size) := by
          have : i % 2 = 0 := by simp at hmod; omega
          omega
        simp [hdiv, gfSqr_zero]

theorem sqr_trimmed (bits : Nat) (mod : UInt64) (p : Array UInt64) :
    PolyTrimmed (sqr bits mod p) := by
  unfold sqr
  split
  · intro h; simp at h
  · exact polyTrim_trimmed _

theorem sqr_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (p : Array UInt64) :
    PolyMasked bits (sqr bits mod p) := by
  intro i
  rw [sqr_getD]
  split
  · exact fromUint64_zero bits
  · exact gfSqr_masked bits mod _ h

theorem sqr_size_le (bits : Nat) (mod : UInt64) (p : Array UInt64) :
    (sqr bits mod p).size ≤ p.size * 2 - 1 := by
  unfold sqr
  split
  · simp
  · have h := polyTrim_size_le (Array.ofFn fun (i : Fin (p.size * 2 - 1)) =>
      if (i.val % 2 == 1) = true then 0 else gfSqr bits mod (p.getD (i.val / 2) 0))
    simpa using h

theorem sqr_polyAdd (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (a b : Array UInt64) :
    sqr bits mod (polyAdd a b) = polyAdd (sqr bits mod a) (sqr bits mod b) := by
  apply polyTrim_eq_of_trimmed_getD _ _ (sqr_trimmed _ _ _) (polyAdd_trimmed _ _)
  intro i
  rw [polyAdd_getD, sqr_getD, sqr_getD, sqr_getD, polyAdd_getD]
  split
  · simp
  · exact gfSqr_xor bits mod _ _ h

theorem sqr_trim (bits : Nat) (mod : UInt64) (p : Array UInt64) :
    sqr bits mod (polyTrim p) = sqr bits mod p := by
  apply polyTrim_eq_of_trimmed_getD _ _ (sqr_trimmed _ _ _) (sqr_trimmed _ _ _)
  intro i
  rw [sqr_getD, sqr_getD, polyTrim_getD]

theorem sqr_eval (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (r : UInt64) :
    polyEval bits mod (sqr bits mod p) r = gfSqr bits mod (polyEval bits mod p r) := by
  rw [polyEval_eq_sum_ge bits mod h (sqr bits mod p) (sqr_masked bits mod h p) r (2 * p.size)
      (by have := sqr_size_le bits mod p; omega),
    polyEval_eq_sum bits mod h p hp r]
  suffices aux : ∀ k, polyEvalSum bits mod (sqr bits mod p) r (2 * k) =
      gfSqr bits mod (polyEvalSum bits mod p r k) from aux p.size
  intro k
  induction k with
  | zero => simp [polyEvalSum, gfSqr_zero]
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, polyEvalSum, polyEvalSum, ih, polyEvalSum, gfSqr_xor bits mod _ _ h]
    have hodd : (sqr bits mod p).getD (2 * m + 1) 0 = 0 := by
      rw [sqr_getD]
      simp [show (2 * m + 1) % 2 = 1 by omega]
    have heven : (sqr bits mod p).getD (2 * m) 0 = gfSqr bits mod (p.getD m 0) := by
      rw [sqr_getD]
      simp [show (2 * m) % 2 = 0 by omega, show (2 * m) / 2 = m by omega]
    rw [hodd, gfMul_zero_left, UInt64.xor_zero, heven, gfPow_mul2 bits mod r h m,
      gfSqr_mul bits mod _ _ h]

theorem sqr_size_of_field (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (p : Array UInt64) (ht : PolyTrimmed p) (hm : PolyMasked bits p) (hpos : p.size > 0) :
    (sqr bits mod p).size = p.size * 2 - 1 := by
  have hle := sqr_size_le bits mod p
  have hget := sqr_getD bits mod p (p.size * 2 - 2)
  have heven : (p.size * 2 - 2) % 2 = 0 := by omega
  have hdiv : (p.size * 2 - 2) / 2 = p.size - 1 := by omega
  simp only [heven, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, hdiv] at hget
  have hne : gfSqr bits mod (p.getD (p.size - 1) 0) ≠ 0 := by
    intro h0
    rw [gfSqr_eq_zero_iff bits mod _ hf (hm (p.size - 1))] at h0
    have h1 : p.getD (p.size - 1) 0 = p[p.size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
      simp [Array.getD, show p.size - 1 < p.size by omega]
    rw [h1] at h0
    exact ht hpos h0
  by_cases hlt : (sqr bits mod p).size < p.size * 2 - 1
  · have h0 : (sqr bits mod p).getD (p.size * 2 - 2) 0 = 0 := by
      simp [Array.getD, show ¬(p.size * 2 - 2 < (sqr bits mod p).size) by omega]
    rw [h0] at hget
    exact absurd hget.symm hne
  · omega

private def polyMonomial (c : UInt64) (s : Nat) : Array UInt64 :=
  Array.ofFn fun (i : Fin (s + 1)) => if i.val == s then c else 0

private theorem polyMonomial_getD (c : UInt64) (s i : Nat) :
    (polyMonomial c s).getD i 0 = if i == s then c else 0 := by
  unfold polyMonomial
  by_cases hi : i < s + 1
  · rw [getD_of_lt _ i (by simp [hi]), Array.getElem_ofFn]
  · rw [getD_of_ge _ i (by simp [hi])]
    have hne : (i == s) = false := by simp; omega
    simp [hne]

private theorem polyMul_monomial_getD (bits : Nat) (mod c : UInt64) (s : Nat)
    (d : Array UInt64) (i : Nat) :
    (polyMul bits mod (polyMonomial c s) d).getD i 0 =
      if s ≤ i then gfMul bits mod c (d.getD (i - s) 0) else 0 := by
  rw [polyMul_getD, polyMulCoeff_eq_xorSum]
  by_cases hsi : s ≤ i
  · simp only [hsi, ↓reduceIte]
    rw [xorSum_single _ s (i + 1) (by omega)]
    · rw [polyMonomial_getD]
      simp
    · intro j _ hne
      rw [polyMonomial_getD]
      have hjb : (j == s) = false := by simp [hne]
      simp [hjb, gfMul_zero_left]
  · simp only [hsi, ↓reduceIte]
    apply xorSum_zero
    intro j hj
    rw [polyMonomial_getD]
    have hjb : (j == s) = false := by simp; omega
    simp [hjb, gfMul_zero_left]

private theorem polyModStep_size (bits : Nat) (mod : UInt64) (divisor val : Array UInt64) :
    (polyModStep bits mod divisor val).size = val.size - 1 := by
  unfold polyModStep
  dsimp only
  split <;> simp

private theorem polyModStep_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hval : PolyMasked bits val) :
    PolyMasked bits (polyModStep bits mod divisor val) := by
  unfold polyModStep
  dsimp only
  split
  · intro i
    by_cases hi : i < val.pop.size
    · rw [getD_of_lt val.pop i hi, Array.getElem_pop]
      have hlt : i < val.size := by simp at hi; omega
      simpa [getD_of_lt val i hlt] using hval i
    · rw [getD_of_ge val.pop i hi, fromUint64_zero]
  · intro i
    by_cases hi : i < val.pop.size
    · have hlt : i < val.size - 1 := by simp at hi; omega
      rw [getD_of_lt _ i (by simp [hlt]), Array.getElem_ofFn]
      have hvi : fromUint64 bits (val.pop[i]'hi) = val.pop[i]'hi := by
        rw [Array.getElem_pop]
        simpa [getD_of_lt val i (by omega)] using hval i
      split
      · rw [fromUint64_xor, hvi]
        congr 1
        exact gfMul_masked bits mod _ _ h
      · exact hvi
    · have hge : ¬(i < val.size - 1) := by simp at hi; omega
      rw [getD_of_ge _ i (by simp [hge]), fromUint64_zero]

private theorem polyModStep_poly_eq (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hd : PolyMonic divisor)
    (hval : PolyMasked bits val) (hle : divisor.size ≤ val.size) :
    polyTrim (polyModStep bits mod divisor val) =
      polyAdd val (polyMul bits mod (polyMonomial (val.getD (val.size - 1) 0) (val.size - divisor.size)) divisor) := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyTrim_trimmed _) (polyAdd_trimmed _ _)
  intro i
  rw [polyTrim_getD, polyAdd_getD, polyMul_monomial_getD]
  have hdpos := hd.size_pos
  have hvp_sz : val.pop.size = val.size - 1 := by simp
  have hbase : val.pop.size + 1 - divisor.size = val.size - divisor.size := by omega
  unfold polyModStep
  dsimp only
  by_cases ht0 : (val.getD (val.size - 1) 0 == 0) = true
  · simp only [ht0, ↓reduceIte]
    have ht : val.getD (val.size - 1) 0 = 0 := by simpa using ht0
    rw [ht]
    have hmul0 : (if val.size - divisor.size ≤ i then gfMul bits mod 0 (divisor.getD (i - (val.size - divisor.size)) 0) else 0) = 0 := by
      split <;> simp [gfMul_zero_left]
    rw [hmul0, UInt64.xor_zero]
    by_cases hi : i < val.size - 1
    · rw [getD_of_lt val.pop i (by omega), Array.getElem_pop, getD_of_lt val i (by omega)]
    · by_cases hieq : i = val.size - 1
      · subst hieq
        rw [getD_of_ge val.pop (val.size - 1) (by omega), ht]
      · rw [getD_of_ge val.pop i (by omega), getD_of_ge val i (by omega)]
  · simp only [ht0, Bool.false_eq_true, ↓reduceIte, hbase]
    by_cases hi : i < val.size - 1
    · rw [getD_of_lt _ i (by simp [hvp_sz, hi]), Array.getElem_ofFn, Array.getElem_pop, getD_of_lt val i (by omega)]
      by_cases hge : val.size - divisor.size ≤ i
      · simp [hge]
      · simp [hge, UInt64.xor_zero]
    · rw [getD_of_ge _ i (by simp [hvp_sz, hi])]
      by_cases hieq : i = val.size - 1
      · subst hieq
        have hge : val.size - divisor.size ≤ val.size - 1 := by omega
        have hsub : val.size - 1 - (val.size - divisor.size) = divisor.size - 1 := by omega
        simp only [hge, ↓reduceIte, hsub, hd.lead_eq_one, gfMul_one_right bits mod _ h,
          hval (val.size - 1), UInt64.xor_self]
      · have hgt : val.size ≤ i := by omega
        rw [getD_of_ge val i (by omega), UInt64.zero_xor]
        split
        · have hge_d : ¬(i - (val.size - divisor.size) < divisor.size) := by omega
          rw [getD_of_ge divisor _ hge_d, gfMul_zero_right]
        · rfl

private theorem divModLoop_snd_eq_polyModLoop (bits : Nat) (mod : UInt64) (divisor : Array UInt64) :
    ∀ k val q, (divModLoop bits mod divisor k val q).2 = polyModLoop bits mod divisor k val
  | 0, _, _ => rfl
  | k + 1, val, q => by
    simp only [divModLoop, polyModLoop]
    split
    · rfl
    · exact divModLoop_snd_eq_polyModLoop bits mod divisor k _ _

theorem polyMod_eq_divMod_snd (bits : Nat) (mod : UInt64) (divisor val : Array UInt64) :
    polyMod bits mod divisor val = (divMod bits mod divisor val).2 := by
  unfold polyMod divMod
  split
  · rfl
  · exact (divModLoop_snd_eq_polyModLoop bits mod divisor _ _ _).symm

private theorem polyModLoop_size_lt (bits : Nat) (mod : UInt64) (divisor : Array UInt64)
    (hd : divisor.size > 0) :
    ∀ k val, val.size < divisor.size + k → (polyModLoop bits mod divisor k val).size < divisor.size
  | 0, val, hlt => by
    simp only [polyModLoop]
    have h1 := polyTrim_size_le val
    omega
  | k + 1, val, hlt => by
    simp only [polyModLoop]
    split
    · rename_i hsmall
      have h1 := polyTrim_size_le val
      omega
    · apply polyModLoop_size_lt bits mod divisor hd k
      rw [polyModStep_size]
      omega

theorem polyMod_size_lt (bits : Nat) (mod : UInt64) (divisor val : Array UInt64)
    (hd : divisor.size > 0) :
    (polyMod bits mod divisor val).size < divisor.size := by
  unfold polyMod
  by_cases hcond : (divisor.size == 0 || val.size < divisor.size) = true
  · simp only [hcond, ↓reduceIte]
    have hlt : val.size < divisor.size := by
      have hne : (divisor.size == 0) = false := beq_false_of_ne (by omega)
      simpa [hne] using hcond
    have h1 := polyTrim_size_le val
    omega
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hne : (divisor.size == 0) = false := beq_false_of_ne (by omega)
    have hge : ¬(val.size < divisor.size) := by simpa [hne] using hcond
    apply polyModLoop_size_lt bits mod divisor hd
    omega

theorem divMod_rem_size_lt (bits : Nat) (mod : UInt64) (divisor val : Array UInt64)
    (hd : divisor.size > 0) :
    (divMod bits mod divisor val).2.size < divisor.size := by
  rw [← polyMod_eq_divMod_snd]
  exact polyMod_size_lt bits mod divisor val hd

private theorem divModLoop_trimmed_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor : Array UInt64) :
    ∀ k val q, PolyMasked bits val → PolyMasked bits q →
      PolyTrimmed (divModLoop bits mod divisor k val q).1 ∧
      PolyTrimmed (divModLoop bits mod divisor k val q).2 ∧
      PolyMasked bits (divModLoop bits mod divisor k val q).1 ∧
      PolyMasked bits (divModLoop bits mod divisor k val q).2
  | 0, val, q, hval, hq =>
    ⟨polyTrim_trimmed q, polyTrim_trimmed val, polyTrim_masked bits q hq, polyTrim_masked bits val hval⟩
  | k + 1, val, q, hval, hq => by
    simp only [divModLoop]
    split
    · exact ⟨polyTrim_trimmed q, polyTrim_trimmed val, polyTrim_masked bits q hq, polyTrim_masked bits val hval⟩
    · apply divModLoop_trimmed_masked bits mod h divisor k _ _ (polyModStep_masked bits mod h divisor val hval)
      intro i
      by_cases hi : i < q.size
      · rw [getD_of_lt _ i (by simp [hi]), Array.getElem_setIfInBounds (hj := hi)]
        split
        · exact hval (val.size - 1)
        · simpa [getD_of_lt q i hi] using hq i
      · rw [getD_of_ge _ i (by simp [hi]), fromUint64_zero]

theorem divMod_trimmed_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hval : PolyMasked bits val) :
    PolyTrimmed (divMod bits mod divisor val).1 ∧
    PolyTrimmed (divMod bits mod divisor val).2 ∧
    PolyMasked bits (divMod bits mod divisor val).1 ∧
    PolyMasked bits (divMod bits mod divisor val).2 := by
  unfold divMod
  split
  · exact ⟨by intro h0; simp at h0, polyTrim_trimmed val, polyMasked_empty bits, polyTrim_masked bits val hval⟩
  · apply divModLoop_trimmed_masked bits mod h divisor _ _ _ hval
    intro i
    by_cases hi : i < val.size - divisor.size + 1
    · simp [Array.getD, hi, fromUint64_zero]
    · simp [Array.getD, hi, fromUint64_zero]

theorem polyMod_trimmed_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hval : PolyMasked bits val) :
    PolyTrimmed (polyMod bits mod divisor val) ∧ PolyMasked bits (polyMod bits mod divisor val) := by
  rw [polyMod_eq_divMod_snd]
  have h1 := divMod_trimmed_masked bits mod h divisor val hval
  exact ⟨h1.2.1, h1.2.2.2⟩

private theorem divModLoop_invariant (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor : Array UInt64) (hd : PolyMonic divisor) :
    ∀ k val q,
      PolyMasked bits val →
      val.size < divisor.size + k →
      val.size - divisor.size < q.size ∨ val.size < divisor.size →
      (divisor.size ≤ val.size → ∀ i, i ≤ val.size - divisor.size → q.getD i 0 = 0) →
      polyAdd (polyMul bits mod (divModLoop bits mod divisor k val q).1 divisor)
              (divModLoop bits mod divisor k val q).2 =
        polyAdd (polyMul bits mod q divisor) val
  | 0, val, q, _, hlt, _, _ => by
    simp only [divModLoop]
    rw [polyMul_trim_left, polyAdd_trim_right]
  | k + 1, val, q, hval, hlt, hqsz, hq0 => by
    simp only [divModLoop]
    split
    · rw [polyMul_trim_left, polyAdd_trim_right]
    · rename_i hge
      have hle : divisor.size ≤ val.size := by omega
      have hdpos := hd.size_pos
      have hidx_lt : val.size - divisor.size < q.size := by
        rcases hqsz with h1 | h2
        · exact h1
        · omega
      let term := val.getD (val.size - 1) 0
      let qIdx := val.size - divisor.size
      let q' := q.setIfInBounds qIdx term
      have hq'_add : polyTrim q' = polyAdd q (polyMonomial term qIdx) := by
        apply polyTrim_eq_of_trimmed_getD _ _ (polyTrim_trimmed _) (polyAdd_trimmed _ _)
        intro i
        rw [polyTrim_getD, polyAdd_getD, polyMonomial_getD]
        by_cases hi : i < q.size
        · rw [getD_of_lt q' i (by simp [q', hi])]
          simp only [q', Array.getElem_setIfInBounds (hj := hi)]
          by_cases hieq : i = qIdx
          · subst hieq
            have hz : q.getD qIdx 0 = 0 := hq0 hle qIdx (Nat.le_refl _)
            simp [hz, UInt64.zero_xor]
          · have hne1 : (qIdx = i) = false := by simp [Ne.symm hieq]
            have hne2 : (i == qIdx) = false := by simp [hieq]
            simp [hne1, hne2, getD_of_lt q i hi, UInt64.xor_zero]
        · rw [getD_of_ge q' i (by simp [q', hi]), getD_of_ge q i hi]
          have hne : (i == qIdx) = false := by simp; omega
          simp [hne]
      have ih := divModLoop_invariant bits mod h divisor hd k (polyModStep bits mod divisor val) q'
        (polyModStep_masked bits mod h divisor val hval)
        (by rw [polyModStep_size]; omega)
        (by
          rw [polyModStep_size]
          by_cases hlt' : val.size - 1 < divisor.size
          · exact Or.inr hlt'
          · left
            have hqsz' : q'.size = q.size := by simp [q']
            omega)
        (by
          intro hle' i hi
          rw [polyModStep_size] at hle' hi
          have hne : qIdx ≠ i := by omega
          by_cases hiq : i < q.size
          · rw [getD_of_lt q' i (by simp [q', hiq])]
            simp only [q', Array.getElem_setIfInBounds (hj := hiq), hne, ↓reduceIte]
            rw [← getD_of_lt q i hiq]
            exact hq0 hle i (by omega)
          · rw [getD_of_ge q' i (by simp [q', hiq])])
      rw [ih]
      rw [← polyMul_trim_left bits mod q' divisor, hq'_add,
        ← polyAdd_trim_right _ (polyModStep bits mod divisor val),
        polyModStep_poly_eq bits mod h divisor val hd hval hle,
        polyMul_add_left bits mod h]
      calc polyAdd (polyAdd (polyMul bits mod q divisor) (polyMul bits mod (polyMonomial term qIdx) divisor))
                   (polyAdd val (polyMul bits mod (polyMonomial term qIdx) divisor))
          = polyAdd (polyMul bits mod q divisor)
              (polyAdd (polyMul bits mod (polyMonomial term qIdx) divisor)
                       (polyAdd (polyMul bits mod (polyMonomial term qIdx) divisor) val)) := by
              rw [polyAdd_assoc, polyAdd_comm val]
        _ = polyAdd (polyMul bits mod q divisor)
              (polyAdd (polyAdd (polyMul bits mod (polyMonomial term qIdx) divisor)
                                (polyMul bits mod (polyMonomial term qIdx) divisor)) val) := by
              rw [polyAdd_assoc]
        _ = polyAdd (polyMul bits mod q divisor) (polyTrim val) := by
              rw [polyAdd_self, polyAdd_zero_left]
        _ = polyAdd (polyMul bits mod q divisor) val := polyAdd_trim_right _ _

theorem divMod_poly_eq (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hd : PolyMonic divisor) (hval : PolyMasked bits val) :
    polyTrim val =
      polyAdd (polyMul bits mod (divMod bits mod divisor val).1 divisor)
              (divMod bits mod divisor val).2 := by
  unfold divMod
  have hdpos := hd.size_pos
  by_cases hcond : (divisor.size == 0 || val.size < divisor.size) = true
  · simp only [hcond, ↓reduceIte, polyMul_zero_left, polyAdd_zero_left, polyTrim_idem]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    have hge : divisor.size ≤ val.size := by
      have hne : (divisor.size == 0) = false := beq_false_of_ne (by omega)
      have hnf : ¬(val.size < divisor.size) := by simpa [hne] using hcond
      omega
    have hinv := divModLoop_invariant bits mod h divisor hd
      (val.size - divisor.size + 1) val (Array.replicate (val.size - divisor.size + 1) 0)
      hval (by omega) (Or.inl (by simp))
      (fun _ i _ => by simp [Array.getD])
    rw [hinv]
    have hrep0 : polyMul bits mod (Array.replicate (val.size - divisor.size + 1) 0) divisor = #[] := by
      rw [← polyMul_trim_left]
      have ht0 : polyTrim (Array.replicate (val.size - divisor.size + 1) 0) = #[] := by
        rw [polyTrim_eq_empty_iff]
        intro i
        simp [Array.getD]
      rw [ht0, polyMul_zero_left]
    rw [hrep0, polyAdd_zero_left]

theorem divMod_eval_spec (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hd : PolyMonic divisor)
    (hdm : PolyMasked bits divisor) (hval : PolyMasked bits val) (r : UInt64) :
    polyEval bits mod val r =
      gfMul bits mod (polyEval bits mod (divMod bits mod divisor val).1 r) (polyEval bits mod divisor r) ^^^
      polyEval bits mod (divMod bits mod divisor val).2 r ∧
    (divMod bits mod divisor val).2.size < divisor.size := by
  refine ⟨?_, divMod_rem_size_lt bits mod divisor val hd.size_pos⟩
  have heq := divMod_poly_eq bits mod h divisor val hd hval
  have htm := divMod_trimmed_masked bits mod h divisor val hval
  rw [← polyEval_polyTrim bits mod h val hval r, heq,
    polyEval_polyAdd bits mod h _ _ (polyMul_masked bits mod h _ _) htm.2.2.2 r,
    polyEval_polyMul bits mod h _ _ htm.2.2.1 hdm r]

theorem polyMod_eval_of_root (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor val : Array UInt64) (hd : PolyMonic divisor)
    (hdm : PolyMasked bits divisor) (hval : PolyMasked bits val) (r : UInt64)
    (hroot : polyEval bits mod divisor r = 0) :
    polyEval bits mod (polyMod bits mod divisor val) r = polyEval bits mod val r := by
  rw [polyMod_eq_divMod_snd]
  have hspec := (divMod_eval_spec bits mod h divisor val hd hdm hval r).1
  rw [hroot, gfMul_zero_right, UInt64.zero_xor] at hspec
  exact hspec.symm

theorem divMod_unique (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor q1 r1 q2 r2 : Array UInt64) (hd : PolyMonic divisor)
    (hq1 : PolyMasked bits q1) (hq2 : PolyMasked bits q2)
    (hr1 : r1.size < divisor.size) (hr2 : r2.size < divisor.size)
    (heq : polyAdd (polyMul bits mod q1 divisor) r1 = polyAdd (polyMul bits mod q2 divisor) r2) :
    polyTrim q1 = polyTrim q2 ∧ polyTrim r1 = polyTrim r2 := by
  have hdiff : polyMul bits mod (polyAdd q1 q2) divisor = polyAdd r1 r2 := by
    rw [polyMul_add_left bits mod h]
    calc polyAdd (polyMul bits mod q1 divisor) (polyMul bits mod q2 divisor)
        = polyAdd (polyAdd (polyMul bits mod q1 divisor) r1)
                  (polyAdd (polyMul bits mod q2 divisor) r1) := by
            rw [polyAdd_assoc, ← polyAdd_assoc r1, polyAdd_comm r1 (polyMul bits mod q2 divisor),
              polyAdd_assoc (polyMul bits mod q2 divisor), polyAdd_self, polyAdd_zero_right,
              polyAdd_trim_right]
      _ = polyAdd (polyAdd (polyMul bits mod q2 divisor) r2)
                  (polyAdd (polyMul bits mod q2 divisor) r1) := by rw [heq]
      _ = polyAdd r2 r1 := by
            rw [polyAdd_assoc, polyAdd_comm r2, ← polyAdd_assoc (polyMul bits mod q2 divisor),
              ← polyAdd_assoc (polyMul bits mod q2 divisor),
              polyAdd_self, polyAdd_zero_left, polyAdd_trim_left, polyAdd_comm]
      _ = polyAdd r1 r2 := polyAdd_comm r2 r1
  have hqdiff0 : polyAdd q1 q2 = #[] := by
    by_cases hsz : (polyAdd q1 q2).size = 0
    · exact Array.eq_empty_of_size_eq_zero hsz
    · exfalso
      have hpos : (polyAdd q1 q2).size > 0 := by omega
      have hlead_ne : (polyAdd q1 q2)[(polyAdd q1 q2).size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) ≠ 0 :=
        polyAdd_trimmed q1 q2 hpos
      have hqmask : PolyMasked bits (polyAdd q1 q2) := polyAdd_masked bits q1 q2 hq1 hq2
      have hlead_mask : fromUint64 bits ((polyAdd q1 q2)[(polyAdd q1 q2).size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one)) =
          (polyAdd q1 q2)[(polyAdd q1 q2).size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
        simpa [getD_of_lt _ _ (Nat.sub_lt hpos Nat.zero_lt_one)] using hqmask ((polyAdd q1 q2).size - 1)
      have hmul_lead : gfMul bits mod ((polyAdd q1 q2)[(polyAdd q1 q2).size - 1]'(Nat.sub_lt hpos Nat.zero_lt_one))
          (divisor[divisor.size - 1]'(Nat.sub_lt hd.size_pos Nat.zero_lt_one)) ≠ 0 := by
        rcases hd with ⟨_, hd1⟩
        rw [hd1, gfMul_one_right bits mod _ h, hlead_mask]
        exact hlead_ne
      have hmul_sz := polyMul_size_of_lead_ne_zero bits mod (polyAdd q1 q2) divisor hpos hd.size_pos hmul_lead
      have hr_sz : (polyAdd r1 r2).size < divisor.size := by
        have h1 := polyAdd_size_le r1 r2
        omega
      rw [hdiff] at hmul_sz
      omega
  have hqeq : polyTrim q1 = polyTrim q2 := by
    apply polyTrim_eq_of_getD
    intro i
    have h0 : (polyAdd q1 q2).getD i 0 = 0 := by rw [hqdiff0]; rfl
    rw [polyAdd_getD] at h0
    calc q1.getD i 0 = (q1.getD i 0 ^^^ q2.getD i 0) ^^^ q2.getD i 0 := by
            rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      _ = 0 ^^^ q2.getD i 0 := by rw [h0]
      _ = q2.getD i 0 := UInt64.zero_xor
  have hreq : polyTrim r1 = polyTrim r2 := by
    rw [hqdiff0, polyMul_zero_left] at hdiff
    apply polyTrim_eq_of_getD
    intro i
    have h0 : (polyAdd r1 r2).getD i 0 = 0 := by rw [← hdiff]; rfl
    rw [polyAdd_getD] at h0
    calc r1.getD i 0 = (r1.getD i 0 ^^^ r2.getD i 0) ^^^ r2.getD i 0 := by
            rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      _ = 0 ^^^ r2.getD i 0 := by rw [h0]
      _ = r2.getD i 0 := UInt64.zero_xor
  exact ⟨hqeq, hreq⟩

theorem polyMod_polyAdd (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor a b : Array UInt64) (hd : PolyMonic divisor)
    (ha : PolyMasked bits a) (hb : PolyMasked bits b) :
    polyMod bits mod divisor (polyAdd a b) =
      polyAdd (polyMod bits mod divisor a) (polyMod bits mod divisor b) := by
  rw [polyMod_eq_divMod_snd, polyMod_eq_divMod_snd, polyMod_eq_divMod_snd]
  have hab := divMod_poly_eq bits mod h divisor (polyAdd a b) hd (polyAdd_masked bits a b ha hb)
  have hae := divMod_poly_eq bits mod h divisor a hd ha
  have hbe := divMod_poly_eq bits mod h divisor b hd hb
  have htm_ab := divMod_trimmed_masked bits mod h divisor (polyAdd a b) (polyAdd_masked bits a b ha hb)
  have htm_a := divMod_trimmed_masked bits mod h divisor a ha
  have htm_b := divMod_trimmed_masked bits mod h divisor b hb
  have hsum : polyAdd (polyMul bits mod (divMod bits mod divisor (polyAdd a b)).1 divisor)
                      (divMod bits mod divisor (polyAdd a b)).2 =
              polyAdd (polyMul bits mod (polyAdd (divMod bits mod divisor a).1 (divMod bits mod divisor b).1) divisor)
                      (polyAdd (divMod bits mod divisor a).2 (divMod bits mod divisor b).2) := by
    rw [← hab, polyTrim_of_trimmed _ (polyAdd_trimmed a b), polyMul_add_left bits mod h]
    calc polyAdd a b = polyAdd (polyTrim a) (polyTrim b) := by rw [polyAdd_trim_left, polyAdd_trim_right]
      _ = polyAdd (polyAdd (polyMul bits mod (divMod bits mod divisor a).1 divisor) (divMod bits mod divisor a).2)
                  (polyAdd (polyMul bits mod (divMod bits mod divisor b).1 divisor) (divMod bits mod divisor b).2) := by
            rw [hae, hbe]
      _ = polyAdd (polyAdd (polyMul bits mod (divMod bits mod divisor a).1 divisor)
                           (polyMul bits mod (divMod bits mod divisor b).1 divisor))
                  (polyAdd (divMod bits mod divisor a).2 (divMod bits mod divisor b).2) := by
            rw [polyAdd_assoc, ← polyAdd_assoc (divMod bits mod divisor a).2,
              polyAdd_comm (divMod bits mod divisor a).2,
              polyAdd_assoc (polyMul bits mod (divMod bits mod divisor b).1 divisor),
              ← polyAdd_assoc]
  have hrem_sz : (polyAdd (divMod bits mod divisor a).2 (divMod bits mod divisor b).2).size < divisor.size := by
    have h1 := polyAdd_size_le (divMod bits mod divisor a).2 (divMod bits mod divisor b).2
    have h2 := divMod_rem_size_lt bits mod divisor a hd.size_pos
    have h3 := divMod_rem_size_lt bits mod divisor b hd.size_pos
    omega
  have hu := (divMod_unique bits mod h divisor _ _ _ _ hd htm_ab.2.2.1
    (polyAdd_masked bits _ _ htm_a.2.2.1 htm_b.2.2.1)
    (divMod_rem_size_lt bits mod divisor (polyAdd a b) hd.size_pos) hrem_sz hsum).2
  rw [polyTrim_of_trimmed _ htm_ab.2.1, polyTrim_of_trimmed _ (polyAdd_trimmed _ _)] at hu
  exact hu

theorem divMod_of_polyMul (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor q : Array UInt64) (hd : PolyMonic divisor) (hq : PolyMasked bits q) :
    divMod bits mod divisor (polyMul bits mod q divisor) = (polyTrim q, #[]) := by
  have heq := divMod_poly_eq bits mod h divisor (polyMul bits mod q divisor) hd (polyMul_masked bits mod h q divisor)
  have htm := divMod_trimmed_masked bits mod h divisor (polyMul bits mod q divisor) (polyMul_masked bits mod h q divisor)
  have heq2 : polyAdd (polyMul bits mod (divMod bits mod divisor (polyMul bits mod q divisor)).1 divisor)
                      (divMod bits mod divisor (polyMul bits mod q divisor)).2 =
              polyAdd (polyMul bits mod q divisor) #[] := by
    rw [← heq, polyAdd_zero_right]
  have hu := divMod_unique bits mod h divisor _ _ q #[] hd htm.2.2.1 hq
    (divMod_rem_size_lt bits mod divisor _ hd.size_pos) (by simpa using hd.size_pos) heq2
  rw [polyTrim_of_trimmed _ htm.1, polyTrim_of_trimmed _ htm.2.1, polyTrim_empty] at hu
  exact Prod.ext hu.1 hu.2

theorem polyMod_of_polyMul (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (divisor q : Array UInt64) (hd : PolyMonic divisor) (hq : PolyMasked bits q) :
    polyMod bits mod divisor (polyMul bits mod q divisor) = #[] := by
  rw [polyMod_eq_divMod_snd, divMod_of_polyMul bits mod h divisor q hd hq]

def PolyDivides (bits : Nat) (mod : UInt64) (d p : Array UInt64) : Prop :=
  ∃ q, PolyMasked bits q ∧ polyTrim p = polyMul bits mod q d

theorem polyDivides_refl (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) :
    PolyDivides bits mod a a :=
  ⟨#[1], polyMasked_singleton bits 1 (fromUint64_one bits h.1), (polyMul_one_left bits mod h a ha).symm⟩

theorem polyDivides_zero (bits : Nat) (mod : UInt64) (d : Array UInt64) :
    PolyDivides bits mod d #[] :=
  ⟨#[], polyMasked_empty bits, (polyMul_zero_left bits mod d).symm⟩

theorem polyDivides_one (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a : Array UInt64) (ha : PolyMasked bits a) :
    PolyDivides bits mod #[1] a :=
  ⟨a, ha, (polyMul_one_right bits mod h a ha).symm⟩

theorem polyDivides_trans (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (a b c : Array UInt64)
    (hab : PolyDivides bits mod a b) (hbc : PolyDivides bits mod b c) :
    PolyDivides bits mod a c := by
  rcases hab with ⟨q1, hq1, e1⟩
  rcases hbc with ⟨q2, hq2, e2⟩
  refine ⟨polyMul bits mod q2 q1, polyMul_masked bits mod h q2 q1, ?_⟩
  rw [e2, ← polyMul_trim_right bits mod h q2 b, e1, polyMul_assoc bits mod h]

theorem polyDivides_add (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (d a b : Array UInt64)
    (ha : PolyDivides bits mod d a) (hb : PolyDivides bits mod d b) :
    PolyDivides bits mod d (polyAdd a b) := by
  rcases ha with ⟨q1, hq1, e1⟩
  rcases hb with ⟨q2, hq2, e2⟩
  refine ⟨polyAdd q1 q2, polyAdd_masked bits q1 q2 hq1 hq2, ?_⟩
  rw [polyTrim_of_trimmed _ (polyAdd_trimmed a b), polyMul_add_left bits mod h, ← e1, ← e2,
    polyAdd_trim_left, polyAdd_trim_right]

theorem polyDivides_mul_left (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (d a c : Array UInt64) (_hc : PolyMasked bits c) (hd : PolyDivides bits mod d a) :
    PolyDivides bits mod d (polyMul bits mod c a) := by
  rcases hd with ⟨q, hq, e⟩
  refine ⟨polyMul bits mod c q, polyMul_masked bits mod h c q, ?_⟩
  rw [polyTrim_of_trimmed _ (polyMul_trimmed _ _ _ _), ← polyMul_trim_right bits mod h c a, e,
    polyMul_assoc bits mod h]

theorem polyDivides_eval_zero (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (d p : Array UInt64) (hdm : PolyMasked bits d) (hpm : PolyMasked bits p)
    (hdiv : PolyDivides bits mod d p) (r : UInt64) (hroot : polyEval bits mod d r = 0) :
    polyEval bits mod p r = 0 := by
  rcases hdiv with ⟨q, hq, e⟩
  rw [← polyEval_polyTrim bits mod h p hpm r, e, polyEval_polyMul bits mod h q d hq hdm r,
    hroot, gfMul_zero_right]

private theorem gcdLoop_spec (bits : Nat) (mod : UInt64) (hf : IsField bits mod) :
    ∀ k a b,
      PolyTrimmed a → PolyTrimmed b → PolyMasked bits a → PolyMasked bits b →
      b.size ≤ k →
      let g := gcdLoop bits mod k a b
      PolyTrimmed g ∧ PolyMasked bits g ∧
      PolyDivides bits mod g a ∧ PolyDivides bits mod g b ∧
      (∀ d, PolyDivides bits mod d a → PolyDivides bits mod d b → PolyDivides bits mod d g) ∧
      (a.size > 0 → b.size > 0 → 1 ≤ g.size ∧ g.size ≤ min a.size b.size)
  | 0, a, b, hta, htb, hma, hmb, hbk => by
    have hb0 : b.size = 0 := by omega
    have hbe : b = #[] := Array.eq_empty_of_size_eq_zero hb0
    subst hbe
    simp only [gcdLoop]
    refine ⟨hta, hma, polyDivides_refl bits mod hf.1 a hma, polyDivides_zero bits mod a,
      fun d hda _ => hda, fun _ h0 => by simp at h0⟩
  | k + 1, a, b, hta, htb, hma, hmb, hbk => by
    simp only [gcdLoop]
    by_cases hb0 : b.size = 0
    · have hbe : b = #[] := Array.eq_empty_of_size_eq_zero hb0
      subst hbe
      simp only [Array.size_empty, beq_self_eq_true, ↓reduceIte]
      refine ⟨hta, hma, polyDivides_refl bits mod hf.1 a hma, polyDivides_zero bits mod a,
        fun d hda _ => hda, fun _ h0 => by simp at h0⟩
    · have hb0f : (b.size == 0) = false := by simp [hb0]
      simp only [hb0f, Bool.false_eq_true, ↓reduceIte]
      by_cases hb1 : b.size = 1
      · simp only [hb1, beq_self_eq_true, ↓reduceIte]
        have h1t : PolyTrimmed #[1] := by intro _; show (1 : UInt64) ≠ 0; decide
        have h1m : PolyMasked bits #[1] := polyMasked_singleton bits 1 (fromUint64_one bits hf.1.1)
        have h1div : ∀ d, PolyDivides bits mod d b → PolyDivides bits mod d #[1] := by
          intro d hdb
          have hbp : b.size > 0 := by omega
          have hbl : b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one) ≠ 0 := htb hbp
          have hbm : makeMonic bits mod b = #[1] := by
            have hm := makeMonic_monic bits mod b hbp hbl
            have hsz := makeMonic_size bits mod b
            apply Array.ext
            · simp [hsz, hb1]
            · intro i hi1 hi2
              have hi0 : i = 0 := by simp at hi2; omega
              subst hi0
              rcases hm with ⟨_, h1⟩
              have hidx : (makeMonic bits mod b).size - 1 = 0 := by omega
              simpa [hidx] using h1
          have hsc := makeMonic_eq_scale bits mod hf b hmb hbp hbl
          rw [hbm] at hsc
          have hmul := polyDivides_mul_left bits mod hf.1 d b
            #[gfInv bits mod (b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one))]
            (polyMasked_singleton bits _ (gfInv_masked bits mod _ hf.1)) hdb
          rw [← hsc] at hmul
          exact hmul
        refine ⟨h1t, h1m, polyDivides_one bits mod hf.1 a hma, polyDivides_one bits mod hf.1 b hmb,
          fun d _ hdb => h1div d hdb, fun hap hbp => by simp; omega⟩
      · have hb1f : (b.size == 1) = false := by simp [hb1]
        simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
        have hbp : b.size > 0 := by omega
        have hbl : b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one) ≠ 0 := htb hbp
        let b' := makeMonic bits mod b
        let r := polyMod bits mod b' a
        have hb'm : PolyMonic b' := makeMonic_monic bits mod b hbp hbl
        have hb'mask : PolyMasked bits b' := makeMonic_masked bits mod hf.1 b hmb
        have hb'sz : b'.size = b.size := makeMonic_size bits mod b
        have hrtm := polyMod_trimmed_masked bits mod hf.1 b' a hma
        have hrsz : r.size < b'.size := polyMod_size_lt bits mod b' a hb'm.size_pos
        have ih := gcdLoop_spec bits mod hf k b' r hb'm.trimmed hrtm.1 hb'mask hrtm.2 (by omega)
        rcases ih with ⟨hgt, hgm, hg_b', hg_r, hg_max, hg_sz⟩
        have hb_eq : polyTrim b = polyMul bits mod #[b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one)] b' :=
          makeMonic_poly_factor bits mod hf b hmb hbp hbl
        have hb'_eq : b' = polyMul bits mod #[gfInv bits mod (b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one))] b :=
          makeMonic_eq_scale bits mod hf b hmb hbp hbl
        have hb_lead_m : fromUint64 bits (b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one)) =
            b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one) := by
          simpa [getD_of_lt b _ (Nat.sub_lt hbp Nat.zero_lt_one)] using hmb (b.size - 1)
        have hg_b : PolyDivides bits mod (gcdLoop bits mod k b' r) b := by
          have hmul := polyDivides_mul_left bits mod hf.1 _ b' #[b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one)]
            (polyMasked_singleton bits _ hb_lead_m) hg_b'
          rcases hmul with ⟨q, hq, heq⟩
          rw [polyTrim_of_trimmed _ (polyMul_trimmed _ _ _ _), ← hb_eq] at heq
          exact ⟨q, hq, heq⟩
        have hdm_eq := divMod_poly_eq bits mod hf.1 b' a hb'm hma
        have hdm_tm := divMod_trimmed_masked bits mod hf.1 b' a hma
        have hr_eq : (divMod bits mod b' a).2 = r := (polyMod_eq_divMod_snd bits mod b' a).symm
        rw [hr_eq] at hdm_eq
        have hg_a : PolyDivides bits mod (gcdLoop bits mod k b' r) a := by
          have h1 := polyDivides_mul_left bits mod hf.1 _ b' (divMod bits mod b' a).1 hdm_tm.2.2.1 hg_b'
          have h2 := polyDivides_add bits mod hf.1 _ _ r h1 hg_r
          rcases h2 with ⟨q, hq, heq⟩
          rw [polyTrim_of_trimmed _ (polyAdd_trimmed _ _), ← hdm_eq] at heq
          exact ⟨q, hq, heq⟩
        have hmax : ∀ d, PolyDivides bits mod d a → PolyDivides bits mod d b →
            PolyDivides bits mod d (gcdLoop bits mod k b' r) := by
          intro d hda hdb
          apply hg_max d
          · have h1 := polyDivides_mul_left bits mod hf.1 d b
              #[gfInv bits mod (b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one))]
              (polyMasked_singleton bits _ (gfInv_masked bits mod _ hf.1)) hdb
            rw [← hb'_eq] at h1
            exact h1
          · have hdb' : PolyDivides bits mod d b' := by
              have h1 := polyDivides_mul_left bits mod hf.1 d b
                #[gfInv bits mod (b[b.size - 1]'(Nat.sub_lt hbp Nat.zero_lt_one))]
                (polyMasked_singleton bits _ (gfInv_masked bits mod _ hf.1)) hdb
              rw [← hb'_eq] at h1
              exact h1
            have hqb' := polyDivides_mul_left bits mod hf.1 d b' (divMod bits mod b' a).1 hdm_tm.2.2.1 hdb'
            have hsum := polyDivides_add bits mod hf.1 d a (polyMul bits mod (divMod bits mod b' a).1 b') hda hqb'
            rcases hsum with ⟨q, hq, heq⟩
            have hr_add : polyAdd a (polyMul bits mod (divMod bits mod b' a).1 b') = r := by
              rw [← polyAdd_trim_left, hdm_eq, polyAdd_comm, ← polyAdd_assoc, polyAdd_self,
                polyAdd_zero_left, polyTrim_of_trimmed _ hrtm.1]
            rw [hr_add] at heq
            exact ⟨q, hq, heq⟩
        refine ⟨hgt, hgm, hg_a, hg_b, hmax, ?_⟩
        intro hap _
        have hgsz_a : (gcdLoop bits mod k b' r).size ≤ a.size := by
          rcases hg_a with ⟨q, hq, heq⟩
          rw [polyTrim_of_trimmed _ hta] at heq
          by_cases hg0 : (gcdLoop bits mod k b' r).size = 0
          · omega
          · by_cases hq0 : (polyTrim q).size = 0
            · have hqe : polyTrim q = #[] := Array.eq_empty_of_size_eq_zero hq0
              rw [← polyMul_trim_left, hqe, polyMul_zero_left] at heq
              rw [heq] at hap; simp at hap
            · have hmsz := polyMul_size_of_field bits mod hf (polyTrim q) (gcdLoop bits mod k b' r)
                (polyTrim_trimmed q) hgt (polyTrim_masked bits q hq) hgm (by omega) (by omega)
              rw [polyMul_trim_left, ← heq] at hmsz
              omega
        have hgsz_b : (gcdLoop bits mod k b' r).size ≤ b.size := by
          rcases hg_b with ⟨q, hq, heq⟩
          rw [polyTrim_of_trimmed _ htb] at heq
          by_cases hg0 : (gcdLoop bits mod k b' r).size = 0
          · omega
          · by_cases hq0 : (polyTrim q).size = 0
            · have hqe : polyTrim q = #[] := Array.eq_empty_of_size_eq_zero hq0
              rw [← polyMul_trim_left, hqe, polyMul_zero_left] at heq
              rw [heq] at hbp; simp at hbp
            · have hmsz := polyMul_size_of_field bits mod hf (polyTrim q) (gcdLoop bits mod k b' r)
                (polyTrim_trimmed q) hgt (polyTrim_masked bits q hq) hgm (by omega) (by omega)
              rw [polyMul_trim_left, ← heq] at hmsz
              omega
        have hgpos : 1 ≤ (gcdLoop bits mod k b' r).size := by
          by_cases hg0 : (gcdLoop bits mod k b' r).size = 0
          · have hge : gcdLoop bits mod k b' r = #[] := Array.eq_empty_of_size_eq_zero hg0
            rcases hg_b with ⟨q, _, heq⟩
            rw [hge, polyMul_zero_right, polyTrim_of_trimmed _ htb] at heq
            rw [heq] at hbp; simp at hbp
          · omega
        exact ⟨hgpos, Nat.le_min.mpr ⟨hgsz_a, hgsz_b⟩⟩

theorem gcd_spec (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a b : Array UInt64) (hta : PolyTrimmed a) (htb : PolyTrimmed b)
    (hma : PolyMasked bits a) (hmb : PolyMasked bits b) :
    let g := gcd bits mod a b
    PolyTrimmed g ∧ PolyMasked bits g ∧
    PolyDivides bits mod g a ∧ PolyDivides bits mod g b ∧
    (∀ d, PolyDivides bits mod d a → PolyDivides bits mod d b → PolyDivides bits mod d g) ∧
    (a.size > 0 → b.size > 0 → 1 ≤ g.size ∧ g.size ≤ min a.size b.size) := by
  unfold gcd
  by_cases hlt : a.size < b.size
  · simp only [hlt, ↓reduceIte]
    have h := gcdLoop_spec bits mod hf (b.size + a.size + 1) b a htb hta hmb hma (by omega)
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, h4, h3, fun d hda hdb => h5 d hdb hda, fun hap hbp => by
      have := h6 hbp hap; omega⟩
  · simp only [hlt, ↓reduceIte]
    exact gcdLoop_spec bits mod hf (a.size + b.size + 1) a b hta htb hma hmb (by omega)

theorem gcd_divides_left (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a b : Array UInt64) (hta : PolyTrimmed a) (htb : PolyTrimmed b)
    (hma : PolyMasked bits a) (hmb : PolyMasked bits b) :
    PolyDivides bits mod (gcd bits mod a b) a :=
  (gcd_spec bits mod hf a b hta htb hma hmb).2.2.1

theorem gcd_divides_right (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a b : Array UInt64) (hta : PolyTrimmed a) (htb : PolyTrimmed b)
    (hma : PolyMasked bits a) (hmb : PolyMasked bits b) :
    PolyDivides bits mod (gcd bits mod a b) b :=
  (gcd_spec bits mod hf a b hta htb hma hmb).2.2.2.1

theorem gcd_size_le_min (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a b : Array UInt64) (hta : PolyTrimmed a) (htb : PolyTrimmed b)
    (hma : PolyMasked bits a) (hmb : PolyMasked bits b)
    (ha : a.size > 0) (hb : b.size > 0) :
    1 ≤ (gcd bits mod a b).size ∧ (gcd bits mod a b).size ≤ min a.size b.size :=
  (gcd_spec bits mod hf a b hta htb hma hmb).2.2.2.2.2 ha hb

private theorem getD_pair_ge (a b : UInt64) (m : Nat) : (#[a, b]).getD (m + 2) 0 = 0 := by
  rw [getD_of_ge]
  simp

theorem polyDivides_linear_of_root (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (p : Array UInt64) (hp : PolyMasked bits p) (r : UInt64) (hr : fromUint64 bits r = r)
    (hroot : polyEval bits mod p r = 0) :
    PolyDivides bits mod #[r, 1] p := by
  have hm : PolyMonic #[r, 1] := ⟨by simp, by rfl⟩
  have hlinm : PolyMasked bits #[r, 1] := by
    intro i
    cases i with
    | zero => simpa [Array.getD] using hr
    | succ j =>
      cases j with
      | zero => simpa [Array.getD] using fromUint64_one bits h.1
      | succ m => rw [getD_pair_ge r 1 m, fromUint64_zero]
  have hdm := divMod_poly_eq bits mod h #[r, 1] p hm hp
  have htm := divMod_trimmed_masked bits mod h #[r, 1] p hp
  have hrsz := divMod_rem_size_lt bits mod #[r, 1] p hm.size_pos
  have hev := (divMod_eval_spec bits mod h #[r, 1] p hm hlinm hp r).1
  rw [polyEval_linear_root bits mod r h hr, gfMul_zero_right, UInt64.zero_xor, hroot] at hev
  have hrem0 : (divMod bits mod #[r, 1] p).2 = #[] := by
    by_cases hs : (divMod bits mod #[r, 1] p).2.size = 0
    · exact Array.eq_empty_of_size_eq_zero hs
    · exfalso
      have hs1 : (divMod bits mod #[r, 1] p).2.size = 1 := by simp at hrsz; omega
      have hrem_eq : (divMod bits mod #[r, 1] p).2 = #[(divMod bits mod #[r, 1] p).2.getD 0 0] := by
        apply Array.ext
        · simp [hs1]
        · intro i hi1 hi2
          have hi0 : i = 0 := by simp at hi2; omega
          subst hi0
          rw [← getD_of_lt _ 0 (by omega)]
          rfl
      have hc0 := polyEval_const bits mod ((divMod bits mod #[r, 1] p).2.getD 0 0) r h (htm.2.2.2 0)
      rw [← hrem_eq, ← hev] at hc0
      have hne : (divMod bits mod #[r, 1] p).2[0]'(by omega) ≠ 0 := by
        have := htm.2.1 (by omega)
        simpa [hs1] using this
      rw [getD_of_lt _ 0 (by omega)] at hc0
      exact hne hc0.symm
  rw [hrem0, polyAdd_zero_right, polyTrim_of_trimmed _ (polyMul_trimmed _ _ _ _)] at hdm
  exact ⟨(divMod bits mod #[r, 1] p).1, htm.2.2.1, hdm⟩

theorem gcd_root_iff (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (a b : Array UInt64) (hta : PolyTrimmed a) (htb : PolyTrimmed b)
    (hma : PolyMasked bits a) (hmb : PolyMasked bits b)
    (r : UInt64) (hr : fromUint64 bits r = r) :
    polyEval bits mod (gcd bits mod a b) r = 0 ↔
      polyEval bits mod a r = 0 ∧ polyEval bits mod b r = 0 := by
  have ⟨_, hgm, hga, hgb, hmax, _⟩ := gcd_spec bits mod hf a b hta htb hma hmb
  constructor
  · intro hgr
    exact ⟨polyDivides_eval_zero bits mod hf.1 _ a hgm hma hga r hgr,
           polyDivides_eval_zero bits mod hf.1 _ b hgm hmb hgb r hgr⟩
  · intro ⟨har, hbr⟩
    have hda := polyDivides_linear_of_root bits mod hf.1 a hma r hr har
    have hdb := polyDivides_linear_of_root bits mod hf.1 b hmb r hr hbr
    have hdg := hmax #[r, 1] hda hdb
    have hlinm : PolyMasked bits #[r, 1] := by
      intro i
      cases i with
      | zero => simpa [Array.getD] using hr
      | succ j =>
        cases j with
        | zero => simpa [Array.getD] using fromUint64_one bits hf.1.1
        | succ m => rw [getD_pair_ge r 1 m, fromUint64_zero]
    exact polyDivides_eval_zero bits mod hf.1 #[r, 1] (gcd bits mod a b) hlinm hgm hdg r
      (polyEval_linear_root bits mod r hf.1 hr)

private theorem traceModStep_poly_eq (bits : Nat) (mod : UInt64) (out : Array UInt64) (param : UInt64) :
    polyTrim (if (sqr bits mod out).size < 2 then #[(sqr bits mod out).getD 0 0, param]
              else (sqr bits mod out).setIfInBounds 1 param) =
      polyAdd (sqr bits mod out) #[0, param] := by
  apply polyTrim_eq_of_trimmed_getD _ _ (polyTrim_trimmed _) (polyAdd_trimmed _ _)
  intro i
  rw [polyTrim_getD, polyAdd_getD]
  have hsq1 : (sqr bits mod out).getD 1 0 = 0 := by
    rw [sqr_getD]
    simp
  split
  · rename_i hlt2
    cases i with
    | zero =>
      have h0 : (#[(sqr bits mod out).getD 0 0, param]).getD 0 0 = (sqr bits mod out).getD 0 0 := rfl
      have hp0 : (#[(0 : UInt64), param]).getD 0 0 = 0 := rfl
      rw [h0, hp0, UInt64.xor_zero]
    | succ j =>
      cases j with
      | zero =>
        rw [hsq1, UInt64.zero_xor]
        rfl
      | succ m =>
        have hge : ¬(m + 2 < (sqr bits mod out).size) := by omega
        rw [getD_of_ge (sqr bits mod out) (m + 2) hge, getD_pair_ge _ _ m, getD_pair_ge _ _ m, UInt64.xor_zero]
  · rename_i hge2
    have h1lt : 1 < (sqr bits mod out).size := by omega
    cases i with
    | zero =>
      have h0lt : 0 < (sqr bits mod out).size := by omega
      have hp0 : (#[(0 : UInt64), param]).getD 0 0 = 0 := rfl
      rw [getD_of_lt _ 0 (by simp [h0lt]), Array.getElem_setIfInBounds (hj := h0lt),
        getD_of_lt _ 0 h0lt, hp0, UInt64.xor_zero]
      simp
    | succ j =>
      cases j with
      | zero =>
        rw [getD_of_lt _ 1 (by simp [h1lt]), Array.getElem_setIfInBounds (hj := h1lt), hsq1, UInt64.zero_xor]
        rfl
      | succ m =>
        rw [getD_pair_ge 0 param m, UInt64.xor_zero]
        by_cases hlt : m + 2 < (sqr bits mod out).size
        · rw [getD_of_lt _ (m + 2) (by simp [hlt]), Array.getElem_setIfInBounds (hj := hlt),
            getD_of_lt _ (m + 2) hlt]
          simp
        · rw [getD_of_ge _ (m + 2) (by simp [hlt]), getD_of_ge _ (m + 2) hlt]

private theorem traceModLoop_size_lt (bits : Nat) (mod : UInt64) (modulus : Array UInt64)
    (hd : modulus.size > 0) (param : UInt64) :
    ∀ k out, out.size < modulus.size → (traceModLoop bits mod modulus param k out).size < modulus.size
  | 0, _, hout => hout
  | k + 1, out, _ => by
    simp only [traceModLoop]
    exact traceModLoop_size_lt bits mod modulus hd param k _ (polyMod_size_lt bits mod modulus _ hd)

theorem traceMod_size_lt (bits : Nat) (mod : UInt64) (modulus : Array UInt64) (param : UInt64)
    (hb : 0 < bits) (hd : modulus.size > 0) :
    (traceMod bits mod modulus param).size < modulus.size := by
  unfold traceMod
  have hne : (bits == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  exact traceModLoop_size_lt bits mod modulus hd param (bits - 1) _ (polyMod_size_lt bits mod modulus _ hd)

private theorem polyMasked_x_param (bits : Nat) (param : UInt64) (hp : fromUint64 bits param = param) :
    PolyMasked bits #[0, param] := by
  intro i
  cases i with
  | zero => simp [Array.getD, fromUint64_zero]
  | succ j =>
    cases j with
    | zero => simpa [Array.getD] using hp
    | succ m => rw [getD_pair_ge 0 param m, fromUint64_zero]

private theorem traceModLoop_trimmed_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (param : UInt64) (hp : fromUint64 bits param = param) :
    ∀ k out, PolyTrimmed out → PolyMasked bits out →
      PolyTrimmed (traceModLoop bits mod modulus param k out) ∧
      PolyMasked bits (traceModLoop bits mod modulus param k out)
  | 0, _, ht, hm => ⟨ht, hm⟩
  | k + 1, out, _, _ => by
    simp only [traceModLoop]
    rw [traceModStep_poly_eq]
    have hstep := polyMod_trimmed_masked bits mod h modulus (polyAdd (sqr bits mod out) #[0, param])
      (polyAdd_masked bits _ _ (sqr_masked bits mod h out) (polyMasked_x_param bits param hp))
    exact traceModLoop_trimmed_masked bits mod h modulus param hp k _ hstep.1 hstep.2

theorem traceMod_trimmed_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (param : UInt64) (hp : fromUint64 bits param = param) :
    PolyTrimmed (traceMod bits mod modulus param) ∧ PolyMasked bits (traceMod bits mod modulus param) := by
  unfold traceMod
  split
  · exact ⟨by intro h0; simp at h0, polyMasked_empty bits⟩
  · have hinit := polyMod_trimmed_masked bits mod h modulus (polyTrim #[0, param])
      (polyTrim_masked bits _ (polyMasked_x_param bits param hp))
    exact traceModLoop_trimmed_masked bits mod h modulus param hp (bits - 1) _ hinit.1 hinit.2

private theorem traceModLoop_xor (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (hd : PolyMonic modulus) (p1 p2 : UInt64)
    (hp1 : fromUint64 bits p1 = p1) (hp2 : fromUint64 bits p2 = p2) :
    ∀ k o1 o2, PolyMasked bits o1 → PolyMasked bits o2 →
      traceModLoop bits mod modulus (p1 ^^^ p2) k (polyAdd o1 o2) =
        polyAdd (traceModLoop bits mod modulus p1 k o1) (traceModLoop bits mod modulus p2 k o2)
  | 0, _, _, _, _ => rfl
  | k + 1, o1, o2, ho1, ho2 => by
    simp only [traceModLoop]
    rw [traceModStep_poly_eq, traceModStep_poly_eq, traceModStep_poly_eq, sqr_polyAdd bits mod h]
    have hsum : polyAdd (polyAdd (sqr bits mod o1) (sqr bits mod o2)) #[0, p1 ^^^ p2] =
        polyAdd (polyAdd (sqr bits mod o1) #[0, p1]) (polyAdd (sqr bits mod o2) #[0, p2]) := by
      have hp12 : polyTrim #[0, p1 ^^^ p2] = polyAdd #[0, p1] #[0, p2] := by
        apply polyTrim_eq_of_trimmed_getD _ _ (polyTrim_trimmed _) (polyAdd_trimmed _ _)
        intro i
        rw [polyTrim_getD, polyAdd_getD]
        cases i with
        | zero => simp [Array.getD]
        | succ j =>
          cases j with
          | zero => rfl
          | succ m => rw [getD_pair_ge, getD_pair_ge, getD_pair_ge, UInt64.xor_zero]
      rw [← polyAdd_trim_right _ #[0, p1 ^^^ p2], hp12, polyAdd_assoc,
        ← polyAdd_assoc (sqr bits mod o2), polyAdd_comm (sqr bits mod o2) #[0, p1],
        polyAdd_assoc #[0, p1], ← polyAdd_assoc]
    rw [hsum, polyMod_polyAdd bits mod h modulus _ _ hd
      (polyAdd_masked bits _ _ (sqr_masked bits mod h o1) (polyMasked_x_param bits p1 hp1))
      (polyAdd_masked bits _ _ (sqr_masked bits mod h o2) (polyMasked_x_param bits p2 hp2))]
    exact traceModLoop_xor bits mod h modulus hd p1 p2 hp1 hp2 k _ _
      (polyMod_trimmed_masked bits mod h modulus _ (polyAdd_masked bits _ _ (sqr_masked bits mod h o1) (polyMasked_x_param bits p1 hp1))).2
      (polyMod_trimmed_masked bits mod h modulus _ (polyAdd_masked bits _ _ (sqr_masked bits mod h o2) (polyMasked_x_param bits p2 hp2))).2

theorem traceMod_xor_param (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (hd : PolyMonic modulus) (p1 p2 : UInt64)
    (hp1 : fromUint64 bits p1 = p1) (hp2 : fromUint64 bits p2 = p2) :
    traceMod bits mod modulus (p1 ^^^ p2) =
      polyAdd (traceMod bits mod modulus p1) (traceMod bits mod modulus p2) := by
  unfold traceMod
  split
  · simp [polyAdd_self]
  · have hinit_add : polyTrim #[0, p1 ^^^ p2] = polyAdd (polyTrim #[0, p1]) (polyTrim #[0, p2]) := by
      apply polyTrim_eq_of_trimmed_getD _ _ (polyTrim_trimmed _) (polyAdd_trimmed _ _)
      intro i
      rw [polyTrim_getD, polyAdd_getD, polyTrim_getD, polyTrim_getD]
      cases i with
      | zero => simp [Array.getD]
      | succ j =>
        cases j with
        | zero => rfl
        | succ m => rw [getD_pair_ge, getD_pair_ge, getD_pair_ge, UInt64.xor_zero]
    rw [hinit_add, polyMod_polyAdd bits mod h modulus _ _ hd
      (polyTrim_masked bits _ (polyMasked_x_param bits p1 hp1))
      (polyTrim_masked bits _ (polyMasked_x_param bits p2 hp2))]
    exact traceModLoop_xor bits mod h modulus hd p1 p2 hp1 hp2 (bits - 1) _ _
      (polyMod_trimmed_masked bits mod h modulus _ (polyTrim_masked bits _ (polyMasked_x_param bits p1 hp1))).2
      (polyMod_trimmed_masked bits mod h modulus _ (polyTrim_masked bits _ (polyMasked_x_param bits p2 hp2))).2

theorem traceMod_zero_param (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (hd : PolyMonic modulus) :
    traceMod bits mod modulus 0 = #[] := by
  have h1 := traceMod_xor_param bits mod h modulus hd 0 0 (fromUint64_zero bits) (fromUint64_zero bits)
  rw [UInt64.xor_self, polyAdd_self] at h1
  exact h1

private theorem gfTraceLoop_acc_xor (bits : Nat) (mod : UInt64) :
    ∀ k cur a1 a2,
      gfTraceLoop bits mod k cur (a1 ^^^ a2) = a1 ^^^ gfTraceLoop bits mod k cur a2
  | 0, _, _, _ => rfl
  | k + 1, cur, a1, a2 => by
    simp only [gfTraceLoop, UInt64.xor_assoc]
    exact gfTraceLoop_acc_xor bits mod k _ _ _

private theorem gfTraceLoop_sqr (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k cur acc,
      gfSqr bits mod (gfTraceLoop bits mod k cur acc) =
        gfTraceLoop bits mod k (gfSqr bits mod cur) (gfSqr bits mod acc)
  | 0, _, _ => rfl
  | k + 1, cur, acc => by
    simp only [gfTraceLoop]
    rw [gfTraceLoop_sqr bits mod h k, gfSqr_xor bits mod _ _ h]

private theorem gfTraceLoop_horner_step (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (k : Nat) (z : UInt64) :
    gfSqr bits mod (gfTraceLoop bits mod k z z) ^^^ z = gfTraceLoop bits mod (k + 1) z z := by
  rw [gfTraceLoop_sqr bits mod h k z z, UInt64.xor_comm, ← gfTraceLoop_acc_xor]
  rfl

private theorem traceModLoop_eval_at_root (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (hd : PolyMonic modulus) (hdm : PolyMasked bits modulus)
    (param r : UInt64) (hp : fromUint64 bits param = param)
    (hroot : polyEval bits mod modulus r = 0) :
    ∀ k m out, PolyMasked bits out →
      polyEval bits mod out r = gfTraceLoop bits mod m (gfMul bits mod param r) (gfMul bits mod param r) →
      polyEval bits mod (traceModLoop bits mod modulus param k out) r =
        gfTraceLoop bits mod (m + k) (gfMul bits mod param r) (gfMul bits mod param r)
  | 0, m, out, _, hout => by
    simp only [traceModLoop, Nat.add_zero]
    exact hout
  | k + 1, m, out, hm, hout => by
    simp only [traceModLoop]
    rw [traceModStep_poly_eq]
    have hstepm := polyAdd_masked bits _ _ (sqr_masked bits mod h out) (polyMasked_x_param bits param hp)
    have hnextm := (polyMod_trimmed_masked bits mod h modulus _ hstepm).2
    have hev : polyEval bits mod (polyMod bits mod modulus (polyAdd (sqr bits mod out) #[0, param])) r =
        gfTraceLoop bits mod (m + 1) (gfMul bits mod param r) (gfMul bits mod param r) := by
      rw [polyMod_eval_of_root bits mod h modulus _ hd hdm hstepm r hroot,
        polyEval_polyAdd bits mod h _ _ (sqr_masked bits mod h out) (polyMasked_x_param bits param hp) r,
        sqr_eval bits mod h out hm r, hout]
      have hxp : polyEval bits mod #[0, param] r = gfMul bits mod param r := by
        rw [polyEval_eq_sum bits mod h #[0, param] (polyMasked_x_param bits param hp) r]
        have hsz : (#[(0 : UInt64), param]).size = 2 := rfl
        have hg0 : (#[(0 : UInt64), param]).getD 0 0 = 0 := rfl
        have hg1 : (#[(0 : UInt64), param]).getD 1 0 = param := rfl
        simp only [hsz, polyEvalSum, hg0, hg1, gfMul_zero_left, UInt64.zero_xor, gfPow_one bits mod r h]
        unfold fromUint64 gfMul
        rw [UInt64.and_assoc, UInt64.and_self]
      rw [hxp]
      exact gfTraceLoop_horner_step bits mod h m (gfMul bits mod param r)
    have hrec := traceModLoop_eval_at_root bits mod h modulus hd hdm param r hp hroot k (m + 1) _ hnextm hev
    rw [show m + 1 + k = m + (k + 1) by omega] at hrec
    exact hrec

theorem traceMod_eval_at_root (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (modulus : Array UInt64) (hd : PolyMonic modulus) (hdm : PolyMasked bits modulus)
    (param r : UInt64) (hp : fromUint64 bits param = param)
    (hroot : polyEval bits mod modulus r = 0) :
    polyEval bits mod (traceMod bits mod modulus param) r =
      gfTrace bits mod (gfMul bits mod param r) := by
  unfold traceMod gfTrace
  have hne : (bits == 0) = false := by have := h.1; simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, gfMul_masked bits mod param r h]
  have hinitm := (polyMod_trimmed_masked bits mod h modulus _ (polyTrim_masked bits _ (polyMasked_x_param bits param hp))).2
  have hinitev : polyEval bits mod (polyMod bits mod modulus (polyTrim #[0, param])) r =
      gfTraceLoop bits mod 0 (gfMul bits mod param r) (gfMul bits mod param r) := by
    rw [polyMod_eval_of_root bits mod h modulus _ hd hdm (polyTrim_masked bits _ (polyMasked_x_param bits param hp)) r hroot,
      polyEval_polyTrim bits mod h _ (polyMasked_x_param bits param hp) r,
      polyEval_eq_sum bits mod h #[0, param] (polyMasked_x_param bits param hp) r]
    have hsz : (#[(0 : UInt64), param]).size = 2 := rfl
    have hg0 : (#[(0 : UInt64), param]).getD 0 0 = 0 := rfl
    have hg1 : (#[(0 : UInt64), param]).getD 1 0 = param := rfl
    simp only [hsz, polyEvalSum, hg0, hg1, gfMul_zero_left, UInt64.zero_xor, gfPow_one bits mod r h, gfTraceLoop]
    unfold fromUint64 gfMul
    rw [UInt64.and_assoc, UInt64.and_self]
  simpa using traceModLoop_eval_at_root bits mod h modulus hd hdm param r hp hroot (bits - 1) 0 _ hinitm hinitev

def polyOfRoots (bits : Nat) (mod : UInt64) : List UInt64 → Array UInt64
  | [] => #[1]
  | r :: rs => polyMul bits mod #[fromUint64 bits r, 1] (polyOfRoots bits mod rs)

theorem polyOfRoots_monic_size (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ rs : List UInt64,
      PolyMonic (polyOfRoots bits mod rs) ∧
      PolyMasked bits (polyOfRoots bits mod rs) ∧
      (polyOfRoots bits mod rs).size = rs.length + 1
  | [] => ⟨⟨by simp [polyOfRoots], rfl⟩, polyMasked_singleton bits 1 (fromUint64_one bits h.1), rfl⟩
  | r :: rs => by
    obtain ⟨hm, hmask, hsz⟩ := polyOfRoots_monic_size bits mod h rs
    have hlin : PolyMonic #[fromUint64 bits r, 1] := ⟨by simp, rfl⟩
    have hpm := polyMul_monic bits mod h #[fromUint64 bits r, 1] (polyOfRoots bits mod rs) hlin hm
    refine ⟨hpm.1, polyMul_masked bits mod h _ _, ?_⟩
    simp only [polyOfRoots, hpm.2, hsz, List.length_cons]
    have h2 : (#[fromUint64 bits r, (1 : UInt64)]).size = 2 := rfl
    omega

theorem polyOfRoots_append (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ r1 r2 : List UInt64,
      polyOfRoots bits mod (r1 ++ r2) =
        polyMul bits mod (polyOfRoots bits mod r1) (polyOfRoots bits mod r2)
  | [], r2 => by
    simp only [List.nil_append, polyOfRoots]
    obtain ⟨hm, hmask, _⟩ := polyOfRoots_monic_size bits mod h r2
    rw [polyMul_one_left bits mod h _ hmask, polyTrim_of_trimmed _ hm.trimmed]
  | r :: r1, r2 => by
    simp only [List.cons_append, polyOfRoots]
    rw [polyOfRoots_append bits mod h r1 r2, polyMul_assoc bits mod h]

theorem polyOfRoots_eval_zero_iff (bits : Nat) (mod : UInt64) (hf : IsField bits mod) (x : UInt64)
    (hx : fromUint64 bits x = x) :
    ∀ rs : List UInt64,
      (∀ r ∈ rs, fromUint64 bits r = r) →
      (polyEval bits mod (polyOfRoots bits mod rs) x = 0 ↔ x ∈ rs)
  | [], _ => by
    simp only [polyOfRoots, polyEval_const bits mod 1 x hf.1 (fromUint64_one bits hf.1.1), List.not_mem_nil]
    constructor
    · intro h1; exact absurd h1 (by decide)
    · intro h0; exact False.elim h0
  | r :: rs, hmask => by
    have hr : fromUint64 bits r = r := hmask r (List.mem_cons_self ..)
    have hrs : ∀ y ∈ rs, fromUint64 bits y = y := fun y hy => hmask y (List.mem_cons_of_mem r hy)
    have hlinm : PolyMasked bits #[r, 1] := by
      intro i
      cases i with
      | zero => simpa [Array.getD] using hr
      | succ j =>
        cases j with
        | zero => simpa [Array.getD] using fromUint64_one bits hf.1.1
        | succ m => rw [getD_pair_ge r 1 m, fromUint64_zero]
    have hprodm := (polyOfRoots_monic_size bits mod hf.1 rs).2.1
    simp only [polyOfRoots, hr, polyEval_polyMul bits mod hf.1 _ _ hlinm hprodm x]
    rw [gfMul_eq_zero_iff bits mod _ _ hf
      (polyEval_masked bits mod hf.1 _ hlinm x)
      (polyEval_masked bits mod hf.1 _ hprodm x)]
    have hlin_eval : polyEval bits mod #[r, 1] x = x ^^^ r := by
      unfold polyEval
      have hsz : (#[r, (1 : UInt64)]).size = 2 := rfl
      have hg0 : (#[r, (1 : UInt64)]).getD 0 0 = r := rfl
      have hg1 : (#[r, (1 : UInt64)]).getD 1 0 = 1 := rfl
      simp only [hsz, polyEvalLoop, hg1, hg0, gfMul_zero_left, UInt64.zero_xor,
        gfMul_one_left bits mod x hf.1, hx]
    rw [hlin_eval, polyOfRoots_eval_zero_iff bits mod hf x hx rs hrs, List.mem_cons]
    constructor
    · intro h0
      rcases h0 with hxr | hmem
      · left
        calc x = (x ^^^ r) ^^^ r := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
          _ = 0 ^^^ r := by rw [hxr]
          _ = r := UInt64.zero_xor
      · exact Or.inr hmem
    · intro hmem
      rcases hmem with rfl | hmem
      · exact Or.inl UInt64.xor_self
      · exact Or.inr hmem

private theorem findSplitLoop_spec (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (poly : Array UInt64) (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) :
    ∀ rem iter randv ff g rem' randv' ff',
      fromUint64 bits randv = randv →
      findSplitLoop bits mod poly rem iter randv ff = some (g, rem', randv', ff') →
      PolyTrimmed g ∧ PolyMasked bits g ∧
      PolyDivides bits mod g poly ∧
      1 < g.size ∧ g.size < poly.size ∧
      fromUint64 bits randv' = randv'
  | 0, _, _, _, _, _, _, _, _, h => by simp [findSplitLoop] at h
  | rem + 1, iter, randv, ff, g, rem', randv', ff', hrv, h => by
    simp [findSplitLoop] at h
    rcases h with ⟨_, h⟩
    have hrv' : fromUint64 bits (lfsrStep bits mod randv) = lfsrStep bits mod randv :=
      lfsrStep_masked bits mod randv hf.1.2.2
    have htr := traceMod_trimmed_masked bits mod hf.1 poly randv hrv
    have hgcd := gcd_spec bits mod hf (traceMod bits mod poly randv) poly
      htr.1 hpm.trimmed htr.2 hpmask
    split at h
    · rename_i hcond
      cases h
      have hne : (gcd bits mod (traceMod bits mod poly randv) poly).size ≠ poly.size := hcond.1
      have hgt1 : 1 < (gcd bits mod (traceMod bits mod poly randv) poly).size := hcond.2
      have hle_poly : (gcd bits mod (traceMod bits mod poly randv) poly).size ≤ poly.size := by
        rcases hgcd.2.2.2.1 with ⟨q, hq, heq⟩
        rw [polyTrim_of_trimmed _ hpm.trimmed] at heq
        by_cases hq0 : (polyTrim q).size = 0
        · have hqe : polyTrim q = #[] := Array.eq_empty_of_size_eq_zero hq0
          rw [← polyMul_trim_left, hqe, polyMul_zero_left] at heq
          have := hpm.size_pos
          rw [heq] at this; simp at this
        · have hmsz := polyMul_size_of_field bits mod hf (polyTrim q)
            (gcd bits mod (traceMod bits mod poly randv) poly)
            (polyTrim_trimmed q) hgcd.1 (polyTrim_masked bits q hq) hgcd.2.1 (by omega) (by omega)
          rw [polyMul_trim_left, ← heq] at hmsz
          omega
      exact ⟨hgcd.1, hgcd.2.1, hgcd.2.2.2.1, hgt1, by omega, hrv'⟩
    · exact findSplitLoop_spec bits mod hf poly hpm hpmask rem (iter + 1) _ _ g rem' randv' ff' hrv' h

private theorem polyMul_two_linear (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (r1 r2 : UInt64) (hr1 : fromUint64 bits r1 = r1) (hr2 : fromUint64 bits r2 = r2) :
    polyMul bits mod #[r1, 1] #[r2, 1] = #[gfMul bits mod r1 r2, r1 ^^^ r2, 1] := by
  have hm1 : PolyMonic #[r1, 1] := ⟨by simp, rfl⟩
  have hm2 : PolyMonic #[r2, 1] := ⟨by simp, rfl⟩
  have hpm := polyMul_monic bits mod h #[r1, 1] #[r2, 1] hm1 hm2
  have ht3 : PolyTrimmed #[gfMul bits mod r1 r2, r1 ^^^ r2, 1] := by
    intro _
    show (1 : UInt64) ≠ 0
    decide
  apply polyTrim_eq_of_trimmed_getD _ _ hpm.1.trimmed ht3
  intro k
  rw [polyMul_getD, polyMulCoeff_eq_xorSum]
  cases k with
  | zero =>
    simp only [xorSum, UInt64.zero_xor, Nat.sub_zero]
    rfl
  | succ k1 =>
    cases k1 with
    | zero =>
      simp only [xorSum, UInt64.zero_xor]
      have h00 : (#[r1, (1 : UInt64)]).getD 0 0 = r1 := rfl
      have h01 : (#[r1, (1 : UInt64)]).getD 1 0 = 1 := rfl
      have h10 : (#[r2, (1 : UInt64)]).getD 0 0 = r2 := rfl
      have h11 : (#[r2, (1 : UInt64)]).getD 1 0 = 1 := rfl
      have hrhs : (#[gfMul bits mod r1 r2, r1 ^^^ r2, (1 : UInt64)]).getD 1 0 = r1 ^^^ r2 := rfl
      rw [h00, h01, h10, h11, hrhs, gfMul_one_right bits mod r1 h, gfMul_one_left bits mod r2 h, hr1, hr2]
    | succ k2 =>
      cases k2 with
      | zero =>
        simp only [xorSum, UInt64.zero_xor]
        have h00 : (#[r1, (1 : UInt64)]).getD 0 0 = r1 := rfl
        have h01 : (#[r1, (1 : UInt64)]).getD 1 0 = 1 := rfl
        have h02 : (#[r1, (1 : UInt64)]).getD 2 0 = 0 := rfl
        have h10 : (#[r2, (1 : UInt64)]).getD 0 0 = r2 := rfl
        have h11 : (#[r2, (1 : UInt64)]).getD 1 0 = 1 := rfl
        have h12 : (#[r2, (1 : UInt64)]).getD 2 0 = 0 := rfl
        have hrhs : (#[gfMul bits mod r1 r2, r1 ^^^ r2, (1 : UInt64)]).getD 2 0 = 1 := rfl
        rw [h00, h01, h02, h10, h11, h12, hrhs, gfMul_zero_right, gfMul_zero_left,
          gfMul_one_left bits mod 1 h, fromUint64_one bits h.1, UInt64.zero_xor, UInt64.xor_zero]
      | succ m =>
        rw [xorSum_zero, getD_of_ge _ (m + 3) (by simp)]
        intro i hi
        by_cases hi2 : i < 2
        · have hge : ¬(m + 3 - i < 2) := by omega
          rw [getD_of_ge #[r2, 1] _ (by simp; omega), gfMul_zero_right]
        · rw [getD_of_ge #[r1, 1] i (by simp; omega), gfMul_zero_left]

theorem recFindRoots_factorization (bits : Nat) (mod : UInt64) (hf : IsField bits mod) :
    ∀ remDepth poly ff randv roots,
      PolyMonic poly →
      PolyMasked bits poly →
      fromUint64 bits randv = randv →
      recFindRoots bits mod remDepth poly ff randv = some roots →
      (∀ r ∈ roots, fromUint64 bits r = r) ∧
      poly = polyOfRoots bits mod roots ∧
      roots.length + 1 = poly.size := by
  intro remDepth
  induction remDepth using Nat.strongRecOn with
  | ind d ih =>
    intro poly ff randv roots hpm hpmask hrv hrec
    unfold recFindRoots at hrec
    by_cases hle1 : poly.size ≤ 1
    · simp [hle1] at hrec
    · simp only [hle1, ↓reduceIte] at hrec
      by_cases hsz2 : poly.size = 2
      · simp only [hsz2, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hrec
        subst hrec
        have hc0 : fromUint64 bits (poly.getD 0 0) = poly.getD 0 0 := hpmask 0
        have hpeq : poly = #[poly.getD 0 0, 1] := by
          apply Array.ext
          · simp [hsz2]
          · intro i hi1 hi2
            have hi : i = 0 ∨ i = 1 := by omega
            rcases hi with rfl | rfl
            · rw [← getD_of_lt poly 0 (by omega)]; rfl
            · rcases hpm with ⟨_, h1⟩
              have hidx : poly.size - 1 = 1 := by omega
              simpa [hidx] using h1
        refine ⟨fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; exact hc0, ?_, by simp [hsz2]⟩
        simp only [polyOfRoots, hc0]
        rw [← hpeq, polyMul_one_right bits mod hf.1 poly hpmask, polyTrim_of_trimmed _ hpm.trimmed]
      · have hsz2f : (poly.size == 2) = false := beq_false_of_ne hsz2
        simp only [hsz2f, Bool.false_eq_true, ↓reduceIte] at hrec
        by_cases hsz3 : poly.size = 3
        · simp only [hsz3, beq_self_eq_true, ↓reduceIte] at hrec
          by_cases hc1z : (poly.getD 1 0 == 0) = true
          · simp only [hc1z, ↓reduceIte] at hrec
            cases hrec
          · simp only [hc1z, Bool.false_eq_true, ↓reduceIte] at hrec
            have hc1_ne : poly.getD 1 0 ≠ 0 := by simpa using hc1z
            have hc0m : fromUint64 bits (poly.getD 0 0) = poly.getD 0 0 := hpmask 0
            have hc1m : fromUint64 bits (poly.getD 1 0) = poly.getD 1 0 := hpmask 1
            cases hqrt : gfQrt bits mod (gfMul bits mod (poly.getD 0 0) (gfSqr bits mod (gfInv bits mod (poly.getD 1 0)))) with
            | none =>
              simp only [hqrt] at hrec
              cases hrec
            | some root =>
              simp only [hqrt, Option.some.injEq] at hrec
              subst hrec
              obtain ⟨hrootm, hrooteq⟩ := gfQrt_spec bits mod _ root hf.1 hqrt
              let c0 := poly.getD 0 0
              let c1 := poly.getD 1 0
              let sol := gfMul bits mod root c1
              have hsolm : fromUint64 bits sol = sol := gfMul_masked bits mod root c1 hf.1
              have hsol2m : fromUint64 bits (sol ^^^ c1) = sol ^^^ c1 := by
                rw [fromUint64_xor, hsolm, hc1m]
              have hprod_c0 : gfMul bits mod sol (sol ^^^ c1) = c0 := by
                have hmul_in : fromUint64 bits (gfMul bits mod c0 (gfSqr bits mod (gfInv bits mod c1))) =
                    gfMul bits mod c0 (gfSqr bits mod (gfInv bits mod c1)) := gfMul_masked bits mod _ _ hf.1
                rw [hmul_in] at hrooteq
                have hinv_c1 : gfMul bits mod (gfInv bits mod c1) c1 = 1 :=
                  gfMul_inv_left bits mod c1 hf hc1m hc1_ne
                have hinv_sq : gfMul bits mod (gfSqr bits mod (gfInv bits mod c1)) (gfSqr bits mod c1) = 1 := by
                  rw [← gfSqr_mul bits mod _ _ hf.1, hinv_c1, gfSqr_one bits mod hf.1]
                calc gfMul bits mod sol (sol ^^^ c1)
                    = gfSqr bits mod sol ^^^ gfMul bits mod sol c1 := by
                        rw [gfMul_xor_right]; rfl
                  _ = gfMul bits mod (gfSqr bits mod root) (gfSqr bits mod c1) ^^^
                      gfMul bits mod root (gfSqr bits mod c1) := by
                        unfold sol
                        rw [gfSqr_mul bits mod root c1 hf.1, gfMul_assoc bits mod root c1 c1 hf.1]
                        rfl
                  _ = gfMul bits mod (gfSqr bits mod root ^^^ root) (gfSqr bits mod c1) :=
                        (gfMul_xor_left bits mod _ _ _ hf.1).symm
                  _ = gfMul bits mod (gfMul bits mod c0 (gfSqr bits mod (gfInv bits mod c1))) (gfSqr bits mod c1) := by
                        rw [hrooteq]
                  _ = gfMul bits mod c0 (gfMul bits mod (gfSqr bits mod (gfInv bits mod c1)) (gfSqr bits mod c1)) :=
                        gfMul_assoc bits mod _ _ _ hf.1
                  _ = gfMul bits mod c0 1 := by rw [hinv_sq]
                  _ = c0 := by rw [gfMul_one_right bits mod c0 hf.1, hc0m]
              have hxor_c1 : sol ^^^ (sol ^^^ c1) = c1 := by
                rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]
              have hpeq : poly = #[c0, c1, 1] := by
                apply Array.ext
                · simp [hsz3]
                · intro i hi1 hi2
                  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                  rcases hi with rfl | rfl | rfl
                  · rw [← getD_of_lt poly 0 (by omega)]; rfl
                  · rw [← getD_of_lt poly 1 (by omega)]; rfl
                  · rcases hpm with ⟨_, h1⟩
                    have hidx : poly.size - 1 = 2 := by omega
                    simpa [hidx] using h1
              refine ⟨?_, ?_, by simp [hsz3]⟩
              · intro r hr
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                rcases hr with rfl | rfl
                · exact hsolm
                · exact hsol2m
              · change poly = polyOfRoots bits mod [sol, sol ^^^ c1]
                simp only [polyOfRoots, hsolm, hsol2m]
                have hlin2m : PolyMasked bits #[sol ^^^ c1, 1] := by
                  intro i
                  cases i with
                  | zero => simpa [Array.getD] using hsol2m
                  | succ j =>
                    cases j with
                    | zero => simpa [Array.getD] using fromUint64_one bits hf.1.1
                    | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero]
                have htrim2 : PolyTrimmed #[sol ^^^ c1, 1] := by
                  intro _; show (1 : UInt64) ≠ 0; decide
                rw [polyMul_one_right bits mod hf.1 #[sol ^^^ c1, 1] hlin2m,
                  polyTrim_of_trimmed #[sol ^^^ c1, 1] htrim2,
                  polyMul_two_linear bits mod hf.1 sol (sol ^^^ c1) hsolm hsol2m,
                  hprod_c0, hxor_c1]
                exact hpeq
        · have hsz3f : (poly.size == 3) = false := beq_false_of_ne hsz3
          simp only [hsz3f, Bool.false_eq_true, ↓reduceIte] at hrec
          cases d with
          | zero => cases hrec
          | succ rem =>
            split at hrec
            · cases hrec
            · rename_i _ rem1 hreq
              have hremeq : rem1 = rem := by omega
              subst rem1
              split at hrec
              · cases hrec
              · next g rem' randv' ff' hsp =>
              have hlt_rem : rem' < rem + 1 := findSplitLoop_lt bits mod poly (rem + 1) 0 randv ff g rem' randv' ff' hsp
              obtain ⟨hgt, hgm, hg_div, hggt1, hglt, hrv'⟩ :=
                findSplitLoop_spec bits mod hf poly hpm hpmask (rem + 1) 0 randv ff g rem' randv' ff' hrv hsp
              let gMonic := makeMonic bits mod g
              have hgp : g.size > 0 := by omega
              have hgl : g[g.size - 1]'(Nat.sub_lt hgp Nat.zero_lt_one) ≠ 0 := hgt hgp
              have hgMonic_m : PolyMonic gMonic := makeMonic_monic bits mod g hgp hgl
              have hgMonic_mask : PolyMasked bits gMonic := makeMonic_masked bits mod hf.1 g hgm
              have hgMonic_div : PolyDivides bits mod gMonic poly := by
                rcases hg_div with ⟨q0, hq0, heq⟩
                have hg_fac := makeMonic_poly_factor bits mod hf g hgm hgp hgl
                rw [← polyMul_trim_right bits mod hf.1 q0 g, hg_fac, ← polyMul_assoc bits mod hf.1] at heq
                exact ⟨polyMul bits mod q0 #[g[g.size - 1]'(Nat.sub_lt hgp Nat.zero_lt_one)],
                  polyMul_masked bits mod hf.1 _ _, heq⟩
              rcases hgMonic_div with ⟨q0, hq0, hpoly_eq⟩
              rw [polyTrim_of_trimmed _ hpm.trimmed] at hpoly_eq
              have hdm := divMod_of_polyMul bits mod hf.1 gMonic q0 hgMonic_m hq0
              rw [← hpoly_eq] at hdm
              let q := (divMod bits mod gMonic poly).1
              have hq_eq : q = polyTrim q0 := congrArg Prod.fst hdm
              have hq_trim : PolyTrimmed q := by rw [hq_eq]; exact polyTrim_trimmed q0
              have hq_mask : PolyMasked bits q := by rw [hq_eq]; exact polyTrim_masked bits q0 hq0
              have hpoly_fac : poly = polyMul bits mod q gMonic := by
                rw [hpoly_eq, hq_eq, polyMul_trim_left]
              have hqp : q.size > 0 := by
                by_cases hq0z : q.size = 0
                · have hqe : q = #[] := Array.eq_empty_of_size_eq_zero hq0z
                  rw [hqe, polyMul_zero_left] at hpoly_fac
                  have := hpm.size_pos
                  rw [hpoly_fac] at this; simp at this
                · omega
              have hq_monic : PolyMonic q := by
                have hmsz := polyMul_size_of_field bits mod hf q gMonic hq_trim hgMonic_m.trimmed hq_mask hgMonic_mask hqp hgMonic_m.size_pos
                have hlead := polyMul_lead_coeff bits mod q gMonic hqp hgMonic_m.size_pos
                rw [← hpoly_fac] at hmsz hlead
                have hidx : q.size + gMonic.size - 2 = poly.size - 1 := by omega
                rw [hidx, hpm.lead_eq_one] at hlead
                rcases hgMonic_m with ⟨_, hgm1⟩
                rw [hgm1, gfMul_one_right bits mod _ hf.1] at hlead
                have hqlm : fromUint64 bits (q[q.size - 1]'(Nat.sub_lt hqp Nat.zero_lt_one)) =
                    q[q.size - 1]'(Nat.sub_lt hqp Nat.zero_lt_one) := by
                  simpa [getD_of_lt q _ (Nat.sub_lt hqp Nat.zero_lt_one)] using hq_mask (q.size - 1)
                rw [hqlm] at hlead
                exact ⟨hqp, hlead.symm⟩
              have hqMonic_eq : makeMonic bits mod q = q :=
                makeMonic_id_when_monic bits mod q hq_monic.1 hq_monic.2
              cases hr1 : recFindRoots bits mod rem' (makeMonic bits mod q) ff' randv' with
              | none =>
                change (match recFindRoots bits mod rem' (makeMonic bits mod q) ff' randv' with
                  | none => none
                  | some r1 =>
                    match recFindRoots bits mod rem' gMonic true randv' with
                    | none => none
                    | some r2 => some (r1 ++ r2)) = some roots at hrec
                rw [hr1] at hrec
                cases hrec
              | some r1 =>
                change (match recFindRoots bits mod rem' (makeMonic bits mod q) ff' randv' with
                  | none => none
                  | some r1 =>
                    match recFindRoots bits mod rem' gMonic true randv' with
                    | none => none
                    | some r2 => some (r1 ++ r2)) = some roots at hrec
                rw [hr1] at hrec
                cases hr2 : recFindRoots bits mod rem' gMonic true randv' with
                | none =>
                  rw [hr2] at hrec
                  cases hrec
                | some r2 =>
                  rw [hr2] at hrec
                  cases hrec
                  rw [hqMonic_eq] at hr1
                  obtain ⟨h1m, h1eq, h1len⟩ := ih rem' hlt_rem q ff' randv' r1 hq_monic hq_mask hrv' hr1
                  obtain ⟨h2m, h2eq, h2len⟩ := ih rem' hlt_rem gMonic true randv' r2 hgMonic_m hgMonic_mask hrv' hr2
                  have hpmul := polyMul_monic bits mod hf.1 q gMonic hq_monic hgMonic_m
                  refine ⟨?_, ?_, ?_⟩
                  · intro r hr
                    rw [List.mem_append] at hr
                    rcases hr with hr | hr
                    · exact h1m r hr
                    · exact h2m r hr
                  · rw [polyOfRoots_append bits mod hf.1 r1 r2, ← h1eq, ← h2eq]
                    exact hpoly_fac
                  · rw [List.length_append, hpoly_fac, hpmul.2]
                    omega

theorem recFindRoots_sound (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (remDepth : Nat) (poly : Array UInt64) (ff : Bool) (randv : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hrv : fromUint64 bits randv = randv)
    (hrec : recFindRoots bits mod remDepth poly ff randv = some roots) :
    (∀ r ∈ roots, polyEval bits mod poly r = 0 ∧ fromUint64 bits r = r) ∧
    roots.length + 1 = poly.size := by
  obtain ⟨hrm, hfac, hlen⟩ := recFindRoots_factorization bits mod hf remDepth poly ff randv roots hpm hpmask hrv hrec
  refine ⟨fun r hr => ⟨?_, hrm r hr⟩, hlen⟩
  rw [hfac]
  exact (polyOfRoots_eval_zero_iff bits mod hf r (hrm r hr) roots hrm).mpr hr

theorem recFindRoots_root_iff (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (remDepth : Nat) (poly : Array UInt64) (ff : Bool) (randv : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hrv : fromUint64 bits randv = randv)
    (hrec : recFindRoots bits mod remDepth poly ff randv = some roots)
    (x : UInt64) (hx : fromUint64 bits x = x) :
    polyEval bits mod poly x = 0 ↔ x ∈ roots := by
  obtain ⟨hrm, hfac, _⟩ := recFindRoots_factorization bits mod hf remDepth poly ff randv roots hpm hpmask hrv hrec
  rw [hfac]
  exact polyOfRoots_eval_zero_iff bits mod hf x hx roots hrm

def NoRepeatedLinearRoot (bits : Nat) (mod : UInt64) (p : Array UInt64) : Prop :=
  ∀ r, fromUint64 bits r = r → ¬ PolyDivides bits mod (polyMul bits mod #[r, 1] #[r, 1]) p

private theorem polyDivides_polyOfRoots_mem (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (r : UInt64) (hr : fromUint64 bits r = r) :
    ∀ rs : List UInt64, r ∈ rs → PolyDivides bits mod #[r, 1] (polyOfRoots bits mod rs)
  | [], hmem => by simp at hmem
  | x :: rs, hmem => by
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp only [polyOfRoots, hr]
      refine ⟨polyOfRoots bits mod rs, (polyOfRoots_monic_size bits mod h rs).2.1, ?_⟩
      rw [polyMul_comm bits mod h, polyTrim_of_trimmed _ (polyMul_trimmed _ _ _ _)]
    · simp only [polyOfRoots]
      exact polyDivides_mul_left bits mod h _ _ _ (by
        intro i
        cases i with
        | zero => simp [Array.getD, fromUint64_idem]
        | succ j =>
          cases j with
          | zero => simpa [Array.getD] using fromUint64_one bits h.1
          | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero])
        (polyDivides_polyOfRoots_mem bits mod h r hr rs hmem)

private theorem polyOfRoots_nodup_of_noRepeatedLinearRoot (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ rs : List UInt64,
      (∀ r ∈ rs, fromUint64 bits r = r) →
      NoRepeatedLinearRoot bits mod (polyOfRoots bits mod rs) →
      rs.Nodup
  | [], _, _ => List.nodup_nil
  | x :: rs, hmask, hsf => by
    rw [List.nodup_cons]
    have hxm : fromUint64 bits x = x := hmask x (List.mem_cons_self ..)
    have hrsm : ∀ y ∈ rs, fromUint64 bits y = y := fun y hy => hmask y (List.mem_cons_of_mem x hy)
    have hlinm : PolyMasked bits #[x, 1] := by
      intro i
      cases i with
      | zero => simpa [Array.getD] using hxm
      | succ j =>
        cases j with
        | zero => simpa [Array.getD] using fromUint64_one bits h.1
        | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero]
    constructor
    · intro hmem
      have hdiv_rs := polyDivides_polyOfRoots_mem bits mod h x hxm rs hmem
      rcases hdiv_rs with ⟨q, hq, heq⟩
      have hdiv2 : PolyDivides bits mod (polyMul bits mod #[x, 1] #[x, 1]) (polyOfRoots bits mod (x :: rs)) := by
        refine ⟨q, hq, ?_⟩
        simp only [polyOfRoots, hxm]
        rw [polyTrim_of_trimmed _ (polyMul_trimmed _ _ _ _),
          ← polyMul_trim_right bits mod h #[x, 1] (polyOfRoots bits mod rs), heq,
          ← polyMul_assoc bits mod h, polyMul_comm bits mod h #[x, 1] q, polyMul_assoc bits mod h]
      exact hsf x hxm hdiv2
    · apply polyOfRoots_nodup_of_noRepeatedLinearRoot bits mod h rs hrsm
      intro r hr hdiv
      have hdiv_cons : PolyDivides bits mod (polyMul bits mod #[r, 1] #[r, 1]) (polyOfRoots bits mod (x :: rs)) := by
        simp only [polyOfRoots, hxm]
        exact polyDivides_mul_left bits mod h _ _ #[x, 1] hlinm hdiv
      exact hsf r hr hdiv_cons

theorem recFindRoots_nodup_of_noRepeatedLinearRoot (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (remDepth : Nat) (poly : Array UInt64) (ff : Bool) (randv : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hrv : fromUint64 bits randv = randv)
    (hsf : NoRepeatedLinearRoot bits mod poly)
    (hrec : recFindRoots bits mod remDepth poly ff randv = some roots) :
    roots.Nodup := by
  obtain ⟨hrm, hfac, _⟩ := recFindRoots_factorization bits mod hf remDepth poly ff randv roots hpm hpmask hrv hrec
  rw [hfac] at hsf
  exact polyOfRoots_nodup_of_noRepeatedLinearRoot bits mod hf.1 roots hrm hsf

theorem findRoots_factorization (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (poly : Array UInt64) (basis : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hb : fromUint64 bits basis = basis)
    (hfr : findRoots bits mod poly basis = some roots) :
    (∀ r ∈ roots, fromUint64 bits r = r) ∧
    poly = polyOfRoots bits mod roots ∧
    roots.length + 1 = poly.size := by
  unfold findRoots at hfr
  split at hfr
  · cases hfr
  · by_cases hsz1 : poly.size = 1
    · simp only [hsz1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hfr
      subst hfr
      have hpeq : poly = #[1] := by
        apply Array.ext
        · simp [hsz1]
        · intro i hi1 hi2
          have hi0 : i = 0 := by omega
          subst hi0
          rcases hpm with ⟨_, h1⟩
          have hidx : poly.size - 1 = 0 := by omega
          simpa [hidx] using h1
      exact ⟨fun _ h => by simp at h, by simp [polyOfRoots, hpeq], by simp [hsz1]⟩
    · have hsz1f : (poly.size == 1) = false := beq_false_of_ne hsz1
      simp only [hsz1f, Bool.false_eq_true, ↓reduceIte] at hfr
      cases hrec : recFindRoots bits mod bits poly false basis with
      | none => simp [hrec] at hfr
      | some rs =>
        simp only [hrec] at hfr
        split at hfr
        · cases hfr
          exact recFindRoots_factorization bits mod hf bits poly false basis roots hpm hpmask hb hrec
        · cases hfr

theorem findRoots_sound (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (poly : Array UInt64) (basis : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hb : fromUint64 bits basis = basis)
    (hfr : findRoots bits mod poly basis = some roots) :
    (∀ r ∈ roots, polyEval bits mod poly r = 0 ∧ fromUint64 bits r = r) ∧
    roots.length + 1 = poly.size := by
  obtain ⟨hrm, hfac, hlen⟩ := findRoots_factorization bits mod hf poly basis roots hpm hpmask hb hfr
  refine ⟨fun r hr => ⟨?_, hrm r hr⟩, hlen⟩
  rw [hfac]
  exact (polyOfRoots_eval_zero_iff bits mod hf r (hrm r hr) roots hrm).mpr hr

theorem findRoots_root_iff (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (poly : Array UInt64) (basis : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hb : fromUint64 bits basis = basis)
    (hfr : findRoots bits mod poly basis = some roots)
    (x : UInt64) (hx : fromUint64 bits x = x) :
    polyEval bits mod poly x = 0 ↔ x ∈ roots := by
  obtain ⟨hrm, hfac, _⟩ := findRoots_factorization bits mod hf poly basis roots hpm hpmask hb hfr
  rw [hfac]
  exact polyOfRoots_eval_zero_iff bits mod hf x hx roots hrm

theorem findRoots_nodup_of_noRepeatedLinearRoot (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (poly : Array UInt64) (basis : UInt64) (roots : List UInt64)
    (hpm : PolyMonic poly) (hpmask : PolyMasked bits poly) (hb : fromUint64 bits basis = basis)
    (hsf : NoRepeatedLinearRoot bits mod poly)
    (hfr : findRoots bits mod poly basis = some roots) :
    roots.Nodup := by
  obtain ⟨hrm, hfac, _⟩ := findRoots_factorization bits mod hf poly basis roots hpm hpmask hb hfr
  rw [hfac] at hsf
  exact polyOfRoots_nodup_of_noRepeatedLinearRoot bits mod hf.1 roots hrm hsf

theorem findRoots_duplicate_root_witness :
    findRoots 4 3 #[2, 1, 2, 1] 1 = some [1, 2, 1] := by
  unfold findRoots
  have h0 : ((#[(2 : UInt64), 1, 2, 1]).size == 0 || (1 : UInt64) == 0) = false := by decide
  have h1 : ((#[(2 : UInt64), 1, 2, 1]).size == 1) = false := by decide
  simp only [h0, h1, Bool.false_eq_true, ↓reduceIte]
  have hsp : findSplitLoop 4 3 #[2, 1, 2, 1] 4 0 1 false = some (#[2, 3, 1], 3, 2, false) := by decide
  have hmm1 : makeMonic 4 3 #[2, 3, 1] = #[2, 3, 1] := by decide
  have hdm : divMod 4 3 #[2, 3, 1] #[2, 1, 2, 1] = (#[1, 1], #[]) := by decide
  have hmm2 : makeMonic 4 3 #[1, 1] = #[1, 1] := by decide
  have hrec1 : recFindRoots 4 3 3 #[1, 1] false 2 = some [1] := recFindRoots_linear 4 3 3 1 false 2
  have hrec2 : recFindRoots 4 3 3 #[2, 3, 1] true 2 = some [2, 1] := by
    unfold recFindRoots
    have hq : gfQrt 4 3 (gfMul 4 3 2 (gfSqr 4 3 (gfInv 4 3 3))) = some 15 := by decide
    have hmul : gfMul 4 3 15 3 = 2 := by decide
    have hxor : (2 : UInt64) ^^^ 3 = 1 := by decide
    simp only [show (#[(2 : UInt64), 3, 1]).size = 3 by rfl,
      show (#[(2 : UInt64), 3, 1]).getD 0 0 = 2 by rfl,
      show (#[(2 : UInt64), 3, 1]).getD 1 0 = 3 by rfl,
      show ¬(3 ≤ 1) by omega, show ((3 : Nat) == 2) = false by decide,
      beq_self_eq_true, show ((3 : UInt64) == 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte, hq, hmul, hxor]
  have hrec : recFindRoots 4 3 4 #[2, 1, 2, 1] false 1 = some [1, 2, 1] := by
    unfold recFindRoots
    simp only [show (#[(2 : UInt64), 1, 2, 1]).size = 4 by rfl,
      show ¬(4 ≤ 1) by omega, show ((4 : Nat) == 2) = false by decide,
      show ((4 : Nat) == 3) = false by decide, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hnone; rw [hsp] at hnone; cases hnone
    · rename_i g rem' rv' ff' hsome
      rw [hsp] at hsome
      simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl, rfl, rfl⟩
      simp only [hmm1, hdm, hmm2, hrec1, hrec2]
      rfl
  simp [hrec]

def bmDisc (bits : Nat) (mod : UInt64) (syn cur : Array UInt64) (n : Nat) : UInt64 :=
  discrepancyLoop bits mod syn cur n (cur.size - 1) (syn.getD n 0)

private theorem discrepancyLoop_acc_xor (bits : Nat) (mod : UInt64) (syn cur : Array UInt64) (n : Nat) :
    ∀ k a1 a2,
      discrepancyLoop bits mod syn cur n k (a1 ^^^ a2) =
        a1 ^^^ discrepancyLoop bits mod syn cur n k a2
  | 0, _, _ => rfl
  | k + 1, a1, a2 => by
    simp only [discrepancyLoop, UInt64.xor_assoc]
    exact discrepancyLoop_acc_xor bits mod syn cur n k _ _

private theorem discrepancyLoop_eq_xorSum (bits : Nat) (mod : UInt64) (syn cur : Array UInt64) (n : Nat) :
    ∀ k, discrepancyLoop bits mod syn cur n k 0 =
      xorSum (fun i => gfMul bits mod (syn.getD (n - (i + 1)) 0) (cur.getD (i + 1) 0)) k
  | 0 => rfl
  | k + 1 => by
    simp only [discrepancyLoop, UInt64.zero_xor, xorSum]
    conv => lhs; rw [← @UInt64.xor_zero (gfMul bits mod (syn.getD (n - (k + 1)) 0) (cur.getD (k + 1) 0))]
    rw [discrepancyLoop_acc_xor, discrepancyLoop_eq_xorSum bits mod syn cur n k, UInt64.xor_comm]

private theorem bmDisc_eq_xorSum (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (syn cur : Array UInt64) (hsyn : PolyMasked bits syn) (hsz : 1 ≤ cur.size)
    (hc0 : cur.getD 0 0 = 1) (n : Nat) :
    bmDisc bits mod syn cur n =
      xorSum (fun i => gfMul bits mod (syn.getD (n - i) 0) (cur.getD i 0)) cur.size := by
  unfold bmDisc
  conv => lhs; rw [← @UInt64.xor_zero (syn.getD n 0)]
  rw [discrepancyLoop_acc_xor, discrepancyLoop_eq_xorSum]
  have hsplit : ∀ m (g : Nat → UInt64), xorSum g (m + 1) = g 0 ^^^ xorSum (fun i => g (i + 1)) m := by
    intro m g
    induction m with
    | zero => simp [xorSum, UInt64.zero_xor, UInt64.xor_zero]
    | succ p ih =>
      change xorSum g (p + 1) ^^^ g (p + 1) = g 0 ^^^ (xorSum (fun i => g (i + 1)) p ^^^ g (p + 1))
      rw [ih, UInt64.xor_assoc]
  have hcur : cur.size = (cur.size - 1) + 1 := by omega
  conv => rhs; rw [hcur]
  rw [hsplit]
  simp only [Nat.sub_zero, hc0, gfMul_one_right bits mod _ h, hsyn n]

private theorem bmDisc_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (syn cur : Array UInt64) (hsyn : PolyMasked bits syn) (hsz : 1 ≤ cur.size)
    (hc0 : cur.getD 0 0 = 1) (n : Nat) :
    fromUint64 bits (bmDisc bits mod syn cur n) = bmDisc bits mod syn cur n := by
  rw [bmDisc_eq_xorSum bits mod h syn cur hsyn hsz hc0 n]
  suffices ∀ m, fromUint64 bits (xorSum (fun i => gfMul bits mod (syn.getD (n - i) 0) (cur.getD i 0)) m) =
      xorSum (fun i => gfMul bits mod (syn.getD (n - i) 0) (cur.getD i 0)) m from this cur.size
  intro m
  induction m with
  | zero => exact fromUint64_zero bits
  | succ p ih =>
    simp only [xorSum, fromUint64_xor, ih]
    congr 1
    exact gfMul_masked bits mod _ _ h

private theorem bmUpdatePoly_size (bits : Nat) (mod : UInt64) (cur prev : Array UInt64) (x : Nat) (factor : UInt64) :
    (bmUpdatePoly bits mod cur prev x factor).size = cur.size := by
  simp [bmUpdatePoly]

private theorem bmUpdatePoly_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (cur prev : Array UInt64) (hcur : PolyMasked bits cur) (x : Nat) (factor : UInt64) :
    PolyMasked bits (bmUpdatePoly bits mod cur prev x factor) := by
  intro i
  unfold bmUpdatePoly
  by_cases hi : i < cur.size
  · rw [getD_of_lt _ i (by simp [hi]), Array.getElem_ofFn]
    have hci : fromUint64 bits (cur[i]'hi) = cur[i]'hi := by
      simpa [getD_of_lt cur i hi] using hcur i
    split
    · rw [fromUint64_xor, hci]
      congr 1
      exact gfMul_masked bits mod _ _ h
    · exact hci
  · rw [getD_of_ge _ i (by simp [hi]), fromUint64_zero]

private theorem bmUpdatePoly_getD_zero (bits : Nat) (mod : UInt64) (cur prev : Array UInt64)
    (hcur : 1 ≤ cur.size) (x : Nat) (hx : 1 ≤ x) (factor : UInt64) :
    (bmUpdatePoly bits mod cur prev x factor).getD 0 0 = cur.getD 0 0 := by
  unfold bmUpdatePoly
  rw [getD_of_lt _ 0 (by simp; omega), Array.getElem_ofFn, getD_of_lt cur 0 (by omega)]
  have hlt : ¬(0 ≥ x) := by omega
  simp [hlt]

private theorem bmDisc_update (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (syn cur resized prev : Array UInt64) (x : Nat) (factor : UInt64) (j : Nat)
    (hsyn : PolyMasked bits syn)
    (hcur_sz : 1 ≤ cur.size) (hcur0 : cur.getD 0 0 = 1)
    (hprev_sz : 1 ≤ prev.size) (hprev0 : prev.getD 0 0 = 1)
    (hres_ge_cur : cur.size ≤ resized.size)
    (hres_ge_prev : prev.size + x ≤ resized.size)
    (hres_get : ∀ i, resized.getD i 0 = cur.getD i 0)
    (hx : 1 ≤ x) (_hj : x ≤ j) :
    bmDisc bits mod syn (bmUpdatePoly bits mod resized prev x factor) j =
      bmDisc bits mod syn cur j ^^^ gfMul bits mod factor (bmDisc bits mod syn prev (j - x)) := by
  have hup_sz : (bmUpdatePoly bits mod resized prev x factor).size = resized.size :=
    bmUpdatePoly_size bits mod resized prev x factor
  have hres0 : resized.getD 0 0 = 1 := by rw [hres_get 0, hcur0]
  have hup0 : (bmUpdatePoly bits mod resized prev x factor).getD 0 0 = 1 := by
    rw [bmUpdatePoly_getD_zero bits mod resized prev (by omega) x hx factor, hres0]
  rw [bmDisc_eq_xorSum bits mod h syn _ hsyn (by omega) hup0 j,
    bmDisc_eq_xorSum bits mod h syn cur hsyn hcur_sz hcur0 j,
    bmDisc_eq_xorSum bits mod h syn prev hsyn hprev_sz hprev0 (j - x),
    hup_sz, xorSum_gfMul_left]
  have hget_up : ∀ i, i < resized.size →
      (bmUpdatePoly bits mod resized prev x factor).getD i 0 =
        cur.getD i 0 ^^^ (if x ≤ i then gfMul bits mod factor (prev.getD (i - x) 0) else 0) := by
    intro i hi
    unfold bmUpdatePoly
    rw [getD_of_lt _ i (by simp [hi]), Array.getElem_ofFn, ← getD_of_lt resized i hi, hres_get i]
    by_cases hxi : x ≤ i
    · by_cases hltp : i - x < prev.size
      · simp [hxi, hltp]
      · simp only [hxi, hltp, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [getD_of_ge prev (i - x) hltp, gfMul_zero_right, UInt64.xor_zero]
    · simp [hxi]
  have hsplit_sum : xorSum (fun i => gfMul bits mod (syn.getD (j - i) 0)
        ((bmUpdatePoly bits mod resized prev x factor).getD i 0)) resized.size =
      xorSum (fun i => gfMul bits mod (syn.getD (j - i) 0) (cur.getD i 0)) resized.size ^^^
      xorSum (fun i => if x ≤ i then gfMul bits mod factor (gfMul bits mod (syn.getD (j - i) 0) (prev.getD (i - x) 0)) else 0) resized.size := by
    rw [← xorSum_xor]
    apply xorSum_congr
    intro i hi
    rw [hget_up i hi, gfMul_xor_right]
    congr 1
    by_cases hxi : x ≤ i
    · simp only [hxi, ↓reduceIte]
      rw [← gfMul_assoc bits mod _ _ _ h, gfMul_comm bits mod (syn.getD (j - i) 0) factor h,
        gfMul_assoc bits mod factor _ _ h]
    · simp [hxi, gfMul_zero_right]
  rw [hsplit_sum]
  congr 1
  · have hpad : ∀ d, xorSum (fun i => gfMul bits mod (syn.getD (j - i) 0) (cur.getD i 0)) (cur.size + d) =
        xorSum (fun i => gfMul bits mod (syn.getD (j - i) 0) (cur.getD i 0)) cur.size := by
      intro d
      induction d with
      | zero => rfl
      | succ p ih =>
        rw [← Nat.add_assoc, xorSum, ih, getD_of_ge cur (cur.size + p) (by omega),
          gfMul_zero_right, UInt64.xor_zero]
    have hsz : resized.size = cur.size + (resized.size - cur.size) := by omega
    rw [hsz, hpad]
  · obtain ⟨d, hd⟩ : ∃ d, resized.size = (x + prev.size) + d := ⟨resized.size - (x + prev.size), by omega⟩
    rw [hd]
    have htail : ∀ m, xorSum (fun i => if x ≤ i then gfMul bits mod factor (gfMul bits mod (syn.getD (j - i) 0) (prev.getD (i - x) 0)) else 0)
        ((x + prev.size) + m) =
        xorSum (fun i => if x ≤ i then gfMul bits mod factor (gfMul bits mod (syn.getD (j - i) 0) (prev.getD (i - x) 0)) else 0)
        (x + prev.size) := by
      intro m
      induction m with
      | zero => rfl
      | succ p ih =>
        rw [← Nat.add_assoc, xorSum, ih]
        have hge : x ≤ x + prev.size + p := by omega
        have hnp : ¬(x + prev.size + p - x < prev.size) := by omega
        simp [hge, getD_of_ge prev _ hnp, gfMul_zero_right]
    rw [htail d, ← xorSum_shift (fun m => gfMul bits mod factor (gfMul bits mod (syn.getD (j - x - m) 0) (prev.getD m 0))) x prev.size]
    apply xorSum_congr
    intro i _
    by_cases hxi : x ≤ i
    · simp only [hxi, ↓reduceIte]
      have hsub : j - i = j - x - (i - x) := by omega
      rw [hsub]
    · simp [hxi]

private theorem berlekampMasseyLoop_spec (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (syn : Array UInt64) (hsyn : PolyMasked bits syn) (maxDeg : Nat) :
    ∀ rem n current prev b mFlag nSwap poly,
      PolyMasked bits current →
      PolyMasked bits prev →
      1 ≤ current.size →
      current.size ≤ maxDeg + 1 →
      current.getD 0 0 = 1 →
      1 ≤ prev.size →
      prev.getD 0 0 = 1 →
      fromUint64 bits b = b →
      b ≠ 0 →
      (∀ j, current.size - 1 ≤ j → j < n → bmDisc bits mod syn current j = 0) →
      (mFlag = false → current.size = 1 ∧ prev.size = 1) →
      (mFlag = true →
        nSwap < n ∧
        (current.size - 1) + (prev.size - 1) = nSwap + 1 ∧
        (∀ j, prev.size - 1 ≤ j → j < nSwap → bmDisc bits mod syn prev j = 0) ∧
        bmDisc bits mod syn prev nSwap = b) →
      berlekampMasseyLoop bits mod syn maxDeg rem n current prev b = some poly →
      PolyMasked bits poly ∧
      1 ≤ poly.size ∧
      poly.size ≤ maxDeg + 1 ∧
      poly.getD 0 0 = 1 ∧
      poly.getD (poly.size - 1) 0 ≠ 0 ∧
      (∀ j, poly.size - 1 ≤ j → j < n + rem → bmDisc bits mod syn poly j = 0)
  | 0, n, current, _, _, _, _, poly, hcurm, _, hcsz, hcmax, hc0, _, _, _, _, hlfsr, _, _, hbm => by
    simp only [berlekampMasseyLoop] at hbm
    split at hbm
    · rename_i hcond
      have hne : current.getD (current.size - 1) 0 ≠ 0 := by
        have := (Bool.and_eq_true _ _).mp hcond |>.2
        simpa using this
      cases hbm
      exact ⟨hcurm, hcsz, hcmax, hc0, hne, fun j hj1 hj2 => hlfsr j hj1 (by omega)⟩
    · cases hbm
  | rem + 1, n, current, prev, b, mFlag, nSwap, poly,
    hcurm, hprevm, hcsz, hcmax, hc0, hpsz, hp0, hbm_mask, hbne, hlfsr, hm0, hm1, hbm => by
    unfold berlekampMasseyLoop at hbm
    dsimp only at hbm
    have hdisc_def : discrepancyLoop bits mod syn current n (current.size - 1) (syn.getD n 0) =
        bmDisc bits mod syn current n := rfl
    rw [hdisc_def] at hbm
    by_cases hdisc0 : (bmDisc bits mod syn current n == 0) = true
    · simp only [hdisc0, ↓reduceIte] at hbm
      have hd0 : bmDisc bits mod syn current n = 0 := by simpa using hdisc0
      have hres := berlekampMasseyLoop_spec bits mod hf syn hsyn maxDeg rem (n + 1) current prev b mFlag nSwap poly
        hcurm hprevm hcsz hcmax hc0 hpsz hp0 hbm_mask hbne
        (fun j hj1 hj2 => by
          by_cases hjn : j = n
          · subst hjn; exact hd0
          · exact hlfsr j hj1 (by omega))
        hm0
        (fun ht => by
          obtain ⟨h1, h2, h3, h4⟩ := hm1 ht
          exact ⟨by omega, h2, h3, h4⟩)
        hbm
      rcases hres with ⟨r1, r2, r3, r4, r5, r6⟩
      exact ⟨r1, r2, r3, r4, r5, fun j hj1 hj2 => r6 j hj1 (by omega)⟩
    · simp only [hdisc0, Bool.false_eq_true, ↓reduceIte] at hbm
      have hdne : bmDisc bits mod syn current n ≠ 0 := by simpa using hdisc0
      let disc := bmDisc bits mod syn current n
      have hdiscm : fromUint64 bits disc = disc := bmDisc_masked bits mod hf.1 syn current hsyn hcsz hc0 n
      let x := n + 1 - (current.size - 1) - (prev.size - 1)
      let bInv := gfInv bits mod b
      let doSwap := decide (2 * (current.size - 1) ≤ n)
      split at hbm
      · cases hbm
      · rename_i hnoguard
        let factor := gfMul bits mod disc bInv
        let resized := if doSwap = true then Array.ofFn fun (i : Fin (prev.size + x)) => current.getD i.val 0 else current
        let current' := bmUpdatePoly bits mod resized prev x factor
        cases mFlag with
        | false =>
          obtain ⟨hc1, hp1⟩ := hm0 rfl
          have hswap : doSwap = true := by simp [doSwap, hc1]
          have hx_eq : x = n + 1 := by simp [x, hc1, hp1]
          have hmax_ok : prev.size + x - 1 ≤ maxDeg := by
            have hsw : decide (2 * (current.size - 1) ≤ n) = true := hswap
            change ¬((decide (2 * (current.size - 1) ≤ n) && decide (prev.size + x - 1 > maxDeg)) = true) at hnoguard
            rw [hsw, Bool.true_and, decide_eq_true_eq] at hnoguard
            omega
          have hres_sz : resized.size = n + 2 := by
            simp only [resized, hswap, ↓reduceIte, Array.size_ofFn]
            omega
          have hcur'_sz : current'.size = n + 2 := by rw [bmUpdatePoly_size, hres_sz]
          have hres_mask : PolyMasked bits resized := by
            intro i
            simp only [resized, hswap, ↓reduceIte]
            by_cases hi : i < prev.size + x
            · rw [getD_of_lt _ i (by simp [hi]), Array.getElem_ofFn]
              exact hcurm i
            · rw [getD_of_ge _ i (by simp [hi]), fromUint64_zero]
          have hcur'_mask : PolyMasked bits current' :=
            bmUpdatePoly_masked bits mod hf.1 resized prev hres_mask x factor
          have hcur'_0 : current'.getD 0 0 = 1 := by
            rw [bmUpdatePoly_getD_zero bits mod resized prev (by omega) x (by omega) factor]
            simp only [resized, hswap, ↓reduceIte]
            rw [getD_of_lt _ 0 (by simp; omega), Array.getElem_ofFn, hc0]
          have hswap_prop : 2 * (current.size - 1) ≤ n := by omega
          simp only [hswap_prop, ↓reduceIte] at hbm
          have hres := berlekampMasseyLoop_spec bits mod hf syn hsyn maxDeg rem (n + 1) current' current disc true n poly
            hcur'_mask hcurm (by omega) (by omega) hcur'_0 hcsz hc0 hdiscm hdne
            (fun j hj1 hj2 => by omega)
            (fun h => by cases h)
            (fun _ => ⟨by omega, by omega, hlfsr, rfl⟩)
            (by simpa [current', resized, factor, bInv, x, disc, doSwap, hswap, hswap_prop] using hbm)
          rcases hres with ⟨r1, r2, r3, r4, r5, r6⟩
          exact ⟨r1, r2, r3, r4, r5, fun j hj1 hj2 => r6 j hj1 (by omega)⟩
        | true =>
          obtain ⟨hnswap_lt, hsum, hprev_lfsr, hprev_disc⟩ := hm1 rfl
          have hx_eq : x = n - nSwap := by omega
          have hx1 : 1 ≤ x := by omega
          have hres_ge_cur : current.size ≤ resized.size := by
            simp only [resized]
            by_cases hs : doSwap = true
            · simp only [hs, ↓reduceIte, Array.size_ofFn]
              have hle : 2 * (current.size - 1) ≤ n := of_decide_eq_true hs
              omega
            · simp [hs]
          have hres_ge_prev : prev.size + x ≤ resized.size := by
            simp only [resized]
            by_cases hs : doSwap = true
            · simp [hs]
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]
              have hgt : ¬(2 * (current.size - 1) ≤ n) := by simpa [doSwap] using hs
              omega
          have hres_get : ∀ i, resized.getD i 0 = current.getD i 0 := by
            intro i
            simp only [resized]
            by_cases hs : doSwap = true
            · simp only [hs, ↓reduceIte]
              by_cases hi : i < prev.size + x
              · rw [getD_of_lt _ i (by simp [hi]), Array.getElem_ofFn]
              · rw [getD_of_ge _ i (by simp [hi]), getD_of_ge current i (by
                  have hle : 2 * (current.size - 1) ≤ n := of_decide_eq_true hs
                  omega)]
            · simp [hs]
          have hres_mask : PolyMasked bits resized := by
            intro i
            rw [hres_get i]
            exact hcurm i
          have hcur'_mask : PolyMasked bits current' :=
            bmUpdatePoly_masked bits mod hf.1 resized prev hres_mask x factor
          have hcur'_sz : current'.size = resized.size := bmUpdatePoly_size bits mod resized prev x factor
          have hcur'_0 : current'.getD 0 0 = 1 := by
            rw [bmUpdatePoly_getD_zero bits mod resized prev (by omega) x hx1 factor, hres_get 0, hc0]
          have hcur'_max : current'.size ≤ maxDeg + 1 := by
            rw [hcur'_sz]
            simp only [resized]
            by_cases hs : doSwap = true
            · simp only [hs, ↓reduceIte, Array.size_ofFn]
              change ¬((doSwap && decide (prev.size + x - 1 > maxDeg)) = true) at hnoguard
              rw [hs, Bool.true_and, decide_eq_true_eq] at hnoguard
              omega
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]
              exact hcmax
          have hcur'_lfsr : ∀ j, current'.size - 1 ≤ j → j < n + 1 → bmDisc bits mod syn current' j = 0 := by
            intro j hj1 hj2
            have hjx : x ≤ j ∧ prev.size - 1 ≤ j - x := by
              rw [hcur'_sz] at hj1
              simp only [resized] at hj1
              by_cases hs : doSwap = true
              · simp only [hs, ↓reduceIte, Array.size_ofFn] at hj1
                omega
              · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hj1
                have hgt : ¬(2 * (current.size - 1) ≤ n) := by simpa [doSwap] using hs
                omega
            rw [bmDisc_update bits mod hf.1 syn current resized prev x factor j
              hsyn hcsz hc0 hpsz hp0 hres_ge_cur hres_ge_prev hres_get hx1 hjx.1]
            by_cases hjn : j = n
            · rw [hjn]
              have hsub : n - x = nSwap := by omega
              rw [hsub, hprev_disc]
              change disc ^^^ gfMul bits mod (gfMul bits mod disc (gfInv bits mod b)) b = 0
              rw [gfMul_assoc bits mod disc _ b hf.1, gfMul_inv_left bits mod b hf hbm_mask hbne,
                gfMul_one_right bits mod disc hf.1, hdiscm, UInt64.xor_self]
            · have hj_lt : j < n := by omega
              have hjx_lt : j - x < nSwap := by omega
              rw [hlfsr j (by omega) hj_lt, hprev_lfsr (j - x) hjx.2 hjx_lt,
                gfMul_zero_right, UInt64.xor_zero]
          by_cases hs : doSwap = true
          · have hle_n : 2 * (current.size - 1) ≤ n := of_decide_eq_true hs
            simp only [hle_n, ↓reduceIte] at hbm
            have hcur'_sz_eq : current'.size = prev.size + x := by simp [hcur'_sz, resized, hs]
            have hres := berlekampMasseyLoop_spec bits mod hf syn hsyn maxDeg rem (n + 1) current' current disc true n poly
              hcur'_mask hcurm (by omega) hcur'_max hcur'_0 hcsz hc0 hdiscm hdne
              hcur'_lfsr
              (fun h => by cases h)
              (fun _ => ⟨by omega, by omega, hlfsr, rfl⟩)
              (by simpa [current', resized, factor, bInv, x, disc, doSwap, hs, hle_n] using hbm)
            rcases hres with ⟨r1, r2, r3, r4, r5, r6⟩
            exact ⟨r1, r2, r3, r4, r5, fun j hj1 hj2 => r6 j hj1 (by omega)⟩
          · have hgt_n : ¬(2 * (current.size - 1) ≤ n) := by simpa [doSwap] using hs
            simp only [hgt_n, ↓reduceIte] at hbm
            have hcur'_sz_eq : current'.size = current.size := by simp [hcur'_sz, resized, hs]
            have hres := berlekampMasseyLoop_spec bits mod hf syn hsyn maxDeg rem (n + 1) current' prev b true nSwap poly
              hcur'_mask hprevm (by omega) hcur'_max hcur'_0 hpsz hp0 hbm_mask hbne
              hcur'_lfsr
              (fun h => by cases h)
              (fun _ => ⟨by omega, by omega, hprev_lfsr, hprev_disc⟩)
              (by simpa [current', resized, factor, bInv, x, disc, doSwap, hs, hgt_n] using hbm)
            rcases hres with ⟨r1, r2, r3, r4, r5, r6⟩
            exact ⟨r1, r2, r3, r4, r5, fun j hj1 hj2 => r6 j hj1 (by omega)⟩

theorem berlekampMassey_spec (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (syn : Array UInt64) (hsyn : PolyMasked bits syn) (maxDeg : Nat) (poly : Array UInt64)
    (hbm : berlekampMassey bits mod syn maxDeg = some poly) :
    PolyMasked bits poly ∧
    1 ≤ poly.size ∧
    poly.size ≤ maxDeg + 1 ∧
    poly.getD 0 0 = 1 ∧
    poly.getD (poly.size - 1) 0 ≠ 0 ∧
    (∀ j, poly.size - 1 ≤ j → j < syn.size →
      discrepancyLoop bits mod syn poly j (poly.size - 1) (syn.getD j 0) = 0) := by
  unfold berlekampMassey at hbm
  have h1m : PolyMasked bits #[1] := polyMasked_singleton bits 1 (fromUint64_one bits hf.1.1)
  have hres := berlekampMasseyLoop_spec bits mod hf syn hsyn maxDeg syn.size 0 #[1] #[1] 1 false 0 poly
    h1m h1m (by simp) (by simp) rfl (by simp) rfl (fromUint64_one bits hf.1.1) (by decide)
    (fun j _ hj => by omega)
    (fun _ => ⟨rfl, rfl⟩)
    (fun h => by cases h)
    hbm
  rcases hres with ⟨r1, r2, r3, r4, r5, r6⟩
  exact ⟨r1, r2, r3, r4, r5, fun j hj1 hj2 => r6 j hj1 (by omega)⟩

private theorem array_reverse_getD (a : Array UInt64) (i : Nat) (hi : i < a.size) :
    a.reverse.getD i 0 = a.getD (a.size - 1 - i) 0 := by
  have hir : i < a.reverse.size := by simp [hi]
  have hsub : a.size - 1 - i < a.size := by omega
  rw [getD_of_lt a.reverse i hir, getD_of_lt a (a.size - 1 - i) hsub, Array.getElem_reverse]

theorem berlekampMassey_reverse_monic (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (syn : Array UInt64) (hsyn : PolyMasked bits syn) (maxDeg : Nat) (poly : Array UInt64)
    (hbm : berlekampMassey bits mod syn maxDeg = some poly) :
    PolyMonic poly.reverse ∧
    PolyMasked bits poly.reverse ∧
    poly.reverse.getD 0 0 ≠ 0 := by
  obtain ⟨hm, hge1, _, hc0, hlast, _⟩ := berlekampMassey_spec bits mod hf syn hsyn maxDeg poly hbm
  refine ⟨⟨by simp; omega, ?_⟩, ?_, ?_⟩
  · have hlt : poly.reverse.size - 1 < poly.reverse.size := by simp; omega
    have hg := array_reverse_getD poly (poly.reverse.size - 1) (by simp; omega)
    rw [getD_of_lt poly.reverse _ hlt] at hg
    have hidx : poly.size - 1 - (poly.reverse.size - 1) = 0 := by simp
    rw [hidx, hc0] at hg
    exact hg
  · intro i
    by_cases hi : i < poly.size
    · rw [array_reverse_getD poly i hi]
      exact hm (poly.size - 1 - i)
    · rw [getD_of_ge poly.reverse i (by simp [hi]), fromUint64_zero]
  · rw [array_reverse_getD poly 0 (by omega), Nat.sub_zero]
    exact hlast

private theorem reconstructAllSyndromesLoop_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (os : Array UInt64) (hos : PolyMasked bits os) :
    ∀ rem i acc, PolyMasked bits acc →
      PolyMasked bits (reconstructAllSyndromesLoop bits mod os rem i acc)
  | 0, _, _, hacc => hacc
  | rem + 1, i, acc, hacc => by
    simp only [reconstructAllSyndromesLoop]
    let acc1 := acc.setIfInBounds (2 * i) (os.getD i 0)
    have hacc1 : PolyMasked bits acc1 := by
      intro k
      by_cases hk : k < acc.size
      · rw [getD_of_lt acc1 k (by simp [acc1, hk]), Array.getElem_setIfInBounds (hj := hk)]
        split
        · exact hos i
        · simpa [getD_of_lt acc k hk] using hacc k
      · rw [getD_of_ge acc1 k (by simp [acc1, hk]), fromUint64_zero]
    have hacc2 : PolyMasked bits (acc1.setIfInBounds (2 * i + 1) (gfSqr bits mod (acc1.getD i 0))) := by
      intro k
      by_cases hk : k < acc1.size
      · rw [getD_of_lt _ k (by rw [Array.size_setIfInBounds]; exact hk), Array.getElem_setIfInBounds (hj := hk)]
        split
        · exact gfSqr_masked bits mod _ h
        · have h1 := hacc1 k
          rw [getD_of_lt acc1 k hk] at h1
          exact h1
      · rw [getD_of_ge _ k (by rw [Array.size_setIfInBounds]; exact hk), fromUint64_zero]
    exact reconstructAllSyndromesLoop_masked bits mod h os hos rem (i + 1) _ hacc2

theorem reconstructAllSyndromes_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod)
    (os : Array UInt64) (hos : PolyMasked bits os) :
    PolyMasked bits (reconstructAllSyndromes bits mod os) := by
  unfold reconstructAllSyndromes
  apply reconstructAllSyndromesLoop_masked bits mod h os hos
  intro k
  by_cases hk : k < os.size * 2 <;> simp [Array.getD, hk, fromUint64_zero]

theorem decode_sound (s : Sketch) (maxCount : Nat) (roots : List UInt64)
    (hf : IsField s.bits s.mod) (hs : PolyMasked s.bits s.syndromes)
    (hdec : decode s maxCount = some roots) :
    roots.length ≤ maxCount ∧
    (∀ r ∈ roots, fromUint64 s.bits r = r ∧ r ≠ 0) ∧
    (let syn := reconstructAllSyndromes s.bits s.mod s.syndromes
     let poly := (polyOfRoots s.bits s.mod roots).reverse
     ∀ j, roots.length ≤ j → j < syn.size →
       discrepancyLoop s.bits s.mod syn poly j roots.length (syn.getD j 0) = 0) := by
  unfold decode at hdec
  dsimp only at hdec
  let syn := reconstructAllSyndromes s.bits s.mod s.syndromes
  have hsynm : PolyMasked s.bits syn := reconstructAllSyndromes_masked s.bits s.mod hf.1 s.syndromes hs
  cases hbm : berlekampMassey s.bits s.mod syn maxCount with
  | none => simp [syn, hbm] at hdec
  | some poly =>
    simp only [syn, hbm] at hdec
    obtain ⟨hpm, hge1, hlemax, hc0, hlast, hlfsr⟩ := berlekampMassey_spec s.bits s.mod hf syn hsynm maxCount poly hbm
    have hsz0f : (poly.size == 0) = false := beq_false_of_ne (by omega)
    simp only [hsz0f, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hsz1 : poly.size = 1
    · simp only [hsz1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec
      subst hdec
      have hp1 : poly = #[1] := by
        apply Array.ext
        · simp [hsz1]
        · intro i hi1 hi2
          have hi0 : i = 0 := by omega
          subst hi0
          rw [← getD_of_lt poly 0 (by omega), hc0]
          rfl
      refine ⟨Nat.zero_le _, fun _ h => by simp at h, ?_⟩
      dsimp only
      intro j _ hj
      have hl := hlfsr j (by omega) hj
      rw [hsz1, hp1] at hl
      simpa [polyOfRoots] using hl
    · have hsz1f : (poly.size == 1) = false := beq_false_of_ne hsz1
      have hnotgt : ¬(poly.size > 1 + maxCount) := by omega
      simp only [hsz1f, hnotgt, Bool.false_eq_true, ↓reduceIte] at hdec
      cases hfr : findRoots s.bits s.mod poly.reverse 1 with
      | none => simp [hfr] at hdec
      | some rs =>
        simp only [hfr] at hdec
        split at hdec
        · cases hdec
        · cases hdec
          obtain ⟨hrev_monic, hrev_mask, hrev0⟩ := berlekampMassey_reverse_monic s.bits s.mod hf syn hsynm maxCount poly hbm
          obtain ⟨hrm, hfac, hlen⟩ := findRoots_factorization s.bits s.mod hf poly.reverse 1 roots
            hrev_monic hrev_mask (fromUint64_one s.bits hf.1.1) hfr
          have hlen_eq : roots.length = poly.size - 1 := by simp at hlen; omega
          have hpoly_eq : (polyOfRoots s.bits s.mod roots).reverse = poly := by
            rw [← hfac, Array.reverse_reverse]
          refine ⟨by omega, ?_, ?_⟩
          · intro r hr
            refine ⟨hrm r hr, ?_⟩
            intro hr0
            subst hr0
            have hev0 := (findRoots_sound s.bits s.mod hf poly.reverse 1 roots
              hrev_monic hrev_mask (fromUint64_one s.bits hf.1.1) hfr).1 0 hr |>.1
            have hconst : polyEval s.bits s.mod poly.reverse 0 = poly.reverse.getD 0 0 := by
              rw [polyEval_eq_sum s.bits s.mod hf.1 poly.reverse hrev_mask 0, polyEvalSum_eq_xorSum]
              rw [xorSum_single _ 0 poly.reverse.size (by simp; omega)]
              · simp only [gfPow, fromUint64_one s.bits hf.1.1, gfMul_one_right s.bits s.mod _ hf.1]
                exact hrev_mask 0
              · intro i _ hne
                cases i with
                | zero => exact absurd rfl hne
                | succ m => simp [gfPow_succ, gfMul_zero_right]
            rw [hconst] at hev0
            exact hrev0 hev0
          · dsimp only
            intro j hj1 hj2
            rw [hpoly_eq, hlen_eq]
            exact hlfsr j (by omega) hj2

private theorem berlekampMasseyLoop_pair_tail (bits : Nat) (mod x y : UInt64)
    (hf : IsField bits mod) (hx : fromUint64 bits x = x) (hy : fromUint64 bits y = y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (syn : Array UInt64) (maxDeg : Nat)
    (hsyn : ∀ j, j < syn.size → syn.getD j 0 = gfPow bits mod x (j + 1) ^^^ gfPow bits mod y (j + 1)) :
    let e1 := x ^^^ y
    let e2 := gfMul bits mod x y
    ∀ rem n prev b,
      2 ≤ n → rem + n = syn.size →
      berlekampMasseyLoop bits mod syn maxDeg rem n #[1, e1, e2] prev b = some #[1, e1, e2]
  | 0, _, _, _, _, _ => by
    simp only [berlekampMasseyLoop]
    have hsz : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).size = 3 := rfl
    have hget : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).getD 2 0 = gfMul bits mod x y := rfl
    have he2_ne : gfMul bits mod x y ≠ 0 := by
      intro h0
      rw [gfMul_eq_zero_iff bits mod x y hf hx hy] at h0
      rcases h0 with rfl | rfl
      · exact hx0 rfl
      · exact hy0 rfl
    have hne : (gfMul bits mod x y != 0) = true := by simp [he2_ne]
    simp [hsz, hget, hne]
  | rem + 1, n, prev, b, hn2, hsum => by
    simp only [berlekampMasseyLoop]
    have hsz : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).size = 3 := rfl
    have hg1 : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).getD 1 0 = x ^^^ y := rfl
    have hg2 : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).getD 2 0 = gfMul bits mod x y := rfl
    have hn_lt : n < syn.size := by omega
    have hn1_lt : n - 1 < syn.size := by omega
    have hn2_lt : n - 2 < syn.size := by omega
    have hdisc : discrepancyLoop bits mod syn #[1, x ^^^ y, gfMul bits mod x y] n 2 (syn.getD n 0) = 0 := by
      simp only [discrepancyLoop, hg1, hg2]
      rw [hsyn n hn_lt, hsyn (n - 1) hn1_lt, hsyn (n - 2) hn2_lt]
      have hnp1 : n - 1 + 1 = n := by omega
      have hnp2 : n - 2 + 1 = n - 1 := by omega
      rw [hnp1, hnp2]
      have hrec : ∀ z : UInt64, fromUint64 bits z = z →
          gfPow bits mod z (n + 1) ^^^ gfMul bits mod (gfPow bits mod z n) (x ^^^ y) ^^^
          gfMul bits mod (gfPow bits mod z (n - 1)) (gfMul bits mod x y) =
          gfMul bits mod (gfPow bits mod z (n - 1))
            (gfSqr bits mod z ^^^ gfMul bits mod z (x ^^^ y) ^^^ gfMul bits mod x y) := by
        intro z _
        have hpow_n : gfPow bits mod z n = gfMul bits mod (gfPow bits mod z (n - 1)) z := by
          rw [← gfPow_succ, show n - 1 + 1 = n by omega]
        have hpow_np : gfPow bits mod z (n + 1) = gfMul bits mod (gfPow bits mod z (n - 1)) (gfSqr bits mod z) := by
          rw [show n + 1 = (n - 1) + 2 by omega, gfPow_add bits mod z hf.1 (n - 1) 2, gfPow_two bits mod z hf.1]
        rw [hpow_np, hpow_n, gfMul_assoc bits mod (gfPow bits mod z (n - 1)) z (x ^^^ y) hf.1,
          ← gfMul_xor_right, ← gfMul_xor_right]
      have hzx : gfSqr bits mod x ^^^ gfMul bits mod x (x ^^^ y) ^^^ gfMul bits mod x y = 0 := by
        rw [gfMul_xor_right]
        unfold gfSqr
        rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor, UInt64.xor_self]
      have hzy : gfSqr bits mod y ^^^ gfMul bits mod y (x ^^^ y) ^^^ gfMul bits mod x y = 0 := by
        rw [gfMul_xor_right, gfMul_comm bits mod y x hf.1]
        unfold gfSqr
        rw [UInt64.xor_comm (gfMul bits mod x y) (gfMul bits mod y y), ← UInt64.xor_assoc,
          UInt64.xor_self, UInt64.zero_xor, UInt64.xor_self]
      rw [gfMul_xor_left bits mod _ _ (gfMul bits mod x y) hf.1,
        gfMul_xor_left bits mod _ _ (x ^^^ y) hf.1]
      have hrearr : ∀ a1 b1 a2 b2 a3 b3 : UInt64,
          ((a1 ^^^ b1) ^^^ (a2 ^^^ b2)) ^^^ (a3 ^^^ b3) =
          (a1 ^^^ a3 ^^^ a2) ^^^ (b1 ^^^ b3 ^^^ b2) := by
        intro a1 b1 a2 b2 a3 b3
        have swap4 : ∀ p q r s : UInt64, (p ^^^ q) ^^^ (r ^^^ s) = (p ^^^ r) ^^^ (q ^^^ s) := by
          intro p q r s
          calc (p ^^^ q) ^^^ (r ^^^ s)
              = p ^^^ (q ^^^ (r ^^^ s)) := UInt64.xor_assoc _ _ _
            _ = p ^^^ ((q ^^^ r) ^^^ s) := by rw [UInt64.xor_assoc]
            _ = p ^^^ ((r ^^^ q) ^^^ s) := by rw [UInt64.xor_comm q r]
            _ = p ^^^ (r ^^^ (q ^^^ s)) := by rw [UInt64.xor_assoc]
            _ = (p ^^^ r) ^^^ (q ^^^ s) := by rw [← UInt64.xor_assoc]
        rw [swap4 a1 b1 a2 b2, swap4 (a1 ^^^ a2) (b1 ^^^ b2) a3 b3]
        congr 1
        · rw [UInt64.xor_assoc, UInt64.xor_comm a2 a3, ← UInt64.xor_assoc]
        · rw [UInt64.xor_assoc, UInt64.xor_comm b2 b3, ← UInt64.xor_assoc]
      rw [hrearr, hrec x hx, hrec y hy, hzx, hzy, gfMul_zero_right, gfMul_zero_right, UInt64.xor_self]
    simp only [hsz, show 3 - 1 = 2 by rfl, hdisc, beq_self_eq_true, ↓reduceIte]
    exact berlekampMasseyLoop_pair_tail bits mod x y hf hx hy hx0 hy0 hxy syn maxDeg hsyn rem (n + 1) prev b
      (by omega) (by omega)

private theorem berlekampMassey_pair (bits : Nat) (mod x y : UInt64)
    (hf : IsField bits mod) (hx : fromUint64 bits x = x) (hy : fromUint64 bits y = y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (syn : Array UInt64) (maxDeg : Nat) (hsz : 4 ≤ syn.size) (hmax : 2 ≤ maxDeg)
    (hsyn : ∀ j, j < syn.size → syn.getD j 0 = gfPow bits mod x (j + 1) ^^^ gfPow bits mod y (j + 1)) :
    berlekampMassey bits mod syn maxDeg = some #[1, x ^^^ y, gfMul bits mod x y] := by
  unfold berlekampMassey
  have hsyn_sz : syn.size = (syn.size - 3) + 3 := by omega
  rw [hsyn_sz]
  let e1 := x ^^^ y
  let e2 := gfMul bits mod x y
  have he1m : fromUint64 bits e1 = e1 := by rw [fromUint64_xor, hx, hy]
  have he2m : fromUint64 bits e2 = e2 := gfMul_masked bits mod x y hf.1
  have he1_ne : e1 ≠ 0 := by
    intro h0
    change x ^^^ y = 0 at h0
    apply hxy
    calc x = (x ^^^ y) ^^^ y := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      _ = 0 ^^^ y := by rw [h0]
      _ = y := UInt64.zero_xor
  have he2_ne : e2 ≠ 0 := by
    intro h0
    rw [gfMul_eq_zero_iff bits mod x y hf hx hy] at h0
    rcases h0 with rfl | rfl
    · exact hx0 rfl
    · exact hy0 rfl
  have hs0 : syn.getD 0 0 = e1 := by
    rw [hsyn 0 (by omega), gfPow_one bits mod x hf.1, gfPow_one bits mod y hf.1, hx, hy]
  have hs1 : syn.getD 1 0 = gfSqr bits mod e1 := by
    rw [hsyn 1 (by omega), gfPow_two bits mod x hf.1, gfPow_two bits mod y hf.1,
      gfSqr_xor bits mod x y hf.1]
  have hs2 : syn.getD 2 0 = gfMul bits mod e1 (gfSqr bits mod e1 ^^^ e2) := by
    rw [hsyn 2 (by omega)]
    have hpow3 : ∀ z : UInt64, fromUint64 bits z = z → gfPow bits mod z 3 = gfMul bits mod (gfSqr bits mod z) z := by
      intro z _
      rw [show (3 : Nat) = 2 + 1 by rfl, gfPow_succ, gfPow_two bits mod z hf.1]
    rw [hpow3 x hx, hpow3 y hy, gfSqr_xor bits mod x y hf.1, gfMul_xor_right, gfMul_xor_right,
      gfMul_xor_left bits mod _ _ (gfSqr bits mod x) hf.1, gfMul_xor_left bits mod _ _ (gfSqr bits mod y) hf.1,
      gfMul_xor_left bits mod _ _ e2 hf.1]
    have hxc : gfMul bits mod x (gfSqr bits mod x) = gfMul bits mod (gfSqr bits mod x) x := gfMul_comm bits mod _ _ hf.1
    have hyc : gfMul bits mod y (gfSqr bits mod y) = gfMul bits mod (gfSqr bits mod y) y := gfMul_comm bits mod _ _ hf.1
    have hxy2 : gfMul bits mod x (gfSqr bits mod y) = gfMul bits mod y e2 := by
      unfold e2 gfSqr
      rw [← gfMul_assoc bits mod x y y hf.1, gfMul_comm bits mod (gfMul bits mod x y) y hf.1]
    have hyx2 : gfMul bits mod y (gfSqr bits mod x) = gfMul bits mod x e2 := by
      unfold e2 gfSqr
      rw [gfMul_comm bits mod y _ hf.1, ← gfMul_assoc bits mod x x y hf.1]
    rw [hxc, hyc, hxy2, hyx2]
    have hcancel : ∀ a b c d : UInt64, ((a ^^^ c) ^^^ (d ^^^ b)) ^^^ (c ^^^ d) = a ^^^ b := by
      intro a b c d
      calc ((a ^^^ c) ^^^ (d ^^^ b)) ^^^ (c ^^^ d)
          = (a ^^^ (c ^^^ (d ^^^ b))) ^^^ (c ^^^ d) := by rw [UInt64.xor_assoc a c (d ^^^ b)]
        _ = a ^^^ ((c ^^^ (d ^^^ b)) ^^^ (c ^^^ d)) := UInt64.xor_assoc _ _ _
        _ = a ^^^ ((c ^^^ (b ^^^ d)) ^^^ (c ^^^ d)) := by rw [UInt64.xor_comm d b]
        _ = a ^^^ (((c ^^^ b) ^^^ d) ^^^ (d ^^^ c)) := by rw [← UInt64.xor_assoc c b d, UInt64.xor_comm c d]
        _ = a ^^^ ((c ^^^ b) ^^^ (d ^^^ (d ^^^ c))) := by rw [UInt64.xor_assoc (c ^^^ b) d]
        _ = a ^^^ ((c ^^^ b) ^^^ c) := by rw [← UInt64.xor_assoc d d c, UInt64.xor_self, UInt64.zero_xor]
        _ = a ^^^ ((b ^^^ c) ^^^ c) := by rw [UInt64.xor_comm c b]
        _ = a ^^^ b := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
    exact (hcancel _ _ _ _).symm
  have he1_bf : (e1 == 0) = false := by simp [he1_ne]
  have hinv1 : gfInv bits mod 1 = 1 := gfInv_one bits mod hf.1 hf.2.1
  have hmul_e1_1 : gfMul bits mod e1 1 = e1 := by rw [gfMul_one_right bits mod e1 hf.1, he1m]
  have hnotgt1 : ¬(1 + 1 - 1 > maxDeg) := by omega
  have hupd1 : bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0)
      #[1] 1 e1 = #[1, e1] := by
    apply Array.ext
    · simp [bmUpdatePoly]
    · intro i h1 _
      simp only [bmUpdatePoly, Array.getElem_ofFn]
      have hi : i = 0 ∨ i = 1 := by simp [bmUpdatePoly] at h1; omega
      rcases hi with rfl | rfl
      · simp [Array.getD]
      · simp only [Nat.le_refl, decide_true, Nat.sub_self, Array.size_singleton, Nat.zero_lt_one,
          Bool.and_self, ↓reduceIte, Array.getD, show ¬(1 < 1) by omega, ↓reduceDIte, UInt64.zero_xor]
        exact hmul_e1_1
  have hstep0 : berlekampMasseyLoop bits mod syn maxDeg ((syn.size - 3) + 3) 0 #[1] #[1] 1 =
      berlekampMasseyLoop bits mod syn maxDeg ((syn.size - 3) + 2) 1 #[1, e1] #[1] e1 := by
    rw [show (syn.size - 3) + 3 = ((syn.size - 3) + 2) + 1 by omega]
    conv => lhs; unfold berlekampMasseyLoop
    have hx1 : 0 + 1 - 0 - 0 = 1 := rfl
    simp only [hs0, Array.size_singleton, Nat.sub_self, discrepancyLoop, he1_bf, Bool.false_eq_true,
      ↓reduceIte, hinv1, hmul_e1_1, hx1, show (2 * 0 ≤ 0) = true by decide, decide_true,
      Bool.true_and, hnotgt1, decide_false]
    change berlekampMasseyLoop bits mod syn maxDeg ((syn.size - 3) + 2) 1
      (bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0) #[1] 1 e1) #[1] e1 = _
    rw [hupd1]
  have hsz2 : (#[(1 : UInt64), e1]).size = 2 := rfl
  have hg21 : (#[(1 : UInt64), e1]).getD 1 0 = e1 := rfl
  have hdisc1 : discrepancyLoop bits mod syn #[1, e1] 1 1 (syn.getD 1 0) = 0 := by
    simp only [discrepancyLoop, hs1, hs0, hg21, show (1 - 1) = 0 by rfl]
    unfold gfSqr
    exact UInt64.xor_self
  have hstep1 : berlekampMasseyLoop bits mod syn maxDeg ((syn.size - 3) + 2) 1 #[1, e1] #[1] e1 =
      berlekampMasseyLoop bits mod syn maxDeg ((syn.size - 3) + 1) 2 #[1, e1] #[1] e1 := by
    rw [show (syn.size - 3) + 2 = ((syn.size - 3) + 1) + 1 by omega]
    conv => lhs; unfold berlekampMasseyLoop
    simp only [hsz2, show (2 - 1) = 1 by rfl, hdisc1, beq_self_eq_true, ↓reduceIte]
  have hdisc2 : discrepancyLoop bits mod syn #[1, e1] 2 1 (syn.getD 2 0) = gfMul bits mod e1 e2 := by
    simp only [discrepancyLoop, hs2, hs1, hg21, show (2 - 1) = 1 by rfl]
    rw [gfMul_xor_right, gfMul_comm bits mod (gfSqr bits mod e1) e1 hf.1,
      UInt64.xor_comm (gfMul bits mod e1 (gfSqr bits mod e1)), UInt64.xor_assoc,
      UInt64.xor_self, UInt64.xor_zero]
  have hd2_ne : gfMul bits mod e1 e2 ≠ 0 := by
    intro h0
    rw [gfMul_eq_zero_iff bits mod e1 e2 hf he1m he2m] at h0
    rcases h0 with h | h
    · exact he1_ne h
    · exact he2_ne h
  have hd2_bf : (gfMul bits mod e1 e2 == 0) = false := by simp [hd2_ne]
  have hfac2 : gfMul bits mod (gfMul bits mod e1 e2) (gfInv bits mod e1) = e2 := by
    rw [gfMul_comm bits mod e1 e2 hf.1, gfMul_assoc bits mod e2 e1 _ hf.1,
      gfMul_inv_right bits mod e1 hf he1m he1_ne, gfMul_one_right bits mod e2 hf.1, he2m]
  have hnotgt2 : ¬(1 + 2 - 1 > maxDeg) := by omega
  have hupd2 : bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (1 + 2)) => (#[(1 : UInt64), e1]).getD i.val 0)
      #[1] 2 e2 = #[1, e1, e2] := by
    apply Array.ext
    · simp [bmUpdatePoly]
    · intro i h1 _
      simp only [bmUpdatePoly, Array.getElem_ofFn]
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp [bmUpdatePoly] at h1; omega
      rcases hi with rfl | rfl | rfl
      · simp [Array.getD]
      · simp [Array.getD]
      · simp only [Nat.le_refl, decide_true, Nat.sub_self, Array.size_singleton, Nat.zero_lt_one,
          Bool.and_self, ↓reduceIte]
        have hg20 : (#[(1 : UInt64), e1]).getD 2 0 = 0 := rfl
        have hg10 : (#[(1 : UInt64)]).getD 0 0 = 1 := rfl
        rw [hg20, hg10, UInt64.zero_xor, gfMul_one_right bits mod e2 hf.1, he2m]
        rfl
  have hstep2 : berlekampMasseyLoop bits mod syn maxDeg ((syn.size - 3) + 1) 2 #[1, e1] #[1] e1 =
      berlekampMasseyLoop bits mod syn maxDeg (syn.size - 3) 3 #[1, e1, e2] #[1, e1] (gfMul bits mod e1 e2) := by
    conv => lhs; unfold berlekampMasseyLoop
    have hx2 : 2 + 1 - 1 - 0 = 2 := rfl
    simp only [hsz2, Array.size_singleton, Nat.sub_self, show (2 - 1) = 1 by rfl,
      hdisc2, hd2_bf, Bool.false_eq_true, ↓reduceIte, hx2,
      show (2 * 1 ≤ 2) = true by decide, decide_true, Bool.true_and, hnotgt2, decide_false, hfac2]
    change berlekampMasseyLoop bits mod syn maxDeg (syn.size - 3) 3
      (bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (1 + 2)) => (#[(1 : UInt64), e1]).getD i.val 0) #[1] 2 e2)
      #[1, e1] (gfMul bits mod e1 e2) = _
    rw [hupd2]
  rw [hstep0, hstep1, hstep2]
  exact berlekampMasseyLoop_pair_tail bits mod x y hf hx hy hx0 hy0 hxy syn maxDeg hsyn
    (syn.size - 3) 3 #[1, e1] (gfMul bits mod e1 e2) (by omega) (by omega)

theorem decode_two_elements_exact (bits : Nat) (mod x y : UInt64) (cap maxCount : Nat)
    (roots : List UInt64) (hf : IsField bits mod) (hcap : 2 ≤ cap) (hmax : 2 ≤ maxCount)
    (hx : fromUint64 bits x = x) (hy : fromUint64 bits y = y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (hdec : decode (fromElements bits mod cap [x, y]) maxCount = some roots) :
    (roots = [x, y] ∨ roots = [y, x]) ∧
    fromElements bits mod cap roots = fromElements bits mod cap [x, y] := by
  have hmerge : fromElements bits mod cap [x, y] =
      { bits, mod, syndromes := xorArrays (addUint64 (emptySketch bits mod cap) x).syndromes
                                          (addUint64 (emptySketch bits mod cap) y).syndromes } := by
    have hm := merge_fromElements_hom bits mod cap [x] [y]
    simp only [List.singleton_append] at hm
    unfold merge at hm
    simp only [fromElements, emptySketch, List.foldl_cons, List.foldl_nil, addUint64,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
    exact hm.symm
  let syn := reconstructAllSyndromes bits mod (fromElements bits mod cap [x, y]).syndromes
  have hsyn_sz : syn.size = 2 * cap := by
    simp [syn, reconstructAllSyndromes_size, fromElements_size]
  have hsyn_get : ∀ j, j < syn.size → syn.getD j 0 = gfPow bits mod x (j + 1) ^^^ gfPow bits mod y (j + 1) := by
    intro j hj
    have hszx : (addUint64 (emptySketch bits mod cap) x).syndromes.size = cap := by
      simp [addUint64, emptySketch, addToOddSyndromes_size]
    have hszy : (addUint64 (emptySketch bits mod cap) y).syndromes.size = cap := by
      simp [addUint64, emptySketch, addToOddSyndromes_size]
    have hre : syn = xorArrays (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) x).syndromes)
                               (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) y).syndromes) := by
      unfold syn
      rw [hmerge]
      exact reconstructAllSyndromes_xor bits mod hf.1 _ _ (by omega)
    rw [hre, getD_xorArrays _ _ j (by simp [reconstructAllSyndromes_size, hszx, hszy])]
    have hrx : (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) x).syndromes).getD j 0 =
        gfPow bits mod x (j + 1) := by
      unfold reconstructAllSyndromes
      rw [hszx]
      exact reconstructAllSyndromes_singleton_getD bits mod x hf.1 cap cap 0
        (Array.replicate (cap * 2) 0) (by omega) (by simp [Nat.mul_comm])
        (fun k hk => by omega) j (by omega)
    have hry : (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) y).syndromes).getD j 0 =
        gfPow bits mod y (j + 1) := by
      unfold reconstructAllSyndromes
      rw [hszy]
      exact reconstructAllSyndromes_singleton_getD bits mod y hf.1 cap cap 0
        (Array.replicate (cap * 2) 0) (by omega) (by simp [Nat.mul_comm])
        (fun k hk => by omega) j (by omega)
    rw [hrx, hry]
  have hbm : berlekampMassey bits mod syn maxCount = some #[1, x ^^^ y, gfMul bits mod x y] :=
    berlekampMassey_pair bits mod x y hf hx hy hx0 hy0 hxy syn maxCount (by omega) hmax hsyn_get
  have hrev : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).reverse = #[gfMul bits mod x y, x ^^^ y, 1] := by
    apply Array.toList_inj.mp
    simp
  have hbits_eq : (fromElements bits mod cap [x, y]).bits = bits := (fromElements_bits_mod bits mod cap [x, y]).1
  have hmod_eq : (fromElements bits mod cap [x, y]).mod = mod := (fromElements_bits_mod bits mod cap [x, y]).2
  unfold decode at hdec
  rw [hbits_eq, hmod_eq] at hdec
  change (match berlekampMassey bits mod syn maxCount with
    | none => none
    | some poly =>
      if (poly.size == 0) = true then none
      else if (poly.size == 1) = true then some []
      else if poly.size > 1 + maxCount then none
      else match findRoots bits mod poly.reverse 1 with
        | none => none
        | some roots => if roots.isEmpty = true then none else some roots) = some roots at hdec
  rw [hbm] at hdec
  have hsz3 : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).size = 3 := rfl
  have hnotgt : ¬(3 > 1 + maxCount) := by omega
  simp only [hsz3, show ((3 : Nat) == 0) = false by decide, show ((3 : Nat) == 1) = false by decide,
    hnotgt, Bool.false_eq_true, ↓reduceIte, hrev] at hdec
  cases hfr : findRoots bits mod #[gfMul bits mod x y, x ^^^ y, 1] 1 with
  | none => simp [hfr] at hdec
  | some rs =>
    simp only [hfr] at hdec
    split at hdec
    · cases hdec
    · cases hdec
      have hpm3 : PolyMonic #[gfMul bits mod x y, x ^^^ y, 1] := ⟨by simp, rfl⟩
      have hpm3_mask : PolyMasked bits #[gfMul bits mod x y, x ^^^ y, 1] := by
        intro i
        cases i with
        | zero =>
          have hg0 : (#[gfMul bits mod x y, x ^^^ y, (1 : UInt64)]).getD 0 0 = gfMul bits mod x y := rfl
          rw [hg0]
          exact gfMul_masked bits mod x y hf.1
        | succ j =>
          cases j with
          | zero =>
            have hg1 : (#[gfMul bits mod x y, x ^^^ y, (1 : UInt64)]).getD 1 0 = x ^^^ y := rfl
            rw [hg1, fromUint64_xor, hx, hy]
          | succ k =>
            cases k with
            | zero =>
              have hg2 : (#[gfMul bits mod x y, x ^^^ y, (1 : UInt64)]).getD 2 0 = 1 := rfl
              rw [hg2, fromUint64_one bits hf.1.1]
            | succ m =>
              rw [getD_of_ge _ (m + 3) (by simp), fromUint64_zero]
      obtain ⟨hrm, hfac, hlen⟩ := findRoots_factorization bits mod hf _ 1 roots hpm3 hpm3_mask
        (fromUint64_one bits hf.1.1) hfr
      have hlen2 : roots.length = 2 := by simp at hlen; omega
      have hxy_eval : polyEval bits mod #[gfMul bits mod x y, x ^^^ y, 1] x = 0 ∧
          polyEval bits mod #[gfMul bits mod x y, x ^^^ y, 1] y = 0 := by
        rw [← polyMul_two_linear bits mod hf.1 x y hx hy]
        have hlinx : PolyMasked bits #[x, 1] := by
          intro i
          cases i with
          | zero => simpa [Array.getD] using hx
          | succ j =>
            cases j with
            | zero => simpa [Array.getD] using fromUint64_one bits hf.1.1
            | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero]
        have hliny : PolyMasked bits #[y, 1] := by
          intro i
          cases i with
          | zero => simpa [Array.getD] using hy
          | succ j =>
            cases j with
            | zero => simpa [Array.getD] using fromUint64_one bits hf.1.1
            | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero]
        constructor
        · rw [polyEval_polyMul bits mod hf.1 _ _ hlinx hliny x,
            polyEval_linear_root bits mod x hf.1 hx, gfMul_zero_left]
        · rw [polyEval_polyMul bits mod hf.1 _ _ hlinx hliny y,
            polyEval_linear_root bits mod y hf.1 hy, gfMul_zero_right]
      have hx_in : x ∈ roots :=
        (findRoots_root_iff bits mod hf _ 1 roots hpm3 hpm3_mask (fromUint64_one bits hf.1.1) hfr x hx).mp hxy_eval.1
      have hy_in : y ∈ roots :=
        (findRoots_root_iff bits mod hf _ 1 roots hpm3 hpm3_mask (fromUint64_one bits hf.1.1) hfr y hy).mp hxy_eval.2
      have hpair : roots = [x, y] ∨ roots = [y, x] := by
        match roots, hlen2, hx_in, hy_in with
        | [a, b], _, ha, hb =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hxy
      refine ⟨hpair, ?_⟩
      rcases hpair with rfl | rfl
      · rfl
      · have hcomm := fromElements_comm_list bits mod cap [y] [x]
        simpa using hcomm

private theorem gfPow_masked (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    ∀ n, fromUint64 bits (gfPow bits mod x n) = gfPow bits mod x n
  | 0 => by simp [gfPow, fromUint64_idem]
  | n + 1 => by
    simp only [gfPow]
    unfold fromUint64
    exact gfMul_masked bits mod _ _ h

private theorem gfPow_one_base (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ n, gfPow bits mod 1 n = 1
  | 0 => fromUint64_one bits h.1
  | n + 1 => by
    rw [gfPow_succ, gfPow_one_base bits mod h n, gfMul_one_left bits mod 1 h, fromUint64_one bits h.1]

private theorem gfPow_mul_exp (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    ∀ a b, gfPow bits mod (gfPow bits mod x a) b = gfPow bits mod x (a * b)
  | a, 0 => by simp [gfPow]
  | a, b + 1 => by
    rw [gfPow_succ, gfPow_mul_exp bits mod x h a b, ← gfPow_add bits mod x h, Nat.mul_succ]

private theorem gfInvLoop_eq_gfPow (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k sq acc, fromUint64 bits sq = sq → fromUint64 bits acc = acc →
      gfInvLoop bits mod k sq acc = gfMul bits mod acc (gfPow bits mod sq (2 ^ (k + 1) - 2))
  | 0, sq, acc, _, hacc => by
    simp only [gfInvLoop, show 2 ^ (0 + 1) - 2 = 0 by decide, gfPow, fromUint64_one bits h.1,
      gfMul_one_right bits mod acc h, hacc]
  | k + 1, sq, acc, hsq, _ => by
    simp only [gfInvLoop]
    rw [gfInvLoop_eq_gfPow bits mod h k (gfSqr bits mod sq) (gfMul bits mod acc (gfSqr bits mod sq))
      (gfSqr_masked bits mod sq h) (gfMul_masked bits mod acc _ h)]
    have hsqr_pow : gfPow bits mod (gfSqr bits mod sq) (2 ^ (k + 1) - 2) =
        gfPow bits mod sq (2 * (2 ^ (k + 1) - 2)) := by
      rw [← gfPow_two bits mod sq h, gfPow_mul_exp bits mod sq h]
    rw [hsqr_pow, gfMul_assoc bits mod acc (gfSqr bits mod sq) _ h,
      ← gfPow_two bits mod sq h, ← gfPow_add bits mod sq h]
    congr 1
    have hp : 2 ≤ 2 ^ (k + 1) := by
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos k
      omega
    have hp2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    congr 1
    change 2 + 2 * (2 ^ (k + 1) - 2) = 2 ^ (k + 2) - 2
    rw [hp2, Nat.mul_sub]
    omega

theorem gfInv_eq_gfPow (bits : Nat) (mod a : UInt64) (h : ValidField bits mod) (hb : 2 ≤ bits)
    (ha : fromUint64 bits a = a) (hne : a ≠ 0) :
    gfInv bits mod a = gfPow bits mod a (2 ^ bits - 2) := by
  unfold gfInv
  have hmask : a &&& fieldMask bits = a := ha
  have hcond : (a == 0 || decide (bits < 2)) = false := by
    simp [hne, show ¬(bits < 2) by omega]
  simp only [hmask, hcond, Bool.false_eq_true, ↓reduceIte]
  rw [gfInvLoop_eq_gfPow bits mod h (bits - 2) (gfSqr bits mod a) (gfSqr bits mod a)
    (gfSqr_masked bits mod a h) (gfSqr_masked bits mod a h)]
  have hsqr_pow : gfPow bits mod (gfSqr bits mod a) (2 ^ (bits - 2 + 1) - 2) =
      gfPow bits mod a (2 * (2 ^ (bits - 1) - 2)) := by
    rw [show bits - 2 + 1 = bits - 1 by omega, ← gfPow_two bits mod a h, gfPow_mul_exp bits mod a h]
  rw [hsqr_pow, ← gfPow_two bits mod a h, ← gfPow_add bits mod a h]
  congr 1
  have hp : 2 ≤ 2 ^ (bits - 1) := by
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ bits - 1 by omega)
    rw [Nat.pow_one] at h1
    exact h1
  have hp2 : 2 ^ bits = 2 * 2 ^ (bits - 1) := by
    conv => lhs; rw [show bits = (bits - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  omega

def gfSqrIter (bits : Nat) (mod : UInt64) : Nat → UInt64 → UInt64
  | 0, a => fromUint64 bits a
  | k + 1, a => gfSqr bits mod (gfSqrIter bits mod k a)

theorem gfSqrIter_eq_gfPow (bits : Nat) (mod a : UInt64) (h : ValidField bits mod) :
    ∀ k, gfSqrIter bits mod k a = gfPow bits mod a (2 ^ k)
  | 0 => by simp [gfSqrIter, gfPow_one bits mod a h]
  | k + 1 => by
    simp only [gfSqrIter, gfSqrIter_eq_gfPow bits mod a h k, ← gfPow_mul2 bits mod a h]
    congr 1
    rw [Nat.pow_succ, Nat.mul_comm]

theorem gfSqrIter_bits (bits : Nat) (mod a : UInt64) (hf : IsField bits mod)
    (ha : fromUint64 bits a = a) :
    gfSqrIter bits mod bits a = a := by
  rw [gfSqrIter_eq_gfPow bits mod a hf.1 bits]
  by_cases ha0 : a = 0
  · subst ha0
    have hp : 0 < 2 ^ bits := Nat.two_pow_pos bits
    obtain ⟨m, hm⟩ : ∃ m, 2 ^ bits = m + 1 := ⟨2 ^ bits - 1, by omega⟩
    rw [hm, gfPow_succ, gfMul_zero_right]
  · have hp : 2 ≤ 2 ^ bits := by
      have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ bits by have := hf.2.1; omega)
      rw [Nat.pow_one] at h1
      exact h1
    have hsplit : 2 ^ bits = (2 ^ bits - 2) + 1 + 1 := by omega
    rw [hsplit, gfPow_succ, gfPow_succ, ← gfInv_eq_gfPow bits mod a hf.1 hf.2.1 ha ha0,
      gfMul_inv_left bits mod a hf ha ha0, gfMul_one_left bits mod a hf.1, ha]

private theorem fromUint64_toNat_lt (bits : Nat) (hb : bits < 64) (a : UInt64)
    (ha : fromUint64 bits a = a) : a.toNat < 2 ^ bits := by
  have hmask : fieldMask bits = UInt64.ofNat (2 ^ bits - 1) := by
    unfold fieldMask
    have hnot : ¬(bits ≥ 64) := by omega
    simp only [hnot, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    have hmod : bits % 64 = bits := Nat.mod_eq_of_lt hb
    have hlt64 : 2 ^ bits < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hb
    have hp1 : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
    have hpow : ((1 : UInt64) <<< bits.toUInt64).toNat = 2 ^ bits := by
      simp [UInt64.toNat_shiftLeft, hmod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
    have hle1 : (1 : UInt64) ≤ (1 : UInt64) <<< bits.toUInt64 :=
      UInt64.le_iff_toNat_le.mpr (by rw [hpow]; exact hp1)
    rw [UInt64.toNat_sub_of_le _ _ hle1, hpow]
    simp [Nat.mod_eq_of_lt (by omega : 2 ^ bits - 1 < 2 ^ 64)]
  have heq : a = a &&& UInt64.ofNat (2 ^ bits - 1) := by
    rw [← hmask]; exact ha.symm
  have htn : a.toNat = a.toNat &&& (2 ^ bits - 1) := by
    have hlt64 : 2 ^ bits - 1 < 2 ^ 64 := by
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) hb
      omega
    conv => lhs; rw [heq]
    simp [UInt64.toNat_and, Nat.mod_eq_of_lt hlt64]
  rw [htn, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos bits)

private def checkRange : Nat → Nat → (Nat → Bool) → Bool
  | 0, start, p => p start
  | d + 1, start, p => checkRange d start p && checkRange d (start + 2 ^ d) p

private theorem checkRange_sound :
    ∀ d start p, checkRange d start p = true →
      ∀ i, start ≤ i → i < start + 2 ^ d → p i = true
  | 0, start, p, h, i, hlo, hhi => by
    have : i = start := by omega
    subst this; exact h
  | d + 1, start, p, h, i, hlo, hhi => by
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases hlt : i < start + 2 ^ d
    · exact checkRange_sound d start p h.1 i hlo hlt
    · exact checkRange_sound d (start + 2 ^ d) p h.2 i (by omega)
        (by rw [Nat.pow_succ] at hhi; omega)

private theorem isField_of_checkRange (bits : Nat) (mod : UInt64)
    (hv : ValidField bits mod) (hb2 : 2 ≤ bits) (hb64 : bits < 64)
    (hchk : checkRange bits 0 (fun i =>
      i == 0 || gfMul bits mod (gfInv bits mod (UInt64.ofNat i)) (UInt64.ofNat i) == 1) = true) :
    IsField bits mod := by
  refine ⟨hv, hb2, ?_⟩
  intro a ha hne
  have hlt : a.toNat < 2 ^ bits := fromUint64_toNat_lt bits hb64 a ha
  have h := checkRange_sound bits 0 _ hchk a.toNat (Nat.zero_le _) (by simpa using hlt)
  have hnz : a.toNat ≠ 0 := by
    intro h0
    exact hne (UInt64.toNat_inj.mp (by simpa using h0))
  have hof : UInt64.ofNat a.toNat = a := UInt64.ofNat_toNat
  simp only [Bool.or_eq_true, beq_iff_eq, hnz, false_or, hof] at h
  exact h

theorem isField_2 : fieldMod 2 = some 3 ∧ IsField 2 3 :=
  ⟨rfl, isField_of_checkRange 2 3 (fieldMod_valid 2 3 rfl) (by omega) (by omega) (by decide)⟩

theorem isField_3 : fieldMod 3 = some 3 ∧ IsField 3 3 :=
  ⟨rfl, isField_of_checkRange 3 3 (fieldMod_valid 3 3 rfl) (by omega) (by omega) (by decide)⟩

theorem isField_4 : fieldMod 4 = some 3 ∧ IsField 4 3 :=
  ⟨rfl, isField_of_checkRange 4 3 (fieldMod_valid 4 3 rfl) (by omega) (by omega) (by decide)⟩

private def gf8LfsrNat (x : Nat) : Nat :=
  let s := (x * 2) % 256
  if x >= 128 then Nat.xor s 27 else s

private def gf8Mul3Nat (x : Nat) : Nat :=
  Nat.xor (gf8LfsrNat x) x

private def gf8ExpTbl2D : Array (Array Nat) := #[
    #[1, 3, 5, 15, 17, 51, 85, 255, 26, 46, 114, 150, 161, 248, 19, 53],
    #[95, 225, 56, 72, 216, 115, 149, 164, 247, 2, 6, 10, 30, 34, 102, 170],
    #[229, 52, 92, 228, 55, 89, 235, 38, 106, 190, 217, 112, 144, 171, 230, 49],
    #[83, 245, 4, 12, 20, 60, 68, 204, 79, 209, 104, 184, 211, 110, 178, 205],
    #[76, 212, 103, 169, 224, 59, 77, 215, 98, 166, 241, 8, 24, 40, 120, 136],
    #[131, 158, 185, 208, 107, 189, 220, 127, 129, 152, 179, 206, 73, 219, 118, 154],
    #[181, 196, 87, 249, 16, 48, 80, 240, 11, 29, 39, 105, 187, 214, 97, 163],
    #[254, 25, 43, 125, 135, 146, 173, 236, 47, 113, 147, 174, 233, 32, 96, 160],
    #[251, 22, 58, 78, 210, 109, 183, 194, 93, 231, 50, 86, 250, 21, 63, 65],
    #[195, 94, 226, 61, 71, 201, 64, 192, 91, 237, 44, 116, 156, 191, 218, 117],
    #[159, 186, 213, 100, 172, 239, 42, 126, 130, 157, 188, 223, 122, 142, 137, 128],
    #[155, 182, 193, 88, 232, 35, 101, 175, 234, 37, 111, 177, 200, 67, 197, 84],
    #[252, 31, 33, 99, 165, 244, 7, 9, 27, 45, 119, 153, 176, 203, 70, 202],
    #[69, 207, 74, 222, 121, 139, 134, 145, 168, 227, 62, 66, 198, 81, 243, 14],
    #[18, 54, 90, 238, 41, 123, 141, 140, 143, 138, 133, 148, 167, 242, 13, 23],
    #[57, 75, 221, 124, 132, 151, 162, 253, 28, 36, 108, 180, 199, 82, 246, 1]
  ]

private def gf8LogTbl2D : Array (Array Nat) := #[
    #[0, 0, 25, 1, 50, 2, 26, 198, 75, 199, 27, 104, 51, 238, 223, 3],
    #[100, 4, 224, 14, 52, 141, 129, 239, 76, 113, 8, 200, 248, 105, 28, 193],
    #[125, 194, 29, 181, 249, 185, 39, 106, 77, 228, 166, 114, 154, 201, 9, 120],
    #[101, 47, 138, 5, 33, 15, 225, 36, 18, 240, 130, 69, 53, 147, 218, 142],
    #[150, 143, 219, 189, 54, 208, 206, 148, 19, 92, 210, 241, 64, 70, 131, 56],
    #[102, 221, 253, 48, 191, 6, 139, 98, 179, 37, 226, 152, 34, 136, 145, 16],
    #[126, 110, 72, 195, 163, 182, 30, 66, 58, 107, 40, 84, 250, 133, 61, 186],
    #[43, 121, 10, 21, 155, 159, 94, 202, 78, 212, 172, 229, 243, 115, 167, 87],
    #[175, 88, 168, 80, 244, 234, 214, 116, 79, 174, 233, 213, 231, 230, 173, 232],
    #[44, 215, 117, 122, 235, 22, 11, 245, 89, 203, 95, 176, 156, 169, 81, 160],
    #[127, 12, 246, 111, 23, 196, 73, 236, 216, 67, 31, 45, 164, 118, 123, 183],
    #[204, 187, 62, 90, 251, 96, 177, 134, 59, 82, 161, 108, 170, 85, 41, 157],
    #[151, 178, 135, 144, 97, 190, 220, 252, 188, 149, 207, 205, 55, 63, 91, 209],
    #[83, 57, 132, 60, 65, 162, 109, 71, 20, 42, 158, 93, 86, 242, 211, 171],
    #[68, 17, 146, 217, 35, 32, 46, 137, 180, 124, 184, 38, 119, 153, 227, 165],
    #[103, 74, 237, 222, 197, 49, 254, 24, 13, 99, 140, 128, 192, 247, 112, 7]
  ]

private def gf8Get2D (t : Array (Array Nat)) (k : Nat) : Nat :=
  (t.getD (k / 16) #[]).getD (k % 16) 0

private theorem gf8_mul3_eq (x : Nat) (hx : x < 256) :
    gfMul 8 27 (UInt64.ofNat x) 3 = UInt64.ofNat (gf8Mul3Nat x) := by
  have hmask : fieldMask 8 = 255 := by decide
  have hx8 : UInt64.ofNat x &&& fieldMask 8 = UInt64.ofNat x := by
    rw [hmask]
    apply UInt64.toNat_inj.mp
    have hlt64 : x < 2 ^ 64 := by omega
    simp only [UInt64.toNat_and, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64,
      show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt hx]
  have h38 : (3 : UInt64) &&& fieldMask 8 = 3 := by decide
  have hmul : gfMul 8 27 (UInt64.ofNat x) 3 = lfsrStep 8 27 (UInt64.ofNat x) ^^^ UInt64.ofNat x := by
    unfold gfMul
    rw [hx8, h38]
    have hstep1 : gfMulLoop 8 27 8 (UInt64.ofNat x) 3 0 =
        gfMulLoop 8 27 7 (lfsrStep 8 27 (UInt64.ofNat x)) 1 (UInt64.ofNat x) := by
      conv => lhs; unfold gfMulLoop
      have h1 : ((3 : UInt64) &&& 1 != 0) = true := by decide
      have h2 : (3 : UInt64) >>> 1 = 1 := by decide
      simp only [h1, h2, ↓reduceIte, UInt64.zero_xor]
    have hstep2 : gfMulLoop 8 27 7 (lfsrStep 8 27 (UInt64.ofNat x)) 1 (UInt64.ofNat x) =
        gfMulLoop 8 27 6 (lfsrStep 8 27 (lfsrStep 8 27 (UInt64.ofNat x))) 0
          (UInt64.ofNat x ^^^ lfsrStep 8 27 (UInt64.ofNat x)) := by
      conv => lhs; unfold gfMulLoop
      have h1 : ((1 : UInt64) &&& 1 != 0) = true := by decide
      have h2 : (1 : UInt64) >>> 1 = 0 := by decide
      simp only [h1, h2, ↓reduceIte]
    have hloop0 : ∀ k a acc, gfMulLoop 8 27 k a 0 acc = acc := by
      intro k
      induction k with
      | zero => intro a acc; rfl
      | succ m ih =>
        intro a acc
        unfold gfMulLoop
        simp only [show ((0 : UInt64) &&& 1 != 0) = false by decide,
          Bool.false_eq_true, ↓reduceIte, show (0 : UInt64) >>> 1 = 0 by decide]
        exact ih _ _
    rw [hstep1, hstep2, hloop0, UInt64.xor_comm]
  rw [hmul]
  unfold lfsrStep gf8Mul3Nat gf8LfsrNat
  rw [hmask]
  have hlt64 : x < 2 ^ 64 := by omega
  have hsh : ((UInt64.ofNat x <<< 1) &&& 255).toNat = (x * 2) % 256 := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hlt64, show (1 : UInt64).toNat % 64 = 1 by decide,
      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega : x * 2 < 2 ^ 64),
      show (255 : UInt64).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have htop : ((UInt64.ofNat x >>> (8 - 1).toUInt64) &&& 1).toNat = if x ≥ 128 then 1 else 0 := by
    simp only [UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt hlt64, Nat.shiftRight_eq_div_pow, show (2 ^ 7 : Nat) = 128 by decide,
      show (1 : UInt64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    split <;> omega
  apply UInt64.toNat_inj.mp
  simp only [show ((8 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
  by_cases hx128 : x ≥ 128
  · have ht1 : ((UInt64.ofNat x >>> (8 - 1).toUInt64) &&& 1 != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h0
      have := congrArg UInt64.toNat h0
      rw [htop, ite_eq_left hx128] at this
      exact absurd this (by decide)
    simp only [ht1, hx128, ↓reduceIte, UInt64.toNat_xor, hsh, show (27 : UInt64).toNat = 27 by decide,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    have hlt256 : Nat.xor (Nat.xor ((x * 2) % 256) 27) x < 2 ^ 64 := by
      have h1 : (x * 2) % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
      have h2 : Nat.xor ((x * 2) % 256) 27 < 2 ^ 8 := Nat.xor_lt_two_pow h1 (by decide)
      have h3 : Nat.xor (Nat.xor ((x * 2) % 256) 27) x < 2 ^ 8 := Nat.xor_lt_two_pow h2 hx
      omega
    rw [Nat.mod_eq_of_lt hlt256]
    rfl
  · have ht0 : ((UInt64.ofNat x >>> (8 - 1).toUInt64) &&& 1 != 0) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UInt64.toNat_inj.mp
      rw [htop, ite_eq_right hx128]; rfl
    simp only [ht0, Bool.false_eq_true, hx128, ↓reduceIte, UInt64.toNat_xor, hsh,
      UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    have hlt256 : Nat.xor ((x * 2) % 256) x < 2 ^ 64 := by
      have h1 : (x * 2) % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
      have h2 : Nat.xor ((x * 2) % 256) x < 2 ^ 8 := Nat.xor_lt_two_pow h1 hx
      omega
    rw [Nat.mod_eq_of_lt hlt256]
    rfl

private theorem gf8_exp_step :
    checkRange 8 0 (fun k =>
      k >= 255 || (gf8Get2D gf8ExpTbl2D k < 256 && gf8Get2D gf8ExpTbl2D (k + 1) == gf8Mul3Nat (gf8Get2D gf8ExpTbl2D k))) = true := by
  decide

private theorem gf8_log_spec :
    checkRange 8 0 (fun a =>
      a == 0 || (gf8Get2D gf8LogTbl2D a < 255 && gf8Get2D gf8ExpTbl2D (gf8Get2D gf8LogTbl2D a) == a)) = true := by
  decide

private theorem gf8_exp_eq_gfPow :
    ∀ k, k ≤ 255 → UInt64.ofNat (gf8Get2D gf8ExpTbl2D k) = gfPow 8 27 3 k
  | 0, _ => by decide
  | k + 1, hk => by
    have hchk := checkRange_sound 8 0 _ gf8_exp_step k (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
      show ¬(k ≥ 255) by omega, false_or] at hchk
    rw [hchk.2, ← gf8_mul3_eq _ hchk.1, gf8_exp_eq_gfPow k (by omega), gfPow_succ]

theorem isField_8 : fieldMod 8 = some 27 ∧ IsField 8 27 := by
  refine ⟨rfl, fieldMod_valid 8 27 rfl, by omega, ?_⟩
  have hv : ValidField 8 27 := fieldMod_valid 8 27 rfl
  have hpow255 : gfPow 8 27 3 255 = 1 := by
    have h := gf8_exp_eq_gfPow 255 (Nat.le_refl 255)
    have h255 : gf8Get2D gf8ExpTbl2D 255 = 1 := by decide
    rw [h255] at h
    exact h.symm
  intro a ha hne
  have hlt : a.toNat < 256 := fromUint64_toNat_lt 8 (by omega) a ha
  have hnz : a.toNat ≠ 0 := fun h0 => hne (UInt64.toNat_inj.mp (by simpa using h0))
  have hlog := checkRange_sound 8 0 _ gf8_log_spec a.toNat (Nat.zero_le _) hlt
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, hnz, false_or] at hlog
  let k := gf8Get2D gf8LogTbl2D a.toNat
  have ha_pow : a = gfPow 8 27 3 k := by
    have h1 := gf8_exp_eq_gfPow k (by omega)
    rw [hlog.2, UInt64.ofNat_toNat] at h1
    exact h1
  rw [gfInv_eq_gfPow 8 27 a hv (by omega) ha hne, ← gfPow_succ, show 2 ^ 8 - 2 + 1 = 255 by decide,
    ha_pow, gfPow_mul_exp 8 27 3 hv, Nat.mul_comm, ← gfPow_mul_exp 8 27 3 hv,
    hpow255, gfPow_one_base 8 27 hv]

private theorem gfTraceLoop_xor (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k c1 c2 a1 a2,
      gfTraceLoop bits mod k (c1 ^^^ c2) (a1 ^^^ a2) =
      gfTraceLoop bits mod k c1 a1 ^^^ gfTraceLoop bits mod k c2 a2
  | 0, _, _, _, _ => rfl
  | k + 1, c1, c2, a1, a2 => by
    simp only [gfTraceLoop, gfSqr_xor bits mod c1 c2 h]
    have hre : (a1 ^^^ a2) ^^^ (gfSqr bits mod c1 ^^^ gfSqr bits mod c2) =
        (a1 ^^^ gfSqr bits mod c1) ^^^ (a2 ^^^ gfSqr bits mod c2) := by
      calc (a1 ^^^ a2) ^^^ (gfSqr bits mod c1 ^^^ gfSqr bits mod c2)
          = a1 ^^^ (a2 ^^^ (gfSqr bits mod c1 ^^^ gfSqr bits mod c2)) := UInt64.xor_assoc _ _ _
        _ = a1 ^^^ ((a2 ^^^ gfSqr bits mod c1) ^^^ gfSqr bits mod c2) := by rw [UInt64.xor_assoc]
        _ = a1 ^^^ ((gfSqr bits mod c1 ^^^ a2) ^^^ gfSqr bits mod c2) := by rw [UInt64.xor_comm a2]
        _ = a1 ^^^ (gfSqr bits mod c1 ^^^ (a2 ^^^ gfSqr bits mod c2)) := by rw [UInt64.xor_assoc]
        _ = (a1 ^^^ gfSqr bits mod c1) ^^^ (a2 ^^^ gfSqr bits mod c2) := (UInt64.xor_assoc _ _ _).symm
    rw [hre]
    exact gfTraceLoop_xor bits mod h k _ _ _ _

theorem gfTrace_xor (bits : Nat) (mod a b : UInt64) (h : ValidField bits mod) :
    gfTrace bits mod (a ^^^ b) = gfTrace bits mod a ^^^ gfTrace bits mod b := by
  unfold gfTrace
  have hb0 : (bits == 0) = false := by simp; have := h.1; omega
  have hmask : (a ^^^ b) &&& fieldMask bits = (a &&& fieldMask bits) ^^^ (b &&& fieldMask bits) :=
    fromUint64_xor bits a b
  simp only [hb0, Bool.false_eq_true, ↓reduceIte, hmask]
  exact gfTraceLoop_xor bits mod h (bits - 1) _ _ _ _

private theorem gfTraceLoop_masked (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k cur acc, fromUint64 bits acc = acc →
      fromUint64 bits (gfTraceLoop bits mod k cur acc) = gfTraceLoop bits mod k cur acc
  | 0, _, _, hacc => hacc
  | k + 1, cur, acc, hacc => by
    simp only [gfTraceLoop]
    apply gfTraceLoop_masked bits mod h k
    rw [fromUint64_xor, hacc]
    unfold fromUint64
    rw [gfSqr_masked bits mod cur h]

theorem gfTrace_masked (bits : Nat) (mod a : UInt64) (h : ValidField bits mod) :
    fromUint64 bits (gfTrace bits mod a) = gfTrace bits mod a := by
  unfold gfTrace
  have hb0 : (bits == 0) = false := by simp; have := h.1; omega
  simp only [hb0, Bool.false_eq_true, ↓reduceIte]
  exact gfTraceLoop_masked bits mod h (bits - 1) _ _ (fromUint64_idem bits a)

private theorem gfTraceLoop_acc_xor' (bits : Nat) (mod : UInt64) :
    ∀ k cur a1 a2, gfTraceLoop bits mod k cur (a1 ^^^ a2) = a1 ^^^ gfTraceLoop bits mod k cur a2
  | 0, _, _, _ => rfl
  | k + 1, cur, a1, a2 => by
    simp only [gfTraceLoop, UInt64.xor_assoc]
    exact gfTraceLoop_acc_xor' bits mod k _ _ _

private theorem gfTraceLoop_succ_right (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k cur acc,
      gfTraceLoop bits mod (k + 1) cur acc =
      gfTraceLoop bits mod k cur acc ^^^ gfSqrIter bits mod (k + 1) cur
  | 0, cur, acc => by
    simp only [gfTraceLoop, gfSqrIter]
    congr 1
    unfold gfSqr fromUint64 gfMul
    rw [UInt64.and_assoc, UInt64.and_self]
  | k + 1, cur, acc => by
    have hstep : gfTraceLoop bits mod (k + 2) cur acc =
        gfTraceLoop bits mod (k + 1) (gfSqr bits mod cur) (acc ^^^ gfSqr bits mod cur) := rfl
    rw [hstep, gfTraceLoop_succ_right bits mod h k (gfSqr bits mod cur) (acc ^^^ gfSqr bits mod cur)]
    have hiter : gfSqrIter bits mod (k + 1) (gfSqr bits mod cur) = gfSqrIter bits mod (k + 2) cur := by
      clear hstep
      induction k with
      | zero =>
        simp only [gfSqrIter]
        congr 1
        unfold fromUint64
        rw [gfSqr_masked bits mod cur h]
        unfold gfSqr gfMul
        rw [UInt64.and_assoc, UInt64.and_self]
      | succ m ih =>
        simp only [gfSqrIter] at ih ⊢
        rw [ih]
    rw [hiter]
    rfl

private theorem gfTraceLoop_sqr' (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k cur acc,
      gfSqr bits mod (gfTraceLoop bits mod k cur acc) =
      gfTraceLoop bits mod k (gfSqr bits mod cur) (gfSqr bits mod acc)
  | 0, _, _ => rfl
  | k + 1, cur, acc => by
    simp only [gfTraceLoop, gfTraceLoop_sqr' bits mod h k, gfSqr_xor bits mod _ _ h]

theorem gfTrace_sqr_eq (bits : Nat) (mod a : UInt64) (hf : IsField bits mod) :
    gfSqr bits mod (gfTrace bits mod a) = gfTrace bits mod a := by
  unfold gfTrace
  have hb0 : (bits == 0) = false := by simp; have := hf.1.1; omega
  simp only [hb0, Bool.false_eq_true, ↓reduceIte]
  let x := a &&& fieldMask bits
  have hxm : fromUint64 bits x = x := fromUint64_idem bits a
  change gfSqr bits mod (gfTraceLoop bits mod (bits - 1) x x) = gfTraceLoop bits mod (bits - 1) x x
  rw [gfTraceLoop_sqr' bits mod hf.1]
  have hbits : bits - 1 = (bits - 2) + 1 := by have := hf.2.1; omega
  have h1 : gfTraceLoop bits mod (bits - 1) x x =
      x ^^^ gfTraceLoop bits mod (bits - 2) (gfSqr bits mod x) (gfSqr bits mod x) := by
    conv => lhs; rw [hbits]
    simp only [gfTraceLoop]
    exact gfTraceLoop_acc_xor' bits mod (bits - 2) _ _ _
  have h2 : gfTraceLoop bits mod (bits - 1) (gfSqr bits mod x) (gfSqr bits mod x) =
      gfTraceLoop bits mod (bits - 2) (gfSqr bits mod x) (gfSqr bits mod x) ^^^
      gfSqrIter bits mod (bits - 1) (gfSqr bits mod x) := by
    rw [hbits]
    exact gfTraceLoop_succ_right bits mod hf.1 (bits - 2) (gfSqr bits mod x) (gfSqr bits mod x)
  have hiter : gfSqrIter bits mod (bits - 1) (gfSqr bits mod x) = gfSqrIter bits mod bits x := by
    rw [gfSqrIter_eq_gfPow bits mod _ hf.1, gfSqrIter_eq_gfPow bits mod _ hf.1,
      ← gfPow_two bits mod x hf.1, gfPow_mul_exp bits mod x hf.1]
    congr 1
    conv => rhs; rw [show bits = (bits - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2, hiter, gfSqrIter_bits bits mod x hf hxm, h1, UInt64.xor_comm]

theorem gfTrace_eq_zero_or_one (bits : Nat) (mod a : UInt64) (hf : IsField bits mod) :
    gfTrace bits mod a = 0 ∨ gfTrace bits mod a = 1 := by
  let t := gfTrace bits mod a
  have htm : fromUint64 bits t = t := gfTrace_masked bits mod a hf.1
  have hmul : gfMul bits mod t (t ^^^ 1) = 0 := by
    rw [gfMul_xor_right, gfMul_one_right bits mod t hf.1, htm]
    change gfSqr bits mod t ^^^ t = 0
    rw [gfTrace_sqr_eq bits mod a hf, UInt64.xor_self]
  have ht1m : fromUint64 bits (t ^^^ 1) = t ^^^ 1 := by
    rw [fromUint64_xor, htm, fromUint64_one bits hf.1.1]
  rw [gfMul_eq_zero_iff bits mod t (t ^^^ 1) hf htm ht1m] at hmul
  rcases hmul with h0 | h1
  · exact Or.inl h0
  · right
    calc t = (t ^^^ 1) ^^^ 1 := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      _ = 0 ^^^ 1 := by rw [h1]
      _ = 1 := UInt64.zero_xor

private def monoPoly (d : Nat) : Array UInt64 :=
  (Array.replicate d 0).push 1

private theorem monoPoly_size (d : Nat) : (monoPoly d).size = d + 1 := by
  simp [monoPoly]

private theorem monoPoly_getD (d i : Nat) :
    (monoPoly d).getD i 0 = if i = d then 1 else 0 := by
  by_cases hi : i < d + 1
  · rw [getD_of_lt _ i (by rw [monoPoly_size]; exact hi)]
    unfold monoPoly
    rw [Array.getElem_push]
    by_cases hid : i < d
    · have hne : i ≠ d := by omega
      simp [hid, hne]
    · have heq : i = d := by omega
      simp [heq]
  · rw [getD_of_ge _ i (by rw [monoPoly_size]; omega)]
    have hne : i ≠ d := by omega
    simp [hne]

private theorem monoPoly_masked (bits d : Nat) (h1 : 1 ≤ bits) :
    PolyMasked bits (monoPoly d) := by
  intro i
  rw [monoPoly_getD]
  split
  · exact fromUint64_one bits h1
  · exact fromUint64_zero bits

private theorem monoPoly_eval (bits : Nat) (mod : UInt64) (h : ValidField bits mod) (d : Nat) (x : UInt64) :
    polyEval bits mod (monoPoly d) x = gfPow bits mod x d := by
  rw [polyEval_eq_sum bits mod h (monoPoly d) (monoPoly_masked bits d h.1) x, polyEvalSum_eq_xorSum,
    monoPoly_size]
  rw [xorSum_single _ d (d + 1) (by omega)]
  · rw [monoPoly_getD, ite_eq_left rfl, gfMul_one_left bits mod _ h, gfPow_masked bits mod x h d]
  · intro i _ hne
    rw [monoPoly_getD, ite_eq_right hne, gfMul_zero_left]

private def tracePolyRec : Nat → Array UInt64
  | 0 => monoPoly 1
  | k + 1 => polyAdd (tracePolyRec k) (monoPoly (2 ^ (k + 1)))

private theorem tracePolyRec_spec (bits : Nat) (mod : UInt64) (h : ValidField bits mod) :
    ∀ k, PolyMasked bits (tracePolyRec k) ∧
      PolyMonic (tracePolyRec k) ∧
      (tracePolyRec k).size = 2 ^ k + 1 ∧
      ∀ x, fromUint64 bits x = x →
        polyEval bits mod (tracePolyRec k) x = gfTraceLoop bits mod k x x
  | 0 => by
    refine ⟨monoPoly_masked bits 1 h.1, ⟨by simp [tracePolyRec, monoPoly_size], ?_⟩,
      by simp [tracePolyRec, monoPoly_size], ?_⟩
    · simp only [tracePolyRec]
      have hlt : (monoPoly 1).size - 1 < (monoPoly 1).size := by rw [monoPoly_size]; omega
      have hidx : (monoPoly 1).size - 1 = 1 := by rw [monoPoly_size]
      rw [← getD_of_lt (monoPoly 1) _ hlt, hidx, monoPoly_getD]
      simp
    · intro x hx
      simp only [tracePolyRec, monoPoly_eval bits mod h 1 x, gfPow_one bits mod x h, hx, gfTraceLoop]
  | k + 1 => by
    obtain ⟨hm, hmon, hsz, hev⟩ := tracePolyRec_spec bits mod h k
    have hlt : 2 ^ k + 1 < 2 ^ (k + 1) + 1 := by
      rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    have hmax : max (tracePolyRec k).size (monoPoly (2 ^ (k + 1))).size = 2 ^ (k + 1) + 1 := by
      rw [hsz, monoPoly_size]; omega
    have htop : (tracePolyRec k).getD (2 ^ (k + 1)) 0 ^^^ (monoPoly (2 ^ (k + 1))).getD (2 ^ (k + 1)) 0 = 1 := by
      rw [getD_of_ge _ _ (by omega), monoPoly_getD, ite_eq_left rfl, UInt64.zero_xor]
    have hpoly_sz : (polyAdd (tracePolyRec k) (monoPoly (2 ^ (k + 1)))).size = 2 ^ (k + 1) + 1 := by
      let raw := Array.ofFn fun (i : Fin (max (tracePolyRec k).size (monoPoly (2 ^ (k + 1))).size)) =>
        (tracePolyRec k).getD i.val 0 ^^^ (monoPoly (2 ^ (k + 1))).getD i.val 0
      have hraw_sz : raw.size = 2 ^ (k + 1) + 1 := by simp [raw, hmax]
      have hraw : PolyTrimmed raw := by
        intro hpos
        have hlt' : raw.size - 1 < raw.size := Nat.sub_lt hpos Nat.zero_lt_one
        have hidx : raw.size - 1 = 2 ^ (k + 1) := by omega
        have hget : raw[raw.size - 1]'hlt' = raw.getD (2 ^ (k + 1)) 0 := by
          rw [getD_of_lt raw (2 ^ (k + 1)) (by omega)]
          congr 1
        rw [hget, getD_of_lt raw (2 ^ (k + 1)) (by omega)]
        simp only [raw, Array.getElem_ofFn, htop]
        decide
      unfold polyAdd
      change (polyTrim raw).size = 2 ^ (k + 1) + 1
      rw [polyTrim_of_trimmed raw hraw, hraw_sz]
    have htop_getD : (tracePolyRec (k + 1)).getD (2 ^ (k + 1)) 0 = 1 := by
      simp only [tracePolyRec]
      rw [polyAdd_getD _ _ (2 ^ (k + 1)), htop]
    have hm1 : PolyMasked bits (tracePolyRec (k + 1)) := by
      simp only [tracePolyRec]
      exact polyAdd_masked bits _ _ hm (monoPoly_masked bits _ h.1)
    refine ⟨hm1, ⟨by rw [tracePolyRec, hpoly_sz]; omega, ?_⟩, hpoly_sz, ?_⟩
    · have hlt' : (tracePolyRec (k + 1)).size - 1 < (tracePolyRec (k + 1)).size := by
        rw [tracePolyRec, hpoly_sz]; omega
      have hidx : (tracePolyRec (k + 1)).size - 1 = 2 ^ (k + 1) := by
        rw [tracePolyRec, hpoly_sz]; omega
      rw [← getD_of_lt (tracePolyRec (k + 1)) _ hlt', hidx]
      exact htop_getD
    · intro x hx
      simp only [tracePolyRec]
      rw [polyEval_polyAdd bits mod h _ _ hm (monoPoly_masked bits _ h.1) x,
        hev x hx, monoPoly_eval bits mod h (2 ^ (k + 1)) x,
        ← gfSqrIter_eq_gfPow bits mod x h (k + 1),
        gfTraceLoop_succ_right bits mod h k x x]

private theorem polyDivides_size_le (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (d p : Array UInt64) (hdm : PolyMasked bits d) (hdt : PolyTrimmed d)
    (hpt : PolyTrimmed p) (hpne : p.size > 0) (hdiv : PolyDivides bits mod d p) :
    d.size ≤ p.size := by
  rcases hdiv with ⟨q, hqm, hpeq⟩
  have hqt : PolyTrimmed (polyTrim q) := polyTrim_trimmed q
  have hqtm : PolyMasked bits (polyTrim q) := polyTrim_masked bits q hqm
  have hpeq' : p = polyMul bits mod d (polyTrim q) := by
    rw [polyTrim_of_trimmed p hpt] at hpeq
    rw [hpeq, polyMul_comm bits mod hf.1 q d, polyMul_trim_right bits mod hf.1]
  have hdpos : 0 < d.size := by
    by_cases hd0 : d.size = 0
    · have hle := polyMul_size_le bits mod d (polyTrim q)
      have hemp : polyMul bits mod d (polyTrim q) = #[] := by
        unfold polyMul; simp [hd0]
      rw [hpeq', hemp] at hpne; simp at hpne
    · omega
  have hqpos : 0 < (polyTrim q).size := by
    by_cases hq0 : (polyTrim q).size = 0
    · have hemp : polyMul bits mod d (polyTrim q) = #[] := by
        unfold polyMul; simp [hq0]
      rw [hpeq', hemp] at hpne; simp at hpne
    · omega
  have hsz := polyMul_size_of_field bits mod hf d (polyTrim q) hdt hqt hdm hqtm hdpos hqpos
  rw [← hpeq'] at hsz
  omega

private theorem polyDivides_polyOfRoots_of_roots (bits : Nat) (mod : UInt64) (hf : IsField bits mod)
    (p : Array UInt64) (hpm : PolyMasked bits p) (hpt : PolyTrimmed p) :
    ∀ rs : List UInt64, rs.Nodup → (∀ r ∈ rs, fromUint64 bits r = r) →
      (∀ r ∈ rs, polyEval bits mod p r = 0) →
      PolyDivides bits mod (polyOfRoots bits mod rs) p
  | [], _, _, _ => by
    simp only [polyOfRoots]
    exact polyDivides_one bits mod hf.1 p hpm
  | x :: rs, hnd, hrm, hrev => by
    rw [List.nodup_cons] at hnd
    have hxm : fromUint64 bits x = x := hrm x (List.mem_cons_self ..)
    have hrsm : ∀ r ∈ rs, fromUint64 bits r = r := fun r hr => hrm r (List.mem_cons_of_mem x hr)
    have hdiv_rs := polyDivides_polyOfRoots_of_roots bits mod hf p hpm hpt rs hnd.2 hrsm
      (fun r hr => hrev r (List.mem_cons_of_mem x hr))
    rcases hdiv_rs with ⟨q, hqm, hpeq⟩
    have hpr_m := (polyOfRoots_monic_size bits mod hf.1 rs).2.1
    have hqt : PolyTrimmed (polyTrim q) := polyTrim_trimmed q
    have hqtm : PolyMasked bits (polyTrim q) := polyTrim_masked bits q hqm
    have hpeq' : p = polyMul bits mod (polyOfRoots bits mod rs) (polyTrim q) := by
      rw [polyTrim_of_trimmed p hpt] at hpeq
      rw [hpeq, polyMul_comm bits mod hf.1 q _, polyMul_trim_right bits mod hf.1]
    have hx_eval : polyEval bits mod (polyTrim q) x = 0 := by
      have h0 := hrev x (List.mem_cons_self ..)
      rw [hpeq', polyEval_polyMul bits mod hf.1 _ _ hpr_m hqtm x] at h0
      rw [gfMul_eq_zero_iff bits mod _ _ hf
        (polyEval_masked bits mod hf.1 _ hpr_m x) (polyEval_masked bits mod hf.1 _ hqtm x)] at h0
      rcases h0 with hpr0 | hq0
      · exfalso
        exact hnd.1 ((polyOfRoots_eval_zero_iff bits mod hf x hxm rs hrsm).mp hpr0)
      · exact hq0
    obtain ⟨q2, hq2m, hq_eq⟩ := polyDivides_linear_of_root bits mod hf.1 (polyTrim q) hqtm x hxm hx_eval
    rw [polyTrim_of_trimmed _ hqt] at hq_eq
    refine ⟨q2, hq2m, ?_⟩
    simp only [polyOfRoots, hxm]
    rw [polyTrim_of_trimmed p hpt, hpeq', hq_eq,
      polyMul_comm bits mod hf.1 (polyOfRoots bits mod rs) _,
      polyMul_assoc bits mod hf.1, polyMul_comm bits mod hf.1 #[x, 1] _]

private theorem ofNat_masked_of_lt (bits : Nat) (h : ValidField bits mod) (i : Nat) (hi : i < 2 ^ bits) :
    fromUint64 bits (UInt64.ofNat i) = UInt64.ofNat i := by
  have hb64 : bits ≤ 64 := h.2.1
  have hlt64 : i < 2 ^ 64 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hb64)
  unfold fromUint64
  apply u64_ext_bits
  intro j hj
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits j hj]
  by_cases hjb : j < bits
  · simp [hjb]
  · simp only [hjb, decide_false, Bool.and_false]
    have htb : (UInt64.ofNat i).toBitVec = BitVec.ofNat 64 i := rfl
    rw [htb, BitVec.getLsbD_ofNat]
    have hlt_j : i < 2 ^ j := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt_j]

private theorem nodup_range_map_ofNat :
    ∀ N, N ≤ 2 ^ 64 → ((List.range N).map UInt64.ofNat).Nodup
  | 0, _ => List.nodup_nil
  | N + 1, hN => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨nodup_range_map_ofNat N (by omega), by simp, ?_⟩
    intro a ha b hb heq
    rw [List.mem_singleton] at hb
    subst hb
    rw [List.mem_map] at ha
    rcases ha with ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    have h1 := congrArg UInt64.toNat heq
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : N < 2 ^ 64)] at h1
    omega

private theorem gfTrace_exists_nonzero (bits : Nat) (mod : UInt64) (hf : IsField bits mod) :
    ∃ z, fromUint64 bits z = z ∧ gfTrace bits mod z ≠ 0 := by
  by_cases hall : ∃ z, fromUint64 bits z = z ∧ gfTrace bits mod z ≠ 0
  · exact hall
  · exfalso
    have hzero : ∀ z, fromUint64 bits z = z → gfTrace bits mod z = 0 := by
      intro z hz
      by_cases h0 : gfTrace bits mod z = 0
      · exact h0
      · exact absurd ⟨z, hz, h0⟩ hall
    let k := bits - 1
    let p := tracePolyRec k
    obtain ⟨hpm, hpmon, hpsz, hpev⟩ := tracePolyRec_spec bits mod hf.1 k
    let N := 2 ^ k + 1
    have hN_le : N ≤ 2 ^ bits := by
      have hp : 2 ^ bits = 2 ^ k * 2 := by
        conv => lhs; rw [show bits = k + 1 by have := hf.2.1; omega]
        exact Nat.pow_succ 2 k
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have hN_lt64 : N ≤ 2 ^ 64 := Nat.le_trans hN_le (Nat.pow_le_pow_right (by decide) hf.1.2.1)
    let rs : List UInt64 := (List.range N).map UInt64.ofNat
    have hrs_len : rs.length = N := by simp [rs]
    have hrs_nd : rs.Nodup := nodup_range_map_ofNat N hN_lt64
    have hrs_m : ∀ r ∈ rs, fromUint64 bits r = r := by
      intro r hr
      rw [List.mem_map] at hr
      rcases hr with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      exact ofNat_masked_of_lt bits hf.1 i (by omega)
    have hrs_ev : ∀ r ∈ rs, polyEval bits mod p r = 0 := by
      intro r hr
      have hrm := hrs_m r hr
      rw [hpev r hrm]
      have htr := hzero r hrm
      unfold gfTrace at htr
      have hb0 : (bits == 0) = false := by simp; have := hf.1.1; omega
      have hrm' : r &&& fieldMask bits = r := hrm
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, hrm'] at htr
      exact htr
    have hdiv := polyDivides_polyOfRoots_of_roots bits mod hf p hpm hpmon.trimmed rs hrs_nd hrs_m hrs_ev
    have hpr_ms := polyOfRoots_monic_size bits mod hf.1 rs
    have hsz_le := polyDivides_size_le bits mod hf (polyOfRoots bits mod rs) p
      hpr_ms.2.1 hpr_ms.1.trimmed hpmon.trimmed hpmon.size_pos hdiv
    rw [hpr_ms.2.2, hrs_len, hpsz] at hsz_le
    omega

private theorem gfTrace_exists_bit_one (bits : Nat) (mod : UInt64) (hf : IsField bits mod) :
    ∃ k, k < bits ∧ gfTrace bits mod ((1 : UInt64) <<< k.toUInt64) = 1 := by
  obtain ⟨z, hzm, hzne⟩ := gfTrace_exists_nonzero bits mod hf
  have hbits_decomp : ∀ m, m ≤ bits →
      ∃ mask : UInt64,
        (∀ i, i < 64 → mask.toBitVec.getLsbD i = (decide (i < m) && z.toBitVec.getLsbD i)) ∧
        (gfTrace bits mod mask ≠ 0 → ∃ k, k < m ∧ gfTrace bits mod ((1 : UInt64) <<< k.toUInt64) ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨0, fun i _ => by simp, fun h0 => ?_⟩
      exfalso
      have htr0 : gfTrace bits mod 0 = 0 := by
        have h := gfTrace_xor bits mod 0 0 hf.1
        rw [UInt64.xor_zero, UInt64.xor_self] at h
        exact h
      exact h0 htr0
    | succ m ih =>
      intro hm
      obtain ⟨prev, hprev_bits, hprev_ex⟩ := ih (by omega)
      by_cases hbit : z.toBitVec.getLsbD m = true
      · refine ⟨prev ^^^ ((1 : UInt64) <<< m.toUInt64), ?_, ?_⟩
        · intro i hi
          simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor, hprev_bits i hi,
            u64_getLsbD_one_shl m i (by have := hf.1.2.1; omega) hi]
          by_cases him : i < m
          · have hne : i ≠ m := by omega
            simp [him, hne, show i < m + 1 by omega]
          · by_cases heq : i = m
            · subst heq
              simp [hbit]
            · have hnot : ¬(i < m + 1) := by omega
              simp [him, heq, hnot]
        · intro hne
          rw [gfTrace_xor bits mod _ _ hf.1] at hne
          by_cases hp0 : gfTrace bits mod prev = 0
          · rw [hp0, UInt64.zero_xor] at hne
            exact ⟨m, by omega, hne⟩
          · obtain ⟨k, hkm, hkne⟩ := hprev_ex hp0
            exact ⟨k, by omega, hkne⟩
      · refine ⟨prev, ?_, ?_⟩
        · intro i hi
          rw [hprev_bits i hi]
          by_cases heq : i = m
          · subst heq
            have hf' : z.toBitVec.getLsbD i = false := by
              cases h : z.toBitVec.getLsbD i
              · rfl
              · exact absurd h hbit
            simp [hf']
          · have hiff : decide (i < m) = decide (i < m + 1) := by
              by_cases hlt : i < m <;> simp [hlt, show (i < m + 1) ↔ (i < m) by omega]
            rw [hiff]
        · intro hne
          obtain ⟨k, hkm, hkne⟩ := hprev_ex hne
          exact ⟨k, by omega, hkne⟩
  obtain ⟨mask, hmask_bits, hex⟩ := hbits_decomp bits (Nat.le_refl bits)
  have hmask_eq : mask = z := by
    apply u64_ext_bits
    intro i hi
    rw [hmask_bits i hi]
    have hzm_bit : z.toBitVec.getLsbD i = (z.toBitVec.getLsbD i && decide (i < bits)) := by
      conv => lhs; rw [← hzm]
      unfold fromUint64
      simp [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits i hi]
    rw [Bool.and_comm, ← hzm_bit]
  rw [hmask_eq] at hex
  obtain ⟨k, hkb, hkne⟩ := hex hzne
  refine ⟨k, hkb, ?_⟩
  rcases gfTrace_eq_zero_or_one bits mod ((1 : UInt64) <<< k.toUInt64) hf with h0 | h1
  · exact absurd h0 hkne
  · exact h1

private theorem gfFindTraceOneLoop_exists (bits : Nat) (mod : UInt64) (hf : IsField bits mod) :
    ∀ rem s, rem + s = bits →
      (∃ k, s ≤ k ∧ k < bits ∧ gfTrace bits mod ((1 : UInt64) <<< k.toUInt64) = 1) →
      ∃ delta, gfFindTraceOneLoop bits mod rem ((1 : UInt64) <<< s.toUInt64) = some delta ∧
        fromUint64 bits delta = delta ∧ gfTrace bits mod delta = 1
  | 0, s, hsum, hex => by
    rcases hex with ⟨k, hsk, hkb, _⟩
    omega
  | rem + 1, s, hsum, hex => by
    unfold gfFindTraceOneLoop
    have hs_lt : s < bits := by omega
    have hs_m : fromUint64 bits ((1 : UInt64) <<< s.toUInt64) = (1 : UInt64) <<< s.toUInt64 := by
      unfold fromUint64
      apply u64_ext_bits
      intro i hi
      simp only [UInt64.toBitVec_and, BitVec.getLsbD_and, fieldMask_getLsbD bits i hi,
        u64_getLsbD_one_shl s i (by have := hf.1.2.1; omega) hi]
      by_cases heq : i = s
      · subst heq; simp [hs_lt]
      · simp [heq]
    by_cases htr : gfTrace bits mod ((1 : UInt64) <<< s.toUInt64) = 1
    · simp only [htr, beq_self_eq_true, ↓reduceIte]
      exact ⟨(1 : UInt64) <<< s.toUInt64, rfl, hs_m, htr⟩
    · have htrf : (gfTrace bits mod ((1 : UInt64) <<< s.toUInt64) == 1) = false := by simp [htr]
      simp only [htrf, Bool.false_eq_true, ↓reduceIte]
      by_cases hrem0 : rem = 0
      · subst hrem0
        rcases hex with ⟨k, hsk, hkb, hk1⟩
        have hks : k = s := by omega
        subst hks
        exact absurd hk1 htr
      · have hs1_lt64 : s + 1 < 64 := by have := hf.1.2.1; omega
        have hshl' : ((1 : UInt64) <<< s.toUInt64) <<< 1 = (1 : UInt64) <<< (s + 1).toUInt64 := by
          apply u64_ext_bits
          intro i hi
          rw [u64_getLsbD_shl1 _ i hi, u64_getLsbD_one_shl (s + 1) i hs1_lt64 hi]
          by_cases hi1 : 1 ≤ i
          · rw [u64_getLsbD_one_shl s (i - 1) (by omega) (by omega)]
            simp only [hi1, decide_true, Bool.true_and]
            by_cases heq : i = s + 1 <;> simp [heq, show (i - 1 = s) ↔ (i = s + 1) by omega]
          · simp [hi1, show i ≠ s + 1 by omega]
        rw [hshl']
        apply gfFindTraceOneLoop_exists bits mod hf rem (s + 1) (by omega)
        rcases hex with ⟨k, hsk, hkb, hk1⟩
        have hne : k ≠ s := fun h => htr (h ▸ hk1)
        exact ⟨k, by omega, hkb, hk1⟩

theorem gfFindTraceOne_exists (bits : Nat) (mod : UInt64) (hf : IsField bits mod) :
    ∃ delta, gfFindTraceOne bits mod = some delta ∧
      fromUint64 bits delta = delta ∧ gfTrace bits mod delta = 1 := by
  unfold gfFindTraceOne
  obtain ⟨k, hkb, hk1⟩ := gfTrace_exists_bit_one bits mod hf
  have h1 : (1 : UInt64) = (1 : UInt64) <<< (0 : Nat).toUInt64 := by decide
  rw [h1]
  exact gfFindTraceOneLoop_exists bits mod hf bits 0 (by omega) ⟨k, Nat.zero_le _, hkb, hk1⟩

private theorem gfQrtLoop_invariant (bits : Nat) (mod x : UInt64) (h : ValidField bits mod) :
    ∀ k d ap s y T,
      fromUint64 bits x = x →
      fromUint64 bits s = s →
      fromUint64 bits ap = ap →
      fromUint64 bits d = d →
      gfSqr bits mod s = (s ^^^ gfSqr bits mod ap) ^^^ x →
      gfSqr bits mod y ^^^ y = gfMul bits mod (gfSqr bits mod d) s ^^^ gfMul bits mod T x →
      let yFin := gfQrtLoop bits mod k d ap s y
      let dFin := gfSqrIter bits mod k d
      let sFin := gfTraceLoop bits mod k ap s
      let TFin := gfTraceLoop bits mod k (gfSqr bits mod d) T
      gfSqr bits mod yFin ^^^ yFin = gfMul bits mod (gfSqr bits mod dFin) sFin ^^^ gfMul bits mod TFin x
  | 0, d, ap, s, y, T, _, _, _, hd, _, hinv => by
    simp only [gfQrtLoop, gfSqrIter, gfTraceLoop, hd]
    exact hinv
  | k + 1, d, ap, s, y, T, hx, hs, hap, hd, hsq_s, hinv => by
    simp only [gfQrtLoop]
    let d' := gfSqr bits mod d
    let y' := y ^^^ gfMul bits mod d' s
    let ap' := gfSqr bits mod ap
    let s' := s ^^^ ap'
    let T' := T ^^^ gfSqr bits mod d'
    have hd'm : fromUint64 bits d' = d' := gfSqr_masked bits mod d h
    have hap'm : fromUint64 bits ap' = ap' := gfSqr_masked bits mod ap h
    have hs'm : fromUint64 bits s' = s' := by rw [fromUint64_xor, hs, hap'm]
    have hsq_s' : gfSqr bits mod s' = (s' ^^^ gfSqr bits mod ap') ^^^ x := by
      rw [gfSqr_xor bits mod s ap' h, hsq_s]
      change ((s ^^^ ap') ^^^ x) ^^^ gfSqr bits mod ap' = ((s ^^^ ap') ^^^ gfSqr bits mod ap') ^^^ x
      rw [UInt64.xor_assoc (s ^^^ ap') x, UInt64.xor_comm x (gfSqr bits mod ap'), ← UInt64.xor_assoc]
    have hinv' : gfSqr bits mod y' ^^^ y' = gfMul bits mod (gfSqr bits mod d') s' ^^^ gfMul bits mod T' x := by
      rw [gfSqr_xor bits mod y (gfMul bits mod d' s) h]
      have hre : (gfSqr bits mod y ^^^ gfSqr bits mod (gfMul bits mod d' s)) ^^^ (y ^^^ gfMul bits mod d' s) =
          (gfSqr bits mod y ^^^ y) ^^^ (gfSqr bits mod (gfMul bits mod d' s) ^^^ gfMul bits mod d' s) := by
        calc (gfSqr bits mod y ^^^ gfSqr bits mod (gfMul bits mod d' s)) ^^^ (y ^^^ gfMul bits mod d' s)
            = gfSqr bits mod y ^^^ (gfSqr bits mod (gfMul bits mod d' s) ^^^ (y ^^^ gfMul bits mod d' s)) := UInt64.xor_assoc _ _ _
          _ = gfSqr bits mod y ^^^ ((gfSqr bits mod (gfMul bits mod d' s) ^^^ y) ^^^ gfMul bits mod d' s) := by rw [UInt64.xor_assoc]
          _ = gfSqr bits mod y ^^^ ((y ^^^ gfSqr bits mod (gfMul bits mod d' s)) ^^^ gfMul bits mod d' s) := by rw [UInt64.xor_comm _ y]
          _ = gfSqr bits mod y ^^^ (y ^^^ (gfSqr bits mod (gfMul bits mod d' s) ^^^ gfMul bits mod d' s)) := by rw [UInt64.xor_assoc]
          _ = (gfSqr bits mod y ^^^ y) ^^^ (gfSqr bits mod (gfMul bits mod d' s) ^^^ gfMul bits mod d' s) := (UInt64.xor_assoc _ _ _).symm
      have hsq_mul : gfSqr bits mod (gfMul bits mod d' s) = gfMul bits mod (gfSqr bits mod d') (gfSqr bits mod s) := by
        unfold gfSqr
        calc gfMul bits mod (gfMul bits mod d' s) (gfMul bits mod d' s)
            = gfMul bits mod d' (gfMul bits mod s (gfMul bits mod d' s)) := gfMul_assoc bits mod _ _ _ h
          _ = gfMul bits mod d' (gfMul bits mod (gfMul bits mod d' s) s) := by rw [gfMul_comm bits mod s _ h]
          _ = gfMul bits mod d' (gfMul bits mod d' (gfMul bits mod s s)) := by rw [gfMul_assoc bits mod d' s s h]
          _ = gfMul bits mod (gfMul bits mod d' d') (gfMul bits mod s s) := (gfMul_assoc bits mod d' d' _ h).symm
      rw [hre, hinv, hsq_mul, hsq_s, gfMul_xor_right, gfMul_xor_left bits mod T (gfSqr bits mod d') x h]
      change (gfMul bits mod d' s ^^^ gfMul bits mod T x) ^^^
          ((gfMul bits mod (gfSqr bits mod d') s' ^^^ gfMul bits mod (gfSqr bits mod d') x) ^^^ gfMul bits mod d' s) =
          gfMul bits mod (gfSqr bits mod d') s' ^^^ (gfMul bits mod T x ^^^ gfMul bits mod (gfSqr bits mod d') x)
      have hcancel : ∀ a b c e : UInt64, (a ^^^ b) ^^^ ((c ^^^ e) ^^^ a) = c ^^^ (b ^^^ e) := by
        intro a b c e
        calc (a ^^^ b) ^^^ ((c ^^^ e) ^^^ a)
            = (a ^^^ b) ^^^ (a ^^^ (c ^^^ e)) := by rw [UInt64.xor_comm (c ^^^ e) a]
          _ = a ^^^ (b ^^^ (a ^^^ (c ^^^ e))) := UInt64.xor_assoc _ _ _
          _ = a ^^^ ((b ^^^ a) ^^^ (c ^^^ e)) := by rw [UInt64.xor_assoc]
          _ = a ^^^ ((a ^^^ b) ^^^ (c ^^^ e)) := by rw [UInt64.xor_comm b a]
          _ = a ^^^ (a ^^^ (b ^^^ (c ^^^ e))) := by rw [UInt64.xor_assoc]
          _ = b ^^^ (c ^^^ e) := by rw [← UInt64.xor_assoc a a, UInt64.xor_self, UInt64.zero_xor]
          _ = (b ^^^ c) ^^^ e := (UInt64.xor_assoc _ _ _).symm
          _ = (c ^^^ b) ^^^ e := by rw [UInt64.xor_comm b c]
          _ = c ^^^ (b ^^^ e) := UInt64.xor_assoc _ _ _
      exact hcancel _ _ _ _
    have ih := gfQrtLoop_invariant bits mod x h k d' ap' s' y' T' hx hs'm hap'm hd'm hsq_s' hinv'
    have hd_iter : gfSqrIter bits mod k d' = gfSqrIter bits mod (k + 1) d := by
      rw [gfSqrIter_eq_gfPow bits mod d' h, gfSqrIter_eq_gfPow bits mod d h]
      change gfPow bits mod (gfSqr bits mod d) (2 ^ k) = gfPow bits mod d (2 ^ (k + 1))
      rw [← gfPow_two bits mod d h, gfPow_mul_exp bits mod d h, Nat.pow_succ, Nat.mul_comm]
    simpa only [hd_iter, gfTraceLoop] using ih

theorem gfQrt_complete_of_trace_zero (bits : Nat) (mod x : UInt64) (hf : IsField bits mod)
    (hx : fromUint64 bits x = x) (htr : gfTrace bits mod x = 0) :
    ∃ y, gfQrt bits mod x = some y ∧ fromUint64 bits y = y ∧ gfSqr bits mod y ^^^ y = x := by
  obtain ⟨delta, hft, hdm, hdtr⟩ := gfFindTraceOne_exists bits mod hf
  have hsq_x : gfSqr bits mod x = (x ^^^ gfSqr bits mod x) ^^^ x := by
    rw [UInt64.xor_comm x (gfSqr bits mod x), UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
  have hinv0 : gfSqr bits mod 0 ^^^ 0 =
      gfMul bits mod (gfSqr bits mod delta) x ^^^ gfMul bits mod (gfSqr bits mod delta) x := by
    rw [gfSqr, gfMul_zero_left, UInt64.xor_self, UInt64.xor_self]
  have hfin := gfQrtLoop_invariant bits mod x hf.1 (bits - 1) delta x x 0 (gfSqr bits mod delta)
    hx hx hx hdm hsq_x hinv0
  have hsFin : gfTraceLoop bits mod (bits - 1) x x = 0 := by
    unfold gfTrace at htr
    have hb0 : (bits == 0) = false := by simp; have := hf.1.1; omega
    have hxm' : x &&& fieldMask bits = x := hx
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, hxm'] at htr
    exact htr
  have hTFin : gfTraceLoop bits mod (bits - 1) (gfSqr bits mod delta) (gfSqr bits mod delta) = 1 := by
    have hsq := gfTrace_sqr_eq bits mod delta hf
    conv at hsq => rhs; rw [hdtr]
    unfold gfTrace at hsq
    have hb0 : (bits == 0) = false := by simp; have := hf.1.1; omega
    have hdm' : delta &&& fieldMask bits = delta := hdm
    simp only [hb0, Bool.false_eq_true, ↓reduceIte, hdm'] at hsq
    rw [gfTraceLoop_sqr' bits mod hf.1] at hsq
    exact hsq
  dsimp only at hfin
  rw [hsFin, hTFin, gfMul_zero_right, gfMul_one_left bits mod x hf.1, hx, UInt64.zero_xor] at hfin
  let y := gfQrtLoop bits mod (bits - 1) delta x x 0
  have hym : fromUint64 bits y = y := gfQrtLoop_masked bits mod hf.1 (bits - 1) delta x x 0 (fromUint64_zero bits)
  refine ⟨y, ?_, hym, hfin⟩
  unfold gfQrt
  have hnot2 : ¬(bits < 2) := by have := hf.2.1; omega
  have hxm' : x &&& fieldMask bits = x := hx
  simp only [hxm', hnot2, ↓reduceIte, hft, hfin, beq_self_eq_true]
  rfl

theorem gfQrt_complete (bits : Nat) (mod t : UInt64) (hf : IsField bits mod)
    (ht : fromUint64 bits t = t) :
    ∃ y, gfQrt bits mod (gfSqr bits mod t ^^^ t) = some y ∧
      fromUint64 bits y = y ∧ (y = t ∨ y = t ^^^ 1) := by
  have hxm : fromUint64 bits (gfSqr bits mod t ^^^ t) = gfSqr bits mod t ^^^ t := by
    rw [fromUint64_xor, ht]
    congr 1
    exact gfSqr_masked bits mod t hf.1
  have htr : gfTrace bits mod (gfSqr bits mod t ^^^ t) = 0 := by
    rw [gfTrace_xor bits mod _ _ hf.1]
    have hsq := gfTrace_sqr_eq bits mod t hf
    have htr_sq : gfTrace bits mod (gfSqr bits mod t) = gfSqr bits mod (gfTrace bits mod t) := by
      unfold gfTrace
      have hb0 : (bits == 0) = false := by simp; have := hf.1.1; omega
      have hsqm : gfSqr bits mod t &&& fieldMask bits = gfSqr bits mod t := gfSqr_masked bits mod t hf.1
      have htm' : t &&& fieldMask bits = t := ht
      simp only [hb0, Bool.false_eq_true, ↓reduceIte, hsqm, htm']
      exact (gfTraceLoop_sqr' bits mod hf.1 (bits - 1) t t).symm
    rw [htr_sq, hsq, UInt64.xor_self]
  obtain ⟨y, hq, hym, hyeq⟩ := gfQrt_complete_of_trace_zero bits mod (gfSqr bits mod t ^^^ t) hf hxm htr
  refine ⟨y, hq, hym, ?_⟩
  have hdiff : gfSqr bits mod (y ^^^ t) ^^^ (y ^^^ t) = 0 := by
    rw [gfSqr_xor bits mod y t hf.1]
    calc (gfSqr bits mod y ^^^ gfSqr bits mod t) ^^^ (y ^^^ t)
        = (gfSqr bits mod y ^^^ y) ^^^ (gfSqr bits mod t ^^^ t) := by
            calc (gfSqr bits mod y ^^^ gfSqr bits mod t) ^^^ (y ^^^ t)
                = gfSqr bits mod y ^^^ (gfSqr bits mod t ^^^ (y ^^^ t)) := UInt64.xor_assoc _ _ _
              _ = gfSqr bits mod y ^^^ ((gfSqr bits mod t ^^^ y) ^^^ t) := by rw [UInt64.xor_assoc]
              _ = gfSqr bits mod y ^^^ ((y ^^^ gfSqr bits mod t) ^^^ t) := by rw [UInt64.xor_comm _ y]
              _ = gfSqr bits mod y ^^^ (y ^^^ (gfSqr bits mod t ^^^ t)) := by rw [UInt64.xor_assoc]
              _ = (gfSqr bits mod y ^^^ y) ^^^ (gfSqr bits mod t ^^^ t) := (UInt64.xor_assoc _ _ _).symm
      _ = 0 := by rw [hyeq, UInt64.xor_self]
  have hmul : gfMul bits mod (y ^^^ t) ((y ^^^ t) ^^^ 1) = 0 := by
    have hytm : fromUint64 bits (y ^^^ t) = y ^^^ t := by rw [fromUint64_xor, hym, ht]
    rw [gfMul_xor_right, gfMul_one_right bits mod _ hf.1, hytm]
    exact hdiff
  have hytm : fromUint64 bits (y ^^^ t) = y ^^^ t := by rw [fromUint64_xor, hym, ht]
  have hyt1m : fromUint64 bits ((y ^^^ t) ^^^ 1) = (y ^^^ t) ^^^ 1 := by
    rw [fromUint64_xor, hytm, fromUint64_one bits hf.1.1]
  rw [gfMul_eq_zero_iff bits mod _ _ hf hytm hyt1m] at hmul
  rcases hmul with h0 | h1
  · left
    calc y = (y ^^^ t) ^^^ t := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      _ = 0 ^^^ t := by rw [h0]
      _ = t := UInt64.zero_xor
  · right
    have hyre : ((y ^^^ t) ^^^ 1) ^^^ (t ^^^ 1) = y := by
      calc ((y ^^^ t) ^^^ 1) ^^^ (t ^^^ 1)
          = (y ^^^ t) ^^^ (1 ^^^ (t ^^^ 1)) := UInt64.xor_assoc _ _ _
        _ = (y ^^^ t) ^^^ ((1 ^^^ t) ^^^ 1) := by rw [← UInt64.xor_assoc 1 t 1]
        _ = (y ^^^ t) ^^^ ((t ^^^ 1) ^^^ 1) := by rw [UInt64.xor_comm 1 t]
        _ = (y ^^^ t) ^^^ t := by rw [UInt64.xor_assoc t 1 1, UInt64.xor_self, UInt64.xor_zero]
        _ = y := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
    rw [← hyre, h1, UInt64.zero_xor]

theorem decode_sound_nodup (s : Sketch) (maxCount : Nat) (roots : List UInt64)
    (hf : IsField s.bits s.mod) (hs : PolyMasked s.bits s.syndromes)
    (hdec : decode s maxCount = some roots)
    (hnrr : ∀ poly, berlekampMassey s.bits s.mod (reconstructAllSyndromes s.bits s.mod s.syndromes) maxCount = some poly →
      NoRepeatedLinearRoot s.bits s.mod poly.reverse) :
    roots.Nodup ∧ roots.length ≤ maxCount ∧
    (∀ r ∈ roots, fromUint64 s.bits r = r ∧ r ≠ 0) := by
  obtain ⟨hlen, hrm, _⟩ := decode_sound s maxCount roots hf hs hdec
  refine ⟨?_, hlen, hrm⟩
  unfold decode at hdec
  dsimp only at hdec
  let syn := reconstructAllSyndromes s.bits s.mod s.syndromes
  have hsynm : PolyMasked s.bits syn := reconstructAllSyndromes_masked s.bits s.mod hf.1 s.syndromes hs
  cases hbm : berlekampMassey s.bits s.mod syn maxCount with
  | none => simp [syn, hbm] at hdec
  | some poly =>
    simp only [syn, hbm] at hdec
    obtain ⟨_, hge1, hlemax, _, _, _⟩ := berlekampMassey_spec s.bits s.mod hf syn hsynm maxCount poly hbm
    have hsz0f : (poly.size == 0) = false := beq_false_of_ne (by omega)
    simp only [hsz0f, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases hsz1 : poly.size = 1
    · simp only [hsz1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec
      subst hdec; exact List.nodup_nil
    · have hsz1f : (poly.size == 1) = false := beq_false_of_ne hsz1
      have hnotgt : ¬(poly.size > 1 + maxCount) := by omega
      simp only [hsz1f, hnotgt, Bool.false_eq_true, ↓reduceIte] at hdec
      cases hfr : findRoots s.bits s.mod poly.reverse 1 with
      | none => simp [hfr] at hdec
      | some rs =>
        simp only [hfr] at hdec
        split at hdec
        · cases hdec
        · cases hdec
          obtain ⟨hrev_monic, hrev_mask, _⟩ := berlekampMassey_reverse_monic s.bits s.mod hf syn hsynm maxCount poly hbm
          exact findRoots_nodup_of_noRepeatedLinearRoot s.bits s.mod hf poly.reverse 1 roots
            hrev_monic hrev_mask (fromUint64_one s.bits hf.1.1) (hnrr poly hbm) hfr

private theorem reconstructAllSyndromesLoop_preserves (bits : Nat) (mod : UInt64) (os : Array UInt64) :
    ∀ rem i acc k, k < 2 * i →
      (reconstructAllSyndromesLoop bits mod os rem i acc).getD k 0 = acc.getD k 0
  | 0, _, _, _, _ => rfl
  | rem + 1, i, acc, k, hk => by
    simp only [reconstructAllSyndromesLoop]
    let acc1 := acc.setIfInBounds (2 * i) (os.getD i 0)
    let acc2 := acc1.setIfInBounds (2 * i + 1) (gfSqr bits mod (acc1.getD i 0))
    change (reconstructAllSyndromesLoop bits mod os rem (i + 1) acc2).getD k 0 = acc.getD k 0
    rw [reconstructAllSyndromesLoop_preserves bits mod os rem (i + 1) acc2 k (by omega)]
    have hsz1 : acc1.size = acc.size := Array.size_setIfInBounds
    have hsz2 : acc2.size = acc.size := by rw [Array.size_setIfInBounds, hsz1]
    by_cases hklt : k < acc.size
    · rw [getD_of_lt acc2 k (by omega), getD_of_lt acc k hklt]
      simp only [acc2, acc1]
      rw [Array.getElem_setIfInBounds_ne _ (by omega), Array.getElem_setIfInBounds_ne _ (by omega)]
      rw [Array.size_setIfInBounds]; exact hklt
    · rw [getD_of_ge acc2 k (by omega), getD_of_ge acc k (by omega)]

private theorem reconstructAllSyndromesLoop_even_odd (bits : Nat) (mod : UInt64) (os : Array UInt64) :
    ∀ rem i acc, rem + i = os.size → acc.size = os.size * 2 →
      (∀ k, i ≤ k → k < os.size →
        (reconstructAllSyndromesLoop bits mod os rem i acc).getD (2 * k) 0 = os.getD k 0 ∧
        (reconstructAllSyndromesLoop bits mod os rem i acc).getD (2 * k + 1) 0 =
          gfSqr bits mod ((reconstructAllSyndromesLoop bits mod os rem i acc).getD k 0))
  | 0, i, acc, hsum, _ => fun k hk1 hk2 => by omega
  | rem + 1, i, acc, hsum, hsz => by
    intro k hk1 hk2
    simp only [reconstructAllSyndromesLoop]
    let acc1 := acc.setIfInBounds (2 * i) (os.getD i 0)
    let acc2 := acc1.setIfInBounds (2 * i + 1) (gfSqr bits mod (acc1.getD i 0))
    have hsz1 : acc1.size = os.size * 2 := by rw [Array.size_setIfInBounds, hsz]
    have hsz2 : acc2.size = os.size * 2 := by rw [Array.size_setIfInBounds, hsz1]
    by_cases hki : k = i
    · subst hki
      have h2i_lt : 2 * k < acc.size := by omega
      have h2i1_lt : 2 * k + 1 < acc1.size := by omega
      have heven : (reconstructAllSyndromesLoop bits mod os rem (k + 1) acc2).getD (2 * k) 0 = os.getD k 0 := by
        rw [reconstructAllSyndromesLoop_preserves bits mod os rem (k + 1) acc2 (2 * k) (by omega)]
        rw [getD_of_lt acc2 (2 * k) (by omega)]
        simp only [acc2, acc1]
        rw [Array.getElem_setIfInBounds_ne _ (by omega)]
        · simp [Array.getElem_setIfInBounds]
        · rw [Array.size_setIfInBounds]; exact h2i_lt
      have hodd : (reconstructAllSyndromesLoop bits mod os rem (k + 1) acc2).getD (2 * k + 1) 0 =
          gfSqr bits mod ((reconstructAllSyndromesLoop bits mod os rem (k + 1) acc2).getD k 0) := by
        rw [reconstructAllSyndromesLoop_preserves bits mod os rem (k + 1) acc2 (2 * k + 1) (by omega)]
        rw [reconstructAllSyndromesLoop_preserves bits mod os rem (k + 1) acc2 k (by omega)]
        rw [getD_of_lt acc2 (2 * k + 1) (by omega)]
        have hk_eq : acc2.getD k 0 = acc1.getD k 0 := by
          rw [getD_of_lt acc2 k (by omega), getD_of_lt acc1 k (by omega)]
          simp only [acc2]
          exact Array.getElem_setIfInBounds_ne _ (by omega)
        rw [hk_eq]
        simp [acc2, Array.getElem_setIfInBounds]
      exact ⟨heven, hodd⟩
    · exact reconstructAllSyndromesLoop_even_odd bits mod os rem (i + 1) acc2 (by omega) hsz2 k (by omega) hk2

theorem reconstructAllSyndromes_even (bits : Nat) (mod : UInt64) (os : Array UInt64)
    (k : Nat) (hk : k < os.size) :
    (reconstructAllSyndromes bits mod os).getD (2 * k) 0 = os.getD k 0 :=
  (reconstructAllSyndromesLoop_even_odd bits mod os os.size 0 (Array.replicate (os.size * 2) 0)
    (by omega) (by simp) k (Nat.zero_le _) hk).1

theorem reconstructAllSyndromes_odd (bits : Nat) (mod : UInt64) (os : Array UInt64)
    (k : Nat) (hk : k < os.size) :
    (reconstructAllSyndromes bits mod os).getD (2 * k + 1) 0 =
      gfSqr bits mod ((reconstructAllSyndromes bits mod os).getD k 0) :=
  (reconstructAllSyndromesLoop_even_odd bits mod os os.size 0 (Array.replicate (os.size * 2) 0)
    (by omega) (by simp) k (Nat.zero_le _) hk).2

private theorem berlekampMasseyLoop_size_mono (bits : Nat) (mod : UInt64) (syn : Array UInt64) (maxDeg : Nat) :
    ∀ rem n cur prev b out,
      1 ≤ cur.size → 1 ≤ prev.size → cur.size - 1 + (prev.size - 1) ≤ n →
      berlekampMasseyLoop bits mod syn maxDeg rem n cur prev b = some out →
      cur.size ≤ out.size
  | 0, _, cur, _, _, out, _, _, _, hbm => by
    unfold berlekampMasseyLoop at hbm
    split at hbm
    · cases hbm; exact Nat.le_refl _
    · cases hbm
  | rem + 1, n, cur, prev, b, out, hc1, hp1, hdeg, hbm => by
    unfold berlekampMasseyLoop at hbm
    dsimp only at hbm
    split at hbm
    · exact berlekampMasseyLoop_size_mono bits mod syn maxDeg rem (n + 1) cur prev b out hc1 hp1 (by omega) hbm
    · split at hbm
      · cases hbm
      · by_cases hsw : 2 * (cur.size - 1) ≤ n
        · simp only [hsw, decide_true, ↓reduceIte] at hbm
          have hsz' : ∀ f, (bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (prev.size + (n + 1 - (cur.size - 1) - (prev.size - 1)))) => cur.getD i.val 0)
              prev (n + 1 - (cur.size - 1) - (prev.size - 1)) f).size = prev.size + (n + 1 - (cur.size - 1) - (prev.size - 1)) :=
            fun _ => by simp [bmUpdatePoly]
          have hle := berlekampMasseyLoop_size_mono bits mod syn maxDeg rem (n + 1) _ cur _ out
            (by rw [hsz']; omega) hc1 (by rw [hsz']; omega) hbm
          rw [hsz'] at hle
          omega
        · simp only [hsw, decide_false, Bool.false_eq_true, ↓reduceIte] at hbm
          have hsz' : ∀ f, (bmUpdatePoly bits mod cur prev (n + 1 - (cur.size - 1) - (prev.size - 1)) f).size = cur.size :=
            fun _ => by simp [bmUpdatePoly]
          have hle := berlekampMasseyLoop_size_mono bits mod syn maxDeg rem (n + 1) _ prev b out
            (by rw [hsz']; omega) hp1 (by rw [hsz']; omega) hbm
          rw [hsz'] at hle
          exact hle

private theorem berlekampMasseyLoop_skip_ge (bits : Nat) (mod : UInt64) (syn : Array UInt64) (maxDeg : Nat) :
    ∀ rem n cur prev b out,
      1 ≤ cur.size → 1 ≤ prev.size → cur.size - 1 + (prev.size - 1) ≤ n →
      2 * (cur.size - 1) ≤ n →
      berlekampMasseyLoop bits mod syn maxDeg rem n cur prev b = some out →
      out.size = cur.size →
      out = cur
  | 0, _, cur, _, _, out, _, _, _, _, hbm, _ => by
    unfold berlekampMasseyLoop at hbm
    split at hbm
    · cases hbm; rfl
    · cases hbm
  | rem + 1, n, cur, prev, b, out, hc1, hp1, hdeg, h2c, hbm, hsz_eq => by
    unfold berlekampMasseyLoop at hbm
    dsimp only at hbm
    split at hbm
    · exact berlekampMasseyLoop_skip_ge bits mod syn maxDeg rem (n + 1) cur prev b out
        hc1 hp1 (by omega) (by omega) hbm hsz_eq
    · split at hbm
      · cases hbm
      · simp only [h2c, ↓reduceIte] at hbm
        have hsz' : ∀ f, (bmUpdatePoly bits mod (Array.ofFn fun (i : Fin (prev.size + (n + 1 - (cur.size - 1) - (prev.size - 1)))) => cur.getD i.val 0)
            prev (n + 1 - (cur.size - 1) - (prev.size - 1)) f).size = prev.size + (n + 1 - (cur.size - 1) - (prev.size - 1)) :=
          fun _ => by simp [bmUpdatePoly]
        have hle := berlekampMasseyLoop_size_mono bits mod syn maxDeg rem (n + 1) _ cur _ out
          (by rw [hsz']; omega) hc1 (by rw [hsz']; omega) hbm
        rw [hsz'] at hle
        omega

theorem decode_reproduces_sketch_le2 (s : Sketch) (maxCount : Nat) (roots : List UInt64)
    (hf : IsField s.bits s.mod) (hs : PolyMasked s.bits s.syndromes)
    (hdec : decode s maxCount = some roots) (hlen2 : roots.length ≤ 2) :
    roots.Nodup ∧ fromElements s.bits s.mod s.syndromes.size roots = s := by
  obtain ⟨_, hrm, hlfsr⟩ := decode_sound s maxCount roots hf hs hdec
  let syn := reconstructAllSyndromes s.bits s.mod s.syndromes
  have hsyn_sz : syn.size = 2 * s.syndromes.size := reconstructAllSyndromes_size s.bits s.mod s.syndromes
  have hsynm : PolyMasked s.bits syn := reconstructAllSyndromes_masked s.bits s.mod hf.1 s.syndromes hs
  have hbm_ex : ∃ poly, berlekampMassey s.bits s.mod syn maxCount = some poly ∧
      poly.size = roots.length + 1 ∧ poly = (polyOfRoots s.bits s.mod roots).reverse := by
    unfold decode at hdec
    dsimp only at hdec
    cases hbm : berlekampMassey s.bits s.mod syn maxCount with
    | none => simp [syn, hbm] at hdec
    | some poly =>
      simp only [syn, hbm] at hdec
      obtain ⟨_, hge1, hlemax, hc0, _, _⟩ := berlekampMassey_spec s.bits s.mod hf syn hsynm maxCount poly hbm
      have hsz0f : (poly.size == 0) = false := beq_false_of_ne (by omega)
      simp only [hsz0f, Bool.false_eq_true, ↓reduceIte] at hdec
      by_cases hsz1 : poly.size = 1
      · simp only [hsz1, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hdec
        subst hdec
        refine ⟨poly, rfl, by simp [hsz1], ?_⟩
        apply Array.ext
        · simp [polyOfRoots, hsz1]
        · intro i hi1 _
          have hi0 : i = 0 := by omega
          subst hi0
          rw [← getD_of_lt poly 0 (by omega), hc0]
          rfl
      · have hsz1f : (poly.size == 1) = false := beq_false_of_ne hsz1
        have hnotgt : ¬(poly.size > 1 + maxCount) := by omega
        simp only [hsz1f, hnotgt, Bool.false_eq_true, ↓reduceIte] at hdec
        cases hfr : findRoots s.bits s.mod poly.reverse 1 with
        | none => simp [hfr] at hdec
        | some rs =>
          simp only [hfr] at hdec
          split at hdec
          · cases hdec
          · cases hdec
            obtain ⟨hrev_monic, hrev_mask, _⟩ := berlekampMassey_reverse_monic s.bits s.mod hf syn hsynm maxCount poly hbm
            obtain ⟨_, hfac, hlen⟩ := findRoots_factorization s.bits s.mod hf poly.reverse 1 roots
              hrev_monic hrev_mask (fromUint64_one s.bits hf.1.1) hfr
            refine ⟨poly, rfl, by simp at hlen; omega, ?_⟩
            rw [← hfac, Array.reverse_reverse]
  obtain ⟨poly, hbm, hpoly_sz, hpoly_eq⟩ := hbm_ex
  cases roots with
  | nil =>
    refine ⟨List.nodup_nil, ?_⟩
    cases s with | mk bits mod syndromes =>
    dsimp only at *
    simp only [fromElements, emptySketch, List.foldl_nil]
    congr 1
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.getElem_replicate]
      rw [← getD_of_lt syndromes i hi2, ← reconstructAllSyndromes_even bits mod syndromes i hi2]
      have h0 := hlfsr (2 * i) (Nat.zero_le _) (by rw [reconstructAllSyndromes_size]; omega)
      simpa [discrepancyLoop] using h0.symm
  | cons r1 tail =>
    cases tail with
    | nil =>
      refine ⟨by simp, ?_⟩
      have hr1m : fromUint64 s.bits r1 = r1 := (hrm r1 (List.mem_cons_self ..)).1
      have hr1ne : r1 ≠ 0 := (hrm r1 (List.mem_cons_self ..)).2
      have hcap1 : 1 ≤ s.syndromes.size := by
        by_cases hc0 : s.syndromes.size = 0
        · unfold berlekampMassey at hbm
          rw [hsyn_sz, hc0, Nat.mul_zero] at hbm
          unfold berlekampMasseyLoop at hbm
          simp at hbm
          rw [← hbm] at hpoly_sz
          simp at hpoly_sz
        · omega
      have hpoly_val : poly = #[1, r1] := by
        rw [hpoly_eq]
        simp only [polyOfRoots, hr1m]
        have hmul : polyMul s.bits s.mod #[r1, 1] #[1] = #[r1, 1] := by
          rw [polyMul_one_right s.bits s.mod hf.1 #[r1, 1] (by
            intro i; cases i with
            | zero => simpa [Array.getD] using hr1m
            | succ j => cases j with
              | zero => simpa [Array.getD] using fromUint64_one s.bits hf.1.1
              | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero])]
          exact polyTrim_of_trimmed _ (by intro _; simp [Array.getD])
        rw [hmul]
        apply Array.toList_inj.mp; simp
      have hsyn_rec : ∀ j, 1 ≤ j → j < syn.size → syn.getD j 0 = gfMul s.bits s.mod (syn.getD (j - 1) 0) r1 := by
        intro j hj1 hj2
        have hl := hlfsr j hj1 hj2
        rw [← hpoly_eq, hpoly_val] at hl
        simp only [List.length_singleton, discrepancyLoop, show (#[(1 : UInt64), r1]).getD 1 0 = r1 by rfl] at hl
        calc syn.getD j 0 = (syn.getD j 0 ^^^ gfMul s.bits s.mod (syn.getD (j - 1) 0) r1) ^^^ gfMul s.bits s.mod (syn.getD (j - 1) 0) r1 := by
              rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
          _ = 0 ^^^ gfMul s.bits s.mod (syn.getD (j - 1) 0) r1 := by rw [hl]
          _ = gfMul s.bits s.mod (syn.getD (j - 1) 0) r1 := UInt64.zero_xor
      have hs0_ne : syn.getD 0 0 ≠ 0 := by
        intro hs0
        have hall0 : ∀ j, j < syn.size → syn.getD j 0 = 0 := by
          intro j
          induction j with
          | zero => intro _; exact hs0
          | succ m ih =>
            intro hm
            rw [hsyn_rec (m + 1) (by omega) hm, show m + 1 - 1 = m by omega, ih (by omega), gfMul_zero_left]
        have hzero : syn = Array.replicate syn.size 0 := by
          apply Array.ext
          · simp
          · intro i hi1 hi2
            simp only [Array.getElem_replicate]
            rw [← getD_of_lt syn i hi1]
            exact hall0 i hi1
        rw [hzero, berlekampMassey_zero] at hbm
        cases hbm
        simp at hpoly_sz
      have hs0_eq : syn.getD 0 0 = r1 := by
        have hs1_sq : syn.getD 1 0 = gfSqr s.bits s.mod (syn.getD 0 0) :=
          reconstructAllSyndromes_odd s.bits s.mod s.syndromes 0 (by omega)
        have hs1_rec : syn.getD 1 0 = gfMul s.bits s.mod (syn.getD 0 0) r1 :=
          hsyn_rec 1 (Nat.le_refl 1) (by omega)
        have hmul0 : gfMul s.bits s.mod (syn.getD 0 0) (syn.getD 0 0 ^^^ r1) = 0 := by
          rw [gfMul_xor_right]
          change gfSqr s.bits s.mod (syn.getD 0 0) ^^^ gfMul s.bits s.mod (syn.getD 0 0) r1 = 0
          rw [← hs1_sq, ← hs1_rec, UInt64.xor_self]
        rw [gfMul_eq_zero_iff s.bits s.mod _ _ hf (hsynm 0) (by rw [fromUint64_xor, hsynm 0, hr1m])] at hmul0
        rcases hmul0 with h0 | h1
        · exact absurd h0 hs0_ne
        · calc syn.getD 0 0 = (syn.getD 0 0 ^^^ r1) ^^^ r1 := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
            _ = 0 ^^^ r1 := by rw [h1]
            _ = r1 := UInt64.zero_xor
      have hsyn_pow : ∀ j, j < syn.size → syn.getD j 0 = gfPow s.bits s.mod r1 (j + 1) := by
        intro j
        induction j with
        | zero => intro _; rw [hs0_eq, gfPow_one s.bits s.mod r1 hf.1, hr1m]
        | succ m ih =>
          intro hm
          rw [hsyn_rec (m + 1) (by omega) hm, show m + 1 - 1 = m by omega, ih (by omega), ← gfPow_succ]
      have hsyn_pow_final : ∀ i, i < s.syndromes.size →
          (reconstructAllSyndromes s.bits s.mod s.syndromes).getD (2 * i) 0 =
            gfPow s.bits s.mod r1 (2 * i + 1) :=
        fun i hi => hsyn_pow (2 * i) (by rw [hsyn_sz]; omega)
      cases s with | mk bits mod syndromes =>
      dsimp only at *
      simp only [fromElements, List.foldl_cons, List.foldl_nil]
      have hadd_sz : (addUint64 (emptySketch bits mod syndromes.size) r1).syndromes.size = syndromes.size := by
        simp [addUint64, emptySketch, addToOddSyndromes_size]
      have hbm_add : (addUint64 (emptySketch bits mod syndromes.size) r1).bits = bits ∧
          (addUint64 (emptySketch bits mod syndromes.size) r1).mod = mod := ⟨rfl, rfl⟩
      cases hsk : addUint64 (emptySketch bits mod syndromes.size) r1 with
      | mk b1 m1 syn1 =>
        simp only [hsk] at hadd_sz hbm_add
        have hb1 : b1 = bits := hbm_add.1
        have hm1 : m1 = mod := hbm_add.2
        rw [hb1, hm1]
        congr 1
        apply Array.ext
        · exact hadd_sz
        · intro i hi1 hi2
          rw [← getD_of_lt syn1 i hi1, ← getD_of_lt syndromes i hi2,
            ← reconstructAllSyndromes_even bits mod syndromes i hi2,
            hsyn_pow_final i hi2]
          have hget := addUint64_empty_getElem bits mod r1 hf.1 syndromes.size i hi2
          rw [hsk] at hget
          exact hget
    | cons r2 tail2 =>
      cases tail2 with
      | cons r3 _ => simp at hlen2
      | nil =>
        have hr1m : fromUint64 s.bits r1 = r1 := (hrm r1 (List.mem_cons_self ..)).1
        have hr2m : fromUint64 s.bits r2 = r2 := (hrm r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
        have hr1ne : r1 ≠ 0 := (hrm r1 (List.mem_cons_self ..)).2
        have hr2ne : r2 ≠ 0 := (hrm r2 (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        have hpoly_val : poly = #[1, r1 ^^^ r2, gfMul s.bits s.mod r1 r2] := by
          rw [hpoly_eq]
          simp only [polyOfRoots, hr1m, hr2m]
          have hmul1 : polyMul s.bits s.mod #[r2, 1] #[1] = #[r2, 1] := by
            rw [polyMul_one_right s.bits s.mod hf.1 #[r2, 1] (by
              intro i; cases i with
              | zero => simpa [Array.getD] using hr2m
              | succ j => cases j with
                | zero => simpa [Array.getD] using fromUint64_one s.bits hf.1.1
                | succ m => rw [getD_pair_ge _ _ m, fromUint64_zero])]
            exact polyTrim_of_trimmed _ (by intro _; simp [Array.getD])
          rw [hmul1, polyMul_two_linear s.bits s.mod hf.1 r1 r2 hr1m hr2m]
          apply Array.toList_inj.mp; simp
        have hs0_ne : syn.getD 0 0 ≠ 0 := by
          intro hs0
          have hcap_ge1 : 1 ≤ s.syndromes.size := by
            by_cases hc0 : s.syndromes.size = 0
            · unfold berlekampMassey at hbm
              rw [hsyn_sz, hc0, Nat.mul_zero] at hbm
              unfold berlekampMasseyLoop at hbm
              simp at hbm
              rw [← hbm] at hpoly_sz; simp at hpoly_sz
            · omega
          have hs1 : syn.getD 1 0 = 0 := by
            rw [reconstructAllSyndromes_odd s.bits s.mod s.syndromes 0 (by omega), hs0, gfSqr, gfMul_zero_left]
          unfold berlekampMassey at hbm
          have hsz2 : syn.size = (syn.size - 2) + 2 := by omega
          rw [hsz2] at hbm
          unfold berlekampMasseyLoop at hbm
          simp only [Array.size_singleton, Nat.sub_self, discrepancyLoop, hs0, beq_self_eq_true, ↓reduceIte] at hbm
          unfold berlekampMasseyLoop at hbm
          simp only [Array.size_singleton, Nat.sub_self, discrepancyLoop, hs1, beq_self_eq_true, ↓reduceIte] at hbm
          have hle_out : ∀ rem n out, 2 ≤ n →
              berlekampMasseyLoop s.bits s.mod syn maxCount rem n #[1] #[1] 1 = some out →
              out.size = 1 ∨ 4 ≤ out.size := by
            intro rem
            induction rem with
            | zero =>
              intro n out _ hb
              unfold berlekampMasseyLoop at hb
              split at hb
              · cases hb; left; rfl
              · cases hb
            | succ r ih =>
              intro n out hn2 hb
              unfold berlekampMasseyLoop at hb
              simp only [Array.size_singleton, Nat.sub_self, discrepancyLoop] at hb
              split at hb
              · exact ih (n + 1) out (by omega) hb
              · split at hb
                · cases hb
                · right
                  have hsw : 2 * 0 ≤ n := Nat.zero_le n
                  simp only [hsw, ↓reduceIte] at hb
                  have hmo := berlekampMasseyLoop_size_mono s.bits s.mod syn maxCount r (n + 1) _ #[1] _ out
                    (by simp [bmUpdatePoly]) (by simp) (by simp [bmUpdatePoly]) hb
                  simp only [bmUpdatePoly, Array.size_ofFn, Array.size_singleton] at hmo
                  omega
          rcases hle_out (syn.size - 2) 2 poly (Nat.le_refl 2) hbm with h1 | h4 <;>
            (simp only [List.length_cons, List.length_nil] at hpoly_sz; omega)
        have hcap_ge2 : 2 ≤ s.syndromes.size := by
          by_cases hc2 : s.syndromes.size < 2
          · by_cases hc0 : s.syndromes.size = 0
            · unfold berlekampMassey at hbm
              rw [hsyn_sz, hc0, Nat.mul_zero] at hbm
              unfold berlekampMasseyLoop at hbm; simp at hbm
              rw [← hbm] at hpoly_sz; simp at hpoly_sz
            · have hc1 : s.syndromes.size = 1 := by omega
              have hsz2 : syn.size = 2 := by omega
              unfold berlekampMassey at hbm
              rw [hsz2] at hbm
              have hs0f : (syn.getD 0 0 == 0) = false := beq_false_of_ne hs0_ne
              have hinv1 : gfInv s.bits s.mod 1 = 1 := gfInv_one s.bits s.mod hf.1 hf.2.1
              have hmul0 : gfMul s.bits s.mod (syn.getD 0 0) 1 = syn.getD 0 0 := by
                rw [gfMul_one_right s.bits s.mod _ hf.1, hsynm 0]
              unfold berlekampMasseyLoop at hbm
              simp only [Array.size_singleton, Nat.sub_self, discrepancyLoop, hs0f, Bool.false_eq_true,
                ↓reduceIte, hinv1, hmul0, show (2 * 0 ≤ 0) = true by decide, decide_true, Bool.true_and] at hbm
              split at hbm
              · cases hbm
              · have hupd1 : bmUpdatePoly s.bits s.mod
                    (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0)
                    #[1] 1 (syn.getD 0 0) = #[1, syn.getD 0 0] := by
                  apply Array.ext
                  · simp [bmUpdatePoly]
                  · intro i hi1 _
                    simp only [bmUpdatePoly, Array.getElem_ofFn]
                    have hi : i = 0 ∨ i = 1 := by simp [bmUpdatePoly] at hi1; omega
                    rcases hi with rfl | rfl
                    · simp [Array.getD]
                    · simp only [Nat.le_refl, decide_true, Nat.sub_self, Array.size_singleton,
                        Nat.zero_lt_one, Bool.and_self, ↓reduceIte, Array.getD, show ¬(1 < 1) by omega,
                        ↓reduceDIte, UInt64.zero_xor]
                      exact hmul0
                change berlekampMasseyLoop s.bits s.mod syn maxCount 1 1
                  (bmUpdatePoly s.bits s.mod (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0) #[1] 1 (syn.getD 0 0))
                  #[1] (syn.getD 0 0) = some poly at hbm
                rw [hupd1] at hbm
                have hs1 : syn.getD 1 0 = gfSqr s.bits s.mod (syn.getD 0 0) :=
                  reconstructAllSyndromes_odd s.bits s.mod s.syndromes 0 (by omega)
                unfold berlekampMasseyLoop at hbm
                have hdisc1 : discrepancyLoop s.bits s.mod syn #[1, syn.getD 0 0] 1 1 (syn.getD 1 0) = 0 := by
                  simp only [discrepancyLoop, hs1, show (#[(1 : UInt64), syn.getD 0 0]).getD 1 0 = syn.getD 0 0 by rfl,
                    show 1 - 1 = 0 by rfl, gfSqr, UInt64.xor_self]
                simp only [show (#[(1 : UInt64), syn.getD 0 0]).size = 2 by rfl, show 2 - 1 = 1 by rfl,
                  hdisc1, beq_self_eq_true, ↓reduceIte] at hbm
                unfold berlekampMasseyLoop at hbm
                split at hbm
                · cases hbm; simp at hpoly_sz
                · cases hbm
          · omega
        have hs0_eq : syn.getD 0 0 = r1 ^^^ r2 := by
          have hs1 : syn.getD 1 0 = gfSqr s.bits s.mod (syn.getD 0 0) :=
            reconstructAllSyndromes_odd s.bits s.mod s.syndromes 0 (by omega)
          have hs3 : syn.getD 3 0 = gfSqr s.bits s.mod (syn.getD 1 0) :=
            reconstructAllSyndromes_odd s.bits s.mod s.syndromes 1 (by omega)
          have hsz4 : syn.size = (syn.size - 4) + 4 := by omega
          unfold berlekampMassey at hbm
          rw [hsz4] at hbm
          have hs0f : (syn.getD 0 0 == 0) = false := beq_false_of_ne hs0_ne
          have hinv1 : gfInv s.bits s.mod 1 = 1 := gfInv_one s.bits s.mod hf.1 hf.2.1
          have hmul0 : gfMul s.bits s.mod (syn.getD 0 0) 1 = syn.getD 0 0 := by
            rw [gfMul_one_right s.bits s.mod _ hf.1, hsynm 0]
          have hupd1 : bmUpdatePoly s.bits s.mod
              (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0)
              #[1] 1 (syn.getD 0 0) = #[1, syn.getD 0 0] := by
            apply Array.ext
            · simp [bmUpdatePoly]
            · intro i hi1 _
              simp only [bmUpdatePoly, Array.getElem_ofFn]
              have hi : i = 0 ∨ i = 1 := by simp [bmUpdatePoly] at hi1; omega
              rcases hi with rfl | rfl
              · simp [Array.getD]
              · simp only [Nat.le_refl, decide_true, Nat.sub_self, Array.size_singleton,
                  Nat.zero_lt_one, Bool.and_self, ↓reduceIte, Array.getD, show ¬(1 < 1) by omega,
                  ↓reduceDIte, UInt64.zero_xor]
                exact hmul0
          have hstep0 : berlekampMasseyLoop s.bits s.mod syn maxCount ((syn.size - 4) + 4) 0 #[1] #[1] 1 = some poly := hbm
          rw [show (syn.size - 4) + 4 = ((syn.size - 4) + 3) + 1 by omega] at hstep0
          unfold berlekampMasseyLoop at hstep0
          simp only [Array.size_singleton, Nat.sub_self, discrepancyLoop, hs0f, Bool.false_eq_true,
            ↓reduceIte, hinv1, hmul0, show (2 * 0 ≤ 0) = true by decide, decide_true, Bool.true_and] at hstep0
          split at hstep0
          · cases hstep0
          · change berlekampMasseyLoop s.bits s.mod syn maxCount ((syn.size - 4) + 3) 1
              (bmUpdatePoly s.bits s.mod (Array.ofFn fun (i : Fin (1 + 1)) => (#[(1 : UInt64)]).getD i.val 0) #[1] 1 (syn.getD 0 0))
              #[1] (syn.getD 0 0) = some poly at hstep0
            rw [hupd1, show (syn.size - 4) + 3 = ((syn.size - 4) + 2) + 1 by omega] at hstep0
            unfold berlekampMasseyLoop at hstep0
            have hdisc1 : discrepancyLoop s.bits s.mod syn #[1, syn.getD 0 0] 1 1 (syn.getD 1 0) = 0 := by
              simp only [discrepancyLoop, hs1, show (#[(1 : UInt64), syn.getD 0 0]).getD 1 0 = syn.getD 0 0 by rfl,
                show 1 - 1 = 0 by rfl, gfSqr, UInt64.xor_self]
            simp only [show (#[(1 : UInt64), syn.getD 0 0]).size = 2 by rfl, show 2 - 1 = 1 by rfl,
              hdisc1, beq_self_eq_true, ↓reduceIte] at hstep0
            rw [show (syn.size - 4) + 2 = ((syn.size - 4) + 1) + 1 by omega] at hstep0
            unfold berlekampMasseyLoop at hstep0
            simp only [show (#[(1 : UInt64), syn.getD 0 0]).size = 2 by rfl, show 2 - 1 = 1 by rfl] at hstep0
            let disc2 := discrepancyLoop s.bits s.mod syn #[1, syn.getD 0 0] 2 1 (syn.getD 2 0)
            by_cases hd2 : disc2 = 0
            · exfalso
              simp only [disc2, hd2, beq_self_eq_true, ↓reduceIte] at hstep0
              have hle_out : ∀ rem n out, 3 ≤ n →
                  berlekampMasseyLoop s.bits s.mod syn maxCount rem n #[1, syn.getD 0 0] #[1] (syn.getD 0 0) = some out →
                  out.size = 2 ∨ 4 ≤ out.size := by
                intro rem
                induction rem with
                | zero =>
                  intro n out _ hb
                  unfold berlekampMasseyLoop at hb
                  split at hb
                  · cases hb; left; rfl
                  · cases hb
                | succ r ih =>
                  intro n out hn3 hb
                  unfold berlekampMasseyLoop at hb
                  dsimp only at hb
                  split at hb
                  · exact ih (n + 1) out (by omega) hb
                  · split at hb
                    · cases hb
                    · right
                      have hsw : 2 * ((#[(1 : UInt64), syn.getD 0 0]).size - 1) ≤ n := by simp; omega
                      simp only [hsw, ↓reduceIte] at hb
                      have hmo := berlekampMasseyLoop_size_mono s.bits s.mod syn maxCount r (n + 1) _ #[1, syn.getD 0 0] _ out
                        (by simp [bmUpdatePoly]) (by simp) (by simp [bmUpdatePoly]) hb
                      simp only [bmUpdatePoly, Array.size_ofFn, Array.size_singleton,
                        show (#[(1 : UInt64), syn.getD 0 0]).size = 2 by rfl] at hmo
                      omega
              rcases hle_out ((syn.size - 4) + 1) 3 poly (Nat.le_refl 3) hstep0 with h2 | h4 <;>
                (simp only [List.length_cons, List.length_nil] at hpoly_sz; omega)
            · have hd2f : (disc2 == 0) = false := by simp [hd2]
              simp only [disc2, hd2f, Bool.false_eq_true, ↓reduceIte, Array.size_singleton, Nat.sub_self,
                show (2 * 1 ≤ 2) = true by decide, decide_true, Bool.true_and] at hstep0
              split at hstep0
              · cases hstep0
              · let fac2 := gfMul s.bits s.mod disc2 (gfInv s.bits s.mod (syn.getD 0 0))
                have hfac2m : fromUint64 s.bits fac2 = fac2 := gfMul_masked s.bits s.mod _ _ hf.1
                have hupd2 : bmUpdatePoly s.bits s.mod
                    (Array.ofFn fun (i : Fin (1 + 2)) => (#[(1 : UInt64), syn.getD 0 0]).getD i.val 0)
                    #[1] 2 fac2 = #[1, syn.getD 0 0, fac2] := by
                  apply Array.ext
                  · simp [bmUpdatePoly]
                  · intro i hi1 _
                    simp only [bmUpdatePoly, Array.getElem_ofFn]
                    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp [bmUpdatePoly] at hi1; omega
                    rcases hi with rfl | rfl | rfl
                    · simp [Array.getD]
                    · simp [Array.getD]
                    · simp only [Nat.le_refl, decide_true, Nat.sub_self, Array.size_singleton,
                        Nat.zero_lt_one, Bool.and_self, ↓reduceIte]
                      have hg20 : (#[(1 : UInt64), syn.getD 0 0]).getD 2 0 = 0 := rfl
                      have hg10 : (#[(1 : UInt64)]).getD 0 0 = 1 := rfl
                      rw [hg20, hg10, UInt64.zero_xor, gfMul_one_right s.bits s.mod fac2 hf.1, hfac2m]
                      rfl
                change berlekampMasseyLoop s.bits s.mod syn maxCount ((syn.size - 4) + 1) 3
                  (bmUpdatePoly s.bits s.mod (Array.ofFn fun (i : Fin (1 + 2)) => (#[(1 : UInt64), syn.getD 0 0]).getD i.val 0) #[1] 2 fac2)
                  #[1, syn.getD 0 0] disc2 = some poly at hstep0
                rw [hupd2] at hstep0
                unfold berlekampMasseyLoop at hstep0
                have hdisc3 : discrepancyLoop s.bits s.mod syn #[1, syn.getD 0 0, fac2] 3 2 (syn.getD 3 0) = 0 := by
                  simp only [discrepancyLoop, show (#[(1 : UInt64), syn.getD 0 0, fac2]).getD 1 0 = syn.getD 0 0 by rfl,
                    show (#[(1 : UInt64), syn.getD 0 0, fac2]).getD 2 0 = fac2 by rfl,
                    show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl]
                  have hd2_eq : disc2 = syn.getD 2 0 ^^^ gfMul s.bits s.mod (syn.getD 1 0) (syn.getD 0 0) := by
                    simp [disc2, discrepancyLoop, Array.getD]
                  have hs2_eq : syn.getD 2 0 = disc2 ^^^ gfMul s.bits s.mod (syn.getD 1 0) (syn.getD 0 0) := by
                    rw [hd2_eq, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
                  have hfac_mul : gfMul s.bits s.mod fac2 (syn.getD 0 0) = disc2 := by
                    unfold fac2
                    rw [gfMul_assoc s.bits s.mod _ _ _ hf.1,
                      gfMul_inv_left s.bits s.mod (syn.getD 0 0) hf (hsynm 0) hs0_ne,
                      gfMul_one_right s.bits s.mod disc2 hf.1]
                    rw [hd2_eq, fromUint64_xor, hsynm 2]
                    unfold fromUint64
                    rw [gfMul_masked s.bits s.mod _ _ hf.1]
                  have hmul_s2 : gfMul s.bits s.mod (syn.getD 2 0) (syn.getD 0 0) =
                      gfMul s.bits s.mod (syn.getD 1 0) fac2 ^^^ syn.getD 3 0 := by
                    rw [hs2_eq, gfMul_xor_left s.bits s.mod _ _ _ hf.1]
                    have ht1 : gfMul s.bits s.mod disc2 (syn.getD 0 0) = gfMul s.bits s.mod (syn.getD 1 0) fac2 := by
                      rw [← hfac_mul, gfMul_assoc s.bits s.mod fac2 (syn.getD 0 0) (syn.getD 0 0) hf.1,
                        gfMul_comm s.bits s.mod fac2 _ hf.1]
                      change gfMul s.bits s.mod (gfSqr s.bits s.mod (syn.getD 0 0)) fac2 = _
                      rw [← hs1]
                    have ht2 : gfMul s.bits s.mod (gfMul s.bits s.mod (syn.getD 1 0) (syn.getD 0 0)) (syn.getD 0 0) = syn.getD 3 0 := by
                      rw [gfMul_assoc s.bits s.mod _ _ _ hf.1]
                      change gfMul s.bits s.mod (syn.getD 1 0) (gfSqr s.bits s.mod (syn.getD 0 0)) = syn.getD 3 0
                      rw [← hs1, hs3]
                      rfl
                    rw [ht1, ht2]
                  rw [hmul_s2]
                  calc (syn.getD 3 0 ^^^ gfMul s.bits s.mod (syn.getD 1 0) fac2) ^^^
                        (gfMul s.bits s.mod (syn.getD 1 0) fac2 ^^^ syn.getD 3 0)
                      = (syn.getD 3 0 ^^^ gfMul s.bits s.mod (syn.getD 1 0) fac2) ^^^
                        (syn.getD 3 0 ^^^ gfMul s.bits s.mod (syn.getD 1 0) fac2) := by rw [UInt64.xor_comm (gfMul s.bits s.mod (syn.getD 1 0) fac2)]
                    _ = 0 := UInt64.xor_self
                simp only [show (#[(1 : UInt64), syn.getD 0 0, fac2]).size = 3 by rfl, show 3 - 1 = 2 by rfl,
                  hdisc3, beq_self_eq_true, ↓reduceIte] at hstep0
                have hpoly_eq3 := berlekampMasseyLoop_skip_ge s.bits s.mod syn maxCount (syn.size - 4) 4
                  #[1, syn.getD 0 0, fac2] #[1, syn.getD 0 0] disc2 poly
                  (by simp) (by simp) (by simp) (by simp) hstep0 (by simpa using hpoly_sz)
                have hg1 := congrArg (fun a => a.getD 1 0) (hpoly_val.symm.trans hpoly_eq3)
                exact hg1.symm
        have hr12_ne : r1 ≠ r2 := by
          intro heq
          subst heq
          rw [UInt64.xor_self] at hs0_eq
          exact hs0_ne hs0_eq
        refine ⟨by simp [hr12_ne], ?_⟩
        have hsyn_rec2 : ∀ j, 2 ≤ j → j < syn.size →
            syn.getD j 0 = gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2) ^^^
                           gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2) := by
          intro j hj2 hjlt
          have hl := hlfsr j hj2 hjlt
          rw [← hpoly_eq, hpoly_val] at hl
          simp only [List.length_cons, List.length_nil, show 0 + 1 + 1 = 2 by rfl, discrepancyLoop,
            show (#[(1 : UInt64), r1 ^^^ r2, gfMul s.bits s.mod r1 r2]).getD 1 0 = r1 ^^^ r2 by rfl,
            show (#[(1 : UInt64), r1 ^^^ r2, gfMul s.bits s.mod r1 r2]).getD 2 0 = gfMul s.bits s.mod r1 r2 by rfl] at hl
          have hre : ((syn.getD j 0 ^^^ gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2)) ^^^
                gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2)) ^^^
              (gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2) ^^^
                gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2)) = syn.getD j 0 := by
            calc ((syn.getD j 0 ^^^ gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2)) ^^^
                    gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2)) ^^^
                  (gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2) ^^^
                    gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2))
                = (syn.getD j 0 ^^^ gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2)) ^^^
                  (gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2) ^^^
                    (gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2) ^^^
                      gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2))) := UInt64.xor_assoc _ _ _
              _ = (syn.getD j 0 ^^^ gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2)) ^^^
                  gfMul s.bits s.mod (syn.getD (j - 2) 0) (gfMul s.bits s.mod r1 r2) := by
                    rw [← UInt64.xor_assoc (gfMul s.bits s.mod (syn.getD (j - 1) 0) (r1 ^^^ r2)),
                      UInt64.xor_self, UInt64.zero_xor]
              _ = syn.getD j 0 := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
          rw [← hre, hl, UInt64.zero_xor]
        have hsyn_pow2 : ∀ j, j < syn.size → syn.getD j 0 = gfPow s.bits s.mod r1 (j + 1) ^^^ gfPow s.bits s.mod r2 (j + 1) := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j ih =>
            intro hj
            cases j with
            | zero =>
              rw [hs0_eq, gfPow_one s.bits s.mod r1 hf.1, gfPow_one s.bits s.mod r2 hf.1, hr1m, hr2m]
            | succ j1 =>
              cases j1 with
              | zero =>
                rw [reconstructAllSyndromes_odd s.bits s.mod s.syndromes 0 (by omega), hs0_eq,
                  gfSqr_xor s.bits s.mod r1 r2 hf.1, gfPow_two s.bits s.mod r1 hf.1, gfPow_two s.bits s.mod r2 hf.1]
              | succ j2 =>
                rw [hsyn_rec2 (j2 + 2) (by omega) hj,
                  show j2 + 2 - 1 = j2 + 1 by omega, show j2 + 2 - 2 = j2 by omega,
                  ih (j2 + 1) (by omega) (by omega), ih j2 (by omega) (by omega)]
                rw [gfMul_xor_left s.bits s.mod _ _ (r1 ^^^ r2) hf.1,
                  gfMul_xor_left s.bits s.mod _ _ (gfMul s.bits s.mod r1 r2) hf.1]
                have hstep_z : ∀ z : UInt64, fromUint64 s.bits z = z →
                    gfSqr s.bits s.mod z ^^^ gfMul s.bits s.mod z (r1 ^^^ r2) ^^^ gfMul s.bits s.mod r1 r2 = 0 →
                    gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 2)) (r1 ^^^ r2) ^^^
                    gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 1)) (gfMul s.bits s.mod r1 r2) =
                    gfPow s.bits s.mod z (j2 + 3) := by
                  intro z _ hz
                  have h1 : gfPow s.bits s.mod z (j2 + 3) = gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 1)) (gfSqr s.bits s.mod z) := by
                    rw [show j2 + 3 = (j2 + 1) + 2 by omega, gfPow_add s.bits s.mod z hf.1, gfPow_two s.bits s.mod z hf.1]
                  have h2 : gfPow s.bits s.mod z (j2 + 2) = gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 1)) z := rfl
                  have h0 : gfPow s.bits s.mod z (j2 + 3) ^^^
                      (gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 2)) (r1 ^^^ r2) ^^^
                       gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 1)) (gfMul s.bits s.mod r1 r2)) = 0 := by
                    rw [h1, h2, gfMul_assoc s.bits s.mod _ z (r1 ^^^ r2) hf.1,
                      ← gfMul_xor_right, ← gfMul_xor_right, ← UInt64.xor_assoc, hz, gfMul_zero_right]
                  calc gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 2)) (r1 ^^^ r2) ^^^
                        gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 1)) (gfMul s.bits s.mod r1 r2)
                      = 0 ^^^ (gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 2)) (r1 ^^^ r2) ^^^
                        gfMul s.bits s.mod (gfPow s.bits s.mod z (j2 + 1)) (gfMul s.bits s.mod r1 r2)) := UInt64.zero_xor.symm
                    _ = gfPow s.bits s.mod z (j2 + 3) := by
                        rw [← h0, UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
                have hz1 : gfSqr s.bits s.mod r1 ^^^ gfMul s.bits s.mod r1 (r1 ^^^ r2) ^^^ gfMul s.bits s.mod r1 r2 = 0 := by
                  rw [gfMul_xor_right]; unfold gfSqr
                  rw [← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor, UInt64.xor_self]
                have hz2 : gfSqr s.bits s.mod r2 ^^^ gfMul s.bits s.mod r2 (r1 ^^^ r2) ^^^ gfMul s.bits s.mod r1 r2 = 0 := by
                  rw [gfMul_xor_right, gfMul_comm s.bits s.mod r2 r1 hf.1]; unfold gfSqr
                  rw [UInt64.xor_comm (gfMul s.bits s.mod r1 r2), ← UInt64.xor_assoc, UInt64.xor_self,
                    UInt64.zero_xor, UInt64.xor_self]
                have hswap4 : ∀ a b c d : UInt64, (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
                  intro a b c d
                  calc (a ^^^ b) ^^^ (c ^^^ d)
                      = a ^^^ (b ^^^ (c ^^^ d)) := UInt64.xor_assoc _ _ _
                    _ = a ^^^ ((b ^^^ c) ^^^ d) := by rw [UInt64.xor_assoc]
                    _ = a ^^^ ((c ^^^ b) ^^^ d) := by rw [UInt64.xor_comm b c]
                    _ = a ^^^ (c ^^^ (b ^^^ d)) := by rw [UInt64.xor_assoc]
                    _ = (a ^^^ c) ^^^ (b ^^^ d) := (UInt64.xor_assoc _ _ _).symm
                rw [hswap4, hstep_z r1 hr1m hz1, hstep_z r2 hr2m hz2]
        have hmerge : fromElements s.bits s.mod s.syndromes.size [r1, r2] =
            { bits := s.bits, mod := s.mod,
              syndromes := xorArrays (addUint64 (emptySketch s.bits s.mod s.syndromes.size) r1).syndromes
                                     (addUint64 (emptySketch s.bits s.mod s.syndromes.size) r2).syndromes } := by
          have hm := merge_fromElements_hom s.bits s.mod s.syndromes.size [r1] [r2]
          simp only [List.singleton_append] at hm
          unfold merge at hm
          simp only [fromElements, emptySketch, List.foldl_cons, List.foldl_nil, addUint64,
            bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
          exact hm.symm
        have hsyn_pow2_final : ∀ i, i < s.syndromes.size →
            (reconstructAllSyndromes s.bits s.mod s.syndromes).getD (2 * i) 0 =
              gfPow s.bits s.mod r1 (2 * i + 1) ^^^ gfPow s.bits s.mod r2 (2 * i + 1) :=
          fun i hi => hsyn_pow2 (2 * i) (by rw [hsyn_sz]; omega)
        rw [hmerge]
        cases s with | mk bits mod syndromes =>
        dsimp only at *
        congr 1
        have hsz1 : (addUint64 (emptySketch bits mod syndromes.size) r1).syndromes.size = syndromes.size := by
          simp [addUint64, emptySketch, addToOddSyndromes_size]
        have hsz2 : (addUint64 (emptySketch bits mod syndromes.size) r2).syndromes.size = syndromes.size := by
          simp [addUint64, emptySketch, addToOddSyndromes_size]
        apply Array.ext
        · simp [xorArrays, hsz1, hsz2]
        · intro i hi1 hi2
          rw [← getD_of_lt _ i hi1, getD_xorArrays _ _ i (by omega),
            ← getD_of_lt syndromes i hi2, ← reconstructAllSyndromes_even bits mod syndromes i hi2,
            hsyn_pow2_final i hi2]
          rw [addUint64_empty_getElem bits mod r1 hf.1 syndromes.size i hi2,
            addUint64_empty_getElem bits mod r2 hf.1 syndromes.size i hi2]

theorem decode_two_elements_roundtrip (bits : Nat) (mod x y : UInt64) (cap maxCount : Nat)
    (hf : IsField bits mod) (hcap : 2 ≤ cap) (hmax : 2 ≤ maxCount)
    (hx : fromUint64 bits x = x) (hy : fromUint64 bits y = y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y) :
    ∃ roots, decode (fromElements bits mod cap [x, y]) maxCount = some roots ∧
      (roots = [x, y] ∨ roots = [y, x]) ∧
      fromElements bits mod cap roots = fromElements bits mod cap [x, y] := by
  have he1_ne : x ^^^ y ≠ 0 := by
    intro h0
    apply hxy
    calc x = (x ^^^ y) ^^^ y := by rw [UInt64.xor_assoc, UInt64.xor_self, UInt64.xor_zero]
      _ = 0 ^^^ y := by rw [h0]
      _ = y := UInt64.zero_xor
  have he1m : fromUint64 bits (x ^^^ y) = x ^^^ y := by rw [fromUint64_xor, hx, hy]
  let invE1 := gfInv bits mod (x ^^^ y)
  let t := gfMul bits mod x invE1
  have htm : fromUint64 bits t = t := gfMul_masked bits mod x invE1 hf.1
  have hquad_eq : gfSqr bits mod t ^^^ t =
      gfMul bits mod (gfMul bits mod x y) (gfSqr bits mod invE1) := by
    have hmul_t : gfSqr bits mod t ^^^ t = gfMul bits mod t (t ^^^ 1) := by
      rw [gfMul_xor_right, gfMul_one_right bits mod t hf.1, htm]
      rfl
    have ht1 : t ^^^ 1 = gfMul bits mod y invE1 := by
      have h1 : gfMul bits mod (x ^^^ y) invE1 = 1 :=
        gfMul_inv_right bits mod (x ^^^ y) hf he1m he1_ne
      rw [gfMul_xor_left bits mod x y invE1 hf.1] at h1
      calc t ^^^ 1 = t ^^^ (t ^^^ gfMul bits mod y invE1) := by rw [← h1]
        _ = (t ^^^ t) ^^^ gfMul bits mod y invE1 := (UInt64.xor_assoc _ _ _).symm
        _ = gfMul bits mod y invE1 := by rw [UInt64.xor_self, UInt64.zero_xor]
    rw [hmul_t, ht1]
    unfold t gfSqr
    calc gfMul bits mod (gfMul bits mod x invE1) (gfMul bits mod y invE1)
        = gfMul bits mod x (gfMul bits mod invE1 (gfMul bits mod y invE1)) := gfMul_assoc bits mod _ _ _ hf.1
      _ = gfMul bits mod x (gfMul bits mod (gfMul bits mod y invE1) invE1) := by rw [gfMul_comm bits mod invE1 _ hf.1]
      _ = gfMul bits mod x (gfMul bits mod y (gfMul bits mod invE1 invE1)) := by rw [gfMul_assoc bits mod y invE1 invE1 hf.1]
      _ = gfMul bits mod (gfMul bits mod x y) (gfMul bits mod invE1 invE1) := (gfMul_assoc bits mod x y _ hf.1).symm
  obtain ⟨q, hqrt, _, _⟩ := gfQrt_complete bits mod t hf htm
  rw [hquad_eq] at hqrt
  change gfQrt bits mod (gfMul bits mod (gfMul bits mod x y) (gfSqr bits mod (gfInv bits mod (x ^^^ y)))) = some q at hqrt
  have hmerge : fromElements bits mod cap [x, y] =
      { bits, mod, syndromes := xorArrays (addUint64 (emptySketch bits mod cap) x).syndromes
                                          (addUint64 (emptySketch bits mod cap) y).syndromes } := by
    have hm := merge_fromElements_hom bits mod cap [x] [y]
    simp only [List.singleton_append] at hm
    unfold merge at hm
    simp only [fromElements, emptySketch, List.foldl_cons, List.foldl_nil, addUint64,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hm
    exact hm.symm
  let syn := reconstructAllSyndromes bits mod (fromElements bits mod cap [x, y]).syndromes
  have hsyn_sz : syn.size = 2 * cap := by
    simp [syn, reconstructAllSyndromes_size, fromElements_size]
  have hsyn_get : ∀ j, j < syn.size → syn.getD j 0 = gfPow bits mod x (j + 1) ^^^ gfPow bits mod y (j + 1) := by
    intro j hj
    have hszx : (addUint64 (emptySketch bits mod cap) x).syndromes.size = cap := by
      simp [addUint64, emptySketch, addToOddSyndromes_size]
    have hszy : (addUint64 (emptySketch bits mod cap) y).syndromes.size = cap := by
      simp [addUint64, emptySketch, addToOddSyndromes_size]
    have hre : syn = xorArrays (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) x).syndromes)
                               (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) y).syndromes) := by
      unfold syn
      rw [hmerge]
      exact reconstructAllSyndromes_xor bits mod hf.1 _ _ (by omega)
    rw [hre, getD_xorArrays _ _ j (by simp [reconstructAllSyndromes_size, hszx, hszy])]
    have hrx : (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) x).syndromes).getD j 0 =
        gfPow bits mod x (j + 1) := by
      unfold reconstructAllSyndromes
      rw [hszx]
      exact reconstructAllSyndromes_singleton_getD bits mod x hf.1 cap cap 0
        (Array.replicate (cap * 2) 0) (by omega) (by simp [Nat.mul_comm])
        (fun k hk => by omega) j (by omega)
    have hry : (reconstructAllSyndromes bits mod (addUint64 (emptySketch bits mod cap) y).syndromes).getD j 0 =
        gfPow bits mod y (j + 1) := by
      unfold reconstructAllSyndromes
      rw [hszy]
      exact reconstructAllSyndromes_singleton_getD bits mod y hf.1 cap cap 0
        (Array.replicate (cap * 2) 0) (by omega) (by simp [Nat.mul_comm])
        (fun k hk => by omega) j (by omega)
    rw [hrx, hry]
  have hbm : berlekampMassey bits mod syn maxCount = some #[1, x ^^^ y, gfMul bits mod x y] :=
    berlekampMassey_pair bits mod x y hf hx hy hx0 hy0 hxy syn maxCount (by omega) hmax hsyn_get
  have hrev : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).reverse = #[gfMul bits mod x y, x ^^^ y, 1] := by
    apply Array.toList_inj.mp
    simp
  have hrec : recFindRoots bits mod bits #[gfMul bits mod x y, x ^^^ y, 1] false 1 =
      some [gfMul bits mod q (x ^^^ y), gfMul bits mod q (x ^^^ y) ^^^ (x ^^^ y)] := by
    unfold recFindRoots
    have hsz3 : (#[gfMul bits mod x y, x ^^^ y, (1 : UInt64)]).size = 3 := rfl
    have hg0 : (#[gfMul bits mod x y, x ^^^ y, (1 : UInt64)]).getD 0 0 = gfMul bits mod x y := rfl
    have hg1 : (#[gfMul bits mod x y, x ^^^ y, (1 : UInt64)]).getD 1 0 = x ^^^ y := rfl
    have he1f : (x ^^^ y == 0) = false := by simp [he1_ne]
    simp [hsz3, hg0, hg1, he1f, hqrt]
  have hfr : findRoots bits mod #[gfMul bits mod x y, x ^^^ y, 1] 1 =
      some [gfMul bits mod q (x ^^^ y), gfMul bits mod q (x ^^^ y) ^^^ (x ^^^ y)] := by
    unfold findRoots
    have h10 : ((1 : UInt64) == 0) = false := by decide
    simp [h10, hrec]
  have hdec : decode (fromElements bits mod cap [x, y]) maxCount =
      some [gfMul bits mod q (x ^^^ y), gfMul bits mod q (x ^^^ y) ^^^ (x ^^^ y)] := by
    unfold decode
    have hbits_eq : (fromElements bits mod cap [x, y]).bits = bits := (fromElements_bits_mod bits mod cap [x, y]).1
    have hmod_eq : (fromElements bits mod cap [x, y]).mod = mod := (fromElements_bits_mod bits mod cap [x, y]).2
    rw [hbits_eq, hmod_eq]
    change (match berlekampMassey bits mod syn maxCount with
      | none => none
      | some poly =>
        if (poly.size == 0) = true then none
        else if (poly.size == 1) = true then some []
        else if poly.size > 1 + maxCount then none
        else match findRoots bits mod poly.reverse 1 with
          | none => none
          | some roots => if roots.isEmpty = true then none else some roots) = _
    rw [hbm]
    have hsz3 : (#[(1 : UInt64), x ^^^ y, gfMul bits mod x y]).size = 3 := rfl
    have hnotgt : ¬(3 > 1 + maxCount) := by omega
    simp [hsz3, hnotgt, hrev, hfr]
  have hex := decode_two_elements_exact bits mod x y cap maxCount _ hf hcap hmax hx hy hx0 hy0 hxy hdec
  exact ⟨_, hdec, hex.1, hex.2⟩

theorem decode_merge_two_diff (bits : Nat) (mod x y : UInt64) (cap maxCount : Nat)
    (common : List UInt64) (sm : Sketch)
    (hf : IsField bits mod) (hcap : 2 ≤ cap) (hmax : 2 ≤ maxCount)
    (hx : fromUint64 bits x = x) (hy : fromUint64 bits y = y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hxy : x ≠ y)
    (hmerge : merge (fromElements bits mod cap (common ++ [x, y])) (fromElements bits mod cap common) = some sm) :
    ∃ roots, decode sm maxCount = some roots ∧ (roots = [x, y] ∨ roots = [y, x]) := by
  rw [merge_fromElements_common_cancel] at hmerge
  cases hmerge
  obtain ⟨roots, hdec, hpair, _⟩ :=
    decode_two_elements_roundtrip bits mod x y cap maxCount hf hcap hmax hx hy hx0 hy0 hxy
  exact ⟨roots, hdec, hpair⟩

end Minisketch
