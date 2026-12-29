import Rolling.Bits

namespace RollingSlots

open RollingCore RollingBits

def slot (d : Array UInt64) (w b : Nat) : Nat :=
  (if bitAt (d.getD (2 * w) 0) b then 1 else 0) + (if bitAt (d.getD (2 * w + 1) 0) b then 2 else 0)

theorem getD_set (d : Array UInt64) (i j : Nat) (v : UInt64) :
    (d.setIfInBounds i v).getD j 0 = if i = j ∧ i < d.size then v else d.getD j 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : i < d.size
    · simp [h2]
    · simp [h2]
  · simp [h1]

theorem lo_eq (pos : UInt32) : (pos &&& ~~~1).toNat = 2 * (pos.toNat / 2) := by
  rw [UInt32.toNat_and, show (~~~(1 : UInt32)).toNat = (2 ^ 31 - 1) * 2 ^ 1 from rfl]
  have hx := pos.toNat_lt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one,
    show 2 * (pos.toNat / 2) = pos.toNat / 2 ^ 1 * 2 ^ 1 by omega, Nat.testBit_mul_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h1 : 1 ≤ i
  · by_cases h2 : i - 1 < 31
    · simp only [h1, h2, decide_true, Bool.true_and, Bool.and_true]
      congr 1
      omega
    · have : pos.toNat.testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      have e : i - 1 + 1 = i := by omega
      simp [h2, e, this]
  · simp [h1]

theorem hi_eq (pos : UInt32) : (pos ||| 1).toNat = 2 * (pos.toNat / 2) + 1 := by
  rw [UInt32.toNat_or, show (1 : UInt32).toNat = 1 from rfl]
  rw [show 2 * (pos.toNat / 2) + 1 = 2 ^ 1 * (pos.toNat / 2) + 1 by omega,
    Nat.two_pow_add_eq_or_of_lt (show 1 < 2 ^ 1 by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_two_pow_mul]
  rcases i with _ | i
  · simp
  · simp [Nat.testBit_succ]

theorem fastRange_lt (h n : UInt32) (hn : 0 < n.toNat) : (FastRange32 h n).toNat < n.toNat := by
  unfold FastRange32
  have hh := h.toNat_lt
  have hn' := n.toNat_lt
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, UInt64.toNat_mul, UInt32.toNat_toUInt64,
    UInt32.toNat_toUInt64]
  simp only [show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hp : h.toNat * n.toNat < 2 ^ 64 := by
    calc h.toNat * n.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hh hn'
      _ = 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt hp]
  have hq : h.toNat * n.toNat / 2 ^ 32 < n.toNat := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left hh hn
  omega

theorem shr_and_one (x : UInt64) (bit : Nat) (hbit : bit < 64) :
    (((x >>> bit.toUInt64) &&& 1) != 0) = bitAt x bit := by
  have e : (bit.toUInt64.toBitVec % 64).toNat = bit := by
    rw [BitVec.toNat_umod]
    simp only [Nat.toUInt64, UInt64.toBitVec_ofNat', BitVec.toNat_ofNat]
    simp only [show (64 : BitVec 64).toNat = 64 from rfl]
    omega
  cases hb : bitAt x bit
  · simp only [bne_eq_false_iff_eq]
    apply Classical.byContradiction
    intro hne
    obtain ⟨b, hb64, hbb⟩ := (toNat_ne_zero_iff _).mp hne
    rw [bitAt_and, bitAt_one _ hb64] at hbb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbb
    obtain ⟨h1, h2⟩ := hbb
    subst h2
    simp only [bitAt, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, e,
      Nat.add_zero] at h1
    simp only [bitAt] at hb
    rw [hb] at h1
    cases h1
  · simp only [bne_iff_ne, ne_eq]
    intro hz
    have : bitAt ((x >>> bit.toUInt64) &&& 1) 0 = true := by
      rw [bitAt_and, bitAt_one _ (by omega)]
      simp only [bitAt, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, e,
        Nat.add_zero, decide_true, Bool.and_true]
      exact hb
    rw [hz] at this
    simp [bitAt] at this

theorem slot_ne_zero (d : Array UInt64) (w b : Nat) :
    slot d w b ≠ 0 ↔ (bitAt (d.getD (2 * w) 0) b || bitAt (d.getD (2 * w + 1) 0) b) = true := by
  unfold slot
  cases bitAt (d.getD (2 * w) 0) b <;> cases bitAt (d.getD (2 * w + 1) 0) b <;> simp

def bpos (h : UInt32) : Nat := (h &&& 0x3F).toNat

theorem bpos_lt (h : UInt32) : bpos h < 64 := by
  unfold bpos
  rw [UInt32.toNat_and]
  have := Nat.and_le_right (n := h.toNat) (m := (0x3F : UInt32).toNat)
  simp only [show (0x3F : UInt32).toNat = 63 from rfl] at this ⊢
  omega

def wpos (h : UInt32) (size : Nat) : Nat := (FastRange32 h (UInt32.ofNat size)).toNat / 2

theorem wpos_lt (h : UInt32) (size : Nat) (hs : 0 < size) (he : size % 2 = 0) (hl : size < 2 ^ 32) :
    2 * wpos h size + 1 < size := by
  unfold wpos
  have := fastRange_lt h (UInt32.ofNat size) (by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hl]; exact hs)
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hl] at this
  omega

theorem contains_iff (f : CRollingBloomFilter) (vKey : List UInt8) :
    f.contains vKey = true ↔ ∀ n < f.nHashFuncs.toNat,
      slot f.data (wpos (RollingBloomHash n f.nTweak vKey) f.data.size) (bpos (RollingBloomHash n f.nTweak vKey)) ≠ 0 := by
  unfold CRollingBloomFilter.contains
  simp only [List.all_eq_true, List.mem_range]
  apply forall_congr'
  intro n
  apply imp_congr_right
  intro _
  rw [slot_ne_zero]
  generalize RollingBloomHash n f.nTweak vKey = h
  have hb := bpos_lt h
  unfold bpos at hb
  rw [shr_and_one _ _ hb, bitAt_or, lo_eq, hi_eq]
  rfl

theorem gen_bits (g : Nat) (hg1 : 1 ≤ g) (hg3 : g ≤ 3) :
    (if decide (g % 2 = 1) = true then 1 else 0) + (if decide (g / 2 = 1) = true then 2 else 0) = g := by
  rcases g with _ | _ | _ | _ | g <;> simp_all

theorem slot_setBit (d : Array UInt64) (pos : UInt32) (bit : Nat) (g : Int) (hpos : pos.toNat < d.size)
    (he : d.size % 2 = 0) (hbit : bit < 64) (hg1 : 1 ≤ g) (hg3 : g ≤ 3) (w b : Nat) (hb : b < 64) :
    slot (setBit d pos bit g) w b = if w = pos.toNat / 2 ∧ b = bit then g.toNat else slot d w b := by
  have hlo : 2 * (pos.toNat / 2) < d.size := by omega
  have hhi : 2 * (pos.toNat / 2) + 1 < d.size := by omega
  unfold setBit slot
  simp only [lo_eq, hi_eq]
  simp only [getD_set, Array.size_setIfInBounds]
  by_cases hw : w = pos.toNat / 2
  · subst hw
    simp only [true_and, hlo, hhi, and_self, ite_true,
      show ¬ (2 * (pos.toNat / 2) = 2 * (pos.toNat / 2) + 1) by omega,
      show ¬ (2 * (pos.toNat / 2) + 1 = 2 * (pos.toNat / 2)) by omega, false_and, ite_false]
    rw [bitAt_update _ _ _ _ hbit hb (by omega), bitAt_update _ _ _ _ hbit hb (by omega)]
    by_cases hbb : b = bit
    · simp only [hbb, ite_true]
      exact gen_bits g.toNat (by omega) (by omega)
    · simp [hbb]
  · have h1 : ¬ (2 * (pos.toNat / 2) = 2 * w) := by omega
    have h2 : ¬ (2 * (pos.toNat / 2) + 1 = 2 * w + 1) := by omega
    have h3 : ¬ (2 * (pos.toNat / 2) = 2 * w + 1) := by omega
    have h4 : ¬ (2 * (pos.toNat / 2) + 1 = 2 * w) := by omega
    simp [h1, h3, h4, hw]

def wipeWord1 (d : Array UInt64) (m1 m2 : UInt64) (w : Nat) : UInt64 :=
  d.getD (2 * w) 0 &&& ((d.getD (2 * w) 0 ^^^ m1) ||| (d.getD (2 * w + 1) 0 ^^^ m2))

def wipeWord2 (d : Array UInt64) (m1 m2 : UInt64) (w : Nat) : UInt64 :=
  d.getD (2 * w + 1) 0 &&& ((d.getD (2 * w) 0 ^^^ m1) ||| (d.getD (2 * w + 1) 0 ^^^ m2))

def wipeStep (m1 m2 : UInt64) (data : Array UInt64) (j : Nat) : Array UInt64 :=
  let p := 2 * j
  let p1 := data.getD p 0
  let p2 := data.getD (p + 1) 0
  let mask := (p1 ^^^ m1) ||| (p2 ^^^ m2)
  let data := data.setIfInBounds p (p1 &&& mask)
  data.setIfInBounds (p + 1) (p2 &&& mask)

theorem wipe_eq (d : Array UInt64) (m1 m2 : UInt64) :
    wipe d m1 m2 = (List.range ((d.size + 1) / 2)).foldl (wipeStep m1 m2) d := rfl

theorem wipeStep_size (m1 m2 : UInt64) (d : Array UInt64) (j : Nat) : (wipeStep m1 m2 d j).size = d.size := by
  simp [wipeStep]

theorem wipe_fold (d : Array UInt64) (m1 m2 : UInt64) (he : d.size % 2 = 0) :
    ∀ k, k ≤ d.size / 2 →
      ((List.range k).foldl (wipeStep m1 m2) d).size = d.size ∧
      ∀ i < d.size, ((List.range k).foldl (wipeStep m1 m2) d).getD i 0 =
        if i / 2 < k then (if i % 2 = 0 then wipeWord1 d m1 m2 (i / 2) else wipeWord2 d m1 m2 (i / 2))
        else d.getD i 0
  | 0, _ => ⟨rfl, fun i _ => by simp⟩
  | k + 1, hk => by
    obtain ⟨hs, hg⟩ := wipe_fold d m1 m2 he k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hD : (List.range k).foldl (wipeStep m1 m2) d = D at hs hg
    have g1 : D.getD (2 * k) 0 = d.getD (2 * k) 0 := by
      rw [hg _ (by omega), ite_eq_right (by omega)]
    have g2 : D.getD (2 * k + 1) 0 = d.getD (2 * k + 1) 0 := by
      rw [hg _ (by omega), ite_eq_right (by omega)]
    refine ⟨by rw [wipeStep_size, hs], ?_⟩
    intro i hi
    unfold wipeStep
    simp only [getD_set, Array.size_setIfInBounds, g1, g2, hs]
    by_cases h1 : 2 * k + 1 = i
    · subst h1
      simp only [true_and, show 2 * k + 1 < d.size by omega, ite_true,
        show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, show k < k + 1 by omega,
        show ¬ ((1 : Nat) = 0) by omega, ite_false]
      rfl
    · by_cases h2 : 2 * k = i
      · subst h2
        simp only [h1, false_and, ite_false, true_and, show 2 * k < d.size by omega, ite_true,
          show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega, show k < k + 1 by omega]
        rfl
      · simp only [h1, h2, false_and, ite_false]
        rw [hg i hi]
        have : i / 2 ≠ k := by omega
        by_cases h3 : i / 2 < k
        · simp [h3, show i / 2 < k + 1 by omega]
        · simp [h3, show ¬ (i / 2 < k + 1) by omega]

theorem slot_wipe (d : Array UInt64) (g : Nat) (hg1 : 1 ≤ g) (hg3 : g ≤ 3) (he : d.size % 2 = 0)
    (w b : Nat) (hw : 2 * w + 1 < d.size) (hb : b < 64) :
    slot (wipe d (0 - UInt64.ofNat (g % 2)) (0 - UInt64.ofNat (g / 2))) w b =
      if slot d w b = g then 0 else slot d w b := by
  rw [wipe_eq, show (d.size + 1) / 2 = d.size / 2 by omega]
  obtain ⟨_, hg⟩ := wipe_fold d (0 - UInt64.ofNat (g % 2)) (0 - UInt64.ofNat (g / 2)) he (d.size / 2) (Nat.le_refl _)
  have e1 := hg (2 * w) (by omega)
  rw [show 2 * w / 2 = w by omega, ite_eq_left (show w < d.size / 2 by omega),
    ite_eq_left (show (2 * w) % 2 = 0 by omega)] at e1
  have e2 := hg (2 * w + 1) (by omega)
  rw [show (2 * w + 1) / 2 = w by omega, ite_eq_left (show w < d.size / 2 by omega),
    ite_eq_right (show ¬ ((2 * w + 1) % 2 = 0) by omega)] at e2
  unfold slot
  rw [e1, e2]
  unfold wipeWord1 wipeWord2
  simp only [bitAt_and, bitAt_or, bitAt_xor, bitAt_mask _ _ (Nat.mod_lt _ (by omega)) hb,
    bitAt_mask _ _ (show g / 2 < 2 by omega) hb]
  rcases g with _ | _ | _ | _ | g
  · omega
  · cases bitAt (d.getD (2 * w) 0) b <;> cases bitAt (d.getD (2 * w + 1) 0) b <;> simp
  · cases bitAt (d.getD (2 * w) 0) b <;> cases bitAt (d.getD (2 * w + 1) 0) b <;> simp
  · cases bitAt (d.getD (2 * w) 0) b <;> cases bitAt (d.getD (2 * w + 1) 0) b <;> simp
  · omega

theorem wipe_size (d : Array UInt64) (m1 m2 : UInt64) (he : d.size % 2 = 0) : (wipe d m1 m2).size = d.size := by
  rw [wipe_eq, show (d.size + 1) / 2 = d.size / 2 by omega]
  exact (wipe_fold d m1 m2 he (d.size / 2) (Nat.le_refl _)).1

end RollingSlots
