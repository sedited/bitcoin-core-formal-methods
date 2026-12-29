import Rolling.Window

namespace RollingGuarantee

open RollingCore RollingBits RollingSlots RollingWindow

def Inv (keys : List (List UInt8)) (S : Nat) (t : UInt32) (hf E : Nat) (n : Nat) (f : CRollingBloomFilter) : Prop :=
  Shape f S t hf E ∧ 1 ≤ f.nGeneration ∧ f.nGeneration ≤ 3 ∧
  (n = 0 → f.nEntriesThisGeneration = 0 ∧ f.nGeneration = 1) ∧
  (1 ≤ n → f.nEntriesThisGeneration = ((n - (n - 1) / E * E : Nat) : Int) ∧
    f.nGeneration = (((n - 1) / E % 3 + 1 : Nat) : Int)) ∧
  ∀ j (hj : j < keys.length), j < n → (n - 1) / E ≤ j / E + 2 → ∀ m < hf,
    ∃ a, j / E ≤ a ∧ a ≤ (n - 1) / E ∧ slot f.data (W t S keys[j] m) (B t keys[j] m) = a % 3 + 1

theorem take_succ_foldl (keys : List (List UInt8)) (f : CRollingBloomFilter) (n : Nat) (hn : n < keys.length) :
    (keys.take (n + 1)).foldl CRollingBloomFilter.insert f =
      ((keys.take n).foldl CRollingBloomFilter.insert f).insert keys[n] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some, List.foldl_append]
  rfl

theorem reset_shape (f0 : CRollingBloomFilter) (t : UInt32) :
    Shape (f0.reset t) f0.data.size t f0.nHashFuncs.toNat f0.nEntriesPerGeneration.toNat ∨
      f0.nEntriesPerGeneration < 0 := by
  by_cases h : 0 ≤ f0.nEntriesPerGeneration
  · left
    exact ⟨by simp [CRollingBloomFilter.reset], rfl, rfl, by simp [CRollingBloomFilter.reset]; omega⟩
  · right
    omega

theorem inv_step (keys : List (List UInt8)) (S : Nat) (t : UInt32) (hf E : Nat) (hE : 1 ≤ E) (hS : 0 < S)
    (he : S % 2 = 0) (hl : S < 2 ^ 32) (n : Nat) (hn : n < keys.length) (f : CRollingBloomFilter)
    (hi : Inv keys S t hf E n f) : Inv keys S t hf E (n + 1) (f.insert keys[n]) := by
  obtain ⟨hsh, hg1, hg3, h0, h1, hslots⟩ := hi
  obtain ⟨hshape, hfull, hpart⟩ := insert_spec f keys[n] S t hf E hsh hS he hl hg1 hg3
  have posok : ∀ m, 2 * W t S keys[n] m + 1 < S ∧ B t keys[n] m < 64 := fun m =>
    ⟨wpos_lt _ _ hS he hl, bpos_lt _⟩
  have posok' : ∀ j (hj : j < keys.length) m, 2 * W t S keys[j] m + 1 < S ∧ B t keys[j] m < 64 := fun j _ m =>
    ⟨wpos_lt _ _ hS he hl, bpos_lt _⟩
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    obtain ⟨hc0, hgen1⟩ := h0 rfl
    have hne : f.nEntriesThisGeneration ≠ (E : Int) := by rw [hc0]; omega
    obtain ⟨hg', hc', hsl⟩ := hpart hne
    refine ⟨hshape, by omega, by omega, fun h => absurd h (by omega), fun _ => ⟨?_, ?_⟩, ?_⟩
    · rw [hc', hc0]
      simp
    · rw [hg', hgen1]
      simp
    · intro j hj hjn _ m hm
      have hj0 : j = 0 := by omega
      subst hj0
      refine ⟨0, by simp, by simp, ?_⟩
      rw [(hsl _ _ (posok' 0 hj m).1 (posok' 0 hj m).2).1 ⟨m, hm, rfl, rfl⟩, hg', hgen1]
      rfl
  · obtain ⟨hcnt, hgen⟩ := h1 hnpos
    have hdm := Nat.div_add_mod (n - 1) E
    have hr := Nat.mod_lt (n - 1) (show E > 0 by omega)
    generalize hq : (n - 1) / E = q at hcnt hgen hslots hdm
    generalize hrr : (n - 1) % E = r at hdm hr
    have hEq : E * q = q * E := Nat.mul_comm _ _
    by_cases hfullc : r + 1 = E
    · have hce : f.nEntriesThisGeneration = (E : Int) := by
        rw [hcnt]
        omega
      obtain ⟨hg', hc', hsl⟩ := hfull hce
      have hnE : n = (q + 1) * E := by rw [Nat.succ_mul]; omega
      have hdiv : (n + 1 - 1) / E = q + 1 := by
        rw [show n + 1 - 1 = n by omega, hnE, Nat.mul_div_cancel _ (by omega)]
      have hgv : (f.insert keys[n]).nGeneration = (((q + 1) % 3 + 1 : Nat) : Int) := by
        rw [hg', hgen]
        have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
        rcases this with h | h | h
        · rw [ite_eq_right (by omega)]
          omega
        · rw [ite_eq_right (by omega)]
          omega
        · rw [ite_eq_left (by omega)]
          omega
      refine ⟨hshape, by rw [hgv]; omega, by rw [hgv]; omega, fun h => absurd h (by omega), fun _ => ⟨?_, ?_⟩, ?_⟩
      · rw [hc', hdiv, hnE]
        rw [show (q + 1) * E + 1 - (q + 1) * E = 1 by omega]
        rfl
      · rw [hgv, hdiv]
      · intro j hj hjn hwin m hm
        rw [hdiv] at hwin ⊢
        have hjd : j / E ≤ q + 1 := by
          have := Nat.div_le_div_right (c := E) (show j ≤ n by omega)
          rw [hnE, Nat.mul_div_cancel _ (by omega)] at this
          exact this
        obtain ⟨hwlt, hblt⟩ := posok' j hj m
        by_cases hhit : Hit t S hf keys[n] (W t S keys[j] m) (B t keys[j] m)
        · refine ⟨q + 1, hjd, Nat.le_refl _, ?_⟩
          rw [(hsl _ _ hwlt hblt).1 hhit, hgv]
          rfl
        · have hjlt : j < n := by
            refine Nat.lt_of_le_of_ne (by omega) ?_
            intro e
            subst e
            exact hhit ⟨m, hm, rfl, rfl⟩
          obtain ⟨a, ha1, ha2, ha3⟩ := hslots j hj hjlt (by omega) m hm
          refine ⟨a, ha1, by omega, ?_⟩
          rw [(hsl _ _ hwlt hblt).2 hhit, ha3, hgv]
          have : a % 3 + 1 ≠ ((((q + 1) % 3 + 1 : Nat) : Int)).toNat := by
            simp only [Int.toNat_natCast]
            omega
          rw [ite_eq_right this]
    · have hce : f.nEntriesThisGeneration ≠ (E : Int) := by
        rw [hcnt]
        omega
      obtain ⟨hg', hc', hsl⟩ := hpart hce
      have hdiv : (n + 1 - 1) / E = q := by
        rw [show n + 1 - 1 = n by omega]
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · rw [Nat.succ_mul, Nat.mul_comm]; omega
      refine ⟨hshape, by rw [hg']; exact hg1, by rw [hg']; exact hg3, fun h => absurd h (by omega),
        fun _ => ⟨?_, ?_⟩, ?_⟩
      · rw [hc', hcnt, hdiv]
        omega
      · rw [hg', hgen, hdiv]
      · intro j hj hjn hwin m hm
        rw [hdiv] at hwin ⊢
        have hjd : j / E ≤ q := by
          have := Nat.div_le_div_right (c := E) (show j ≤ n by omega)
          rw [show n / E = q by
            apply Nat.div_eq_of_lt_le
            · rw [Nat.mul_comm]; omega
            · rw [Nat.succ_mul, Nat.mul_comm]; omega] at this
          exact this
        obtain ⟨hwlt, hblt⟩ := posok' j hj m
        by_cases hhit : Hit t S hf keys[n] (W t S keys[j] m) (B t keys[j] m)
        · refine ⟨q, hjd, Nat.le_refl _, ?_⟩
          rw [(hsl _ _ hwlt hblt).1 hhit, hg', hgen]
          rfl
        · have hjlt : j < n := by
            refine Nat.lt_of_le_of_ne (by omega) ?_
            intro e
            subst e
            exact hhit ⟨m, hm, rfl, rfl⟩
          obtain ⟨a, ha1, ha2, ha3⟩ := hslots j hj hjlt hwin m hm
          exact ⟨a, ha1, ha2, by rw [(hsl _ _ hwlt hblt).2 hhit, ha3]⟩

theorem inv_all (keys : List (List UInt8)) (f0 : CRollingBloomFilter) (randTweak : UInt32)
    (hS : 0 < f0.data.size) (he : f0.data.size % 2 = 0) (hl : f0.data.size < 2 ^ 32)
    (hE : 1 ≤ f0.nEntriesPerGeneration) :
    ∀ n ≤ keys.length, Inv keys f0.data.size randTweak f0.nHashFuncs.toNat f0.nEntriesPerGeneration.toNat n
      ((keys.take n).foldl CRollingBloomFilter.insert (f0.reset randTweak))
  | 0, _ => by
    refine ⟨⟨by simp [CRollingBloomFilter.reset], rfl, rfl, by simp [CRollingBloomFilter.reset]; omega⟩,
      by simp [CRollingBloomFilter.reset], by simp [CRollingBloomFilter.reset],
      fun _ => ⟨by simp [CRollingBloomFilter.reset], by simp [CRollingBloomFilter.reset]⟩,
      fun h => absurd h (by omega), fun j _ hj => absurd hj (by omega)⟩
  | n + 1, hn => by
    rw [take_succ_foldl keys _ n (by omega)]
    exact inv_step keys _ _ _ _ (by omega) hS he hl n (by omega) _ (inv_all keys f0 randTweak hS he hl hE n (by omega))

theorem CRollingBloomFilter_window (f0 : CRollingBloomFilter) (randTweak : UInt32) (keys : List (List UInt8))
    (hS : 0 < f0.data.size) (he : f0.data.size % 2 = 0) (hl : f0.data.size < 2 ^ 32)
    (hE : 1 ≤ f0.nEntriesPerGeneration) :
    ∀ j (hj : j < keys.length),
      keys.length ≤ j + 2 * f0.nEntriesPerGeneration.toNat +
        (keys.foldl CRollingBloomFilter.insert (f0.reset randTweak)).nEntriesThisGeneration.toNat →
      (keys.foldl CRollingBloomFilter.insert (f0.reset randTweak)).contains keys[j] = true := by
  intro j hj hwin
  have hinv := inv_all keys f0 randTweak hS he hl hE keys.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  generalize hF : keys.foldl CRollingBloomFilter.insert (f0.reset randTweak) = F at hinv hwin ⊢
  obtain ⟨⟨hs1, ht1, hh1, _⟩, _, _, _, h1, hslots⟩ := hinv
  obtain ⟨hcnt0, _⟩ := h1 (by omega)
  obtain ⟨E, hEdef⟩ : ∃ E, f0.nEntriesPerGeneration.toNat = E := ⟨_, rfl⟩
  have hcnt : F.nEntriesThisGeneration = ((keys.length - (keys.length - 1) / E * E : Nat) : Int) := by
    rw [← hEdef]
    exact hcnt0
  have hslots : ∀ j (hj : j < keys.length), j < keys.length → (keys.length - 1) / E ≤ j / E + 2 →
      ∀ m < f0.nHashFuncs.toNat, ∃ a, j / E ≤ a ∧ a ≤ (keys.length - 1) / E ∧
        slot F.data (W randTweak f0.data.size keys[j] m) (B randTweak keys[j] m) = a % 3 + 1 := by
    rw [← hEdef]
    exact hslots
  rw [hcnt, Int.toNat_natCast, hEdef] at hwin
  have hE1 : 1 ≤ E := by omega
  have hdm := Nat.div_add_mod (keys.length - 1) E
  have hr := Nat.mod_lt (keys.length - 1) (show E > 0 by omega)
  generalize hq : (keys.length - 1) / E = q at hslots hdm hwin
  generalize hrr : (keys.length - 1) % E = r at hdm hr
  have hEq : E * q = q * E := Nat.mul_comm _ _
  have hwq : q ≤ j / E + 2 := by
    rcases Nat.lt_or_ge q 2 with h | h
    · exact Nat.le_trans (by omega : q ≤ 2) (Nat.le_add_left 2 (j / E))
    · have h2 : (q - 2) * E ≤ j := by
        rw [Nat.sub_mul]
        omega
      have := (Nat.le_div_iff_mul_le (show 0 < E by omega)).mpr h2
      omega
  rw [contains_iff, hh1]
  intro m hm
  obtain ⟨a, _, _, ha⟩ := hslots j hj hj hwq m hm
  simp only [W, B] at ha
  rw [ht1, hs1, ha]
  omega

theorem CRollingBloomFilter_entries (f0 : CRollingBloomFilter) (randTweak : UInt32) (keys : List (List UInt8))
    (hS : 0 < f0.data.size) (he : f0.data.size % 2 = 0) (hl : f0.data.size < 2 ^ 32)
    (hE : 1 ≤ f0.nEntriesPerGeneration) (hk : keys ≠ []) :
    1 ≤ (keys.foldl CRollingBloomFilter.insert (f0.reset randTweak)).nEntriesThisGeneration ∧
      (keys.foldl CRollingBloomFilter.insert (f0.reset randTweak)).nEntriesThisGeneration ≤
        f0.nEntriesPerGeneration := by
  have hlen : 1 ≤ keys.length := by
    cases keys with
    | nil => exact absurd rfl hk
    | cons _ _ => simp
  have hinv := inv_all keys f0 randTweak hS he hl hE keys.length (Nat.le_refl _)
  rw [List.take_length] at hinv
  generalize keys.foldl CRollingBloomFilter.insert (f0.reset randTweak) = F at hinv ⊢
  obtain ⟨_, _, _, _, h1, _⟩ := hinv
  obtain ⟨hcnt0, _⟩ := h1 hlen
  obtain ⟨E, hEdef⟩ : ∃ E, f0.nEntriesPerGeneration.toNat = E := ⟨_, rfl⟩
  have hcnt : F.nEntriesThisGeneration = ((keys.length - (keys.length - 1) / E * E : Nat) : Int) := by
    rw [← hEdef]
    exact hcnt0
  have hE0 : f0.nEntriesPerGeneration = (E : Int) := by omega
  rw [hcnt, hE0]
  have hE1 : 1 ≤ E := by omega
  have hdm := Nat.div_add_mod (keys.length - 1) E
  have hr := Nat.mod_lt (keys.length - 1) (show E > 0 by omega)
  generalize (keys.length - 1) / E = q at hdm ⊢
  generalize (keys.length - 1) % E = r at hdm hr
  have : E * q = q * E := Nat.mul_comm _ _
  omega

theorem CRollingBloomFilter_new_shape (nElements : UInt32) (roundedHashFuncs : Int) (nFilterBits randTweak : UInt32) :
    let f := CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak
    1 ≤ f.nHashFuncs ∧ f.nHashFuncs ≤ 50 ∧ f.nEntriesPerGeneration = (CeilDiv nElements.toNat 2 : Nat) ∧
      f.data.size = CeilDiv nFilterBits.toNat 64 * 2 ∧ f.data.size % 2 = 0 ∧ f.data.size < 2 ^ 32 ∧
      (0 < f.data.size ↔ 0 < nFilterBits.toNat) ∧ f.nEntriesThisGeneration = 0 ∧ f.nGeneration = 1 ∧
      f.nTweak = randTweak ∧ ∀ i, f.data.getD i 0 = 0 := by
  intro f
  have hb := nFilterBits.toNat_lt
  refine ⟨by simp [f, CRollingBloomFilter.new, CRollingBloomFilter.reset]; omega,
    by simp [f, CRollingBloomFilter.new, CRollingBloomFilter.reset]; omega,
    rfl, by simp [f, CRollingBloomFilter.new, CRollingBloomFilter.reset], ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
  · simp [f, CRollingBloomFilter.new, CRollingBloomFilter.reset]
  · simp only [f, CRollingBloomFilter.new, CRollingBloomFilter.reset, Array.size_replicate, CeilDiv]
    split <;> omega
  · simp only [f, CRollingBloomFilter.new, CRollingBloomFilter.reset, Array.size_replicate, CeilDiv]
    split <;> omega
  · intro i
    simp only [f, CRollingBloomFilter.new, CRollingBloomFilter.reset, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> rfl

theorem CeilDiv_two_bounds (n : Nat) : n ≤ 2 * CeilDiv n 2 ∧ 2 * CeilDiv n 2 ≤ n + 1 := by
  unfold CeilDiv
  split <;> omega

theorem CRollingBloomFilter_new_window (nElements : UInt32) (roundedHashFuncs : Int) (nFilterBits randTweak : UInt32)
    (keys : List (List UInt8)) (hn : 1 ≤ nElements.toNat) (hb : 1 ≤ nFilterBits.toNat) :
    ∀ j (hj : j < keys.length), keys.length ≤ j + nElements.toNat + 1 →
      (keys.foldl CRollingBloomFilter.insert
        (CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak)).contains keys[j] = true := by
  intro j hj hw
  obtain ⟨_, _, hep, hsz, hev, hlt, hpos, _⟩ := CRollingBloomFilter_new_shape nElements roundedHashFuncs nFilterBits randTweak
  have hcd := CeilDiv_two_bounds nElements.toNat
  let f0 : CRollingBloomFilter := ⟨(CeilDiv nElements.toNat 2 : Nat), 0, 0,
    Array.replicate (CeilDiv nFilterBits.toNat 64 * 2) 0, 0, max 1 (min roundedHashFuncs 50)⟩
  have hnew : CRollingBloomFilter.new nElements roundedHashFuncs nFilterBits randTweak = f0.reset randTweak := rfl
  rw [hnew] at hep hsz hev hlt hpos ⊢
  have hE : 1 ≤ f0.nEntriesPerGeneration := by
    simp only [f0]
    unfold CeilDiv
    split <;> omega
  have hS0 : 0 < f0.data.size := by
    have := hpos.mpr hb
    simpa [CRollingBloomFilter.reset] using this
  have hev0 : f0.data.size % 2 = 0 := by simpa [CRollingBloomFilter.reset] using hev
  have hlt0 : f0.data.size < 2 ^ 32 := by simpa [CRollingBloomFilter.reset] using hlt
  apply CRollingBloomFilter_window f0 randTweak keys hS0 hev0 hlt0 hE j hj
  have hent := CRollingBloomFilter_entries f0 randTweak keys hS0 hev0 hlt0 hE (by
    intro h
    subst h
    simp at hj)
  have hE2 : f0.nEntriesPerGeneration.toNat = CeilDiv nElements.toNat 2 := by simp [f0]
  rw [hE2]
  omega

end RollingGuarantee
