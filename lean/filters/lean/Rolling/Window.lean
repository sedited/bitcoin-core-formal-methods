import Rolling.Slots

namespace RollingWindow

open RollingCore RollingBits RollingSlots

def W (t : UInt32) (S : Nat) (k : List UInt8) (n : Nat) : Nat := wpos (RollingBloomHash n t k) S

def B (t : UInt32) (k : List UInt8) (n : Nat) : Nat := bpos (RollingBloomHash n t k)

def Hit (t : UInt32) (S hf : Nat) (k : List UInt8) (w b : Nat) : Prop := ∃ n < hf, w = W t S k n ∧ b = B t k n

theorem setBit_size (d : Array UInt64) (pos : UInt32) (bit : Nat) (g : Int) : (setBit d pos bit g).size = d.size := by
  simp [setBit]

theorem hashStep_size (t : UInt32) (k : List UInt8) (g : Int) (d : Array UInt64) (n : Nat) :
    (hashStep t k g d n).size = d.size := setBit_size _ _ _ _

theorem hash_fold (t : UInt32) (k : List UInt8) (g : Int) (hg1 : 1 ≤ g) (hg3 : g ≤ 3) (S : Nat) (hS : 0 < S)
    (he : S % 2 = 0) (hl : S < 2 ^ 32) (l : List Nat) :
    ∀ d : Array UInt64, d.size = S →
      (l.foldl (hashStep t k g) d).size = S ∧
      ∀ w b, 2 * w + 1 < S → b < 64 →
        ((∃ n ∈ l, w = W t S k n ∧ b = B t k n) → slot (l.foldl (hashStep t k g) d) w b = g.toNat) ∧
        (¬ (∃ n ∈ l, w = W t S k n ∧ b = B t k n) → slot (l.foldl (hashStep t k g) d) w b = slot d w b) := by
  induction l with
  | nil =>
    intro d hd
    refine ⟨hd, fun w b _ _ => ⟨?_, fun _ => rfl⟩⟩
    rintro ⟨_, h, _⟩
    cases h
  | cons n l ih =>
    intro d hd
    have hs1 : (hashStep t k g d n).size = S := by rw [hashStep_size, hd]
    obtain ⟨h1, h2⟩ := ih (hashStep t k g d n) hs1
    simp only [List.foldl_cons]
    refine ⟨h1, ?_⟩
    intro w b hw hb
    obtain ⟨h2a, h2b⟩ := h2 w b hw hb
    have hpos : (FastRange32 (RollingBloomHash n t k) (UInt32.ofNat d.size)).toNat < d.size := by
      have := fastRange_lt (RollingBloomHash n t k) (UInt32.ofNat d.size)
        (by rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega)
      rwa [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
    have hstep : slot (hashStep t k g d n) w b =
        if w = W t S k n ∧ b = B t k n then g.toNat else slot d w b := by
      show slot (setBit d (FastRange32 (RollingBloomHash n t k) (UInt32.ofNat d.size))
        (bpos (RollingBloomHash n t k)) g) w b = _
      rw [slot_setBit d _ _ g hpos (by omega) (bpos_lt _) hg1 hg3 w b hb]
      simp only [W, B, wpos, hd]
      rfl
    constructor
    · rintro ⟨m, hm, hm2⟩
      by_cases hl1 : ∃ m ∈ l, w = W t S k m ∧ b = B t k m
      · exact h2a hl1
      · rw [h2b hl1, hstep]
        rcases List.mem_cons.mp hm with e | hm
        · subst e
          rw [ite_eq_left hm2]
        · exact absurd ⟨m, hm, hm2⟩ hl1
    · intro hn
      have hl1 : ¬ ∃ m ∈ l, w = W t S k m ∧ b = B t k m := fun ⟨m, hm, hm2⟩ =>
        hn ⟨m, List.mem_cons_of_mem _ hm, hm2⟩
      rw [h2b hl1, hstep, ite_eq_right]
      intro hm2
      exact hn ⟨n, List.mem_cons_self, hm2⟩

structure Shape (f : CRollingBloomFilter) (S : Nat) (t : UInt32) (hf : Nat) (E : Nat) : Prop where
  size : f.data.size = S
  tweak : f.nTweak = t
  hfuncs : f.nHashFuncs.toNat = hf
  epg : f.nEntriesPerGeneration = (E : Int)

theorem hit_iff (t : UInt32) (S hf : Nat) (k : List UInt8) (w b : Nat) :
    (∃ n ∈ List.range hf, w = W t S k n ∧ b = B t k n) ↔ Hit t S hf k w b := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact ⟨n, List.mem_range.mp hn, h⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, List.mem_range.mpr hn, h⟩

theorem insert_spec (f : CRollingBloomFilter) (k : List UInt8) (S : Nat) (t : UInt32) (hf E : Nat)
    (hsh : Shape f S t hf E) (hS : 0 < S) (he : S % 2 = 0) (hl : S < 2 ^ 32)
    (hg1 : 1 ≤ f.nGeneration) (hg3 : f.nGeneration ≤ 3) :
    Shape (f.insert k) S t hf E ∧
    (f.nEntriesThisGeneration = (E : Int) →
      (f.insert k).nGeneration = (if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1) ∧
      (f.insert k).nEntriesThisGeneration = 1 ∧
      ∀ w b, 2 * w + 1 < S → b < 64 →
        (Hit t S hf k w b → slot (f.insert k).data w b = (f.insert k).nGeneration.toNat) ∧
        (¬ Hit t S hf k w b → slot (f.insert k).data w b =
          if slot f.data w b = (f.insert k).nGeneration.toNat then 0 else slot f.data w b)) ∧
    (f.nEntriesThisGeneration ≠ (E : Int) →
      (f.insert k).nGeneration = f.nGeneration ∧
      (f.insert k).nEntriesThisGeneration = f.nEntriesThisGeneration + 1 ∧
      ∀ w b, 2 * w + 1 < S → b < 64 →
        (Hit t S hf k w b → slot (f.insert k).data w b = (f.insert k).nGeneration.toNat) ∧
        (¬ Hit t S hf k w b → slot (f.insert k).data w b = slot f.data w b)) := by
  obtain ⟨hsz, htw, hhf, hep⟩ := hsh
  subst htw hhf
  by_cases hc : f.nEntriesThisGeneration = f.nEntriesPerGeneration
  · have hc' : f.nEntriesThisGeneration = (E : Int) := by rw [hc, hep]
    have hg1' : 1 ≤ (if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1) := by split <;> omega
    have hg3' : (if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1) ≤ 3 := by split <;> omega
    generalize hg : (if f.nGeneration + 1 = 4 then 1 else f.nGeneration + 1) = g at hg1' hg3'
    have hD0 : (wipe f.data (0 - UInt64.ofNat (g.toNat % 2)) (0 - UInt64.ofNat (g.toNat / 2))).size = S := by
      rw [wipe_size _ _ _ (by omega), hsz]
    have hf'eq : f.insert k = ⟨f.nEntriesPerGeneration, 0 + 1, g,
        (List.range f.nHashFuncs.toNat).foldl (hashStep f.nTweak k g)
          (wipe f.data (0 - UInt64.ofNat (g.toNat % 2)) (0 - UInt64.ofNat (g.toNat / 2))),
        f.nTweak, f.nHashFuncs⟩ := by
      rw [← hg]
      simp only [CRollingBloomFilter.insert, ite_eq_left hc]
    obtain ⟨hs2, hsl⟩ := hash_fold f.nTweak k g hg1' hg3' S hS he hl (List.range f.nHashFuncs.toNat) _ hD0
    rw [hf'eq]
    refine ⟨⟨hs2, rfl, rfl, hep⟩, fun _ => ⟨rfl, rfl, ?_⟩, fun h => absurd hc' h⟩
    intro w b hw hb
    obtain ⟨ha, hb'⟩ := hsl w b hw hb
    refine ⟨fun hh => ha ((hit_iff f.nTweak S f.nHashFuncs.toNat k w b).mpr hh), fun hh => ?_⟩
    rw [hb' (fun h => hh ((hit_iff f.nTweak S f.nHashFuncs.toNat k w b).mp h))]
    exact slot_wipe f.data g.toNat (by omega) (by omega) (by omega) w b (by omega) hb
  · have hc' : f.nEntriesThisGeneration ≠ (E : Int) := by rw [← hep]; exact hc
    have hf'eq : f.insert k = ⟨f.nEntriesPerGeneration, f.nEntriesThisGeneration + 1, f.nGeneration,
        (List.range f.nHashFuncs.toNat).foldl (hashStep f.nTweak k f.nGeneration) f.data,
        f.nTweak, f.nHashFuncs⟩ := by
      simp only [CRollingBloomFilter.insert, ite_eq_right hc]
    obtain ⟨hs2, hsl⟩ := hash_fold f.nTweak k f.nGeneration hg1 hg3 S hS he hl (List.range f.nHashFuncs.toNat) f.data hsz
    rw [hf'eq]
    refine ⟨⟨hs2, rfl, rfl, hep⟩, fun h => absurd h hc', fun _ => ⟨rfl, rfl, ?_⟩⟩
    intro w b hw hb
    obtain ⟨ha, hb'⟩ := hsl w b hw hb
    exact ⟨fun hh => ha ((hit_iff f.nTweak S f.nHashFuncs.toNat k w b).mpr hh), fun hh => hb' (fun h => hh ((hit_iff f.nTweak S f.nHashFuncs.toNat k w b).mp h))⟩

end RollingWindow
