import Gcs.Build

namespace GcsDecode

open Bytes
open Common.CompactSize
open Bip158 GcsCore GcsBits GcsWriter GcsReader GcsGolomb GcsBuild

def cumsum : UInt64 → List UInt64 → List UInt64
  | _, [] => []
  | value, d :: ds => (value + d) :: cumsum (value + d) ds

theorem add_sub_eq (a b : UInt64) : a + (b - a) = b := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_sub]
  have := a.toNat_lt
  have := b.toNat_lt
  omega

theorem cumsum_deltas : ∀ (last : UInt64) (vals : List UInt64), cumsum last (deltasU last vals) = vals
  | _, [] => rfl
  | last, v :: vs => by
    simp only [deltasU, cumsum, add_sub_eq]
    rw [cumsum_deltas v vs]

theorem deltasU_length : ∀ (last : UInt64) (vals : List UInt64), (deltasU last vals).length = vals.length
  | _, [] => rfl
  | last, v :: vs => by simp [deltasU, deltasU_length v vs]

def codeBits (p : Params) (F : UInt64) (els : List (List UInt8)) : List Bool :=
  (deltasU 0 (BuildHashedSet p F els)).flatMap (fun d => golombEncode p.m_P.toNat d.toNat)

theorem buildHashedSet_length (p : Params) (F : UInt64) (els : List (List UInt8)) :
    (BuildHashedSet p F els).length = els.length := by
  unfold BuildHashedSet
  rw [(sort_perm _).length_eq, List.length_map]

theorem encoded_split (p : Params) (els : List (List UInt8)) (hN : els.length < 2 ^ 32) (hP : p.m_P.toNat < 64) :
    ∃ f X pad, GCSFilter.build p els = some f ∧ f.m_encoded = Common.CompactSize.encode els.length ++ X ∧ pad < 8 ∧
      bytesBits X = codeBits p f.m_F els ++ List.replicate pad false ∧
      f.m_params = p ∧ f.m_N.toNat = els.length ∧ f.m_F.toNat = els.length * p.m_M.toNat := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := build_spec p els hN hP
  refine ⟨f, packBits ((deltas 0 (Bip158.sort (hashedSetConstruct (le64bytes p.m_siphash_k0 ++ le64bytes p.m_siphash_k1)
    p.m_M.toNat els))).flatMap (golombEncode p.m_P.toNat)), ?_⟩
  by_cases he : els = []
  · subst he
    refine ⟨0, h1, by rw [h2]; rfl, by omega, ?_, h3, h4, h5⟩
    simp [codeBits, BuildHashedSet, GcsCore.sort, deltasU, hashedSetConstruct, Bip158.sort, deltas, packBits, pack,
      bytesBits]
  · obtain ⟨w, hw, he1, he2⟩ := h6 he
    refine ⟨(8 - w.m_offset) % 8, h1, by rw [h2]; rfl, by omega, ?_, h3, h4, h5⟩
    have hfb := flush_bits w hw
    rw [← he1, h2, he2] at hfb
    unfold constructGcs at hfb
    rw [bytesBits_append, List.append_assoc] at hfb
    exact List.append_cancel_left hfb

theorem rbits_init (X : List UInt8) : rbits ⟨0, 8, X⟩ = bytesBits X := by
  simp [rbits, byteBits_length]

theorem stream_empty (r : BitStreamReader) (_hr : ROk r) (h : (rbits r).length < 8) : r.m_istream = [] := by
  unfold rbits at h
  rw [List.length_append, List.length_drop, byteBits_length, bytesBits_length] at h
  cases hs : r.m_istream with
  | nil => rfl
  | cons _ _ => rw [hs] at h; simp at h; omega

def decodeValues (p : Params) (encoded : List UInt8) : Option (List UInt64) := do
  let (N, stream) ← readCompactSize encoded true
  let (ds, _) ← decodeN p.m_P N.toNat ⟨0, 8, stream⟩
  some (cumsum 0 ds)

theorem decodeValues_build (p : Params) (els : List (List UInt8)) (hN : els.length ≤ 0x02000000)
    (hP : p.m_P.toNat < 64) :
    ∃ f, GCSFilter.build p els = some f ∧ decodeValues p f.m_encoded = some (BuildHashedSet p f.m_F els) := by
  obtain ⟨f, X, pad, h1, h2, hpad, h3, _, _, _⟩ := encoded_split p els (by omega) hP
  refine ⟨f, h1, ?_⟩
  obtain ⟨r', e1, _, _⟩ := decodeN_spec p.m_P hP (deltasU 0 (BuildHashedSet p f.m_F els)) ⟨0, 8, X⟩ _
    (by unfold ROk; simp) (by rw [rbits_init, h3]; rfl)
  rw [deltasU_length, buildHashedSet_length] at e1
  unfold decodeValues
  rw [h2, readCompactSize_encode _ _ hN]
  have hn : (UInt64.ofNat els.length).toNat = els.length := by simp only [UInt64.toNat_ofNat']; omega
  simp only [Option.bind_eq_bind, Option.bind_some, hn, e1, cumsum_deltas]

theorem GCSFilter_decode_build (p : Params) (els : List (List UInt8)) (hN : els.length ≤ 0x02000000)
    (hP : p.m_P.toNat < 64) :
    ∃ f, GCSFilter.build p els = some f ∧ GCSFilter.decode p f.m_encoded false = some f := by
  obtain ⟨f, X, pad, h1, h2, hpad, h3, hp, hn, hf⟩ := encoded_split p els (by omega) hP
  refine ⟨f, h1, ?_⟩
  obtain ⟨r', e1, e2, e3⟩ := decodeN_spec p.m_P hP (deltasU 0 (BuildHashedSet p f.m_F els)) ⟨0, 8, X⟩ _
    (by unfold ROk; simp) (by rw [rbits_init, h3]; rfl)
  rw [deltasU_length, buildHashedSet_length] at e1
  have hempty : r'.m_istream = [] := stream_empty r' e2 (by rw [e3]; simp; omega)
  have hnv : (UInt64.ofNat els.length).toNat = els.length := by simp only [UInt64.toNat_ofNat']; omega
  have hN32 : (UInt64.ofNat els.length).toUInt32.toUInt64 = UInt64.ofNat els.length := by
    apply UInt64.toNat_inj.mp
    simp only [UInt32.toNat_toUInt64, UInt64.toNat_toUInt32, hnv]
    omega
  have hmN : (UInt64.ofNat els.length).toUInt32 = f.m_N := by
    apply UInt32.toNat_inj.mp
    rw [hn, UInt64.toNat_toUInt32, hnv]
    omega
  have hmF : f.m_N.toUInt64 * p.m_M.toUInt64 = f.m_F := by
    apply UInt64.toNat_inj.mp
    rw [hf, UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, hn]
    apply Nat.mod_eq_of_lt
    have := p.m_M.toNat_lt
    calc els.length * p.m_M.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' (by omega) this
      _ = 2 ^ 64 := by decide
  have hNe' : f.m_N.toUInt64 = UInt64.ofNat els.length := by rw [← hmN, hN32]
  have hmF' : UInt64.ofNat els.length * p.m_M.toUInt64 = f.m_F := by rw [← hNe', hmF]
  unfold GCSFilter.decode
  rw [h2, readCompactSize_encode _ _ hN]
  simp only [Option.bind_eq_bind, Option.bind_some, hmN, hNe', ne_eq, not_true_eq_false, ↓reduceIte,
    Bool.false_eq_true, hmF', checkLoop_decodeN, hn, e1, Option.map_some, hempty]
  rw [← h2]
  cases f
  simp only at hp
  rw [hp]

def absMatch (hashes : List UInt64) : List UInt64 → Nat → Bool
  | [], _ => false
  | v :: vs, idx =>
    match innerLoop hashes v (hashes.length - idx + 1) idx with
    | .inl b => b
    | .inr i => absMatch hashes vs i

theorem matchLoop_spec (P : UInt8) (hP : P.toNat < 64) (hashes : List UInt64) :
    ∀ (ds : List UInt64) (r : BitStreamReader) (value : UInt64) (idx : Nat) (rest : List Bool),
    ROk r → rbits r = ds.flatMap (fun d => golombEncode P.toNat d.toNat) ++ rest →
    matchLoop P hashes ds.length r value idx = some (absMatch hashes (cumsum value ds) idx)
  | [], _, _, _, _, _, _ => rfl
  | d :: ds, r, value, idx, rest, hr, hb => by
    rw [List.flatMap_cons, List.append_assoc] at hb
    obtain ⟨r1, h1, h2, h3⟩ := decode_spec r P d _ hP hr hb
    simp only [List.length_cons, matchLoop, h1, Option.bind_eq_bind, Option.bind_some, cumsum, absMatch]
    cases hin : innerLoop hashes (value + d) (hashes.length - idx + 1) idx with
    | inl b => rfl
    | inr i => exact matchLoop_spec P hP hashes ds r1 (value + d) i rest h2 h3

theorem inner_spec (hashes : List UInt64) (v : UInt64) : ∀ (fuel idx : Nat), idx ≤ hashes.length →
    hashes.length - idx + 1 ≤ fuel →
    (innerLoop hashes v fuel idx = .inl false → ∀ j (hj : j < hashes.length), idx ≤ j → hashes[j] < v) ∧
    (innerLoop hashes v fuel idx = .inl true → ∃ j, ∃ (hj : j < hashes.length), idx ≤ j ∧ hashes[j] = v) ∧
    (∀ i, innerLoop hashes v fuel idx = .inr i → ∃ (hi : i < hashes.length), idx ≤ i ∧ v < hashes[i] ∧
      ∀ j (hj : j < hashes.length), idx ≤ j → j < i → hashes[j] < v)
  | 0, idx, _, hf => by omega
  | fuel + 1, idx, hidx, hf => by
    unfold innerLoop
    by_cases he : idx = hashes.length
    · rw [ite_eq_left he]
      refine ⟨?_, ?_, ?_⟩
      · intro _ j hj hj2
        omega
      · intro h
        cases h
      · intro i h
        cases h
    · rw [ite_eq_right he]
      have hlt : idx < hashes.length := by omega
      have hg : hashes.getD idx 0 = hashes[idx] := by simp [List.getD_eq_getElem?_getD, hlt]
      rw [hg]
      by_cases heq : hashes[idx] = v
      · rw [ite_eq_left heq]
        refine ⟨?_, ?_, ?_⟩
        · intro h
          cases h
        · intro _
          exact ⟨idx, hlt, Nat.le_refl _, heq⟩
        · intro i h
          cases h
      · rw [ite_eq_right heq]
        by_cases hgt : hashes[idx] > v
        · rw [ite_eq_left hgt]
          refine ⟨?_, ?_, ?_⟩
          · intro h
            cases h
          · intro h
            cases h
          · intro i h
            cases h
            exact ⟨hlt, Nat.le_refl _, hgt, fun j _ h1 h2 => absurd h2 (by omega)⟩
        · rw [ite_eq_right hgt]
          have hlv : hashes[idx] < v := by
            rw [UInt64.lt_iff_toNat_lt]
            rw [GT.gt, UInt64.lt_iff_toNat_lt] at hgt
            have : hashes[idx].toNat ≠ v.toNat := fun e => heq (UInt64.toNat_inj.mp e)
            omega
          obtain ⟨a1, a2, a3⟩ := inner_spec hashes v fuel (idx + 1) (by omega) (by omega)
          refine ⟨fun h j hj hj2 => ?_, fun h => ?_, fun i h => ?_⟩
          · by_cases hji : j = idx
            · subst hji; exact hlv
            · exact a1 h j hj (by omega)
          · obtain ⟨j, hj, hj2, hj3⟩ := a2 h
            exact ⟨j, hj, by omega, hj3⟩
          · obtain ⟨hi, hi2, hi3, hi4⟩ := a3 i h
            refine ⟨hi, by omega, hi3, fun j hj h1 h2 => ?_⟩
            by_cases hji : j = idx
            · subst hji; exact hlv
            · exact hi4 j hj (by omega) h2

theorem lt_of_lt_le (a b c : UInt64) (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [UInt64.lt_iff_toNat_lt] at h1 ⊢
  rw [UInt64.le_iff_toNat_le] at h2
  omega

theorem absMatch_spec (hashes : List UInt64) (hs : hashes.Pairwise (· ≤ ·)) :
    ∀ (vals : List UInt64) (idx : Nat), vals.Pairwise (· ≤ ·) → idx ≤ hashes.length →
    (∀ j (hj : j < hashes.length), j < idx → ∀ v ∈ vals, hashes[j] < v) →
    (absMatch hashes vals idx = true ↔ ∃ j, ∃ (hj : j < hashes.length), idx ≤ j ∧ hashes[j] ∈ vals)
  | [], idx, _, _, _ => by simp [absMatch]
  | v :: vs, idx, hv, hidx, hbelow => by
    rw [List.pairwise_cons] at hv
    obtain ⟨a1, a2, a3⟩ := inner_spec hashes v (hashes.length - idx + 1) idx hidx (Nat.le_refl _)
    unfold absMatch
    split
    · next b hb =>
      cases b
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨j, hj, hj2, hj3⟩
        have hlt := a1 hb j hj hj2
        rcases List.mem_cons.mp hj3 with e | hm
        · rw [e] at hlt
          exact absurd hlt (by rw [UInt64.lt_iff_toNat_lt]; omega)
        · have := lt_of_lt_le _ _ _ hlt (hv.1 _ hm)
          exact absurd this (by rw [UInt64.lt_iff_toNat_lt]; omega)
      · simp only [true_iff]
        obtain ⟨j, hj, hj2, hj3⟩ := a2 hb
        exact ⟨j, hj, hj2, by rw [hj3]; exact List.mem_cons_self⟩
    · next i hi =>
      obtain ⟨hil, hi2, hi3, hi4⟩ := a3 i hi
      have ih := absMatch_spec hashes hs vs i hv.2 (by omega) (by
        intro j hj hji v' hv'
        by_cases hjx : j < idx
        · exact hbelow j hj hjx v' (List.mem_cons_of_mem _ hv')
        · exact lt_of_lt_le _ _ _ (hi4 j hj (by omega) hji) (hv.1 v' hv'))
      rw [ih]
      constructor
      · rintro ⟨j, hj, hj2, hj3⟩
        exact ⟨j, hj, by omega, List.mem_cons_of_mem _ hj3⟩
      · rintro ⟨j, hj, hj2, hj3⟩
        have hji : i ≤ j := by
          refine Nat.le_of_not_lt fun h => ?_
          have hlt := hi4 j hj hj2 h
          rcases List.mem_cons.mp hj3 with e | hm
          · rw [e] at hlt
            exact absurd hlt (by rw [UInt64.lt_iff_toNat_lt]; omega)
          · have := lt_of_lt_le _ _ _ hlt (hv.1 _ hm)
            exact absurd this (by rw [UInt64.lt_iff_toNat_lt]; omega)
        refine ⟨j, hj, hji, ?_⟩
        rcases List.mem_cons.mp hj3 with e | hm
        · exfalso
          have hle : hashes[i] ≤ hashes[j] := by
            rcases Nat.eq_or_lt_of_le hji with e2 | e2
            · subst e2; exact UInt64.le_refl _
            · exact List.pairwise_iff_getElem.mp hs i j hil hj e2
          rw [e] at hle
          rw [UInt64.lt_iff_toNat_lt] at hi3
          rw [UInt64.le_iff_toNat_le] at hle
          omega
        · exact hm

theorem absMatch_iff (hashes vals : List UInt64) (hs : hashes.Pairwise (· ≤ ·)) (hv : vals.Pairwise (· ≤ ·)) :
    absMatch hashes vals 0 = decide (∃ h ∈ hashes, h ∈ vals) := by
  have := absMatch_spec hashes hs vals 0 hv (by omega) (fun j _ h => absurd h (by omega))
  apply Bool.eq_iff_iff.mpr
  rw [this, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, _, hj3⟩
    exact ⟨hashes[j], List.getElem_mem hj, hj3⟩
  · rintro ⟨h, hh, hv'⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hh
    exact ⟨j, hj, Nat.zero_le _, by rw [e]; exact hv'⟩

theorem GCSFilter_MatchInternal_build (p : Params) (els : List (List UInt8)) (hN : els.length ≤ 0x02000000)
    (hP : p.m_P.toNat < 64) (hashes : List UInt64) (hs : hashes.Pairwise (· ≤ ·)) :
    ∃ f, GCSFilter.build p els = some f ∧
      f.MatchInternal hashes = some (decide (∃ h ∈ hashes, h ∈ BuildHashedSet p f.m_F els)) := by
  obtain ⟨f, X, pad, h1, h2, hpad, h3, hp, hn, hf⟩ := encoded_split p els (by omega) hP
  refine ⟨f, h1, ?_⟩
  have hm := matchLoop_spec p.m_P hP hashes (deltasU 0 (BuildHashedSet p f.m_F els)) ⟨0, 8, X⟩ 0 0 _
    (by unfold ROk; simp) (by rw [rbits_init, h3]; rfl)
  rw [deltasU_length, buildHashedSet_length, cumsum_deltas] at hm
  have hnv : (UInt64.ofNat els.length).toNat = els.length := by simp only [UInt64.toNat_ofNat']; omega
  have hNe : UInt64.ofNat els.length = f.m_N.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [hnv, UInt32.toNat_toUInt64, hn]
  unfold GCSFilter.MatchInternal
  rw [h2, readCompactSize_encode _ _ hN]
  simp only [Option.bind_eq_bind, Option.bind_some, hNe, ne_eq, not_true_eq_false, ↓reduceIte]
  have hv : (BuildHashedSet p f.m_F els).Pairwise (· ≤ ·) := sort_sorted _
  rw [hp, hn, hm, absMatch_iff _ _ hs hv]

theorem GCSFilter_Match_build (p : Params) (els : List (List UInt8)) (hN : els.length ≤ 0x02000000)
    (hP : p.m_P.toNat < 64) (element : List UInt8) :
    ∃ f, GCSFilter.build p els = some f ∧
      f.Match element = some (decide (HashToRange p f.m_F element ∈ BuildHashedSet p f.m_F els)) := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := build_spec p els (by omega) hP
  obtain ⟨g, e1, e2⟩ := GCSFilter_MatchInternal_build p els hN hP [HashToRange p f.m_F element] (by simp)
  rw [show g = f from (Option.some.inj (e1.symm.trans h1))] at e2
  refine ⟨f, h1, ?_⟩
  unfold GCSFilter.Match
  rw [h3, e2]
  simp

theorem mem_buildHashedSet (p : Params) (F : UInt64) (els : List (List UInt8)) (h : UInt64) :
    h ∈ BuildHashedSet p F els ↔ ∃ e ∈ els, HashToRange p F e = h := by
  unfold BuildHashedSet
  rw [(sort_perm _).mem_iff, List.mem_map]

theorem GCSFilter_Match_complete (p : Params) (els : List (List UInt8)) (hN : els.length ≤ 0x02000000)
    (hP : p.m_P.toNat < 64) (element : List UInt8) (he : element ∈ els) :
    ∃ f, GCSFilter.build p els = some f ∧ f.Match element = some true := by
  obtain ⟨f, h1, h2⟩ := GCSFilter_Match_build p els hN hP element
  refine ⟨f, h1, ?_⟩
  rw [h2, decide_eq_true ((mem_buildHashedSet _ _ _ _).mpr ⟨element, he, rfl⟩)]

theorem GCSFilter_MatchAny_build (p : Params) (els : List (List UInt8)) (hN : els.length ≤ 0x02000000)
    (hP : p.m_P.toNat < 64) (queries : List (List UInt8)) :
    ∃ f, GCSFilter.build p els = some f ∧
      f.MatchAny queries = some (decide (∃ q ∈ queries, HashToRange p f.m_F q ∈ BuildHashedSet p f.m_F els)) := by
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := build_spec p els (by omega) hP
  obtain ⟨g, e1, e2⟩ := GCSFilter_MatchInternal_build p els hN hP (BuildHashedSet p f.m_F queries) (sort_sorted _)
  rw [show g = f from (Option.some.inj (e1.symm.trans h1))] at e2
  refine ⟨f, h1, ?_⟩
  unfold GCSFilter.MatchAny
  rw [h3, e2]
  congr 2
  apply propext
  constructor
  · rintro ⟨h, hh, hv⟩
    obtain ⟨q, hq, e⟩ := (mem_buildHashedSet _ _ _ _).mp hh
    exact ⟨q, hq, by rw [e]; exact hv⟩
  · rintro ⟨q, hq, hv⟩
    exact ⟨_, (mem_buildHashedSet _ _ _ _).mpr ⟨q, hq, rfl⟩, hv⟩

end GcsDecode
