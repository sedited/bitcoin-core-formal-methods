import Gcs.Golomb
import SipHash.Proof

namespace GcsBuild

open Bytes
open Common.CompactSize
open Bip158 GcsCore GcsBits GcsWriter GcsReader GcsGolomb

theorem pack_enough : ∀ (f1 f2 : Nat) (cb : List Bool), (cb.length + 7) / 8 ≤ f1 → (cb.length + 7) / 8 ≤ f2 →
    pack f1 cb = pack f2 cb
  | 0, f2, cb, h1, _ => by
    have : cb = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rcases f2 with _ | f2 <;> simp [pack]
  | f1 + 1, f2, cb, h1, h2 => by
    by_cases hc : cb = []
    · subst hc
      rcases f2 with _ | f2 <;> simp [pack]
    · have hl : 1 ≤ cb.length := by
        rcases cb with _ | ⟨x, cb⟩
        · exact absurd rfl hc
        · simp
      rcases f2 with _ | f2
      · omega
      · simp only [pack, hc, ite_false]
        rw [pack_enough f1 f2 (cb.drop 8) (by simp; omega) (by simp; omega)]

theorem pack_append (bs : List UInt8) (cb : List Bool) :
    pack (bytesBits bs ++ cb).length (bytesBits bs ++ cb) = bs ++ packBits cb := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hlen : (bytesBits (b :: bs) ++ cb).length = (8 * bs.length + cb.length + 7) + 1 := by
      simp [bytesBits, byteBits_length, bytesBits_length]
      omega
    rw [hlen, pack]
    have hne : bytesBits (b :: bs) ++ cb ≠ [] := by
      intro e
      have := congrArg List.length e
      simp [bytesBits, byteBits_length] at this
    have e1 : bytesBits (b :: bs) ++ cb = byteBits b ++ (bytesBits bs ++ cb) := by
      simp [bytesBits, List.append_assoc]
    rw [ite_eq_right hne, e1, List.take_left' (byteBits_length b), List.drop_left' (byteBits_length b), byteBits_length,
      Nat.sub_self, List.replicate_zero, List.append_nil, byteOfBits_byteBits, List.cons_append]
    congr 1
    have hl2 : (bytesBits bs ++ cb).length = 8 * bs.length + cb.length := by
      simp [bytesBits_length]
    rw [← ih, pack_enough (8 * bs.length + cb.length + 7) (bytesBits bs ++ cb).length (bytesBits bs ++ cb)
      (by rw [hl2]; omega) (by rw [hl2]; omega)]

theorem hashToRange_eq (p : Params) (F : UInt64) (e : List UInt8) :
    (HashToRange p F e).toNat = hashToRange (le64bytes p.m_siphash_k0 ++ le64bytes p.m_siphash_k1) F.toNat e := by
  unfold HashToRange FastRange64 hashToRange
  rw [SipProof.CSipHasher_write_eq_siphash24, UInt64.toNat_ofNat']
  apply Nat.mod_eq_of_lt
  have h1 := (Common.SipHash.siphash24 (le64bytes p.m_siphash_k0 ++ le64bytes p.m_siphash_k1) e).toNat_lt
  have h2 := F.toNat_lt
  calc _ ≤ 2 ^ 64 * F.toNat / 2 ^ 64 := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_of_lt h1))
    _ = F.toNat := by rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
    _ < 2 ^ 64 := h2

theorem insertSorted_map (x : UInt64) (l : List UInt64) :
    (GcsCore.insertSorted x l).map UInt64.toNat = Bip158.insertSorted x.toNat (l.map UInt64.toNat) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [GcsCore.insertSorted, Bip158.insertSorted, List.map_cons]
    by_cases h : x ≤ y
    · rw [ite_eq_left h, ite_eq_left (UInt64.le_iff_toNat_le.mp h)]
      rfl
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (UInt64.le_iff_toNat_le.mpr h')), List.map_cons, ih]

theorem sort_map (l : List UInt64) : (GcsCore.sort l).map UInt64.toNat = Bip158.sort (l.map UInt64.toNat) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [GcsCore.sort, Bip158.sort, List.map_cons, insertSorted_map, ih]

theorem insertSorted_perm (x : UInt64) (l : List UInt64) : (GcsCore.insertSorted x l).Perm (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    simp only [GcsCore.insertSorted]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

theorem sort_perm (l : List UInt64) : (GcsCore.sort l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertSorted_perm x _).trans (List.Perm.cons x ih)

theorem insertSorted_sorted (x : UInt64) (l : List UInt64) (h : l.Pairwise (· ≤ ·)) :
    (GcsCore.insertSorted x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [GcsCore.insertSorted]
  | cons y ys ih =>
    simp only [GcsCore.insertSorted]
    rw [List.pairwise_cons] at h
    split
    · next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr h⟩
      intro z hz
      rcases List.mem_cons.mp hz with e | hz
      · rw [e]; exact hxy
      · exact UInt64.le_trans hxy (h.1 z hz)
    · next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih h.2⟩
      intro z hz
      rcases List.mem_cons.mp ((insertSorted_perm x ys).subset hz) with e | hz
      · rw [e]
        exact UInt64.le_of_lt (UInt64.lt_iff_toNat_lt.mpr (by
          rw [UInt64.le_iff_toNat_le] at hxy
          omega))
      · exact h.1 z hz

theorem sort_sorted (l : List UInt64) : (GcsCore.sort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [GcsCore.sort]
  | cons x xs ih => exact insertSorted_sorted x _ ih

theorem deltas_map (last : UInt64) (vals : List UInt64) (hs : vals.Pairwise (· ≤ ·)) (hl : ∀ v ∈ vals, last ≤ v) :
    (deltasU last vals).map UInt64.toNat = deltas last.toNat (vals.map UInt64.toNat) := by
  induction vals generalizing last with
  | nil => rfl
  | cons v vs ih =>
    rw [List.pairwise_cons] at hs
    simp only [deltasU, deltas, List.map_cons]
    rw [UInt64.toNat_sub_of_le _ _ (hl v (List.mem_cons_self))]
    rw [ih v hs.2 hs.1]

theorem build_spec (p : Params) (els : List (List UInt8)) (hN : els.length < 2 ^ 32) (hP : p.m_P.toNat < 64) :
    ∃ f, GCSFilter.build p els = some f ∧
      f.m_encoded = constructGcs (le64bytes p.m_siphash_k0 ++ le64bytes p.m_siphash_k1) p.m_P.toNat p.m_M.toNat els ∧
      f.m_params = p ∧ f.m_N.toNat = els.length ∧ f.m_F.toNat = els.length * p.m_M.toNat ∧
      (els ≠ [] → ∃ w, WOk w ∧ f.m_encoded = (w.Flush).m_ostream ∧
        wbits w = bytesBits (Common.CompactSize.encode els.length) ++
          (deltasU 0 (BuildHashedSet p f.m_F els)).flatMap (fun d => golombEncode p.m_P.toNat d.toNat)) := by
  have hNt : (UInt32.ofNat els.length).toNat = els.length := by
    simp only [UInt32.toNat_ofNat']; omega
  have hF : ((UInt32.ofNat els.length).toUInt64 * p.m_M.toUInt64).toNat = els.length * p.m_M.toNat := by
    rw [UInt64.toNat_mul, UInt32.toNat_toUInt64, UInt32.toNat_toUInt64, hNt]
    apply Nat.mod_eq_of_lt
    have := p.m_M.toNat_lt
    calc els.length * p.m_M.toNat < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hN this
      _ = 2 ^ 64 := by decide
  have hcs : writeCompactSize [] (UInt32.ofNat els.length).toUInt64 = Common.CompactSize.encode els.length := by
    rw [writeCompactSize_eq_encode, UInt32.toNat_toUInt64, hNt]
  have hkey : ∀ F : UInt64, F.toNat = els.length * p.m_M.toNat →
      (BuildHashedSet p F els).map UInt64.toNat =
        Bip158.sort (hashedSetConstruct (le64bytes p.m_siphash_k0 ++ le64bytes p.m_siphash_k1) p.m_M.toNat els) := by
    intro F hFv
    unfold BuildHashedSet hashedSetConstruct
    rw [sort_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro e _
    simp only [Function.comp, hashToRange_eq, hFv]
  unfold GCSFilter.build
  rw [ite_eq_right (by omega)]
  by_cases he : els = []
  · subst he
    refine ⟨_, rfl, ?_, rfl, ?_, ?_, fun h => absurd rfl h⟩
    · simp only
      rw [hcs]
      simp [constructGcs, hashedSetConstruct, Bip158.sort, deltas, packBits, pack]
    · simp only
      exact hNt
    · simp only
      exact hF
  · have hne : els.isEmpty = false := by cases els with | nil => exact absurd rfl he | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w, h1, h2, h3⟩ := encodeLoop_spec p.m_P hP
      (BuildHashedSet p ((UInt32.ofNat els.length).toUInt64 * p.m_M.toUInt64) els)
      ⟨0, 0, writeCompactSize [] (UInt32.ofNat els.length).toUInt64⟩ 0 ⟨by show (0 : Nat) < 8; decide, fun j _ => by simp⟩
    rw [h1]
    refine ⟨_, rfl, ?_, rfl, hNt, hF, fun _ => ⟨w, h2, rfl, ?_⟩⟩
    · simp only
      rw [packBits_wbits w h2, h3]
      simp only [wbits, List.take_zero, List.append_nil]
      rw [hcs, pack_append]
      unfold constructGcs
      congr 2
      have hs : (BuildHashedSet p ((UInt32.ofNat els.length).toUInt64 * p.m_M.toUInt64) els).Pairwise (· ≤ ·) :=
        sort_sorted _
      have hd := deltas_map 0 _ hs (fun _ _ => UInt64.zero_le)
      rw [show (UInt64.toNat 0) = 0 from rfl] at hd
      rw [← hkey _ hF, ← hd, List.flatMap_map]
    · rw [h3]
      simp only [wbits, List.take_zero, List.append_nil, hcs]

end GcsBuild
