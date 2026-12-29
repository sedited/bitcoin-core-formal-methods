import Sha256.CoreWrite

namespace CoreSha

open Sha256 (St BufRel hashBlocks compress)

theorem WriteBE64_eq (b : UInt64) (hb : b.toNat < 2 ^ 61) : WriteBE64 (b <<< 3) = Sha256.be64 (8 * b.toNat) := by
  simp only [WriteBE64, Sha256.be64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

theorem pad_take (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) : pad.take n = 0x80 :: List.replicate (n - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [pad, List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel]
  rw [Nat.min_eq_left (by omega)]

theorem finalize_spec (tr : TransformType) (hc : TrOK tr) (h : CSHA256) (M : List UInt8)
    (hr : BufRel h.s h.buf h.bytes.toNat M) (hl : M.length < 2 ^ 61) :
    ∃ h', Finalize tr h = some (Sha256.sha256 M, h') := by
  have hL : h.bytes.toNat = M.length := hr.1
  have hm : (h.bytes % 64).toNat = M.length % 64 := by rw [UInt64.toNat_mod, hL]; rfl
  have hn : (1 + (119 - h.bytes % 64) % 64).toNat = 1 + (119 - M.length % 64) % 64 := by
    have e1 : (119 - h.bytes % 64).toNat = 119 - M.length % 64 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; simp; omega), hm]; rfl
    have e2 : ((119 - h.bytes % 64) % 64).toNat = (119 - M.length % 64) % 64 := by
      rw [UInt64.toNat_mod, e1]; rfl
    rw [UInt64.toNat_add, e2]
    simp only [UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  have hp : pad.take (1 + (119 - h.bytes % 64) % 64).toNat =
      0x80 :: List.replicate ((119 - M.length % 64) % 64) 0 := by
    rw [hn, pad_take _ (by omega) (by omega), Nat.add_sub_cancel_left]
  obtain ⟨h1, e1, hr1⟩ := write_spec tr hc h M (0x80 :: List.replicate ((119 - M.length % 64) % 64) 0) hr
    (by simp; omega)
  have hsz := WriteBE64_eq h.bytes (by omega)
  obtain ⟨h2, e2, hr2⟩ := write_spec tr hc h1 _ (Sha256.be64 (8 * h.bytes.toNat)) hr1
    (by simp [Sha256.be64]; omega)
  refine ⟨h2, ?_⟩
  simp only [Finalize, hp, e1, hsz, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  have hpad : M ++ 0x80 :: List.replicate ((119 - M.length % 64) % 64) 0 ++ Sha256.be64 (8 * h.bytes.toNat) =
      Sha256.pad M := by
    simp only [Sha256.pad, Sha256.padTail, hL, List.append_assoc, List.cons_append,
      show 64 + 55 - M.length % 64 = 119 - M.length % 64 by omega]
  rw [hpad] at hr2
  have hmod : (Sha256.pad M).length % 64 = 0 := by
    simp only [Sha256.pad, Sha256.padTail, List.length_append, List.length_cons, List.length_replicate, Sha256.be64,
      List.length_nil]
    omega
  rw [hr2.2.2.1, Sha256.full_of_mod _ hmod]
  rfl

theorem fold_spec (tr : TransformType) (hc : TrOK tr) :
    ∀ (ws : List (List UInt8)) (h : CSHA256) (M : List UInt8), BufRel h.s h.buf h.bytes.toNat M →
      (M ++ ws.flatten).length < 2 ^ 64 →
      ∃ h', ws.foldl (fun st d => st.bind fun h => Write tr h d) (some h) = some h' ∧
        BufRel h'.s h'.buf h'.bytes.toNat (M ++ ws.flatten)
  | [], h, M, hr, _ => ⟨h, rfl, by simpa using hr⟩
  | d :: ws, h, M, hr, hl => by
    obtain ⟨h1, e1, hr1⟩ := write_spec tr hc h M d hr (by simp at hl ⊢; omega)
    obtain ⟨h2, e2, hr2⟩ := fold_spec tr hc ws h1 (M ++ d) hr1 (by simp at hl ⊢; omega)
    refine ⟨h2, ?_, ?_⟩
    · simp only [List.foldl_cons, Option.bind_some, e1]
      exact e2
    · simpa [List.append_assoc] using hr2

theorem rel_reset (h : CSHA256) (hb : h.buf.length = 64) :
    BufRel (Reset h).s (Reset h).buf (Reset h).bytes.toNat [] :=
  ⟨rfl, hb, rfl, by simp [Sha256.rest, Reset]⟩

theorem csha256_spec (tr : TransformType) (hc : TrOK tr) (h : CSHA256) (hb : h.buf.length = 64)
    (ws : List (List UInt8)) (hl : ws.flatten.length < 2 ^ 61) :
    ((ws.foldl (fun st d => st.bind fun h => Write tr h d) (some (Reset h))).bind (Finalize tr)).map Prod.fst =
      some (Sha256.sha256 ws.flatten) := by
  obtain ⟨h1, e1, hr1⟩ := fold_spec tr hc ws _ [] (rel_reset h hb) (by simp only [List.nil_append]; omega)
  rw [List.nil_append] at hr1
  obtain ⟨h2, e2⟩ := finalize_spec tr hc h1 _ hr1 hl
  rw [e1, Option.bind_some, e2]
  rfl

theorem create_eq_reset (buf : List UInt8) (h : CSHA256) (hb : h.buf = buf) : create buf = Reset h := by
  subst hb; rfl

theorem TaggedHash_spec (tr : TransformType) (hc : TrOK tr) (wbuf hbuf tag : List UInt8) (hw : wbuf.length = 64)
    (hh : hbuf.length = 64) (ht : tag.length < 2 ^ 61) :
    ∃ w, TaggedHash tr wbuf hbuf tag = some w ∧
      BufRel w.s w.buf w.bytes.toNat (Sha256.sha256 tag ++ Sha256.sha256 tag) := by
  have hr0 : BufRel (create hbuf).s (create hbuf).buf (create hbuf).bytes.toNat [] := rel_reset ⟨Initialize, hbuf, 0⟩ hh
  obtain ⟨h1, e1, hr1⟩ := write_spec tr hc _ [] tag hr0 (by simp; omega)
  rw [List.nil_append] at hr1
  obtain ⟨h2, e2⟩ := finalize_spec tr hc h1 _ hr1 ht
  have hw0 : BufRel (create wbuf).s (create wbuf).buf (create wbuf).bytes.toNat [] := rel_reset ⟨Initialize, wbuf, 0⟩ hw
  have hl32 := Sha256.sha256_len tag
  obtain ⟨w1, f1, hw1⟩ := write_spec tr hc _ [] (Sha256.sha256 tag) hw0 (by simp [hl32])
  rw [List.nil_append] at hw1
  obtain ⟨w2, f2, hw2⟩ := write_spec tr hc w1 _ (Sha256.sha256 tag) hw1 (by simp [hl32])
  refine ⟨w2, ?_, hw2⟩
  simp only [TaggedHash, e1, e2, f1, f2, Option.bind_eq_bind, Option.bind_some]

theorem ComputeTapTweakHash_spec (tr : TransformType) (hc : TrOK tr) (hasher : CSHA256) (P keydata : List UInt8)
    (hr : BufRel hasher.s hasher.buf hasher.bytes.toNat P) (hP : P.length = 64) (hk : keydata.length = 32)
    (merkle_root : Option (List UInt8)) (hm : ∀ r, merkle_root = some r → r.length = 32) :
    ComputeTapTweakHash tr hasher keydata merkle_root = some (Sha256.sha256 (P ++ keydata ++ merkle_root.getD [])) := by
  obtain ⟨w1, e1, hr1⟩ := write_spec tr hc hasher P keydata hr (by omega)
  cases merkle_root with
  | none =>
    obtain ⟨w2, e2⟩ := finalize_spec tr hc w1 _ hr1 (by simp; omega)
    simp only [ComputeTapTweakHash, GetSHA256, e1, e2, Option.getD_none, List.append_nil, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]
  | some root =>
    have hroot := hm root rfl
    obtain ⟨w2, e2, hr2⟩ := write_spec tr hc w1 _ root hr1 (by simp; omega)
    obtain ⟨w3, e3⟩ := finalize_spec tr hc w2 _ hr2 (by simp; omega)
    simp only [ComputeTapTweakHash, GetSHA256, e1, e2, e3, Option.getD_some, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]

theorem tap_tweak_hash_spec (wbuf hbuf : List UInt8) (hw : wbuf.length = 64) (hh : hbuf.length = 64) :
    ∃ hasher, TaggedHash generic wbuf hbuf tapTweakTag = some hasher ∧
      ∀ tr, TrOK tr → ∀ (keydata : List UInt8), keydata.length = 32 → ∀ (merkle_root : Option (List UInt8)),
        (∀ r, merkle_root = some r → r.length = 32) →
        ComputeTapTweakHash tr hasher keydata merkle_root =
          some (taggedHashSpec tapTweakTag (keydata ++ merkle_root.getD [])) := by
  obtain ⟨w, e, hr⟩ := TaggedHash_spec generic generic_ok wbuf hbuf tapTweakTag hw hh (by decide)
  refine ⟨w, e, fun tr hc keydata hk mr hm => ?_⟩
  rw [ComputeTapTweakHash_spec tr hc w _ keydata hr (by simp [Sha256.sha256_len]) hk mr hm, taggedHashSpec,
    List.append_assoc]

end CoreSha
