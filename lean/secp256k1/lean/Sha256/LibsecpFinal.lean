import Sha256.LibsecpWrite

namespace Libsecp

open Sha256 (St BufRel hashBlocks compress)

theorem sizedesc_eq (b : UInt64) (hb : b.toNat < 2 ^ 61) :
    write_be32 (b >>> 29).toUInt32 ++ write_be32 (b <<< 3).toUInt32 = Sha256.be64 (8 * b.toNat) := by
  simp only [write_be32, Sha256.be64, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', UInt32.toNat_toUInt8, UInt64.toNat_toUInt32, UInt32.toNat_shiftRight,
      UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
      UInt32.toNat_ofNat, UInt64.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

theorem pad_take (n : Nat) (h1 : 1 ≤ n) (h2 : n ≤ 64) : pad.take n = 0x80 :: List.replicate (n - 1) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [pad, List.take_succ_cons, List.take_replicate, Nat.add_sub_cancel]
  rw [Nat.min_eq_left (by omega)]

theorem finalize_spec (chk : Bool) (comp : Comp) (hc : CompOK comp) (h : Sha) (M : List UInt8)
    (hr : BufRel h.s h.buf h.bytes.toNat M) (hl : M.length < 2 ^ 61) :
    ∃ h', sha256_finalize chk comp h = some (Sha256.sha256 M, h') := by
  have hL : h.bytes.toNat = M.length := hr.1
  have hv : vcheck chk (decide (h.bytes < (1 : UInt64) <<< 61)) = some () := by
    simp only [vcheck, UInt64.lt_iff_toNat_lt, hL]
    simp only [show ((1 : UInt64) <<< 61).toNat = 2 ^ 61 from rfl]
    simp [hl]
  have hm : (h.bytes % 64).toNat = M.length % 64 := by rw [UInt64.toNat_mod, hL]; rfl
  have hn : (1 + (119 - h.bytes % 64) % 64).toNat = 1 + (119 - M.length % 64) % 64 := by
    have e1 : (119 - h.bytes % 64).toNat = 119 - M.length % 64 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hm]; simp; omega), hm]; rfl
    have e2 : ((119 - h.bytes % 64) % 64).toNat = (119 - M.length % 64) % 64 := by
      rw [UInt64.toNat_mod, e1]; rfl
    rw [UInt64.toNat_add, e2]
    simp only [UInt64.toNat_one]
    exact Nat.mod_eq_of_lt (by omega)
  have hp : pad.take (1 + (119 - h.bytes % 64) % 64).toNat = 0x80 :: List.replicate ((119 - M.length % 64) % 64) 0 := by
    rw [hn, pad_take _ (by omega) (by omega), Nat.add_sub_cancel_left]
  obtain ⟨h1, e1, hr1⟩ := write_spec chk comp hc h M (0x80 :: List.replicate ((119 - M.length % 64) % 64) 0) hr
    (by simp; omega)
  have hsz := sizedesc_eq h.bytes (by omega)
  obtain ⟨h2, e2, hr2⟩ := write_spec chk comp hc h1 _ (Sha256.be64 (8 * h.bytes.toNat)) hr1
    (by simp [Sha256.be64]; omega)
  refine ⟨{ h2 with s := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }, ?_⟩
  simp only [sha256_finalize, hv, hp, e1, hsz, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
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

theorem fold_spec (chk : Bool) (comp : Comp) (hc : CompOK comp) :
    ∀ (ws : List (List UInt8)) (h : Sha) (M : List UInt8), BufRel h.s h.buf h.bytes.toNat M →
      (M ++ ws.flatten).length < 2 ^ 64 →
      ∃ h', ws.foldl (fun st d => st.bind fun h => sha256_write chk comp h d) (some h) = some h' ∧
        BufRel h'.s h'.buf h'.bytes.toNat (M ++ ws.flatten)
  | [], h, M, hr, _ => ⟨h, rfl, by simpa using hr⟩
  | d :: ws, h, M, hr, hl => by
    obtain ⟨h1, e1, hr1⟩ := write_spec chk comp hc h M d hr (by simp at hl ⊢; omega)
    obtain ⟨h2, e2, hr2⟩ := fold_spec chk comp hc ws h1 (M ++ d) hr1 (by simp at hl ⊢; omega)
    refine ⟨h2, ?_, ?_⟩
    · simp only [List.foldl_cons, Option.bind_some, e1]
      exact e2
    · simpa [List.append_assoc] using hr2

theorem sha256_spec (chk : Bool) (h : Sha) (hb : h.buf.length = 64) (ws : List (List UInt8))
    (hl : ws.flatten.length < 2 ^ 61) :
    ((ws.foldl (fun st d => st.bind fun h => sha256_write chk sha256_transform h d)
      (some (sha256_initialize h))).bind (sha256_finalize chk sha256_transform)).map Prod.fst =
      some (Sha256.sha256 ws.flatten) := by
  have hr : BufRel (sha256_initialize h).s (sha256_initialize h).buf (sha256_initialize h).bytes.toNat [] :=
    ⟨rfl, hb, rfl, by simp [Sha256.rest, sha256_initialize]⟩
  obtain ⟨h1, e1, hr1⟩ := fold_spec chk _ transform_ok ws _ [] hr (by simp only [List.nil_append]; omega)
  rw [List.nil_append] at hr1
  obtain ⟨h2, e2⟩ := finalize_spec chk _ transform_ok h1 _ hr1 hl
  rw [e1, Option.bind_some, e2]
  rfl

end Libsecp
