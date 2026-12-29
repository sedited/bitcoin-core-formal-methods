import Ell.Impl
import Ell.Spec
import MagGen.Rng
import Sign.BipNonce

namespace Ell

open Libsecp MagGen
open Sha256 (St BufRel hashBlocks)

theorem finalize_bytes (chk : Bool) (comp : Comp) (hc : CompOK comp) (h : Sha) (M : List UInt8)
    (hr : BufRel h.s h.buf h.bytes.toNat M) (hl : M.length < 2 ^ 61) :
    ∃ h', sha256_finalize chk comp h = some (Sha256.sha256 M, h') ∧ h'.bytes.toNat = (Sha256.pad M).length := by
  have hL : h.bytes.toNat = M.length := hr.1
  have hv : vcheck chk (decide (h.bytes < (1 : UInt64) <<< 61)) = some () := by
    simp only [vcheck, UInt64.lt_iff_toNat_lt, hL]
    simp only [show ((1 : UInt64) <<< 61).toNat = 2 ^ 61 from rfl]
    simp only [decide_eq_true hl, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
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
  obtain ⟨h1, e1, hr1⟩ := write_spec chk comp hc h M (0x80 :: List.replicate ((119 - M.length % 64) % 64) 0) hr
    (by simp; omega)
  have hsz := sizedesc_eq h.bytes (by omega)
  obtain ⟨h2, e2, hr2⟩ := write_spec chk comp hc h1 _ (Sha256.be64 (8 * h.bytes.toNat)) hr1
    (by simp [Sha256.be64]; omega)
  refine ⟨{ h2 with s := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ }, ?_, ?_⟩
  · simp only [sha256_finalize, hv, hp, e1, hsz, e2, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    have hpad : M ++ 0x80 :: List.replicate ((119 - M.length % 64) % 64) 0 ++ Sha256.be64 (8 * h.bytes.toNat) =
        Sha256.pad M := by
      simp only [Sha256.pad, Sha256.padTail, hL, List.append_assoc, List.cons_append,
        show 64 + 55 - M.length % 64 = 119 - M.length % 64 by omega]
    rw [hpad] at hr2
    have hmod : (Sha256.pad M).length % 64 = 0 := by
      simp only [Sha256.pad, Sha256.padTail, List.length_append, List.length_cons, List.length_replicate,
        Sha256.be64, List.length_nil]
      omega
    rw [hr2.2.2.1, Sha256.full_of_mod _ hmod]
    rfl
  · have hpad : M ++ 0x80 :: List.replicate ((119 - M.length % 64) % 64) 0 ++ Sha256.be64 (8 * h.bytes.toNat) =
        Sha256.pad M := by
      simp only [Sha256.pad, Sha256.padTail, hL, List.append_assoc, List.cons_append,
        show 64 + 55 - M.length % 64 = 119 - M.length % 64 by omega]
    rw [hpad] at hr2
    exact hr2.1

theorem pad_len (X : List UInt8) (h : X.length % 64 ≤ 55) : (Sha256.pad X).length = 64 * (X.length / 64 + 1) := by
  simp only [Sha256.pad, Sha256.padTail, List.length_append, List.length_cons, List.length_replicate,
    Sha256.be64, List.length_nil]
  omega

theorem le4_len (c : ℕ) : (Spec.le4 c).length = 4 := rfl

theorem buf4_eq (cnt : UInt32) :
    [cnt.toUInt8, (cnt >>> 8).toUInt8, (cnt >>> 16).toUInt8, (cnt >>> 24).toUInt8] = Spec.le4 cnt.toNat := by
  simp only [Spec.le4, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.toUInt8,
      UInt8.toNat_ofNat', UInt32.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega

theorem prng_spec (chk : Bool) (hasher : Sha) (M : List UInt8) (hr : BufRel hasher.s hasher.buf hasher.bytes.toNat M)
    (hl : M.length < 2 ^ 40) (hm : M.length % 64 ≤ 51) (cnt : UInt32) :
    prng chk hasher cnt = some (Sha256.sha256 (M ++ Spec.le4 cnt.toNat)) := by
  obtain ⟨h1, e1, r1⟩ := write_ok chk hasher M (Spec.le4 cnt.toNat) hr (by rw [le4_len]; omega)
  obtain ⟨h2, e2, b2⟩ := finalize_bytes chk _ transform_ok h1 _ r1 (by rw [List.length_append, le4_len]; omega)
  have hb : h2.bytes >>> 6 = hasher.bytes >>> 6 + 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_shiftRight, b2,
      pad_len _ (by rw [List.length_append, le4_len]; omega), hr.1, List.length_append, le4_len]
    simp only [UInt64.toNat_one, show (6 : UInt64).toNat % 64 = 6 from rfl, Nat.shiftRight_eq_div_pow, Nat.reducePow]
    omega
  unfold prng
  dsimp only
  rw [buf4_eq, e1, rbind, e2, rbind]
  simp only [hb, beq_self_eq_true, vcheck, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  rfl

def createTag : List UInt8 := "secp256k1_ellswift_create".toUTF8.toList

def bip324TagB : List UInt8 := "bip324_ellswift_xonly_ecdh".toUTF8.toList

theorem create_mid : hashBlocks Sha256.IV (Sign.tagPrefix createTag) = create_midstate := by decide +kernel

theorem bip324_mid : hashBlocks Sha256.IV (Sign.tagPrefix bip324TagB) = bip324_midstate := by decide +kernel

theorem xdh_hash_spec (chk : Bool) (x32 a b : List UInt8) (hx : x32.length = 32) (ha : a.length = 64)
    (hb : b.length = 64) :
    xdh_hash_function_bip324 chk x32 a b = some (1, Spec.taggedHash Spec.bip324Tag (a ++ b ++ x32)) := by
  obtain ⟨h1, e1, r1⟩ := Sign.midstate_rel chk (Sign.tagPrefix bip324TagB) (Sign.tagPrefix_len _) _ bip324_mid
  obtain ⟨h2, e2, r2⟩ := write_ok chk h1 _ a r1 (by rw [Sign.tagPrefix_len, ha]; omega)
  obtain ⟨h3, e3, r3⟩ := write_ok chk h2 _ b r2 (by rw [List.length_append, Sign.tagPrefix_len, ha, hb]; omega)
  obtain ⟨h4, e4, r4⟩ := write_ok chk h3 _ x32 r3
    (by rw [List.length_append, List.length_append, Sign.tagPrefix_len, ha, hb, hx]; omega)
  obtain ⟨h5, e5⟩ := fin_ok chk h4 _ r4
    (by rw [List.length_append, List.length_append, List.length_append, Sign.tagPrefix_len, ha, hb, hx]; omega)
  unfold xdh_hash_function_bip324
  rw [e1, rbind, List.take_of_length_le (le_of_eq ha), e2, rbind, List.take_of_length_le (le_of_eq hb), e3, rbind,
    List.take_of_length_le (le_of_eq hx), e4, rbind, e5, rbind, Sign.tagged_eq]
  simp only [List.append_assoc]
  rfl

end Ell
