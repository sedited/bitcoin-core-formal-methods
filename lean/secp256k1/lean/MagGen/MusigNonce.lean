import MagGen.MusigImpl
import MagGen.MusigSpec
import Sign.BipNonce
import Sign.SigSign

namespace MagGen

open Sha256 Scalar Field
open Libsecp (Sha sha256_write sha256_finalize sha256_transform sha256_initialize_midstate)

def musigAuxTag : List UInt8 := "MuSig/aux".toUTF8.toList

def musigNonceTag : List UInt8 := "MuSig/nonce".toUTF8.toList

def keyaggListTag : List UInt8 := "KeyAgg list".toUTF8.toList

def keyaggCoefTag : List UInt8 := "KeyAgg coefficient".toUTF8.toList

theorem musig_aux_mid : hashBlocks IV (Sign.tagPrefix musigAuxTag) = musig_aux_midstate := by decide +kernel

theorem musig_nonce_mid : hashBlocks IV (Sign.tagPrefix musigNonceTag) = musig_nonce_midstate := by decide +kernel

theorem keyagglist_mid : hashBlocks IV (Sign.tagPrefix keyaggListTag) = musig_keyagglist_midstate := by
  decide +kernel

theorem keyaggcoef_mid : hashBlocks IV (Sign.tagPrefix keyaggCoefTag) = musig_keyaggcoef_midstate := by
  decide +kernel

def helperBytes (prefix_size : Nat) (data : Option (List UInt8)) (len : Nat) : List UInt8 :=
  match data with
  | some d => List.replicate (prefix_size - 1) 0 ++ [len.toUInt8] ++ d.take len
  | none => List.replicate (prefix_size - 1) 0 ++ [0]

theorem helperBytes_len (prefix_size : Nat) (data : Option (List UInt8)) (len : Nat) :
    (helperBytes prefix_size data len).length ≤ prefix_size + len + 1 := by
  cases data <;> simp only [helperBytes, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_take] <;> omega

theorem helper_spec (chk : Bool) (sha : Sha) (M : List UInt8) (hr : BufRel sha.s sha.buf sha.bytes.toNat M)
    (prefix_size : Nat) (h1 : 1 ≤ prefix_size) (h8 : prefix_size ≤ 8) (data : Option (List UInt8)) (len : Nat)
    (hl : M.length + prefix_size + len < 2 ^ 61) :
    ∃ sha', nonce_function_musig_helper chk sha prefix_size data len = some sha' ∧
      BufRel sha'.s sha'.buf sha'.bytes.toNat (M ++ helperBytes prefix_size data len) := by
  obtain ⟨s1, e1, r1⟩ := MagGen.write_ok chk sha M (List.replicate (prefix_size - 1) 0) hr (by simp; omega)
  unfold nonce_function_musig_helper
  rw [vbind _ (by simp [h1, h8]), e1, obind]
  cases data with
  | none =>
    obtain ⟨s2, e2, r2⟩ := MagGen.write_ok chk s1 _ [0] r1 (by simp; omega)
    exact ⟨s2, e2, by simpa [helperBytes, List.append_assoc] using r2⟩
  | some d =>
    obtain ⟨s2, e2, r2⟩ := MagGen.write_ok chk s1 _ [len.toUInt8] r1 (by simp; omega)
    obtain ⟨s3, e3, r3⟩ := MagGen.write_ok chk s2 _ (d.take len) r2
      (by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        List.length_take]; omega)
    refine ⟨s3, ?_, by simpa [helperBytes, List.append_assoc] using r3⟩
    simp only
    rw [e2, obind, e3]

theorem rand_spec (chk : Bool) (sr : List UInt8) (hsr : sr.length = 32) (sk : Option (List UInt8))
    (hsk : ∀ s, sk = some s → s.length = 32) :
    nonce_function_musig_rand chk sr sk = some (bip327Rand sr sk) := by
  cases sk with
  | none =>
    simp only [nonce_function_musig_rand, bip327Rand, List.take_of_length_le (le_of_eq hsr)]
    rfl
  | some s =>
    obtain ⟨a1, f1, q1⟩ := Sign.midstate_rel chk (Sign.tagPrefix musigAuxTag) (Sign.tagPrefix_len _) _ musig_aux_mid
    obtain ⟨a2, f2, q2⟩ := MagGen.write_ok chk a1 _ sr q1 (by rw [Sign.tagPrefix_len, hsr]; omega)
    obtain ⟨a3, f3⟩ := MagGen.fin_ok chk a2 _ q2 (by rw [List.length_append, Sign.tagPrefix_len, hsr]; omega)
    simp only [nonce_function_musig_rand]
    rw [f1, obind, List.take_of_length_le (le_of_eq hsr), f2, obind, f3, obind]
    simp only [bip327Rand]
    rw [Sign.xor32_eq _ _ (Sha256.sha256_len _) (hsk s rfl), Sign.xorB_comm, Sign.tagged_eq]
    rfl

theorem rand_len (sr : List UInt8) (hsr : sr.length = 32) (sk : Option (List UInt8))
    (hsk : ∀ s, sk = some s → s.length = 32) : (bip327Rand sr sk).length = 32 := by
  cases sk with
  | none => exact hsr
  | some s => exact Sign.xorB_len _ _ (hsk s rfl) (Sign.tag_len _ _)

def msgBytes : Option (List UInt8) → List UInt8
  | some m => [1] ++ helperBytes 8 (some m) 32
  | none => [0]

theorem msgBytes_len (msg : Option (List UInt8)) : (msgBytes msg).length ≤ 42 := by
  cases msg with
  | none => simp [msgBytes]
  | some m =>
    have := helperBytes_len 8 (some m) 32
    simp only [msgBytes, List.length_append, List.length_cons, List.length_nil]
    omega

theorem msg_spec (chk : Bool) (sha : Sha) (M : List UInt8) (hr : BufRel sha.s sha.buf sha.bytes.toNat M)
    (msg : Option (List UInt8)) (hl : M.length + 42 < 2 ^ 61) :
    ∃ sha', nonce_function_musig_msg chk sha msg = some sha' ∧
      BufRel sha'.s sha'.buf sha'.bytes.toNat (M ++ msgBytes msg) := by
  unfold nonce_function_musig_msg
  cases msg with
  | none =>
    obtain ⟨s1, e1, r1⟩ := MagGen.write_ok chk sha M [0] hr (by simp; omega)
    exact ⟨s1, by simpa using e1, r1⟩
  | some m =>
    obtain ⟨s1, e1, r1⟩ := MagGen.write_ok chk sha M [1] hr (by simp; omega)
    obtain ⟨s2, e2, r2⟩ := helper_spec chk s1 _ r1 8 (by decide) (by decide) (some m) 32 (by simp; omega)
    refine ⟨s2, ?_, by simpa [msgBytes, List.append_assoc] using r2⟩
    simp only [Option.isSome_some, ite_true]
    rw [e1, obind, e2]

theorem b32_mbget (l : List UInt8) (hl : l.length = 32) : b32 (bget l) = bval l := Sign.b32_bget l hl

theorem k_spec (chk : Bool) (sha : Sha) (M : List UInt8) (hr : BufRel sha.s sha.buf sha.bytes.toNat M) (i : UInt8)
    (hl : M.length + 1 < 2 ^ 61) :
    ∃ k, nonce_function_musig_k chk sha i = some k ∧ sval k = Spec.beNat (sha256 (M ++ [i])) % N := by
  obtain ⟨s1, e1, r1⟩ := MagGen.write_ok chk sha M [i] hr (by simp; omega)
  obtain ⟨s2, e2⟩ := MagGen.fin_ok chk s1 _ r1 (by simp; omega)
  obtain ⟨k, ek, hk⟩ := set_b32_spec chk (bget (sha256 (M ++ [i])))
  refine ⟨k, ?_, ?_⟩
  · unfold nonce_function_musig_k
    rw [e1, obind, e2, obind]
    dsimp only
    rw [ek, obind]
    rfl
  · rw [hk, Top.beNat_eq, b32_mbget _ (Sha256.sha256_len _)]

theorem lenBytes_one (v : Nat) (hv : v < 256) : lenBytes 1 v = [v.toUInt8] := by
  simp [lenBytes, Nat.mod_eq_of_lt hv]

theorem lenBytes_8_32 : lenBytes 8 32 = List.replicate 7 0 ++ [32] := by decide

theorem lenBytes_4_32 : lenBytes 4 32 = List.replicate 3 0 ++ [32] := by decide

theorem lenBytes_4_0 : lenBytes 4 0 = List.replicate 3 0 ++ [0] := by decide

theorem input_eq (sr : List UInt8) (sk : Option (List UInt8)) (pk : List UInt8) (hpk : pk.length = 33)
    (agg msg extra : Option (List UInt8)) (hagg : ∀ a, agg = some a → a.length = 32)
    (hmsg : ∀ m, msg = some m → m.length = 32) (hextra : ∀ e, extra = some e → e.length = 32) (i : Nat)
    (hi : i < 256) :
    bip327Rand sr sk ++ helperBytes 1 (some pk) 33 ++ helperBytes 1 agg 32 ++ msgBytes msg ++
      helperBytes 4 extra 32 ++ [i.toUInt8] = bip327NonceInput sr sk pk agg msg extra i := by
  have hp : helperBytes 1 (some pk) 33 = lenBytes 1 pk.length ++ pk := by
    rw [hpk, lenBytes_one 33 (by decide)]
    simp [helperBytes, List.take_of_length_le (le_of_eq hpk)]
  have ha : helperBytes 1 agg 32 = lenBytes 1 (agg.getD []).length ++ agg.getD [] := by
    cases agg with
    | none => rfl
    | some a =>
      have h := hagg a rfl
      simp only [helperBytes, Option.getD_some, h, lenBytes_one 32 (by decide), List.take_of_length_le (le_of_eq h)]
      rfl
  have hm : msgBytes msg = bip327MsgPrefixed msg := by
    cases msg with
    | none => rfl
    | some m =>
      have h := hmsg m rfl
      simp only [msgBytes, bip327MsgPrefixed, helperBytes, h, lenBytes_8_32, List.take_of_length_le (le_of_eq h)]
      rfl
  have he : helperBytes 4 extra 32 = lenBytes 4 (extra.getD []).length ++ extra.getD [] := by
    cases extra with
    | none => simp only [helperBytes, Option.getD_none, List.length_nil, lenBytes_4_0, List.append_nil]
    | some e =>
      have h := hextra e rfl
      simp only [helperBytes, Option.getD_some, h, lenBytes_4_32, List.take_of_length_le (le_of_eq h)]
      rfl
  rw [hp, ha, hm, he, ← lenBytes_one i hi]
  simp only [bip327NonceInput, List.append_assoc]

theorem nonce_function_musig_spec (chk : Bool) (sr : List UInt8) (hsr : sr.length = 32)
    (msg sk : Option (List UInt8)) (pk : List UInt8) (hpk : pk.length = 33) (agg extra : Option (List UInt8))
    (hsk : ∀ s, sk = some s → s.length = 32) (hagg : ∀ a, agg = some a → a.length = 32)
    (hmsg : ∀ m, msg = some m → m.length = 32) (hextra : ∀ e, extra = some e → e.length = 32) :
    ∃ k0 k1, nonce_function_musig chk sr msg sk pk agg extra = some (k0, k1) ∧
      sval k0 = bip327NonceK sr sk pk agg msg extra 0 ∧ sval k1 = bip327NonceK sr sk pk agg msg extra 1 := by
  have hrl := rand_len sr hsr sk hsk
  obtain ⟨h1, e1, r1⟩ := Sign.midstate_rel chk (Sign.tagPrefix musigNonceTag) (Sign.tagPrefix_len _) _ musig_nonce_mid
  obtain ⟨h2, e2, r2⟩ := MagGen.write_ok chk h1 _ (bip327Rand sr sk) r1 (by rw [Sign.tagPrefix_len, hrl]; omega)
  have l2 : (Sign.tagPrefix musigNonceTag ++ bip327Rand sr sk).length = 96 := by
    rw [List.length_append, Sign.tagPrefix_len, hrl]
  obtain ⟨h3, e3, r3⟩ := helper_spec chk h2 _ r2 1 (by decide) (by decide) (some pk) 33 (by rw [l2]; omega)
  have l3 := helperBytes_len 1 (some pk) 33
  obtain ⟨h4, e4, r4⟩ := helper_spec chk h3 _ r3 1 (by decide) (by decide) agg 32
    (by rw [List.length_append, l2]; omega)
  have l4 := helperBytes_len 1 agg 32
  obtain ⟨h5, e5, r5⟩ := msg_spec chk h4 _ r4 msg (by simp only [List.length_append] at l2 ⊢; omega)
  have l5 := msgBytes_len msg
  obtain ⟨h6, e6, r6⟩ := helper_spec chk h5 _ r5 4 (by decide) (by decide) extra 32
    (by simp only [List.length_append] at l2 ⊢; omega)
  have l6 := helperBytes_len 4 extra 32
  obtain ⟨k0, ek0, hk0⟩ := k_spec chk h6 _ r6 0 (by simp only [List.length_append] at l2 ⊢; omega)
  obtain ⟨k1, ek1, hk1⟩ := k_spec chk h6 _ r6 1 (by simp only [List.length_append] at l2 ⊢; omega)
  refine ⟨k0, k1, ?_, ?_, ?_⟩
  · unfold nonce_function_musig
    rw [rand_spec chk sr hsr sk hsk, obind, e1, obind, e2, obind, e3, obind, e4, obind, e5, obind, e6, obind, ek0,
      obind, ek1]
    rfl
  · rw [hk0, bip327NonceK, Sign.tagged_eq, show Spec.n = N by decide, ← input_eq sr sk pk hpk agg msg extra hagg hmsg hextra 0
      (by decide)]
    simp only [List.append_assoc]
    rfl
  · rw [hk1, bip327NonceK, Sign.tagged_eq, show Spec.n = N by decide, ← input_eq sr sk pk hpk agg msg extra hagg hmsg hextra 1
      (by decide)]
    simp only [List.append_assoc]
    rfl

end MagGen
