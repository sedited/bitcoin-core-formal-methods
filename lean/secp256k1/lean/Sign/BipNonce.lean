import Sign.Impl
import Sign.Spec
import Bip340.LibsecpImpl
import MagGen.Rng
import Top.ShaEq
import Sign.BipMid

namespace Sign

open Sha256 Libsecp MagGen

theorem tagged_eq (tag : String) (m : List UInt8) :
    Spec.taggedHash tag m = sha256 (tagPrefix tag.toUTF8.toList ++ m) := by
  rw [Top.taggedHash_eq, tagPrefix]

theorem midstate_rel (chk : Bool) (p : List UInt8) (hp : p.length = 64) (s : St) (hs : hashBlocks Sha256.IV p = s) :
    ∃ h, sha256_initialize_midstate chk freshSha 64 s = some h ∧ BufRel h.s h.buf h.bytes.toNat p := by
  refine ⟨{ freshSha with s := s, bytes := 64 }, ?_, ?_⟩
  · simp [sha256_initialize_midstate, Libsecp.vcheck]
  · subst hs
    have hm : p.length % 64 = 0 := by rw [hp]
    refine ⟨by rw [hp]; rfl, rfl, by rw [full_of_mod _ hm], ?_⟩
    rw [rest_of_mod _ hm]
    simp

theorem xor32_eq (a b : List UInt8) (ha : a.length = 32) (hb : b.length = 32) : xor32 a b = Spec.xorB a b := by
  apply List.ext_getElem
  · simp [xor32, Spec.xorB, ha, hb]
  · intro i h1 h2
    simp only [xor32, List.getElem_map, List.getElem_range, Spec.xorB, List.getElem_zipWith]
    have hi : i < 32 := by simpa [xor32] using h1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)]
    rfl

theorem xorB_comm (a b : List UInt8) : Spec.xorB a b = Spec.xorB b a := by
  simp only [Spec.xorB]
  rw [List.zipWith_comm]
  congr
  funext x y
  exact UInt8.xor_comm y x

theorem xorB_len (a b : List UInt8) (ha : a.length = 32) (hb : b.length = 32) : (Spec.xorB a b).length = 32 := by
  simp [Spec.xorB, ha, hb]

theorem tag_len (tag : String) (m : List UInt8) : (Spec.taggedHash tag m).length = 32 := by
  rw [tagged_eq]; exact sha256_len _

theorem nonce_bip340_spec (chk : Bool) (msg key32 pk32 : List UInt8) (hk : key32.length = 32)
    (hp : pk32.length = 32) (hm : msg.length < 2 ^ 60) (data : Option (List UInt8))
    (hd : ∀ d, data = some d → d.length = 32) :
    nonce_function_bip340 chk msg key32 pk32 (some bip340_algo) data =
      some (1, Spec.taggedHash "BIP0340/nonce"
        (Spec.xorB key32 (Spec.taggedHash "BIP0340/aux" (data.getD zeros32)) ++ pk32 ++ msg)) := by
  unfold nonce_function_bip340
  cases data with
  | none =>
    dsimp only
    rw [pure_bind]
    generalize hmk0 : xor32 key32 ZERO_MASK = mk
    have hmk : mk = Spec.xorB key32 (Spec.taggedHash "BIP0340/aux" ((none : Option (List UInt8)).getD zeros32)) := by
      rw [← hmk0, xor32_eq _ _ hk (by decide), zero_mask]
      rfl
    have hmkl : mk.length = 32 := by rw [hmk]; exact xorB_len _ _ hk (tag_len _ _)
    obtain ⟨h1, e1, r1⟩ := midstate_rel chk (tagPrefix nonceTag) (tagPrefix_len _) _ nonce_mid
    obtain ⟨h2, e2, r2⟩ := write_ok chk h1 _ mk r1 (by rw [tagPrefix_len, hmkl]; omega)
    obtain ⟨h3, e3, r3⟩ := write_ok chk h2 _ pk32 r2 (by rw [List.length_append, tagPrefix_len, hmkl, hp]; omega)
    obtain ⟨h4, e4, r4⟩ := write_ok chk h3 _ msg r3
      (by rw [List.length_append, List.length_append, tagPrefix_len, hmkl, hp]; omega)
    obtain ⟨h5, e5⟩ := fin_ok chk h4 _ r4
      (by rw [List.length_append, List.length_append, List.length_append, tagPrefix_len, hmkl, hp]; omega)
    rw [show (bip340_algo == bip340_algo) = true by decide, ite_eq_left rfl, e1, rbind, e2, rbind,
      List.take_of_length_le (le_of_eq hp), e3, rbind, e4, rbind, e5, rbind, ← hmk, tagged_eq,
      List.append_assoc, List.append_assoc, List.append_assoc]
    rfl
  | some d =>
    have hdl := hd d rfl
    obtain ⟨a1, f1, q1⟩ := midstate_rel chk (tagPrefix auxTag) (tagPrefix_len _) _ aux_mid
    obtain ⟨a2, f2, q2⟩ := write_ok chk a1 _ d q1 (by rw [tagPrefix_len, hdl]; omega)
    obtain ⟨a3, f3⟩ := fin_ok chk a2 _ q2 (by rw [List.length_append, tagPrefix_len, hdl]; omega)
    dsimp only
    rw [f1, rbind, List.take_of_length_le (le_of_eq hdl), f2, rbind, f3, rbind]
    dsimp only
    rw [pure_bind]
    generalize hmk0 : xor32 (sha256 (tagPrefix auxTag ++ d)) key32 = mk
    have hmk : mk = Spec.xorB key32 (Spec.taggedHash "BIP0340/aux" ((some d).getD zeros32)) := by
      rw [← hmk0, xor32_eq _ _ (sha256_len _) hk, xorB_comm, Option.getD_some, tagged_eq]
      rfl
    have hmkl : mk.length = 32 := by rw [hmk]; exact xorB_len _ _ hk (tag_len _ _)
    obtain ⟨h1, e1, r1⟩ := midstate_rel chk (tagPrefix nonceTag) (tagPrefix_len _) _ nonce_mid
    obtain ⟨h2, e2, r2⟩ := write_ok chk h1 _ mk r1 (by rw [tagPrefix_len, hmkl]; omega)
    obtain ⟨h3, e3, r3⟩ := write_ok chk h2 _ pk32 r2 (by rw [List.length_append, tagPrefix_len, hmkl, hp]; omega)
    obtain ⟨h4, e4, r4⟩ := write_ok chk h3 _ msg r3
      (by rw [List.length_append, List.length_append, tagPrefix_len, hmkl, hp]; omega)
    obtain ⟨h5, e5⟩ := fin_ok chk h4 _ r4
      (by rw [List.length_append, List.length_append, List.length_append, tagPrefix_len, hmkl, hp]; omega)
    rw [show (bip340_algo == bip340_algo) = true by decide, ite_eq_left rfl, e1, rbind, e2, rbind,
      List.take_of_length_le (le_of_eq hp), e3, rbind, e4, rbind, e5, rbind, ← hmk, tagged_eq,
      List.append_assoc, List.append_assoc, List.append_assoc]
    rfl

end Sign
