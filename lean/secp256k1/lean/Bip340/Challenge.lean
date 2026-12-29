import Bip340.Midstate
import Scalar.Ops

namespace Bip340

open Sha256 Scalar

theorem bv_getD (l : List UInt8) : ∀ k, k ≤ l.length → Field.bv (fun i => l.getD i 0) k = Field.bval (l.take k)
  | 0, _ => by simp [Field.bv, Field.bval]
  | k + 1, h => by
    have hk : k < l.length := by omega
    rw [Field.bv, bv_getD l k (by omega), List.take_add_one, List.getElem?_eq_getElem hk,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp only [Field.bval, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Option.getD_some]

theorem digest_length (s : St) : (digest s).length = 32 := by simp [digest, out32]

theorem sha256_length (m : List UInt8) : (sha256 m).length = 32 := digest_length _

theorem schnorrsig_challenge_spec (chk : Bool) (I : Sha256Impl) (h3 : H3 I) (r32 pk32 msg : List UInt8)
    (hr : r32.length = 32) (hp : pk32.length = 32) (hm : msg.length < 2 ^ 61 - 128) :
    ∃ e, schnorrsig_challenge chk I r32 msg pk32 = some e ∧
      sval e = int (tagged_hash challengeTag (r32 ++ pk32 ++ msg)) % N := by
  have key : I.finalize (I.write (I.write (I.write (schnorrsig_sha256_tagged I) r32) pk32) msg) =
      some (tagged_hash challengeTag (r32 ++ pk32 ++ msg)) := by
    have h := h3 challengePrefix [r32, pk32, msg] (by rw [challengePrefix_length])
      (by simp [challengePrefix_length, hr, hp]; omega)
    rw [midstate_spec.1, midstate_spec.2] at h
    simp only [List.foldl, List.flatten_cons, List.flatten_nil, List.append_nil] at h
    rw [schnorrsig_sha256_tagged, h, tagged_hash, challengePrefix]
    simp only [List.append_assoc]
  obtain ⟨e, he, hv⟩ := set_b32_spec chk (fun i => (tagged_hash challengeTag (r32 ++ pk32 ++ msg)).getD i 0)
  refine ⟨e, ?_, ?_⟩
  · simp only [schnorrsig_challenge, key, he, bind, Option.bind, pure]
  · rw [hv, Field.b32, bv_getD _ 32 (by rw [tagged_hash, sha256_length]; exact Nat.le_refl _),
      List.take_of_length_le (by rw [tagged_hash, sha256_length]; exact Nat.le_refl _)]
    rfl

end Bip340
