import Sign.Hmac
import Top.Xonly
import Top.Sig

namespace Sign

open MagGen Libsecp Spec Scalar Top Field

theorem b32_at (l : List UInt8) (hl : l.length = 32) : b32 (at32 l 0) = beNat l := by
  rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), beNat_eq]

theorem msgmod_spec (chk : Bool) (msg32 : List UInt8) (hm : msg32.length = 32) :
    ∃ m, set_b32 chk (at32 msg32 0) = some (m, if N ≤ beNat msg32 then 1 else 0) ∧ sval m = beNat msg32 % n ∧
      get_b32 chk m = some (bits2octets n msg32) := by
  obtain ⟨m, em, mv⟩ := set_b32_spec chk (at32 msg32 0)
  rw [b32_at msg32 hm] at em mv
  have hml : sval m < N := by rw [mv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk m hml
  refine ⟨m, em, mv, ?_⟩
  rw [el, bits2octets, int2octets, bits2int, ← be32_bval l ll, lv, mv]
  rfl

theorem opt_take (data : Option (List UInt8)) :
    (data.getD []).length ≤ 32 → (match data with | some d => d.take 32 | none => []) = data.getD [] := by
  intro h
  cases data with
  | none => rfl
  | some d => exact List.take_of_length_le h

theorem nonce_rfc6979_spec (chk : Bool) (msg32 key32 : List UInt8) (hm : msg32.length = 32)
    (hk : key32.length = 32) (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32)
    (counter : UInt32) :
    nonce_function_rfc6979 chk msg32 key32 none data counter =
      some (1, drbgT (drbgInit (key32 ++ bits2octets n msg32 ++ data.getD [])) counter.toNat) := by
  obtain ⟨m, em, -, eg⟩ := msgmod_spec chk msg32 hm
  have hbl : (bits2octets n msg32).length = 32 := by simp [bits2octets, int2octets, be32]
  have hgo : ∀ ext : List UInt8, ext.length ≤ 32 → rfc6979_initialize chk (key32 ++ bits2octets n msg32 ++ ext) >>=
      (fun rng => gen_n chk counter.toNat rng >>= fun x => pure ((1 : Int), x.1)) =
      some (1, drbgT (drbgInit (key32 ++ bits2octets n msg32 ++ ext)) counter.toNat) := by
    intro ext hext
    rw [rfc_init_spec chk _ (by simp only [List.length_append, hk, hbl]; omega), rbind]
    obtain ⟨st, e⟩ := gen_n_spec chk counter.toNat _ (init_ok _)
    rw [e, rbind]
    rfl
  unfold nonce_function_rfc6979
  rw [em, obind]
  dsimp only
  rw [eg, obind, List.take_of_length_le (le_of_eq hk)]
  cases data with
  | none =>
    dsimp only
    simpa only [List.append_nil, Option.getD_none] using hgo [] (by simp)
  | some d =>
    have h32 := hd d rfl
    simp only [List.append_nil, List.take_of_length_le (le_of_eq h32), Option.getD_some]
    exact hgo d (le_of_eq h32)

end Sign
