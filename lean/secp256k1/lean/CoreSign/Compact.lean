import CoreSign.Pub
import CoreSign.Recover

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core MagConst

theorem sign_K (d : ℕ) (hash extra : List UInt8) (F : ℕ) (x : ℕ × ℕ × ℕ) (h : ecdsaSign d hash extra F = some x) :
    ∃ k, k < n ∧ ecdsaSignK d (beNat hash % n) k = some x := by
  unfold ecdsaSign at h
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  unfold ecdsaAttempt at hi
  dsimp only at hi
  split at hi
  · rename_i hk
    exact ⟨_, hk.2, hi⟩
  · exact absurd hi (by simp)

theorem sigBytes_save (r s : ℕ) (hr : r < n) (hs : s < n) :
    sigBytes r s = signature_save (scOfNat r) (scOfNat s) := by
  rw [signature_save_spec, sval_scOfNat r (lt_trans hr (by decide)), sval_scOfNat s (lt_trans hs (by decide))]

theorem compact_check_spec (chk : Bool) (h0 : H0c) (h0f : H0) (h0v : H0n) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (hash kd : List UInt8) (hm : hash.length = 32) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (k r s rc : ℕ) (hkn : k < n)
    (hK : ecdsaSignK (beNat kd) (beNat hash % n) k = some (r, s, rc)) :
    compact_check chk ctx Ecmult.ecmult hash kd (sigBytes r s ++ [rc.toUInt8]) = some () := by
  obtain ⟨hrec, hrc4⟩ := recover_of_sign _ _ _ _ _ _ hv.1 hv.2 hkn hK
  obtain ⟨hr, hs⟩ := ecdsaSignK_lt _ _ _ _ _ _ hK
  have hP := nsmul_ne_zero_G hv
  have hr' : sval (scOfNat r) < N := by rw [sval_scOfNat r (lt_trans hr (by decide)), N_eq]; exact hr
  have hs' : sval (scOfNat s) < N := by rw [sval_scOfNat s (lt_trans hs (by decide)), N_eq]; exact hs
  unfold compact_check
  rw [ec_pubkey_create_spec chk h0 ctx hc hb kd hk, obind, ite_eq_left hv]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  rw [sigBytes_save r s hr hs, show rc.toUInt8 = UInt8.ofNat rc from rfl,
    ecdsa_recover_spec chk h0f h0v (scOfNat r) (scOfNat s) hr' hs' rc hrc4 hash hm, obind,
    sval_scOfNat r (lt_trans hr (by decide)), sval_scOfNat s (lt_trans hs (by decide))]
  unfold recoverOut
  rw [hrec]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  rw [ec_pubkey_cmp_self chk _ hP, obind]
  rfl

theorem signcompact_spec (chk : Bool) (h0 : H0c) (h0f : H0) (h0n : H0nc) (h0v : H0n) (ctx : GenCtx)
    (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (kd hash : List UInt8) (hk : kd.length = 32)
    (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) :
    CKey.SignCompact chk ctx Ecmult.ecmult F ⟨some kd, c⟩ hash =
      (ecdsaSign (beNat kd) hash [] F).map
        (fun x => (true, (27 + x.2.2 + (if c then 4 else 0)).toUInt8 :: (be32 x.1 ++ be32 x.2.1))) := by
  unfold CKey.SignCompact
  simp only
  rw [ecdsa_sign_recoverable_spec chk h0 h0n ctx hc hb F hF hash kd hm hk none (by simp), ite_eq_left hv]
  simp only [Option.getD_none]
  rcases e : ecdsaSign (beNat kd) hash [] F with _ | ⟨r, s, rc⟩
  · rfl
  · obtain ⟨k, hkn, hK⟩ := sign_K _ _ _ _ _ e
    obtain ⟨hr, hs⟩ := ecdsaSignK_lt _ _ _ _ _ _ hK
    obtain ⟨-, hrc4⟩ := recover_of_sign _ _ _ _ _ _ hv.1 hv.2 hkn hK
    rw [Option.map_some, obind]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [recoverable_compact_spec chk r s rc hr hs (by omega), obind]
    dsimp only
    rw [compact_check_spec chk h0 h0f h0v ctx hc hb hash kd hm hk hv k r s rc hkn hK, obind]
    have hh : (27 + (rc : Int) + (if c = true then 4 else 0)).toNat = 27 + rc + (if c = true then 4 else 0) := by
      cases c <;> simp <;> omega
    rw [hh]
    rfl

end CoreSign
