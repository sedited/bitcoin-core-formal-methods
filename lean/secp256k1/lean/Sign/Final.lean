import Sign.Builtin
import Sign.Schnorr

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv WeierstrassCurve.Affine

theorem ecdsaSign_sound (d : ℕ) (hd1 : 1 ≤ d) (hdn : d < n) (msg32 extra : List UInt8) (fuel : ℕ) (r s rc : ℕ)
    (h : ecdsaSign d msg32 extra fuel = some (r, s, rc)) : ecdsaValidLowS (d • G) (beNat msg32) r s = true := by
  unfold ecdsaSign at h
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  unfold ecdsaAttempt at hi
  dsimp only at hi
  split at hi
  · have hv := ecdsaSignK_sound d (beNat msg32 % n) _ hd1 hdn r s rc hi
    unfold ecdsaValidLowS at hv ⊢
    rwa [ecdsaValid_mod] at hv
  · exact absurd hi (by simp)

theorem ecdsa_sign_sound (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32)
    (sig : List UInt8) (hs : ecdsa_sign chk ctx fuel msg32 seckey none data = some (1, sig)) :
    ∃ r s, sig = sigBytes r s ∧ ecdsaValidLowS (beNat seckey • G) (beNat msg32) r s = true := by
  rw [ecdsa_sign_spec chk h0 h0n ctx hc hb fuel hf msg32 seckey hm hk data hd] at hs
  split at hs
  · rename_i hv
    rcases ho : ecdsaSign (beNat seckey) msg32 (data.getD []) fuel with _ | ⟨r, s, rc⟩
    · rw [ho] at hs; exact absurd hs (by simp)
    · rw [ho] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and] at hs
      exact ⟨r, s, hs.symm, ecdsaSign_sound _ hv.1 hv.2 _ _ _ _ _ _ ho⟩
  · rcases ho : attemptsInvalid seckey msg32 (data.getD []) fuel with _ | x
    · rw [ho] at hs; exact absurd hs (by simp)
    · rw [ho] at hs
      simp at hs

theorem bip340Sign_sound (sk m a sig : List UInt8) (h : bip340Sign sk m a = some sig) :
    ∃ x y hxy, beNat sk • G = (Point.some x y hxy : Pt 7) ∧ bip340Valid (be32 x.val) m sig = true := by
  unfold bip340Sign at h
  dsimp only at h
  by_cases h0 : beNat sk = 0 ∨ n ≤ beNat sk
  · rw [ite_eq_left h0] at h
    exact absurd h (by simp)
  rw [ite_eq_right h0] at h
  obtain ⟨px, py, hP, eP⟩ := gen_nonzero (beNat sk) (by omega) (by omega)
  rw [eP] at h
  dsimp only at h
  obtain ⟨pyE, hPE, ePE, hpyE⟩ := even_point (beNat sk) (by omega) (by omega) px py hP eP
  generalize hk : beNat (taggedHash "BIP0340/nonce" (xorB (be32 (if py.val % 2 = 0 then beNat sk else n - beNat sk))
    (taggedHash "BIP0340/aux" a) ++ be32 px.val ++ m)) % n = k at h
  have hkn : k < n := hk ▸ Nat.mod_lt _ (by decide)
  by_cases hk0 : k = 0
  · rw [ite_eq_left hk0] at h
    exact absurd h (by simp)
  rw [ite_eq_right hk0] at h
  obtain ⟨rx, ry, hR, eR⟩ := gen_nonzero k (by omega) hkn
  rw [eR] at h
  dsimp only at h
  obtain ⟨ryE, hRE, eRE, hryE⟩ := even_point k (by omega) hkn rx ry hR eR
  have hv := bip_valid px pyE hPE _ ePE hpyE rx ryE hRE _ eRE hryE m
  rw [ite_eq_left hv] at h
  simp only [Option.some.injEq] at h
  rw [← h]
  exact ⟨px, py, hP, eP, hv⟩

theorem schnorrsig_sign32_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (aux : Option (List UInt8)) (ha : ∀ d, aux = some d → d.length = 32) :
    schnorrsig_sign32 chk ctx msg32 (seckey ++ ptBytes (beNat seckey • G)) aux =
      some (match bip340Sign seckey msg32 (aux.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) := by
  rw [schnorrsig_sign32_eq, List.take_of_length_le (le_of_eq hm)]
  exact schnorrsig_sign_internal_spec chk h0 ctx hc hb msg32 seckey (by omega) hk hv aux ha

theorem schnorrsig_sign_custom_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (msg seckey : List UInt8) (hm : msg.length < 2 ^ 60) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (ndata : Option (List UInt8))
    (hd : ∀ d, ndata = some d → d.length = 32) (noncefp : Option (NonceFn NonceFpH))
    (hp : nonce_builtin noncefp = true) :
    schnorrsig_sign_custom chk ctx msg (seckey ++ ptBytes (beNat seckey • G))
        (some ⟨schnorrsig_extraparams_magic, noncefp, ndata⟩) =
      some (match bip340Sign seckey msg (ndata.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) := by
  rw [schnorrsig_sign_custom_builtin chk ctx msg _ noncefp hp ndata]
  exact schnorrsig_sign_internal_spec chk h0 ctx hc hb msg seckey hm hk hv ndata hd

theorem schnorrsig_sign_custom_null_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (msg seckey : List UInt8) (hm : msg.length < 2 ^ 60) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) :
    schnorrsig_sign_custom chk ctx msg (seckey ++ ptBytes (beNat seckey • G)) none =
      some (match bip340Sign seckey msg zeros32 with
        | some sig => (1, sig)
        | none => (0, zeros64)) := by
  rw [schnorrsig_sign_custom_none]
  exact schnorrsig_sign_internal_spec chk h0 ctx hc hb msg seckey hm hk hv none (fun _ h => nomatch h)

theorem schnorrsig_sign_invalid_keypair (chk : Bool) (ctx : GenCtx) (msg : List UInt8)
    (noncefp : Option (NonceFn NonceFpH))
    (ndata : Option (List UInt8)) : schnorrsig_sign_internal chk ctx msg zeros96 noncefp ndata = none := by
  unfold schnorrsig_sign_internal
  cases ctx.built == 0
  · simp only [Bool.false_eq_true, ite_false]
    rw [show keypair_load chk zeros96 = none by
      unfold keypair_load
      rw [show zeros96.drop 32 = zeros64 from rfl, pubkey_load_zeros]
      rfl]
    rfl
  · rfl

theorem ecdsa_sign_builtin_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (noncefp : Option (NonceFn NonceFp)) (hp : nonce_builtin noncefp = true)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign chk ctx fuel msg32 seckey noncefp data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map (fun x => (1, sigBytes x.1 x.2.1))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64)) := by
  rw [ecdsa_sign_builtin chk ctx fuel msg32 seckey noncefp hp data]
  exact ecdsa_sign_spec chk h0 h0n ctx hc hb fuel hf msg32 seckey hm hk data hd

theorem ecdsa_sign_recoverable_builtin_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (noncefp : Option (NonceFn NonceFp)) (hp : nonce_builtin noncefp = true)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign_recoverable chk ctx fuel msg32 seckey noncefp data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map
          (fun x => (1, sigBytes x.1 x.2.1 ++ [x.2.2.toUInt8]))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64 ++ [0])) := by
  rw [ecdsa_sign_recoverable_builtin chk ctx fuel msg32 seckey noncefp hp data]
  exact ecdsa_sign_recoverable_spec chk h0 h0n ctx hc hb fuel hf msg32 seckey hm hk data hd

theorem ecdsa_sign_builtin_sound (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (noncefp : Option (NonceFn NonceFp)) (hp : nonce_builtin noncefp = true)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32)
    (sig : List UInt8) (hs : ecdsa_sign chk ctx fuel msg32 seckey noncefp data = some (1, sig)) :
    ∃ r s, sig = sigBytes r s ∧ ecdsaValidLowS (beNat seckey • G) (beNat msg32) r s = true := by
  rw [ecdsa_sign_builtin chk ctx fuel msg32 seckey noncefp hp data] at hs
  exact ecdsa_sign_sound chk h0 h0n ctx hc hb fuel hf msg32 seckey hm hk data hd sig hs

theorem schnorrsig_sign_internal_builtin_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (msg seckey : List UInt8) (hm : msg.length < 2 ^ 60) (hk : seckey.length = 32)
    (hv : 1 ≤ beNat seckey ∧ beNat seckey < n) (noncefp : Option (NonceFn NonceFpH))
    (hp : nonce_builtin noncefp = true) (ndata : Option (List UInt8)) (hd : ∀ d, ndata = some d → d.length = 32) :
    schnorrsig_sign_internal chk ctx msg (seckey ++ ptBytes (beNat seckey • G)) noncefp ndata =
      some (match bip340Sign seckey msg (ndata.getD zeros32) with
        | some sig => (1, sig)
        | none => (0, zeros64)) := by
  rw [schnorrsig_sign_internal_builtin chk ctx msg _ noncefp hp ndata]
  exact schnorrsig_sign_internal_spec chk h0 ctx hc hb msg seckey hm hk hv ndata hd

end Sign
