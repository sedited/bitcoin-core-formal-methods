import Sign.SigSign
import Sign.Nonce
import Sign.Builtin

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv

def ecdsaAttemptS (dS : ℕ) (key32 msg32 extra : List UInt8) (i : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let k := bits2int (drbgT (drbgInit (key32 ++ bits2octets n msg32 ++ extra)) i)
  if 1 ≤ k ∧ k < n then ecdsaSignK dS (beNat msg32 % n) k else none

theorem attemptS_eq (d : ℕ) (msg32 extra : List UInt8) (i : ℕ) :
    ecdsaAttemptS d (be32 d) msg32 extra i = ecdsaAttempt d msg32 extra i := rfl

theorem findSome_range_succ {α : Type} (g : ℕ → Option α) (f : ℕ) :
    (List.range (f + 1)).findSome? g =
      match g 0 with
      | some b => some b
      | none => (List.range f).findSome? (fun j => g (j + 1)) := by
  rw [List.range_succ_eq_map, List.findSome?_cons, List.findSome?_map]
  rfl

theorem ecdsaSignK_lt (d e k r s rc : ℕ) (h : ecdsaSignK d e k = some (r, s, rc)) : r < n ∧ s < n := by
  unfold ecdsaSignK at h
  split at h
  · exact absurd h (by simp)
  · simp only at h
    split at h
    · exact absurd h (by simp)
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hr, hs, -⟩ := h
      refine ⟨hr ▸ Nat.mod_lt _ (by decide), ?_⟩
      rw [← hs]
      have hn0 : 0 < n := by decide
      split
      · omega
      · exact ZMod.val_lt _

def LoopRes (o : Option (ℕ × ℕ × ℕ)) (res : Option (Bool × Sc × Sc × Int)) : Prop :=
  match o with
  | some (r, s, rc) => ∃ R S, res = some (true, R, S, (rc : Int)) ∧ sval R = r ∧ sval S = s ∧ r < n ∧ s < n
  | none => res = none

theorem drbgT_len : ∀ (s : Drbg) (i : ℕ), (drbgT s i).length = 32
  | _, 0 => hmac_len _ _
  | _, i + 1 => drbgT_len _ i

theorem sign_loop_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (msg32 key32 : List UInt8) (hm : msg32.length = 32) (hk : key32.length = 32) (data : Option (List UInt8))
    (hd : ∀ d, data = some d → d.length = 32) (sec msg : Sc) (dS : ℕ) (hsec : sval sec = dS) (hdn : dS < n)
    (hmsg : sval msg = beNat msg32 % n) :
    ∀ (fuel c : ℕ) (st : Sc × Sc × Int), c + fuel ≤ 2 ^ 32 →
      LoopRes ((List.range fuel).findSome? (fun j => ecdsaAttemptS dS key32 msg32 (data.getD []) (c + j)))
        (sign_loop chk ctx none msg32 key32 data sec msg fuel (UInt32.ofNat c) st) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c st _
    simp only [List.range_zero, List.findSome?_nil, sign_loop, LoopRes]
  | succ f ih =>
    intro c st hcf
    obtain ⟨r0, s0, rec0⟩ := st
    rw [findSome_range_succ]
    have hct : (UInt32.ofNat c).toNat = c := by rw [UInt32.toNat_ofNat']; omega
    have hnext : UInt32.ofNat c + 1 = UInt32.ofNat (c + 1) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, hct, UInt32.toNat_one, UInt32.toNat_ofNat']
    have ihc := ih (c + 1)
    simp only [Nat.add_assoc, Nat.add_comm 1] at ihc
    unfold sign_loop
    dsimp only
    rw [ecdsa_nonce_none, nonce_rfc6979_spec chk msg32 key32 hm hk data hd, obind]
    dsimp only
    rw [hct]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    generalize hT : drbgT (drbgInit (key32 ++ bits2octets n msg32 ++ data.getD [])) c = T
    have hTl : T.length = 32 := hT ▸ drbgT_len _ _
    obtain ⟨non, en, vn⟩ := set_b32_seckey_spec chk (bget T)
    rw [b32_bget T hTl] at en vn
    rw [en, obind]
    dsimp only
    have hatt : ecdsaAttemptS dS key32 msg32 (data.getD []) (c + 0) =
        if 1 ≤ bval T ∧ bval T < n then ecdsaSignK dS (beNat msg32 % n) (bval T) else none := by
      simp only [ecdsaAttemptS, Nat.add_zero, hT, bits2int, beNat_eq]
    rw [hatt]
    by_cases hv : 1 ≤ bval T ∧ bval T < n
    · have hval : decide (bval T < N ∧ bval T ≠ 0) = true := by
        rw [N_eq]; simp only [decide_eq_true_eq]; omega
      rw [hval, ite_eq_left hv]
      simp only [ite_true]
      have hnv : sval non = bval T := by rw [vn, N_eq, Nat.mod_eq_of_lt hv.2]
      obtain ⟨ok, r, s, recid, es, hrl, hsl, hrec0, hmatch⟩ := ecdsa_sig_sign_spec chk h0 h0n ctx hc sec msg non
        (by rw [hsec, N_eq]; exact hdn) (by rw [hmsg, N_eq]; exact Nat.mod_lt _ (by decide))
        (by rw [hnv]; exact hv.1) (by rw [hnv, N_eq]; exact hv.2)
      rw [es, obind]
      dsimp only
      rw [hsec, hmsg, hnv] at hmatch
      rcases hK : ecdsaSignK dS (beNat msg32 % n) (bval T) with _ | ⟨r', s', rec'⟩
      · rw [hK] at hmatch
        simp only at hmatch
        rw [hmatch]
        simp only [Bool.false_eq_true, ite_false]
        rw [hnext]
        exact ihc (r, s, recid) (by omega)
      · rw [hK] at hmatch
        obtain ⟨hok, hr, hs, hrc⟩ := hmatch
        obtain ⟨hr', hs'⟩ := ecdsaSignK_lt _ _ _ _ _ _ hK
        rw [hok]
        simp only [ite_true]
        exact ⟨r, s, by rw [hrc]; rfl, hr, hs, hr', hs'⟩
    · have hval : decide (bval T < N ∧ bval T ≠ 0) = false := by
        rw [N_eq]; simp only [decide_eq_false_iff_not]; omega
      rw [hval, ite_eq_right hv]
      simp only [Bool.false_eq_true, ite_false]
      rw [hnext]
      exact ihc (r0, s0, rec0) (by omega)

end Sign
