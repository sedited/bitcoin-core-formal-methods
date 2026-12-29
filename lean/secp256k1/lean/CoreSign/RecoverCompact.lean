import CoreSign.Compact
import MagConst.Final

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core MagConst

noncomputable def recoverCompactSpec (hash sig : List UInt8) : Option (Pt 7 × Bool) :=
  if sig.length ≠ 65 then none else
  let h := ((sig.getD 0 0).toNat + 229) % 8
  let r := beNat ((sig.drop 1).take 32)
  let s := beNat ((sig.drop 1).drop 32)
  if n ≤ r ∨ n ≤ s then none else
  (recoverSpec r s (beNat hash % n) (h % 4)).map (fun Q => (Q, decide (4 ≤ h)))

theorem hdr_recid (b : UInt8) : ((b - 27) &&& 3).toNat = (b.toNat + 229) % 8 % 4 := by
  revert b; decide

theorem hdr_comp (b : UInt8) : ((b - 27) &&& 4 != 0) = decide (4 ≤ (b.toNat + 229) % 8) := by
  revert b; decide

theorem recoverSpec_ne_zero (r s m recid : ℕ) (Q : Pt 7) (h : recoverSpec r s m recid = some Q) : Q ≠ 0 := by
  unfold recoverSpec at h
  split at h
  · exact absurd h (by simp)
  split at h
  · exact absurd h (by simp)
  dsimp only at h
  split at h
  · exact absurd h (by simp)
  rename_i hq
  obtain rfl := Option.some.inj h
  exact hq

theorem serOf_len (c : Bool) (P : Pt 7) (hP : P ≠ 0) : (serOf c P).length = if c then 33 else 65 := by
  cases c <;> simp [serOf, ser33_len _ hP, ser65_len _ hP]

theorem serOf_setLen (c : Bool) (P : Pt 7) (hP : P ≠ 0) :
    CPubKey.setLen (serOf c P) = if c then 33 else 65 := by
  have hl := serOf_len c P hP
  unfold CPubKey.setLen
  rw [ite_eq_right (by intro h; rw [h] at hl; cases c <;> simp at hl)]
  cases c
  · simp only [serOf, Bool.false_eq_true, ite_false, ser65_head _ hP]; rfl
  · simp only [serOf, ite_true]
    rcases ser33_head _ hP with h | h <;> rw [h] <;> rfl

theorem set_serOf (pk : CPubKey) (c : Bool) (P : Pt 7) (hP : P ≠ 0) :
    (pk.Set (serOf c P)).vch = serOf c P ++ pk.vch.drop (serOf c P).length := by
  have hs := serOf_setLen c P hP
  have hl := serOf_len c P hP
  unfold CPubKey.Set
  rw [dite_eq_left ⟨by rw [hs]; split <;> decide, by rw [hs, hl]⟩]
  show serOf c P ++ pk.vch.drop (CPubKey.setLen (serOf c P)) = _
  rw [hs, hl]

theorem set_serOf_size (pk : CPubKey) (c : Bool) (P : Pt 7) (hP : P ≠ 0) :
    (pk.Set (serOf c P)).size = if c then 33 else 65 := by
  have hl := serOf_len c P hP
  unfold CPubKey.size
  rw [set_serOf pk c P hP, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; split <;> omega),
    ← List.getD_eq_getElem?_getD]
  have := serOf_setLen c P hP
  unfold CPubKey.setLen at this
  rw [ite_eq_right (by intro h; rw [h] at hl; cases c <;> simp at hl)] at this
  exact this

theorem set_serOf_spec (pk : CPubKey) (c : Bool) (P : Pt 7) (hP : P ≠ 0) :
    (pk.Set (serOf c P)).vch.take (pk.Set (serOf c P)).size = serOf c P ∧
      pubkeyParse ((pk.Set (serOf c P)).vch.take (pk.Set (serOf c P)).size) = some P ∧
      (pk.Set (serOf c P)).IsValid = true ∧ isCompressed (pk.Set (serOf c P)) = c := by
  have hl := serOf_len c P hP
  have hsz := set_serOf_size pk c P hP
  have htake : (pk.Set (serOf c P)).vch.take (pk.Set (serOf c P)).size = serOf c P := by
    rw [hsz, set_serOf pk c P hP, ← hl, List.take_left]
  refine ⟨htake, ?_, ?_, ?_⟩
  · rw [htake]
    cases c
    · exact parse65_roundtrip _ hP
    · exact parse33_roundtrip _ hP
  · simp only [CPubKey.IsValid, hsz]; split <;> decide
  · simp only [isCompressed, hsz]; cases c <;> decide

theorem recovercompact_spec (chk : Bool) (h0 : H0) (h0n : H0n) (pk : CPubKey) (hash : List UInt8)
    (hm : hash.length = 32) (sig : List UInt8) :
    CPubKey.RecoverCompact chk Ecmult.ecmult pk hash sig =
      some (match recoverCompactSpec hash sig with
        | some (Q, c) => (true, pk.Set (serOf c Q))
        | none => (false, pk)) := by
  unfold CPubKey.RecoverCompact recoverCompactSpec
  by_cases hl : sig.length ≠ 65
  · rw [ite_eq_left hl, ite_eq_left hl]; rfl
  rw [ite_eq_right hl, ite_eq_right hl]
  have hl64 : (sig.drop 1).length = 64 := by simp; omega
  simp only [hdr_recid, hdr_comp]
  have hrec : ((sig.getD 0 0).toNat + 229) % 8 % 4 < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨ret, rsig, e, h⟩ := recoverable_parse_spec chk (sig.drop 1) hl64 _ hrec
  rw [e, obind]
  dsimp only
  rcases h with ⟨rfl, r, s, hr, hs, hrl, hsl, rfl⟩ | ⟨rfl, hbad⟩
  · simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [ecdsa_recover_spec chk h0 h0n r s hrl hsl _ hrec hash hm, obind, hr, hs]
    have hnb : ¬ (n ≤ sval r ∨ n ≤ sval s) := by rw [← N_eq]; omega
    rw [hr, hs] at hnb
    rw [ite_eq_right hnb]
    unfold recoverOut
    rcases hQ : recoverSpec (beNat ((sig.drop 1).take 32)) (beNat ((sig.drop 1).drop 32)) (beNat hash % n)
      (((sig.getD 0 0).toNat + 229) % 8 % 4) with _ | Q
    · rfl
    · have hQ0 := recoverSpec_ne_zero _ _ _ _ _ hQ
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false, Option.map_some]
      rw [ec_pubkey_serialize_spec chk Q hQ0 _ 65 (by split <;> decide)]
      have hser : ∀ c : Bool, (if c then ((1 : Int), 33, ser33 Q) else (1, 65, ser65 Q)) =
          (1, (serOf c Q).length, serOf c Q) := by
        intro c; cases c <;> simp [serOf, ser33_len _ hQ0, ser65_len _ hQ0]
      rw [hser, obind]
      dsimp only
      rw [List.take_length]
      rfl
  · simp only [show ((0 : Int) == 0) = true by decide, ite_true]
    rw [ite_eq_left hbad]
    rfl

theorem getpubkey_set (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init : CPubKey) :
    CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some (init.Set (serOf c (beNat kd • G))) := by
  have hP := nsmul_ne_zero_G hv
  have hsl := serOf_len c _ hP
  have hlen : (serOf c (beNat kd • G) ++ init.vch.drop (serOf c (beNat kd • G)).length).length = 65 := by
    have := init.hlen
    rw [List.length_append, List.length_drop, hsl]
    split <;> omega
  have hvch := set_serOf init c _ hP
  have hsz := set_serOf_size init c _ hP
  have hval := (set_serOf_spec init c _ hP).2.2.1
  have heq : (⟨_, hlen⟩ : CPubKey) = init.Set (serOf c (beNat kd • G)) := by
    generalize init.Set (serOf c (beNat kd • G)) = S at hvch
    cases S
    simp only [CPubKey.mk.injEq]
    exact hvch.symm
  unfold CKey.GetPubKey
  simp only
  rw [ec_pubkey_create_spec chk h0 ctx hc hb kd hk, obind, ite_eq_left hv]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  rw [ec_pubkey_serialize_spec chk _ hP c 65 (by split <;> decide)]
  have e : (if c then ((1 : Int), 33, ser33 (beNat kd • G)) else (1, 65, ser65 (beNat kd • G))) =
      (1, (if c then 33 else 65), serOf c (beNat kd • G)) := by cases c <;> rfl
  rw [e, obind]
  dsimp only
  rw [dite_eq_left hlen, heq, ite_eq_right (by rw [hsz]; simp), ite_eq_right (by simp [hval])]
  rfl

theorem recovercompact_signcompact (chk : Bool) (h0 : H0c) (h0f : H0) (h0n : H0nc) (h0v : H0n) (ctx : GenCtx)
    (hc : GenInv ctx) (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (kd hash : List UInt8) (hk : kd.length = 32)
    (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init : CPubKey) (sig : List UInt8)
    (hs : CKey.SignCompact chk ctx Ecmult.ecmult F ⟨some kd, c⟩ hash = some (true, sig)) :
    ∃ gp, CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some gp ∧
      CPubKey.RecoverCompact chk Ecmult.ecmult init hash sig = some (true, gp) ∧ isCompressed gp = c := by
  rw [signcompact_spec chk h0 h0f h0n h0v ctx hc hb F hF kd hash hk hm hv c] at hs
  rcases e : ecdsaSign (beNat kd) hash [] F with _ | ⟨r, s, rc⟩
  · rw [e] at hs; exact absurd hs (by simp)
  rw [e, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨-, rfl⟩ := hs
  obtain ⟨k, hkn, hK⟩ := sign_K _ _ _ _ _ e
  obtain ⟨hr, hs⟩ := ecdsaSignK_lt _ _ _ _ _ _ hK
  obtain ⟨hrec, hrc4⟩ := recover_of_sign _ _ _ _ _ _ hv.1 hv.2 hkn hK
  have hP := nsmul_ne_zero_G hv
  refine ⟨_, getpubkey_set chk h0 ctx hc hb kd hk hv c init, ?_, (set_serOf_spec init c _ hP).2.2.2⟩
  rw [recovercompact_spec chk h0f h0v init hash hm]
  have hhd : ((27 + rc + (if c = true then 4 else 0)).toUInt8.toNat + 229) % 8 =
      rc + (if c = true then 4 else 0) := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat']
    cases c <;> simp <;> omega
  have hspec : recoverCompactSpec hash
      ((27 + rc + (if c = true then 4 else 0)).toUInt8 :: (be32 r ++ be32 s)) = some (beNat kd • G, c) := by
    unfold recoverCompactSpec
    rw [ite_eq_right (by simp [be32_len])]
    dsimp only
    rw [List.getD_cons_zero, hhd, List.drop_one, List.tail_cons, List.take_left' (be32_len r),
      List.drop_left' (be32_len r), beNat_be32 r (lt_trans hr (by decide)), beNat_be32 s (lt_trans hs (by decide)),
      ite_eq_right (by omega)]
    have h4 : (rc + (if c = true then 4 else 0)) % 4 = rc := by cases c <;> simp <;> omega
    rw [h4, hrec]
    cases c <;> simp [hrc4]
  rw [hspec]

end CoreSign
