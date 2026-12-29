import CoreSign.Impl
import Sign.Final
import Ser.Pub
import Ecmult.Correct

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core

theorem nsmul_ne_zero_G {d : ℕ} (hv : 1 ≤ d ∧ d < n) : (d • G : Pt 7) ≠ 0 :=
  Ecmult.nsmul_ne_zero G SecpOrder.G_ne_zero d (by omega) hv.2

def extraOf (j : ℕ) : List UInt8 := if j = 0 then [] else writeLE32 (UInt32.ofNat j) ++ zeros28

def grindSpec (d : ℕ) (hash : List UInt8) (F : ℕ) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | G + 1, j =>
    match ecdsaSign d hash (extraOf j) F with
    | none => none
    | some (r, s, _) => if r < 2 ^ 255 then some (r, s) else grindSpec d hash F G (j + 1)

theorem grindSpec_first (d : ℕ) (hash : List UInt8) (F : ℕ) : ∀ (G j : ℕ) (r s : ℕ),
    grindSpec d hash F G j = some (r, s) →
      ∃ i, j ≤ i ∧ i < j + G ∧ (∃ rc, ecdsaSign d hash (extraOf i) F = some (r, s, rc)) ∧ r < 2 ^ 255 ∧
        ∀ m, j ≤ m → m < i → ∃ rm sm rcm, ecdsaSign d hash (extraOf m) F = some (rm, sm, rcm) ∧ 2 ^ 255 ≤ rm
  | 0, j, r, s, h => by simp [grindSpec] at h
  | G + 1, j, r, s, h => by
    unfold grindSpec at h
    rcases e : ecdsaSign d hash (extraOf j) F with _ | ⟨r0, s0, rc0⟩
    · rw [e] at h; exact absurd h (by simp)
    · rw [e] at h
      simp only at h
      by_cases hl : r0 < 2 ^ 255
      · rw [ite_eq_left hl] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨j, le_refl _, by omega, ⟨rc0, e⟩, hl, fun m h1 h2 => absurd h2 (by omega)⟩
      · rw [ite_eq_right hl] at h
        obtain ⟨i, h1, h2, h3, h4, h5⟩ := grindSpec_first d hash F G (j + 1) r s h
        refine ⟨i, by omega, by omega, h3, h4, fun m hm1 hm2 => ?_⟩
        by_cases hmj : m = j
        · subst hmj; exact ⟨r0, s0, rc0, e, by omega⟩
        · exact h5 m (by omega) hm2

theorem be32_lowR (r : ℕ) (hr : r < 2 ^ 256) : (be32 r).getD 0 0 < 0x80 ↔ r < 2 ^ 255 := by
  have e : (be32 r).getD 0 0 = (r / 256 ^ 31 % 256).toUInt8 := by simp [be32]
  rw [e, UInt8.lt_iff_toNat_lt, toUInt8_toNat _ (Nat.mod_lt _ (by decide)), show (0x80 : UInt8).toNat = 128 from rfl,
    Nat.mod_eq_of_lt (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa using hr)]
  rw [Nat.div_lt_iff_lt_mul (by decide)]
  simp

theorem sigHasLowR_spec (chk : Bool) (r s : ℕ) (hr : r < n) (hs : s < n) :
    SigHasLowR chk (sigBytes r s) = some (decide (r < 2 ^ 255)) := by
  unfold SigHasLowR
  rw [serialize_compact_spec chk r s hr hs, obind, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [be32_len]), ← List.getD_eq_getElem?_getD]
  exact congrArg some (decide_eq_decide.mpr (be32_lowR r (lt_trans hr (by decide))))

theorem extra_len (j : ℕ) : (writeLE32 (UInt32.ofNat j) ++ zeros28).length = 32 := by
  simp [writeLE32, zeros28]

theorem sign_attempt (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (F : ℕ) (hF : F ≤ 2 ^ 32) (hash kd : List UInt8) (hm : hash.length = 32) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (j : ℕ) :
    ecdsa_sign chk ctx F hash kd none (if j = 0 then none else some (writeLE32 (UInt32.ofNat j) ++ zeros28)) =
      (ecdsaSign (beNat kd) hash (extraOf j) F).map (fun x => (1, sigBytes x.1 x.2.1)) := by
  rw [ecdsa_sign_spec chk h0 h0n ctx hc hb F hF hash kd hm hk _ (by
    intro d hd; split at hd
    · exact absurd hd (by simp)
    · simp only [Option.some.injEq] at hd; rw [← hd]; exact extra_len j), ite_eq_left hv]
  unfold extraOf
  split <;> rfl

theorem sign_lt (d : ℕ) (hash extra : List UInt8) (F r s rc : ℕ) (h : ecdsaSign d hash extra F = some (r, s, rc)) :
    r < n ∧ s < n := by
  unfold ecdsaSign at h
  obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
  unfold ecdsaAttempt at hi
  dsimp only at hi
  split at hi
  · exact ecdsaSignK_lt _ _ _ _ _ _ hi
  · exact absurd hi (by simp)

theorem grind_loop_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (F : ℕ) (hF : F ≤ 2 ^ 32) (hash kd : List UInt8) (hm : hash.length = 32) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) :
    ∀ (G j r s rc : ℕ), ecdsaSign (beNat kd) hash (extraOf j) F = some (r, s, rc) →
      grind_loop chk ctx F hash kd true G (UInt32.ofNat j) (1, sigBytes r s) =
        (grindSpec (beNat kd) hash F G j).map (fun x => (1, sigBytes x.1 x.2))
  | 0, _, _, _, _, _ => rfl
  | G + 1, j, r, s, rc, e => by
    obtain ⟨hr, hs⟩ := sign_lt _ _ _ _ _ _ _ e
    unfold grind_loop grindSpec
    rw [e]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [sigHasLowR_spec chk r s hr hs, obind]
    by_cases hl : r < 2 ^ 255
    · simp only [decide_eq_true hl, Bool.true_or, ↓reduceIte, ite_eq_left hl]
      rfl
    · simp only [decide_eq_false hl, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        ite_eq_right hl]
      have hj : UInt32.ofNat j + 1 = UInt32.ofNat (j + 1) := by
        apply UInt32.toNat_inj.mp
        simp [UInt32.toNat_add, UInt32.toNat_ofNat]
      rw [hj]
      have ea := sign_attempt chk h0 h0n ctx hc hb F hF hash kd hm hk hv (j + 1)
      rw [ite_eq_right (by omega)] at ea
      rw [ea]
      rcases e2 : ecdsaSign (beNat kd) hash (extraOf (j + 1)) F with _ | ⟨r2, s2, rc2⟩
      · cases G with
        | zero => rfl
        | succ G => simp [grindSpec, e2]
      · rw [Option.map_some, obind]
        dsimp only
        rw [grind_loop_spec chk h0 h0n ctx hc hb F hF hash kd hm hk hv G (j + 1) r2 s2 rc2 e2]

theorem sign_check_spec (chk : Bool) (h0 : H0c) (h0v : H0n) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (hash kd : List UInt8) (hm : hash.length = 32) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n)
    (r s : ℕ) (hr : r < n) (hs : s < n) (hval : ecdsaValidLowS (beNat kd • G) (beNat hash) r s = true) :
    ∃ der, sign_check chk ctx Ecmult.ecmult hash kd (sigBytes r s) = some der ∧ derR der = r ∧ derS der = s ∧
      ∀ ht, is_valid_sig_encoding (der ++ [ht]) = some true := by
  obtain ⟨der, ed, -, hvd, dR, dS⟩ := serialize_der_spec chk r s hr hs 72 (le_refl _)
  have hP : beNat kd • G ≠ 0 := nsmul_ne_zero_G hv
  refine ⟨der, ?_, dR, dS, hvd⟩
  unfold sign_check
  rw [ed, obind]
  dsimp only
  rw [ec_pubkey_create_spec chk h0 ctx hc hb kd hk, obind, ite_eq_left hv]
  simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
  rw [ecdsa_verify_spec chk Ecmult.ecmult Ecmult.ecmult_contract h0v r s hr hs hash hm _ hP, obind, hval]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.take_length]
  rfl

end CoreSign
