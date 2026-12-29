import CoreSign.Sign
import CoreVerify.Closed

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core

theorem grind_valid (d : ℕ) (hd : 1 ≤ d ∧ d < n) (hash : List UInt8) (F GF : ℕ) (r s : ℕ)
    (h : grindSpec d hash F GF 0 = some (r, s)) :
    r < n ∧ s < n ∧ r < 2 ^ 255 ∧ ecdsaValidLowS (d • G) (beNat hash) r s = true := by
  obtain ⟨i, -, -, ⟨rc, hi⟩, hl, -⟩ := grindSpec_first d hash F GF 0 r s h
  obtain ⟨hr, hs⟩ := sign_lt _ _ _ _ _ _ _ hi
  exact ⟨hr, hs, hl, ecdsaSign_sound d hd.1 hd.2 hash _ F r s rc hi⟩

theorem cksign_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (h0v : H0n) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (GF : ℕ) (kd hash : List UInt8) (hk : kd.length = 32)
    (hm : hash.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (tc : UInt32) :
    match grindSpec (beNat kd) hash F GF 0 with
    | none => CKey.Sign chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ hash true tc = none
    | some (r, s) => ∃ der, CKey.Sign chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ hash true tc = some (true, der) ∧
        r < 2 ^ 255 ∧ ecdsaValidLowS (beNat kd • G) (beNat hash) r s = true ∧ derR der = r ∧ derS der = s ∧
        ∀ ht, is_valid_sig_encoding (der ++ [ht]) = some true := by
  have e0 := sign_attempt chk h0 h0n ctx hc hb F hF hash kd hm hk hv 0
  simp only [ite_true] at e0
  unfold CKey.Sign
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [e0]
  rcases h0' : ecdsaSign (beNat kd) hash (extraOf 0) F with _ | ⟨r0, s0, rc0⟩
  · have : grindSpec (beNat kd) hash F GF 0 = none := by
      cases GF with
      | zero => rfl
      | succ GF => simp [grindSpec, h0']
    rw [this]
    rfl
  · rw [Option.map_some, obind]
    dsimp only
    rw [show (0 : UInt32) = UInt32.ofNat 0 from rfl,
      grind_loop_spec chk h0 h0n ctx hc hb F hF hash kd hm hk hv GF 0 r0 s0 rc0 h0']
    rcases hg : grindSpec (beNat kd) hash F GF 0 with _ | ⟨r, s⟩
    · rfl
    · obtain ⟨hr, hs, hl, hval⟩ := grind_valid (beNat kd) hv hash F GF r s hg
      obtain ⟨der, ed, dR, dS, hvd⟩ := sign_check_spec chk h0 h0v ctx hc hb hash kd hm hk hv r s hr hs hval
      refine ⟨der, ?_, hl, hval, dR, dS, hvd⟩
      rw [Option.map_some, obind]
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
      rw [ed, obind]
      rfl

end CoreSign
