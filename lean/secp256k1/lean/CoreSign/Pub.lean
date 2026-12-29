import CoreSign.CKey
import Ser.Der

namespace CoreSign

open Field Spec Group Scalar MagGen Top Sign Ser CoreVerify Core

theorem ser33_len (P : Pt 7) (hP : P ≠ 0) : (ser33 P).length = 33 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ => simp [ser33, be32_len]

theorem ser65_len (P : Pt 7) (hP : P ≠ 0) : (ser65 P).length = 65 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ => simp [ser65, be32_len]

theorem ser33_head (P : Pt 7) (hP : P ≠ 0) : (ser33 P).getD 0 0 = 2 ∨ (ser33 P).getD 0 0 = 3 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ =>
    simp only [ser33]
    split <;> simp

theorem ser65_head (P : Pt 7) (hP : P ≠ 0) : (ser65 P).getD 0 0 = 4 := by
  match P, hP with
  | .zero, h => exact absurd rfl h
  | .some x y h, _ => rfl

def serOf (c : Bool) (P : Pt 7) : List UInt8 := if c then ser33 P else ser65 P

theorem getpubkey_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (kd : List UInt8) (hk : kd.length = 32) (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init : CPubKey) :
    ∃ pk, CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some pk ∧ pk.vch.take pk.size = serOf c (beNat kd • G) ∧
      pubkeyParse (pk.vch.take pk.size) = some (beNat kd • G) ∧ pk.IsValid = true ∧ isCompressed pk = c := by
  have hP := nsmul_ne_zero_G hv
  have hlen : (serOf c (beNat kd • G) ++ init.vch.drop (serOf c (beNat kd • G)).length).length = 65 := by
    have := init.hlen
    cases c <;> simp [serOf, ser33_len _ hP, ser65_len _ hP, this]
  have hsz : getLen ((serOf c (beNat kd • G) ++ init.vch.drop (serOf c (beNat kd • G)).length).getD 0 0) =
      (if c then 33 else 65) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by cases c <;> simp [serOf, ser33_len _ hP,
      ser65_len _ hP]), ← List.getD_eq_getElem?_getD]
    cases c
    · simp only [serOf, Bool.false_eq_true, ite_false, ser65_head _ hP]; rfl
    · simp only [serOf, ite_true]
      rcases ser33_head _ hP with h | h <;> rw [h] <;> rfl
  obtain ⟨pk, hpkdef⟩ : ∃ pk : CPubKey, pk = ⟨_, hlen⟩ := ⟨_, rfl⟩
  have hps : pk.size = (if c then 33 else 65) := by rw [hpkdef]; exact hsz
  have htake : pk.vch.take pk.size = serOf c (beNat kd • G) := by
    rw [hps, hpkdef]
    show (serOf c (beNat kd • G) ++ _).take _ = _
    rw [ List.take_left' (by cases c <;> simp [serOf, ser33_len _ hP, ser65_len _ hP])]
  refine ⟨pk, ?_, htake, ?_, ?_, ?_⟩
  · unfold CKey.GetPubKey
    simp only
    rw [ec_pubkey_create_spec chk h0 ctx hc hb kd hk, obind, ite_eq_left hv]
    simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
    rw [ec_pubkey_serialize_spec chk _ hP c 65 (by split <;> decide)]
    have e : (if c then ((1 : Int), 33, ser33 (beNat kd • G)) else (1, 65, ser65 (beNat kd • G))) =
        (1, (if c then 33 else 65), serOf c (beNat kd • G)) := by cases c <;> rfl
    rw [e, obind]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hlen), ← hpkdef, ite_eq_right (by rw [hps]; simp)]
    rw [ite_eq_right (by simp only [CPubKey.IsValid, hps]; cases c <;> decide)]
    rfl
  · rw [htake]
    cases c
    · exact parse65_roundtrip _ hP
    · exact parse33_roundtrip _ hP
  · simp only [CPubKey.IsValid, hps]; split <;> decide
  · simp only [isCompressed, hps]; cases c <;> decide

theorem verifypubkey_self (chk : Bool) (h0 : H0c) (h0n : H0nc) (h0v : H0n) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (F : ℕ) (hF : F ≤ 2 ^ 32) (GF : ℕ) (kd : List UInt8) (hk : kd.length = 32)
    (hv : 1 ≤ beNat kd ∧ beNat kd < n) (c : Bool) (init pk : CPubKey)
    (hpk : CKey.GetPubKey chk ctx ⟨some kd, c⟩ init = some pk) (hash : U256)
    (hg : (grindSpec (beNat kd) hash.data F GF 0).isSome) :
    CKey.VerifyPubKey chk ctx Ecmult.ecmult F GF ⟨some kd, c⟩ pk hash = some true := by
  obtain ⟨pk', e', htake, hparse, -, hcomp⟩ := getpubkey_spec chk h0 ctx hc hb kd hk hv c init
  rw [hpk] at e'
  obtain rfl := Option.some.inj e'
  have hs := cksign_spec chk h0 h0n h0v ctx hc hb F hF GF kd hash.data hk hash.hlen hv c 0
  rcases hgr : grindSpec (beNat kd) hash.data F GF 0 with _ | ⟨r, s⟩
  · rw [hgr] at hg; exact absurd hg (by simp)
  rw [hgr] at hs
  obtain ⟨der, ed, -, hval, dR, dS, hvd⟩ := hs
  obtain ⟨hr, hs', -, -⟩ := grind_valid (beNat kd) hv hash.data F GF r s hgr
  obtain ⟨R, S, ep, vR, vS⟩ := serialize_der_lax chk r s hr hs' der dR dS (hvd 0)
  unfold CKey.VerifyPubKey
  rw [ite_eq_right (by simp [hcomp]), ed, obind]
  dsimp only
  rw [cpubkey_verify_spec chk Ecmult.ecmult Ecmult.ecmult_contract h0v pk hash der, hparse, ep]
  simp only [vR, vS]
  unfold ecdsaValidLowS at hval
  simp only [Bool.and_eq_true] at hval
  rw [hval.2]

end CoreSign
