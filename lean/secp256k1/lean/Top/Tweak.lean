import Top.Xonly
import Top.Ecdsa
import Group.Affine

namespace Top

open Field Spec Group Modinv Scalar Ecmult

def TR : Option Ge → Pt 7 → Prop
  | none, Z => Z = 0
  | some k, Z => GeOK k ∧ k.infinity = 0 ∧ GeOn 7 k ∧ toPt 7 k = Z

theorem eckey_pubkey_tweak_add_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej)
    (hE : EcmultContract ecm) (h0 : H0c) (g : Ge) (hg : GeOK g) (_gi : g.infinity = 0) (gon : GeOn 7 g) (t : Sc)
    (ht : sval t < n) :
    ∃ q, eckey_pubkey_tweak_add chk ecm g t = some q ∧ TR q (toPt 7 g + sval t • G) := by
  obtain ⟨pj, e1, hpj, -, -, -, -, pon, pt⟩ := gej_set_ge_spec chk 7 g hg
  obtain ⟨rj, e2, hrj, rjon, rjt⟩ := hE chk pj scalar_one t hpj (pon gon) (by decide) ht
  have hsum : toPtJ 7 rj = toPt 7 g + sval t • G := by
    rw [rjt, pt, show sval scalar_one = 1 from rfl, one_nsmul]
  simp only [eckey_pubkey_tweak_add]
  rw [e1, obind, e2, obind, gej_is_infinity_spec chk rj hrj, obind]
  by_cases ri : rj.infinity = 0
  · obtain ⟨k, rj', e3, hk, -, ki, -, -, -, -, kon, -, kpt, -⟩ := ge_set_gej_spec chk 7 rj hrj rjon h0
    simp only [ri, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [e3, obind]
    exact ⟨_, rfl, hk, by rw [ki, ri], kon, by rw [kpt, hsum]⟩
  · have : (rj.infinity != 0) = true := by simp [ri]
    simp only [this, ite_true]
    refine ⟨none, rfl, ?_⟩
    show toPt 7 g + sval t • G = 0
    rw [← hsum, toPtJ_inf ri]

theorem parity_eq (y : ℕ) (parity : Int) (hy : y < 2) :
    ((y : Int) == parity) = (decide (parity = 0 ∨ parity = 1) && decide (y = (decide (parity = 1)).toNat)) := by
  by_cases h0 : parity = 0
  · subst h0; interval_cases y <;> decide
  · by_cases h1 : parity = 1
    · subst h1; interval_cases y <;> decide
    · have : ((y : Int) == parity) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; omega
      rw [this]
      simp [h0, h1]

theorem xonly_pubkey_tweak_add_check_spec (chk : Bool) (ecm : Bool → Gej → Sc → Sc → Option Gej)
    (hE : EcmultContract ecm) (h0 : H0c) (Q32 tweak32 : List UInt8) (hQ : Q32.length = 32)
    (ht : tweak32.length = 32) (parity : Int) (P : Pt 7) (hP : P ≠ 0) :
    xonly_pubkey_tweak_add_check chk ecm Q32 parity (ptBytes P) tweak32 =
      some (decide (parity = 0 ∨ parity = 1) && tapTweakValid Q32 (decide (parity = 1)) P (beNat tweak32)) := by
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := pubkey_load_spec chk P hP
  have hb : b32 (at32 tweak32 0) = beNat tweak32 := by
    rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), beNat_eq]
  obtain ⟨term, e1, tv⟩ := set_b32_spec chk (at32 tweak32 0)
  rw [hb, N_eq] at e1 tv
  simp only [xonly_pubkey_tweak_add_check, xonly_pubkey_load, ec_pubkey_tweak_add_helper]
  rw [eg, obind, e1, obind]
  simp only
  unfold tapTweakValid
  by_cases htn : beNat tweak32 < n
  · rw [Nat.mod_eq_of_lt htn] at tv
    simp only [show ¬ (n ≤ beNat tweak32) by omega, ite_false, show ((0 : Int) != 0) = false by decide,
      Bool.false_eq_true, ite_eq_left htn]
    obtain ⟨q, e2, hq⟩ := eckey_pubkey_tweak_add_spec chk ecm hE h0 g hg gi gon term (by rw [tv]; exact htn)
    rw [e2, obind]
    rw [gp, tv] at hq
    cases q with
    | none =>
      simp only [TR] at hq
      rw [hq]
      simp
    | some k =>
      obtain ⟨hk, ki, kon, kp⟩ := hq
      obtain ⟨hkp, ek⟩ := toPt_some k ki kon
      rw [← kp, ek]
      simp only
      obtain ⟨x, e3, v3, -, n3, f3, g3⟩ := fe_normalize_var_F chk k.x hk.x
      obtain ⟨y, e4, v4, -, n4, f4, g4⟩ := fe_normalize_var_F chk k.y hk.y
      obtain ⟨ex, e5, l5, b5⟩ := fe_get_b32_F chk x v3 n3
      rw [e3, obind, e4, obind, e5, obind, List.take_of_length_le (by omega)]
      have hex : ex = be32 (toF k.x).val := by rw [← f3, ← b5, be32_bval _ l5]
      rw [hex]
      by_cases hc : be32 (toF k.x).val = Q32
      · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and]
        obtain ⟨o, e6, ho⟩ := fe_is_odd_F chk y v4 n4
        rw [e6, obind, ho, f4]
        have h2 : (toF k.y).val % 2 < 2 := Nat.mod_lt _ (by decide)
        rw [show (((toF k.y).val % 2 : ℕ) : Int) = (((toF k.y).val % 2 : ℕ) : Int) from rfl,
          parity_eq _ _ h2]
        rfl
      · have : (be32 (toF k.x).val != Q32) = true := by simpa using hc
        simp only [this, ite_true, hc, false_and, decide_false, Bool.and_false]
        rfl
  · simp only [show n ≤ beNat tweak32 by omega, ite_true, show ((1 : Int) != 0) = true by decide, ite_eq_right htn,
      Bool.and_false]
    rfl

end Top
