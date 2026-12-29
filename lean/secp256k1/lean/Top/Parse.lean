import Top.Load
import Bip340.Challenge

namespace Top

open Field Spec Group Modinv

def PR : Option Ge → Option (Pt 7) → Prop
  | none, none => True
  | some g, some P => GeOK g ∧ g.infinity = 0 ∧ GeOn 7 g ∧ toPt 7 g = P
  | _, _ => False

theorem beNat_eq (l : List UInt8) : beNat l = bval l := by
  simp only [beNat, bval]
  congr 1
  funext a x
  omega

theorem at32_b32 (l : List UInt8) (o : Nat) (h : o + 32 ≤ l.length) :
    b32 (at32 l o) = bval ((l.drop o).take 32) := by
  have e : at32 l o = fun i => (l.drop o).getD i 0 := by
    funext i
    simp only [at32, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [b32, e, Bip340.bv_getD _ 32 (by simp; omega)]

theorem at32_cons (t : UInt8) (rest : List UInt8) (h : 32 ≤ rest.length) :
    b32 (at32 (t :: rest) 1) = beNat (rest.take 32) := by
  rw [at32_b32 _ _ (by simp; omega), beNat_eq]
  rfl

theorem at32_cons33 (t : UInt8) (rest : List UInt8) (h : rest.length = 64) :
    b32 (at32 (t :: rest) 33) = beNat (rest.drop 32) := by
  rw [at32_b32 _ _ (by simp; omega), beNat_eq, List.drop_succ_cons, List.take_of_length_le (by simp; omega)]

theorem odd_dec (t : UInt8) : decide ((if (t == 0x03) = true then (1 : Int) else 0) = 1) = decide (t = 3) := by
  by_cases h : t = 3 <;> simp [h]

theorem ge_parse33_spec (chk : Bool) (pub : List UInt8) (hl : pub.length = 33) :
    ∃ q, ge_parse33 chk pub = some q ∧ PR q (pubkeyParse pub) := by
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, pub = t :: rest := by
    cases pub with
    | nil => simp at hl
    | cons a b => exact ⟨a, b, rfl⟩
  have hr : rest.length = 32 := by simpa using hl
  have hb := at32_cons t rest (by omega)
  rw [List.take_of_length_le (by omega)] at hb
  simp only [ge_parse33, pubkeyParse, List.getD_cons_zero, hr, and_true]
  by_cases ht : t = 2 ∨ t = 3
  · have hbt : (t == 0x02 || t == 0x03) = true := by rcases ht with rfl | rfl <;> rfl
    rw [ite_eq_left hbt, ite_eq_left ht]
    obtain ⟨o, ok, e1, hok, hv⟩ := fe_set_b32_limit_F chk feU (at32 (t :: rest) 1)
    rw [e1, obind]
    simp only
    by_cases hlt : b32 (at32 (t :: rest) 1) < Field.P
    · have hok' : ok = true := by rw [hok]; simpa using hlt
      obtain ⟨vo, mo, no, fo, -⟩ := hv hok'
      rw [hok']
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hodd : (if (t == 0x03) = true then (1 : Int) else 0) = 0 ∨
          (if (t == 0x03) = true then (1 : Int) else 0) = 1 := by split <;> simp
      obtain ⟨r, ret, e2, hgr, ri, rx, h01, -, hroot, -, -⟩ := ge_set_xo_var_spec chk o _ vo (by omega) hodd
      obtain ⟨r', ret', e2', -, l1, l0⟩ := ge_set_xo_var_liftXo chk o _ vo (by omega) hodd (beNat rest)
        (by rw [fo, hb]) (by rw [← hb, ← P_eq_p]; exact hlt)
      rw [e2] at e2'
      simp only [Option.some.injEq, Prod.mk.injEq] at e2'
      obtain ⟨rfl, rfl⟩ := e2'
      rw [odd_dec] at l1 l0
      rw [e2, obind]
      simp only
      rcases h01 with h0 | h1
      · rw [h0]
        exact ⟨none, by simp, by rw [l0 h0]; trivial⟩
      · rw [h1]
        simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
        rw [ge_verify_ok chk _ hgr, obind]
        refine ⟨some r, rfl, ?_⟩
        rw [l1 h1]
        exact ⟨hgr, ri, fun _ => onJ1.mpr (by rw [rx]; exact hroot h1), rfl⟩
    · have hok' : ok = false := by rw [hok]; simpa using hlt
      rw [hok']
      simp only [Bool.not_false, ite_true]
      refine ⟨none, rfl, ?_⟩
      have : ¬ beNat rest < p := by rw [← hb, ← P_eq_p]; exact hlt
      simp only [liftXo, ite_eq_right this]
      trivial
  · have hbt : (t == 0x02 || t == 0x03) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨fun h => ht (Or.inl h), fun h => ht (Or.inr h)⟩
    rw [ite_eq_right (by simp [hbt]), ite_eq_right ht]
    refine ⟨none, rfl, ?_⟩
    simp only [show (32 = 64) = False by decide, and_false, ite_false]
    trivial

theorem par_dec (t : UInt8) (ht : t = 6 ∨ t = 7) (o : UInt64) (y : ℕ) (ho : o.toNat = y % 2) :
    ((o.toNat : Int) != (if (t == 0x07) = true then 1 else 0)) = !decide (y % 2 = t.toNat - 6) := by
  have h2 : y % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases ht with rfl | rfl
  · simp only [show ((6 : UInt8) == 0x07) = false by decide, Bool.false_eq_true, ite_false, ho]
    rw [show (6 : UInt8).toNat - 6 = 0 from rfl]
    by_cases h : y % 2 = 0 <;> simp [h]; omega
  · simp only [show ((7 : UInt8) == 0x07) = true by decide, ite_true, ho]
    rw [show (7 : UInt8).toNat - 6 = 1 from rfl]
    by_cases h : y % 2 = 1 <;> simp [h]; omega

theorem ge_parse65_spec (chk : Bool) (pub : List UInt8) (hl : pub.length = 65) :
    ∃ q, ge_parse_with_hybrid65 chk pub = some q ∧ PR q (pubkeyParse pub) := by
  obtain ⟨t, rest, rfl⟩ : ∃ t rest, pub = t :: rest := by
    cases pub with
    | nil => simp at hl
    | cons a b => exact ⟨a, b, rfl⟩
  have hr : rest.length = 64 := by simpa using hl
  have hbx := at32_cons t rest (by omega)
  have hby := at32_cons33 t rest hr
  simp only [ge_parse_with_hybrid65, pubkeyParse, List.getD_cons_zero, hr, and_true,
    show (64 = 32) = False by decide, and_false, ite_false]
  by_cases ht : t = 4 ∨ t = 6 ∨ t = 7
  · have hbt : (t == 0x04 || t == 0x06 || t == 0x07) = true := by rcases ht with rfl | rfl | rfl <;> rfl
    rw [ite_eq_left hbt, ite_eq_left ht]
    obtain ⟨xo, okx, e1, hokx, hvx⟩ := fe_set_b32_limit_F chk feU (at32 (t :: rest) 1)
    rw [e1, obind]
    simp only
    by_cases hlx : b32 (at32 (t :: rest) 1) < Field.P
    · have hok' : okx = true := by rw [hokx]; simpa using hlx
      obtain ⟨vx, mx, nx, fx, gx⟩ := hvx hok'
      rw [hok']
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      obtain ⟨yo, oky, e2, hoky, hvy⟩ := fe_set_b32_limit_F chk feU (at32 (t :: rest) 33)
      rw [e2, obind]
      simp only
      by_cases hly : b32 (at32 (t :: rest) 33) < Field.P
      · have hok2 : oky = true := by rw [hoky]; simpa using hly
        obtain ⟨vy, my, ny, fy, gy⟩ := hvy hok2
        rw [hok2]
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        obtain ⟨es, hg⟩ := ge_set_xy_spec chk xo yo vx vy (by omega) (by omega)
        rw [es, obind]
        have hxp : beNat (rest.take 32) < p := by rw [← hbx, ← P_eq_p]; exact hlx
        have hyp : beNat (rest.drop 32) < p := by rw [← hby, ← P_eq_p]; exact hly
        have hval := ge_is_valid_var_spec chk ⟨xo, yo, 0⟩ hg
        simp only at hval
        have key : ∀ (k : Option Unit), k = some () →
            ∃ q, (k >>= fun _ => (do
              let v ← ge_is_valid_var chk ⟨xo, yo, 0⟩
              if !v then return none
              ge_verify chk ⟨xo, yo, 0⟩
              pure (some ⟨xo, yo, 0⟩) : Option (Option Ge))) = some q ∧
            PR q (if h : ((beNat (rest.drop 32) : ℕ) : F) ^ 2 = ((beNat (rest.take 32) : ℕ) : F) ^ 3 + 7 then
              some (Spec.mk 7 seven_ne _ _ h) else none) := by
          intro k hk
          rw [hk, obind, hval, obind]
          have cx : toF xo = ((beNat (rest.take 32) : ℕ) : F) := by rw [fx, hbx]
          have cy : toF yo = ((beNat (rest.drop 32) : ℕ) : F) := by rw [fy, hby]
          by_cases hc : ((beNat (rest.drop 32) : ℕ) : F) ^ 2 = ((beNat (rest.take 32) : ℕ) : F) ^ 3 + 7
          · rw [dite_eq_left hc]
            have : decide (True ∧ toF yo ^ 2 = toF xo ^ 3 + 7) = true := by
              rw [cx, cy]; simpa using hc
            rw [this]
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            rw [ge_verify_ok chk _ hg, obind]
            refine ⟨_, rfl, hg, rfl, fun _ => onJ1.mpr (by rw [cx, cy]; exact hc), ?_⟩
            rw [toPt_fin rfl, ptJ_one 7 _ _ seven_ne (by rw [cx, cy]; exact hc)]
            simp only [Spec.mk]
            congr 1
          · rw [dite_eq_right hc]
            have : decide (True ∧ toF yo ^ 2 = toF xo ^ 3 + 7) = false := by
              rw [cx, cy]; simpa using hc
            rw [this]
            exact ⟨none, rfl, trivial⟩
        by_cases h4 : t = 4
        · have h67 : (t == 0x06 || t == 0x07) = false := by subst h4; rfl
          rw [ite_eq_right (by simp [h67])]
          simp only [hxp, hyp, h4, true_or, and_self, ite_true]
          exact key (pure PUnit.unit) rfl
        · have ht67 : t = 6 ∨ t = 7 := by tauto
          have h67 : (t == 0x06 || t == 0x07) = true := by rcases ht67 with rfl | rfl <;> rfl
          rw [ite_eq_left h67]
          obtain ⟨o, eo, ho⟩ := fe_is_odd_F chk yo vy ny
          rw [eo, obind, par_dec t ht67 o (beNat (rest.drop 32)) (by rw [ho, gy, hby])]
          by_cases hp : beNat (rest.drop 32) % 2 = t.toNat - 6
          · simp only [hp, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, hxp, hyp, or_true, and_self,
              ite_true]
            exact key (pure PUnit.unit) rfl
          · simp only [hp, decide_false, Bool.not_false, ite_true, h4, false_or, and_false, ite_false]
            exact ⟨none, rfl, trivial⟩
      · have hok2 : oky = false := by rw [hoky]; simpa using hly
        rw [hok2]
        simp only [Bool.not_false, ite_true]
        have : ¬ beNat (rest.drop 32) < p := by rw [← hby, ← P_eq_p]; exact hly
        simp only [this, false_and, and_false, ite_false]
        exact ⟨none, rfl, trivial⟩
    · have hok' : okx = false := by rw [hokx]; simpa using hlx
      rw [hok']
      simp only [Bool.not_false, ite_true]
      have : ¬ beNat (rest.take 32) < p := by rw [← hbx, ← P_eq_p]; exact hlx
      simp only [this, false_and, ite_false]
      exact ⟨none, rfl, trivial⟩
  · have hbt : (t == 0x04 || t == 0x06 || t == 0x07) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨⟨fun h => ht (Or.inl h), fun h => ht (Or.inr (Or.inl h))⟩, fun h => ht (Or.inr (Or.inr h))⟩
    rw [ite_eq_right (by simp [hbt]), ite_eq_right ht]
    exact ⟨none, rfl, trivial⟩

theorem ec_pubkey_parse_spec (chk : Bool) (input : List UInt8) :
    ec_pubkey_parse chk input = some (match pubkeyParse input with
      | some P => (1, ptBytes P)
      | none => (0, zeros64)) := by
  have gen : ∀ q, PR q (pubkeyParse input) →
      ((match q with
        | none => pure (0, zeros64)
        | some Q => do
          let sub ← ge_is_in_correct_subgroup chk Q
          if sub == 0 then return (0, zeros64)
          let d ← pubkey_save chk Q
          pure (1, d)) : Option (Int × List UInt8)) = some (match pubkeyParse input with
        | some P => (1, ptBytes P)
        | none => (0, zeros64)) := by
    intro q hq
    cases q with
    | none =>
      cases h : pubkeyParse input with
      | none => rfl
      | some P => rw [h] at hq; exact absurd hq id
    | some g =>
      cases h : pubkeyParse input with
      | none => rw [h] at hq; exact absurd hq id
      | some P =>
        rw [h] at hq
        obtain ⟨hg, gi, gon, gp⟩ := hq
        simp only [ge_is_in_correct_subgroup]
        rw [ge_verify_ok chk _ hg, obind]
        simp only [pure_bind, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
        rw [pubkey_save_spec chk g hg gi gon, gp]
        rfl
  simp only [ec_pubkey_parse]
  by_cases h33 : input.length = 33
  · obtain ⟨q, e, hq⟩ := ge_parse33_spec chk input h33
    rw [h33]
    simp only
    rw [e, obind]
    exact gen q hq
  · by_cases h65 : input.length = 65
    · obtain ⟨q, e, hq⟩ := ge_parse65_spec chk input h65
      rw [h65]
      simp only
      rw [e, obind]
      exact gen q hq
    · have hn : pubkeyParse input = none := by
        cases input with
        | nil => rfl
        | cons t rest =>
          simp only [List.length_cons] at h33 h65
          simp only [pubkeyParse, show rest.length ≠ 32 by omega, show rest.length ≠ 64 by omega, and_false,
            ite_false]
      split
      · rename_i h; exact absurd h h33
      · rename_i h; exact absurd h h65
      · exact gen none (by rw [hn]; trivial)

end Top
