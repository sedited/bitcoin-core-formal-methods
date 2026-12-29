import MagConst.InvSpec3

namespace MagConst

open Field Spec Modinv Group

theorem xelligatorswift_loop_spec (h0 : H0) (chk : Bool) (x : Fe) (hx : Valid x) (hxc : IsSquare (toF x ^ 3 + 7)) :
    ∀ cands : List (Int × (Nat → UInt8)), (∀ c ∈ cands, 0 ≤ c.1 ∧ c.1 < 8) →
      (chk = true → ∀ c ∈ cands, ((b32 c.2 : ℕ) : F) ≠ 0) →
      ∃ r, xelligatorswift_loop chk x cands = some r ∧ ∀ u t, r = some (u, t) → Valid t ∧ t.magnitude = 1 := by
  intro cands
  induction cands with
  | nil => intro _ _; exact ⟨none, rfl, fun u t h => by cases h⟩
  | cons c rest ih =>
    intro hc hu
    obtain ⟨u, eu, vu, -, -, fu⟩ := fe_set_b32_mod_F chk c.2
    obtain ⟨r, er, hr⟩ := xswiftec_inv_var_spec h0 chk x u hx vu hxc c.1 (hc c (by simp))
    have hrest := ih (fun c' h => hc c' (by simp [h])) (fun hk c' h => hu hk c' (by simp [h]))
    rcases c with ⟨branch, u32⟩
    simp only [xelligatorswift_loop]
    rw [eu, obind]
    have tail : ∃ r', (do
        let r ← xswiftec_inv_var chk x u branch
        match r with
        | some t => pure (some (u, t))
        | none => xelligatorswift_loop chk x rest : Option (Option (Fe × Fe))) = some r' ∧
          ∀ u t, r' = some (u, t) → Valid t ∧ t.magnitude = 1 := by
      rw [er, obind]
      cases r with
      | some t => exact ⟨some (u, t), rfl, fun u' t' h => by cases h; exact hr t rfl⟩
      | none => exact hrest
    cases chk
    · simp only [Bool.false_eq_true, ite_false]
      exact tail
    · simp only [ite_true]
      have hu0 : toF u ≠ 0 := by rw [fu]; exact hu rfl _ (by simp)
      rw [fe_normalizes_to_zero_var_F true u vu, obind, vcheck_ok (by simp only [decide_eq_false hu0]; rfl), obind]
      exact tail

theorem elligatorswift_var_spec (h0 : H0) (chk : Bool) (p : Ge) (hp : GeOK p) (hy : p.y.normalized = 1)
    (hxc : IsSquare (toF p.x ^ 3 + 7)) (cands : List (Int × (Nat → UInt8))) (hc : ∀ c ∈ cands, 0 ≤ c.1 ∧ c.1 < 8)
    (hu : chk = true → ∀ c ∈ cands, ((b32 c.2 : ℕ) : F) ≠ 0) :
    ∃ r, elligatorswift_var chk p cands = some r ∧ ∀ u t, r = some (u, t) → Valid t ∧ t.normalized = 1 := by
  obtain ⟨r, er, hr⟩ := xelligatorswift_loop_spec h0 chk p.x hp.x hxc cands hc hu
  simp only [elligatorswift_var]
  rw [er, obind]
  cases r with
  | none => exact ⟨none, rfl, fun u t h => by cases h⟩
  | some ut =>
    rcases ut with ⟨u, t⟩
    obtain ⟨vt, -⟩ := hr u t rfl
    obtain ⟨t1, e1, v1, m1, n1, f1, -⟩ := fe_normalize_var_F chk t vt
    obtain ⟨ot, eot, hot⟩ := fe_is_odd_F chk t1 v1 n1
    obtain ⟨oy, eoy, hoy⟩ := fe_is_odd_F chk p.y hp.y hy
    dsimp only
    rw [e1, obind, eot, obind, eoy, obind]
    by_cases hne : (ot != oy) = true
    · rw [ite_eq_left hne]
      obtain ⟨t2, e2, v2, m2, -, f2⟩ := fe_negate_F chk t1 1 v1 (by decide) (by decide) (by omega)
      obtain ⟨t3, e3, v3, m3, n3, f3, -⟩ := fe_normalize_var_F chk t2 v2
      rw [e2, obind, e3, obind]
      exact ⟨some (u, t3), rfl, fun u' t' h => by cases h; exact ⟨v3, n3⟩⟩
    · rw [ite_eq_right hne]
      exact ⟨some (u, t1), rfl, fun u' t' h => by cases h; exact ⟨v1, n1⟩⟩

end MagConst
