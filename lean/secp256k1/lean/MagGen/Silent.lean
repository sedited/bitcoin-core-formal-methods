import MagGen.Musig

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult WeierstrassCurve.Affine

def sp_candidates (chk : Bool) (tx uneg : Ge) : Option (Gej × Gej) := do
  let txj ← gej_set_ge chk tx
  let (c1, _) ← gej_add_ge_var chk txj uneg none
  let txn ← gej_neg chk txj
  let (c2, _) ← gej_add_ge_var chk txn uneg none
  pure (c1, c2)

def sp_check_batch (chk : Bool) (fuel : Nat) (cands : List Gej) : Option (List Ge) := do
  let r ← ge_set_all_gej_var chk fuel cands
  for g in r do
    let inf ← ge_is_infinity chk g
    vcheck chk (inf == 0)
  pure r

theorem toPt_some (q : Ge) (hq : q.infinity = 0) (hon : GeOn 7 q) :
    ∃ h, toPt 7 q = Point.some (toF q.x) (toF q.y) h := by
  have o := hon hq
  unfold OnJ at o
  have hy : toF q.y ^ 2 = toF q.x ^ 3 + 7 := by linear_combination o
  refine ⟨nonsingular_of 7 _ _ seven_ne hy, ?_⟩
  rw [toPt_fin hq]
  have := ptJ_some' (b := 7) (x := toF q.x) (y := toF q.y) (Z := 1) seven_ne one_ne_zero hy
  simpa using this

theorem sp_candidates_spec (chk : Bool) (tx u uneg : Ge) (htx : GeOK tx) (hti : tx.infinity = 0) (hto : GeOn 7 tx)
    (_hu : GeOK u) (hui : u.infinity = 0) (huo : GeOn 7 u) (hn : GeOK uneg) (hno : GeOn 7 uneg)
    (hneg : toPt 7 uneg = -toPt 7 u) (hx : toF tx.x ≠ toF u.x) :
    ∃ c1 c2, sp_candidates chk tx uneg = some (c1, c2) ∧ GejOK c1 ∧ JOn 7 c1 ∧ c1.infinity = 0 ∧
      GejOK c2 ∧ JOn 7 c2 ∧ c2.infinity = 0 := by
  obtain ⟨tj, etj, htj, -, -, -, -, tjon, tjpt⟩ := gej_set_ge_spec chk 7 tx htx
  obtain ⟨c1, z1, e1, h1, o1, p1, -, -⟩ := gej_add_ge_var_spec chk 7 seven_ne noY7 tj uneg htj hn (tjon hto) hno none
    (fun _ => rfl)
  obtain ⟨tn, etn, htn, -, -, -, -, tnon, tnpt⟩ := gej_neg_spec chk 7 tj htj
  obtain ⟨c2, z2, e2, h2, o2, p2, -, -⟩ := gej_add_ge_var_spec chk 7 seven_ne noY7 tn uneg htn hn (tnon (tjon hto)) hno
    none (fun _ => rfl)
  obtain ⟨hT, eT⟩ := toPt_some tx hti hto
  obtain ⟨hU, eU⟩ := toPt_some u hui huo
  have ne1 : toPtJ 7 c1 ≠ 0 := by
    rw [p1, tjpt, hneg, eT, eU]
    intro e
    have := add_neg_eq_zero.mp e
    simp only [Point.some.injEq] at this
    exact hx this.1
  have ne2 : toPtJ 7 c2 ≠ 0 := by
    rw [p2, tnpt, tjpt, hneg, eT, eU, ← neg_add]
    intro e
    rw [neg_eq_zero] at e
    have := eq_neg_of_add_eq_zero_left e
    rw [Point.neg_some] at this
    simp only [Point.some.injEq] at this
    exact hx this.1
  refine ⟨c1, c2, ?_, h1, o1, inf0_of_ne h1 rfl ne1, h2, o2, inf0_of_ne h2 rfl ne2⟩
  unfold sp_candidates
  rw [etj, obind, e1, obind]
  dsimp only
  rw [etn, obind, e2, obind]
  rfl

theorem sp_check_batch_spec (chk : Bool) (h0 : H0) (fuel : ℕ) (hfuel : 12 ≤ fuel) (cands : List Gej)
    (hok : ∀ t (h : t < cands.length), GejOK cands[t]) (hon : ∀ t (h : t < cands.length), JOn 7 cands[t])
    (hinf : ∀ t (h : t < cands.length), cands[t].infinity = 0) :
    ∃ r, sp_check_batch chk fuel cands = some r ∧ AllOK 7 cands r := by
  obtain ⟨r, e, hr⟩ := ge_set_all_gej_var_spec chk h0 fuel hfuel 7 cands hok hon
  have hri : ∀ g ∈ r, GeOK g ∧ g.infinity = 0 := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hj' : j < cands.length := by rw [← hr.1]; exact hj
    obtain ⟨a, -, b, -⟩ := hr.2 j hj'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at a b
    exact ⟨a, by rw [b, hinf j hj']⟩
  unfold sp_check_batch
  rw [e, obind]
  have hloop : ∀ l : List Ge, (∀ g ∈ l, GeOK g ∧ g.infinity = 0) →
      (forIn l PUnit.unit fun g _ => do
        let inf ← ge_is_infinity chk g
        vcheck chk (inf == 0)
        pure (ForInStep.yield PUnit.unit) : Option PUnit) = some PUnit.unit := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons g t ih =>
      intro hl
      obtain ⟨hg, gi⟩ := hl g (by simp)
      rw [List.forIn_cons, ge_is_infinity_spec chk g hg, obind, vbind _ (by simp [gi])]
      simp only [pure_bind]
      exact ih (fun x hx => hl x (by simp [hx]))
  rw [hloop r hri, obind]
  exact ⟨r, rfl, hr⟩

end MagGen
