import MagConst.JacTop2

namespace MagConst

open Divsteps Modinv

def TS (M X : Int) (j : Nat) : PS := pstate (-1) M X false (62 * j)

structure JInv (M X : Int) (j : Nat) (s : JSt) : Prop where
  eta : (TS M X j).s.d = -2 * s.eta.toInt
  fv : valL s.len s.f = (TS M X j).s.f
  gv : valL s.len s.g = (TS M X j).s.g
  len : 1 ≤ s.len ∧ s.len ≤ 5
  fl : LimbsC s.len s.f
  gl : LimbsC s.len s.g
  f1 : s.len = 1 → s.f.v1 = 0
  g1 : s.len = 1 → s.g.v1 = 0
  f0 : N62 s.f.v0 ∨ s.f.v1 = 0
  g0 : N62 s.g.v0 ∨ s.g.v1 = 0
  fb : valL s.len s.f ≤ BL s.len
  gb : valL s.len s.g ≤ BL s.len
  jac : s.jac.toNat % 2 = jb (TS M X j).j

theorem jchecks_ok (chk : Bool) (mi : ModInfo) (len : Int) (f g : S62)
    (h1 : 0 < valL len f ∧ valL len f ≤ val mi.modulus) (h2 : 0 < valL len g ∧ valL len g < val mi.modulus) :
    jchecks chk mi len f g = some () := by
  unfold jchecks
  rw [vcheck_bind _ (decide_eq_true (by omega)), vcheck_bind _ (decide_eq_true (by omega)),
    vcheck_bind _ (decide_eq_true (by omega))]
  exact vcheck_true (decide_eq_true (by omega))

theorem jstep_back (chk : Bool) (mi : ModInfo) (len : Int) (hl : 1 ≤ len ∧ len ≤ 5) (eta : Int64) (f g : S62)
    (jac : UInt32) (hnf : NormL len f) (hng : NormL len g)
    (hF : 0 < valL len f ∧ valL len f ≤ val mi.modulus) (hG : 0 < valL len g ∧ valL len g < val mi.modulus) :
    ∃ r, (do
      let done ← (if f.v0 == 1 then do
          let cond ← or_loop f len 1 0
          pure (cond == 0)
        else pure false : Option Bool)
      if done then
        return Sum.inl (1 - 2 * ((jac &&& 1).toNat : Int))
      let fn ← getv f (len - 1)
      let gn ← getv g (len - 1)
      let cond := (Int64.ofInt (len - 2) >>> 63) ||| fn ||| gn
      let len' := if cond == 0 then len - 1 else len
      jchecks chk mi len' f g
      return (Sum.inr (⟨eta, f, g, len', jac⟩ : JSt) : Int ⊕ JSt)) = some r ∧
    (match r with
     | .inl res => res = 1 - 2 * ((jac.toNat % 2 : ℕ) : Int) ∧ valL len f = 1
     | .inr s' => ∃ len', s' = ⟨eta, f, g, len', jac⟩ ∧ 1 ≤ len' ∧ len' ≤ 5 ∧ valL len' f = valL len f ∧
        valL len' g = valL len g ∧ (len' = len ∨ (len' = len - 1 ∧ 2 ≤ len ∧ (len = 2 → f.v1 = 0 ∧ g.v1 = 0)))) := by
  obtain ⟨b, hb, hbv⟩ := done_one len hl f
  rw [hb, obind_some']
  by_cases hbt : b = true
  · subst hbt
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    refine ⟨_, rfl, ?_, hbv rfl⟩
    rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]
  · have hbf : b = false := by cases b <;> simp_all
    subst hbf
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
    obtain ⟨fn, hfn⟩ := getv_top len hl f
    obtain ⟨gn, hgn⟩ := getv_top len hl g
    rw [hfn, obind_some', hgn, obind_some']
    simp only []
    by_cases hc : ((Int64.ofInt (len - 2) >>> 63 ||| fn ||| gn) == 0) = true
    · obtain ⟨hl2, hf0, hg0⟩ := (jcond_spec len hl fn gn).mp hc
      have ef := valL_drop len ⟨hl2, hl.2⟩ f fn hfn hf0
      have eg := valL_drop len ⟨hl2, hl.2⟩ g gn hgn hg0
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc), jchecks_ok chk mi (len - 1) f g (by rw [ef]; exact hF)
        (by rw [eg]; exact hG), obind_some']
      refine ⟨_, rfl, len - 1, rfl, by omega, by omega, ef, eg, Or.inr ⟨rfl, hl2, fun h2 => ?_⟩⟩
      subst h2
      have e1 : some f.v1 = some fn := by rw [← hfn]; rfl
      have e2 : some g.v1 = some gn := by rw [← hgn]; rfl
      exact ⟨by rw [Option.some.inj e1, hf0], by rw [Option.some.inj e2, hg0]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc), jchecks_ok chk mi len f g hF hG, obind_some']
      exact ⟨_, rfl, len, rfl, hl.1, hl.2, rfl, rfl, Or.inl rfl⟩

end MagConst
