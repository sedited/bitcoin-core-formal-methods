import MagGen.GenLoop
import Group.Affine
import Group.Globalz

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

def zz (a : List Gej) (t : ℕ) : F := toF (a[t]?.getD gejDefault).z

noncomputable def pz (a : List Gej) (j : ℕ) : F := ∏ t ∈ Finset.range (j + 1), zz a t

theorem zz_eq (a : List Gej) (t : ℕ) (h : t < a.length) : zz a t = toF a[t].z := by
  simp [zz, List.getElem?_eq_getElem h]

theorem pz_succ (a : List Gej) (j : ℕ) : pz a (j + 1) = pz a j * zz a (j + 1) := by
  simp only [pz]; rw [Finset.prod_range_succ]

theorem pz_ne (a : List Gej) (hz : ∀ t (h : t < a.length), toF a[t].z ≠ 0) (j : ℕ) (hj : j < a.length) : pz a j ≠ 0 := by
  simp only [pz]
  rw [Finset.prod_ne_zero_iff]
  intro t ht
  rw [Finset.mem_range] at ht
  rw [zz_eq a t (by omega)]
  exact hz t (by omega)

def XsOK (xs : List Fe) (j : ℕ) (v : F) : Prop :=
  Valid (xs.getD j default) ∧ (xs.getD j default).magnitude ≤ 1 ∧ toF (xs.getD j default) = v

theorem getD_set_self {α : Type} [Inhabited α] (l : List α) (i : ℕ) (v : α) (h : i < l.length) :
    (l.set i v).getD i default = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem getD_set_other {α : Type} [Inhabited α] (l : List α) (i j : ℕ) (v : α) (h : j ≠ i) :
    (l.set i v).getD j default = l.getD j default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem lget_getD {α : Type} [Inhabited α] (l : List α) (j : ℕ) (h : j < l.length) :
    lget l (j : ℤ) = some (l.getD j default) := by
  rw [lget_get l j h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

theorem prod_loop_spec (chk : Bool) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t]) :
    ∀ k i (xs : List Fe), a.length ≤ i + k → 1 ≤ i → xs.length = a.length →
      (∀ j, j < i → XsOK xs j (pz a j)) →
      ∃ xs', prod_loop chk a k i xs = some xs' ∧ xs'.length = a.length ∧ ∀ j, j < a.length → XsOK xs' j (pz a j) := by
  intro k
  induction k with
  | zero =>
    intro i xs hi _ hl hx
    exact ⟨xs, rfl, hl, fun j hj => hx j (by omega)⟩
  | succ k ih =>
    intro i xs hi h1 hl hx
    by_cases hia : i < a.length
    swap
    · simp only [prod_loop, hia, ite_false]
      exact ⟨xs, rfl, hl, fun j hj => hx j (by omega)⟩
    simp only [prod_loop, hia, ite_true]
    have hp := hx (i - 1) (by omega)
    obtain ⟨pv, pm, pf⟩ := hp
    rw [show ((i - 1 : ℕ) : ℤ) = ((i - 1 : ℕ) : ℤ) from rfl, lget_getD xs (i - 1) (by omega), obind,
      lget_get a i hia, obind]
    obtain ⟨v, ev, vv, mv, -, fv⟩ := fe_mul_F chk _ a[i].z pv (hok i hia).z (by omega) (by have := (hok i hia).mz; omega)
    rw [ev, obind, lset_get xs i v (by omega), obind]
    apply ih (i + 1) _ (by omega) (by omega) (by simp [hl])
    intro j hj
    by_cases hji : j = i
    · subst hji
      refine ⟨by rw [getD_set_self _ _ _ (by omega)]; exact vv, by rw [getD_set_self _ _ _ (by omega), mv],
        by
          have key : pz a j = pz a (j - 1) * zz a j := by
            have := pz_succ a (j - 1); rwa [show j - 1 + 1 = j by omega] at this
          rw [getD_set_self _ _ _ (by omega), fv, pf, key, zz_eq a j hia]⟩
    · rw [XsOK, getD_set_other _ _ _ _ hji]
      exact hx j (by omega)

theorem back_loop_spec (chk : Bool) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t])
    (hz : ∀ t (h : t < a.length), toF a[t].z ≠ 0) :
    ∀ i k (u : Fe) (xs : List Fe), i ≤ k → i < a.length → xs.length = a.length →
      Valid u → u.magnitude ≤ 1 → toF u = (pz a i)⁻¹ →
      (∀ j, j < i → XsOK xs j (pz a j)) → (∀ j, i < j → j < a.length → XsOK xs j (zz a j)⁻¹) →
      ∃ u' xs', back_loop chk a k i u xs = some (u', xs') ∧ xs'.length = a.length ∧
        Valid u' ∧ u'.magnitude ≤ 1 ∧ toF u' = (zz a 0)⁻¹ ∧ ∀ j, 0 < j → j < a.length → XsOK xs' j (zz a j)⁻¹ := by
  intro i
  induction i with
  | zero =>
    intro k u xs _ _ hl uv um uf _ hx2
    have hu : toF u = (zz a 0)⁻¹ := by rw [uf]; simp [pz]
    cases k with
    | zero => exact ⟨u, xs, rfl, hl, uv, um, hu, hx2⟩
    | succ k => exact ⟨u, xs, by simp [back_loop], hl, uv, um, hu, hx2⟩
  | succ i ih =>
    intro k u xs hk hi hl uv um uf hx1 hx2
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [back_loop, show i + 1 > 0 by omega, ite_true, show i + 1 - 1 = i by omega]
    obtain ⟨pv, pm, pf⟩ := hx1 i (by omega)
    rw [lget_getD xs i (by omega), obind]
    obtain ⟨v, ev, vv, mv, -, fv⟩ := fe_mul_F chk _ u pv uv (by omega) (by omega)
    rw [ev, obind, lset_get xs (i + 1) v (by omega), obind, lget_get a (i + 1) hi, obind]
    obtain ⟨u2, eu, uv2, um2, -, fu⟩ := fe_mul_F chk u a[i + 1].z uv (hok (i + 1) hi).z (by omega)
      (by have := (hok (i + 1) hi).mz; omega)
    rw [eu, obind]
    have hpi := pz_ne a hz i (by omega)
    have hzi := hz (i + 1) hi
    apply ih k u2 _ (by omega) (by omega) (by simp [hl]) uv2 (by omega)
    · rw [fu, uf, pz_succ, zz_eq a (i + 1) hi]; field_simp
    · intro j hj
      rw [XsOK, getD_set_other _ _ _ _ (by omega)]
      exact hx1 j (by omega)
    · intro j hj1 hj2
      by_cases hji : j = i + 1
      · subst hji
        refine ⟨by rw [getD_set_self _ _ _ (by omega)]; exact vv, by rw [getD_set_self _ _ _ (by omega), mv],
          by rw [getD_set_self _ _ _ (by omega), fv, pf, uf, pz_succ, zz_eq a (i + 1) hi]; field_simp⟩
      · rw [XsOK, getD_set_other _ _ _ _ hji]
        exact hx2 j (by omega) hj2

def AllOK (b : F) (a : List Gej) (r : List Ge) : Prop :=
  r.length = a.length ∧ ∀ j (h : j < a.length), GeOK (r.getD j default) ∧ GeOn b (r.getD j default) ∧
    (r.getD j default).infinity = a[j].infinity ∧ toPt b (r.getD j default) = toPtJ b a[j]

theorem zinv_loop_spec (chk : Bool) (b : F) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t])
    (hinf : ∀ t (h : t < a.length), a[t].infinity = 0) (hon : ∀ t (h : t < a.length), JOn b a[t])
    (xs : List Fe) (hxs : ∀ j, j < a.length → XsOK xs j (zz a j)⁻¹) (hxl : xs.length = a.length) :
    ∀ k i (r : List Ge), i + k = a.length → r.length = a.length →
      (∀ j (h : j < a.length), j < i → GeOK (r.getD j default) ∧ GeOn b (r.getD j default) ∧
        (r.getD j default).infinity = a[j].infinity ∧ toPt b (r.getD j default) = toPtJ b a[j]) →
      ∃ r', zinv_loop chk a xs k i r = some r' ∧ AllOK b a r' := by
  intro k
  induction k with
  | zero =>
    intro i r hi hl hr
    exact ⟨r, rfl, hl, fun j hj => hr j hj (by omega)⟩
  | succ k ih =>
    intro i r hi hl hr
    have hia : i < a.length := by omega
    simp only [zinv_loop, hia, ite_true]
    rw [lget_get a i hia, obind, lget_getD xs i (by omega), obind]
    obtain ⟨xv, xm, xf⟩ := hxs i hia
    obtain ⟨g, eg, hg, ginf, -, -, gpt⟩ := ge_set_gej_zinv_spec chk b a[i] _ (hok i hia) xv (by omega) (hinf i hia)
    rw [eg, obind, lset_get r i g (by omega), obind]
    apply ih (i + 1) _ (by omega) (by simp [hl])
    intro j hja hj
    by_cases hji : j = i
    · subst hji
      rw [getD_set_self _ _ _ (by omega)]
      obtain ⟨z0, oj⟩ := hon j hia (hinf j hia)
      have h1 : toF (xs.getD j default) * toF a[j].z = 1 := by rw [xf, zz_eq a j hia]; field_simp
      obtain ⟨gon, gpt'⟩ := gpt h1 (hon j hia)
      exact ⟨hg, gon, by rw [ginf, hinf j hia], gpt'⟩
    · rw [getD_set_other _ _ _ _ hji]
      exact hr j hja (by omega)

theorem forIn_ok' {α : Type} (l : List α) (f : α → Option Unit) (h : ∀ x ∈ l, f x = some ()) :
    (forIn l PUnit.unit fun x _ => do
      f x
      pure (ForInStep.yield PUnit.unit) : Option PUnit) = some PUnit.unit := forIn_ok l f h

theorem all_verify_ok (chk : Bool) (a : List Gej) (hok : ∀ g ∈ a, GejOK g) (hinf : ∀ g ∈ a, g.infinity = 0) :
    all_verify chk a = some () := by
  unfold all_verify
  induction a with
  | nil => rfl
  | cons g t ih =>
    rw [List.forIn_cons, gej_verify_ok chk g (hok g (by simp)), obind, gej_is_infinity_spec chk g (hok g (by simp)),
      obind, vbind _ (by simp [hinf g (by simp)])]
    simp only [pure_bind]
    exact ih (fun x hx => hok x (by simp [hx])) (fun x hx => hinf x (by simp [hx]))

theorem all_verify_var_ok (chk : Bool) (a : List Gej) (hok : ∀ g ∈ a, GejOK g) : all_verify_var chk a = some () := by
  unfold all_verify_var
  rw [forIn_ok' a (gej_verify chk) (fun g hg => gej_verify_ok chk g (hok g hg))]
  rfl

theorem ge_all_verify_ok (chk : Bool) (r : List Ge) (hok : ∀ g ∈ r, GeOK g) : ge_all_verify chk r = some () := by
  unfold ge_all_verify
  rw [forIn_ok' r (ge_verify chk) (fun g hg => ge_verify_ok chk g (hok g hg))]
  rfl

theorem allOK_mem (b : F) (a : List Gej) (r : List Ge) (h : AllOK b a r) : ∀ g ∈ r, GeOK g := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
  have := (h.2 j (by rw [← h.1]; exact hj)).1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this

theorem ge_set_all_gej_spec (chk : Bool) (h0 : H0c) (b : F) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t])
    (hinf : ∀ t (h : t < a.length), a[t].infinity = 0) (hon : ∀ t (h : t < a.length), JOn b a[t]) :
    ∃ r, ge_set_all_gej chk a = some r ∧ AllOK b a r := by
  have hz : ∀ t (h : t < a.length), toF a[t].z ≠ 0 := fun t h => (hon t h (hinf t h)).1
  have hok' : ∀ g ∈ a, GejOK g := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact hok j hj
  have hinf' : ∀ g ∈ a, g.infinity = 0 := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact hinf j hj
  suffices H : ∃ r, ge_set_all_gej_impl chk a = some r ∧ AllOK b a r by
    obtain ⟨r, e, hr⟩ := H
    cases chk
    · rw [show ge_set_all_gej false a = (ge_set_all_gej_impl false a >>= fun r => pure r) from rfl, e]
      exact ⟨r, rfl, hr⟩
    · rw [show ge_set_all_gej true a = (all_verify true a >>= fun _ => ge_set_all_gej_impl true a >>= fun r =>
          ge_all_verify true r >>= fun _ => pure r) from rfl,
        all_verify_ok true a hok' hinf', obind, e, obind, ge_all_verify_ok true r (allOK_mem b a r hr), obind]
      exact ⟨r, rfl, hr⟩
  unfold ge_set_all_gej_impl
  by_cases hl : a.length = 0
  · have : a = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    exact ⟨[], rfl, rfl, fun j hj => absurd hj (by simp)⟩
  have hlb : (a.length == 0) = false := by simp [hl]
  simp only [hlb, Bool.false_eq_true, ite_false]
  have h0a : 0 < a.length := Nat.pos_of_ne_zero hl
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, lget_get a 0 h0a, obind]
  have hxl : ((List.replicate a.length (default : Fe)).set 0 a[0].z).length = a.length := by simp
  obtain ⟨xs, ex, xl, hx⟩ := prod_loop_spec chk a hok a.length 1 _ (by omega) le_rfl hxl (fun j hj => by
    obtain rfl : j = 0 := by omega
    have hl0 : 0 < (List.replicate a.length (default : Fe)).length := by simp; omega
    refine ⟨by rw [getD_set_self _ _ _ hl0]; exact (hok 0 h0a).z,
      by rw [getD_set_self _ _ _ hl0]; exact (hok 0 h0a).mz, ?_⟩
    rw [getD_set_self _ _ _ hl0, pz]; simp [zz_eq a 0 h0a])
  rw [ex, obind, lget_getD xs (a.length - 1) (by omega), obind]
  obtain ⟨lv, lm, lf⟩ := hx (a.length - 1) (by omega)
  obtain ⟨u, eu, uv, um, uf⟩ := inv_exists chk _ lv h0
  have uf' := uf (by rw [lf]; exact pz_ne a hz _ (by omega))
  rw [eu, obind]
  obtain ⟨u', xs', eb, xl', uv', um', uf'', hx'⟩ := back_loop_spec chk a hok hz (a.length - 1) a.length u xs (by omega)
    (by omega) xl uv um
    (by rw [uf', lf]) (fun j hj => hx j (by omega)) (fun j hj1 hj2 => absurd hj2 (by omega))
  rw [eb, obind]
  dsimp only
  rw [lset_get xs' 0 u' (by omega), obind]
  have hxs : ∀ j, j < a.length → XsOK (xs'.set 0 u') j (zz a j)⁻¹ := by
    intro j hj
    by_cases h0j : j = 0
    · subst h0j
      exact ⟨by rw [getD_set_self _ _ _ (by omega)]; exact uv', by rw [getD_set_self _ _ _ (by omega)]; exact um',
        by rw [getD_set_self _ _ _ (by omega)]; exact uf''⟩
    · rw [XsOK, getD_set_other _ _ _ _ h0j]; exact hx' j (by omega) hj
  exact zinv_loop_spec chk b a hok hinf hon _ hxs (by simp [xl']) a.length 0 _ (by omega) (by simp)
    (fun j _ hj => absurd hj (by omega))

end MagGen
