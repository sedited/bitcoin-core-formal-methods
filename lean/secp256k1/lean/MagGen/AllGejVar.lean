import MagGen.AllGej

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

def ag (a : List Gej) (t : ℕ) : Gej := a[t]?.getD gejDefault

theorem ag_eq (a : List Gej) (t : ℕ) (h : t < a.length) : ag a t = a[t] := by
  simp [ag, List.getElem?_eq_getElem h]

noncomputable def pp (a : List Gej) : ℕ → F
  | 0 => if (ag a 0).infinity = 0 then zz a 0 else 1
  | j + 1 => if (ag a (j + 1)).infinity = 0 then pp a j * zz a (j + 1) else pp a j

theorem pp_succ (a : List Gej) (j : ℕ) :
    pp a (j + 1) = if (ag a (j + 1)).infinity = 0 then pp a j * zz a (j + 1) else pp a j := rfl

theorem pp_zero (a : List Gej) : pp a 0 = if (ag a 0).infinity = 0 then zz a 0 else 1 := rfl

theorem pp_skip (a : List Gej) (l : ℕ) : ∀ m, l ≤ m → (∀ t, l < t → t ≤ m → (ag a t).infinity ≠ 0) → pp a m = pp a l := by
  intro m
  induction m with
  | zero =>
    intro h _
    have : l = 0 := by omega
    subst this; rfl
  | succ m ih =>
    intro h hs
    by_cases hlm : l = m + 1
    · rw [hlm]
    · rw [pp_succ, ite_eq_right (hs (m + 1) (by omega) le_rfl)]
      exact ih (by omega) (fun t h1 h2 => hs t h1 (by omega))

theorem pp_none (a : List Gej) : ∀ m, (∀ t, t ≤ m → (ag a t).infinity ≠ 0) → pp a m = 1 := by
  intro m
  induction m with
  | zero => intro h; rw [pp_zero, ite_eq_right (h 0 le_rfl)]
  | succ m ih =>
    intro h
    rw [pp_succ, ite_eq_right (h (m + 1) le_rfl)]
    exact ih (fun t ht => h t (by omega))

theorem pp_ne (a : List Gej) (hz : ∀ t (h : t < a.length), a[t].infinity = 0 → toF a[t].z ≠ 0) :
    ∀ j, j < a.length → pp a j ≠ 0 := by
  intro j
  induction j with
  | zero =>
    intro hj
    rw [pp_zero]
    split
    · rename_i h; rw [zz_eq a 0 hj]; exact hz 0 hj (by rw [← ag_eq a 0 hj]; exact h)
    · exact one_ne_zero
  | succ j ih =>
    intro hj
    rw [pp_succ]
    split
    · rename_i h
      exact mul_ne_zero (ih (by omega)) (by rw [zz_eq a _ hj]; exact hz _ hj (by rw [← ag_eq a _ hj]; exact h))
    · exact ih (by omega)

def RX (r : List Ge) (j : ℕ) (v : F) : Prop :=
  Valid (r.getD j default).x ∧ (r.getD j default).x.magnitude ≤ 1 ∧ toF (r.getD j default).x = v

def InfOK (r : List Ge) (j : ℕ) : Prop := GeOK (r.getD j default) ∧ (r.getD j default).infinity = 1

structure ProdInv (a : List Gej) (i : ℕ) (last : Option ℕ) (r : List Ge) : Prop where
  len : r.length = a.length
  lnone : last = none → ∀ t, t < i → (ag a t).infinity ≠ 0
  lsome : ∀ l, last = some l → l < i ∧ (ag a l).infinity = 0 ∧ ∀ t, l < t → t < i → (ag a t).infinity ≠ 0
  fin : ∀ j, j < i → (ag a j).infinity = 0 → RX r j (pp a j)
  inf : ∀ j, j < i → (ag a j).infinity ≠ 0 → InfOK r j

theorem var_prod_spec (chk : Bool) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t]) :
    ∀ k i (last : Option ℕ) (r : List Ge), i + k = a.length → ProdInv a i last r →
      ∃ last' r', var_prod_loop chk a k i last r = some (last', r') ∧ ProdInv a a.length last' r' := by
  intro k
  induction k with
  | zero =>
    intro i last r hi h
    obtain rfl : i = a.length := by omega
    exact ⟨last, r, rfl, h⟩
  | succ k ih =>
    intro i last r hi h
    have hia : i < a.length := by omega
    have hagi := ag_eq a i hia
    simp only [var_prod_loop, hia, ite_true]
    rw [lget_get a i hia, obind]
    by_cases hinf : a[i].infinity = 0
    · have hb : (a[i].infinity != 0) = false := by simp [hinf]
      simp only [hb, Bool.false_eq_true, ite_false]
      have hi' : (ag a i).infinity = 0 := by rw [hagi]; exact hinf
      have cont : ∀ x : Fe, Valid x → x.magnitude ≤ 1 → toF x = pp a i →
          ∃ last' r', (do
            let ri ← lget r (i : Int)
            let r ← lset r i { ri with x := x }
            var_prod_loop chk a k (i + 1) (some i) r) = some (last', r') ∧ ProdInv a a.length last' r' := by
        intro x xv xm xf
        rw [lget_getD r i (by rw [h.len]; exact hia), obind, lset_get r i _ (by rw [h.len]; exact hia), obind]
        apply ih (i + 1) (some i) _ (by omega)
        refine ⟨by simp [h.len], fun e => absurd e (by simp), fun l hl => ?_, fun j hj hjf => ?_, fun j hj hjf => ?_⟩
        · simp only [Option.some.injEq] at hl
          subst hl
          exact ⟨by omega, hi', fun t h1 h2 => absurd h2 (by omega)⟩
        · by_cases hji : j = i
          · subst hji
            refine ⟨?_, ?_, ?_⟩ <;> rw [getD_set_self _ _ _ (by rw [h.len]; exact hia)]
            · exact xv
            · exact xm
            · exact xf
          · rw [RX, getD_set_other _ _ _ _ hji]
            exact h.fin j (by omega) hjf
        · by_cases hji : j = i
          · subst hji; exact absurd hi' hjf
          · rw [InfOK, getD_set_other _ _ _ _ hji]
            exact h.inf j (by omega) hjf
      cases hl : last with
      | none =>
        simp only [pure_bind]
        apply cont a[i].z (hok i hia).z (hok i hia).mz
        have hn := h.lnone hl
        cases i with
        | zero => rw [pp_zero, ite_eq_left hi', zz_eq a 0 hia]
        | succ i' =>
          rw [pp_succ, ite_eq_left hi', pp_none a i' (fun t ht => hn t (by omega)), one_mul, zz_eq a _ hia]
      | some l =>
        obtain ⟨hli, hlf, hlb⟩ := h.lsome l hl
        obtain ⟨rv, rm, rf⟩ := h.fin l hli hlf
        simp only
        rw [lget_getD r l (by rw [h.len]; omega), obind]
        obtain ⟨x, ex, xv, xm, -, xf⟩ := fe_mul_F chk _ a[i].z rv (hok i hia).z (by omega)
          (by have := (hok i hia).mz; omega)
        rw [ex, obind]
        apply cont x xv (by omega)
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        rw [xf, rf, pp_succ, ite_eq_left hi', pp_skip a l i' (by omega) (fun t h1 h2 => hlb t h1 (by omega)),
          zz_eq a _ hia]
    · have hb : (a[i].infinity != 0) = true := by simp [hinf]
      simp only [hb, ite_true]
      have hi' : (ag a i).infinity ≠ 0 := by rw [hagi]; exact hinf
      obtain ⟨g, eg, hg, gi⟩ := ge_set_infinity_spec chk
      rw [eg, obind, lset_get r i g (by rw [h.len]; exact hia), obind]
      apply ih (i + 1) last _ (by omega)
      refine ⟨by simp [h.len], fun e t ht => ?_, fun l hl => ?_, fun j hj hjf => ?_, fun j hj hjf => ?_⟩
      · by_cases hti : t = i
        · subst hti; exact hi'
        · exact h.lnone e t (by omega)
      · obtain ⟨h1, h2, h3⟩ := h.lsome l hl
        refine ⟨by omega, h2, fun t ht1 ht2 => ?_⟩
        by_cases hti : t = i
        · subst hti; exact hi'
        · exact h3 t ht1 (by omega)
      · by_cases hji : j = i
        · subst hji; exact absurd hjf hi'
        · rw [RX, getD_set_other _ _ _ _ hji]
          exact h.fin j (by omega) hjf
      · by_cases hji : j = i
        · subst hji
          rw [InfOK, getD_set_self _ _ _ (by rw [h.len]; exact hia)]
          exact ⟨hg, gi⟩
        · rw [InfOK, getD_set_other _ _ _ _ hji]
          exact h.inf j (by omega) hjf

structure BackInv (a : List Gej) (i last : ℕ) (u : Fe) (r : List Ge) : Prop where
  len : r.length = a.length
  hl : last < a.length
  lf : (ag a last).infinity = 0
  il : i ≤ last
  gap : ∀ t, i ≤ t → t < last → (ag a t).infinity ≠ 0
  uv : Valid u
  um : u.magnitude ≤ 1
  uf : toF u = (pp a last)⁻¹
  lo : ∀ j, j < i → (ag a j).infinity = 0 → RX r j (pp a j)
  hi : ∀ j, last < j → j < a.length → (ag a j).infinity = 0 → RX r j (zz a j)⁻¹
  inf : ∀ j, j < a.length → (ag a j).infinity ≠ 0 → InfOK r j

theorem var_back_spec (chk : Bool) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t])
    (hz : ∀ t (h : t < a.length), a[t].infinity = 0 → toF a[t].z ≠ 0) :
    ∀ i k last (u : Fe) (r : List Ge), i ≤ k → BackInv a i last u r →
      ∃ last' u' r', var_back_loop chk a k i last u r = some (last', u', r') ∧ BackInv a 0 last' u' r' := by
  intro i
  induction i with
  | zero =>
    intro k last u r _ h
    cases k with
    | zero => exact ⟨last, u, r, rfl, h⟩
    | succ k => exact ⟨last, u, r, by simp [var_back_loop], h⟩
  | succ i ih =>
    intro k last u r hk h
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [var_back_loop, show i + 1 > 0 by omega, ite_true, show i + 1 - 1 = i by omega]
    have hia : i < a.length := by have := h.il; have := h.hl; omega
    have hagi := ag_eq a i hia
    rw [lget_get a i hia, obind]
    by_cases hinf : a[i].infinity = 0
    · have hb : (a[i].infinity == 0) = true := by simp [hinf]
      simp only [hb, ite_true]
      have hi' : (ag a i).infinity = 0 := by rw [hagi]; exact hinf
      obtain ⟨rv, rm, rf⟩ := h.lo i (by omega) hi'
      rw [lget_getD r i (by rw [h.len]; exact hia), obind]
      obtain ⟨v, ev, vv, vm, -, vf⟩ := fe_mul_F chk _ u rv h.uv (by omega) (by have := h.um; omega)
      rw [ev, obind, lget_getD r last (by rw [h.len]; exact h.hl), obind,
        lset_get r last _ (by rw [h.len]; exact h.hl), obind, lget_get a last h.hl, obind]
      have hlast := ag_eq a last h.hl
      obtain ⟨u2, eu, uv2, um2, -, uf2⟩ := fe_mul_F chk u (a[last]'h.hl).z h.uv (hok last h.hl).z
        (by have := h.um; omega) (by have := (hok last h.hl).mz; omega)
      rw [eu, obind]
      have hil : i < last := by have := h.il; omega
      have hpl : pp a last = pp a i * zz a last := by
        obtain ⟨l', hl'⟩ : ∃ l', last = l' + 1 := ⟨last - 1, by omega⟩
        rw [hl', pp_succ, ite_eq_left (by rw [← hl']; exact h.lf),
          pp_skip a i l' (by omega) (fun t h1 h2 => h.gap t (by omega) (by omega))]
      have hpi : pp a i ≠ 0 := pp_ne a hz i hia
      have hzl : zz a last ≠ 0 := by
        rw [zz_eq a last h.hl]; exact hz last h.hl (by rw [← hlast]; exact h.lf)
      apply ih k i u2 _ (by omega)
      refine ⟨by simp [h.len], hia, hi', le_rfl, fun t h1 h2 => absurd h2 (by omega), uv2, by omega, ?_,
        fun j hj hjf => ?_, fun j hj1 hj2 hjf => ?_, fun j hj hjf => ?_⟩
      · rw [uf2, h.uf, hpl, ← zz_eq a last h.hl]; field_simp
      · rw [RX, getD_set_other _ _ _ _ (by omega)]; exact h.lo j (by omega) hjf
      · by_cases hjl : j = last
        · subst hjl
          refine ⟨?_, ?_, ?_⟩ <;> rw [getD_set_self _ _ _ (by rw [h.len]; exact h.hl)]
          · exact vv
          · show v.magnitude ≤ 1; omega
          · simp only; rw [vf, rf, h.uf, hpl]; field_simp
        · rw [RX, getD_set_other _ _ _ _ hjl]
          by_cases hjl2 : last < j
          · exact h.hi j hjl2 hj2 hjf
          · exact absurd hjf (h.gap j (by omega) (by omega))
      · by_cases hjl : j = last
        · subst hjl; exact absurd h.lf hjf
        · rw [InfOK, getD_set_other _ _ _ _ hjl]; exact h.inf j hj hjf
    · have hb : (a[i].infinity == 0) = false := by simp [hinf]
      simp only [hb, Bool.false_eq_true, ite_false]
      have hi' : (ag a i).infinity ≠ 0 := by rw [hagi]; exact hinf
      apply ih k last u r (by omega)
      refine ⟨h.len, h.hl, h.lf, by have := h.il; omega, fun t h1 h2 => ?_, h.uv, h.um, h.uf,
        fun j hj hjf => h.lo j (by omega) hjf, h.hi, h.inf⟩
      by_cases hti : t = i
      · subst hti; exact hi'
      · exact h.gap t (by omega) h2

theorem var_zinv_spec (chk : Bool) (b : F) (a : List Gej) (hok : ∀ t (h : t < a.length), GejOK a[t])
    (hon : ∀ t (h : t < a.length), JOn b a[t]) :
    ∀ k i (r : List Ge), i + k = a.length → r.length = a.length →
      (∀ j, j < a.length → i ≤ j → (ag a j).infinity = 0 → RX r j (zz a j)⁻¹) →
      (∀ j, j < a.length → i ≤ j → (ag a j).infinity ≠ 0 → InfOK r j) →
      (∀ j (h : j < a.length), j < i → GeOK (r.getD j default) ∧ GeOn b (r.getD j default) ∧
        (r.getD j default).infinity = a[j].infinity ∧ toPt b (r.getD j default) = toPtJ b a[j]) →
      ∃ r', var_zinv_loop chk a k i r = some r' ∧ AllOK b a r' := by
  intro k
  induction k with
  | zero =>
    intro i r hi hl _ _ hd
    exact ⟨r, rfl, hl, fun j hj => hd j hj (by omega)⟩
  | succ k ih =>
    intro i r hi hl hf hn hd
    have hia : i < a.length := by omega
    have hagi := ag_eq a i hia
    simp only [var_zinv_loop, hia, ite_true]
    rw [lget_get a i hia, obind]
    by_cases hinf : a[i].infinity = 0
    · have hb : (a[i].infinity == 0) = true := by simp [hinf]
      simp only [hb, ite_true]
      have hi' : (ag a i).infinity = 0 := by rw [hagi]; exact hinf
      obtain ⟨xv, xm, xf⟩ := hf i hia le_rfl hi'
      rw [lget_getD r i (by rw [hl]; exact hia), obind]
      obtain ⟨g, eg, hg, ginf, -, -, gpt⟩ := ge_set_gej_zinv_spec chk b a[i] _ (hok i hia) xv (by omega) hinf
      rw [eg, obind, lset_get r i g (by rw [hl]; exact hia), obind]
      apply ih (i + 1) _ (by omega) (by simp [hl])
      · intro j hj h1 hjf
        rw [RX, getD_set_other _ _ _ _ (by omega)]; exact hf j hj (by omega) hjf
      · intro j hj h1 hjf
        rw [InfOK, getD_set_other _ _ _ _ (by omega)]; exact hn j hj (by omega) hjf
      · intro j hj h1
        by_cases hji : j = i
        · subst hji
          rw [getD_set_self _ _ _ (by rw [hl]; exact hia)]
          obtain ⟨z0, -⟩ := hon j hia hinf
          have h1 : toF (r.getD j default).x * toF a[j].z = 1 := by rw [xf, zz_eq a j hia]; field_simp
          obtain ⟨gon, gpt'⟩ := gpt h1 (hon j hia)
          exact ⟨hg, gon, by rw [ginf, hinf], gpt'⟩
        · rw [getD_set_other _ _ _ _ hji]; exact hd j hj (by omega)
    · have hb : (a[i].infinity == 0) = false := by simp [hinf]
      simp only [hb, Bool.false_eq_true, ite_false]
      have hi' : (ag a i).infinity ≠ 0 := by rw [hagi]; exact hinf
      apply ih (i + 1) r (by omega) hl (fun j hj h1 hjf => hf j hj (by omega) hjf)
        (fun j hj h1 hjf => hn j hj (by omega) hjf)
      intro j hj h1
      by_cases hji : j = i
      · subst hji
        obtain ⟨hg, gi⟩ := hn j hj le_rfl hi'
        have ai1 : a[j].infinity = 1 := by rcases (hok j hj).inf with e | e; exact absurd e hinf; exact e
        refine ⟨hg, fun e => absurd e (by rw [gi]; decide), by rw [gi, ai1], ?_⟩
        rw [toPt_inf (by rw [gi]; decide), toPtJ_inf (by rw [ai1]; decide)]
      · exact hd j hj (by omega)

theorem ge_set_all_gej_var_spec (chk : Bool) (h0 : H0) (fuel : ℕ) (hfuel : 12 ≤ fuel) (b : F) (a : List Gej)
    (hok : ∀ t (h : t < a.length), GejOK a[t]) (hon : ∀ t (h : t < a.length), JOn b a[t]) :
    ∃ r, ge_set_all_gej_var chk fuel a = some r ∧ AllOK b a r := by
  have hz : ∀ t (h : t < a.length), a[t].infinity = 0 → toF a[t].z ≠ 0 := fun t h hi => (hon t h hi).1
  have hok' : ∀ g ∈ a, GejOK g := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact hok j hj
  suffices H : ∃ r, ge_set_all_gej_var_impl chk fuel a = some r ∧ AllOK b a r by
    obtain ⟨r, e, hr⟩ := H
    cases chk
    · rw [show ge_set_all_gej_var false fuel a = (ge_set_all_gej_var_impl false fuel a >>= fun r => pure r) from rfl, e]
      exact ⟨r, rfl, hr⟩
    · rw [show ge_set_all_gej_var true fuel a = (all_verify_var true a >>= fun _ => ge_set_all_gej_var_impl true fuel a >>=
          fun r => ge_all_verify true r >>= fun _ => pure r) from rfl,
        all_verify_var_ok true a hok', obind, e, obind, ge_all_verify_ok true r (allOK_mem b a r hr), obind]
      exact ⟨r, rfl, hr⟩
  unfold ge_set_all_gej_var_impl
  dsimp only
  obtain ⟨last, r, ep, hp⟩ := var_prod_spec chk a hok a.length 0 none (List.replicate a.length default) (by omega)
    ⟨by simp, fun _ t ht => absurd ht (by omega), fun l hl => by simp at hl, fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega)⟩
  rw [ep, obind]
  dsimp only
  cases hl : last with
  | none =>
    simp only
    refine ⟨r, rfl, hp.len, fun j hj => ?_⟩
    have hji := hp.lnone hl j hj
    obtain ⟨hg, gi⟩ := hp.inf j hj hji
    have hinfj : a[j].infinity ≠ 0 := by rw [← ag_eq a j hj]; exact hji
    have ai1 : a[j].infinity = 1 := by rcases (hok j hj).inf with e | e; exact absurd e hinfj; exact e
    refine ⟨hg, fun e => absurd e (by rw [gi]; decide), by rw [gi, ai1], ?_⟩
    rw [toPt_inf (by rw [gi]; decide), toPtJ_inf (by rw [ai1]; decide)]
  | some l =>
    simp only
    obtain ⟨hla, hlf, hlb⟩ := hp.lsome l hl
    obtain ⟨rv, rm, rf⟩ := hp.fin l hla hlf
    rw [lget_getD r l (by rw [hp.len]; exact hla), obind]
    obtain ⟨u, eu, uv, um, uf⟩ := inv_var_exists chk fuel hfuel _ rv h0
    have hpl : pp a l ≠ 0 := pp_ne a hz l hla
    have uf' := uf (by rw [rf]; exact hpl)
    rw [eu, obind]
    obtain ⟨l', u', r', eb, hb⟩ := var_back_spec chk a hok hz l l l u r le_rfl
      ⟨hp.len, hla, hlf, le_rfl, fun t h1 h2 => absurd h2 (by omega), uv, um, by rw [uf', rf],
        fun j hj hjf => hp.fin j (by omega) hjf, fun j hj1 hj2 hjf => absurd hjf (hlb j hj1 hj2),
        fun j hj hjf => hp.inf j hj hjf⟩
    rw [eb, obind]
    dsimp only
    have hl'a := hb.hl
    have hagl := ag_eq a l' hl'a
    rw [lget_get a l' hl'a, obind, vbind _ (by rw [← hagl]; simp [hb.lf]), lget_getD r' l' (by rw [hb.len]; exact hl'a),
      obind, lset_get r' l' _ (by rw [hb.len]; exact hl'a), obind]
    have hpz : pp a l' = zz a l' := by
      cases l' with
      | zero => rw [pp_zero, ite_eq_left hb.lf]
      | succ m =>
        rw [pp_succ, ite_eq_left hb.lf, pp_none a m (fun t ht => hb.gap t (by omega) (by omega)), one_mul]
    apply var_zinv_spec chk b a hok hon a.length 0 _ (by omega) (by simp [hb.len])
    · intro j hj _ hjf
      by_cases hjl : j = l'
      · subst hjl
        refine ⟨?_, ?_, ?_⟩ <;> rw [getD_set_self _ _ _ (by rw [hb.len]; exact hl'a)]
        · exact hb.uv
        · exact hb.um
        · simp only; rw [hb.uf, hpz]
      · rw [RX, getD_set_other _ _ _ _ hjl]
        by_cases hjl2 : l' < j
        · exact hb.hi j hjl2 hj hjf
        · exact absurd hjf (hb.gap j (by omega) (by omega))
    · intro j hj _ hjf
      by_cases hjl : j = l'
      · subst hjl; exact absurd hb.lf hjf
      · rw [InfOK, getD_set_other _ _ _ _ hjl]; exact hb.inf j hj hjf
    · intro j _ hj; exact absurd hj (by omega)

end MagGen
