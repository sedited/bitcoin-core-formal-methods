import Group.Globalz

namespace Ecmult

open Field Spec Modinv Group

theorem obind_eq_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : (x >>= f) = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

macro "obpeel " h:ident : tactic => `(tactic| obtain ⟨_, -, $h⟩ := obind_eq_some $h)

theorem fe_mul_mag {chk : Bool} {a b r : Fe} (h : fe_mul chk a b = some r) : r.magnitude = 1 := by
  simp only [fe_mul] at h
  iterate 6 obpeel h
  cases h
  rfl

theorem fe_sqr_mag {chk : Bool} {a r : Fe} (h : fe_sqr chk a = some r) : r.magnitude = 1 := by
  simp only [fe_sqr] at h
  iterate 4 obpeel h
  cases h
  rfl

theorem fe_negate_mag {chk : Bool} {a r : Fe} {m : Int} (h : fe_negate_unchecked chk a m = some r) :
    r.magnitude = m + 1 := by
  simp only [fe_negate_unchecked] at h
  iterate 5 obpeel h
  cases h
  rfl

theorem fe_normalize_weak_mag {chk : Bool} {a r : Fe} (h : fe_normalize_weak chk a = some r) :
    r.magnitude = 1 := by
  simp only [fe_normalize_weak] at h
  iterate 3 obpeel h
  cases h
  rfl

theorem bk_eq {chk : Bool} {x m : Int} (h : bk chk x = some m) : m = x := by
  unfold bk Field.i32 at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h; rfl

theorem fe_add_mag {chk : Bool} {a b r : Fe} (h : fe_add chk a b = some r) :
    r.magnitude = a.magnitude + b.magnitude := by
  simp only [fe_add] at h
  iterate 3 obpeel h
  obtain ⟨m, hm, h⟩ := obind_eq_some h
  obpeel h
  cases h
  exact bk_eq hm

theorem fe_set_int_mag {chk : Bool} {v : Int} {r : Fe} (h : fe_set_int chk v = some r) : r.magnitude ≤ 1 := by
  simp only [fe_set_int] at h
  iterate 2 obpeel h
  cases h
  show (if v != 0 then (1 : Int) else 0) ≤ 1
  split <;> decide

theorem gej_set_infinity_ymag {chk : Bool} {r : Gej} (h : gej_set_infinity chk = some r) : r.y.magnitude ≤ 1 := by
  simp only [gej_set_infinity] at h
  obpeel h
  obtain ⟨y, hy, h⟩ := obind_eq_some h
  iterate 2 obpeel h
  cases h
  exact fe_set_int_mag hy

theorem gej_double_impl_ymag {chk : Bool} {a r : Gej} (h : gej_double_impl chk a = some r) : r.y.magnitude = 3 := by
  simp only [gej_double_impl] at h
  iterate 14 obpeel h
  obtain ⟨y, hy, h⟩ := obind_eq_some h
  cases h
  rw [fe_negate_mag hy]
  rfl

theorem gej_double_ymag {chk : Bool} {a r : Gej} (h : gej_double chk a = some r) : r.y.magnitude = 3 := by
  simp only [gej_double] at h
  obpeel h
  obtain ⟨y, hy, h⟩ := obind_eq_some h
  obpeel h
  cases h
  exact gej_double_impl_ymag hy

theorem gej_double_var_ymag {chk : Bool} {a r : Gej} {rzr rz : Option Fe} (hi : a.infinity = 0)
    (h : gej_double_var chk a rzr = some (r, rz)) :
    r.y.magnitude = 3 ∧ ∀ z, rz = some z → z.magnitude ≤ 8 := by
  unfold gej_double_var at h
  obpeel h
  rw [bne_inf _ hi, ite_eq_right Bool.false_ne_true] at h
  cases rzr with
  | none =>
    dsimp only at h
    obtain ⟨_, hz, h⟩ := obind_eq_some h
    cases hz
    obtain ⟨r2, hr2, h⟩ := obind_eq_some h
    obtain ⟨w, hw, h⟩ := obind_eq_some h
    cases hw
    dsimp only at h
    iterate 2 obpeel h
    cases h
    exact ⟨gej_double_ymag hr2, fun z hz => by cases hz⟩
  | some z0 =>
    dsimp only at h
    obtain ⟨y, hy, h⟩ := obind_eq_some h
    obtain ⟨_, hz, h⟩ := obind_eq_some h
    cases hz
    obtain ⟨r2, hr2, h⟩ := obind_eq_some h
    obtain ⟨w, hw, h⟩ := obind_eq_some h
    cases hw
    dsimp only at h
    iterate 2 obpeel h
    cases h
    refine ⟨gej_double_ymag hr2, fun z hz => ?_⟩
    cases hz
    rw [fe_normalize_weak_mag hy]
    decide

theorem ge_set_ge_zinv_ymag {chk : Bool} {a r : Ge} {zi : Fe} (h : ge_set_ge_zinv chk a zi = some r) :
    r.y.magnitude = 1 := by
  simp only [ge_set_ge_zinv] at h
  iterate 6 obpeel h
  obtain ⟨y, hy, h⟩ := obind_eq_some h
  obpeel h
  cases h
  exact fe_mul_mag hy

theorem rzr_set_int_mag {chk : Bool} {rzr rz : Option Fe} {v : Int} (h : rzr_set_int chk rzr v = some rz) :
    ∀ z, rz = some z → z.magnitude ≤ 8 := by
  intro z hz
  subst hz
  cases rzr with
  | none => cases h
  | some z0 =>
    simp only [rzr_set_int] at h
    obtain ⟨y, hy, h⟩ := obind_eq_some h
    cases h
    exact le_trans (fe_set_int_mag hy) (by decide)

theorem gej_add_ge_var_impl_mag {chk : Bool} {a : Gej} {q : Ge} {rzr rz : Option Fe} {r : Gej}
    (hai : a.infinity = 0) (hqi : q.infinity = 0)
    (h : gej_add_ge_var_impl chk a q rzr = some (r, rz)) :
    r.y.magnitude ≤ 3 ∧ ∀ z, rz = some z → z.magnitude ≤ 8 := by
  unfold gej_add_ge_var_impl at h
  rw [bne_inf _ hai, ite_eq_right Bool.false_ne_true, bne_inf _ hqi, ite_eq_right Bool.false_ne_true] at h
  obpeel h
  obtain ⟨u2, eu2, h⟩ := obind_eq_some h
  iterate 2 obpeel h
  obtain ⟨hh, ehh1, h⟩ := obind_eq_some h
  obtain ⟨hh2, ehh, h⟩ := obind_eq_some h
  iterate 2 obpeel h
  obtain ⟨hz, -, h⟩ := obind_eq_some h
  split at h
  · obtain ⟨iz, -, h⟩ := obind_eq_some h
    split at h
    · have k := gej_double_var_ymag hai h
      exact ⟨k.1.le, k.2⟩
    · obtain ⟨rz1, hrz1, h⟩ := obind_eq_some h
      obtain ⟨r1, hr1, h⟩ := obind_eq_some h
      cases h
      exact ⟨le_trans (gej_set_infinity_ymag hr1) (by decide), rzr_set_int_mag hrz1⟩
  · iterate 10 obpeel h
    obtain ⟨y1, ey1, h⟩ := obind_eq_some h
    obtain ⟨k4, ek4, h⟩ := obind_eq_some h
    obtain ⟨y, hy, h⟩ := obind_eq_some h
    cases h
    refine ⟨by rw [fe_add_mag hy, fe_mul_mag ey1, fe_mul_mag ek4]; decide, fun z hz => ?_⟩
    cases rzr with
    | none => cases hz
    | some z0 =>
      cases hz
      rw [fe_add_mag ehh, fe_negate_mag ehh1, fe_mul_mag eu2]
      decide

theorem gej_add_ge_var_mag {chk : Bool} {a : Gej} {q : Ge} {rzr rz : Option Fe} {r : Gej}
    (hai : a.infinity = 0) (hqi : q.infinity = 0) (h : gej_add_ge_var chk a q rzr = some (r, rz)) :
    r.y.magnitude ≤ 3 ∧ ∀ z, rz = some z → z.magnitude ≤ 8 := by
  unfold gej_add_ge_var at h
  iterate 2 obpeel h
  obtain ⟨⟨r1, rz1⟩, h1, h⟩ := obind_eq_some h
  dsimp only at h
  iterate 2 obpeel h
  cases h
  exact gej_add_ge_var_impl_mag hai hqi h1

theorem globalz_loop_mag {chk : Bool} {len : ℕ} {zr : List Fe} : ∀ fuel i (zs : Fe) (a out : List Ge),
    globalz_loop chk len zr fuel i zs a = some out → i ≤ fuel →
    (∀ j, i ≤ j → j < a.length → (a.getD j default).y.magnitude ≤ 1) →
    out.length = a.length ∧ ∀ j, j < out.length → (out.getD j default).y.magnitude ≤ 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro i zs a out h hi ha
    cases h
    exact ⟨rfl, fun j hj => ha j (by omega) hj⟩
  | succ f ih =>
    intro i zs a out h hi ha
    unfold globalz_loop at h
    split at h
    · have key : ∀ zs' g, ge_set_ge_zinv chk (a.getD (i - 1) default) zs' = some g →
          globalz_loop chk len zr f (i - 1) zs' (a.set (i - 1) g) = some out →
          out.length = a.length ∧ ∀ j, j < out.length → (out.getD j default).y.magnitude ≤ 1 := by
        intro zs' g hg h
        have hgm := ge_set_ge_zinv_ymag hg
        obtain ⟨l1, l2⟩ := ih (i - 1) zs' (a.set (i - 1) g) out h (by omega) (by
          intro j hj1 hj2
          rw [List.length_set] at hj2
          by_cases e : j = i - 1
          · subst e; rw [getD_set_eq hj2, hgm]
          · rw [getD_set_ne e]; exact ha j (by omega) hj2)
        exact ⟨by rw [l1, List.length_set], l2⟩
      dsimp only at h
      split at h
      · obtain ⟨zs', -, h⟩ := obind_eq_some h
        obtain ⟨g, hg, h⟩ := obind_eq_some h
        exact key zs' g hg h
      · obtain ⟨zs', -, h⟩ := obind_eq_some h
        obtain ⟨g, hg, h⟩ := obind_eq_some h
        exact key zs' g hg h
    · cases h
      exact ⟨rfl, fun j hj => ha j (by omega) hj⟩

theorem globalz_mag {chk : Bool} {a out : List Ge} {zr : List Fe} (h : ge_table_set_globalz chk a zr = some out) :
    ∀ j, j < out.length → (out.getD j default).y.magnitude ≤ 1 := by
  unfold ge_table_set_globalz at h
  iterate 2 obpeel h
  dsimp only at h
  split at h
  · obtain ⟨y, hy, h⟩ := obind_eq_some h
    obtain ⟨a1, h1, h⟩ := obind_eq_some h
    obpeel h
    cases h
    have hym := fe_normalize_weak_mag hy
    refine (globalz_loop_mag _ _ _ _ _ h1 (by omega) ?_).2
    intro j hj1 hj2
    rw [List.length_set] at hj2
    have e : j = a.length - 1 := by omega
    subst e
    rw [getD_set_eq hj2]
    show y.magnitude ≤ 1
    rw [hym]
  · obtain ⟨a1, h1, h⟩ := obind_eq_some h
    obpeel h
    cases h
    cases h1
    intro j hj
    omega

end Ecmult
