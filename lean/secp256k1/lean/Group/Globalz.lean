import Group.Affine

namespace Group

open Field Spec Modinv

def zpAux (zr : List Fe) : ℕ → ℕ → F
  | 0, _ => 1
  | k + 1, i => toF (zr.getD (i + 1) default) * zpAux zr k (i + 1)

def zp (zr : List Fe) (len i : ℕ) : F := zpAux zr (len - 1 - i) i

theorem zp_last (zr : List Fe) (len : ℕ) : zp zr len (len - 1) = 1 := by
  simp [zp, zpAux]

theorem zp_step (zr : List Fe) (len i : ℕ) (h : i + 1 < len) :
    zp zr len i = toF (zr.getD (i + 1) default) * zp zr len (i + 1) := by
  unfold zp
  rw [show len - 1 - i = (len - 1 - (i + 1)) + 1 by omega]
  rfl

theorem forIn_ok {α : Type} (l : List α) (f : α → Option Unit) (h : ∀ x ∈ l, f x = some ()) :
    (forIn l PUnit.unit fun x _ => do
      f x
      pure (ForInStep.yield PUnit.unit) : Option PUnit) = some PUnit.unit := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    rw [List.forIn_cons, h x (by simp), obind]
    simp only [pure_bind]
    exact ih (fun y hy => h y (by simp [hy]))

structure LoopInv (b : F) (len : ℕ) (a0 : List Ge) (zr : List Fe) (i : ℕ) (a : List Ge) : Prop where
  hl : a.length = len
  low : ∀ j, j < i → a.getD j default = a0.getD j default
  ok : ∀ j, i ≤ j → j < len → GeOK (a.getD j default)
  fx : ∀ j, i ≤ j → j < len → toF (a.getD j default).x = toF (a0.getD j default).x * zp zr len j ^ 2
  fy : ∀ j, i ≤ j → j < len → toF (a.getD j default).y = toF (a0.getD j default).y * zp zr len j ^ 3
  inf : ∀ j, i ≤ j → j + 1 < len → (a.getD j default).infinity = 0
  last : (a.getD (len - 1) default).infinity = (a0.getD (len - 1) default).infinity

theorem getD_set_ne {l : List Ge} {i j : ℕ} {g : Ge} (h : j ≠ i) : (l.set i g).getD j default = l.getD j default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]

theorem getD_set_eq {l : List Ge} {i : ℕ} {g : Ge} (h : i < l.length) : (l.set i g).getD i default = g := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self h]

theorem loop_spec (chk : Bool) (b : F) (len : ℕ) (a0 : List Ge) (zr : List Fe)
    (hok : ∀ j, j < len → GeOK (a0.getD j default)) (hinf : ∀ j, j + 1 < len → (a0.getD j default).infinity = 0)
    (hzr : ∀ j, j < len → Valid (zr.getD j default) ∧ (zr.getD j default).magnitude ≤ 8) :
    ∀ i fuel (zs : Fe) (a : List Ge), i < len → i ≤ fuel → LoopInv b len a0 zr i a → Valid zs →
      zs.magnitude ≤ 8 → toF zs = (if i + 1 = len then toF (zr.getD i default) else zp zr len i) →
      ∃ out, globalz_loop chk len zr fuel i zs a = some out ∧ LoopInv b len a0 zr 0 out := by
  intro i
  induction i with
  | zero =>
    intro fuel zs a _ _ hI _ _ _
    cases fuel with
    | zero => exact ⟨a, rfl, hI⟩
    | succ f =>
      refine ⟨a, ?_, hI⟩
      simp [globalz_loop]
  | succ i ih =>
    intro fuel zs a hi hf hI vz mz fz
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [globalz_loop, show i + 1 > 0 by omega, ite_true]
    obtain ⟨vzi, mzi⟩ := hzr (i + 1) hi
    have zs0 := vz.mag.1
    have zi0 := vzi.mag.1
    have hzs : ∃ zs', (if (i + 1 != len - 1) = true then fe_mul chk zs (zr.getD (i + 1) default) else pure zs) =
        some zs' ∧ Valid zs' ∧ zs'.magnitude ≤ 8 ∧ toF zs' = zp zr len i := by
      by_cases hl : i + 1 = len - 1
      · rw [ite_eq_right (by simp [hl])]
        refine ⟨zs, rfl, vz, mz, ?_⟩
        rw [fz, ite_eq_left (by omega), zp_step zr len i (by omega), show i + 1 = len - 1 by omega, zp_last, mul_one]
      · rw [ite_eq_left (by simp [hl])]
        obtain ⟨z2, e2, v2, m2, -, f2⟩ := fe_mul_F chk zs _ vz vzi (by omega) (by omega)
        refine ⟨z2, e2, v2, by omega, ?_⟩
        rw [f2, fz, ite_eq_right (by omega), zp_step zr len i (by omega), mul_comm]
    obtain ⟨zs', ezs, vzs, mzs, fzs⟩ := hzs
    rw [ite_bind_eq, ezs, obind]
    simp only [show i + 1 - 1 = i by omega]
    have hgi : a.getD i default = a0.getD i default := hI.low i (by omega)
    obtain ⟨g, eg, hg, gi, gx, gy, -⟩ := ge_set_ge_zinv_spec chk b (a.getD i default) zs' (by rw [hgi]; exact hok i (by omega))
      vzs mzs (by rw [hgi]; exact hinf i (by omega))
    rw [eg, obind]
    have hlen : i < a.length := by rw [hI.hl]; omega
    apply ih f zs' (a.set i g) (by omega) (by omega) _ vzs mzs (by rw [fzs, ite_eq_right (by omega)])
    refine ⟨by rw [List.length_set, hI.hl], fun j hj => ?_, fun j hj hj2 => ?_, fun j hj hj2 => ?_,
      fun j hj hj2 => ?_, fun j hj hj2 => ?_, ?_⟩
    · rw [getD_set_ne (by omega)]; exact hI.low j (by omega)
    · by_cases e : j = i
      · subst e; rw [getD_set_eq hlen]; exact hg
      · rw [getD_set_ne e]; exact hI.ok j (by omega) hj2
    · by_cases e : j = i
      · subst e; rw [getD_set_eq hlen, gx, fzs, hgi]
      · rw [getD_set_ne e]; exact hI.fx j (by omega) hj2
    · by_cases e : j = i
      · subst e; rw [getD_set_eq hlen, gy, fzs, hgi]
      · rw [getD_set_ne e]; exact hI.fy j (by omega) hj2
    · by_cases e : j = i
      · subst e; rw [getD_set_eq hlen, gi]
      · rw [getD_set_ne e]; exact hI.inf j (by omega) hj2
    · rw [getD_set_ne (by omega)]; exact hI.last

theorem ge_table_set_globalz_spec (chk : Bool) (b : F) (a0 : List Ge) (zr : List Fe) (hlen : 0 < a0.length)
    (hzlen : a0.length ≤ zr.length) (hok : ∀ g ∈ a0, GeOK g)
    (hinf : ∀ j, j + 1 < a0.length → (a0.getD j default).infinity = 0)
    (hzr : ∀ j, j < a0.length → Valid (zr.getD j default) ∧ (zr.getD j default).magnitude ≤ 8) :
    ∃ out, ge_table_set_globalz chk a0 zr = some out ∧ out.length = a0.length ∧
      ∀ j, j < a0.length → GeOK (out.getD j default) ∧
        toF (out.getD j default).x = toF (a0.getD j default).x * zp zr a0.length j ^ 2 ∧
        toF (out.getD j default).y = toF (a0.getD j default).y * zp zr a0.length j ^ 3 ∧
        (out.getD j default).infinity = (a0.getD j default).infinity := by
  have memget : ∀ {α : Type} [Inhabited α] (l : List α) (g : α), g ∈ l → ∃ j, j < l.length ∧ l.getD j default = g := by
    intro α _ l g hg
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hg
    exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, e]⟩
  have hok' : ∀ j, j < a0.length → GeOK (a0.getD j default) := by
    intro j hj
    apply hok
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [ge_table_set_globalz]
  rw [forIn_ok a0 (ge_verify chk) (fun g hg => ge_verify_ok chk g (hok g hg)), obind]
  rw [forIn_ok (zr.take a0.length) (fe_verify chk) (fun z hz => by
    obtain ⟨j, hj, e⟩ := memget _ z hz
    rw [List.length_take] at hj
    have : (zr.take a0.length).getD j default = zr.getD j default := by
      simp [List.getD_eq_getElem?_getD, show j < a0.length by omega]
    rw [← e, this]
    exact fe_verify_ok chk _ (hzr j (by omega)).1), obind]
  rw [ite_eq_left hlen]
  set g := a0.getD (a0.length - 1) default with hgdef
  have hg : GeOK g := hok' _ (by omega)
  obtain ⟨y1, ey, vy, my, -, fy⟩ := fe_normalize_weak_F chk g.y hg.y
  rw [ey, obind]
  have hl1 : a0.length - 1 < a0.length := by omega
  have hI : LoopInv b a0.length a0 zr (a0.length - 1) (a0.set (a0.length - 1) { g with y := y1 }) := by
    refine ⟨by rw [List.length_set], fun j hj => by rw [getD_set_ne (by omega)], fun j hj hj2 => ?_,
      fun j hj hj2 => ?_, fun j hj hj2 => ?_, fun j hj hj2 => by omega, ?_⟩
    · rw [show j = a0.length - 1 by omega, getD_set_eq hl1]
      exact geOK_mk hg.x vy hg.mx (by omega) hg.inf
    · rw [show j = a0.length - 1 by omega, getD_set_eq hl1, zp_last, one_pow, mul_one]
    · rw [show j = a0.length - 1 by omega, getD_set_eq hl1, zp_last, one_pow, mul_one]
      exact fy
    · rw [getD_set_eq hl1]
  obtain ⟨vz, mz⟩ := hzr (a0.length - 1) hl1
  obtain ⟨out, eo, hO⟩ := loop_spec chk b a0.length a0 zr hok' hinf hzr (a0.length - 1) a0.length _ _ hl1
    (by omega) hI vz mz (by rw [ite_eq_left (by omega)])
  rw [eo, obind]
  have hout : ∀ j, j < out.length → GeOK (out.getD j default) := by
    intro j hj
    exact hO.ok j (Nat.zero_le _) (by rw [← hO.hl]; exact hj)
  rw [forIn_ok out (ge_verify chk) (fun g hg => by
    obtain ⟨j, hj, e⟩ := memget _ g hg
    rw [← e]
    exact ge_verify_ok chk _ (hout j hj)), obind]
  refine ⟨out, rfl, hO.hl, fun j hj => ⟨hO.ok j (Nat.zero_le _) hj, hO.fx j (Nat.zero_le _) hj,
    hO.fy j (Nat.zero_le _) hj, ?_⟩⟩
  by_cases hj1 : j + 1 < a0.length
  · rw [hO.inf j (Nat.zero_le _) hj1, hinf j hj1]
  · rw [show j = a0.length - 1 by omega]
    exact hO.last

end Group
