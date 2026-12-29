import MagConst.JacTop

namespace MagConst

open Divsteps Modinv

theorem ob_some {α β : Type} {x : Option α} {f : α → Option β} {b : β} (h : (x >>= f) = some b) :
    ∃ a, x = some a ∧ f a = some b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

theorem update_fg_frame1 (chk : Bool) (f g : S62) (t : Trans) (f' g' : S62)
    (h : update_fg_62_var chk 1 f g t = some (f', g')) : f'.v1 = f.v1 ∧ g'.v1 = g.v1 := by
  unfold update_fg_62_var at h
  simp only at h
  obtain ⟨_, -, h⟩ := ob_some h
  rw [getv0, obind_some, getv0, obind_some] at h
  obtain ⟨cf, -, h⟩ := ob_some h
  obtain ⟨cf2, -, h⟩ := ob_some h
  obtain ⟨cg, -, h⟩ := ob_some h
  obtain ⟨cg2, -, h⟩ := ob_some h
  obtain ⟨_, -, h⟩ := ob_some h
  obtain ⟨cf3, -, h⟩ := ob_some h
  obtain ⟨_, -, h⟩ := ob_some h
  obtain ⟨cg3, -, h⟩ := ob_some h
  rw [fg_loop_stop _ _ _ _ _ _ _ _ _ _ _ (by decide), obind_some] at h
  simp only [] at h
  obtain ⟨fl, -, h⟩ := ob_some h
  rw [setvl1, obind_some] at h
  obtain ⟨gl, -, h⟩ := ob_some h
  rw [setvl1, obind_some] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem jcond_spec (len : Int) (hl : 1 ≤ len ∧ len ≤ 5) (fn gn : Int64) :
    ((Int64.ofInt (len - 2) >>> 63 ||| fn ||| gn) == 0) = true ↔ (2 ≤ len ∧ fn = 0 ∧ gn = 0) := by
  rw [beq_iff_eq, Int64.or_eq_zero_iff, Int64.or_eq_zero_iff, sar63]
  have e : (Int64.ofInt (len - 2)).toInt = len - 2 := toInt_ofInt_of (by omega)
  have hlt : (Int64.ofInt (len - 2) < 0) ↔ len - 2 < 0 := by rw [Int64.lt_iff_toInt_lt, e, Int64.toInt_zero]
  have : (if Int64.ofInt (len - 2) < 0 then (-1 : Int64) else 0) = 0 ↔ 2 ≤ len := by
    by_cases h : len - 2 < 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hlt.mpr h))]; constructor
      · intro hh; exact absurd hh (by decide)
      · intro; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hh => h (hlt.mp hh)))]; constructor
      · intro; omega
      · intro; rfl
  rw [this, and_assoc]

theorem getv_top (len : Int) (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) : ∃ a, getv x (len - 1) = some a := by
  rcases len_cases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem valL_drop (len : Int) (hl : 2 ≤ len ∧ len ≤ 5) (x : S62) (a : Int64) (ha : getv x (len - 1) = some a)
    (h0 : a = 0) : valL (len - 1) x = valL len x := by
  subst h0
  rcases (by omega : len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5) with rfl | rfl | rfl | rfl
  · have hx : x.v1 = 0 := Option.some.inj ha
    simp [valL, hx]
  · have hx : x.v2 = 0 := Option.some.inj ha
    simp [valL, hx]
  · have hx : x.v3 = 0 := Option.some.inj ha
    simp [valL, hx]
  · have hx : x.v4 = 0 := Option.some.inj ha
    simp [valL, hx]

theorem norm_drop (len : Int) (hl : 2 ≤ len ∧ len ≤ 5) (x : S62) (hn : NormL len x) :
    LimbsC (len - 1) x ∧ NormL (len - 1) x ∧ 0 ≤ valL (len - 1) x ∧ valL (len - 1) x < BL (len - 1) := by
  rcases (by omega : len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5) with rfl | rfl | rfl | rfl <;> lsimp <;> omega

theorem done_one (len : Int) (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) :
    ∃ b, (if (x.v0 == 1) = true then (do let cond ← or_loop x len 1 0; pure (cond == 0)) else pure false : Option Bool)
      = some b ∧ (b = true → valL len x = 1) := by
  obtain ⟨c, hc, hc'⟩ := or_loop_spec hl x
  by_cases h1 : x.v0 = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [h1])), hc]
    refine ⟨_, rfl, fun hb => ?_⟩
    have hz := hc'.mp (by simpa using hb)
    obtain ⟨z1, z2, z3, z4⟩ := hz
    have e1 : x.v0.toInt = 1 := by rw [h1]; rfl
    rcases len_cases hl with rfl | rfl | rfl | rfl | rfl <;> simp only [valL] <;> simp_all
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h1]))]
    exact ⟨_, rfl, fun hb => by simp at hb⟩

theorem pjs_max (t : PS) (hfp : 0 < t.s.f) (hgp : 0 < t.s.g) :
    (pjs t).s.f ≤ max t.s.f t.s.g ∧ (pjs t).s.g ≤ max t.s.f t.s.g := by
  rcases t with ⟨⟨d, f, g, u, v, q, r⟩, j⟩
  simp only at hfp hgp ⊢
  unfold pjs pstep
  by_cases h : 0 < d ∧ g % 2 = 1
  · rw [ite_eq_left h, ite_eq_left h]; simp only; constructor <;> omega
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases h2 : g % 2 = 1
    · rw [ite_eq_left h2]; simp only; constructor <;> omega
    · rw [ite_eq_right h2]; simp only; constructor <;> omega

theorem pstate_max (eta F G : Int) (J : Bool) (hF : F % 2 = 1) (hFp : 0 < F) (hGp : 0 < G) :
    ∀ n, (pstate eta F G J n).s.f ≤ max F G ∧ (pstate eta F G J n).s.g ≤ max F G := by
  intro n
  induction n with
  | zero => simp only [pstate, iter, vinit]; omega
  | succ n ih =>
    have hI := pinv_all eta F G (max F G + 1) J hF hFp (by omega) hGp (by omega) n
    rw [pstate, iter]
    show (pjs (pstate eta F G J n)).s.f ≤ _ ∧ (pjs (pstate eta F G J n)).s.g ≤ _
    have := pjs_max _ hI.fpos hI.gpos
    omega

end MagConst
