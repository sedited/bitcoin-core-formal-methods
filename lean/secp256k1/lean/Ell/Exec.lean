import Ell.Facts
import Spec.ExecStd

namespace Spec

def dv (a b : ℕ) : ℕ := mm a (invMod p b)

theorem dv_cast (a b : ℕ) : ((dv a b : ℕ) : F) = a / b := by
  rw [dv, mm_cast, invMod_eq p b (by decide) (by decide +kernel), div_eq_mul_inv]

theorem dv_lt (a b : ℕ) : dv a b < p := mm_lt _ _

def sqrtE (a : ℕ) : Option ℕ :=
  let r := Prime.powMod a ((p + 1) / 4) p
  if mm r r = a then some r else none

theorem sqrtE_cast (a : ℕ) (ha : a < p) : (sqrtE a).map (fun r : ℕ => (r : F)) = sqrtB (a : F) := by
  unfold sqrtE sqrtB
  have hr : ((Prime.powMod a ((p + 1) / 4) p : ℕ) : F) = (a : F) ^ ((p + 1) / 4) := (natCast_pow_eq _ _ e_lt).symm
  have hiff : mm (Prime.powMod a ((p + 1) / 4) p) (Prime.powMod a ((p + 1) / 4) p) = a ↔
      ((a : F) ^ ((p + 1) / 4)) ^ 2 = a := by
    rw [← cast_inj (mm_lt _ _) ha, mm_cast, hr, pow_two]
  by_cases h : mm (Prime.powMod a ((p + 1) / 4) p) (Prime.powMod a ((p + 1) / 4) p) = a
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h), Option.map_some, hr]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (hiff.mpr e))]
    rfl

theorem sqrtE_lt (a r : ℕ) (h : sqrtE a = some r) : r < p := by
  unfold sqrtE at h
  have hl := powMod_lt a ((p + 1) / 4)
  generalize Prime.powMod a ((p + 1) / 4) p = q at h hl
  by_cases hq : mm q q = a
  · rw [ite_eq_left hq] at h; cases h; exact hl
  · rw [ite_eq_right hq] at h; cases h

def validXE (x : ℕ) : Bool := (sqrtE (ad (mm (mm x x) x) 7)).isSome

theorem validXE_eq (x : ℕ) : validXE x = validX (x : F) := by
  unfold validXE validX
  have e := sqrtE_cast (ad (mm (mm x x) x) 7) (ad_lt _ _)
  rw [ad_cast, mm_cast, mm_cast, show (x : F) * x * x = (x : F) ^ 3 by ring] at e
  push_cast at e
  rw [← e, Option.isSome_map]

def m3E : ℕ := Prime.powMod (p - 3) ((p + 1) / 4) p

theorem m3E_cast : ((m3E : ℕ) : F) = m3sqrt := by
  unfold m3E m3sqrt
  rw [← natCast_pow_eq _ _ e_lt]
  congr 1

def xswiftecOE (u t : ℕ) : Option ℕ :=
  let u := if u = 0 then 1 else u
  let t := if t = 0 then 1 else t
  let t := if ad (ad (mm (mm u u) u) (mm t t)) 7 = 0 then mm 2 t else t
  let X := dv (sb (ad (mm (mm u u) u) 7) (mm t t)) (mm 2 t)
  let Y := dv (ad X t) (mm m3E u)
  let x1 := ad u (mm 4 (mm Y Y))
  let x2 := dv (sb (dv (sb 0 X) Y) u) 2
  let x3 := dv (sb (dv X Y) u) 2
  if validXE x1 then some x1 else if validXE x2 then some x2 else if validXE x3 then some x3 else none

theorem ite_cast_zero (a : ℕ) (ha : a < p) :
    ((if a = 0 then 1 else a : ℕ) : F) = if (a : F) = 0 then 1 else (a : F) := by
  by_cases h : a = 0
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun e => h ((cast_eq_zero ha).mp e))]

theorem ite_lt (a : ℕ) (ha : a < p) : (if a = 0 then 1 else a) < p := by
  split
  · decide
  · exact ha

theorem xswiftecOE_cast (u t : ℕ) (hu : u < p) (ht : t < p) :
    (xswiftecOE u t).map (fun r : ℕ => (r : F)) = xswiftecO (u : F) (t : F) := by
  unfold xswiftecOE xswiftecO
  simp only []
  rw [← ite_cast_zero u hu, ← ite_cast_zero t ht]
  generalize hu1 : (if u = 0 then 1 else u) = u1
  generalize ht1 : (if t = 0 then 1 else t) = t1
  have hu1l : u1 < p := hu1 ▸ ite_lt u hu
  have ht1l : t1 < p := ht1 ▸ ite_lt t ht
  have hc : ad (ad (mm (mm u1 u1) u1) (mm t1 t1)) 7 = 0 ↔ (u1 : F) ^ 3 + (t1 : F) ^ 2 + 7 = 0 := by
    rw [← cast_eq_zero (ad_lt _ _), ad_cast, ad_cast, mm_cast, mm_cast, mm_cast]
    push_cast
    constructor <;> intro h <;> linear_combination h
  have ht2 : ((if ad (ad (mm (mm u1 u1) u1) (mm t1 t1)) 7 = 0 then mm 2 t1 else t1 : ℕ) : F) =
      if (u1 : F) ^ 3 + (t1 : F) ^ 2 + 7 = 0 then 2 * (t1 : F) else (t1 : F) := by
    by_cases h : ad (ad (mm (mm u1 u1) u1) (mm t1 t1)) 7 = 0
    · rw [ite_eq_left h, ite_eq_left (hc.mp h), mm_cast]; push_cast; ring
    · rw [ite_eq_right h, ite_eq_right (fun e => h (hc.mpr e))]
  rw [← ht2]
  generalize (if ad (ad (mm (mm u1 u1) u1) (mm t1 t1)) 7 = 0 then mm 2 t1 else t1) = t2
  have eX : ((dv (sb (ad (mm (mm u1 u1) u1) 7) (mm t2 t2)) (mm 2 t2) : ℕ) : F) =
      ((u1 : F) ^ 3 + 7 - (t2 : F) ^ 2) / (2 * (t2 : F)) := by
    simp only [dv_cast, sb_cast, ad_cast, mm_cast]; push_cast; ring
  generalize hX : dv (sb (ad (mm (mm u1 u1) u1) 7) (mm t2 t2)) (mm 2 t2) = X at eX
  have eY : ((dv (ad X t2) (mm m3E u1) : ℕ) : F) = ((X : F) + t2) / (m3sqrt * u1) := by
    rw [dv_cast, ad_cast, mm_cast, m3E_cast]
  rw [← eX, ← eY]
  generalize dv (ad X t2) (mm m3E u1) = Y
  have e1 : ((ad u1 (mm 4 (mm Y Y)) : ℕ) : F) = (u1 : F) + 4 * (Y : F) ^ 2 := by
    rw [ad_cast, mm_cast, mm_cast]; push_cast; ring
  have e2 : ((dv (sb (dv (sb 0 X) Y) u1) 2 : ℕ) : F) = (-(X : F) / Y - u1) / 2 := by
    rw [dv_cast, sb_cast, dv_cast, sb_cast]; push_cast; ring
  have e3 : ((dv (sb (dv X Y) u1) 2 : ℕ) : F) = ((X : F) / Y - u1) / 2 := by
    rw [dv_cast, sb_cast, dv_cast]; push_cast; ring
  rw [← e1, ← e2, ← e3, ← validXE_eq, ← validXE_eq, ← validXE_eq]
  by_cases h1 : validXE (ad u1 (mm 4 (mm Y Y))) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : validXE (dv (sb (dv (sb 0 X) Y) u1) 2) = true
  · rw [ite_eq_left h2, ite_eq_left h2]; rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : validXE (dv (sb (dv X Y) u1) 2) = true
  · rw [ite_eq_left h3, ite_eq_left h3]; rfl
  rw [ite_eq_right h3, ite_eq_right h3]
  rfl

theorem xswiftecOE_lt (u t r : ℕ) (h : xswiftecOE u t = some r) : r < p := by
  unfold xswiftecOE at h
  simp only [] at h
  generalize dv (sb (ad (mm (mm _ _) _) 7) (mm _ _)) (mm 2 _) = X at h
  generalize dv (ad X _) (mm m3E _) = Y at h
  by_cases h1 : validXE (ad (if u = 0 then 1 else u) (mm 4 (mm Y Y))) = true
  · rw [ite_eq_left h1] at h; cases h; exact ad_lt _ _
  rw [ite_eq_right h1] at h
  by_cases h2 : validXE (dv (sb (dv (sb 0 X) Y) (if u = 0 then 1 else u)) 2) = true
  · rw [ite_eq_left h2] at h; cases h; exact dv_lt _ _
  rw [ite_eq_right h2] at h
  by_cases h3 : validXE (dv (sb (dv X Y) (if u = 0 then 1 else u)) 2) = true
  · rw [ite_eq_left h3] at h; cases h; exact dv_lt _ _
  rw [ite_eq_right h3] at h
  cases h

def xswiftecInvE (x u : ℕ) (c : ℕ) : Option ℕ :=
  let vs : Option (ℕ × ℕ) :=
    if c &&& 2 = 0 then
      if validXE (sb (sb 0 x) u) then none
      else some (x, dv (sb 0 (ad (mm (mm u u) u) 7)) (ad (ad (mm u u) (mm u x)) (mm x x)))
    else
      let s := sb x u
      if s = 0 then none
      else (sqrtE (mm (sb 0 s) (ad (mm 4 (ad (mm (mm u u) u) 7)) (mm (mm 3 s) (mm u u))))).bind fun r =>
        if c &&& 1 ≠ 0 ∧ r = 0 then none else some (dv (ad (sb 0 u) (dv r s)) 2, s)
  vs.bind fun (v, s) => (sqrtE s).bind fun w =>
    if c &&& 5 = 0 then some (mm (sb 0 w) (ad (dv (mm u (sb 1 m3E)) 2) v))
    else if c &&& 5 = 1 then some (mm w (ad (dv (mm u (ad 1 m3E)) 2) v))
    else if c &&& 5 = 4 then some (mm w (ad (dv (mm u (sb 1 m3E)) 2) v))
    else if c &&& 5 = 5 then some (mm (sb 0 w) (ad (dv (mm u (ad 1 m3E)) 2) v))
    else none

theorem bind_cast2 {α β γ δ : Type} (o : Option α) (f : α → Option β) (ca : α → γ) (cb : β → δ)
    (o' : Option γ) (g : γ → Option δ) (ho : o.map ca = o') (h : ∀ a, o = some a → (f a).map cb = g (ca a)) :
    (o.bind f).map cb = o'.bind g := by
  subst ho
  cases o with
  | none => rfl
  | some a => exact h a rfl

theorem vsE_cast (x u : ℕ) (c : ℕ) :
    (if c &&& 2 = 0 then
      if validXE (sb (sb 0 x) u) then none
      else some (x, dv (sb 0 (ad (mm (mm u u) u) 7)) (ad (ad (mm u u) (mm u x)) (mm x x)))
    else
      if sb x u = 0 then none
      else (sqrtE (mm (sb 0 (sb x u)) (ad (mm 4 (ad (mm (mm u u) u) 7)) (mm (mm 3 (sb x u)) (mm u u))))).bind fun r =>
        if c &&& 1 ≠ 0 ∧ r = 0 then none else some (dv (ad (sb 0 u) (dv r (sb x u))) 2, sb x u)).map
      (fun vs : ℕ × ℕ => ((vs.1 : F), (vs.2 : F))) =
    (if c &&& 2 = 0 then
      if validX (-(x : F) - u) then none
      else some ((x : F), -((u : F) ^ 3 + 7) / ((u : F) ^ 2 + u * x + (x : F) ^ 2))
    else
      if (x : F) - u = 0 then none
      else (sqrtB (-((x : F) - u) * (4 * ((u : F) ^ 3 + 7) + 3 * ((x : F) - u) * (u : F) ^ 2))).bind fun r =>
        if c &&& 1 ≠ 0 ∧ r = 0 then none else some ((-(u : F) + r / ((x : F) - u)) / 2, (x : F) - u)) := by
  by_cases hc : c &&& 2 = 0
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hv : validXE (sb (sb 0 x) u) = validX (-(x : F) - u) := by
      rw [validXE_eq, sb_cast, sb_cast]; push_cast; rw [zero_sub]
    rw [hv]
    by_cases h1 : validX (-(x : F) - u) = true
    · rw [ite_eq_left h1, ite_eq_left h1]; rfl
    · rw [ite_eq_right h1, ite_eq_right h1, Option.map_some]
      simp only [dv_cast, sb_cast, ad_cast, mm_cast]
      push_cast
      rw [Option.some.injEq, Prod.mk.injEq]
      exact ⟨rfl, by ring⟩
  · rw [ite_eq_right hc, ite_eq_right hc]
    have hs : sb x u = 0 ↔ (x : F) - u = 0 := by rw [← cast_eq_zero (sb_lt _ _), sb_cast]
    by_cases h0 : sb x u = 0
    · rw [ite_eq_left h0, ite_eq_left (hs.mp h0)]; rfl
    · rw [ite_eq_right h0, ite_eq_right (fun e => h0 (hs.mpr e))]
      refine bind_cast2 _ _ (fun r : ℕ => (r : F)) _ _ _ ?_ ?_
      · rw [sqrtE_cast _ (mm_lt _ _)]
        congr 1
        simp only [mm_cast, sb_cast, ad_cast]
        push_cast
        ring
      · intro r hr
        have hrl := sqrtE_lt _ r hr
        have hz : r = 0 ↔ (r : F) = 0 := (cast_eq_zero hrl).symm
        by_cases hc1 : c &&& 1 ≠ 0 ∧ r = 0
        · rw [ite_eq_left hc1, ite_eq_left ⟨hc1.1, hz.mp hc1.2⟩]; rfl
        · rw [ite_eq_right hc1, ite_eq_right (fun e => hc1 ⟨e.1, hz.mpr e.2⟩), Option.map_some]
          simp only [dv_cast, ad_cast, sb_cast]
          push_cast
          rw [Option.some.injEq, Prod.mk.injEq]
          exact ⟨by ring, rfl⟩

theorem selE_cast (u v w : ℕ) (c : ℕ) :
    (if c &&& 5 = 0 then some (mm (sb 0 w) (ad (dv (mm u (sb 1 m3E)) 2) v))
      else if c &&& 5 = 1 then some (mm w (ad (dv (mm u (ad 1 m3E)) 2) v))
      else if c &&& 5 = 4 then some (mm w (ad (dv (mm u (sb 1 m3E)) 2) v))
      else if c &&& 5 = 5 then some (mm (sb 0 w) (ad (dv (mm u (ad 1 m3E)) 2) v))
      else none).map (fun r : ℕ => (r : F)) =
    (if c &&& 5 = 0 then some (-(w : F) * ((u : F) * (1 - m3sqrt) / 2 + v))
      else if c &&& 5 = 1 then some ((w : F) * ((u : F) * (1 + m3sqrt) / 2 + v))
      else if c &&& 5 = 4 then some ((w : F) * ((u : F) * (1 - m3sqrt) / 2 + v))
      else if c &&& 5 = 5 then some (-(w : F) * ((u : F) * (1 + m3sqrt) / 2 + v))
      else none) := by
  have ec3 : ((dv (mm u (sb 1 m3E)) 2 : ℕ) : F) = (u : F) * (1 - m3sqrt) / 2 := by
    rw [dv_cast, mm_cast, sb_cast, m3E_cast]; push_cast; ring
  have ec4 : ((dv (mm u (ad 1 m3E)) 2 : ℕ) : F) = (u : F) * (1 + m3sqrt) / 2 := by
    rw [dv_cast, mm_cast, ad_cast, m3E_cast]; push_cast; ring
  by_cases h0 : c &&& 5 = 0
  · rw [ite_eq_left h0, ite_eq_left h0, Option.map_some, mm_cast, sb_cast, ad_cast, ec3]; push_cast; ring_nf
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : c &&& 5 = 1
  · rw [ite_eq_left h1, ite_eq_left h1, Option.map_some, mm_cast, ad_cast, ec4]
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h4 : c &&& 5 = 4
  · rw [ite_eq_left h4, ite_eq_left h4, Option.map_some, mm_cast, ad_cast, ec3]
  rw [ite_eq_right h4, ite_eq_right h4]
  by_cases h5 : c &&& 5 = 5
  · rw [ite_eq_left h5, ite_eq_left h5, Option.map_some, mm_cast, sb_cast, ad_cast, ec4]; push_cast; ring_nf
  rw [ite_eq_right h5, ite_eq_right h5]
  rfl

theorem vs_lt (x u c v s : ℕ)
    (h : (if c &&& 2 = 0 then
      if validXE (sb (sb 0 x) u) then none
      else some (x, dv (sb 0 (ad (mm (mm u u) u) 7)) (ad (ad (mm u u) (mm u x)) (mm x x)))
    else
      if sb x u = 0 then none
      else (sqrtE (mm (sb 0 (sb x u)) (ad (mm 4 (ad (mm (mm u u) u) 7)) (mm (mm 3 (sb x u)) (mm u u))))).bind fun r =>
        if c &&& 1 ≠ 0 ∧ r = 0 then none else some (dv (ad (sb 0 u) (dv r (sb x u))) 2, sb x u)) = some (v, s)) :
    s < p := by
  by_cases hc : c &&& 2 = 0
  · rw [ite_eq_left hc] at h
    by_cases h1 : validXE (sb (sb 0 x) u) = true
    · rw [ite_eq_left h1] at h; cases h
    · rw [ite_eq_right h1] at h; cases h; exact dv_lt _ _
  · rw [ite_eq_right hc] at h
    by_cases h0 : sb x u = 0
    · rw [ite_eq_left h0] at h; cases h
    · rw [ite_eq_right h0] at h
      obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
      by_cases hc1 : c &&& 1 ≠ 0 ∧ r = 0
      · rw [ite_eq_left hc1] at h; cases h
      · rw [ite_eq_right hc1] at h; cases h; exact sb_lt _ _

theorem xswiftecInvE_cast (x u : ℕ) (c : ℕ) :
    (xswiftecInvE x u c).map (fun r : ℕ => (r : F)) = xswiftecInv (x : F) (u : F) c := by
  unfold xswiftecInvE xswiftecInv
  refine bind_cast2 _ _ (fun vs : ℕ × ℕ => ((vs.1 : F), (vs.2 : F))) _ _ _ (vsE_cast x u c) ?_
  intro vs hvs
  obtain ⟨v, s⟩ := vs
  have hsl : s < p := vs_lt x u c v s hvs
  refine bind_cast2 _ _ (fun w : ℕ => (w : F)) _ _ _ (sqrtE_cast s hsl) ?_
  intro w _
  exact selE_cast u v w c

end Spec
