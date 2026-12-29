import Group.Impl
import Rep.Field
import Rep.Jac
import Rep.NoY

namespace Group

open Field Spec Modinv

structure GeOK (a : Ge) : Prop where
  x : Valid a.x
  y : Valid a.y
  mx : a.x.magnitude ≤ 4
  my : a.y.magnitude ≤ 3
  inf : a.infinity = 0 ∨ a.infinity = 1

structure GejOK (a : Gej) : Prop where
  x : Valid a.x
  y : Valid a.y
  z : Valid a.z
  mx : a.x.magnitude ≤ 4
  my : a.y.magnitude ≤ 4
  mz : a.z.magnitude ≤ 1
  inf : a.infinity = 0 ∨ a.infinity = 1

theorem gejOK_mk {x y z : Fe} {i : Int} (hx : Valid x) (hy : Valid y) (hz : Valid z) (mx : x.magnitude ≤ 4)
    (my : y.magnitude ≤ 4) (mz : z.magnitude ≤ 1) (hi : i = 0 ∨ i = 1) : GejOK ⟨x, y, z, i⟩ :=
  ⟨hx, hy, hz, mx, my, mz, hi⟩

theorem geOK_mk {x y : Fe} {i : Int} (hx : Valid x) (hy : Valid y) (mx : x.magnitude ≤ 4) (my : y.magnitude ≤ 3)
    (hi : i = 0 ∨ i = 1) : GeOK ⟨x, y, i⟩ := ⟨hx, hy, mx, my, hi⟩

noncomputable def toPt (b : F) (a : Ge) : Pt b := if a.infinity = 0 then ptJ b (toF a.x) (toF a.y) 1 else 0

noncomputable def toPtZ (b : F) (a : Ge) (Z : F) : Pt b := if a.infinity = 0 then ptJ b (toF a.x) (toF a.y) Z else 0

noncomputable def toPtJ (b : F) (a : Gej) : Pt b :=
  if a.infinity = 0 then ptJ b (toF a.x) (toF a.y) (toF a.z) else 0

def GeOn (b : F) (a : Ge) : Prop := a.infinity = 0 → OnJ b (toF a.x) (toF a.y) 1

def GeOnZ (b : F) (a : Ge) (Z : F) : Prop := a.infinity = 0 → Z ≠ 0 ∧ OnJ b (toF a.x) (toF a.y) Z

def JOn (b : F) (a : Gej) : Prop := a.infinity = 0 → toF a.z ≠ 0 ∧ OnJ b (toF a.x) (toF a.y) (toF a.z)

theorem ite_bind_eq {α β : Type} {c : Prop} [Decidable c] {A B : Option α} {k : α → Option β} :
    (if c then A >>= k else B >>= k) = ((if c then A else B) >>= k) := by
  split <;> rfl

theorem vmag (chk : Bool) (a : Fe) (m : Int) (h0 : 0 ≤ m) (h1 : m ≤ 32) (h : a.magnitude ≤ m) :
    verify_magnitude chk a m = some () := vm_ok chk a m h0 h1 h

theorem inf01 (i : Int) (h : i = 0 ∨ i = 1) : (i == 0 || i == 1) = true := by
  rcases h with rfl | rfl <;> rfl

theorem ge_verify_ok (chk : Bool) (a : Ge) (h : GeOK a) : ge_verify chk a = some () := by
  simp only [ge_verify, GE_X_MAX, GE_Y_MAX]
  rw [fe_verify_ok chk _ h.x, obind, fe_verify_ok chk _ h.y, obind, vmag chk _ _ (by decide) (by decide) h.mx, obind,
    vmag chk _ _ (by decide) (by decide) h.my, obind]
  exact vcheck_ok (inf01 _ h.inf)

theorem gej_verify_ok (chk : Bool) (a : Gej) (h : GejOK a) : gej_verify chk a = some () := by
  simp only [gej_verify, GEJ_X_MAX, GEJ_Y_MAX, GEJ_Z_MAX]
  rw [fe_verify_ok chk _ h.x, obind, fe_verify_ok chk _ h.y, obind, fe_verify_ok chk _ h.z, obind,
    vmag chk _ _ (by decide) (by decide) h.mx, obind, vmag chk _ _ (by decide) (by decide) h.my, obind,
    vmag chk _ _ (by decide) (by decide) h.mz, obind]
  exact vcheck_ok (inf01 _ h.inf)

theorem vbind' {_chk : Bool} {β : Type} (k : Unit → Option β) {x : Option Unit} (h : x = some ()) : (x >>= k) = k () := by
  rw [h]; rfl

theorem toPt_inf {b : F} {a : Ge} (h : a.infinity ≠ 0) : toPt b a = 0 := by simp [toPt, h]

theorem toPtJ_inf {b : F} {a : Gej} (h : a.infinity ≠ 0) : toPtJ b a = 0 := by simp [toPtJ, h]

theorem toPt_fin {b : F} {a : Ge} (h : a.infinity = 0) : toPt b a = ptJ b (toF a.x) (toF a.y) 1 := by
  simp [toPt, h]

theorem toPtJ_fin {b : F} {a : Gej} (h : a.infinity = 0) : toPtJ b a = ptJ b (toF a.x) (toF a.y) (toF a.z) := by
  simp [toPtJ, h]

end Group
