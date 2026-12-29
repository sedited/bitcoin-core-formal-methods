import CTime.Base
import Field.Impl
import Scalar.Impl

namespace CTime

open Divsteps Modinv

def dloop_L (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) : TM St := do
  emit (.br (decide (i < 62)))
  if i < 62 then do
    let s ← lift (dstep chk f0 g0 i s)
    dloop_L chk f0 g0 (i + 1) s
  else pure s
termination_by 62 - i

def dloopTrace (i : Nat) : List Ev := if i < 62 then .br true :: dloopTrace (i + 1) else [.br false]
termination_by 62 - i

theorem res_dloop (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) :
    res (dloop_L chk f0 g0 i s) = loop_59 chk f0 g0 i s := by
  rw [dloop_L, loop_59, res_bind, res_emit, Option.bind_some]
  by_cases h : i < 62
  · rw [ite_eq_left h, ite_eq_left h, res_bind, res_lift]
    cases dstep chk f0 g0 i s with
    | none => rfl
    | some s' => exact res_dloop chk f0 g0 (i + 1) s'
  · rw [ite_eq_right h, ite_eq_right h]
    rfl
termination_by 62 - i

theorem tr_dloop (chk : Bool) (f0 g0 : UInt64) (i : Nat) (s : St) : Tr (dloop_L chk f0 g0 i s) (dloopTrace i) := by
  rw [dloop_L, dloopTrace]
  by_cases h : i < 62
  · rw [ite_eq_left h, ite_eq_left h, show Ev.br true :: dloopTrace (i + 1) = [Ev.br (decide (i < 62))] ++ ([] ++ dloopTrace (i + 1))
      by simp [h]]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ =>
      tr_bind _ _ _ _ (tr_lift _) (fun s' => tr_dloop chk f0 g0 (i + 1) s'))
  · rw [ite_eq_right h, ite_eq_right h, show [Ev.br false] = [Ev.br (decide (i < 62))] ++ [] by simp [h]]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)
termination_by 62 - i

def divsteps_59_L (chk : Bool) (zeta : Int64) (f0 g0 : UInt64) : TM (Int64 × Trans) := do
  let s ← dloop_L chk f0 g0 3 (init zeta f0 g0)
  lift (do
    let t : Trans := ⟨s.u.toInt64, s.v.toInt64, s.q.toInt64, s.r.toInt64⟩
    if chk then
      let ok ← det_check_pow2 chk t 65
      vcheck chk ok
    pure (s.zeta, t))

theorem res_divsteps (chk : Bool) (zeta : Int64) (f0 g0 : UInt64) :
    res (divsteps_59_L chk zeta f0 g0) = divsteps_59 chk zeta f0 g0 := by
  rw [divsteps_59_L, res_bind, res_dloop]
  simp only [res_lift]
  rfl

theorem tr_divsteps (chk : Bool) (zeta : Int64) (f0 g0 : UInt64) :
    Tr (divsteps_59_L chk zeta f0 g0) (dloopTrace 3) := by
  rw [show dloopTrace 3 = dloopTrace 3 ++ [] by simp]
  exact tr_bind _ _ _ _ (tr_dloop _ _ _ _ _) (fun _ => tr_lift _)

def batch_L (chk : Bool) (mi : ModInfo) (s : DState) : TM DState := do
  let (zeta, t) ← divsteps_59_L chk s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64
  lift (do
    let (d, e) ← update_de_62 chk s.d s.e t mi
    vcheck chk (decide (val s.f > -val mi.modulus))
    vcheck chk (decide (val s.f ≤ val mi.modulus))
    vcheck chk (decide (val s.g > -val mi.modulus))
    vcheck chk (decide (val s.g < val mi.modulus))
    let (f, g) ← update_fg_62 chk s.f s.g t
    vcheck chk (decide (val f > -val mi.modulus))
    vcheck chk (decide (val f ≤ val mi.modulus))
    vcheck chk (decide (val g > -val mi.modulus))
    vcheck chk (decide (val g < val mi.modulus))
    pure ⟨zeta, d, e, f, g⟩)

theorem res_batch (chk : Bool) (mi : ModInfo) (s : DState) : res (batch_L chk mi s) = batch chk mi s := by
  rw [batch_L, res_bind, res_divsteps]
  unfold batch
  cases divsteps_59 chk s.zeta s.f.v0.toUInt64 s.g.v0.toUInt64 with
  | none => rfl
  | some p =>
    rcases p with ⟨zeta, t⟩
    rw [Option.bind_some]
    dsimp only
    rw [res_lift]
    rfl

theorem tr_batch (chk : Bool) (mi : ModInfo) (s : DState) : Tr (batch_L chk mi s) (dloopTrace 3) := by
  rw [show dloopTrace 3 = dloopTrace 3 ++ [] by simp]
  exact tr_bind _ _ _ _ (tr_divsteps _ _ _ _) (fun _ => tr_lift _)

def mloop_L (chk : Bool) (mi : ModInfo) (i : Nat) (s : DState) : TM DState := do
  emit (.br (decide (i < 10)))
  if i < 10 then do
    let s ← batch_L chk mi s
    mloop_L chk mi (i + 1) s
  else pure s
termination_by 10 - i

def mloopTrace (i : Nat) : List Ev :=
  if i < 10 then .br true :: (dloopTrace 3 ++ mloopTrace (i + 1)) else [.br false]
termination_by 10 - i

theorem res_mloop (chk : Bool) (mi : ModInfo) (i : Nat) (s : DState) :
    res (mloop_L chk mi i s) = Modinv.loop chk mi i s := by
  rw [mloop_L, Modinv.loop, res_bind, res_emit, Option.bind_some]
  by_cases h : i < 10
  · rw [ite_eq_left h, ite_eq_left h, res_bind, res_batch]
    cases batch chk mi s with
    | none => rfl
    | some s' => exact res_mloop chk mi (i + 1) s'
  · rw [ite_eq_right h, ite_eq_right h]
    rfl
termination_by 10 - i

theorem tr_mloop (chk : Bool) (mi : ModInfo) (i : Nat) (s : DState) : Tr (mloop_L chk mi i s) (mloopTrace i) := by
  rw [mloop_L, mloopTrace]
  by_cases h : i < 10
  · rw [ite_eq_left h, ite_eq_left h, show Ev.br true :: (dloopTrace 3 ++ mloopTrace (i + 1)) =
      [Ev.br (decide (i < 10))] ++ (dloopTrace 3 ++ mloopTrace (i + 1)) by simp [h]]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ =>
      tr_bind _ _ _ _ (tr_batch _ _ _) (fun s' => tr_mloop chk mi (i + 1) s'))
  · rw [ite_eq_right h, ite_eq_right h, show [Ev.br false] = [Ev.br (decide (i < 10))] ++ [] by simp [h]]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)
termination_by 10 - i

def modinv64_L (chk : Bool) (x : S62) (mi : ModInfo) : TM S62 := do
  let s ← mloop_L chk mi 0 ⟨-1, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, mi.modulus, x⟩
  lift (do
    vcheck chk (decide (val s.g = 0))
    vcheck chk (decide (val s.f = -1) || decide (val s.f = 1) ||
      (decide (val x = 0) && decide (val s.d = 0) && decide (val s.f = val mi.modulus)))
    normalize_62 chk s.d s.f.v4 mi)

def invTrace : List Ev := mloopTrace 0

theorem res_modinv64 (chk : Bool) (x : S62) (mi : ModInfo) : res (modinv64_L chk x mi) = modinv64 chk x mi := by
  rw [modinv64_L, res_bind, res_mloop]
  unfold modinv64
  dsimp only
  cases Modinv.loop chk mi 0 ⟨-1, ⟨0, 0, 0, 0, 0⟩, ⟨1, 0, 0, 0, 0⟩, mi.modulus, x⟩ with
  | none => rfl
  | some s => rw [Option.bind_some, res_lift]; rfl

theorem tr_modinv64 (chk : Bool) (x : S62) (mi : ModInfo) : Tr (modinv64_L chk x mi) invTrace := by
  rw [invTrace, show mloopTrace 0 = mloopTrace 0 ++ [] by simp]
  exact tr_bind _ _ _ _ (tr_mloop _ _ _ _) (fun _ => tr_lift _)

def impl_inv_L (chk : Bool) (x : Field.Fe) : TM Field.L5 := do
  let tmp ← lift (Field.fe_normalize chk x)
  let s ← modinv64_L chk (Field.to_signed62 tmp.n) Field.const_modinfo_fe
  lift (Field.from_signed62 chk s)

theorem res_impl_inv (chk : Bool) (x : Field.Fe) : res (impl_inv_L chk x) = Field.impl_inv chk x := by
  rw [impl_inv_L, res_bind, res_lift]
  unfold Field.impl_inv
  dsimp only
  rcases hn : Field.fe_normalize chk x with _ | tmp
  · rfl
  · simp only [Option.bind_some, res_bind, res_modinv64, Option.bind_eq_bind]
    rcases hm : modinv64 chk (Field.to_signed62 tmp.n) Field.const_modinfo_fe with _ | s0 <;> simp [res_lift]

theorem tr_impl_inv (chk : Bool) (x : Field.Fe) : Tr (impl_inv_L chk x) invTrace := by
  rw [show invTrace = [] ++ (invTrace ++ []) by simp]
  exact tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_modinv64 _ _ _) (fun _ => tr_lift _))

def fe_inv_L (chk : Bool) (x : Field.Fe) : TM Field.Fe := do
  let input_is_zero ← lift (Field.fe_normalizes_to_zero chk x)
  lift (Field.fe_verify chk x)
  let n ← impl_inv_L chk x
  lift (do
    let r : Field.Fe := ⟨n, if x.magnitude > 0 then 1 else 0, 1⟩
    let z ← Field.fe_normalizes_to_zero chk r
    vcheck chk (z == input_is_zero)
    Field.fe_verify chk r
    pure r)

theorem res_fe_inv (chk : Bool) (x : Field.Fe) : res (fe_inv_L chk x) = Field.fe_inv chk x := by
  rw [fe_inv_L, res_bind, res_lift]
  unfold Field.fe_inv
  dsimp only
  cases Field.fe_normalizes_to_zero chk x with
  | none => rfl
  | some iz =>
    rw [Option.bind_some, res_bind, res_lift]
    cases Field.fe_verify chk x with
    | none => rfl
    | some u =>
      rw [Option.bind_some, res_bind, res_impl_inv]
      cases Field.impl_inv chk x with
      | none => rfl
      | some nn => rw [Option.bind_some, res_lift]; rfl

theorem tr_fe_inv (chk : Bool) (x : Field.Fe) : Tr (fe_inv_L chk x) invTrace := by
  rw [show invTrace = [] ++ ([] ++ (invTrace ++ [])) by simp]
  exact tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ =>
    tr_bind _ _ _ _ (tr_impl_inv _ _) (fun _ => tr_lift _)))

def scalar_inverse_L (chk : Bool) (x : Scalar.Sc) : TM Scalar.Sc := do
  let zero_in ← lift (if chk then Scalar.is_zero chk x else pure false)
  lift (Scalar.scalar_verify chk x)
  let s ← lift (Scalar.to_signed62 chk x)
  let s ← modinv64_L chk s Scalar.const_modinfo_scalar
  lift (do
    let r ← Scalar.from_signed62 chk s
    Scalar.scalar_verify chk r
    if chk then do
      let z ← Scalar.is_zero chk r
      vcheck chk (z == zero_in)
    else pure ()
    pure r)

theorem res_scalar_inverse (chk : Bool) (x : Scalar.Sc) : res (scalar_inverse_L chk x) = Scalar.inverse chk x := by
  rw [scalar_inverse_L]
  unfold Scalar.inverse
  cases chk
  · simp only [Bool.false_eq_true, ite_false, res_bind, res_lift, pure_bind]
    cases Scalar.scalar_verify false x with
    | none => simp
    | some u =>
      simp only [Option.bind_some]
      cases Scalar.to_signed62 false x with
      | none => simp
      | some s0 =>
        simp only [Option.bind_some, res_modinv64]
        rcases hm : modinv64 false s0 Scalar.const_modinfo_scalar with _ | s' <;> simp [hm]
  · simp only [ite_true, res_bind, res_lift]
    cases Scalar.is_zero true x with
    | none => simp
    | some zi =>
      simp only [Option.bind_some]
      cases Scalar.scalar_verify true x with
      | none => simp
      | some u =>
        simp only [Option.bind_some]
        cases Scalar.to_signed62 true x with
        | none => simp
        | some s0 =>
          simp only [Option.bind_some, res_modinv64]
          rcases hm : modinv64 true s0 Scalar.const_modinfo_scalar with _ | s' <;> simp [hm]

theorem tr_scalar_inverse (chk : Bool) (x : Scalar.Sc) : Tr (scalar_inverse_L chk x) invTrace := by
  rw [show invTrace = [] ++ ([] ++ ([] ++ (invTrace ++ []))) by simp]
  exact tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ =>
    tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_modinv64 _ _ _) (fun _ => tr_lift _))))

end CTime
