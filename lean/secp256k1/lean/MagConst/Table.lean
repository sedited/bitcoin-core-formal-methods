import Group.AddGe
import MagConst.Impl
import Ecmult.Lists

namespace MagConst

open Field Spec Modinv Group Ecmult

structure CTab (bE : F) (P : Pt bE) (pre : List Ge) : Prop where
  lp : pre.length = 16
  ok : ∀ j, j < 16 → GeOK (pre.getD j default)
  inf : ∀ j, j < 16 → (pre.getD j default).infinity = 0
  my : ∀ j, j < 16 → (pre.getD j default).y.magnitude ≤ 1
  on : ∀ j, j < 16 → GeOn bE (pre.getD j default)
  pt : ∀ j, j < 16 → toPt bE (pre.getD j default) = (2 * j + 1) • P

theorem idx_all : ∀ k : Fin 32,
    let n := UInt32.ofNat k.val
    let negative : UInt32 := (n >>> 4) ^^^ 1
    let index : UInt32 := ((0 - negative) ^^^ n) &&& 15
    index.toNat < 16 ∧ ((16 ≤ k.val ∧ negative = 0 ∧ index.toNat = k.val - 16) ∨
      (k.val < 16 ∧ negative = 1 ∧ index.toNat = 15 - k.val)) := by
  decide

theorem idx_facts (n : UInt32) (hn : n.toNat < 32) :
    let negative : UInt32 := (n >>> 4) ^^^ 1
    let index : UInt32 := ((0 - negative) ^^^ n) &&& 15
    index.toNat < 16 ∧ ((16 ≤ n.toNat ∧ negative = 0 ∧ index.toNat = n.toNat - 16) ∨
      (n.toNat < 16 ∧ negative = 1 ∧ index.toNat = 15 - n.toNat)) := by
  have h := idx_all ⟨n.toNat, hn⟩
  simp only [UInt32.ofNat_toNat] at h
  exact h

structure CL (pre : List Ge) (idx : Nat) (m : Nat) (r : Ge) : Prop where
  vx : Valid r.x
  vy : Valid r.y
  mx : r.x.magnitude ≤ 4
  my : r.y.magnitude ≤ 1
  inf : r.infinity = 0
  fx : toF r.x = toF (pre.getD (if idx < m then idx else 0) default).x
  fy : toF r.y = toF (pre.getD (if idx < m then idx else 0) default).y

theorem cmov_loop_spec (chk : Bool) (bE : F) (P : Pt bE) (pre : List Ge) (ht : CTab bE P pre) (index : UInt32)
    (_hidx : index.toNat < 16) :
    ∀ fuel m r, m + fuel = 16 → 1 ≤ m → CL pre index.toNat m r →
      ∃ r', MagConst.cmov_loop chk pre index fuel m r = some r' ∧ CL pre index.toNat 16 r' := by
  intro fuel
  induction fuel with
  | zero =>
    intro m r hm _ hr
    have : m = 16 := by omega
    subst this
    exact ⟨r, rfl, hr⟩
  | succ f ih =>
    intro m r hm h1 hr
    have hm16 : m < 16 := by omega
    have hp := ht.ok m hm16
    have hpy := ht.my m hm16
    set p := pre.getD m default with hpdef
    have hl : lget pre (m : ℤ) = some p := lget_of pre m (by rw [ht.lp]; exact hm16)
    set flag : Int := if UInt32.ofNat m == index then 1 else 0 with hflag
    have hf : flag = 0 ∨ flag = 1 := by rw [hflag]; split <;> simp
    obtain ⟨x, ex, vx, fx, mx⟩ := fe_cmov_M chk r.x p.x flag hr.vx hp.x hf
    obtain ⟨y, ey, vy, fy, my⟩ := fe_cmov_M chk r.y p.y flag hr.vy hp.y hf
    have hr' : CL pre index.toNat (m + 1) { r with x := x, y := y } := by
      have hmx := hr.mx
      have hmy := hr.my
      have hpx := hp.mx
      by_cases e : m = index.toNat
      · have f1 : flag = 1 := by
          rw [hflag]; simp [e]
        rw [f1] at fx fy
        simp only [ite_true] at fx fy
        refine ⟨vx, vy, by rw [mx]; omega, by rw [my]; omega, hr.inf, ?_, ?_⟩
        · show toF x = _; rw [fx, ite_eq_left (by omega), ← e]
        · show toF y = _; rw [fy, ite_eq_left (by omega), ← e]
      · have f0 : flag = 0 := by
          rw [hflag]
          have : ¬ (UInt32.ofNat m = index) := by
            intro h; apply e; rw [← h]; simp; omega
          simp [this]
        rw [f0] at fx fy
        simp only [show ¬ ((0 : Int) = 1) from by decide, ite_false] at fx fy
        have hs : (if index.toNat < m + 1 then index.toNat else 0) = (if index.toNat < m then index.toNat else 0) := by
          by_cases h2 : index.toNat < m
          · rw [ite_eq_left h2, ite_eq_left (by omega)]
          · rw [ite_eq_right h2, ite_eq_right (by omega)]
        refine ⟨vx, vy, by rw [mx]; omega, by rw [my]; omega, hr.inf, ?_, ?_⟩
        · show toF x = _; rw [fx, hs]; exact hr.fx
        · show toF y = _; rw [fy, hs]; exact hr.fy
    obtain ⟨r', e', h'⟩ := ih (m + 1) _ (by omega) (by omega) hr'
    refine ⟨r', ?_, h'⟩
    rw [MagConst.cmov_loop, ite_eq_left (show m < CTABLE from hm16), hl, obind]
    simp only []
    rw [ex, obind, ey, obind]
    exact e'

theorem table_get_ge_const_spec (chk : Bool) (bE : F) (P : Pt bE) (pre : List Ge) (ht : CTab bE P pre) (n : UInt32)
    (hn : n.toNat < 32) :
    ∃ t, table_get_ge_const chk pre n = some t ∧ GeOK t ∧ t.infinity = 0 ∧ GeOn bE t ∧
      toPt bE t = (2 * (n.toNat : ℤ) - 31) • P := by
  obtain ⟨hidx, hcase⟩ := idx_facts n hn
  set negative : UInt32 := (n >>> 4) ^^^ 1 with hneg
  set index : UInt32 := ((0 - negative) ^^^ n) &&& 15 with hindex
  have h0 : 0 < 16 := by decide
  have hp0 := ht.ok 0 h0
  have hl0 : lget pre 0 = some (pre.getD 0 default) := by
    have := lget_of pre 0 (by rw [ht.lp]; exact h0)
    simpa using this
  obtain ⟨er0, hr0⟩ := ge_set_xy_spec chk (pre.getD 0 default).x (pre.getD 0 default).y hp0.x hp0.y hp0.mx
    (by have := ht.my 0 h0; omega)
  have hc0 : CL pre index.toNat 1 ⟨(pre.getD 0 default).x, (pre.getD 0 default).y, 0⟩ := by
    have hif : (if index.toNat < 1 then index.toNat else 0) = 0 := by split <;> omega
    refine ⟨hp0.x, hp0.y, hp0.mx, ht.my 0 h0, rfl, ?_, ?_⟩ <;> rw [hif]
  obtain ⟨r, er, hr⟩ := cmov_loop_spec chk bE P pre ht index hidx 15 1 _ rfl le_rfl hc0
  have hsel : (if index.toNat < 16 then index.toNat else 0) = index.toNat := ite_eq_left hidx
  have fx := hr.fx
  have fy := hr.fy
  rw [hsel] at fx fy
  have hpi := ht.ok index.toNat hidx
  obtain ⟨ny, eny, vny, mny, -, fny⟩ := fe_negate_F chk r.y 1 hr.vy (by decide) (by decide) hr.my
  have hneg01 : (negative.toNat : Int) = 0 ∨ (negative.toNat : Int) = 1 := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> decide
  obtain ⟨y, ey, vy, fyv, my⟩ := fe_cmov_M chk r.y ny negative.toNat hr.vy vny hneg01
  have ht' : GeOK { r with y := y } := ⟨hr.vx, vy, hr.mx, by rw [my, mny]; have := hr.my; omega, Or.inl hr.inf⟩
  have hv1 : vcheck chk (n < 32) = some () := vcheck_ok (by simp [UInt32.lt_iff_toNat_lt]; omega)
  have hv2 : vcheck chk (index < 16) = some () := vcheck_ok (by simp [UInt32.lt_iff_toNat_lt]; omega)
  have hon := ht.on index.toNat hidx (ht.inf index.toNat hidx)
  have hpt := ht.pt index.toNat hidx
  rw [toPt_fin (ht.inf index.toNat hidx)] at hpt
  refine ⟨{ r with y := y }, ?_, ht', hr.inf, ?_, ?_⟩
  · simp only [table_get_ge_const, ← hneg, ← hindex]
    rw [hv1, obind, hv2, obind, hl0, obind, er0, obind, show CTABLE - 1 = 15 from rfl, er, obind, eny, obind, ey, obind]
    rfl
  · intro _
    rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · rw [h] at fyv
      simp only [UInt32.toNat_zero, Nat.cast_zero, show ¬ ((0 : Int) = 1) from by decide, ite_false] at fyv
      show OnJ bE (toF r.x) (toF y) 1
      rw [fx, fyv, fy]; exact hon
    · rw [h] at fyv
      simp only [UInt32.toNat_one, Nat.cast_one, ite_true] at fyv
      show OnJ bE (toF r.x) (toF y) 1
      rw [fx, fyv, fny, fy]
      unfold OnJ at hon ⊢
      rw [neg_sq]; exact hon
  · rw [toPt_fin (a := { r with y := y }) hr.inf]
    show ptJ bE (toF r.x) (toF y) 1 = _
    rcases hcase with ⟨h16, h, hi⟩ | ⟨h16, h, hi⟩
    · rw [h] at fyv
      simp only [UInt32.toNat_zero, Nat.cast_zero, show ¬ ((0 : Int) = 1) from by decide, ite_false] at fyv
      rw [fx, fyv, fy, hpt, hi, ← natCast_zsmul]
      congr 1
      push_cast [show 16 ≤ n.toNat from h16]
      ring
    · rw [h] at fyv
      simp only [UInt32.toNat_one, Nat.cast_one, ite_true] at fyv
      rw [fx, fyv, fny, fy, ptJ_neg, hpt, hi, ← natCast_zsmul, ← neg_zsmul]
      congr 1
      push_cast [show n.toNat ≤ 15 by omega]
      ring

end MagConst
