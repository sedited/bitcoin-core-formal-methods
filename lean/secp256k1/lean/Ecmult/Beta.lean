import Ecmult.Get
import Ecmult.OddTable

namespace Ecmult

open Field Spec Modinv Group

def BetaOK (pre : List Ge) (aux : List Fe) (k : ℕ) : Prop :=
  Valid (aux.getD k default) ∧ (aux.getD k default).magnitude ≤ 4 ∧
    toF (aux.getD k default) = (beta : F) * toF (pre.getD k default).x

theorem beta_loop_spec (chk : Bool) (pre : List Ge) (hl : pre.length = 8)
    (hp : ∀ k, k < 8 → GeOK (pre.getD k default)) :
    ∀ fuel j aux, j + fuel = 8 → aux.length = 8 → (∀ k, k < j → BetaOK pre aux k) →
      ∃ aux', beta_loop chk pre fuel j aux = some aux' ∧ aux'.length = 8 ∧ ∀ k, k < 8 → BetaOK pre aux' k := by
  intro fuel
  induction fuel with
  | zero =>
    intro j aux hj hl' hk
    refine ⟨aux, rfl, hl', fun k hk' => hk k (by omega)⟩
  | succ f ih =>
    intro j aux hj hl' hk
    have hj8 : j < 8 := by omega
    have hok := hp j hj8
    obtain ⟨x, ex, vx, mx, -, fx⟩ := fe_mul_F chk _ const_beta hok.x const_beta_valid (by have := hok.mx; omega)
      (by rw [show const_beta.magnitude = 1 from rfl]; decide)
    obtain ⟨aux', e', l', h'⟩ := ih (j + 1) (aux.set j x) (by omega) (by rw [List.length_set, hl']) (by
      intro k hk'
      by_cases e : k = j
      · subst e
        refine ⟨?_, ?_, ?_⟩ <;> rw [getD_set_eq' (by rw [hl']; exact hj8)]
        · exact vx
        · rw [mx]; decide
        · rw [fx, const_beta_F, mul_comm]
      · unfold BetaOK
        rw [getD_set_ne' e]
        exact hk k (by omega))
    refine ⟨aux', ?_, l', h'⟩
    rw [beta_loop, ite_eq_left (show j < TABLE_SIZE WINDOW_A from hj8), lget_of pre j (by rw [hl]; exact hj8), obind, ex,
      obind, lset_of aux j x (by rw [hl']; exact hj8), obind, e']

theorem mem_getD {α : Type} [Inhabited α] (l : List α) (g : α) (h : g ∈ l) : ∃ j, j < l.length ∧ l.getD j default = g := by
  obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨j, hj, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, e]⟩

theorem atab_of (chk : Bool) (a : Gej) (ha : GejOK a) (hon : JOn 7 a) (hi : a.infinity = 0) :
    ∃ pre aux Z pre' aux', odd_multiples_table chk 8 (List.replicate 8 default) (List.replicate 8 default) a =
        some (pre, aux, Z) ∧ ge_table_set_globalz chk pre aux = some pre' ∧
      beta_loop chk pre' 8 0 aux = some aux' ∧ Valid Z ∧ Z.magnitude = 1 ∧
      ∃ hZ : toF Z ≠ 0, ATab (toF Z) hZ (toPtJ 7 a) pre' aux' := by
  obtain ⟨pre, zr, z, e, lp, lz, vz, mz, hz0, hok, hzr, hpt⟩ := odd_table_spec chk a ha hon hi
  obtain ⟨out, eo, lo, ho⟩ := ge_table_set_globalz_spec chk (7 * toF z ^ 6) pre zr (by rw [lp]; decide)
    (by rw [lp, lz]) (fun g hg => by obtain ⟨j, hj, rfl⟩ := mem_getD pre g hg; exact (hok j (by rw [← lp]; exact hj)).1)
    (fun j hj => (hok j (by omega)).2) (fun j hj => hzr j (by omega))
  rw [lp] at ho
  have hm := globalz_mag eo
  have hook : ∀ k, k < 8 → GeOK (out.getD k default) := fun k hk => (ho k hk).1
  obtain ⟨aux', ea, la, hb⟩ := beta_loop_spec chk out (by rw [lo, lp]) hook 8 0 zr rfl lz (fun k hk => by omega)
  have key : ∀ j, j < 8 → ptJ 7 (toF (out.getD j default).x) (toF (out.getD j default).y) (toF z) =
      (2 * j + 1) • toPtJ 7 a := by
    intro j hj
    obtain ⟨-, fx, fy, -⟩ := ho j hj
    rw [fx, fy]
    exact hpt j hj
  have hA := toPtJ_ne_zero hon hi
  have hne : ∀ j, j < 8 → (2 * j + 1) • toPtJ 7 a ≠ 0 :=
    fun j hj => nsmul_ne_zero _ hA _ (by omega) (by unfold n; omega)
  refine ⟨pre, zr, z, out, aux', e, eo, ea, vz, mz, hz0, ⟨by rw [lo, lp], la, hook,
    fun j hj => by rw [(ho j hj).2.2.2]; exact (hok j hj).2, fun j hj => hm j (by rw [lo, lp]; exact hj), ?_, ?_,
    fun j hj => ⟨(hb j hj).1, (hb j hj).2.1⟩, fun j hj => (hb j hj).2.2⟩⟩
  · intro j hj _
    have o := (onJ_of_ptJ_ne (by rw [key j hj]; exact hne j hj)).2
    unfold OnJ at o ⊢
    rw [one_pow, mul_one]
    linear_combination o
  · intro j hj
    have hi' : (out.getD j default).infinity = 0 := by rw [(ho j hj).2.2.2]; exact (hok j hj).2
    rw [toPt_fin hi', ← key j hj, psi_ptJ, div_self hz0]

end Ecmult
