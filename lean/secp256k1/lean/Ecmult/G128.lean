import Ecmult.JDbl
import Ecmult.Order

namespace Ecmult

open Spec WeierstrassCurve.Affine

theorem jiter_spec : ∀ (k : ℕ) (a : GTable.J), (a.Z : F) ≠ 0 → OnJ 7 a.X a.Y a.Z →
    ((GTable.jiter k a).Z : F) ≠ 0 ∧ OnJ 7 (GTable.jiter k a).X (GTable.jiter k a).Y (GTable.jiter k a).Z ∧
      ptJ 7 (GTable.jiter k a).X (GTable.jiter k a).Y (GTable.jiter k a).Z = 2 ^ k • ptJ 7 a.X a.Y a.Z := by
  intro k
  induction k with
  | zero => intro a hZ h; exact ⟨hZ, h, by rw [pow_zero, one_smul]; rfl⟩
  | succ k ih =>
    intro a hZ h
    obtain ⟨z1, o1, p1⟩ := jdbl_spec a hZ h
    obtain ⟨z2, o2, p2⟩ := ih (GTable.jdbl a) z1 o1
    rw [GTable.jiter.eq_def]
    dsimp only
    refine ⟨z2, o2, ?_⟩
    rw [p2, p1, ← two_nsmul, ← mul_nsmul', pow_succ]

theorem ptJ_one_some (b x y : F) (hb : b ≠ 0) (h : ptJ b x y 1 ≠ 0) :
    ∃ hn, ptJ b x y 1 = Point.some x y hn := by
  unfold ptJ at h ⊢
  by_cases hc : b ≠ 0 ∧ (1 : F) ≠ 0 ∧ y ^ 2 = x ^ 3 + b * 1 ^ 6
  · rw [dite_eq_left hc]
    have hy : y ^ 2 = x ^ 3 + b := by have := hc.2.2; rwa [one_pow, mul_one] at this
    refine ⟨nonsingular_of b x y hb hy, ?_⟩
    unfold Spec.mk
    simp only [one_pow, div_one]
  · rw [dite_eq_right hc] at h; exact absurd rfl h

theorem G_ptJ : ptJ 7 (Gx : F) (Gy : F) 1 = G := by
  rw [ptJ_some seven_ne one_ne_zero (by unfold OnJ; rw [one_pow, mul_one]; exact G_on)]
  unfold G Spec.mk
  simp only [one_pow, div_one]

theorem jeq_ptJ (J : GTable.J) (x y : ℕ) (he : GTable.jeqAffine J x y = true) (hz : (J.Z : F) ≠ 0) :
    ptJ 7 (J.X : F) (J.Y : F) (J.Z : F) = ptJ 7 (x : F) (y : F) 1 := by
  simp only [GTable.jeqAffine, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at he
  obtain ⟨⟨-, ex⟩, ey⟩ := he
  have ex' := congrArg (fun m : ℕ => (m : F)) ex
  have ey' := congrArg (fun m : ℕ => (m : F)) ey
  simp only [c_mod, c_fmul] at ex' ey'
  rw [ex', ey', ← ptJ_norm 7 (x : F) (y : F) (J.Z : F) hz]
  congr 1 <;> ring

theorem G_ptJ' : ptJ 7 ((GTable.G.1 : ℕ) : F) ((GTable.G.2 : ℕ) : F) ((1 : ℕ) : F) = G := by
  rw [show GTable.G.1 = Gx from rfl, show GTable.G.2 = Gy from rfl, Nat.cast_one]
  exact G_ptJ

theorem G_onJ' : OnJ 7 ((GTable.G.1 : ℕ) : F) ((GTable.G.2 : ℕ) : F) ((1 : ℕ) : F) := by
  rw [show GTable.G.1 = Gx from rfl, show GTable.G.2 = Gy from rfl, Nat.cast_one]
  unfold OnJ
  rw [one_pow, mul_one]
  exact G_on

theorem G128_rep : Rep GTable.G128 ((2 ^ 128 : ℕ) • G) := by
  obtain ⟨z0, -, pj⟩ := jiter_spec 128 ⟨GTable.G.1, GTable.G.2, 1⟩ (by rw [show ((⟨GTable.G.1, GTable.G.2, 1⟩ : GTable.J).Z) = 1 from rfl, Nat.cast_one]; exact one_ne_zero) G_onJ'
  have hn : ptJ 7 (GTable.G128.1 : F) (GTable.G128.2 : F) 1 = (2 ^ 128 : ℕ) • G := by
    rw [← jeq_ptJ _ _ _ GTable.G128_pow z0, pj]
    exact congrArg (fun P => (2 ^ 128 : ℕ) • P) G_ptJ'
  have hne : (2 ^ 128 : ℕ) • G ≠ 0 := nsmul_ne_zero G Group.G_ne _ (by positivity) (by decide)
  rw [← hn] at hne
  obtain ⟨h, e⟩ := ptJ_one_some 7 _ _ seven_ne hne
  exact ⟨by decide, by decide, h, by rw [← hn, e]⟩

theorem D2_rep : Rep GTable.D2 ((2 ^ 128 : ℕ) • G + (2 ^ 128 : ℕ) • G) :=
  dbl_step _ _ _ G128_rep GTable.D2_dbl

theorem table2_ne : GTable.table2 ≠ [] := by
  intro e
  have := GTable.t2_len
  rw [e] at this
  simp at this

theorem table2_head : GTable.table2.head! = GTable.G128 := by
  rw [← GTable.t2_head]
  unfold GTable.table2
  simp only [List.append_assoc]
  obtain ⟨a, rest, e⟩ := List.exists_cons_of_ne_nil (GTable.ne_of_len GTable.T2_0 (by rw [GTable.t2_len0]; decide))
  rw [e]
  rfl

theorem table2_rep (j : ℕ) (hj : j < 8192) :
    Rep (GTable.table2[j]'(by rw [GTable.t2_len]; exact hj)) ((2 * j + 1) • (2 ^ 128 : ℕ) • G) :=
  table_rep _ _ _ _ table2_ne table2_head GTable.table2_chain G128_rep D2_rep j _

end Ecmult
