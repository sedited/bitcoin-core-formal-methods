import MagConst.JacTop3

namespace MagConst

open Divsteps Modinv

theorem jinv_next (M X : Int) (j : Nat) (len len' : Int) (hl : 1 ≤ len ∧ len ≤ 5) (eta' : Int64) (f f' g g' : S62)
    (jac' : UInt32) (hd : (TS M X (j + 1)).s.d = -2 * eta'.toInt) (hfv : valL len f' = (TS M X (j + 1)).s.f)
    (hgv : valL len g' = (TS M X (j + 1)).s.g) (hfp : 0 < (TS M X (j + 1)).s.f) (hgp : 0 < (TS M X (j + 1)).s.g)
    (hfb : (TS M X (j + 1)).s.f ≤ BL len) (hgb : (TS M X (j + 1)).s.g ≤ BL len)
    (hnf : NormL len f') (hng : NormL len g')
    (hfr : len = 1 → f'.v1 = f.v1 ∧ g'.v1 = g.v1) (hf1 : len = 1 → f.v1 = 0) (hg1 : len = 1 → g.v1 = 0)
    (hjac : jac'.toNat % 2 = jb (TS M X (j + 1)).j)
    (hlen : 1 ≤ len' ∧ len' ≤ 5) (hvf : valL len' f' = valL len f') (hvg : valL len' g' = valL len g')
    (hcase : len' = len ∨ (len' = len - 1 ∧ 2 ≤ len ∧ (len = 2 → f'.v1 = 0 ∧ g'.v1 = 0))) :
    JInv M X (j + 1) ⟨eta', f', g', len', jac'⟩ := by
  have v0 : len = 1 ∨ 2 ≤ len := by omega
  have hf0 : N62 f'.v0 ∨ f'.v1 = 0 := by
    rcases v0 with h | h
    · right; rw [(hfr h).1]; exact hf1 h
    · left; exact hnf.1 (by omega)
  have hg0 : N62 g'.v0 ∨ g'.v1 = 0 := by
    rcases v0 with h | h
    · right; rw [(hfr h).2]; exact hg1 h
    · left; exact hng.1 (by omega)
  rcases hcase with e | ⟨e, h2, hz⟩
  · rw [e] at hlen ⊢
    refine ⟨hd, hfv, hgv, hlen, limbsC_of_norm hlen f' hnf (by have := bl_pos len; omega),
      limbsC_of_norm hlen g' hng (by have := bl_pos len; omega), fun h => ?_, fun h => ?_, hf0, hg0, ?_, ?_, hjac⟩
    · rw [(hfr h).1]; exact hf1 h
    · rw [(hfr h).2]; exact hg1 h
    · show valL len f' ≤ BL len; omega
    · show valL len g' ≤ BL len; omega
  · rw [e] at hvf hvg ⊢
    obtain ⟨lf, -, -, bf⟩ := norm_drop len ⟨h2, hl.2⟩ f' hnf
    obtain ⟨lg, -, -, bg⟩ := norm_drop len ⟨h2, hl.2⟩ g' hng
    refine ⟨hd, by show valL (len - 1) f' = _; rw [hvf, hfv], by show valL (len - 1) g' = _; rw [hvg, hgv],
      ⟨by show 1 ≤ len - 1; omega, by show len - 1 ≤ 5; omega⟩, lf, lg, fun h => (hz (by simp at h; omega)).1, fun h => (hz (by simp at h; omega)).2, hf0,
      hg0, ?_, ?_, hjac⟩
    · show valL (len - 1) f' ≤ BL (len - 1); omega
    · show valL (len - 1) g' ≤ BL (len - 1); omega

theorem batch_eq (M X : Int) (j : Nat) (eta : Int64) (hd : (TS M X j).s.d = -2 * eta.toInt) :
    (pstate eta.toInt (TS M X j).s.f (TS M X j).s.g (TS M X j).j 62).s.d = (TS M X (j + 1)).s.d ∧
    (pstate eta.toInt (TS M X j).s.f (TS M X j).s.g (TS M X j).j 62).s.f = (TS M X (j + 1)).s.f ∧
    (pstate eta.toInt (TS M X j).s.f (TS M X j).s.g (TS M X j).j 62).s.g = (TS M X (j + 1)).s.g ∧
    (pstate eta.toInt (TS M X j).s.f (TS M X j).s.g (TS M X j).j 62).j = (TS M X (j + 1)).j := by
  have e : TS M X (j + 1) = iter pjs 62 (TS M X j) := by
    show pstate (-1) M X false (62 * (j + 1)) = iter pjs 62 (pstate (-1) M X false (62 * j))
    rw [show 62 * (j + 1) = 62 * j + 62 by ring]
    unfold pstate
    rw [iter_add']
  have h1 : (⟨vinit eta.toInt (TS M X j).s.f (TS M X j).s.g, (TS M X j).j⟩ : PS).s.d = (TS M X j).s.d := by
    show -2 * eta.toInt = _; omega
  have := iter_congr 62 ⟨vinit eta.toInt (TS M X j).s.f (TS M X j).s.g, (TS M X j).j⟩ (TS M X j) h1 rfl rfl rfl
  rw [e]
  unfold pstate
  exact this

end MagConst
