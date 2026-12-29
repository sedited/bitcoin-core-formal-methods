import Top.ShaOps

namespace Top

theorem expand_spec : ∀ (k : Nat) (w : List UInt32), w.length = 16 →
    (w ++ Sha256.expand k w).length = 16 + k ∧ ∀ t, t < k →
      (w ++ Sha256.expand k w).getD (16 + t) 0 =
        Sha256.sigma1 ((w ++ Sha256.expand k w).getD (t + 14) 0) + (w ++ Sha256.expand k w).getD (t + 9) 0 +
          Sha256.sigma0 ((w ++ Sha256.expand k w).getD (t + 1) 0) + (w ++ Sha256.expand k w).getD t 0
  | 0, w, h => ⟨by simp [Sha256.expand, h], fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  | k + 1, w, h => by
    obtain ⟨w0, wt, rfl⟩ : ∃ w0 wt, w = w0 :: wt := by
      cases w with
      | nil => simp at h
      | cons a b => exact ⟨a, b, rfl⟩
    have hwt : wt.length = 15 := by simpa using h
    have hw' : (wt ++ [Sha256.nextW (w0 :: wt)]).length = 16 := by simp [hwt]
    obtain ⟨ihl, ih⟩ := expand_spec k _ hw'
    have hF : w0 :: wt ++ Sha256.expand (k + 1) (w0 :: wt) =
        w0 :: (wt ++ [Sha256.nextW (w0 :: wt)] ++ Sha256.expand k (wt ++ [Sha256.nextW (w0 :: wt)])) := by
      simp [Sha256.expand]
    rw [hF]
    refine ⟨by simp only [List.length_cons] at ihl ⊢; omega, fun t ht => ?_⟩
    rcases t with _ | t
    · have gX : ∀ i, i < 15 → (wt ++ [Sha256.nextW (w0 :: wt)] ++
          Sha256.expand k (wt ++ [Sha256.nextW (w0 :: wt)])).getD i 0 = wt.getD i 0 := fun i hi => by
        rw [List.append_assoc, getD_app_left _ _ _ _ (by omega)]
      have g15 : (wt ++ [Sha256.nextW (w0 :: wt)] ++
          Sha256.expand k (wt ++ [Sha256.nextW (w0 :: wt)])).getD 15 0 = Sha256.nextW (w0 :: wt) := by
        rw [List.append_assoc, getD_app_right _ _ _ _ (by omega), hwt]
        rfl
      rw [show 16 + 0 = 15 + 1 from rfl, List.getD_cons_succ, g15,
        show 0 + 14 = 13 + 1 from rfl, List.getD_cons_succ, gX 13 (by decide),
        show 0 + 9 = 8 + 1 from rfl, List.getD_cons_succ, gX 8 (by decide),
        show 0 + 1 = 0 + 1 from rfl, List.getD_cons_succ, gX 0 (by decide), List.getD_cons_zero]
      simp only [Sha256.nextW, List.getD_cons_succ, List.getD_cons_zero]
    · have := ih t (by omega)
      rw [show 16 + (t + 1) = (16 + t) + 1 by omega, List.getD_cons_succ, this,
        show t + 1 + 14 = (t + 14) + 1 by omega, List.getD_cons_succ,
        show t + 1 + 9 = (t + 9) + 1 by omega, List.getD_cons_succ,
        show t + 1 + 1 = (t + 1) + 1 by omega, List.getD_cons_succ, List.getD_cons_succ]

theorem sched_step (F : List UInt32) (t : Nat) (hl : 16 + t < F.length)
    (hF : F.getD (16 + t) 0 = Sha256.sigma1 (F.getD (t + 14) 0) + F.getD (t + 9) 0 +
      Sha256.sigma0 (F.getD (t + 1) 0) + F.getD t 0) :
    (F.take (16 + t)).map UInt32.toNat ++
      [Spec.w32 (Spec.ssig1 (((F.take (16 + t)).map UInt32.toNat).getD (t + 14) 0) +
        ((F.take (16 + t)).map UInt32.toNat).getD (t + 9) 0 +
        Spec.ssig0 (((F.take (16 + t)).map UInt32.toNat).getD (t + 1) 0) +
        ((F.take (16 + t)).map UInt32.toNat).getD t 0)] = (F.take (16 + (t + 1))).map UInt32.toNat := by
  have g : ∀ i, i < 16 + t → ((F.take (16 + t)).map UInt32.toNat).getD i 0 = (F.getD i 0).toNat := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, ite_eq_left hi]
    cases F[i]? <;> rfl
  rw [g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), ssig1_eq, ssig0_eq,
    show 16 + (t + 1) = (16 + t) + 1 by omega, List.take_add_one, List.map_append]
  congr 1
  rw [List.getElem?_eq_getElem hl]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  have : F[16 + t] = F.getD (16 + t) 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rw [this, hF]
  simp only [Spec.w32, UInt32.toNat_add]
  omega

theorem schedule_eq (w : List UInt32) (hw : w.length = 16) :
    Spec.schedule (w.map UInt32.toNat) = (Sha256.schedule w).map UInt32.toNat := by
  obtain ⟨hl, hs⟩ := expand_spec 48 w hw
  have inv : ∀ j, j ≤ 48 → (List.range j).foldl (fun acc t => acc ++ [Spec.w32 (Spec.ssig1 (acc.getD (t + 14) 0) +
      acc.getD (t + 9) 0 + Spec.ssig0 (acc.getD (t + 1) 0) + acc.getD t 0)]) (w.map UInt32.toNat) =
      ((w ++ Sha256.expand 48 w).take (16 + j)).map UInt32.toNat := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Nat.add_zero]
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      exact sched_step _ j (by omega) (hs j (by omega))
  rw [Spec.schedule, inv 48 (Nat.le_refl _), List.take_of_length_le (by omega)]
  rfl

end Top
