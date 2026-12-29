import ClusterLinearize.SflOptimize
import ClusterLinearize.SflMinimize
import ClusterLinearize.SflLoad
import ClusterLinearize.SflResult

open Common

namespace ClusterLinearize

def TopoPerm (g : DepGraph) (lin : List Nat) : Prop :=
  lin.Perm g.positionsList ∧
  ∀ pre x suf, lin = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre

def linearizeStart (g : DepGraph) (rngSeed : UInt64) (oldLin : List Nat) (isTopo : Bool) :
    SpanningForestState :=
  let st0 := SpanningForestState.init g rngSeed
  if !oldLin.isEmpty then
    let stL := st0.loadLinearization oldLin
    if !isTopo then stL.makeTopological else stL
  else
    st0.makeTopological

theorem linearize_eq (g : DepGraph) (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    linearize g maxCost rngSeed ord oldLin isTopo =
      ((((linearizeStart g rngSeed oldLin isTopo).optimize maxCost).1.minimize maxCost).1.getLinearization g ord,
       (((linearizeStart g rngSeed oldLin isTopo).optimize maxCost).1.minimize maxCost).2,
       (((linearizeStart g rngSeed oldLin isTopo).optimize maxCost).1.minimize maxCost).1.getCost) := rfl

theorem minimize_of_budget (st : SpanningForestState) (maxCost : Nat) (h : ¬st.cost < maxCost) :
    st.minimize maxCost = (st, false) := by
  unfold SpanningForestState.minimize
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]

theorem linearizeStart_spec {g : DepGraph} (hg : GraphWF g) (rngSeed : UInt64) (oldLin : List Nat)
    (isTopo : Bool) (hold : oldLin ≠ [] → isTopo = true → TopoPerm g oldLin) :
    Inv g (linearizeStart g rngSeed oldLin isTopo) ∧ StrictTopo g (linearizeStart g rngSeed oldLin isTopo) := by
  have hI0 := (init_spec hg rngSeed).1
  unfold linearizeStart
  cases hE : oldLin.isEmpty
  · have hne : oldLin ≠ [] := fun h => by rw [h] at hE; exact absurd hE (by decide)
    cases hT : isTopo
    · exact makeTopological_spec hg (loadLinearization_inv hg hI0 oldLin)
    · obtain ⟨hp, ht⟩ := hold hne hT
      have := load_spec hg rngSeed oldLin hp ht
      exact ⟨this.1, this.2.1⟩
  · exact makeTopological_spec hg hI0

theorem linearize_final_state {g : DepGraph} (hg : GraphWF g) (maxCost : Nat) (rngSeed : UInt64)
    (oldLin : List Nat) (isTopo : Bool) (hold : oldLin ≠ [] → isTopo = true → TopoPerm g oldLin) :
    let st1 := linearizeStart g rngSeed oldLin isTopo
    let st3 := ((st1.optimize maxCost).1.minimize maxCost)
    Inv g st3.1 ∧ RankTopo g st3.1 ∧ LegGe st1 st3.1 ∧ (st3.2 = true → TopsLe st3.1) := by
  intro st1 st3
  obtain ⟨hI1, hT1⟩ := linearizeStart_spec hg rngSeed oldLin isTopo hold
  obtain ⟨hI2, hT2, hL2, hO2⟩ := optimize_spec hg hI1 hT1 maxCost
  have hR2 := rankTopo_of_strictTopo hg hI2 hT2
  by_cases hc : (st1.optimize maxCost).1.cost < maxCost
  · obtain ⟨hI3, hR3, hO3, hL3⟩ := minimize_spec hg hI2 hR2 (hO2 hc) maxCost
    exact ⟨hI3, hR3, legGe_trans hL2 hL3, fun _ => hO3⟩
  · have he : st3 = ((st1.optimize maxCost).1, false) := minimize_of_budget _ _ hc
    rw [he]
    exact ⟨hI2, hR2, hL2, fun h => Bool.noConfusion h⟩

theorem linearize_optimal {g : DepGraph} (hg : GraphWF g) (maxCost : Nat) (rngSeed : UInt64)
    (ord : Nat → Nat → Ordering) (oldLin : List Nat) (isTopo : Bool)
    (hold : oldLin ≠ [] → isTopo = true → TopoPerm g oldLin)
    (hopt : (linearize g maxCost rngSeed ord oldLin isTopo).2.1 = true)
    (other : List Nat) (hother : TopoPerm g other) :
    (compareChunks (chunkLinearization g (linearize g maxCost rngSeed ord oldLin isTopo).1)
      (chunkLinearization g other)).isGe = true := by
  rw [linearize_eq] at hopt ⊢
  obtain ⟨hI, hR, _, hO⟩ := linearize_final_state hg maxCost rngSeed oldLin isTopo hold
  exact output_optimal hg hI hR (hO hopt) ord other hother.1 hother.2

theorem linearize_never_worse {g : DepGraph} (hg : GraphWF g) (maxCost : Nat) (rngSeed : UInt64)
    (ord : Nat → Nat → Ordering) (oldLin : List Nat) (hold : TopoPerm g oldLin) :
    (compareChunks (chunkLinearization g (linearize g maxCost rngSeed ord oldLin true).1)
      (chunkLinearization g oldLin)).isGe = true := by
  rw [linearize_eq]
  have hold' : oldLin ≠ [] → true = true → TopoPerm g oldLin := fun _ _ => hold
  obtain ⟨hI, hR, hL, _⟩ := linearize_final_state hg maxCost rngSeed oldLin true hold'
  generalize hst : (((linearizeStart g rngSeed oldLin true).optimize maxCost).1.minimize maxCost).1 = st at hI hR hL
  obtain ⟨segFrs, hperm, hmono, hpos, hdom⟩ := output_dominates hg hI hR ord
  have hposG : AllPos (g.positionsList.map g.feeRate) := by
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact hg.valid.posSize x ((mem_maskToList_iff _ _).mp hx)
  have hposOld : AllPos (oldLin.map g.feeRate) := by
    intro f hf
    exact hposG f ((hold.1.map g.feeRate).subset hf)
  have hposC := chunkLinearization_allPos g oldLin hposOld
  have hposOut : AllPos ((st.getLinearization g ord).map g.feeRate) := by
    intro f hf
    exact hposG f (((getLinearization_perm g ord st hg.valid).map g.feeRate).subset hf)
  have hposOutC := chunkLinearization_allPos g _ hposOut
  have hstart : linearizeStart g rngSeed oldLin true =
      (SpanningForestState.init g rngSeed).loadLinearization oldLin ∨ oldLin = [] := by
    unfold linearizeStart
    cases hE : oldLin.isEmpty
    · left; rfl
    · right; exact List.isEmpty_iff.mp hE
  have hlegOld : ∀ p q : Int, 0 < q → legendreExcess (chunkLinearization g oldLin) p q ≤
      legendreExcess (linearizeStart g rngSeed oldLin true).chunkFrs p q := by
    rcases hstart with h | h
    · rw [h]; exact (load_spec hg rngSeed oldLin hold.1 hold.2).2.2
    · intro p q _
      rw [h]
      have : chunkLinearization g [] = [] := rfl
      rw [this]
      exact legendreExcess_nonneg _ p q
  have hsum : sumFeeFrac (chunkLinearization g oldLin) = sumFeeFrac segFrs := by
    rw [chunkLinearization_sum, sumFeeFrac_perm (hold.1.map g.feeRate), sumFeeFrac_perm hperm,
      (chunkFrs_allPos_sum hg hI).2]
  have hge : (compareChunks segFrs (chunkLinearization g oldLin)).isGe = true := by
    apply compareChunks_isGe_of_legendre _ _ hposC hpos hmono hsum
    intro p q hq
    rw [legendreExcess_perm hperm]
    exact Int.le_trans (hlegOld p q hq) (hL p q hq)
  exact compareChunks_trans_ge _ _ _ hposOutC hpos hposC hdom hge

theorem minimizeLoop_false_budget (st : SpanningForestState) (maxCost : Nat)
    (h : (st.minimizeLoop maxCost).2 = false) : maxCost ≤ (st.minimizeLoop maxCost).1.cost := by
  suffices H : ∀ n (st : SpanningForestState), maxCost - st.cost = n →
      (st.minimizeLoop maxCost).2 = false → maxCost ≤ (st.minimizeLoop maxCost).1.cost from H _ st rfl h
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro st hn h
    rw [SpanningForestState.minimizeLoop] at h ⊢
    by_cases hc : st.cost < maxCost
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at h ⊢
      by_cases hs : st.minimizeStep.2 = true
      · rw [dite_eq_left_of_eq_true (eq_true hs)] at h ⊢
        have hg := minimizeStep_cost_gt st hs
        exact ih _ (by omega) _ rfl h
      · rw [dite_eq_right_of_eq_false (eq_false hs)] at h
        exact absurd h (by simp)
    · rw [dite_eq_right_of_eq_false (eq_false hc)]
      show maxCost ≤ st.cost
      omega

theorem minimize_false_budget (st : SpanningForestState) (maxCost : Nat)
    (h : (st.minimize maxCost).2 = false) : maxCost ≤ (st.minimize maxCost).1.cost := by
  unfold SpanningForestState.minimize at h ⊢
  by_cases hc : st.cost < maxCost
  · rw [ite_eq_left_iff.mpr (fun h' => absurd hc h')] at h ⊢
    by_cases hs : st.startMinimizing.minimizeStep.2 = true
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false] at h ⊢
      exact minimizeLoop_false_budget _ _ h
    · simp only [hs, Bool.not_false, ite_true] at h
      exact absurd h (by simp)
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' hc)]
    show maxCost ≤ st.cost
    omega

theorem linearize_not_optimal_budget (g : DepGraph) (maxCost : Nat) (rngSeed : UInt64)
    (ord : Nat → Nat → Ordering) (oldLin : List Nat) (isTopo : Bool)
    (h : (linearize g maxCost rngSeed ord oldLin isTopo).2.1 = false) :
    maxCost ≤ (linearize g maxCost rngSeed ord oldLin isTopo).2.2 := by
  rw [linearize_eq] at h ⊢
  exact minimize_false_budget _ _ h

end ClusterLinearize
