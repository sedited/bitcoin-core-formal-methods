import ClusterLinearize.SflImprove

open Common

namespace ClusterLinearize

def soCore (st : SpanningForestState) :=
  (st.txParents, st.txChildren, st.activeChildren, st.depTopIdx, st.txChunkIdx, st.txIdxs,
    st.chunkIdxs, st.setInfo, st.reachableUp, st.reachableDown, st.numTx, st.posRange)

theorem soCore_inv {g : DepGraph} {a b : SpanningForestState} (h : soCore a = soCore b)
    (hI : Inv g b) : Inv g a := by
  cases a; cases b
  simp only [soCore, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨hI.txIdxs, hI.posRange, hI.numTx, hI.parents, hI.children, hI.szChunk, hI.szAct, hI.szDep,
    hI.szDepRow, hI.szInfo, hI.szUp, hI.szDown, hI.actEdge, hI.forest, hI.chunk, hI.slotConn,
    hI.chunkSlot, hI.dep, hI.depInj, hI.up, hI.down⟩

theorem soCore_eqs {a b : SpanningForestState} (h : soCore a = soCore b) :
    a.act = b.act ∧ a.slot = b.slot ∧ a.info = b.info ∧ a.depSlot = b.depSlot ∧
    a.chunkIdxs = b.chunkIdxs ∧ a.rate = b.rate ∧ a.chunkFrs = b.chunkFrs := by
  cases a; cases b
  simp only [soCore, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem soCore_topo {g : DepGraph} {a b : SpanningForestState} (h : soCore a = soCore b)
    (hT : StrictTopo g b) : StrictTopo g a := by
  obtain ⟨_, h2, _, _, _, h6, _⟩ := soCore_eqs h
  unfold StrictTopo; rw [h2, h6]; exact hT

theorem soCore_legGe {a b c : SpanningForestState} (h : soCore b = soCore c) (hL : LegGe a c) :
    LegGe a b := legGe_of_frs_eq hL (soCore_eqs h).2.2.2.2.2.2.symm

def soCov (st : SpanningForestState) (L : List Nat) : Prop :=
  ∀ a b, st.act a b → feeRateLt (st.rate a) (st.info (st.depSlot a b)).feerate = true → st.slot a ∈ L

theorem soCore_cov {a b : SpanningForestState} (h : soCore a = soCore b) {L : List Nat}
    (hc : soCov b L) : soCov a L := by
  obtain ⟨h1, h2, h3, h4, _, h6, _⟩ := soCore_eqs h
  unfold soCov; rw [h1, h2, h3, h4, h6]; exact hc

def OptInvSo (g : DepGraph) (st : SpanningForestState) : Prop :=
  Inv g st ∧ StrictTopo g st ∧ QueueOk st ∧ QueueCovers st

theorem so_start {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hT : StrictTopo g st) :
    OptInvSo g st.startOptimizing ∧ soCore st.startOptimizing = soCore st := by
  have hc : soCore st.startOptimizing = soCore st := rfl
  have hp := shuffleList_perm (maskToList st.chunkIdxs) st.rngState
  have hq : st.startOptimizing.suboptimalChunks = (shuffleList (maskToList st.chunkIdxs) st.rngState).1 := rfl
  have hs : st.startOptimizing.suboptimalIdxs = st.chunkIdxs := rfl
  refine ⟨⟨soCore_inv hc hI, soCore_topo hc hT, ⟨?_, ?_⟩, ?_⟩, hc⟩
  · rw [hq]; exact hp.nodup_iff.mpr (maskToList_nodup _)
  · intro s; rw [hq, hs, hp.mem_iff, mem_maskToList_iff]
  · intro a b hab _
    rw [hq, hp.mem_iff, mem_maskToList_iff]
    exact (hI.chunk a (hI.act_inV hg hab).1).2.1

theorem so_pick_loop {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) :
    ∀ (q : List Nat) (sub steps : Nat), q.Nodup → (∀ s, maskHas sub s = true ↔ s ∈ q) → soCov st q →
    soCore (st.pickChunkToOptimizeLoop q sub steps).1 = soCore st ∧
    QueueOk (st.pickChunkToOptimizeLoop q sub steps).1 ∧
    match (st.pickChunkToOptimizeLoop q sub steps).2 with
    | none => (st.pickChunkToOptimizeLoop q sub steps).1.suboptimalChunks = [] ∧ soCov st []
    | some c => st.isChunk c ∧ soCov st (c :: (st.pickChunkToOptimizeLoop q sub steps).1.suboptimalChunks)
  | [], sub, steps, _, hsub, hcov => by
    simp only [SpanningForestState.pickChunkToOptimizeLoop]
    exact ⟨rfl, ⟨List.nodup_nil, fun s => hsub s⟩, trivial, hcov⟩
  | c :: rest, sub, steps, hnd, hsub, hcov => by
    rw [List.nodup_cons] at hnd
    have hsub' : ∀ s, maskHas (maskReset sub c) s = true ↔ s ∈ rest := by
      intro s
      rw [maskHas_maskReset_iff, hsub s, List.mem_cons]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h1.symm h2
        · exact h1
      · intro h; exact ⟨Or.inr h, fun he => hnd.1 (he ▸ h)⟩
    simp only [SpanningForestState.pickChunkToOptimizeLoop]
    by_cases hc : maskHas st.chunkIdxs c = true
    · rw [ite_eq_left hc]
      exact ⟨rfl, ⟨hnd.2, hsub'⟩, hc, hcov⟩
    · rw [ite_eq_right hc]
      refine so_pick_loop hg hI rest _ _ hnd.2 hsub' ?_
      intro a b hab hlt
      rcases List.mem_cons.mp (hcov a b hab hlt) with h | h
      · exact absurd (h ▸ (hI.chunk a (hI.act_inV hg hab).1).2.1) hc
      · exact h
def soInner (st : SpanningForestState) (cfr : FeeFrac) (a : Nat)
    (b : Option (Nat × Nat) × UInt64 × RngState) (d : Nat) : Option (Nat × Nat) × UInt64 × RngState :=
  if feeRateLt cfr (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD d 0) SetInfo.empty).feerate = true then
    if (b.1.isNone || decide ((nextRand64 b.2.2).1 ≥ b.2.1)) = true then
      (some (a, d), (nextRand64 b.2.2).1, (nextRand64 b.2.2).2)
    else (b.1, b.2.1, (nextRand64 b.2.2).2)
  else b

def soOuter (st : SpanningForestState) (cfr : FeeFrac)
    (b : Option (Nat × Nat) × UInt64 × RngState) (a : Nat) : Option (Nat × Nat) × UInt64 × RngState :=
  (maskToList (st.activeChildren.getD a 0)).foldl (soInner st cfr a) b

theorem so_dep_eq (st : SpanningForestState) (cIdx : Nat) : (st.pickDependencyToSplit cIdx).2 =
    ((maskToList (st.info cIdx).transactions).foldl (soOuter st (st.info cIdx).feerate)
      (none, 0, st.rngState)).1 := by
  simp only [SpanningForestState.pickDependencyToSplit, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure]
  rfl

theorem so_dep_core (st : SpanningForestState) (cIdx : Nat) :
    soCore (st.pickDependencyToSplit cIdx).1 = soCore st ∧
    (st.pickDependencyToSplit cIdx).1.suboptimalChunks = st.suboptimalChunks ∧
    (st.pickDependencyToSplit cIdx).1.suboptimalIdxs = st.suboptimalIdxs := ⟨rfl, rfl, rfl⟩

theorem so_foldl_pres {σ γ : Type} (R : σ → Prop) (F : σ → γ → σ) :
    ∀ (L : List γ), (∀ s y, y ∈ L → R s → R (F s y)) → ∀ init, R init → R (L.foldl F init)
  | [], _, _, hi => hi
  | x :: xs, h, init, hi => by
    simp only [List.foldl_cons]
    exact so_foldl_pres R F xs (fun s y hy hs => h s y (List.mem_cons_of_mem x hy) hs) _
      (h init x (List.mem_cons_self ..) hi)

theorem so_foldl_hit {σ γ : Type} (R : σ → Prop) (F : σ → γ → σ) :
    ∀ (L : List γ), (∀ s y, y ∈ L → R s → R (F s y)) → ∀ {x}, x ∈ L → (∀ s, R (F s x)) →
      ∀ init, R (L.foldl F init)
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | y :: ys, h, x, hx, hhit, init => by
    simp only [List.foldl_cons]
    have h' : ∀ s z, z ∈ ys → R s → R (F s z) := fun s z hz hs => h s z (List.mem_cons_of_mem y hz) hs
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact so_foldl_pres R F ys h' _ (hhit init)
    · exact so_foldl_hit R F ys h' hx' hhit _

def soCandOk (st : SpanningForestState) (cIdx : Nat) (o : Option (Nat × Nat)) : Prop :=
  ∀ p c, o = some (p, c) → st.act p c ∧ maskHas (st.info cIdx).transactions p = true ∧
    feeRateLt (st.info cIdx).feerate (st.info (st.depSlot p c)).feerate = true

theorem so_dep_some (st : SpanningForestState) (cIdx : Nat) :
    soCandOk st cIdx (st.pickDependencyToSplit cIdx).2 := by
  rw [so_dep_eq]
  refine so_foldl_pres (fun b : (Option (Nat × Nat) × UInt64 × RngState) => soCandOk st cIdx b.1) _ _ (fun s a ha hs => ?_) _
    (fun p c h => absurd h (by simp))
  refine so_foldl_pres (fun b : (Option (Nat × Nat) × UInt64 × RngState) => soCandOk st cIdx b.1) _ _ (fun s d hd hs' => ?_) _ hs
  unfold soInner
  by_cases h1 : feeRateLt (st.info cIdx).feerate
      (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD d 0) SetInfo.empty).feerate = true
  · rw [ite_eq_left h1]
    by_cases h2 : (s.1.isNone || decide ((nextRand64 s.2.2).1 ≥ s.2.1)) = true
    · rw [ite_eq_left h2]
      intro p c hpc
      simp only [Option.some.injEq, Prod.mk.injEq] at hpc
      obtain ⟨rfl, rfl⟩ := hpc
      exact ⟨(mem_maskToList_iff _ _).mp hd, (mem_maskToList_iff _ _).mp ha, h1⟩
    · rw [ite_eq_right h2]; exact hs'
  · rw [ite_eq_right h1]; exact hs'

theorem so_dep_none (st : SpanningForestState) (cIdx : Nat) {a b : Nat} (hab : st.act a b)
    (ha : maskHas (st.info cIdx).transactions a = true)
    (hlt : feeRateLt (st.info cIdx).feerate (st.info (st.depSlot a b)).feerate = true) :
    (st.pickDependencyToSplit cIdx).2.isSome = true := by
  rw [so_dep_eq]
  have hpres : ∀ (t : Nat) (s : Option (Nat × Nat) × UInt64 × RngState) (d : Nat),
      s.1.isSome = true → (soInner st (st.info cIdx).feerate t s d).1.isSome = true := by
    intro t s d hs
    unfold soInner
    by_cases h1 : feeRateLt (st.info cIdx).feerate
        (st.setInfo.getD ((st.depTopIdx.getD t #[]).getD d 0) SetInfo.empty).feerate = true
    · rw [ite_eq_left h1]
      by_cases h2 : (s.1.isNone || decide ((nextRand64 s.2.2).1 ≥ s.2.1)) = true
      · rw [ite_eq_left h2]; rfl
      · rw [ite_eq_right h2]; exact hs
    · rw [ite_eq_right h1]; exact hs
  refine so_foldl_hit (fun b : (Option (Nat × Nat) × UInt64 × RngState) => b.1.isSome = true) _ _
    (fun s t _ hs => so_foldl_pres (fun b : (Option (Nat × Nat) × UInt64 × RngState) => b.1.isSome = true) _ _ (fun s' d _ h => hpres t s' d h) _ hs)
    ((mem_maskToList_iff _ _).mpr ha) (fun s => ?_) _
  refine so_foldl_hit (fun b : (Option (Nat × Nat) × UInt64 × RngState) => b.1.isSome = true) _ _ (fun s' d _ h => hpres a s' d h)
    ((mem_maskToList_iff _ _).mpr hab) (fun s' => ?_) _
  unfold soInner
  have h1 : feeRateLt (st.info cIdx).feerate
      (st.setInfo.getD ((st.depTopIdx.getD a #[]).getD b 0) SetInfo.empty).feerate = true := hlt
  rw [ite_eq_left h1]
  by_cases h2 : (s'.1.isNone || decide ((nextRand64 s'.2.2).1 ≥ s'.2.1)) = true
  · rw [ite_eq_left h2]; rfl
  · rw [ite_eq_right h2]
    cases hs : s'.1 with
    | none => rw [hs] at h2; exact absurd rfl h2
    | some _ => rfl

theorem so_tops {st : SpanningForestState} (h : soCov st []) : TopsLe st := by
  intro a b hab
  have hn : feeRateLt (st.rate a) (st.info (st.depSlot a b)).feerate = false := by
    cases hc : feeRateLt (st.rate a) (st.info (st.depSlot a b)).feerate with
    | false => rfl
    | true => exact absurd (h a b hab hc) List.not_mem_nil
  unfold feeRateLt at hn
  unfold feeRateLe
  have := of_decide_eq_false hn
  exact decide_eq_true (Int.not_lt.mp this)

theorem so_step {g : DepGraph} (hg : GraphWF g) {st : SpanningForestState} (h : OptInvSo g st) :
    OptInvSo g st.optimizeStep.1 ∧ LegGe st st.optimizeStep.1 ∧
    (st.optimizeStep.2 = false → TopsLe st.optimizeStep.1) := by
  obtain ⟨hI, hT, hQ, hC⟩ := h
  have hp := so_pick_loop hg hI st.suboptimalChunks st.suboptimalIdxs 0 hQ.1 hQ.2 hC
  unfold SpanningForestState.optimizeStep SpanningForestState.pickChunkToOptimize
  rcases h1 : st.pickChunkToOptimizeLoop st.suboptimalChunks st.suboptimalIdxs 0 with ⟨st1, cOpt⟩
  rw [h1] at hp
  obtain ⟨hc1, hQ1, hm⟩ := hp
  have hc1' : soCore { st1 with optSteps := st1.optSteps + 1 } = soCore st := hc1
  cases cOpt with
  | none =>
    obtain ⟨he, hcov⟩ := hm
    have hcov' : soCov { st1 with optSteps := st1.optSteps + 1 } [] := soCore_cov hc1' hcov
    refine ⟨⟨soCore_inv hc1' hI, soCore_topo hc1' hT, hQ1, ?_⟩, soCore_legGe hc1' (legGe_refl st),
      fun _ => so_tops hcov'⟩
    unfold QueueCovers
    show soCov _ st1.suboptimalChunks
    rw [he]; exact hcov'
  | some cIdx =>
    obtain ⟨hch, hcov⟩ := hm
    dsimp only
    generalize hs1 : { st1 with optSteps := st1.optSteps + 1 } = st1' at hc1'
    have hQ1' : QueueOk st1' := by rw [← hs1]; exact hQ1
    have hq1 : st1'.suboptimalChunks = st1.suboptimalChunks := by rw [← hs1]
    have hI1 : Inv g st1' := soCore_inv hc1' hI
    have hcov1 : soCov st1' (cIdx :: st1'.suboptimalChunks) := by
      rw [hq1]; exact soCore_cov hc1' hcov
    have hch1 : st1'.isChunk cIdx := by
      unfold SpanningForestState.isChunk; rw [(soCore_eqs hc1').2.2.2.2.1]; exact hch
    have hsome := so_dep_some st1' cIdx
    have hnone : ∀ a b, st1'.act a b → maskHas (st1'.info cIdx).transactions a = true →
        feeRateLt (st1'.info cIdx).feerate (st1'.info (st1'.depSlot a b)).feerate = true →
        (st1'.pickDependencyToSplit cIdx).2.isSome = true :=
      fun a b hab ha hlt => so_dep_none st1' cIdx hab ha hlt
    obtain ⟨hc2, hq2, hi2⟩ := so_dep_core st1' cIdx
    rcases h2 : st1'.pickDependencyToSplit cIdx with ⟨st2, depOpt⟩
    rw [h2] at hsome hnone hc2 hq2 hi2
    dsimp only at hsome hnone hc2 hq2 hi2
    have hc2' : soCore st2 = soCore st := hc2.trans hc1'
    have hI2 : Inv g st2 := soCore_inv hc2' hI
    have hT2 : StrictTopo g st2 := soCore_topo hc2' hT
    have hQ2 : QueueOk st2 := by unfold QueueOk; rw [hq2, hi2]; exact hQ1'
    have hL2 : LegGe st st2 := soCore_legGe hc2' (legGe_refl st)
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := soCore_eqs hc2
    have hcov2 : soCov st2 (cIdx :: st2.suboptimalChunks) := by
      rw [hq2]; exact soCore_cov hc2 hcov1
    have hslot : ∀ x, maskHas (st2.info cIdx).transactions x = true → st2.slot x = cIdx := by
      intro x hx
      have hch2 : st2.isChunk cIdx := by
        unfold SpanningForestState.isChunk; rw [e5]; exact hch1
      exact (hI2.chunk_mem_slot hg hch2 hx).2
    cases depOpt with
    | none =>
      have hcovQ : soCov st2 st2.suboptimalChunks := by
        intro a b hab hlt
        rcases List.mem_cons.mp (hcov2 a b hab hlt) with hs | hs
        · exfalso
          have haV := (hI2.act_inV hg hab).1
          have hmem : maskHas (st2.info (st2.slot a)).transactions a = true :=
            (hI2.mem_chunk haV a).mpr ⟨haV, Conn.refl a⟩
          rw [hs] at hmem
          have hlt' : feeRateLt (st2.info cIdx).feerate (st2.info (st2.depSlot a b)).feerate = true := by
            have : st2.rate a = (st2.info cIdx).feerate := by
              unfold SpanningForestState.rate; rw [hs]
            rw [← this]; exact hlt
          rw [e1] at hab; rw [e3] at hmem hlt'; rw [e4] at hlt'
          exact absurd (hnone a b hab hmem hlt') (by simp)
        · exact hs
      refine ⟨⟨hI2, hT2, hQ2, hcovQ⟩, hL2, fun hf => ?_⟩
      simp only [Bool.not_eq_false', List.isEmpty_iff] at hf
      rw [hf] at hcovQ
      exact so_tops hcovQ
    | some pc =>
      obtain ⟨p, c⟩ := pc
      obtain ⟨hpc, hpm, hlt⟩ := hsome p c rfl
      rw [← e1] at hpc; rw [← e3] at hpm hlt; rw [← e4] at hlt
      have hsp : st2.slot p = cIdx := hslot p hpm
      have hgt : feeRateLt (st2.rate p) (st2.info (st2.depSlot p c)).feerate = true := by
        unfold SpanningForestState.rate; rw [hsp]; exact hlt
      obtain ⟨hI3, hT3, hL3, hQ3, ⟨extra, hex⟩, hfr⟩ := improve_spec hg hI2 hT2 hQ2 hpc hgt
      refine ⟨⟨hI3, hT3, hQ3, ?_⟩, legGe_trans hL2 hL3, fun hf => absurd hf (by simp)⟩
      intro a b hab hlt3
      by_cases hn : (st2.improve p c).slot a ∈ (st2.improve p c).suboptimalChunks
      · exact hn
      · exfalso
        obtain ⟨hab2, hne, hs3, hr3, hd3⟩ := hfr a b hab hn
        rw [hr3, hd3] at hlt3
        rcases List.mem_cons.mp (hcov2 a b hab2 hlt3) with hs | hs
        · exact hne (hs.trans hsp.symm)
        · apply hn; rw [hs3, hex]; exact List.mem_append_left _ hs

theorem so_loop {g : DepGraph} (hg : GraphWF g) (maxCost : Nat) (st : SpanningForestState)
    (h : OptInvSo g st) :
    OptInvSo g (st.optimizeLoop maxCost).1 ∧ LegGe st (st.optimizeLoop maxCost).1 ∧
    ((st.optimizeLoop maxCost).1.cost < maxCost → TopsLe (st.optimizeLoop maxCost).1) := by
  rw [SpanningForestState.optimizeLoop]
  by_cases hc : st.cost < maxCost
  · rw [dite_eq_left hc]
    obtain ⟨h1, h2, h3⟩ := so_step hg h
    by_cases hb : st.optimizeStep.2 = true
    · rw [ite_eq_left hb]
      have hgt := optimizeStep_cost_gt st
      obtain ⟨r1, r2, r3⟩ := so_loop hg maxCost st.optimizeStep.1 h1
      exact ⟨r1, legGe_trans h2 r2, r3⟩
    · rw [ite_eq_right hb]
      exact ⟨h1, h2, fun _ => h3 (by simpa using hb)⟩
  · rw [dite_eq_right hc]
    exact ⟨h, legGe_refl st, fun h' => absurd h' hc⟩
termination_by maxCost - st.cost
decreasing_by omega

theorem optimize_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hT : StrictTopo g st) (maxCost : Nat) :
    Inv g (st.optimize maxCost).1 ∧ StrictTopo g (st.optimize maxCost).1 ∧
    LegGe st (st.optimize maxCost).1 ∧
    ((st.optimize maxCost).1.cost < maxCost → TopsLe (st.optimize maxCost).1) := by
  unfold SpanningForestState.optimize
  by_cases hc : st.cost < maxCost
  · rw [ite_eq_left hc]
    obtain ⟨h0, hc0⟩ := so_start hg hI hT
    have hL0 : LegGe st st.startOptimizing := soCore_legGe hc0 (legGe_refl st)
    obtain ⟨h1, h2, h3⟩ := so_step hg h0
    by_cases hb : st.startOptimizing.optimizeStep.2 = true
    · rw [ite_eq_right (by simpa using hb)]
      obtain ⟨⟨r1, r2, _, _⟩, r3, r4⟩ := so_loop hg maxCost _ h1
      exact ⟨r1, r2, legGe_trans hL0 (legGe_trans h2 r3), r4⟩
    · rw [ite_eq_left (by simpa using hb)]
      exact ⟨h1.1, h1.2.1, legGe_trans hL0 h2, fun _ => h3 (by simpa using hb)⟩
  · rw [ite_eq_right hc]
    exact ⟨hI, hT, legGe_refl st, fun h' => absurd h' hc⟩

end ClusterLinearize
