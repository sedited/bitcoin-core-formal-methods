import ClusterLinearize.SflAlg

open Common

namespace ClusterLinearize

theorem sr_getD_eq {α : Type} (a : Array α) (i : Nat) (h : i < a.size) (d1 d2 : α) :
    a.getD i d1 = a.getD i d2 := by
  simp [Array.getD_eq_getD_getElem?, h]

theorem sr_slot_eq {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {x : Nat} (hx : inV g x) (d : Nat) : st.txChunkIdx.getD x d = st.slot x := by
  unfold SpanningForestState.slot
  exact sr_getD_eq _ _ (by rw [hI.szChunk]; exact hg.usedLt x hx) _ _

theorem sr_add_empty (x : FeeFrac) : FeeFrac.add x FeeFrac.empty = x := by
  cases x; simp [FeeFrac.add, FeeFrac.empty]

theorem sr_sum_flatMap (l : List Nat) (f : Nat → List Nat) (h : Nat → FeeFrac) :
    sumFeeFrac (l.map (fun s => sumFeeFrac ((f s).map h))) = sumFeeFrac ((l.flatMap f).map h) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_append, sumFeeFrac_append, List.map_cons, sumFeeFrac, ih]

theorem sr_nodup_flatMap {β : Type} (l : List Nat) (f : Nat → List β) (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hd : ∀ a ∈ l, ∀ b ∈ l, ∀ y, y ∈ f a → y ∈ f b → a = b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x (List.mem_cons_self ..), ih hl.2 (fun a ha => hf a (List.mem_cons_of_mem _ ha))
      (fun a ha b hb => hd a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)), ?_⟩
    intro y hy z hz hyz
    subst hyz
    rw [List.mem_flatMap] at hz
    obtain ⟨b, hb, hyb⟩ := hz
    have := hd x (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) y hy hyb
    subst this
    exact hl.1 hb

theorem sr_chunk_mem {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {s : Nat}
    (hs : st.isChunk s) : ∃ x, inV g x ∧ st.slot x = s ∧ maskHas (st.info s).transactions x = true := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot s hs
  exact ⟨x, hx, rfl, (hI.mem_chunk hx x).mpr ⟨hx, Conn.refl x⟩⟩

theorem sr_chunk_fee {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {s : Nat}
    (hs : st.isChunk s) : (st.info s).feerate = maskFee g (st.info s).transactions := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot s hs
  exact (hI.chunk x hx).2.2.2

theorem sr_allPos_mask {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) : AllPos ((maskToList (st.info s).transactions).map g.feeRate) := by
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨y, hy, rfl⟩ := hf
  rw [mem_maskToList_iff] at hy
  exact hg.valid.posSize y (hI.chunk_mem_slot hg hs hy).1

theorem sr_chunk_pos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) : 0 < (st.info s).feerate.size := by
  rw [sr_chunk_fee hI hs]
  unfold maskFee
  obtain ⟨x, _, _, hxm⟩ := sr_chunk_mem hI hs
  apply ChunkLinearize.allPos_sum_pos _ (sr_allPos_mask hg hI hs)
  intro h0
  have : g.feeRate x ∈ (maskToList (st.info s).transactions).map g.feeRate :=
    List.mem_map.mpr ⟨x, (mem_maskToList_iff _ _).mpr hxm, rfl⟩
  rw [h0] at this
  simp at this

theorem chunkFrs_allPos_sum {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st) :
    AllPos st.chunkFrs ∧ sumFeeFrac st.chunkFrs = sumFeeFrac (g.positionsList.map g.feeRate) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    unfold SpanningForestState.chunkFrs at hf
    rw [List.mem_map] at hf
    obtain ⟨s, hs, rfl⟩ := hf
    exact sr_chunk_pos hg hI ((mem_maskToList_iff _ _).mp hs)
  · unfold SpanningForestState.chunkFrs
    have hmap : (maskToList st.chunkIdxs).map (fun s => (st.info s).feerate) =
        (maskToList st.chunkIdxs).map (fun s => sumFeeFrac ((maskToList (st.info s).transactions).map g.feeRate)) := by
      apply List.map_congr_left
      intro s hs
      rw [sr_chunk_fee hI ((mem_maskToList_iff _ _).mp hs)]
      rfl
    rw [hmap, sr_sum_flatMap]
    apply sumFeeFrac_perm'
    apply List.Perm.map
    apply perm_of_nodup_of_mem_iff
    · apply sr_nodup_flatMap _ _ (maskToList_nodup _) (fun a _ => maskToList_nodup _)
      intro a ha b hb y hya hyb
      rw [mem_maskToList_iff] at ha hb hya hyb
      rw [← (hI.chunk_mem_slot hg ha hya).2, ← (hI.chunk_mem_slot hg hb hyb).2]
    · exact maskToList_nodup _
    · intro y
      rw [List.mem_flatMap]
      unfold DepGraph.positionsList
      rw [mem_maskToList_iff]
      constructor
      · rintro ⟨s, hs, hy⟩
        rw [mem_maskToList_iff] at hs hy
        exact (hI.chunk_mem_slot hg hs hy).1
      · intro hy
        refine ⟨st.slot y, (mem_maskToList_iff _ _).mpr (hI.chunk y hy).2.1, ?_⟩
        rw [mem_maskToList_iff]
        exact (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩

def sr_DiagLe (xs cs : List FeeFrac) : Prop :=
  ∀ (hx : AllPos xs) (hc : AllPos cs) (p d : Int) (hd : 0 < d), 0 ≤ p →
    QVal.le (evalDiagram xs hx p d hd) (evalDiagram cs hc p d hd)

theorem sr_merge_group (cs : List FeeFrac) (hcs : AllPos cs) (hm : ChunkLinearize.MonotoneChunks cs) :
    ∀ (n : Nat) (gr L R : List FeeFrac), gr.length ≤ n → gr ≠ [] → AllPos L → AllPos gr → AllPos R →
      sumFeeFrac (L ++ gr ++ R) = sumFeeFrac cs → sr_DiagLe (L ++ gr ++ R) cs →
      sr_DiagLe (L ++ [sumFeeFrac gr] ++ R) cs := by
  intro n
  induction n with
  | zero =>
    intro gr L R hlen hne
    cases gr with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro gr L R hlen hne hL hgr hR hsum hle
    match gr, hne with
    | [x], _ =>
      have : sumFeeFrac [x] = x := sr_add_empty x
      rw [this]; exact hle
    | a :: b :: rest, _ =>
      have ha : 0 < a.size := hgr a (by simp)
      have hb : 0 < b.size := hgr b (by simp)
      have hrest : AllPos rest := fun z hz => hgr z (by simp [hz])
      have hR' : AllPos (rest ++ R) := ChunkLinearize.allPos_append hrest hR
      have heq1 : L ++ a :: b :: rest ++ R = L ++ [a, b] ++ (rest ++ R) := by simp
      rw [heq1] at hsum hle
      have hch := ChunkLinearize.evalDiagram_chord_le_concave L a b (rest ++ R) cs hL ha hb hR' hcs hm hsum
        (fun p d hd hp => hle _ hcs p d hd hp)
      have hab : 0 < (FeeFrac.add a b).size := by simp [FeeFrac.add]; omega
      have hgr' : AllPos (FeeFrac.add a b :: rest) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hab
        · exact hrest z hz
      have hsumeq : sumFeeFrac (FeeFrac.add a b :: rest) = sumFeeFrac (a :: b :: rest) := by
        simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
      have heq2 : L ++ [FeeFrac.add a b] ++ (rest ++ R) = L ++ (FeeFrac.add a b :: rest) ++ R := by simp
      have h2 := ih (FeeFrac.add a b :: rest) L R (by simp at hlen ⊢; omega) (by simp) hL hgr' hR
        (by
          rw [← hsum]
          simp only [List.append_assoc, List.cons_append, sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
          congr 1 <;> omega)
        (by
          rw [← heq2]
          intro hx hc p d hd hp
          exact hch p d hd hp)
      rw [hsumeq] at h2
      exact h2

theorem sr_allPos_flatten (gs : List (List FeeFrac)) (h : ∀ gr ∈ gs, AllPos gr) : AllPos gs.flatten := by
  intro f hf
  rw [List.mem_flatten] at hf
  obtain ⟨gr, hgr, hf⟩ := hf
  exact h gr hgr f hf

theorem sr_merge_groups (cs : List FeeFrac) (hcs : AllPos cs) (hm : ChunkLinearize.MonotoneChunks cs) :
    ∀ (gs : List (List FeeFrac)) (L : List FeeFrac), (∀ gr ∈ gs, gr ≠ [] ∧ AllPos gr) → AllPos L →
      sumFeeFrac (L ++ gs.flatten) = sumFeeFrac cs → sr_DiagLe (L ++ gs.flatten) cs →
      sr_DiagLe (L ++ gs.map sumFeeFrac) cs := by
  intro gs
  induction gs with
  | nil => intro L _ _ _ h; simpa using h
  | cons gr gs ih =>
    intro L hgs hL hsum hle
    have hgr := hgs gr (List.mem_cons_self ..)
    have hgs' : ∀ g' ∈ gs, g' ≠ [] ∧ AllPos g' := fun g' h => hgs g' (List.mem_cons_of_mem _ h)
    have hR : AllPos gs.flatten := sr_allPos_flatten gs (fun g' h => (hgs' g' h).2)
    have heq : L ++ (gr :: gs).flatten = L ++ gr ++ gs.flatten := by simp
    rw [heq] at hsum hle
    have h1 := sr_merge_group cs hcs hm gr.length gr L gs.flatten (Nat.le_refl _) hgr.1 hL hgr.2 hR hsum hle
    have hL' : AllPos (L ++ [sumFeeFrac gr]) := ChunkLinearize.allPos_append hL (by
      intro z hz; simp at hz; subst hz; exact ChunkLinearize.allPos_sum_pos _ hgr.2 hgr.1)
    have h2 := ih (L ++ [sumFeeFrac gr]) hgs' hL'
      (by
        rw [← hsum]
        simp only [sumFeeFrac_append, sumFeeFrac, sr_add_empty])
      h1
    have heq2 : L ++ [sumFeeFrac gr] ++ gs.map sumFeeFrac = L ++ (gr :: gs).map sumFeeFrac := by simp
    rw [← heq2]; exact h2

theorem sr_flatten_dominates (gs : List (List FeeFrac)) (hgs : ∀ gr ∈ gs, gr ≠ [] ∧ AllPos gr) :
    (compareChunks (ChunkLinearize.chunkList gs.flatten) (gs.map sumFeeFrac)).isGe = true := by
  have hx : AllPos gs.flatten := sr_allPos_flatten gs (fun g' h => (hgs g' h).2)
  have hcs := ChunkLinearize.chunkList_allPos _ hx
  have hseg : AllPos (gs.map sumFeeFrac) := by
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨gr, hgr, rfl⟩ := hf
    exact ChunkLinearize.allPos_sum_pos _ (hgs gr hgr).2 (hgs gr hgr).1
  rw [compareChunks_isGe_iff _ _ hcs hseg]
  have h := sr_merge_groups _ hcs (ChunkLinearize.chunkList_monotone _) gs [] hgs (fun _ h => by simp at h)
    (by simp [ChunkLinearize.chunkList_sum])
    (by
      intro hx' hc p d hd hp
      exact ChunkLinearize.evalDiagram_chunkList_ge_raw _ hx p d hd hp)
  intro p d hd hp
  exact h hseg hcs p d hd hp

theorem sr_snd_nodup (segs : List (List Nat × Nat)) (hnd : (segs.map Prod.fst).flatten.Nodup)
    (hne : ∀ e ∈ segs, ∃ y, y ∈ e.1)
    (hsame : ∀ e ∈ segs, ∀ e' ∈ segs, e.2 = e'.2 → ∀ y, y ∈ e.1 → y ∈ e'.1) :
    (segs.map Prod.snd).Nodup := by
  induction segs with
  | nil => simp
  | cons e rest ih =>
    rw [List.map_cons, List.flatten_cons, List.nodup_append] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2.1 (fun e' h => hne e' (List.mem_cons_of_mem _ h))
      (fun a ha b hb => hsame a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨e', he', heq⟩ := hmem
    obtain ⟨y, hy⟩ := hne e (List.mem_cons_self ..)
    have hy' := hsame e (List.mem_cons_self ..) e' (List.mem_cons_of_mem _ he') heq.symm y hy
    exact hnd.2.2 y hy y (List.mem_flatten.mpr ⟨e'.1, List.mem_map.mpr ⟨e', he', rfl⟩, hy'⟩) rfl

theorem sr_segs {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (ord : Nat → Nat → Ordering) :
    ∃ segs : List (List Nat × Nat),
      st.getLinearization g ord = (segs.map Prod.fst).flatten ∧
      (∀ e ∈ segs, st.isChunk e.2 ∧ (∀ y, y ∈ e.1 ↔ maskHas (st.info e.2).transactions y = true) ∧
        (st.info e.2).feerate = sumFeeFrac (e.1.map g.feeRate) ∧ e.1 ≠ [] ∧ AllPos (e.1.map g.feeRate)) ∧
      ChunkLinearize.MonotoneChunks (segs.map (fun e => (st.info e.2).feerate)) ∧
      (segs.map Prod.snd).Perm (maskToList st.chunkIdxs) := by
  have hc1 : ∀ x, maskHas g.used x = true →
      maskHas st.chunkIdxs (st.txChunkIdx.getD x st.numTx) = true ∧
      maskHas (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).transactions x = true := by
    intro x hx
    rw [sr_slot_eq hg hI hx]
    exact ⟨(hI.chunk x hx).2.1, (hI.mem_chunk hx x).mpr ⟨hx, Conn.refl x⟩⟩
  have hc2 : ∀ s, maskHas st.chunkIdxs s = true → ∀ y,
      maskHas (st.setInfo.getD s SetInfo.empty).transactions y = true →
      maskHas g.used y = true ∧ st.txChunkIdx.getD y st.numTx = s := by
    intro s hs y hy
    have h := hI.chunk_mem_slot hg hs hy
    exact ⟨h.1, by rw [sr_slot_eq hg hI h.1]; exact h.2⟩
  have hc3 : ∀ s, maskHas st.chunkIdxs s = true →
      ∃ y, maskHas (st.setInfo.getD s SetInfo.empty).transactions y = true := by
    intro s hs
    obtain ⟨x, _, _, hx⟩ := sr_chunk_mem hI hs
    exact ⟨x, hx⟩
  have hc4 : ∀ s, maskHas st.chunkIdxs s = true → 0 < (st.setInfo.getD s SetInfo.empty).feerate.size :=
    fun s hs => sr_chunk_pos hg hI hs
  have htopo : ∃ rank : Nat → Nat, ∀ x y, maskHas g.used x = true → maskHas g.used y = true →
      maskHas (g.getReducedParents y) x = true →
      st.txChunkIdx.getD x st.numTx ≠ st.txChunkIdx.getD y st.numTx →
      rank (st.txChunkIdx.getD x st.numTx) < rank (st.txChunkIdx.getD y st.numTx) ∧
      feeRateLe (st.setInfo.getD (st.txChunkIdx.getD y st.numTx) SetInfo.empty).feerate
        (st.setInfo.getD (st.txChunkIdx.getD x st.numTx) SetInfo.empty).feerate = true := by
    obtain ⟨rank, hr⟩ := hR
    refine ⟨rank, ?_⟩
    intro x y hx hy hxy hne
    rw [sr_slot_eq hg hI hx, sr_slot_eq hg hI hy] at hne ⊢
    exact hr x y ⟨hy, hxy⟩ hne
  obtain ⟨segs, hlin, hsegs, hmono⟩ := getLinearization_chunks g ord st hg.valid hc1 hc2 hc3 hc4 htopo
  have hperm := getLinearization_perm g ord st hg.valid
  rw [hlin] at hperm
  have hnd : (segs.map Prod.fst).flatten.Nodup := hperm.nodup_iff.mpr (maskToList_nodup _)
  have hnd1 : ∀ e ∈ segs, e.1.Nodup := fun e he =>
    hnd.sublist (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hseg : ∀ e ∈ segs, st.isChunk e.2 ∧ (∀ y, y ∈ e.1 ↔ maskHas (st.info e.2).transactions y = true) ∧
      (st.info e.2).feerate = sumFeeFrac (e.1.map g.feeRate) ∧ e.1 ≠ [] ∧ AllPos (e.1.map g.feeRate) := by
    intro e he
    obtain ⟨hch, hmem⟩ := hsegs e he
    refine ⟨hch, hmem, ?_, ?_, ?_⟩
    · rw [sr_chunk_fee hI hch]
      unfold maskFee
      exact sumFeeFrac_perm' ((maskToList_perm_of_mem_iff (hnd1 e he) (fun y => (hmem y).symm)).map _)
    · obtain ⟨x, _, _, hx⟩ := sr_chunk_mem hI hch
      intro h0
      have := (hmem x).mpr hx
      rw [h0] at this
      simp at this
    · intro f hf
      rw [List.mem_map] at hf
      obtain ⟨y, hy, rfl⟩ := hf
      exact hg.valid.posSize y (hI.chunk_mem_slot hg hch ((hmem y).mp hy)).1
  refine ⟨segs, hlin, hseg, hmono, ?_⟩
  apply perm_of_nodup_of_mem_iff
  · apply sr_snd_nodup segs hnd
    · intro e he
      obtain ⟨x, _, _, hx⟩ := sr_chunk_mem hI (hseg e he).1
      exact ⟨x, ((hseg e he).2.1 x).mpr hx⟩
    · intro e he e' he' h12 y hy
      rw [(hseg e' he').2.1, ← h12]
      exact ((hseg e he).2.1 y).mp hy
  · exact maskToList_nodup _
  · intro s
    rw [mem_maskToList_iff, List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (hseg e he).1
    · intro hs
      obtain ⟨x, hxV, hxs, _⟩ := sr_chunk_mem hI hs
      have hxl : x ∈ (segs.map Prod.fst).flatten :=
        hperm.symm.subset ((mem_maskToList_iff _ _).mpr hxV)
      rw [List.mem_flatten] at hxl
      obtain ⟨l, hl, hxl⟩ := hxl
      rw [List.mem_map] at hl
      obtain ⟨e, he, rfl⟩ := hl
      refine ⟨e, he, ?_⟩
      have h := hI.chunk_mem_slot hg (hseg e he).1 (((hseg e he).2.1 x).mp hxl)
      rw [← h.2, hxs]

theorem sr_dominates_segs {g : DepGraph} (out : List Nat) (segs : List (List Nat × Nat))
    (frs : List FeeFrac) (hlin : out = (segs.map Prod.fst).flatten)
    (hseg : ∀ e ∈ segs, e.1 ≠ [] ∧ AllPos (e.1.map g.feeRate))
    (hfrs : frs = segs.map (fun e => sumFeeFrac (e.1.map g.feeRate))) :
    (compareChunks (chunkLinearization g out) frs).isGe = true := by
  have h := sr_flatten_dominates (segs.map (fun e => e.1.map g.feeRate)) (by
    intro gr hgr
    rw [List.mem_map] at hgr
    obtain ⟨e, he, rfl⟩ := hgr
    refine ⟨?_, (hseg e he).2⟩
    intro h0
    exact (hseg e he).1 (List.map_eq_nil_iff.mp h0))
  have e1 : chunkLinearization g out = ChunkLinearize.chunkList (segs.map (fun e => e.1.map g.feeRate)).flatten := by
    show ChunkLinearize.chunkList (out.map g.feeRate) = _
    rw [hlin, List.map_flatten, List.map_map]
    rfl
  rw [e1, hfrs]
  rw [List.map_map] at h
  exact h

theorem output_dominates {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (ord : Nat → Nat → Ordering) :
    ∃ segFrs : List FeeFrac, segFrs.Perm st.chunkFrs ∧ Common.ChunkLinearize.MonotoneChunks segFrs ∧
      AllPos segFrs ∧
      (compareChunks (chunkLinearization g (st.getLinearization g ord)) segFrs).isGe = true := by
  obtain ⟨segs, hlin, hseg, hmono, hsnd⟩ := sr_segs hg hI hR ord
  refine ⟨segs.map (fun e => (st.info e.2).feerate), ?_, hmono, ?_, ?_⟩
  · have : segs.map (fun e => (st.info e.2).feerate) = (segs.map Prod.snd).map (fun s => (st.info s).feerate) := by
      rw [List.map_map]; rfl
    rw [this]
    exact hsnd.map _
  · intro f hf
    rw [List.mem_map] at hf
    obtain ⟨e, he, rfl⟩ := hf
    exact sr_chunk_pos hg hI (hseg e he).1
  · apply sr_dominates_segs _ segs _ hlin (fun e he => ⟨(hseg e he).2.2.2.1, (hseg e he).2.2.2.2⟩)
    apply List.map_congr_left
    intro e he
    exact (hseg e he).2.2.1

theorem sr_int_perm_sum {a b : List Int} (hp : a.Perm b) : a.sum = b.sum := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

open Classical in
theorem sr_wsum_eq (U L : List Nat) (P : Nat → Prop) (w : Nat → Int) (hU : U.Nodup) (hL : L.Nodup)
    (h : ∀ y, (y ∈ U ∧ P y) ↔ y ∈ L) : wsum U P w = (L.map w).sum := by
  unfold wsum
  apply sr_int_perm_sum
  apply List.Perm.map
  apply perm_of_nodup_of_mem_iff (hU.filter _) hL
  intro y
  rw [List.mem_filter, decide_eq_true_iff]
  exact h y

theorem sr_lin (g : DepGraph) (F : FeeFrac) (l : List Nat) :
    (l.map (fun y => (g.feeRate y).fee * F.size - F.fee * (g.feeRate y).size)).sum =
      (sumFeeFrac (l.map g.feeRate)).fee * F.size - F.fee * (sumFeeFrac (l.map g.feeRate)).size := by
  induction l with
  | nil => simp [sumFeeFrac, FeeFrac.empty]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, sumFeeFrac, FeeFrac.add]
    rw [Int.add_mul, Int.mul_add]
    omega

theorem sr_conn_restrict {E' : Nat → Nat → Prop} {P : Nat → Prop}
    (hcl : ∀ a b, E' a b → (P a ↔ P b)) {x y : Nat} (hx : P x) (h : Conn E' x y) :
    Conn (fun a b => E' a b ∧ P a ∧ P b) x y ∧ P y := by
  induction h with
  | refl => exact ⟨Conn.refl _, hx⟩
  | fwd _ he ih => exact ⟨Conn.fwd ih.1 ⟨he, ih.2, (hcl _ _ he).mp ih.2⟩, (hcl _ _ he).mp ih.2⟩
  | bwd _ he ih => exact ⟨Conn.bwd ih.1 ⟨he, (hcl _ _ he).mpr ih.2, ih.2⟩, (hcl _ _ he).mpr ih.2⟩

theorem sr_mem_T {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s y : Nat} (hs : st.isChunk s) (hy : inV g y) :
    maskHas (st.info s).transactions y = true ↔ st.slot y = s := by
  constructor
  · intro h; exact (hI.chunk_mem_slot hg hs h).2
  · intro h; rw [← h]; exact (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩

theorem sr_chunkOptimal {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hO : TopsLe st) (C : List Nat) (s : Nat) (hs : st.isChunk s) (hC : C.Nodup)
    (hmem : ∀ y, y ∈ C ↔ maskHas (st.info s).transactions y = true)
    (hfee : (st.info s).feerate = sumFeeFrac (C.map g.feeRate)) :
    ChunkOptimal g C := by
  intro sub hsubnd hsub hcl
  let F := (st.info s).feerate
  let w : Nat → Int := fun y => (g.feeRate y).fee * F.size - F.fee * (g.feeRate y).size
  have hU : ∀ y, y ∈ C → inV g y ∧ st.slot y = s := fun y hy => hI.chunk_mem_slot hg hs ((hmem y).mp hy)
  have hUiff : ∀ y, inV g y → (y ∈ C ↔ st.slot y = s) := fun y hy => by
    rw [hmem]; exact sr_mem_T hg hI hs hy
  have hclAct : ∀ a b, st.act a b → (a ∈ C ↔ b ∈ C) := by
    intro a b hab
    have ⟨ha, hb⟩ := hI.act_inV hg hab
    rw [hUiff a ha, hUiff b hb, hI.slotConn a b ha hb (Conn.edge hab)]
  let E : Nat → Nat → Prop := fun a b => st.act a b ∧ a ∈ C ∧ b ∈ C
  obtain ⟨r, hrV, hrs, hrT⟩ := sr_chunk_mem hI hs
  have hrC : r ∈ C := (hmem r).mpr hrT
  have hconnE : ∀ y, y ∈ C → Conn E r y := by
    intro y hy
    have hyT := (hmem y).mp hy
    rw [← hrs] at hyT
    have hc := ((hI.mem_chunk hrV y).mp hyT).2
    exact (sr_conn_restrict hclAct hrC hc).1
  have hEU : ∀ a b, E a b → a ∈ C ∧ b ∈ C := fun a b h => h.2
  have hF : Forest E := forest_mono hI.forest (fun a b h => h.1)
  have key := forest_closed_excess_le C hC E hEU hF w r hrC (fun y => y ∈ sub)
    (fun y hy => hconnE y (hsub y hy))
    (by
      intro a b hab hb
      exact hcl b hb a (redpar_anc hg (hI.actEdge a b hab.1)) hab.2.1)
    (by
      intro a b hab _
      have hd := hI.dep a b hab.1
      have heq : wsum C (fun y => Conn (edgeMinus E a b) a y) w =
          ((maskToList (st.info (st.depSlot a b)).transactions).map w).sum := by
        apply sr_wsum_eq _ _ _ _ hC (maskToList_nodup _)
        intro y
        rw [mem_maskToList_iff, hd.2.2.1]
        constructor
        · rintro ⟨hy, hc⟩
          exact ⟨(hU y hy).1, Conn.mono (fun u v h => ⟨h.1.1, h.2⟩) hc⟩
        · rintro ⟨hy, hc⟩
          have hr := sr_conn_restrict (P := fun y => y ∈ C) (fun u v h => hclAct u v h.1) hab.2.1 hc
          exact ⟨hr.2, Conn.mono (fun u v h => ⟨⟨h.1.1, h.2.1, h.2.2⟩, h.1.2⟩) hr.1⟩
      rw [heq, sr_lin]
      have ht := hO a b hab.1
      unfold SpanningForestState.rate at ht
      rw [(hU a hab.2.1).2, hd.2.2.2] at ht
      unfold maskFee at ht
      simp only [feeRateLe, decide_eq_true_eq] at ht
      exact Int.sub_nonpos_of_le ht)
    (by
      rw [sr_wsum_eq C C _ w hC hC (fun y => ⟨fun h => h.1, fun h => ⟨h, hconnE y h⟩⟩), sr_lin]
      show (sumFeeFrac (C.map g.feeRate)).fee * F.size - F.fee * (sumFeeFrac (C.map g.feeRate)).size = 0
      have : F = sumFeeFrac (C.map g.feeRate) := hfee
      rw [← this, Int.mul_comm F.fee F.size]
      omega)
  rw [sr_wsum_eq C sub _ w hC hsubnd (fun y => ⟨fun h => h.2, fun h => ⟨hsub y h, h⟩⟩), sr_lin] at key
  rw [← hfee]
  simp only [feeRateLe, decide_eq_true_eq]
  exact Int.le_of_sub_nonpos key

theorem sr_allPos_lin {g : DepGraph} (hg : GraphWF g) (l : List Nat) (hl : l.Perm g.positionsList) :
    AllPos (l.map g.feeRate) := by
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨x, hx, rfl⟩ := hf
  exact hg.valid.posSize x ((mem_maskToList_iff _ _).mp (hl.subset hx))

theorem output_optimal {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    (hR : RankTopo g st) (hO : TopsLe st) (ord : Nat → Nat → Ordering)
    (other : List Nat) (hpermO : other.Perm g.positionsList)
    (htopoO : ∀ pre x suf, other = pre ++ x :: suf → ∀ a, maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre) :
    (compareChunks (chunkLinearization g (st.getLinearization g ord)) (chunkLinearization g other)).isGe = true := by
  obtain ⟨segs, hlin, hseg, hmono, _⟩ := sr_segs hg hI hR ord
  have hperm := getLinearization_perm g ord st hg.valid
  have hfrs : (segs.map Prod.fst).map (fun c => sumFeeFrac (c.map g.feeRate)) =
      segs.map (fun e => (st.info e.2).feerate) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro e he
    exact ((hseg e he).2.2.1).symm
  have hopt : LinearizationOptimalChunks g (segs.map Prod.fst) := by
    refine ⟨hlin ▸ hperm, ?_, ?_, ?_⟩
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨e, he, rfl⟩ := hc
      exact (hseg e he).2.2.2.1
    · rw [hfrs]; exact hmono
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨e, he, rfl⟩ := hc
      have hnd : (segs.map Prod.fst).flatten.Nodup := (hlin ▸ hperm).nodup_iff.mpr (maskToList_nodup _)
      exact sr_chunkOptimal hg hI hO e.1 e.2 (hseg e he).1
        (hnd.sublist (List.sublist_flatten_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)))
        (hseg e he).2.1 (hseg e he).2.2.1
  have h1 := optimal_chunks_dominate_all_topo g (segs.map Prod.fst) hg.valid.posSize (maskToList_nodup _)
    (fun i => mem_maskToList_iff _ _) hopt other hpermO htopoO
  have h2 := sr_dominates_segs (g := g) _ segs ((segs.map Prod.fst).map (fun c => sumFeeFrac (c.map g.feeRate))) hlin
    (fun e he => ⟨(hseg e he).2.2.2.1, (hseg e he).2.2.2.2⟩) (by rw [List.map_map]; rfl)
  have hp0 : AllPos (chunkLinearization g (st.getLinearization g ord)) :=
    ChunkLinearize.chunkList_allPos _ (sr_allPos_lin hg _ hperm)
  have hp2 : AllPos (chunkLinearization g other) :=
    ChunkLinearize.chunkList_allPos _ (sr_allPos_lin hg _ hpermO)
  have hp1 : AllPos ((segs.map Prod.fst).map (fun c => sumFeeFrac (c.map g.feeRate))) := by
    rw [hfrs]
    intro f hf
    rw [List.mem_map] at hf
    obtain ⟨e, he, rfl⟩ := hf
    exact sr_chunk_pos hg hI (hseg e he).1
  exact compareChunks_trans_ge _ _ _ hp0 hp1 hp2 h2 h1

end ClusterLinearize
