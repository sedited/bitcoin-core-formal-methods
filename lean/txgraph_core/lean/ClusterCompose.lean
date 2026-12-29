import ClusterLinearize
import Linearize
import Stateful

open Common
open Common.ChunkLinearize (MonotoneChunks)

namespace TxGraph

/-! ### 1. Exact bitmask bridge between `TxGraph.Mask128` and `ClusterLinearize` `Nat` masks -/

def Mask128.toNat (m : Mask128) : Nat :=
  m.lo.toNat ||| (m.hi.toNat <<< 64) ||| (m.ext <<< 128)

private theorem u64_toNat_testBit_eq_getLsbD (w : UInt64) (i : Nat) :
    w.toNat.testBit i = w.toBitVec.getLsbD i := by
  rfl

private theorem u64_toNat_testBit_ge (w : UInt64) (i : Nat) (hi : 64 ≤ i) :
    w.toNat.testBit i = false := by
  have hlt : w.toNat < 2 ^ i :=
    Nat.lt_of_lt_of_le w.toBitVec.isLt (Nat.pow_le_pow_right (by omega) hi)
  exact Nat.testBit_lt_two_pow hlt

theorem Mask128.maskHas_toNat (m : Mask128) (i : Nat) :
    ClusterLinearize.maskHas m.toNat i = m.test i := by
  rw [ClusterLinearize.maskHas_eq_testBit]
  unfold Mask128.toNat Mask128.test
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hi1 : i < 64
  · have hge1 : ¬ 64 ≤ i := by omega
    have hge2 : ¬ 128 ≤ i := by omega
    simp only [hi1, hge1, hge2, ↓reduceIte, decide_false, Bool.false_and, Bool.or_false,
      u64_test_eq_getLsbD _ i hi1, u64_toNat_testBit_eq_getLsbD]
  · by_cases hi2 : i < 128
    · have hge1 : 64 ≤ i := by omega
      have hge2 : ¬ 128 ≤ i := by omega
      have hlo : m.lo.toNat.testBit i = false := u64_toNat_testBit_ge m.lo i hge1
      simp only [hi1, hi2, hge1, hge2, ↓reduceIte, hlo, decide_true, decide_false,
        Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false,
        u64_test_eq_getLsbD _ (i - 64) (by omega), u64_toNat_testBit_eq_getLsbD]
    · have hge1 : 64 ≤ i := by omega
      have hge2 : 128 ≤ i := by omega
      have hlo : m.lo.toNat.testBit i = false := u64_toNat_testBit_ge m.lo i hge1
      have hhi : m.hi.toNat.testBit (i - 64) = false := u64_toNat_testBit_ge m.hi (i - 64) (by omega)
      simp only [hi1, hi2, hge1, hge2, ↓reduceIte, hlo, hhi, decide_true, Bool.true_and,
        Bool.false_or]
      split
      · rename_i h0
        simp only [beq_iff_eq] at h0
        rw [h0]
        simp
      · rfl

theorem Mask128.toNat_empty : Mask128.empty.toNat = 0 := by
  apply ClusterLinearize.mask_ext
  intro i
  rw [Mask128.maskHas_toNat, Mask128.test_empty, ClusterLinearize.maskHas_zero]

theorem Mask128.toNat_set (m : Mask128) (k : Nat) :
    (m.set k).toNat = ClusterLinearize.maskSet m.toNat k := by
  apply ClusterLinearize.mask_ext
  intro i
  rw [Mask128.maskHas_toNat, Mask128.test_set, ClusterLinearize.maskHas_maskSet,
    Mask128.maskHas_toNat]
  by_cases h : i = k
  · subst h; simp
  · have h' : k ≠ i := fun heq => h heq.symm
    simp [h, h']

theorem Mask128.toNat_and (a b : Mask128) :
    (a.and b).toNat = (a.toNat &&& b.toNat) := by
  apply ClusterLinearize.mask_ext
  intro i
  rw [Mask128.maskHas_toNat, Mask128.test_and, ClusterLinearize.maskHas_and,
    Mask128.maskHas_toNat, Mask128.maskHas_toNat]

theorem Mask128.isSubsetOf_eq_and (a b : Mask128) :
    a.isSubsetOf b = true ↔ a.and b = a := by
  unfold Mask128.isSubsetOf Mask128.and
  cases a with
  | mk alo ahi aext =>
    cases b with
    | mk blo bhi bext =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Mask128.mk.injEq]
      constructor
      · rintro ⟨⟨hlo, hhi⟩, hext⟩
        refine ⟨hlo, hhi, ?_⟩
        by_cases ha0 : aext = 0
        · simp [ha0]
        · rcases hext with h0 | hand
          · exact absurd h0 ha0
          · by_cases hb0 : bext = 0
            · rw [hb0, Nat.and_zero] at hand
              exact absurd hand.symm ha0
            · simp [ha0, hb0, hand]
      · rintro ⟨hlo, hhi, hext⟩
        refine ⟨⟨hlo, hhi⟩, ?_⟩
        by_cases ha0 : aext = 0
        · exact Or.inl ha0
        · by_cases hb0 : bext = 0
          · simp [ha0, hb0] at hext
            exact Or.inl hext.symm
          · simp [ha0, hb0] at hext
            exact Or.inr hext

theorem Mask128.isSubsetOf_iff (a b : Mask128) :
    a.isSubsetOf b = true ↔ ∀ i, a.test i = true → b.test i = true := by
  rw [Mask128.isSubsetOf_eq_and]
  constructor
  · intro heq i ha
    have h := congrArg (fun m : Mask128 => m.test i) heq
    rw [Mask128.test_and, ha, Bool.true_and] at h
    exact h
  · intro hall
    apply Mask128.eq_of_test_eq
    intro i
    rw [Mask128.test_and]
    cases ha : a.test i
    · rfl
    · simp [hall i ha]

/-! ### 2. Direct bridge between `TxGraph.DepGraph` and `ClusterLinearize.DepGraph` -/

def DepGraph.toClusterDepGraph (g : TxGraph.DepGraph)
    (used : Nat := ClusterLinearize.maskFill g.fees.size) : ClusterLinearize.DepGraph :=
  ⟨g.fees, g.anc, g.desc, used⟩

theorem depGraph_toCluster_toGraphOps (g : TxGraph.DepGraph) (used : Nat) :
    (g.toClusterDepGraph used).toGraphOps = g.toGraphOps := rfl

theorem depGraph_chunkLinearization_eq (g : TxGraph.DepGraph) (used : Nat) (lin : List Nat) :
    TxGraph.chunkLinearization g lin = ClusterLinearize.chunkLinearization (g.toClusterDepGraph used) lin := rfl

theorem depGraph_postLinearize_eq (g : TxGraph.DepGraph) (used : Nat) (lin : List Nat) :
    TxGraph.postLinearize g lin = ClusterLinearize.postLinearize (g.toClusterDepGraph used) lin := rfl

theorem depGraph_topoValid_iff (g : TxGraph.DepGraph) (used : Nat) (lin : List Nat) :
    TxGraph.TopoValid g lin ↔ ClusterLinearize.TopoValid (g.toClusterDepGraph used) lin := Iff.rfl

theorem depGraph_optimal_chunks_dominate_all_topo (g : TxGraph.DepGraph) (used : Nat)
    (chunks : List (List Nat))
    (hposG : ∀ i, ClusterLinearize.maskHas used i = true → 0 < (g.feeRate i).size)
    (hopt : ClusterLinearize.LinearizationOptimalChunks (g.toClusterDepGraph used) chunks)
    (other : List Nat)
    (hother : ClusterLinearize.TopoPerm (g.toClusterDepGraph used) other) :
    (compareChunks (chunks.map (fun c => sumFeeFrac (c.map g.feeRate)))
      (TxGraph.chunkLinearization g other)).isGe = true :=
  ClusterLinearize.optimal_chunks_dominate_all_topo (g.toClusterDepGraph used) chunks
    hposG (ClusterLinearize.maskToList_nodup used) (ClusterLinearize.mem_maskToList_iff used)
    hopt other hother.1 hother.2

theorem depGraph_optimal_chunks_unique_diagram (g : TxGraph.DepGraph) (used : Nat)
    (c1 c2 : List (List Nat))
    (hposG : ∀ i, ClusterLinearize.maskHas used i = true → 0 < (g.feeRate i).size)
    (hopt1 : ClusterLinearize.LinearizationOptimalChunks (g.toClusterDepGraph used) c1)
    (hopt2 : ClusterLinearize.LinearizationOptimalChunks (g.toClusterDepGraph used) c2)
    (htopo1 : ∀ pre x suf, c1.flatten = pre ++ x :: suf →
      ∀ a, ClusterLinearize.maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre)
    (htopo2 : ∀ pre x suf, c2.flatten = pre ++ x :: suf →
      ∀ a, ClusterLinearize.maskHas (g.ancestors x) a = true → a = x ∨ a ∈ pre)
    (hch1 : TxGraph.chunkLinearization g c1.flatten = c1.map (fun c => sumFeeFrac (c.map g.feeRate)))
    (hch2 : TxGraph.chunkLinearization g c2.flatten = c2.map (fun c => sumFeeFrac (c.map g.feeRate))) :
    compareChunks (c1.map (fun c => sumFeeFrac (c.map g.feeRate)))
      (c2.map (fun c => sumFeeFrac (c.map g.feeRate))) = .eq :=
  ClusterLinearize.optimal_chunks_unique_diagram (g.toClusterDepGraph used) c1 c2
    hposG (ClusterLinearize.maskToList_nodup used) (ClusterLinearize.mem_maskToList_iff used)
    hopt1 hopt2 htopo1 htopo2 hch1 hch2

/-! ### 3. Exact bridge between `TxGraph.LevelState` clusters and `ClusterLinearize.DepGraph` -/

def LevelState.allMask (g : LevelState) : Mask128 :=
  g.txs.foldl (fun acc n => acc.set n.id) Mask128.empty

def LevelState.maxIdPlusOne (g : LevelState) : Nat :=
  g.txs.foldl (fun acc n => max acc (n.id + 1)) 0

def LevelState.toClusterDepGraph (g : LevelState) (sub : Mask128) : ClusterLinearize.DepGraph :=
  let bound := g.maxIdPlusOne
  { fees := Array.ofFn (n := bound) (fun i => g.feeOf i.val)
    anc := Array.ofFn (n := bound) (fun i => ((g.ancMask i.val).and sub).toNat)
    desc := Array.ofFn (n := bound) (fun i => ((g.descMask i.val).and sub).toNat)
    used := (g.allMask.and sub).toNat }

def LevelState.clusterDepGraph (g : LevelState) (id : Nat) : ClusterLinearize.DepGraph :=
  g.toClusterDepGraph (g.clusterMask id)

def LevelState.chunkLin (g : LevelState) (lin : List Nat) : List (Mask128 × FeeFrac) :=
  chunkWithMask (lin.map (fun tx => (Mask128.singleton tx, g.feeOf tx)))

private theorem foldl_set_test (xs : List TxNode) (init : Mask128) (k : Nat) :
    (xs.foldl (fun acc n => acc.set n.id) init).test k =
      (init.test k || decide (∃ n ∈ xs, n.id = k)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih, Mask128.test_set, List.mem_cons]
    by_cases hk : k = x.id
    · subst hk
      have hex : ∃ n, (n = x ∨ n ∈ rest) ∧ n.id = x.id := ⟨x, Or.inl rfl, rfl⟩
      simp [hex]
    · have hne : ∀ n, (n = x ∨ n ∈ rest) ∧ n.id = k ↔ n ∈ rest ∧ n.id = k := by
        intro n
        constructor
        · rintro ⟨rfl | hr, hid⟩
          · exact absurd hid.symm hk
          · exact ⟨hr, hid⟩
        · rintro ⟨hr, hid⟩
          exact ⟨Or.inr hr, hid⟩
      have hexIff : (∃ n, (n = x ∨ n ∈ rest) ∧ n.id = k) ↔ (∃ n ∈ rest, n.id = k) := by
        constructor
        · rintro ⟨n, hn⟩; exact ⟨n, (hne n).mp hn⟩
        · rintro ⟨n, hn⟩; exact ⟨n, (hne n).mpr hn⟩
      simp [hk, hexIff]

theorem LevelState.test_allMask_iff (g : LevelState) (k : Nat) :
    g.allMask.test k = true ↔ ∃ n ∈ g.txs, n.id = k := by
  unfold LevelState.allMask
  rw [foldl_set_test, Mask128.test_empty, Bool.false_or, decide_eq_true_eq]

private theorem foldl_max_ge_init (xs : List TxNode) (init : Nat) :
    init ≤ xs.foldl (fun acc n => max acc (n.id + 1)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (Nat.le_max_left init (x.id + 1)) (ih (max init (x.id + 1)))

private theorem foldl_max_ge_mem (xs : List TxNode) (init : Nat) {n : TxNode} (hn : n ∈ xs) :
    n.id + 1 ≤ xs.foldl (fun acc x => max acc (x.id + 1)) init := by
  induction xs generalizing init with
  | nil => cases hn
  | cons x rest ih =>
    simp only [List.foldl_cons]
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hr
    · exact Nat.le_trans (Nat.le_max_right init (n.id + 1)) (foldl_max_ge_init rest _)
    · exact ih (max init (x.id + 1)) hr

theorem LevelState.lt_maxIdPlusOne (g : LevelState) {n : TxNode} (hn : n ∈ g.txs) :
    n.id < g.maxIdPlusOne := by
  unfold LevelState.maxIdPlusOne
  have h := foldl_max_ge_mem g.txs 0 hn
  omega

theorem LevelState.findNode_eq_some_of_mem (g : LevelState)
    (hnd : (g.txs.map TxNode.id).Nodup) {n : TxNode} (hn : n ∈ g.txs) :
    g.findNode n.id = some n := by
  cases g with
  | mk txs =>
    unfold LevelState.findNode
    dsimp only at hnd hn ⊢
    induction txs with
    | nil => cases hn
    | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hn
      simp only [List.find?_cons]
      rcases hn with rfl | hr
      · simp
      · have hne : x.id ≠ n.id := by
          intro heq
          exact hnd.1 (List.mem_map.mpr ⟨n, hr, heq.symm⟩)
        have hbeq : (x.id == n.id) = false := beq_false_of_ne hne
        simp only [hbeq]
        exact ih hnd.2 hr

theorem LevelState.findNode_none_of_ge_max (g : LevelState) {i : Nat} (hi : g.maxIdPlusOne ≤ i) :
    g.findNode i = none := by
  rw [findNode_none_iff]
  intro n hn heq
  have hlt := g.lt_maxIdPlusOne hn
  omega

private theorem getD_ofFn {α : Type} (n : Nat) (f : Fin n → α) (d : α) (i : Nat) :
    (Array.ofFn f).getD i d = if h : i < n then f ⟨i, h⟩ else d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem LevelState.toClusterDepGraph_feeRate (g : LevelState) (sub : Mask128) (i : Nat) :
    (g.toClusterDepGraph sub).feeRate i = g.feeOf i := by
  unfold ClusterLinearize.DepGraph.feeRate LevelState.toClusterDepGraph
  rw [getD_ofFn]
  split
  · rfl
  · rename_i hge
    have hnone := g.findNode_none_of_ge_max (Nat.le_of_not_lt hge)
    simp [LevelState.feeOf, hnone]

theorem LevelState.toClusterDepGraph_ancestors (g : LevelState) (sub : Mask128) (i : Nat) :
    (g.toClusterDepGraph sub).ancestors i = ((g.ancMask i).and sub).toNat := by
  unfold ClusterLinearize.DepGraph.ancestors LevelState.toClusterDepGraph
  rw [getD_ofFn]
  split
  · rfl
  · rename_i hge
    have hnone := g.findNode_none_of_ge_max (Nat.le_of_not_lt hge)
    have hempty : g.ancMask i = Mask128.empty := by simp [LevelState.ancMask, hnone]
    rw [hempty]
    have hand : Mask128.empty.and sub = Mask128.empty := by
      apply Mask128.eq_of_test_eq
      intro k
      rw [Mask128.test_and, Mask128.test_empty, Bool.false_and]
    rw [hand, Mask128.toNat_empty]

theorem LevelState.toClusterDepGraph_descendants (g : LevelState) (sub : Mask128) (i : Nat) :
    (g.toClusterDepGraph sub).descendants i = ((g.descMask i).and sub).toNat := by
  unfold ClusterLinearize.DepGraph.descendants LevelState.toClusterDepGraph
  rw [getD_ofFn]
  split
  · rfl
  · rename_i hge
    have hnone := g.findNode_none_of_ge_max (Nat.le_of_not_lt hge)
    have hempty : g.descMask i = Mask128.empty := by simp [LevelState.descMask, hnone]
    rw [hempty]
    have hand : Mask128.empty.and sub = Mask128.empty := by
      apply Mask128.eq_of_test_eq
      intro k
      rw [Mask128.test_and, Mask128.test_empty, Bool.false_and]
    rw [hand, Mask128.toNat_empty]

theorem LevelState.toClusterDepGraph_used_iff (g : LevelState) (sub : Mask128) (i : Nat) :
    ClusterLinearize.maskHas (g.toClusterDepGraph sub).used i = true ↔
      (∃ n ∈ g.txs, n.id = i) ∧ sub.test i = true := by
  unfold LevelState.toClusterDepGraph
  dsimp only
  rw [Mask128.maskHas_toNat, Mask128.test_and, Bool.and_eq_true, g.test_allMask_iff]

/-- Deliverable 1: Exact bridge between `TxGraph` `chunkWithMask` and `ClusterLinearize.chunkLinearization`. -/
theorem LevelState.chunkLin_snd_eq_chunkLinearization (g : LevelState) (sub : Mask128) (lin : List Nat) :
    (g.chunkLin lin).map Prod.snd =
      ClusterLinearize.chunkLinearization (g.toClusterDepGraph sub) lin := by
  unfold LevelState.chunkLin ClusterLinearize.chunkLinearization Common.ChunkLinearize.chunkLinearization
    ClusterLinearize.DepGraph.toGraphOps
  rw [chunkWithMask_snd, List.map_map]
  congr 1
  apply List.map_congr_left
  intro tx _
  exact (g.toClusterDepGraph_feeRate sub tx).symm

theorem LevelState.chunkLin_monotone (g : LevelState) (lin : List Nat) :
    MonotoneChunks ((g.chunkLin lin).map Prod.snd) :=
  chunkWithMask_monotone _

theorem LevelState.chunkLin_isMonotoneChunks (g : LevelState) (lin : List Nat) :
    isMonotoneChunks ((g.chunkLin lin).map Prod.snd) = true :=
  (isMonotoneChunks_iff _).mpr (g.chunkLin_monotone lin)

theorem LevelState.chunkLin_sum (g : LevelState) (lin : List Nat) :
    sumFeeFrac ((g.chunkLin lin).map Prod.snd) = sumFeeFrac (lin.map g.feeOf) := by
  unfold LevelState.chunkLin
  rw [chunkWithMask_sum, List.map_map]
  rfl

theorem LevelState.chunkLin_allPos (g : LevelState) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeOf)) :
    AllPos ((g.chunkLin lin).map Prod.snd) := by
  rw [g.chunkLin_snd_eq_chunkLinearization g.allMask lin]
  apply ClusterLinearize.chunkLinearization_allPos
  have hmap : lin.map (g.toClusterDepGraph g.allMask).feeRate = lin.map g.feeOf := by
    apply List.map_congr_left
    intro x _
    exact g.toClusterDepGraph_feeRate g.allMask x
  rw [hmap]
  exact hpos

/-- Legendre exactness lifted directly to `TxGraph`'s `chunkWithMask` feerate diagrams. -/
theorem LevelState.chunkLin_legendre_exact (g : LevelState) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeOf))
    (x d : Int) (hd : 0 < d) (hx0 : 0 ≤ x)
    (hxS : x ≤ (sumFeeFrac ((g.chunkLin lin).map Prod.snd)).size * d) :
    ∃ p q : Int, 0 < q ∧
      let v := evalDiagram ((g.chunkLin lin).map Prod.snd) (g.chunkLin_allPos lin hpos) x d hd
      v.num * q * d - p * x * v.den =
        ClusterLinearize.legendreExcess ((g.chunkLin lin).map Prod.snd) p q * d * v.den :=
  ClusterLinearize.evalDiagram_monotone_legendre_exact
    ((g.chunkLin lin).map Prod.snd) (g.chunkLin_allPos lin hpos)
    (g.chunkLin_monotone lin) x d hd hx0 hxS

/-- Every well-formed `LevelState` induces a `ClusterLinearize.GraphWF` (hence `ValidAcyclic`)
    dependency graph on ANY subset mask `sub` (in particular, every cluster `g.clusterMask id`). -/
theorem LevelState.toClusterDepGraph_graphWF (g : LevelState) (sub : Mask128)
    (hwf : g.WellFormed) :
    ClusterLinearize.GraphWF (g.toClusterDepGraph sub) := by
  rcases hwf with ⟨hnd, hsz, hrefl, hancl, _hdescl, hdual, hanti, htrans⟩
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [g.toClusterDepGraph_used_iff] at hi
      rcases hi.1 with ⟨n, hn, rfl⟩
      rw [g.toClusterDepGraph_feeRate]
      have hf := g.findNode_eq_some_of_mem hnd hn
      simp only [LevelState.feeOf, hf]
      exact hsz n hn
    · intro i hi
      rw [g.toClusterDepGraph_used_iff] at hi
      rcases hi with ⟨⟨n, hn, rfl⟩, hsub⟩
      rw [g.toClusterDepGraph_ancestors, Mask128.maskHas_toNat, Mask128.test_and]
      have hf := g.findNode_eq_some_of_mem hnd hn
      simp only [LevelState.ancMask, hf, (hrefl n hn).1, hsub, Bool.and_self]
    · intro i p hi hp
      rw [g.toClusterDepGraph_used_iff] at hi ⊢
      rcases hi with ⟨⟨n, hn, rfl⟩, _⟩
      rw [g.toClusterDepGraph_ancestors, Mask128.maskHas_toNat, Mask128.test_and, Bool.and_eq_true] at hp
      have hf := g.findNode_eq_some_of_mem hnd hn
      simp only [LevelState.ancMask, hf] at hp
      exact ⟨hancl n hn p hp.1, hp.2⟩
    · intro i j k hi hij hjk
      rw [g.toClusterDepGraph_used_iff] at hi
      rcases hi with ⟨⟨ni, hni, rfl⟩, _⟩
      rw [g.toClusterDepGraph_ancestors, Mask128.maskHas_toNat, Mask128.test_and, Bool.and_eq_true] at hij hjk ⊢
      have hfi := g.findNode_eq_some_of_mem hnd hni
      simp only [LevelState.ancMask, hfi] at hij ⊢
      rcases hancl ni hni j hij.1 with ⟨nj, hnj, rfl⟩
      have hfj := g.findNode_eq_some_of_mem hnd hnj
      simp only [LevelState.ancMask, hfj] at hjk
      rcases hancl nj hnj k hjk.1 with ⟨nk, hnk, rfl⟩
      exact ⟨htrans nk hnk nj hnj ni hni hjk.1 hij.1, hjk.2⟩
    · intro i j hi hj hij hji
      rw [g.toClusterDepGraph_used_iff] at hi hj
      rcases hi with ⟨⟨ni, hni, rfl⟩, _⟩
      rcases hj with ⟨⟨nj, hnj, rfl⟩, _⟩
      rw [g.toClusterDepGraph_ancestors, Mask128.maskHas_toNat, Mask128.test_and, Bool.and_eq_true] at hij hji
      have hfi := g.findNode_eq_some_of_mem hnd hni
      have hfj := g.findNode_eq_some_of_mem hnd hnj
      simp only [LevelState.ancMask, hfi] at hij
      simp only [LevelState.ancMask, hfj] at hji
      exact hanti ni hni nj hnj hij.1 hji.1
    · intro i j hi hj
      rw [g.toClusterDepGraph_used_iff] at hi hj
      rcases hi with ⟨⟨ni, hni, rfl⟩, hsubI⟩
      rcases hj with ⟨⟨nj, hnj, rfl⟩, hsubJ⟩
      rw [g.toClusterDepGraph_ancestors, g.toClusterDepGraph_descendants,
        Mask128.maskHas_toNat, Mask128.maskHas_toNat, Mask128.test_and, Mask128.test_and]
      have hfi := g.findNode_eq_some_of_mem hnd hni
      have hfj := g.findNode_eq_some_of_mem hnd hnj
      simp only [LevelState.ancMask, LevelState.descMask, hfi, hfj, hsubI, hsubJ,
        Bool.and_true, hdual ni hni nj hnj]
  · intro x hx
    rw [g.toClusterDepGraph_used_iff] at hx
    rcases hx.1 with ⟨n, hn, rfl⟩
    unfold LevelState.toClusterDepGraph
    simp only [Array.size_ofFn]
    exact g.lt_maxIdPlusOne hn

theorem LevelState.clusterDepGraph_graphWF (g : LevelState) (id : Nat) (hwf : g.WellFormed) :
    ClusterLinearize.GraphWF (g.clusterDepGraph id) :=
  g.toClusterDepGraph_graphWF (g.clusterMask id) hwf

theorem TxGraphState.level_WellFormed (s : TxGraphState) (isTop : Bool) (hwf : s.WellFormed) :
    (s.levelState isTop).WellFormed := by
  unfold TxGraphState.levelState TxGraphState.topLevel
  cases isTop
  · exact hwf.1
  · cases hs : s.staging with
    | none => exact hwf.1
    | some stg => exact hwf.2.1 stg hs

theorem TxGraphState.level_clusterDepGraph_graphWF (s : TxGraphState) (isTop : Bool) (id : Nat)
    (hwf : s.WellFormed) :
    ClusterLinearize.GraphWF ((s.levelState isTop).clusterDepGraph id) :=
  (s.levelState isTop).clusterDepGraph_graphWF id (s.level_WellFormed isTop hwf)

/-! ### 4. Cluster mask membership, `listToMaskChecked`, `isTopoOrderLevel`, and `verifyCluster` bridges -/

private theorem expandCompLoop_sub_all (g : LevelState) (hwf : g.WellFormed) :
    ∀ (fuel : Nat) (seen frontier : Mask128),
      (∀ k, seen.test k = true → ∃ n ∈ g.txs, n.id = k) →
      ∀ k, (expandCompLoop g fuel seen frontier).test k = true → ∃ n ∈ g.txs, n.id = k := by
  intro fuel
  induction fuel with
  | zero =>
    intro seen _ hseen k hk
    exact hseen k hk
  | succ f ih =>
    intro seen frontier hseen k hk
    unfold expandCompLoop at hk
    dsimp only at hk
    split at hk
    · exact hseen k hk
    · have hstep : ∀ (xs : List TxNode) (acc : Mask128),
          (∀ n ∈ xs, n ∈ g.txs) →
          (∀ j, acc.test j = true → ∃ n ∈ g.txs, n.id = j) →
          ∀ j, (xs.foldl (fun a n =>
            if frontier.test n.id then (a.or n.anc).or n.desc else a) acc).test j = true →
            ∃ n ∈ g.txs, n.id = j := by
        intro xs
        induction xs with
        | nil => intro acc _ hacc j hj; exact hacc j hj
        | cons x rest ihr =>
          intro acc hsub hacc j hj
          simp only [List.foldl_cons] at hj
          apply ihr _ (fun y hy => hsub y (List.mem_cons_of_mem x hy)) _ j hj
          intro z hz
          split at hz
          · rw [Mask128.test_or, Mask128.test_or, Bool.or_eq_true, Bool.or_eq_true] at hz
            rcases hz with (hz | hz) | hz
            · exact hacc z hz
            · exact hwf.2.2.2.1 x (hsub x (List.mem_cons_self ..)) z hz
            · exact hwf.2.2.2.2.1 x (hsub x (List.mem_cons_self ..)) z hz
          · exact hacc z hz
      have hnext := hstep g.txs seen (fun _ hx => hx) hseen
      split at hk
      · exact hnext k hk
      · exact ih _ _ hnext k hk

theorem LevelState.clusterMask_sub_all (g : LevelState) (hwf : g.WellFormed) (id k : Nat)
    (hk : (g.clusterMask id).test k = true) :
    ∃ n ∈ g.txs, n.id = k := by
  unfold LevelState.clusterMask at hk
  cases hf : g.findNode id with
  | none =>
    rw [hf, Mask128.test_empty] at hk
    contradiction
  | some n =>
    rw [hf] at hk
    dsimp only at hk
    have ⟨hn, _⟩ := findNode_mem hf
    unfold LevelState.clusterMaskOfNode at hk
    dsimp only at hk
    split at hk
    · exact hwf.2.2.2.1 n hn k hk
    · apply expandCompLoop_sub_all g hwf g.txs.length (n.anc.or n.desc) ((n.anc.or n.desc).clear n.id) _ k hk
      intro j hj
      rw [Mask128.test_or, Bool.or_eq_true] at hj
      rcases hj with hj | hj
      · exact hwf.2.2.2.1 n hn j hj
      · exact hwf.2.2.2.2.1 n hn j hj

private theorem listToMaskChecked_fold_spec (xs : List Nat) (init m : Mask128)
    (h : xs.foldl (fun acc id =>
      match acc with
      | none => none
      | some a => if a.test id then none else some (a.set id)) (some init) = some m) :
    xs.Nodup ∧ (∀ x ∈ xs, init.test x = false) ∧
      ∀ k, m.test k = (init.test k || decide (k ∈ xs)) := by
  induction xs generalizing init with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    refine ⟨List.nodup_nil, ?_, ?_⟩
    · intro _ hx; cases hx
    · intro k; simp
  | cons x rest ih =>
    simp only [List.foldl_cons] at h
    cases ht : init.test x with
    | true =>
      rw [ht] at h
      simp only [↓reduceIte] at h
      have hnone : ∀ (ys : List Nat),
          ys.foldl (fun (acc : Option Mask128) id =>
            match acc with
            | none => none
            | some a => if a.test id then none else some (a.set id)) none = none := by
        intro ys; induction ys with | nil => rfl | cons _ _ ihy => exact ihy
      rw [hnone] at h
      contradiction
    | false =>
      rw [ht] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hndR, hdisjR, htestR⟩ := ih (init.set x) h
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨?_, hndR⟩
        intro hxR
        have hfalse := hdisjR x hxR
        rw [Mask128.test_set] at hfalse
        simp at hfalse
      · intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hyR
        · exact ht
        · have hfalse := hdisjR y hyR
          rw [Mask128.test_set, Bool.or_eq_false_iff] at hfalse
          exact hfalse.1
      · intro k
        rw [htestR k, Mask128.test_set]
        by_cases hkx : k = x
        · subst hkx; simp
        · simp [hkx]

theorem listToMaskChecked_spec (xs : List Nat) (m : Mask128)
    (h : listToMaskChecked xs = some m) :
    xs.Nodup ∧ ∀ k, m.test k = decide (k ∈ xs) := by
  obtain ⟨hnd, _, htest⟩ := listToMaskChecked_fold_spec xs Mask128.empty m h
  refine ⟨hnd, fun k => ?_⟩
  rw [htest k, Mask128.test_empty, Bool.false_or]

theorem isTopoOrderLevel_to_isTopoValid (g : LevelState) (sub : Mask128) (lin : List Nat)
    (h : isTopoOrderLevel g lin Mask128.empty = true) :
    (g.toClusterDepGraph sub).isTopoValid lin = true := by
  unfold ClusterLinearize.DepGraph.isTopoValid
  rw [← Mask128.toNat_empty]
  suffices hgen : ∀ (xs : List Nat) (seen : Mask128),
      isTopoOrderLevel.go g xs seen = true →
      (g.toClusterDepGraph sub).isTopoValidAux seen.toNat xs = true from
    hgen lin Mask128.empty h
  intro xs
  induction xs with
  | nil => intro _ _; rfl
  | cons tx rest ih =>
    intro seen hgo
    unfold isTopoOrderLevel.go at hgo
    dsimp only at hgo
    cases hsub : (g.ancMask tx).isSubsetOf (seen.set tx) with
    | false =>
      rw [hsub] at hgo
      simp at hgo
    | true =>
      rw [hsub] at hgo
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgo
      unfold ClusterLinearize.DepGraph.isTopoValidAux
      dsimp only
      rw [← Mask128.toNat_set]
      have hmaskSub : ClusterLinearize.maskIsSubset
          ((g.toClusterDepGraph sub).ancestors tx) (seen.set tx).toNat = true := by
        rw [ClusterLinearize.maskIsSubset_iff]
        intro i hi
        rw [g.toClusterDepGraph_ancestors, Mask128.maskHas_toNat, Mask128.test_and,
          Bool.and_eq_true] at hi
        rw [Mask128.maskHas_toNat]
        exact (Mask128.isSubsetOf_iff _ _).mp hsub i hi.1
      rw [hmaskSub]
      simp only [↓reduceIte]
      exact ih (seen.set tx) hgo

theorem topoPerm_of_perm_isTopoValid (g : ClusterLinearize.DepGraph) (lin : List Nat)
    (hperm : lin.Perm g.positionsList) (htopo : g.isTopoValid lin = true) :
    ClusterLinearize.TopoPerm g lin := by
  refine ⟨hperm, ?_⟩
  have hfrom := (ClusterLinearize.isTopoValid_eq_true_iff_from g lin).mp htopo
  intro pre x suf hsplit a ha
  rw [hsplit, ClusterLinearize.isTopoFrom_append] at hfrom
  rcases hfrom with ⟨_, hsub, _⟩
  have ha' := (ClusterLinearize.maskIsSubset_iff _ _).mp hsub a ha
  rw [ClusterLinearize.maskHas_maskSet] at ha'
  rcases Bool.or_eq_true_iff.mp ha' with hpre | heq
  · right
    have hmask : pre.foldl (fun s y => ClusterLinearize.maskSet s y) 0 =
        ClusterLinearize.listToMask pre := rfl
    rw [hmask, ClusterLinearize.maskHas_listToMask] at hpre
    exact of_decide_eq_true hpre
  · left
    exact (of_decide_eq_true heq).symm

theorem linearize_topoPerm (g : ClusterLinearize.DepGraph) (maxCost : Nat) (rngSeed : UInt64)
    (ord : Nat → Nat → Ordering) (oldLin : List Nat) (isTopo : Bool)
    (hvalid : ClusterLinearize.ValidAcyclic g) :
    ClusterLinearize.TopoPerm g (ClusterLinearize.linearize g maxCost rngSeed ord oldLin isTopo).1 :=
  topoPerm_of_perm_isTopoValid g _
    (ClusterLinearize.linearize_perm g maxCost rngSeed ord oldLin isTopo hvalid)
    (ClusterLinearize.linearize_isTopoValid g maxCost rngSeed ord oldLin isTopo hvalid)

/-- Any linearization verified by `TxGraph.verifyCluster` (whether `requireOpt = true` or `false`)
    is a valid `ClusterLinearize.TopoPerm` of that cluster's dependency graph. -/
theorem verifyCluster_to_topoPerm (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat)
    (requireOpt : Bool) (hwf : s.WellFormed)
    (hex : (s.levelState isTop).existsTx id = true)
    (hv : verifyCluster s isTop id got requireOpt = true) :
    ClusterLinearize.TopoPerm ((s.levelState isTop).clusterDepGraph id) got := by
  let g := s.levelState isTop
  have hgw : g.WellFormed := s.level_WellFormed isTop hwf
  unfold verifyCluster at hv
  dsimp only at hv
  change (if !g.existsTx id then got.isEmpty
    else
      match listToMaskChecked got with
      | none => false
      | some m =>
        let comp := g.clusterMask id
        if m != comp then false
        else if decide (got.length > s.maxClusterCount) then false
        else if decide (g.maskSize m > s.maxClusterSize) then false
        else if !isTopoOrderLevel g got Mask128.empty then false
        else
          let items := got.map (fun tx => (Mask128.singleton tx, g.feeOf tx))
          let chunks := chunkWithMask items
          chunks.all (fun ch => g.isConnectedSubgraph ch.1) &&
          (!requireOpt || isOptimalLin g got)) = true at hv
  have hexG : g.existsTx id = true := hex
  rw [hexG] at hv
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
  cases hm : listToMaskChecked got with
  | none => rw [hm] at hv; contradiction
  | some m =>
    rw [hm] at hv
    dsimp only at hv
    split at hv
    · contradiction
    · rename_i hmeq
      have hcm : m = g.clusterMask id := by
        have hbeq : (m == g.clusterMask id) = true := by
          simpa [bne] using hmeq
        revert hbeq
        cases m
        cases g.clusterMask id
        simp [BEq.beq, instBEqMask128.beq]
      split at hv
      · contradiction
      · split at hv
        · contradiction
        · split at hv
          · contradiction
          · rename_i htopo
            have htopo' : isTopoOrderLevel g got Mask128.empty = true := by
              simpa using htopo
            obtain ⟨hnd, htestM⟩ := listToMaskChecked_spec got m hm
            have hperm : got.Perm (g.clusterDepGraph id).positionsList := by
              unfold ClusterLinearize.DepGraph.positionsList LevelState.clusterDepGraph
              apply (ClusterLinearize.maskToList_perm_of_mem_iff hnd ?_).symm
              intro x
              rw [g.toClusterDepGraph_used_iff]
              constructor
              · rintro ⟨_, hcl⟩
                rw [← hcm, htestM x] at hcl
                exact of_decide_eq_true hcl
              · intro hx
                have hcl : (g.clusterMask id).test x = true := by
                  rw [← hcm, htestM x]; exact decide_eq_true hx
                exact ⟨g.clusterMask_sub_all hgw id x hcl, hcl⟩
            exact topoPerm_of_perm_isTopoValid (g.clusterDepGraph id) got hperm
              (isTopoOrderLevel_to_isTopoValid g (g.clusterMask id) got htopo')

/-- Composing `verifyCluster_opt_strengthens` with `ClusterLinearize.TopoPerm`. -/
theorem verifyCluster_opt_to_topoPerm (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat)
    (hwf : s.WellFormed) (hex : (s.levelState isTop).existsTx id = true)
    (hv : verifyCluster s isTop id got true = true) :
    ClusterLinearize.TopoPerm ((s.levelState isTop).clusterDepGraph id) got :=
  verifyCluster_to_topoPerm s isTop id got false hwf hex
    (verifyCluster_opt_strengthens s isTop id got hv)

/-! ### 5. Deliverable 2: Optimal-diagram dominance & uniqueness lifted to `TxGraph` clusters -/

/-- Any optimal chunk decomposition (`ClusterLinearize.LinearizationOptimalChunks`) of a `TxGraph`
    cluster dominates EVERY topological ordering of that cluster's dependency graph (and has no
    strict dominator). -/
theorem txgraph_cluster_optimal_chunks_dominate_all_topo
    (s : TxGraphState) (isTop : Bool) (sub : Mask128)
    (hwf : s.WellFormed)
    (chunks : List (List Nat))
    (hopt : ClusterLinearize.LinearizationOptimalChunks
      ((s.levelState isTop).toClusterDepGraph sub) chunks)
    (other : List Nat)
    (hother : ClusterLinearize.TopoPerm ((s.levelState isTop).toClusterDepGraph sub) other) :
    let g := s.levelState isTop
    let optDiag := chunks.map (fun c => sumFeeFrac (c.map g.feeOf))
    let otherDiag := (g.chunkLin other).map Prod.snd
    (compareChunks optDiag otherDiag).isGe = true ∧
    compareChunks otherDiag optDiag ≠ .gt := by
  let g := s.levelState isTop
  let cg := g.toClusterDepGraph sub
  have hwfC : ClusterLinearize.GraphWF cg :=
    g.toClusterDepGraph_graphWF sub (s.level_WellFormed isTop hwf)
  have hmapEq : chunks.map (fun c => sumFeeFrac (c.map g.feeOf)) =
      chunks.map (fun c => sumFeeFrac (c.map cg.feeRate)) := by
    apply List.map_congr_left
    intro c _
    congr 1
    apply List.map_congr_left
    intro x _
    exact (g.toClusterDepGraph_feeRate sub x).symm
  dsimp only
  rw [hmapEq, g.chunkLin_snd_eq_chunkLinearization sub other]
  exact ⟨
    ClusterLinearize.optimal_chunks_dominate_all_topo cg chunks
      hwfC.valid.posSize (ClusterLinearize.maskToList_nodup cg.used)
      (ClusterLinearize.mem_maskToList_iff cg.used) hopt other hother.1 hother.2,
    ClusterLinearize.optimal_chunks_no_strict_dominator cg chunks
      hwfC.valid.posSize (ClusterLinearize.maskToList_nodup cg.used)
      (ClusterLinearize.mem_maskToList_iff cg.used) hopt other hother.1 hother.2
  ⟩

/-- Any two optimal chunk decompositions of a `TxGraph` cluster produce the exact same feerate
    diagram (`compareChunks ... = .eq`). -/
theorem txgraph_cluster_optimal_chunks_unique_diagram
    (s : TxGraphState) (isTop : Bool) (sub : Mask128)
    (hwf : s.WellFormed)
    (c1 c2 : List (List Nat))
    (hopt1 : ClusterLinearize.LinearizationOptimalChunks
      ((s.levelState isTop).toClusterDepGraph sub) c1)
    (hopt2 : ClusterLinearize.LinearizationOptimalChunks
      ((s.levelState isTop).toClusterDepGraph sub) c2)
    (htopo1 : ∀ pre x suf, c1.flatten = pre ++ x :: suf →
      ∀ a, ClusterLinearize.maskHas (((s.levelState isTop).toClusterDepGraph sub).ancestors x) a = true →
        a = x ∨ a ∈ pre)
    (htopo2 : ∀ pre x suf, c2.flatten = pre ++ x :: suf →
      ∀ a, ClusterLinearize.maskHas (((s.levelState isTop).toClusterDepGraph sub).ancestors x) a = true →
        a = x ∨ a ∈ pre)
    (hch1 : ((s.levelState isTop).chunkLin c1.flatten).map Prod.snd =
      c1.map (fun c => sumFeeFrac (c.map (s.levelState isTop).feeOf)))
    (hch2 : ((s.levelState isTop).chunkLin c2.flatten).map Prod.snd =
      c2.map (fun c => sumFeeFrac (c.map (s.levelState isTop).feeOf))) :
    let g := s.levelState isTop
    compareChunks ((g.chunkLin c1.flatten).map Prod.snd)
      ((g.chunkLin c2.flatten).map Prod.snd) = .eq := by
  let g := s.levelState isTop
  let cg := g.toClusterDepGraph sub
  have hwfC : ClusterLinearize.GraphWF cg :=
    g.toClusterDepGraph_graphWF sub (s.level_WellFormed isTop hwf)
  have hmapEq : ∀ cs : List (List Nat),
      cs.map (fun c => sumFeeFrac (c.map g.feeOf)) =
        cs.map (fun c => sumFeeFrac (c.map cg.feeRate)) := by
    intro cs
    apply List.map_congr_left
    intro c _
    congr 1
    apply List.map_congr_left
    intro x _
    exact (g.toClusterDepGraph_feeRate sub x).symm
  dsimp only
  rw [hch1, hch2, hmapEq c1, hmapEq c2]
  apply ClusterLinearize.optimal_chunks_unique_diagram cg c1 c2
    hwfC.valid.posSize (ClusterLinearize.maskToList_nodup cg.used)
    (ClusterLinearize.mem_maskToList_iff cg.used) hopt1 hopt2 htopo1 htopo2
  · rw [← g.chunkLin_snd_eq_chunkLinearization sub c1.flatten, hch1, hmapEq c1]
  · rw [← g.chunkLin_snd_eq_chunkLinearization sub c2.flatten, hch2, hmapEq c2]

/-- Any optimal chunk decomposition of a `TxGraph` cluster dominates ANY `verifyCluster`-verified
    linearization of that cluster (for both `requireOpt = false` and `requireOpt = true`). -/
theorem txgraph_cluster_optimal_dominates_verified
    (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat) (requireOpt : Bool)
    (hwf : s.WellFormed) (hex : (s.levelState isTop).existsTx id = true)
    (hv : verifyCluster s isTop id got requireOpt = true)
    (chunks : List (List Nat))
    (hopt : ClusterLinearize.LinearizationOptimalChunks
      ((s.levelState isTop).clusterDepGraph id) chunks) :
    let g := s.levelState isTop
    (compareChunks (chunks.map (fun c => sumFeeFrac (c.map g.feeOf)))
      ((g.chunkLin got).map Prod.snd)).isGe = true :=
  (txgraph_cluster_optimal_chunks_dominate_all_topo s isTop ((s.levelState isTop).clusterMask id)
    hwf chunks hopt got (verifyCluster_to_topoPerm s isTop id got requireOpt hwf hex hv)).1

/-- Any two runs of `ClusterLinearize.linearize` on a `TxGraph` cluster that both reach optimality
    produce the exact same `chunkWithMask` feerate diagram. -/
theorem txgraph_cluster_linearize_unique_optimal_diagram
    (g : LevelState) (sub : Mask128) (hwf : g.WellFormed)
    (maxCost1 maxCost2 : Nat) (seed1 seed2 : UInt64)
    (ord1 ord2 : Nat → Nat → Ordering)
    (old1 old2 : List Nat) (isTopo1 isTopo2 : Bool)
    (hold1 : old1 ≠ [] → isTopo1 = true → ClusterLinearize.TopoPerm (g.toClusterDepGraph sub) old1)
    (hold2 : old2 ≠ [] → isTopo2 = true → ClusterLinearize.TopoPerm (g.toClusterDepGraph sub) old2)
    (hopt1 : (ClusterLinearize.linearize (g.toClusterDepGraph sub) maxCost1 seed1 ord1 old1 isTopo1).2.1 = true)
    (hopt2 : (ClusterLinearize.linearize (g.toClusterDepGraph sub) maxCost2 seed2 ord2 old2 isTopo2).2.1 = true) :
    let cg := g.toClusterDepGraph sub
    let l1 := (ClusterLinearize.linearize cg maxCost1 seed1 ord1 old1 isTopo1).1
    let l2 := (ClusterLinearize.linearize cg maxCost2 seed2 ord2 old2 isTopo2).1
    compareChunks ((g.chunkLin l1).map Prod.snd) ((g.chunkLin l2).map Prod.snd) = .eq := by
  let cg := g.toClusterDepGraph sub
  have hg : ClusterLinearize.GraphWF cg := g.toClusterDepGraph_graphWF sub hwf
  let l1 := (ClusterLinearize.linearize cg maxCost1 seed1 ord1 old1 isTopo1).1
  let l2 := (ClusterLinearize.linearize cg maxCost2 seed2 ord2 old2 isTopo2).1
  have htp1 : ClusterLinearize.TopoPerm cg l1 :=
    linearize_topoPerm cg maxCost1 seed1 ord1 old1 isTopo1 hg.valid
  have htp2 : ClusterLinearize.TopoPerm cg l2 :=
    linearize_topoPerm cg maxCost2 seed2 ord2 old2 isTopo2 hg.valid
  have h12 := ClusterLinearize.linearize_optimal hg maxCost1 seed1 ord1 old1 isTopo1 hold1 hopt1 l2 htp2
  have h21 := ClusterLinearize.linearize_optimal hg maxCost2 seed2 ord2 old2 isTopo2 hold2 hopt2 l1 htp1
  have hposUsed : AllPos (cg.positionsList.map cg.feeRate) := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨x, hx, rfl⟩
    exact hg.valid.posSize x ((ClusterLinearize.mem_maskToList_iff cg.used x).mp hx)
  have hpos1 : AllPos (ClusterLinearize.chunkLinearization cg l1) :=
    ClusterLinearize.chunkLinearization_allPos cg l1
      (fun f hf => hposUsed f ((htp1.1.map cg.feeRate).subset hf))
  have hpos2 : AllPos (ClusterLinearize.chunkLinearization cg l2) :=
    ClusterLinearize.chunkLinearization_allPos cg l2
      (fun f hf => hposUsed f ((htp2.1.map cg.feeRate).subset hf))
  dsimp only
  rw [g.chunkLin_snd_eq_chunkLinearization sub l1, g.chunkLin_snd_eq_chunkLinearization sub l2]
  exact compareChunks_antisym _ _ hpos1 hpos2 h12 h21

/-- Starting `ClusterLinearize.linearize` from any `verifyCluster`-verified cluster linearization
    never worsens the `chunkWithMask` feerate diagram. -/
theorem txgraph_cluster_linearize_never_worsens_verified
    (s : TxGraphState) (isTop : Bool) (id : Nat) (got : List Nat) (requireOpt : Bool)
    (hwf : s.WellFormed) (hex : (s.levelState isTop).existsTx id = true)
    (hv : verifyCluster s isTop id got requireOpt = true)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering) :
    let g := s.levelState isTop
    let cg := g.clusterDepGraph id
    let lin := (ClusterLinearize.linearize cg maxCost rngSeed ord got true).1
    (compareChunks ((g.chunkLin lin).map Prod.snd) ((g.chunkLin got).map Prod.snd)).isGe = true := by
  let g := s.levelState isTop
  let cg := g.clusterDepGraph id
  have hg : ClusterLinearize.GraphWF cg := s.level_clusterDepGraph_graphWF isTop id hwf
  have htp : ClusterLinearize.TopoPerm cg got :=
    verifyCluster_to_topoPerm s isTop id got requireOpt hwf hex hv
  dsimp only
  rw [g.chunkLin_snd_eq_chunkLinearization (g.clusterMask id),
    g.chunkLin_snd_eq_chunkLinearization (g.clusterMask id)]
  exact ClusterLinearize.linearize_never_worse hg maxCost rngSeed ord got htp

/-! ### 6. Deliverable 3: Stateful mutation preservation & end-to-end `OracleState` composition -/

/-- Unified specification of `ClusterLinearize.linearize` on any cluster/subset of a well-formed
    `OracleState`: valid & acyclic `DepGraph`, topological permutation, monotone `chunkWithMask`
    diagram preserving total fee/size, and global dominance + uniqueness when optimal. -/
def ClusterLinearizeSound (os : OracleState) (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) : Prop :=
  let g := os.graph.levelState isTop
  let cg := g.toClusterDepGraph sub
  let res := ClusterLinearize.linearize cg maxCost rngSeed ord oldLin isTopo
  ClusterLinearize.GraphWF cg ∧
  res.1.Perm cg.positionsList ∧
  cg.isTopoValid res.1 = true ∧
  MonotoneChunks ((g.chunkLin res.1).map Prod.snd) ∧
  isMonotoneChunks ((g.chunkLin res.1).map Prod.snd) = true ∧
  sumFeeFrac ((g.chunkLin res.1).map Prod.snd) = sumFeeFrac (cg.positionsList.map g.feeOf) ∧
  ((oldLin ≠ [] → isTopo = true → ClusterLinearize.TopoPerm cg oldLin) →
   res.2.1 = true →
   ∀ other : List Nat, ClusterLinearize.TopoPerm cg other →
     (compareChunks ((g.chunkLin res.1).map Prod.snd) ((g.chunkLin other).map Prod.snd)).isGe = true)

theorem oracle_cluster_linearize_sound (os : OracleState) (hwf : os.graph.WellFormed)
    (isTop : Bool) (sub : Mask128) (maxCost : Nat) (rngSeed : UInt64)
    (ord : Nat → Nat → Ordering) (oldLin : List Nat) (isTopo : Bool) :
    ClusterLinearizeSound os isTop sub maxCost rngSeed ord oldLin isTopo := by
  let g := os.graph.levelState isTop
  let cg := g.toClusterDepGraph sub
  let res := ClusterLinearize.linearize cg maxCost rngSeed ord oldLin isTopo
  have hg : ClusterLinearize.GraphWF cg :=
    g.toClusterDepGraph_graphWF sub (os.graph.level_WellFormed isTop hwf)
  have hperm : res.1.Perm cg.positionsList :=
    ClusterLinearize.linearize_perm cg maxCost rngSeed ord oldLin isTopo hg.valid
  have htopo : cg.isTopoValid res.1 = true :=
    ClusterLinearize.linearize_isTopoValid cg maxCost rngSeed ord oldLin isTopo hg.valid
  refine ⟨hg, hperm, htopo, g.chunkLin_monotone res.1, g.chunkLin_isMonotoneChunks res.1, ?_, ?_⟩
  · rw [g.chunkLin_sum]
    exact ClusterLinearize.sumFeeFrac_perm (hperm.map g.feeOf)
  · intro hold hopt other hother
    rw [g.chunkLin_snd_eq_chunkLinearization sub res.1, g.chunkLin_snd_eq_chunkLinearization sub other]
    exact ClusterLinearize.linearize_optimal hg maxCost rngSeed ord oldLin isTopo hold hopt other hother

/-- All stateful `TxGraph` oracle operations. -/
inductive OracleOp where
  | addTransaction (id : Nat) (fr : FeeFrac) (txid : Nat)
  | addDependency (p c : Nat)
  | removeTransaction (id : Nat)
  | destroyRef (id : Nat)
  | setTransactionFee (id : Nat) (fee : Int)
  | startStaging
  | commitStaging
  | abortStaging
  | applyTrim (removed : List Nat)
  | doWork (ret : Bool) (maxCost : Nat) (pairs : List (Bool × Nat × List Nat))

def OracleState.stepOp (os : OracleState) : OracleOp → Option OracleState
  | .addTransaction id fr txid => some (os.addTransaction id fr txid)
  | .addDependency p c => some (os.addDependency p c)
  | .removeTransaction id => some (os.removeTransaction id)
  | .destroyRef id => some (os.destroyRef id)
  | .setTransactionFee id fee => some (os.setTransactionFee id fee)
  | .startStaging => some os.startStaging
  | .commitStaging => some os.commitStaging
  | .abortStaging => some os.abortStaging
  | .applyTrim removed => os.applyTrim removed
  | .doWork ret maxCost pairs => os.doWork ret maxCost pairs

def OracleState.runOps (os : OracleState) : List OracleOp → Option OracleState
  | [] => some os
  | op :: rest =>
    match os.stepOp op with
    | none => none
    | some os' => os'.runOps rest

theorem OracleState.init_wf (mc ms ac : Nat) :
    (OracleState.init mc ms ac).graph.WellFormed :=
  TxGraphState.init_wf mc ms

theorem OracleState.startStaging_wf (os : OracleState) (h : os.graph.WellFormed) :
    os.startStaging.graph.WellFormed := by
  unfold OracleState.startStaging
  split
  · exact h
  · exact TxGraphState.startStaging_wf os.graph h

theorem OracleState.commitStaging_wf (os : OracleState) (h : os.graph.WellFormed) :
    os.commitStaging.graph.WellFormed := by
  unfold OracleState.commitStaging
  split
  · exact TxGraphState.commitStaging_wf os.graph h
  · exact h

theorem OracleState.abortStaging_wf (os : OracleState) (h : os.graph.WellFormed) :
    os.abortStaging.graph.WellFormed :=
  TxGraphState.abortStaging_wf os.graph h

theorem OracleState.doWork_wf (os os' : OracleState) (ret : Bool) (maxCost : Nat)
    (pairs : List (Bool × Nat × List Nat))
    (h : os.graph.WellFormed) (hd : os.doWork ret maxCost pairs = some os') :
    os'.graph.WellFormed := by
  rw [(OracleState.doWork_graph os os' ret maxCost pairs hd).1]
  exact h

theorem OracleState.stepOp_wf (os os' : OracleState) (op : OracleOp)
    (h : os.graph.WellFormed) (hs : os.stepOp op = some os') :
    os'.graph.WellFormed := by
  cases op with
  | addTransaction id fr txid =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.addTransaction_wf os id fr txid h
  | addDependency p c =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.addDependency_wf os p c h
  | removeTransaction id =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.removeTransaction_wf os id h
  | destroyRef id =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.destroyRef_wf os id h
  | setTransactionFee id fee =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.setTransactionFee_wf os id fee h
  | startStaging =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.startStaging_wf os h
  | commitStaging =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.commitStaging_wf os h
  | abortStaging =>
    simp only [OracleState.stepOp, Option.some.injEq] at hs
    subst hs; exact OracleState.abortStaging_wf os h
  | applyTrim removed =>
    exact OracleState.applyTrim_wf os os' removed h hs
  | doWork ret maxCost pairs =>
    exact OracleState.doWork_wf os os' ret maxCost pairs h hs

theorem OracleState.runOps_wf (os os' : OracleState) (ops : List OracleOp)
    (h : os.graph.WellFormed) (hr : os.runOps ops = some os') :
    os'.graph.WellFormed := by
  induction ops generalizing os with
  | nil =>
    simp only [OracleState.runOps, Option.some.injEq] at hr
    subst hr; exact h
  | cons op rest ih =>
    unfold OracleState.runOps at hr
    cases hs : os.stepOp op with
    | none => rw [hs] at hr; contradiction
    | some os1 =>
      rw [hs] at hr
      exact ih os1 (OracleState.stepOp_wf os os1 op h hs) hr

/-! Per-mutation composition corollaries -/

theorem addTransaction_preserves_cluster_linearize (os : OracleState) (hwf : os.graph.WellFormed)
    (id : Nat) (fr : FeeFrac) (txid : Nat) (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    ClusterLinearizeSound (os.addTransaction id fr txid) isTop sub maxCost rngSeed ord oldLin isTopo :=
  oracle_cluster_linearize_sound _ (OracleState.addTransaction_wf os id fr txid hwf)
    isTop sub maxCost rngSeed ord oldLin isTopo

theorem addDependency_preserves_cluster_linearize (os : OracleState) (hwf : os.graph.WellFormed)
    (p c : Nat) (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    ClusterLinearizeSound (os.addDependency p c) isTop sub maxCost rngSeed ord oldLin isTopo :=
  oracle_cluster_linearize_sound _ (OracleState.addDependency_wf os p c hwf)
    isTop sub maxCost rngSeed ord oldLin isTopo

theorem removeTransaction_preserves_cluster_linearize (os : OracleState) (hwf : os.graph.WellFormed)
    (id : Nat) (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    ClusterLinearizeSound (os.removeTransaction id) isTop sub maxCost rngSeed ord oldLin isTopo :=
  oracle_cluster_linearize_sound _ (OracleState.removeTransaction_wf os id hwf)
    isTop sub maxCost rngSeed ord oldLin isTopo

theorem setTransactionFee_preserves_cluster_linearize (os : OracleState) (hwf : os.graph.WellFormed)
    (id : Nat) (fee : Int) (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    ClusterLinearizeSound (os.setTransactionFee id fee) isTop sub maxCost rngSeed ord oldLin isTopo :=
  oracle_cluster_linearize_sound _ (OracleState.setTransactionFee_wf os id fee hwf)
    isTop sub maxCost rngSeed ord oldLin isTopo

theorem applyTrim_preserves_cluster_linearize (os os' : OracleState) (hwf : os.graph.WellFormed)
    (removed : List Nat) (ht : os.applyTrim removed = some os')
    (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    ClusterLinearizeSound os' isTop sub maxCost rngSeed ord oldLin isTopo :=
  oracle_cluster_linearize_sound os' (OracleState.applyTrim_wf os os' removed hwf ht)
    isTop sub maxCost rngSeed ord oldLin isTopo

theorem doWork_preserves_cluster_linearize (os os' : OracleState) (hwf : os.graph.WellFormed)
    (ret : Bool) (maxCostWork : Nat) (pairs : List (Bool × Nat × List Nat))
    (hd : os.doWork ret maxCostWork pairs = some os')
    (isTop : Bool) (sub : Mask128)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering)
    (oldLin : List Nat) (isTopo : Bool) :
    (os'.graph.levelState isTop).toClusterDepGraph sub =
      (os.graph.levelState isTop).toClusterDepGraph sub ∧
    ClusterLinearizeSound os' isTop sub maxCost rngSeed ord oldLin isTopo := by
  have hgr := (OracleState.doWork_graph os os' ret maxCostWork pairs hd).1
  refine ⟨by rw [hgr], ?_⟩
  exact oracle_cluster_linearize_sound os' (OracleState.doWork_wf os os' ret maxCostWork pairs hwf hd)
    isTop sub maxCost rngSeed ord oldLin isTopo

/-- End-to-end stateful trace theorem: starting from `OracleState.init`, after ANY sequence of
    stateful `TxGraph` mutations (`addTransaction`, `addDependency`, `removeTransaction`,
    `destroyRef`, `setTransactionFee`, `startStaging`, `commitStaging`, `abortStaging`,
    `applyTrim`, `doWork`), every cluster's dependency graph is valid & acyclic,
    `ClusterLinearize.linearize` produces a valid topological permutation with a monotone
    `chunkWithMask` feerate diagram, and whenever optimal quality is achieved its diagram
    globally dominates every topological ordering (including any `verifyCluster`-verified
    linearization) and is unique up to diagram equivalence. -/
theorem oracle_trace_cluster_linearize_end_to_end
    (mc ms ac : Nat) (ops : List OracleOp) (os' : OracleState)
    (hr : (OracleState.init mc ms ac).runOps ops = some os')
    (isTop : Bool) (id : Nat)
    (maxCost : Nat) (rngSeed : UInt64) (ord : Nat → Nat → Ordering) :
    let g := os'.graph.levelState isTop
    let sub := g.clusterMask id
    let cg := g.clusterDepGraph id
    let res := ClusterLinearize.linearize cg maxCost rngSeed ord [] false
    ClusterLinearizeSound os' isTop sub maxCost rngSeed ord [] false ∧
    (res.2.1 = true →
      (∀ got requireOpt, g.existsTx id = true →
        verifyCluster os'.graph isTop id got requireOpt = true →
        (compareChunks ((g.chunkLin res.1).map Prod.snd) ((g.chunkLin got).map Prod.snd)).isGe = true) ∧
      (∀ maxCost2 seed2 ord2,
        (ClusterLinearize.linearize cg maxCost2 seed2 ord2 [] false).2.1 = true →
        compareChunks ((g.chunkLin res.1).map Prod.snd)
          ((g.chunkLin (ClusterLinearize.linearize cg maxCost2 seed2 ord2 [] false).1).map Prod.snd) = .eq)) := by
  have hwf : os'.graph.WellFormed :=
    OracleState.runOps_wf (OracleState.init mc ms ac) os' ops (OracleState.init_wf mc ms ac) hr
  have hsound := oracle_cluster_linearize_sound os' hwf isTop
    ((os'.graph.levelState isTop).clusterMask id) maxCost rngSeed ord [] false
  refine ⟨hsound, ?_⟩
  intro hopt
  refine ⟨?_, ?_⟩
  · intro got requireOpt hex hv
    have htp := verifyCluster_to_topoPerm os'.graph isTop id got requireOpt hwf hex hv
    exact hsound.2.2.2.2.2.2 (fun hne _ => absurd rfl hne) hopt got htp
  · intro maxCost2 seed2 ord2 hopt2
    exact txgraph_cluster_linearize_unique_optimal_diagram
      (os'.graph.levelState isTop) ((os'.graph.levelState isTop).clusterMask id)
      (os'.graph.level_WellFormed isTop hwf)
      maxCost maxCost2 rngSeed seed2 ord ord2 [] [] false false
      (fun hne _ => absurd rfl hne) (fun hne _ => absurd rfl hne) hopt hopt2

end TxGraph
