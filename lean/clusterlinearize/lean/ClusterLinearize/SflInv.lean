import ClusterLinearize.SflBase
import ClusterLinearize.SflForest
import ClusterLinearize.SflOutput

open Common

namespace ClusterLinearize

def inV (g : DepGraph) (x : Nat) : Prop := maskHas g.used x = true

def redpar (g : DepGraph) (p c : Nat) : Prop :=
  maskHas g.used c = true ∧ maskHas (g.getReducedParents c) p = true

def SpanningForestState.act (st : SpanningForestState) (p c : Nat) : Prop :=
  maskHas (st.activeChildren.getD p 0) c = true

def SpanningForestState.slot (st : SpanningForestState) (x : Nat) : Nat :=
  st.txChunkIdx.getD x 0

def SpanningForestState.info (st : SpanningForestState) (s : Nat) : SetInfo :=
  st.setInfo.getD s SetInfo.empty

def SpanningForestState.depSlot (st : SpanningForestState) (p c : Nat) : Nat :=
  (st.depTopIdx.getD p #[]).getD c 0

def SpanningForestState.isChunk (st : SpanningForestState) (s : Nat) : Prop :=
  maskHas st.chunkIdxs s = true

structure GraphWF (g : DepGraph) : Prop where
  valid : ValidAcyclic g
  usedLt : ∀ x, maskHas g.used x = true → x < g.fees.size

structure Inv (g : DepGraph) (st : SpanningForestState) : Prop where
  txIdxs : st.txIdxs = g.used
  posRange : st.posRange = g.fees.size
  numTx : st.numTx = (maskToList g.used).length
  parents : ∀ x, inV g x → st.txParents.getD x 0 = g.getReducedParents x
  children : ∀ x, inV g x → ∀ c, maskHas (st.txChildren.getD x 0) c = true ↔ redpar g x c
  szChunk : st.txChunkIdx.size = g.fees.size
  szAct : st.activeChildren.size = g.fees.size
  szDep : st.depTopIdx.size = g.fees.size
  szDepRow : ∀ x, x < g.fees.size → (st.depTopIdx.getD x #[]).size = g.fees.size
  szInfo : st.setInfo.size = st.numTx
  szUp : st.reachableUp.size = st.numTx
  szDown : st.reachableDown.size = st.numTx
  actEdge : ∀ p c, st.act p c → redpar g p c
  forest : Forest st.act
  chunk : ∀ x, inV g x → st.slot x < st.numTx ∧ st.isChunk (st.slot x) ∧
    (∀ y, maskHas (st.info (st.slot x)).transactions y = true ↔ inV g y ∧ Conn st.act x y) ∧
    (st.info (st.slot x)).feerate = maskFee g (st.info (st.slot x)).transactions
  slotConn : ∀ x y, inV g x → inV g y → Conn st.act x y → st.slot x = st.slot y
  chunkSlot : ∀ s, st.isChunk s → s < st.numTx ∧ ∃ x, inV g x ∧ st.slot x = s
  dep : ∀ p c, st.act p c → st.depSlot p c < st.numTx ∧ ¬st.isChunk (st.depSlot p c) ∧
    (∀ y, maskHas (st.info (st.depSlot p c)).transactions y = true ↔
      inV g y ∧ Conn (edgeMinus st.act p c) p y) ∧
    (st.info (st.depSlot p c)).feerate = maskFee g (st.info (st.depSlot p c)).transactions
  depInj : ∀ p c p' c', st.act p c → st.act p' c' → st.depSlot p c = st.depSlot p' c' → p = p' ∧ c = c'
  up : ∀ s, st.isChunk s → ∀ y, maskHas (st.reachableUp.getD s 0) y = true ↔
    (∃ x, maskHas (st.info s).transactions x = true ∧ redpar g y x) ∧
      maskHas (st.info s).transactions y = false
  down : ∀ s, st.isChunk s → ∀ y, maskHas (st.reachableDown.getD s 0) y = true ↔
    (∃ x, maskHas (st.info s).transactions x = true ∧ redpar g x y) ∧
      maskHas (st.info s).transactions y = false

theorem redpar_parent_inV {g : DepGraph} (hg : GraphWF g) {p c : Nat} (h : redpar g p c) : inV g p := by
  have ⟨ha, _⟩ := reducedParents_sub_anc g hg.valid c p h.1 h.2
  exact hg.valid.ancClosed c p h.1 ha

theorem redpar_ne {g : DepGraph} (hg : GraphWF g) {p c : Nat} (h : redpar g p c) : p ≠ c :=
  (reducedParents_sub_anc g hg.valid c p h.1 h.2).2

theorem redpar_anc {g : DepGraph} (hg : GraphWF g) {p c : Nat} (h : redpar g p c) :
    maskHas (g.ancestors c) p = true :=
  (reducedParents_sub_anc g hg.valid c p h.1 h.2).1

theorem Inv.act_inV {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {a b : Nat} (h : st.act a b) : inV g a ∧ inV g b :=
  ⟨redpar_parent_inV hg (hI.actEdge a b h), (hI.actEdge a b h).1⟩

theorem conn_inV_of {g : DepGraph} {E : Nat → Nat → Prop} (hE : ∀ a b, E a b → inV g a ∧ inV g b)
    {x y : Nat} (hx : inV g x) (h : Conn E x y) : inV g y := by
  induction h with
  | refl => exact hx
  | fwd _ he _ => exact (hE _ _ he).2
  | bwd _ he _ => exact (hE _ _ he).1

theorem Inv.conn_inV {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {x y : Nat} (hx : inV g x) (h : Conn st.act x y) : inV g y :=
  conn_inV_of (fun _a _b hab => hI.act_inV hg hab) hx h

theorem Inv.mem_chunk {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x : Nat} (hx : inV g x)
    (y : Nat) : maskHas (st.info (st.slot x)).transactions y = true ↔ inV g y ∧ Conn st.act x y :=
  (hI.chunk x hx).2.2.1 y

theorem Inv.slot_ne {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x y : Nat}
    (hx : inV g x) (hy : inV g y) (hxy : ¬Conn st.act x y) : st.slot x ≠ st.slot y := by
  intro heq
  apply hxy
  have h1 : maskHas (st.info (st.slot y)).transactions y = true :=
    (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩
  rw [← heq] at h1
  exact ((hI.mem_chunk hx y).mp h1).2

theorem Inv.depSlot_ne_slot {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {a b x : Nat}
    (hab : st.act a b) (hx : inV g x) : st.depSlot a b ≠ st.slot x := by
  intro heq
  have h1 := (hI.dep a b hab).2.1
  rw [heq] at h1
  exact h1 (hI.chunk x hx).2.1

theorem Inv.chunk_mem_slot {g : DepGraph} {st : SpanningForestState} (_hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) {y : Nat} (hy : maskHas (st.info s).transactions y = true) :
    inV g y ∧ st.slot y = s := by
  obtain ⟨_, x, hx, rfl⟩ := hI.chunkSlot s hs
  have ⟨hyV, hc⟩ := (hI.mem_chunk hx y).mp hy
  exact ⟨hyV, (hI.slotConn x y hx hyV hc).symm⟩

theorem Inv.inV_lt {g : DepGraph} (hg : GraphWF g) {x : Nat} (hx : inV g x) : x < g.fees.size :=
  hg.usedLt x hx

end ClusterLinearize
