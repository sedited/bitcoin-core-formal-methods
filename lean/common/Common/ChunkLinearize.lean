import Common.FeeFrac

open Common

namespace Common.ChunkLinearize

structure GraphOps where
  feeRate : Nat → FeeFrac
  ancestors : Nat → Nat
  descendants : Nat → Nat

def absorbChunk (cur : FeeFrac) : List FeeFrac → List FeeFrac
  | [] => [cur]
  | top :: rest =>
    if feeRateLt top cur then
      absorbChunk (FeeFrac.add top cur) rest
    else
      cur :: top :: rest

def chunkListRev : List FeeFrac → List FeeFrac → List FeeFrac
  | [], acc => acc
  | x :: rest, acc => chunkListRev rest (absorbChunk x acc)

def chunkList (xs : List FeeFrac) : List FeeFrac :=
  (chunkListRev xs []).reverse

def chunkLinearization (g : GraphOps) (lin : List Nat) : List FeeFrac :=
  chunkList (lin.map g.feeRate)

structure Group where
  txs : List Nat
  mask : Nat
  deps : Nat
  fr : FeeFrac
  deriving Repr, BEq

def bubbleGroupRev (cur : Group) (after : List Group) : List Group → List Group
  | [] => after.reverse ++ [cur]
  | prev :: before =>
    if feeRateLt prev.fr cur.fr then
      if (cur.deps &&& prev.mask) != 0 then
        let merged : Group := {
          txs := prev.txs ++ cur.txs
          mask := prev.mask ||| cur.mask
          deps := prev.deps ||| cur.deps
          fr := FeeFrac.add prev.fr cur.fr
        }
        bubbleGroupRev merged after before
      else
        bubbleGroupRev cur (prev :: after) before
    else
      after.reverse ++ (cur :: prev :: before)

def postLinearizePassGroups (g : GraphOps) (rev : Bool) (lin : List Nat) : List Group :=
  let order := if rev then lin.reverse else lin
  let groupsRev := order.foldl (fun acc idx =>
    let fr0 := g.feeRate idx
    let fr := if rev then fr0.negFee else fr0
    let deps := if rev then g.descendants idx else g.ancestors idx
    let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := deps, fr := fr }
    bubbleGroupRev cur [] acc
  ) []
  groupsRev.reverse

def postLinearizePass (g : GraphOps) (rev : Bool) (lin : List Nat) : List Nat :=
  let flat := ((postLinearizePassGroups g rev lin).map Group.txs).flatten
  if rev then flat.reverse else flat

def postLinearize (g : GraphOps) (lin : List Nat) : List Nat :=
  let afterBack := postLinearizePass g true lin
  postLinearizePass g false afterBack

def MonotoneChunks : List FeeFrac → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => feeRateLe b a = true ∧ MonotoneChunks (b :: rest)

def StackSorted : List FeeFrac → Prop
  | [] => True
  | [_] => True
  | top :: next :: rest => feeRateLe top next = true ∧ StackSorted (next :: rest)

theorem absorbChunk_sum (cur : FeeFrac) (acc : List FeeFrac) :
    sumFeeFrac (absorbChunk cur acc) = FeeFrac.add cur (sumFeeFrac acc) := by
  induction acc generalizing cur with
  | nil => simp [absorbChunk, sumFeeFrac]
  | cons top rest ih =>
    simp only [absorbChunk]
    split
    · rw [ih]
      simp only [sumFeeFrac, FeeFrac.add]
      congr 1 <;> omega
    · simp only [sumFeeFrac, FeeFrac.add]

theorem chunkListRev_sum (xs acc : List FeeFrac) :
    sumFeeFrac (chunkListRev xs acc) = FeeFrac.add (sumFeeFrac xs) (sumFeeFrac acc) := by
  induction xs generalizing acc with
  | nil =>
    simp only [chunkListRev, sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.zero_add]
  | cons x rest ih =>
    simp only [chunkListRev, ih, absorbChunk_sum, sumFeeFrac, FeeFrac.add]
    congr 1 <;> omega

theorem sumFeeFrac_reverse (xs : List FeeFrac) :
    sumFeeFrac xs.reverse = sumFeeFrac xs := by
  induction xs with
  | nil => simp [sumFeeFrac]
  | cons x rest ih =>
    simp only [List.reverse_cons, sumFeeFrac_append, ih, sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    congr 1 <;> omega

theorem chunkList_sum (xs : List FeeFrac) :
    sumFeeFrac (chunkList xs) = sumFeeFrac xs := by
  unfold chunkList
  rw [sumFeeFrac_reverse, chunkListRev_sum]
  cases sumFeeFrac xs
  simp [sumFeeFrac, FeeFrac.empty, FeeFrac.add]

theorem chunkLinearization_sum (g : GraphOps) (lin : List Nat) :
    sumFeeFrac (chunkLinearization g lin) = sumFeeFrac (lin.map g.feeRate) :=
  chunkList_sum (lin.map g.feeRate)

theorem absorbChunk_allPos (cur : FeeFrac) (acc : List FeeFrac)
    (hcur : 0 < cur.size) (hacc : AllPos acc) :
    AllPos (absorbChunk cur acc) := by
  induction acc generalizing cur with
  | nil =>
    intro x hx
    simp [absorbChunk] at hx
    subst hx; exact hcur
  | cons top rest ih =>
    simp only [absorbChunk]
    split
    · apply ih
      · have htop : 0 < top.size := hacc top (by simp)
        simp [FeeFrac.add]; omega
      · intro x hx; exact hacc x (by simp [hx])
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | htop | hr
      · exact hcur
      · rw [htop]; exact hacc top (by simp)
      · exact hacc x (by simp [hr])

theorem chunkListRev_allPos (xs acc : List FeeFrac)
    (hxs : AllPos xs) (hacc : AllPos acc) :
    AllPos (chunkListRev xs acc) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    exact ih (absorbChunk x acc) (fun y hy => hxs y (by simp [hy])) (absorbChunk_allPos x acc (hxs x (by simp)) hacc)

theorem allPos_reverse {xs : List FeeFrac} (h : AllPos xs) : AllPos xs.reverse := by
  intro x hx
  exact h x (List.mem_reverse.mp hx)

theorem chunkList_allPos (xs : List FeeFrac) (h : AllPos xs) : AllPos (chunkList xs) :=
  allPos_reverse (chunkListRev_allPos xs [] h (fun _ hx => by simp at hx))

theorem chunkLinearization_allPos (g : GraphOps) (lin : List Nat)
    (h : AllPos (lin.map g.feeRate)) : AllPos (chunkLinearization g lin) :=
  chunkList_allPos (lin.map g.feeRate) h

theorem absorbChunk_sorted (cur : FeeFrac) (acc : List FeeFrac) (hs : StackSorted acc) :
    StackSorted (absorbChunk cur acc) := by
  induction acc generalizing cur with
  | nil => simp [absorbChunk, StackSorted]
  | cons top rest ih =>
    simp only [absorbChunk]
    split
    · apply ih
      cases rest with
      | nil => trivial
      | cons _ _ => exact hs.2
    · rename_i hnot
      simp only [StackSorted]
      refine ⟨?_, hs⟩
      simp only [feeRateLt, decide_eq_true_eq] at hnot
      simp only [feeRateLe, decide_eq_true_eq]
      omega

theorem chunkListRev_sorted (xs acc : List FeeFrac) (hs : StackSorted acc) :
    StackSorted (chunkListRev xs acc) := by
  induction xs generalizing acc with
  | nil => exact hs
  | cons x rest ih =>
    exact ih (absorbChunk x acc) (absorbChunk_sorted x acc hs)

theorem monotone_append_singleton (xs : List FeeFrac) (y : FeeFrac)
    (hm : MonotoneChunks xs)
    (hlast : ∀ a, xs.getLast? = some a → feeRateLe y a = true) :
    MonotoneChunks (xs ++ [y]) := by
  induction xs with
  | nil => simp [MonotoneChunks]
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, MonotoneChunks]
      exact ⟨hlast x (by simp), trivial⟩
    | cons z zs =>
      simp only [List.cons_append, MonotoneChunks] at hm ⊢
      refine ⟨hm.1, ih hm.2 ?_⟩
      intro a ha
      apply hlast a
      simp [ha]

theorem stackSorted_reverse_monotone (xs : List FeeFrac) (hs : StackSorted xs) :
    MonotoneChunks xs.reverse := by
  induction xs with
  | nil => simp [MonotoneChunks]
  | cons x rest ih =>
    simp only [List.reverse_cons]
    cases rest with
    | nil => simp [MonotoneChunks]
    | cons y ys =>
      apply monotone_append_singleton (y :: ys).reverse x (ih hs.2)
      intro a ha
      have hlast : (y :: ys).reverse.getLast? = some y := by
        simp [List.reverse_cons]
      rw [hlast] at ha
      cases ha
      exact hs.1

theorem chunkList_monotone (xs : List FeeFrac) : MonotoneChunks (chunkList xs) :=
  stackSorted_reverse_monotone _ (chunkListRev_sorted xs [] trivial)

theorem chunkLinearization_monotone (g : GraphOps) (lin : List Nat) :
    MonotoneChunks (chunkLinearization g lin) :=
  chunkList_monotone (lin.map g.feeRate)

def noDepRel (rel : Nat → Nat → Prop) : List Nat → Prop
  | [] => True
  | u :: rest => (∀ v ∈ rest, ¬ rel u v) ∧ noDepRel rel rest

theorem noDepRel_append (rel : Nat → Nat → Prop) (a b : List Nat) :
    noDepRel rel (a ++ b) ↔ noDepRel rel a ∧ noDepRel rel b ∧ (∀ u ∈ a, ∀ v ∈ b, ¬ rel u v) := by
  induction a with
  | nil => simp [noDepRel]
  | cons x xs ih =>
    simp only [List.cons_append, noDepRel, List.mem_append, List.mem_cons]
    rw [ih]
    constructor
    · rintro ⟨hx, ⟨ha, hb, hab⟩⟩
      refine ⟨⟨fun v hv => hx v (Or.inl hv), ha⟩, hb, ?_⟩
      intro u hu v hv
      rcases hu with rfl | hxs
      · exact hx v (Or.inr hv)
      · exact hab u hxs v hv
    · rintro ⟨⟨hx, ha⟩, hb, hab⟩
      refine ⟨fun v hv => ?_, ⟨ha, hb, fun u hu v hv => hab u (Or.inr hu) v hv⟩⟩
      rcases hv with hxs | hvb
      · exact hx v hxs
      · exact hab x (Or.inl rfl) v hvb

theorem noDepRel_reverse (rel : Nat → Nat → Prop) (a : List Nat) :
    noDepRel rel a.reverse ↔ noDepRel (fun u v => rel v u) a := by
  induction a with
  | nil => simp [noDepRel]
  | cons x xs ih =>
    simp only [List.reverse_cons, noDepRel_append, noDepRel, List.mem_reverse, List.mem_singleton]
    rw [ih]
    constructor
    · rintro ⟨hxs, _, hrel⟩
      exact ⟨fun v hv => hrel v hv x rfl, hxs⟩
    · rintro ⟨hx, hxs⟩
      refine ⟨hxs, ⟨fun _ h => by simp at h, trivial⟩, ?_⟩
      intro u hu v hv
      subst hv
      exact hx u hu

def bitInMask (mask i : Nat) : Prop := (mask &&& (1 <<< i)) ≠ 0

theorem nat_and_lor_self_left {a m1 m2 : Nat} (h : (a &&& m1) = a) :
    (a &&& (m1 ||| m2)) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun x => Nat.testBit x k) h
  simp only [Nat.testBit_and, Nat.testBit_or] at hk ⊢
  cases ha : Nat.testBit a k <;> cases hm : Nat.testBit m1 k <;> simp_all

theorem nat_and_lor_self_right {a m1 m2 : Nat} (h : (a &&& m2) = a) :
    (a &&& (m1 ||| m2)) = a := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hk := congrArg (fun x => Nat.testBit x k) h
  simp only [Nat.testBit_and, Nat.testBit_or] at hk ⊢
  cases ha : Nat.testBit a k <;> cases hm : Nat.testBit m2 k <;> simp_all

theorem nat_land_eq_zero_of_sub {m1 m2 : Nat} (h : (m1 &&& m2) = 0)
    {a b : Nat} (ha : (a &&& m1) = a) (hb : (b &&& m2) = b) :
    (a &&& b) = 0 := by
  have : a &&& b = (a &&& m1) &&& (b &&& m2) := by rw [ha, hb]
  rw [this]
  have h1 : (a &&& m1) &&& (b &&& m2) = (a &&& b) &&& (m1 &&& m2) := by
    rw [Nat.and_assoc, ← Nat.and_assoc m1 b m2, Nat.and_comm m1 b, Nat.and_assoc b m1 m2, ← Nat.and_assoc]
  rw [h1, h, Nat.and_zero]

def GroupValid (depsFn : Nat → Nat) (gr : Group) : Prop :=
  (∀ x ∈ gr.txs, (1 <<< x &&& gr.mask) = 1 <<< x) ∧
  (∀ x ∈ gr.txs, (depsFn x &&& gr.deps) = depsFn x)

def GroupsValid (depsFn : Nat → Nat) (gs : List Group) : Prop :=
  ∀ gr ∈ gs, GroupValid depsFn gr

def GroupsFlat (gs : List Group) : List Nat :=
  (gs.map Group.txs).flatten

theorem groupValid_merge (depsFn : Nat → Nat) (p c : Group)
    (hp : GroupValid depsFn p) (hc : GroupValid depsFn c) :
    GroupValid depsFn { txs := p.txs ++ c.txs, mask := p.mask ||| c.mask, deps := p.deps ||| c.deps, fr := FeeFrac.add p.fr c.fr } := by
  constructor
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hxp | hxc
    · exact nat_and_lor_self_left (hp.1 x hxp)
    · exact nat_and_lor_self_right (hc.1 x hxc)
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hxp | hxc
    · exact nat_and_lor_self_left (hp.2 x hxp)
    · exact nat_and_lor_self_right (hc.2 x hxc)

theorem bubbleGroupRev_preserves_valid (depsFn : Nat → Nat) (cur : Group) (after before : List Group)
    (hcur : GroupValid depsFn cur) (hafter : GroupsValid depsFn after) (hbefore : GroupsValid depsFn before) :
    GroupsValid depsFn (bubbleGroupRev cur after before) := by
  induction before generalizing cur after with
  | nil =>
    intro gr hgr
    simp only [bubbleGroupRev, List.mem_append, List.mem_reverse, List.mem_singleton] at hgr
    rcases hgr with h | rfl
    · exact hafter gr h
    · exact hcur
  | cons prev rest ih =>
    simp only [bubbleGroupRev]
    have hprev : GroupValid depsFn prev := hbefore prev (by simp)
    have hrest : GroupsValid depsFn rest := fun gr hgr => hbefore gr (by simp [hgr])
    split
    · split
      · exact ih _ after (groupValid_merge depsFn prev cur hprev hcur) hafter hrest
      · apply ih cur (prev :: after) hcur _ hrest
        intro gr hgr
        simp only [List.mem_cons] at hgr
        rcases hgr with rfl | h
        · exact hprev
        · exact hafter gr h
    · intro gr hgr
      simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hgr
      rcases hgr with h | rfl | rfl | h
      · exact hafter gr h
      · exact hcur
      · exact hprev
      · exact hrest gr h

theorem bubbleGroupRev_preserves_noDep (depsFn : Nat → Nat) (cur : Group) (after before : List Group)
    (hcur : GroupValid depsFn cur) (hafter : GroupsValid depsFn after) (hbefore : GroupsValid depsFn before)
    (htopo : noDepRel (fun u v => bitInMask (depsFn u) v) (GroupsFlat (before.reverse ++ cur :: after))) :
    noDepRel (fun u v => bitInMask (depsFn u) v) (GroupsFlat (bubbleGroupRev cur after before).reverse) := by
  induction before generalizing cur after with
  | nil =>
    simpa [bubbleGroupRev] using htopo
  | cons prev rest ih =>
    have hprev : GroupValid depsFn prev := hbefore prev (by simp)
    have hrest : GroupsValid depsFn rest := fun gr hgr => hbefore gr (by simp [hgr])
    simp only [bubbleGroupRev]
    split
    · split
      · apply ih _ after (groupValid_merge depsFn prev cur hprev hcur) hafter hrest
        have heq : GroupsFlat (rest.reverse ++ { txs := prev.txs ++ cur.txs, mask := prev.mask ||| cur.mask, deps := prev.deps ||| cur.deps, fr := FeeFrac.add prev.fr cur.fr } :: after) =
                   GroupsFlat ((prev :: rest).reverse ++ cur :: after) := by
          simp [GroupsFlat, List.reverse_cons, List.map_append, List.flatten_append, List.append_assoc]
        rw [heq]
        exact htopo
      · rename_i hnoov
        have hzero : (cur.deps &&& prev.mask) = 0 := by
          simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hnoov
          exact hnoov
        apply ih cur (prev :: after) hcur
          (fun gr hgr => by simp only [List.mem_cons] at hgr; rcases hgr with rfl | h; exact hprev; exact hafter gr h)
          hrest
        have hflat1 : GroupsFlat ((prev :: rest).reverse ++ cur :: after) =
                      GroupsFlat rest.reverse ++ ((prev.txs ++ cur.txs) ++ GroupsFlat after) := by
          simp [GroupsFlat, List.reverse_cons, List.map_append, List.flatten_append, List.append_assoc]
        have hflat2 : GroupsFlat (rest.reverse ++ cur :: prev :: after) =
                      GroupsFlat rest.reverse ++ ((cur.txs ++ prev.txs) ++ GroupsFlat after) := by
          simp [GroupsFlat, List.map_append, List.flatten_append, List.append_assoc]
        rw [hflat1] at htopo
        rw [hflat2]
        rw [noDepRel_append] at htopo ⊢
        rcases htopo with ⟨hr, hmid, hrmid⟩
        rw [noDepRel_append] at hmid ⊢
        rcases hmid with ⟨hpc, ha, hpca⟩
        rw [noDepRel_append] at hpc ⊢
        rcases hpc with ⟨hp, hc, _⟩
        refine ⟨hr, ⟨⟨hc, hp, ?_⟩, ha, ?_⟩, ?_⟩
        · intro u hu v hv
          unfold bitInMask
          have h1 : (depsFn u &&& cur.deps) = depsFn u := hcur.2 u hu
          have h2 : ((1 <<< v) &&& prev.mask) = 1 <<< v := hprev.1 v hv
          have hdisj := nat_land_eq_zero_of_sub hzero h1 h2
          simp [hdisj]
        · intro u hu v hv
          apply hpca u _ v hv
          simp only [List.mem_append] at hu ⊢
          exact hu.symm
        · intro u hu v hv
          apply hrmid u hu v _
          simp only [List.mem_append] at hv ⊢
          rcases hv with (hc' | hp') | ha'
          · exact Or.inl (Or.inr hc')
          · exact Or.inl (Or.inl hp')
          · exact Or.inr ha'
    · simpa [List.reverse_append, List.append_assoc] using htopo

theorem bubbleGroupRev_mem_flat (c : Group) (a b : List Group) (x : Nat) :
    x ∈ GroupsFlat (bubbleGroupRev c a b).reverse ↔ x ∈ GroupsFlat (b.reverse ++ c :: a) := by
  induction b generalizing c a with
  | nil => simp [bubbleGroupRev]
  | cons p r ihr =>
    simp only [bubbleGroupRev]
    split
    · split
      · rw [ihr]
        simp [GroupsFlat, List.reverse_cons, List.map_append, List.flatten_append, List.mem_append]
      · rw [ihr]
        simp only [GroupsFlat, List.reverse_cons, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, List.map_nil, List.flatten_nil, List.append_nil, List.mem_append]
        constructor
        · rintro (hr | hc | hp | ha)
          · exact Or.inl (Or.inl hr)
          · exact Or.inr (Or.inl hc)
          · exact Or.inl (Or.inr hp)
          · exact Or.inr (Or.inr ha)
        · rintro ((hr | hp) | (hc | ha))
          · exact Or.inl hr
          · exact Or.inr (Or.inr (Or.inl hp))
          · exact Or.inr (Or.inl hc)
          · exact Or.inr (Or.inr (Or.inr ha))
    · simp only [GroupsFlat, List.reverse_append, List.reverse_reverse, List.reverse_cons,
        List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.nil_append, List.append_assoc]

def TopoValid (g : GraphOps) (lin : List Nat) : Prop :=
  noDepRel (fun u v => bitInMask (g.ancestors u) v) lin

def GraphOpsSymmetric (g : GraphOps) : Prop :=
  ∀ u v, bitInMask (g.ancestors u) v ↔ bitInMask (g.descendants v) u

theorem postLinearizePass_preserves_topo_fwd (g : GraphOps) (lin : List Nat)
    (htopo : TopoValid g lin) :
    TopoValid g (postLinearizePass g false lin) := by
  unfold postLinearizePass postLinearizePassGroups TopoValid at *
  simp only [Bool.false_eq_true, ite_false]
  suffices h : ∀ (rem : List Nat) (accRev : List Group),
      GroupsValid g.ancestors accRev →
      noDepRel (fun u v => bitInMask (g.ancestors u) v) (GroupsFlat accRev.reverse ++ rem) →
      let res := (rem.foldl (fun acc idx =>
        let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := g.ancestors idx, fr := g.feeRate idx }
        bubbleGroupRev cur [] acc
      ) accRev).reverse
      GroupsValid g.ancestors res ∧
      noDepRel (fun u v => bitInMask (g.ancestors u) v) (GroupsFlat res) by
    exact (h lin [] (fun _ hx => by simp at hx) (by simpa [GroupsFlat] using htopo)).2
  intro rem
  induction rem with
  | nil =>
    intro accRev hval ht
    simp only [List.foldl_nil, List.append_nil] at ht ⊢
    exact ⟨fun gr hgr => hval gr (List.mem_reverse.mp hgr), ht⟩
  | cons idx rest ih =>
    intro accRev hval ht
    simp only [List.foldl_cons]
    let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := g.ancestors idx, fr := g.feeRate idx }
    have hcur : GroupValid g.ancestors cur := by
      constructor
      · intro x hx; simp [cur] at hx; subst hx; exact Nat.and_self _
      · intro x hx; simp [cur] at hx; subst hx; exact Nat.and_self _
    have hsplit : GroupsFlat accRev.reverse ++ idx :: rest =
                  (GroupsFlat (accRev.reverse ++ [cur])) ++ rest := by
      simp [GroupsFlat, cur, List.map_append, List.flatten_append, List.append_assoc]
    rw [hsplit, noDepRel_append] at ht
    have hbub_val := bubbleGroupRev_preserves_valid g.ancestors cur [] accRev hcur (fun _ hx => by simp at hx) hval
    have hbub_topo := bubbleGroupRev_preserves_noDep g.ancestors cur [] accRev hcur (fun _ hx => by simp at hx) hval ht.1
    have hmem_bub : ∀ x, x ∈ GroupsFlat (bubbleGroupRev cur [] accRev).reverse ↔ x ∈ GroupsFlat (accRev.reverse ++ [cur]) :=
      bubbleGroupRev_mem_flat cur [] accRev
    apply ih (bubbleGroupRev cur [] accRev) hbub_val
    rw [noDepRel_append]
    refine ⟨hbub_topo, ht.2.1, ?_⟩
    intro u hu v hv
    exact ht.2.2 u ((hmem_bub u).mp hu) v hv

theorem postLinearizePass_preserves_topo_bwd (g : GraphOps) (hsym : GraphOpsSymmetric g) (lin : List Nat)
    (htopo : TopoValid g lin) :
    TopoValid g (postLinearizePass g true lin) := by
  unfold postLinearizePass postLinearizePassGroups TopoValid at *
  simp only [ite_true]
  rw [noDepRel_reverse]
  have hrev_equiv : ∀ xs, noDepRel (fun u v => bitInMask (g.ancestors v) u) xs ↔
                          noDepRel (fun u v => bitInMask (g.descendants u) v) xs := by
    intro xs
    induction xs with
    | nil => simp [noDepRel]
    | cons x rest ih =>
      simp only [noDepRel, ih]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun v hv => ?_, h2⟩
      · intro h; exact h1 v hv ((hsym v x).mpr h)
      · intro h; exact h1 v hv ((hsym v x).mp h)
  rw [hrev_equiv]
  have hstart : noDepRel (fun u v => bitInMask (g.descendants u) v) lin.reverse := by
    rw [← hrev_equiv, noDepRel_reverse]
    exact htopo
  suffices h : ∀ (rem : List Nat) (accRev : List Group),
      GroupsValid g.descendants accRev →
      noDepRel (fun u v => bitInMask (g.descendants u) v) (GroupsFlat accRev.reverse ++ rem) →
      let res := (rem.foldl (fun acc idx =>
        let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := g.descendants idx, fr := (g.feeRate idx).negFee }
        bubbleGroupRev cur [] acc
      ) accRev).reverse
      GroupsValid g.descendants res ∧
      noDepRel (fun u v => bitInMask (g.descendants u) v) (GroupsFlat res) by
    exact (h lin.reverse [] (fun _ hx => by simp at hx) (by simpa [GroupsFlat] using hstart)).2
  intro rem
  induction rem with
  | nil =>
    intro accRev hval ht
    simp only [List.foldl_nil, List.append_nil] at ht ⊢
    exact ⟨fun gr hgr => hval gr (List.mem_reverse.mp hgr), ht⟩
  | cons idx rest ih =>
    intro accRev hval ht
    simp only [List.foldl_cons]
    let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := g.descendants idx, fr := (g.feeRate idx).negFee }
    have hcur : GroupValid g.descendants cur := by
      constructor
      · intro x hx; simp [cur] at hx; subst hx; exact Nat.and_self _
      · intro x hx; simp [cur] at hx; subst hx; exact Nat.and_self _
    have hsplit : GroupsFlat accRev.reverse ++ idx :: rest =
                  (GroupsFlat (accRev.reverse ++ [cur])) ++ rest := by
      simp [GroupsFlat, cur, List.map_append, List.flatten_append, List.append_assoc]
    rw [hsplit, noDepRel_append] at ht
    have hbub_val := bubbleGroupRev_preserves_valid g.descendants cur [] accRev hcur (fun _ hx => by simp at hx) hval
    have hbub_topo := bubbleGroupRev_preserves_noDep g.descendants cur [] accRev hcur (fun _ hx => by simp at hx) hval ht.1
    have hmem_bub : ∀ x, x ∈ GroupsFlat (bubbleGroupRev cur [] accRev).reverse ↔ x ∈ GroupsFlat (accRev.reverse ++ [cur]) :=
      bubbleGroupRev_mem_flat cur [] accRev
    apply ih (bubbleGroupRev cur [] accRev) hbub_val
    rw [noDepRel_append]
    refine ⟨hbub_topo, ht.2.1, ?_⟩
    intro u hu v hv
    exact ht.2.2 u ((hmem_bub u).mp hu) v hv

theorem postLinearize_preserves_topo (g : GraphOps) (hsym : GraphOpsSymmetric g) (lin : List Nat)
    (htopo : TopoValid g lin) :
    TopoValid g (postLinearize g lin) := by
  unfold postLinearize
  exact postLinearizePass_preserves_topo_fwd g _ (postLinearizePass_preserves_topo_bwd g hsym lin htopo)

theorem allPos_append {a b : List FeeFrac} (ha : AllPos a) (hb : AllPos b) : AllPos (a ++ b) := by
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with h | h
  · exact ha x h
  · exact hb x h

theorem allPos_sum_nonneg (xs : List FeeFrac) (h : AllPos xs) : 0 ≤ (sumFeeFrac xs).size := by
  induction xs with
  | nil => simp [sumFeeFrac, FeeFrac.empty]
  | cons x rest ih =>
    have hx : 0 < x.size := h x (by simp)
    have hr := ih (fun y hy => h y (by simp [hy]))
    simp only [sumFeeFrac, FeeFrac.add]; omega

theorem allPos_sum_pos (xs : List FeeFrac) (h : AllPos xs) (hne : xs ≠ []) : 0 < (sumFeeFrac xs).size := by
  cases xs with
  | nil => contradiction
  | cons x rest =>
    have hx : 0 < x.size := h x (by simp)
    have hr := allPos_sum_nonneg rest (fun y hy => h y (by simp [hy]))
    simp only [sumFeeFrac, FeeFrac.add]; omega

theorem evalDiagramFrom_append_le (a b : List FeeFrac) (ha : AllPos a) (hb : AllPos b)
    (acc : FeeFrac) (p d : Int) (hd : 0 < d)
    (hge : acc.size * d ≤ p) (hle : p ≤ (acc.size + (sumFeeFrac a).size) * d) :
    QVal.eqv (evalDiagramFrom (a ++ b) (allPos_append ha hb) acc p d hd)
             (evalDiagramFrom a ha acc p d hd) := by
  induction a generalizing acc with
  | nil =>
    simp only [List.nil_append, sumFeeFrac, FeeFrac.empty, Int.add_zero] at hle ⊢
    have hp : p = acc.size * d := by omega
    subst hp
    have h1 := evalDiagramFrom_at_start b hb acc d hd
    exact h1
  | cons x rest ih =>
    have hx : 0 < x.size := ha x (by simp)
    have hr : AllPos rest := fun y hy => ha y (by simp [hy])
    by_cases hpx : p ≤ (acc.size + x.size) * d
    · simp only [List.cons_append, evalDiagramFrom, hpx, ite_true, QVal.eqv]
    · simp only [List.cons_append, evalDiagramFrom, hpx, ite_false]
      apply ih hr (FeeFrac.add acc x)
      · simp only [FeeFrac.add]; omega
      · simp only [sumFeeFrac, FeeFrac.add] at hle ⊢
        have hsz : acc.size + x.size + (sumFeeFrac rest).size = acc.size + (x.size + (sumFeeFrac rest).size) := by omega
        rw [hsz]; exact hle

theorem evalDiagramFrom_append_ge (a b : List FeeFrac) (ha : AllPos a) (hb : AllPos b)
    (acc : FeeFrac) (p d : Int) (hd : 0 < d)
    (hge : (acc.size + (sumFeeFrac a).size) * d ≤ p) :
    QVal.eqv (evalDiagramFrom (a ++ b) (allPos_append ha hb) acc p d hd)
             (evalDiagramFrom b hb (FeeFrac.add acc (sumFeeFrac a)) p d hd) := by
  induction a generalizing acc with
  | nil =>
    simp only [List.nil_append, sumFeeFrac, FeeFrac.empty]
    have hacc : FeeFrac.add acc ⟨0, 0⟩ = acc := by cases acc; simp [FeeFrac.add]
    rw [hacc]
    unfold QVal.eqv; rfl
  | cons x rest ih =>
    have hx : 0 < x.size := ha x (by simp)
    have hr : AllPos rest := fun y hy => ha y (by simp [hy])
    have hge1 : (acc.size + x.size) * d ≤ p := by
      have hsr := allPos_sum_nonneg rest hr
      have hmul : (acc.size + x.size) * d ≤ (acc.size + (x.size + (sumFeeFrac rest).size)) * d :=
        Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
      simp only [sumFeeFrac, FeeFrac.add] at hge
      omega
    have hstep := evalDiagramFrom_cons_eq_end_point x (rest ++ b) (allPos_append ha hb) acc p d hd hge1
    have hrec := ih hr (FeeFrac.add acc x) (by
      simp only [sumFeeFrac, FeeFrac.add] at hge ⊢
      have hsz : acc.size + x.size + (sumFeeFrac rest).size = acc.size + (x.size + (sumFeeFrac rest).size) := by omega
      rw [hsz]; exact hge)
    have hacc : FeeFrac.add (FeeFrac.add acc x) (sumFeeFrac rest) =
                FeeFrac.add acc (sumFeeFrac (x :: rest)) := by
      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    rw [hacc] at hrec
    exact QVal.eqv_trans hstep hrec

theorem evalDiagramFrom_after_end (xs : List FeeFrac) (h : AllPos xs)
    (acc : FeeFrac) (p d : Int) (hd : 0 < d)
    (hge : (acc.size + (sumFeeFrac xs).size) * d ≤ p) :
    QVal.eqv (evalDiagramFrom xs h acc p d hd) ⟨acc.fee + (sumFeeFrac xs).fee, 1, by omega⟩ := by
  have heq := evalDiagramFrom_append_ge xs [] h (fun _ hx => by simp at hx) acc p d hd hge
  simp only [List.append_nil, evalDiagramFrom, FeeFrac.add] at heq
  exact heq

theorem evalDiagram_congr {xs ys : List FeeFrac} (heq : xs = ys) (hx : AllPos xs) (hy : AllPos ys)
    (p d : Int) (hd : 0 < d) :
    QVal.eqv (evalDiagram xs hx p d hd) (evalDiagram ys hy p d hd) := by
  subst heq; unfold QVal.eqv; rfl

theorem evalDiagramFrom_splice_le (L x y R : List FeeFrac)
    (hL : AllPos L) (hx : AllPos x) (hy : AllPos y) (hR : AllPos R)
    (hsum : sumFeeFrac x = sumFeeFrac y)
    (hxy : ∀ acc p d (hd : 0 < d), acc.size * d ≤ p →
      QVal.le (evalDiagramFrom x hx acc p d hd) (evalDiagramFrom y hy acc p d hd)) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (L ++ x ++ R) (allPos_append (allPos_append hL hx) hR) p d hd)
              (evalDiagram (L ++ y ++ R) (allPos_append (allPos_append hL hy) hR) p d hd) := by
  intro p d hd hp
  unfold evalDiagram
  have h1 : L ++ x ++ R = L ++ (x ++ R) := List.append_assoc L x R
  have h2 : L ++ y ++ R = L ++ (y ++ R) := List.append_assoc L y R
  have hLRx : ∀ p' d' (hd' : 0 < d'),
      QVal.eqv (evalDiagramFrom (L ++ x ++ R) (allPos_append (allPos_append hL hx) hR) FeeFrac.empty p' d' hd')
               (evalDiagramFrom (L ++ (x ++ R)) (allPos_append hL (allPos_append hx hR)) FeeFrac.empty p' d' hd') := by
    intro p' d' hd'; simp only [h1]; unfold QVal.eqv; rfl
  have hLRy : ∀ p' d' (hd' : 0 < d'),
      QVal.eqv (evalDiagramFrom (L ++ y ++ R) (allPos_append (allPos_append hL hy) hR) FeeFrac.empty p' d' hd')
               (evalDiagramFrom (L ++ (y ++ R)) (allPos_append hL (allPos_append hy hR)) FeeFrac.empty p' d' hd') := by
    intro p' d' hd'; simp only [h2]; unfold QVal.eqv; rfl
  apply QVal.le_of_eqv_left (hLRx p d hd)
  apply QVal.le_of_eqv_right (hLRy p d hd)
  by_cases hpL : p ≤ (sumFeeFrac L).size * d
  · have ha := evalDiagramFrom_append_le L (x ++ R) hL (allPos_append hx hR) FeeFrac.empty p d hd
      (by simp [FeeFrac.empty]; exact hp) (by simp [FeeFrac.empty]; exact hpL)
    have hb := evalDiagramFrom_append_le L (y ++ R) hL (allPos_append hy hR) FeeFrac.empty p d hd
      (by simp [FeeFrac.empty]; exact hp) (by simp [FeeFrac.empty]; exact hpL)
    exact QVal.le_of_eqv_left ha (QVal.le_of_eqv_right hb (QVal.le_refl _))
  · have hgeL : (FeeFrac.empty.size + (sumFeeFrac L).size) * d ≤ p := by simp [FeeFrac.empty]; omega
    have ha := evalDiagramFrom_append_ge L (x ++ R) hL (allPos_append hx hR) FeeFrac.empty p d hd hgeL
    have hb := evalDiagramFrom_append_ge L (y ++ R) hL (allPos_append hy hR) FeeFrac.empty p d hd hgeL
    apply QVal.le_of_eqv_left ha
    apply QVal.le_of_eqv_right hb
    let acc := FeeFrac.add FeeFrac.empty (sumFeeFrac L)
    have haccGe : acc.size * d ≤ p := by simp only [acc, FeeFrac.add, FeeFrac.empty] at hgeL ⊢; exact hgeL
    by_cases hpX : p ≤ (acc.size + (sumFeeFrac x).size) * d
    · have hpY : p ≤ (acc.size + (sumFeeFrac y).size) * d := by rw [← hsum]; exact hpX
      have hax := evalDiagramFrom_append_le x R hx hR acc p d hd haccGe hpX
      have hby := evalDiagramFrom_append_le y R hy hR acc p d hd haccGe hpY
      exact QVal.le_of_eqv_left hax (QVal.le_of_eqv_right hby (hxy acc p d hd haccGe))
    · have hgeX : (acc.size + (sumFeeFrac x).size) * d ≤ p := by omega
      have hgeY : (acc.size + (sumFeeFrac y).size) * d ≤ p := by rw [← hsum]; exact hgeX
      have hax := evalDiagramFrom_append_ge x R hx hR acc p d hd hgeX
      have hby := evalDiagramFrom_append_ge y R hy hR acc p d hd hgeY
      rw [hsum] at hax
      exact QVal.le_of_eqv_left hax (QVal.le_of_eqv_right hby (QVal.le_refl _))

theorem evalDiagramFrom_merge_le (a b : FeeFrac) (ha : 0 < a.size) (hb : 0 < b.size)
    (hlt : feeRateLt a b = true)
    (h1 : AllPos [a, b]) (h2 : AllPos [FeeFrac.add a b])
    (acc : FeeFrac) (p d : Int) (hd : 0 < d) (hge : acc.size * d ≤ p) :
    QVal.le (evalDiagramFrom [a, b] h1 acc p d hd)
            (evalDiagramFrom [FeeFrac.add a b] h2 acc p d hd) := by
  simp only [feeRateLt, decide_eq_true_eq] at hlt
  have hStart : QVal.le (evalDiagramFrom [a, b] h1 acc acc.size 1 (by omega))
                        (evalDiagramFrom [FeeFrac.add a b] h2 acc acc.size 1 (by omega)) := by
    have e1 := evalDiagramFrom_at_start [a, b] h1 acc 1 (by omega)
    have e2 := evalDiagramFrom_at_start [FeeFrac.add a b] h2 acc 1 (by omega)
    simp only [Int.mul_one] at e1 e2
    exact QVal.le_of_eqv_left e1 (QVal.le_of_eqv_right e2 (QVal.le_refl _))
  have hMid : QVal.le (evalDiagramFrom [a, b] h1 acc (acc.size + a.size) 1 (by omega))
                      (evalDiagramFrom [FeeFrac.add a b] h2 acc (acc.size + a.size) 1 (by omega)) := by
    have e1 := evalDiagramFrom_at_end_cons a [b] h1 acc 1 (by omega)
    simp only [Int.mul_one] at e1
    apply QVal.le_of_eqv_left e1
    have hleM : acc.size + a.size ≤ acc.size + (a.size + b.size) := by omega
    simp only [evalDiagramFrom, FeeFrac.add, Int.mul_one]
    simp only [hleM, ite_true, QVal.le]
    have c1 : acc.fee * (a.size + b.size) = acc.fee * a.size + acc.fee * b.size := Int.mul_add _ _ _
    have c2 : (a.fee + b.fee) * acc.size = a.fee * acc.size + b.fee * acc.size := Int.add_mul _ _ _
    have c3 : (a.fee + b.fee) * (acc.size + a.size) = a.fee * acc.size + a.fee * a.size + b.fee * acc.size + b.fee * a.size := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul]; omega
    have c4 : (acc.fee + a.fee) * (a.size + b.size) = acc.fee * a.size + acc.fee * b.size + a.fee * a.size + a.fee * b.size := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    omega
  have hEnd : QVal.le (evalDiagramFrom [b] (fun x hx => h1 x (by simp [hx])) (FeeFrac.add acc a) (acc.size + a.size + b.size) 1 (by omega))
                      (evalDiagramFrom [FeeFrac.add a b] h2 acc (acc.size + a.size + b.size) 1 (by omega)) := by
    have e1 := evalDiagramFrom_at_end_cons b [] (fun x hx => h1 x (by simp [hx])) (FeeFrac.add acc a) 1 (by omega)
    have e2 := evalDiagramFrom_at_end_cons (FeeFrac.add a b) [] h2 acc 1 (by omega)
    simp only [FeeFrac.add, Int.mul_one] at e1 e2
    have hsz : acc.size + (a.size + b.size) = acc.size + a.size + b.size := by omega
    rw [hsz] at e2
    apply QVal.le_of_eqv_left e1
    apply QVal.le_of_eqv_right e2
    simp only [QVal.le]; omega
  by_cases hp1 : p ≤ (acc.size + a.size) * d
  · exact seg_le_seg_on_interval a [b] h1 (FeeFrac.add a b) [] h2 acc acc acc.size (acc.size + a.size) p d hd hge hp1 (by omega) (by simp [FeeFrac.add]; omega) (by omega) hStart hMid
  · by_cases hp2 : p ≤ (acc.size + a.size + b.size) * d
    · have hge1 : (acc.size + a.size) * d ≤ p := by omega
      have heqv := evalDiagramFrom_cons_eq_end_point a [b] h1 acc p d hd hge1
      apply QVal.le_of_eqv_left heqv
      have hMid' : QVal.le (evalDiagramFrom [b] (fun x hx => h1 x (by simp [hx])) (FeeFrac.add acc a) (acc.size + a.size) 1 (by omega))
                           (evalDiagramFrom [FeeFrac.add a b] h2 acc (acc.size + a.size) 1 (by omega)) := by
        have heM := evalDiagramFrom_cons_eq_end_point a [b] h1 acc (acc.size + a.size) 1 (by omega) (by omega)
        exact QVal.le_of_eqv_left (QVal.eqv_symm heM) hMid
      exact seg_le_seg_on_interval b [] (fun x hx => h1 x (by simp [hx])) (FeeFrac.add a b) [] h2
        (FeeFrac.add acc a) acc (acc.size + a.size) (acc.size + a.size + b.size) p d hd hge1 hp2
        (by simp [FeeFrac.add]) (by simp [FeeFrac.add]; omega) (by omega) hMid' hEnd
    · have hsz : acc.size + (a.size + b.size) = acc.size + a.size + b.size := by omega
      have hge2 : (acc.size + (sumFeeFrac [a, b]).size) * d ≤ p := by simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty, hsz]; omega
      have hge2' : (acc.size + (sumFeeFrac [FeeFrac.add a b]).size) * d ≤ p := by simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty, hsz]; omega
      have e1 := evalDiagramFrom_after_end [a, b] h1 acc p d hd hge2
      have e2 := evalDiagramFrom_after_end [FeeFrac.add a b] h2 acc p d hd hge2'
      apply QVal.le_of_eqv_left e1
      apply QVal.le_of_eqv_right e2
      simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty, QVal.le]

theorem evalDiagramFrom_chord_le_swap (a b : FeeFrac) (ha : 0 < a.size) (hb : 0 < b.size)
    (hlt : feeRateLt a b = true)
    (h1 : AllPos [FeeFrac.add a b]) (h2 : AllPos [b, a])
    (acc : FeeFrac) (p d : Int) (hd : 0 < d) (hge : acc.size * d ≤ p) :
    QVal.le (evalDiagramFrom [FeeFrac.add a b] h1 acc p d hd)
            (evalDiagramFrom [b, a] h2 acc p d hd) := by
  simp only [feeRateLt, decide_eq_true_eq] at hlt
  have hStart : QVal.le (evalDiagramFrom [FeeFrac.add a b] h1 acc acc.size 1 (by omega))
                        (evalDiagramFrom [b, a] h2 acc acc.size 1 (by omega)) := by
    have e1 := evalDiagramFrom_at_start [FeeFrac.add a b] h1 acc 1 (by omega)
    have e2 := evalDiagramFrom_at_start [b, a] h2 acc 1 (by omega)
    simp only [Int.mul_one] at e1 e2
    exact QVal.le_of_eqv_left e1 (QVal.le_of_eqv_right e2 (QVal.le_refl _))
  have hMid : QVal.le (evalDiagramFrom [FeeFrac.add a b] h1 acc (acc.size + b.size) 1 (by omega))
                      (evalDiagramFrom [b, a] h2 acc (acc.size + b.size) 1 (by omega)) := by
    have e2 := evalDiagramFrom_at_end_cons b [a] h2 acc 1 (by omega)
    simp only [Int.mul_one] at e2
    apply QVal.le_of_eqv_right e2
    have hleM : acc.size + b.size ≤ acc.size + (a.size + b.size) := by omega
    simp only [evalDiagramFrom, FeeFrac.add, Int.mul_one]
    simp only [hleM, ite_true, QVal.le]
    have c1 : acc.fee * (a.size + b.size) = acc.fee * a.size + acc.fee * b.size := Int.mul_add _ _ _
    have c2 : (a.fee + b.fee) * acc.size = a.fee * acc.size + b.fee * acc.size := Int.add_mul _ _ _
    have c3 : (a.fee + b.fee) * (acc.size + b.size) = a.fee * acc.size + a.fee * b.size + b.fee * acc.size + b.fee * b.size := by
      rw [Int.mul_add, Int.add_mul, Int.add_mul]; omega
    have c4 : (acc.fee + b.fee) * (a.size + b.size) = acc.fee * a.size + acc.fee * b.size + b.fee * a.size + b.fee * b.size := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    omega
  have hEnd : QVal.le (evalDiagramFrom [FeeFrac.add a b] h1 acc (acc.size + b.size + a.size) 1 (by omega))
                      (evalDiagramFrom [a] (fun x hx => h2 x (by simp [hx])) (FeeFrac.add acc b) (acc.size + b.size + a.size) 1 (by omega)) := by
    have e1 := evalDiagramFrom_at_end_cons (FeeFrac.add a b) [] h1 acc 1 (by omega)
    have e2 := evalDiagramFrom_at_end_cons a [] (fun x hx => h2 x (by simp [hx])) (FeeFrac.add acc b) 1 (by omega)
    simp only [FeeFrac.add, Int.mul_one] at e1 e2
    have hsz : acc.size + (a.size + b.size) = acc.size + b.size + a.size := by omega
    rw [hsz] at e1
    apply QVal.le_of_eqv_left e1
    apply QVal.le_of_eqv_right e2
    simp only [QVal.le]; omega
  by_cases hp1 : p ≤ (acc.size + b.size) * d
  · exact seg_le_seg_on_interval (FeeFrac.add a b) [] h1 b [a] h2 acc acc acc.size (acc.size + b.size) p d hd hge hp1 (by simp [FeeFrac.add]; omega) (by omega) (by omega) hStart hMid
  · by_cases hp2 : p ≤ (acc.size + b.size + a.size) * d
    · have hge1 : (acc.size + b.size) * d ≤ p := by omega
      have heqv := evalDiagramFrom_cons_eq_end_point b [a] h2 acc p d hd hge1
      apply QVal.le_of_eqv_right heqv
      have hMid' : QVal.le (evalDiagramFrom [FeeFrac.add a b] h1 acc (acc.size + b.size) 1 (by omega))
                           (evalDiagramFrom [a] (fun x hx => h2 x (by simp [hx])) (FeeFrac.add acc b) (acc.size + b.size) 1 (by omega)) := by
        have heM := evalDiagramFrom_cons_eq_end_point b [a] h2 acc (acc.size + b.size) 1 (by omega) (by omega)
        exact QVal.le_of_eqv_right (QVal.eqv_symm heM) hMid
      exact seg_le_seg_on_interval (FeeFrac.add a b) [] h1 a [] (fun x hx => h2 x (by simp [hx]))
        acc (FeeFrac.add acc b) (acc.size + b.size) (acc.size + b.size + a.size) p d hd hge1 hp2
        (by simp [FeeFrac.add]; omega) (by simp [FeeFrac.add]) (by omega) hMid' hEnd
    · have hsz1 : acc.size + (a.size + b.size) = acc.size + b.size + a.size := by omega
      have hsz2 : acc.size + (b.size + a.size) = acc.size + b.size + a.size := by omega
      have hge2 : (acc.size + (sumFeeFrac [FeeFrac.add a b]).size) * d ≤ p := by simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty, hsz1]; omega
      have hge2' : (acc.size + (sumFeeFrac [b, a]).size) * d ≤ p := by simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty, hsz2]; omega
      have e1 := evalDiagramFrom_after_end [FeeFrac.add a b] h1 acc p d hd hge2
      have e2 := evalDiagramFrom_after_end [b, a] h2 acc p d hd hge2'
      apply QVal.le_of_eqv_left e1
      apply QVal.le_of_eqv_right e2
      simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty, QVal.le]; omega

theorem evalDiagramFrom_swap_le (a b : FeeFrac) (ha : 0 < a.size) (hb : 0 < b.size)
    (hlt : feeRateLt a b = true)
    (h1 : AllPos [a, b]) (h2 : AllPos [b, a])
    (acc : FeeFrac) (p d : Int) (hd : 0 < d) (hge : acc.size * d ≤ p) :
    QVal.le (evalDiagramFrom [a, b] h1 acc p d hd)
            (evalDiagramFrom [b, a] h2 acc p d hd) := by
  have hm : AllPos [FeeFrac.add a b] := by
    intro x hx; simp at hx; subst hx; simp [FeeFrac.add]; omega
  exact QVal.le_trans
    (evalDiagramFrom_merge_le a b ha hb hlt h1 hm acc p d hd hge)
    (evalDiagramFrom_chord_le_swap a b ha hb hlt hm h2 acc p d hd hge)

def supportingLine (acc c : FeeFrac) (hc : 0 < c.size) (p d : Int) (hd : 0 < d) : QVal :=
  ⟨(acc.fee * c.size - c.fee * acc.size) * d + c.fee * p, c.size * d, Int.mul_pos hc hd⟩

theorem monotone_head_ge_all (c : FeeFrac) (rest : List FeeFrac)
    (hc : 0 < c.size) (hrest : AllPos rest) (hm : MonotoneChunks (c :: rest)) :
    ∀ x ∈ rest, feeRateLe x c = true := by
  induction rest generalizing c with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    simp only [MonotoneChunks] at hm
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hys
    · exact hm.1
    · have hy : 0 < y.size := hrest y (by simp)
      have hxy := ih y hy (fun z hz => hrest z (by simp [hz])) hm.2 x hys
      have hxs : 0 < x.size := hrest x (by simp [hys])
      exact feeRateLe_trans x y c hxs hy hc hxy hm.1

theorem monotone_eval_le_head_line (c : FeeFrac) (rest : List FeeFrac)
    (hpos : AllPos (c :: rest)) (hm : MonotoneChunks (c :: rest))
    (acc : FeeFrac) (p d : Int) (hd : 0 < d)
    (hge : acc.size * d ≤ p) (hle : p ≤ (acc.size + (sumFeeFrac (c :: rest)).size) * d) :
    QVal.le (evalDiagramFrom (c :: rest) hpos acc p d hd)
            (supportingLine acc c (hpos c (by simp)) p d hd) := by
  have hc : 0 < c.size := hpos c (by simp)
  have hge_all := monotone_head_ge_all c rest hc (fun z hz => hpos z (by simp [hz])) hm
  suffices h : ∀ (xs : List FeeFrac) (hxs : AllPos xs) (a : FeeFrac),
      (∀ z ∈ xs, feeRateLe z c = true) →
      QVal.le ⟨a.fee, 1, by omega⟩ (supportingLine acc c hc a.size 1 (by omega)) →
      a.size * d ≤ p → p ≤ (a.size + (sumFeeFrac xs).size) * d →
      QVal.le (evalDiagramFrom xs hxs a p d hd) (supportingLine acc c hc p d hd) by
    apply h (c :: rest) hpos acc
    · intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with hzEq | hr
      · rw [hzEq]; exact feeRateLe_refl c
      · exact hge_all z hr
    · simp only [supportingLine, QVal.le, Int.mul_one]
      have : (acc.fee * c.size - c.fee * acc.size) + c.fee * acc.size = acc.fee * c.size := by omega
      omega
    · exact hge
    · exact hle
  intro xs
  induction xs with
  | nil =>
    intro hxs a _ ha hge1 hle1
    simp only [sumFeeFrac, FeeFrac.empty, Int.add_zero] at hle1
    have hp : p = a.size * d := by omega
    subst hp
    simp only [evalDiagramFrom, supportingLine, QVal.le, Int.mul_one] at ha ⊢
    have hmul := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ d)
    have e1 : a.fee * c.size * d = a.fee * (c.size * d) := Int.mul_assoc _ _ _
    have e2 : (acc.fee * c.size - c.fee * acc.size + c.fee * a.size) * d =
              (acc.fee * c.size - c.fee * acc.size) * d + c.fee * (a.size * d) := by
      rw [Int.add_mul, Int.mul_assoc]
    omega
  | cons y ys ih =>
    intro hxs a hle_c ha hge1 hle1
    have hy : 0 < y.size := hxs y (by simp)
    have hyc : feeRateLe y c = true := hle_c y (by simp)
    simp only [feeRateLe, decide_eq_true_eq] at hyc
    have haEnd : QVal.le ⟨a.fee + y.fee, 1, by omega⟩ (supportingLine acc c hc (a.size + y.size) 1 (by omega)) := by
      simp only [supportingLine, QVal.le, Int.mul_one] at ha ⊢
      rw [Int.add_mul, Int.mul_add]
      omega
    by_cases hpy : p ≤ (a.size + y.size) * d
    · simp only [evalDiagramFrom, hpy, ite_true, supportingLine, QVal.le]
      have hEndL : ((a.fee * y.size - y.fee * a.size) + y.fee * a.size) * c.size ≤
                   ((acc.fee * c.size - c.fee * acc.size) + c.fee * a.size) * y.size := by
        simp only [supportingLine, QVal.le, Int.mul_one] at ha
        have hmul := Int.mul_le_mul_of_nonneg_right ha (by omega : 0 ≤ y.size)
        have h0 : a.fee * y.size - y.fee * a.size + y.fee * a.size = a.fee * y.size := by omega
        have e1 : a.fee * y.size * c.size = a.fee * c.size * y.size := by
          rw [Int.mul_assoc, Int.mul_comm y.size c.size, ← Int.mul_assoc]
        rw [h0, e1]; exact hmul
      have hEndR : ((a.fee * y.size - y.fee * a.size) + y.fee * (a.size + y.size)) * c.size ≤
                   ((acc.fee * c.size - c.fee * acc.size) + c.fee * (a.size + y.size)) * y.size := by
        simp only [supportingLine, QVal.le, Int.mul_one] at haEnd
        have hmul := Int.mul_le_mul_of_nonneg_right haEnd (by omega : 0 ≤ y.size)
        have h0 : a.fee * y.size - y.fee * a.size + y.fee * (a.size + y.size) = (a.fee + y.fee) * y.size := by
          rw [Int.mul_add, Int.add_mul]; omega
        have e1 : (a.fee + y.fee) * y.size * c.size = (a.fee + y.fee) * c.size * y.size := by
          rw [Int.mul_assoc, Int.mul_comm y.size c.size, ← Int.mul_assoc]
        rw [h0, e1]; exact hmul
      exact linear_seg_le_of_endpoints (a.fee * y.size - y.fee * a.size) y.fee y.size
        (acc.fee * c.size - c.fee * acc.size) c.fee c.size a.size (a.size + y.size) p d hd hge1 hpy hEndL hEndR
    · simp only [evalDiagramFrom, hpy, ite_false]
      apply ih (fun z hz => hxs z (by simp [hz])) (FeeFrac.add a y) (fun z hz => hle_c z (by simp [hz])) haEnd
      · simp only [FeeFrac.add]; omega
      · simp only [sumFeeFrac, FeeFrac.add] at hle1 ⊢
        have hsz : a.size + y.size + (sumFeeFrac ys).size = a.size + (y.size + (sumFeeFrac ys).size) := by omega
        rw [hsz]; exact hle1

theorem monotone_eval_le_line_left (L : List FeeFrac) (c : FeeFrac)
    (hL : AllPos L) (hc : 0 < c.size)
    (hge_c : ∀ z ∈ L, feeRateLe c z = true)
    (acc : FeeFrac) (p d : Int) (hd : 0 < d)
    (hge : acc.size * d ≤ p) (hle : p ≤ (acc.size + (sumFeeFrac L).size) * d) :
    let accEnd := FeeFrac.add acc (sumFeeFrac L)
    QVal.le (evalDiagramFrom L hL acc p d hd) (supportingLine accEnd c hc p d hd) := by
  induction L generalizing acc p d with
  | nil =>
    simp only [sumFeeFrac, FeeFrac.empty, Int.add_zero] at hle ⊢
    have hp : p = acc.size * d := by omega
    subst hp
    simp only [evalDiagramFrom, supportingLine, FeeFrac.add, QVal.le, Int.add_zero, Int.mul_one]
    rw [Int.sub_mul, ← Int.mul_assoc c.fee acc.size d]
    have : acc.fee * c.size * d = acc.fee * (c.size * d) := Int.mul_assoc _ _ _
    omega
  | cons y ys ih =>
    have hy : 0 < y.size := hL y (by simp)
    have hys : AllPos ys := fun z hz => hL z (by simp [hz])
    have hcy : feeRateLe c y = true := hge_c y (by simp)
    simp only [feeRateLe, decide_eq_true_eq] at hcy
    let acc1 := FeeFrac.add acc y
    let accEnd := FeeFrac.add acc (sumFeeFrac (y :: ys))
    have haccEndEq : FeeFrac.add acc1 (sumFeeFrac ys) = accEnd := by
      simp only [acc1, accEnd, sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    have hAt1 : QVal.le ⟨acc1.fee, 1, by omega⟩ (supportingLine accEnd c hc acc1.size 1 (by omega)) := by
      have hrec := ih hys (fun z hz => hge_c z (by simp [hz])) acc1 (acc1.size * 1) 1 (by omega)
        (by omega) (by have := allPos_sum_nonneg ys hys; omega)
      rw [haccEndEq] at hrec
      have hst := evalDiagramFrom_at_start ys hys acc1 1 (by omega)
      simp only [Int.mul_one] at hst hrec
      exact QVal.le_of_eqv_left (QVal.eqv_symm hst) hrec
    have hAt0 : QVal.le ⟨acc.fee, 1, by omega⟩ (supportingLine accEnd c hc acc.size 1 (by omega)) := by
      simp only [supportingLine, acc1, FeeFrac.add, QVal.le, Int.mul_one] at hAt1 ⊢
      rw [Int.add_mul, Int.mul_add] at hAt1
      omega
    by_cases hpy : p ≤ (acc.size + y.size) * d
    · simp only [evalDiagramFrom, hpy, ite_true, supportingLine, QVal.le]
      have hEndL : ((acc.fee * y.size - y.fee * acc.size) + y.fee * acc.size) * c.size ≤
                   ((accEnd.fee * c.size - c.fee * accEnd.size) + c.fee * acc.size) * y.size := by
        simp only [supportingLine, QVal.le, Int.mul_one] at hAt0
        have hmul := Int.mul_le_mul_of_nonneg_right hAt0 (by omega : 0 ≤ y.size)
        have h0 : acc.fee * y.size - y.fee * acc.size + y.fee * acc.size = acc.fee * y.size := by omega
        have e1 : acc.fee * y.size * c.size = acc.fee * c.size * y.size := by
          rw [Int.mul_assoc, Int.mul_comm y.size c.size, ← Int.mul_assoc]
        rw [h0, e1]; exact hmul
      have hEndR : ((acc.fee * y.size - y.fee * acc.size) + y.fee * (acc.size + y.size)) * c.size ≤
                   ((accEnd.fee * c.size - c.fee * accEnd.size) + c.fee * (acc.size + y.size)) * y.size := by
        simp only [supportingLine, acc1, FeeFrac.add, QVal.le, Int.mul_one] at hAt1
        have hmul := Int.mul_le_mul_of_nonneg_right hAt1 (by omega : 0 ≤ y.size)
        have h0 : acc.fee * y.size - y.fee * acc.size + y.fee * (acc.size + y.size) = (acc.fee + y.fee) * y.size := by
          rw [Int.mul_add, Int.add_mul]; omega
        have e1 : (acc.fee + y.fee) * y.size * c.size = (acc.fee + y.fee) * c.size * y.size := by
          rw [Int.mul_assoc, Int.mul_comm y.size c.size, ← Int.mul_assoc]
        rw [h0, e1]; exact hmul
      exact linear_seg_le_of_endpoints (acc.fee * y.size - y.fee * acc.size) y.fee y.size
        (accEnd.fee * c.size - c.fee * accEnd.size) c.fee c.size acc.size (acc.size + y.size) p d hd hge hpy hEndL hEndR
    · simp only [evalDiagramFrom, hpy, ite_false]
      have hrec := ih hys (fun z hz => hge_c z (by simp [hz])) acc1 p d hd
        (by simp only [acc1, FeeFrac.add]; omega)
        (by
          simp only [acc1, sumFeeFrac, FeeFrac.add] at hle ⊢
          have hsz : acc.size + y.size + (sumFeeFrac ys).size = acc.size + (y.size + (sumFeeFrac ys).size) := by omega
          rw [hsz]; exact hle)
      rw [haccEndEq] at hrec
      exact hrec

theorem monotone_has_supporting_line (cs : List FeeFrac) (hcs : AllPos cs) (hm : MonotoneChunks cs)
    (p d : Int) (hd : 0 < d) (hp0 : 0 ≤ p) (hpS : p ≤ (sumFeeFrac cs).size * d) :
    ∃ acc c, ∃ hc : 0 < c.size,
      QVal.eqv (evalDiagram cs hcs p d hd) (supportingLine acc c hc p d hd) ∧
      (∀ q e (he : 0 < e), 0 ≤ q → q ≤ (sumFeeFrac cs).size * e →
        QVal.le (evalDiagram cs hcs q e he) (supportingLine acc c hc q e he)) := by
  suffices h : ∀ (L R : List FeeFrac) (hL : AllPos L) (hR : AllPos R),
      MonotoneChunks (L ++ R) →
      (sumFeeFrac L).size * d ≤ p → p ≤ (sumFeeFrac (L ++ R)).size * d →
      ∃ acc c, ∃ hc : 0 < c.size,
        QVal.eqv (evalDiagram (L ++ R) (allPos_append hL hR) p d hd) (supportingLine acc c hc p d hd) ∧
        (∀ q e (he : 0 < e), 0 ≤ q → q ≤ (sumFeeFrac (L ++ R)).size * e →
          QVal.le (evalDiagram (L ++ R) (allPos_append hL hR) q e he) (supportingLine acc c hc q e he)) by
    have h0 := h [] cs (fun _ hx => by simp at hx) hcs hm (by simp [sumFeeFrac, FeeFrac.empty]; exact hp0) hpS
    simpa using h0
  intro L R
  induction R generalizing L with
  | nil =>
    intro hL hR hmLR hgeL hleLR
    cases L with
    | nil =>
      simp only [List.append_nil, sumFeeFrac, FeeFrac.empty, Int.zero_mul] at hgeL hleLR
      have hp : p = 0 := by omega
      subst hp
      refine ⟨FeeFrac.empty, ⟨0, 1⟩, by decide, ?_, ?_⟩
      · simp [evalDiagram, evalDiagramFrom, supportingLine, FeeFrac.empty, QVal.eqv]
      · intro q e he hq0 hqS
        simp only [List.append_nil, sumFeeFrac, FeeFrac.empty, Int.zero_mul] at hqS
        have : q = 0 := by omega
        subst this
        simp [evalDiagram, evalDiagramFrom, supportingLine, FeeFrac.empty, QVal.le]
    | cons h0 t0 =>
      simp only [List.append_nil] at hleLR
      have hp : p = (sumFeeFrac (h0 :: t0)).size * d := by omega
      have hlast : ∃ L0 c, h0 :: t0 = L0 ++ [c] := by
        cases hrev : (h0 :: t0).reverse with
        | nil =>
          have := List.length_reverse (as := h0 :: t0)
          rw [hrev] at this; simp at this
        | cons c rest =>
          refine ⟨rest.reverse, c, ?_⟩
          have := congrArg List.reverse hrev
          simpa using this
      rcases hlast with ⟨L0, c, hEq⟩
      have hc : 0 < c.size := hL c (by rw [hEq]; simp)
      have hL0 : AllPos L0 := fun z hz => hL z (by rw [hEq]; simp [hz])
      have hmEq : MonotoneChunks (L0 ++ [c]) := by simpa [hEq] using hmLR
      have hge_c : ∀ z ∈ L0, feeRateLe c z = true := by
        have hstep : ∀ A, MonotoneChunks (A ++ [c]) → AllPos A → ∀ z ∈ A, feeRateLe c z = true := by
          intro A hmA hA
          induction A with
          | nil => intro z hz; simp at hz
          | cons a as iha =>
            intro z hz
            have has : AllPos as := fun w hw => hA w (by simp [hw])
            cases as with
            | nil =>
              simp only [List.mem_singleton] at hz; subst hz
              simp only [List.cons_append, List.nil_append, MonotoneChunks] at hmA
              exact hmA.1
            | cons b bs =>
              simp only [List.cons_append, MonotoneChunks] at hmA
              have hcb := iha hmA.2 has b (by simp)
              cases hz with
              | head => exact feeRateLe_trans c b a hc (has b (by simp)) (hA a (by simp)) hcb hmA.1
              | tail _ hmem => exact iha hmA.2 has z hmem
        exact hstep L0 hmEq hL0
      refine ⟨sumFeeFrac L0, c, hc, ?_, ?_⟩
      · have htot : (sumFeeFrac (L0 ++ [c])).size = (sumFeeFrac L0).size + c.size := by
          simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
        have htotF : (sumFeeFrac (L0 ++ [c])).fee = (sumFeeFrac L0).fee + c.fee := by
          simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
        have hp' : p = ((sumFeeFrac L0).size + c.size) * d := by rw [hp, hEq, htot]
        have he1 := evalDiagramFrom_after_end (h0 :: t0) hL FeeFrac.empty p d hd
          (by simp [FeeFrac.empty]; omega)
        simp only [List.append_nil, evalDiagram]
        apply QVal.eqv_trans he1
        rw [hp', hEq, htotF]
        simp only [supportingLine, FeeFrac.empty, Int.zero_add, QVal.eqv, Int.mul_one]
        rw [Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_add]
        have e1 : c.fee * ((sumFeeFrac L0).size * d) = c.fee * (sumFeeFrac L0).size * d := (Int.mul_assoc _ _ _).symm
        have e2 : (sumFeeFrac L0).fee * c.size * d = (sumFeeFrac L0).fee * (c.size * d) := Int.mul_assoc _ _ _
        omega
      · intro q e he hq0 hqS
        simp only [List.append_nil, evalDiagram]
        have hAll : AllPos (L0 ++ [c]) := by rw [← hEq]; exact hL
        have hEqEval : QVal.eqv (evalDiagramFrom (h0 :: t0) hL FeeFrac.empty q e he)
                                (evalDiagramFrom (L0 ++ [c]) hAll FeeFrac.empty q e he) := by
          simp only [hEq]; unfold QVal.eqv; rfl
        apply QVal.le_of_eqv_left hEqEval
        by_cases hqL0 : q ≤ (sumFeeFrac L0).size * e
        · have heL0 := evalDiagramFrom_append_le L0 [c] hL0 (fun z hz => by simp at hz; subst hz; exact hc) FeeFrac.empty q e he
            (by simp [FeeFrac.empty]; exact hq0) (by simp [FeeFrac.empty]; exact hqL0)
          apply QVal.le_of_eqv_left heL0
          have hml := monotone_eval_le_line_left L0 c hL0 hc hge_c FeeFrac.empty q e he
            (by simp [FeeFrac.empty]; exact hq0) (by simp [FeeFrac.empty]; exact hqL0)
          have hacc : FeeFrac.add FeeFrac.empty (sumFeeFrac L0) = sumFeeFrac L0 := by
            cases sumFeeFrac L0; simp [FeeFrac.add, FeeFrac.empty]
          rw [hacc] at hml
          exact hml
        · have hgeL0 : (FeeFrac.empty.size + (sumFeeFrac L0).size) * e ≤ q := by simp [FeeFrac.empty]; omega
          have heC := evalDiagramFrom_append_ge L0 [c] hL0 (fun z hz => by simp at hz; subst hz; exact hc) FeeFrac.empty q e he hgeL0
          apply QVal.le_of_eqv_left heC
          have hacc : FeeFrac.add FeeFrac.empty (sumFeeFrac L0) = sumFeeFrac L0 := by
            cases sumFeeFrac L0; simp [FeeFrac.add, FeeFrac.empty]
          rw [hacc]
          have hqC : q ≤ ((sumFeeFrac L0).size + c.size) * e := by
            rw [List.append_nil, hEq] at hqS
            simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty] at hqS
            exact hqS
          simp only [evalDiagramFrom, hqC, ite_true, supportingLine, QVal.le]
          omega
  | cons c rest ih =>
    intro hL hR hmLR hgeL hleLR
    have hc : 0 < c.size := hR c (by simp)
    have hrest : AllPos rest := fun z hz => hR z (by simp [hz])
    by_cases hpc : p ≤ ((sumFeeFrac L).size + c.size) * d
    · refine ⟨sumFeeFrac L, c, hc, ?_, ?_⟩
      · have he1 := evalDiagramFrom_append_ge L (c :: rest) hL hR FeeFrac.empty p d hd
          (by simp [FeeFrac.empty]; exact hgeL)
        unfold evalDiagram
        apply QVal.eqv_trans he1
        have hacc : FeeFrac.add FeeFrac.empty (sumFeeFrac L) = sumFeeFrac L := by
          cases sumFeeFrac L; simp [FeeFrac.add, FeeFrac.empty]
        rw [hacc]
        simp only [evalDiagramFrom, hpc, ite_true, supportingLine, QVal.eqv]
      · intro q e he hq0 hqS
        unfold evalDiagram
        by_cases hqL : q ≤ (sumFeeFrac L).size * e
        · have heL := evalDiagramFrom_append_le L (c :: rest) hL hR FeeFrac.empty q e he
            (by simp [FeeFrac.empty]; exact hq0) (by simp [FeeFrac.empty]; exact hqL)
          apply QVal.le_of_eqv_left heL
          have hge_c : ∀ z ∈ L, feeRateLe c z = true := by
            have hstep : ∀ A, MonotoneChunks (A ++ c :: rest) → AllPos A → ∀ z ∈ A, feeRateLe c z = true := by
              intro A hmA hA
              induction A with
              | nil => intro z hz; simp at hz
              | cons a as iha =>
                intro z hz
                have has : AllPos as := fun w hw => hA w (by simp [hw])
                cases as with
                | nil =>
                  simp only [List.mem_singleton] at hz; subst hz
                  simp only [List.cons_append, List.nil_append, MonotoneChunks] at hmA
                  exact hmA.1
                | cons b bs =>
                  simp only [List.cons_append, MonotoneChunks] at hmA
                  have hcb := iha hmA.2 has b (by simp)
                  cases hz with
                  | head => exact feeRateLe_trans c b a hc (has b (by simp)) (hA a (by simp)) hcb hmA.1
                  | tail _ hmem => exact iha hmA.2 has z hmem
            exact hstep L hmLR hL
          have hml := monotone_eval_le_line_left L c hL hc hge_c FeeFrac.empty q e he
            (by simp [FeeFrac.empty]; exact hq0) (by simp [FeeFrac.empty]; exact hqL)
          have hacc : FeeFrac.add FeeFrac.empty (sumFeeFrac L) = sumFeeFrac L := by
            cases sumFeeFrac L; simp [FeeFrac.add, FeeFrac.empty]
          rw [hacc] at hml
          exact hml
        · have hgeL' : (FeeFrac.empty.size + (sumFeeFrac L).size) * e ≤ q := by simp [FeeFrac.empty]; omega
          have heR := evalDiagramFrom_append_ge L (c :: rest) hL hR FeeFrac.empty q e he hgeL'
          apply QVal.le_of_eqv_left heR
          have hacc : FeeFrac.add FeeFrac.empty (sumFeeFrac L) = sumFeeFrac L := by
            cases sumFeeFrac L; simp [FeeFrac.add, FeeFrac.empty]
          rw [hacc]
          have hmR : MonotoneChunks (c :: rest) := by
            have hdrop : ∀ A, MonotoneChunks (A ++ c :: rest) → MonotoneChunks (c :: rest) := by
              intro A hmA
              induction A with
              | nil => exact hmA
              | cons _ as iha =>
                apply iha
                cases as with
                | nil => exact hmA.2
                | cons _ _ => exact hmA.2
            exact hdrop L hmLR
          apply monotone_eval_le_head_line c rest hR hmR (sumFeeFrac L) q e he
            (by omega)
            (by rw [sumFeeFrac_append] at hqS; simp only [FeeFrac.add] at hqS; exact hqS)
    · have hLc : AllPos (L ++ [c]) := allPos_append hL (fun z hz => by simp at hz; subst hz; exact hc)
      have hAssoc : (L ++ [c]) ++ rest = L ++ c :: rest := by simp [List.append_assoc]
      have hm' : MonotoneChunks ((L ++ [c]) ++ rest) := by rw [hAssoc]; exact hmLR
      have hgeLc : (sumFeeFrac (L ++ [c])).size * d ≤ p := by
        simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]; omega
      have hle' : p ≤ (sumFeeFrac ((L ++ [c]) ++ rest)).size * d := by rw [hAssoc]; exact hleLR
      rcases ih (L ++ [c]) hLc hrest hm' hgeLc hle' with ⟨acc, c', hc', heqv, hall⟩
      refine ⟨acc, c', hc', ?_, ?_⟩
      · have hEqEval : QVal.eqv (evalDiagram (L ++ c :: rest) (allPos_append hL hR) p d hd)
                                (evalDiagram ((L ++ [c]) ++ rest) (allPos_append hLc hrest) p d hd) := by
          unfold evalDiagram; simp only [hAssoc]; unfold QVal.eqv; rfl
        exact QVal.eqv_trans hEqEval heqv
      · intro q e he hq0 hqS
        have hEqEval : QVal.eqv (evalDiagram (L ++ c :: rest) (allPos_append hL hR) q e he)
                                (evalDiagram ((L ++ [c]) ++ rest) (allPos_append hLc hrest) q e he) := by
          unfold evalDiagram; simp only [hAssoc]; unfold QVal.eqv; rfl
        apply QVal.le_of_eqv_left hEqEval
        exact hall q e he hq0 (by rw [hAssoc]; exact hqS)

theorem evalDiagram_chord_le_concave (L : List FeeFrac) (a b : FeeFrac) (R cs : List FeeFrac)
    (hL : AllPos L) (ha : 0 < a.size) (hb : 0 < b.size) (hR : AllPos R) (hcs : AllPos cs)
    (hm : MonotoneChunks cs)
    (hsum : sumFeeFrac (L ++ [a, b] ++ R) = sumFeeFrac cs)
    (hle : ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (L ++ [a, b] ++ R) (allPos_append (allPos_append hL (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact ha; exact hb)) hR) p d hd)
              (evalDiagram cs hcs p d hd)) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (L ++ [FeeFrac.add a b] ++ R) (allPos_append (allPos_append hL (by intro x hx; simp at hx; subst hx; simp [FeeFrac.add]; omega)) hR) p d hd)
              (evalDiagram cs hcs p d hd) := by
  intro p d hd hp
  have hab : AllPos [a, b] := by intro x hx; simp at hx; rcases hx with rfl | rfl; exact ha; exact hb
  have hmab : AllPos [FeeFrac.add a b] := by intro x hx; simp at hx; subst hx; simp [FeeFrac.add]; omega
  let acc := sumFeeFrac L
  have haccNonneg : 0 ≤ acc.size := allPos_sum_nonneg L hL
  have hS : acc.size + a.size + b.size ≤ (sumFeeFrac cs).size := by
    rw [← hsum]
    have hRnn := allPos_sum_nonneg R hR
    simp only [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, acc]
    omega
  by_cases hpL : p ≤ acc.size * d
  · have he1 : QVal.eqv (evalDiagram (L ++ [FeeFrac.add a b] ++ R) (allPos_append (allPos_append hL hmab) hR) p d hd)
                        (evalDiagram L hL p d hd) := by
      unfold evalDiagram
      have h1 : L ++ [FeeFrac.add a b] ++ R = L ++ ([FeeFrac.add a b] ++ R) := List.append_assoc _ _ _
      have heq : QVal.eqv (evalDiagramFrom (L ++ [FeeFrac.add a b] ++ R) (allPos_append (allPos_append hL hmab) hR) FeeFrac.empty p d hd)
                          (evalDiagramFrom (L ++ ([FeeFrac.add a b] ++ R)) (allPos_append hL (allPos_append hmab hR)) FeeFrac.empty p d hd) := by
        simp only [h1]; unfold QVal.eqv; rfl
      exact QVal.eqv_trans heq (evalDiagramFrom_append_le L ([FeeFrac.add a b] ++ R) hL (allPos_append hmab hR) FeeFrac.empty p d hd (by simp [FeeFrac.empty]; exact hp) (by simp [FeeFrac.empty]; exact hpL))
    have he2 : QVal.eqv (evalDiagram (L ++ [a, b] ++ R) (allPos_append (allPos_append hL hab) hR) p d hd)
                        (evalDiagram L hL p d hd) := by
      unfold evalDiagram
      have h1 : L ++ [a, b] ++ R = L ++ ([a, b] ++ R) := List.append_assoc _ _ _
      have heq : QVal.eqv (evalDiagramFrom (L ++ [a, b] ++ R) (allPos_append (allPos_append hL hab) hR) FeeFrac.empty p d hd)
                          (evalDiagramFrom (L ++ ([a, b] ++ R)) (allPos_append hL (allPos_append hab hR)) FeeFrac.empty p d hd) := by
        simp only [h1]; unfold QVal.eqv; rfl
      exact QVal.eqv_trans heq (evalDiagramFrom_append_le L ([a, b] ++ R) hL (allPos_append hab hR) FeeFrac.empty p d hd (by simp [FeeFrac.empty]; exact hp) (by simp [FeeFrac.empty]; exact hpL))
    exact QVal.le_of_eqv_left (QVal.eqv_trans he1 (QVal.eqv_symm he2)) (hle p d hd hp)
  · by_cases hpM : p ≤ (acc.size + a.size + b.size) * d
    · have hpS : p ≤ (sumFeeFrac cs).size * d := by
        have := Int.mul_le_mul_of_nonneg_right hS (by omega : 0 ≤ d); omega
      rcases monotone_has_supporting_line cs hcs hm p d hd hp hpS with ⟨sAcc, sc, hsc, hSupEq, hSupAll⟩
      apply QVal.le_of_eqv_right hSupEq
      have hEndL : QVal.le ⟨acc.fee, 1, by omega⟩ (supportingLine sAcc sc hsc acc.size 1 (by omega)) := by
        have h1 := hle acc.size 1 (by omega) haccNonneg
        have h2 := hSupAll acc.size 1 (by omega) haccNonneg (by omega)
        have heL : QVal.eqv (evalDiagram (L ++ [a, b] ++ R) (allPos_append (allPos_append hL hab) hR) acc.size 1 (by omega)) ⟨acc.fee, 1, by omega⟩ := by
          unfold evalDiagram
          have hA : L ++ [a, b] ++ R = L ++ ([a, b] ++ R) := List.append_assoc _ _ _
          have heq : QVal.eqv (evalDiagramFrom (L ++ [a, b] ++ R) (allPos_append (allPos_append hL hab) hR) FeeFrac.empty acc.size 1 (by omega))
                              (evalDiagramFrom (L ++ ([a, b] ++ R)) (allPos_append hL (allPos_append hab hR)) FeeFrac.empty acc.size 1 (by omega)) := by
            simp only [hA]; unfold QVal.eqv; rfl
          have he2 := evalDiagramFrom_append_ge L ([a, b] ++ R) hL (allPos_append hab hR) FeeFrac.empty acc.size 1 (by omega) (by simp [FeeFrac.empty, acc])
          have hacc0 : FeeFrac.add FeeFrac.empty (sumFeeFrac L) = acc := by
            cases hL' : sumFeeFrac L; simp [acc, hL', FeeFrac.add, FeeFrac.empty]
          rw [hacc0] at he2
          have he3 := evalDiagramFrom_at_start ([a, b] ++ R) (allPos_append hab hR) acc 1 (by omega)
          simp only [Int.mul_one] at he3
          exact QVal.eqv_trans heq (QVal.eqv_trans he2 he3)
        exact QVal.le_of_eqv_left (QVal.eqv_symm heL) (QVal.le_trans h1 h2)
      have hEndR : QVal.le ⟨acc.fee + a.fee + b.fee, 1, by omega⟩
                           (supportingLine sAcc sc hsc (acc.size + a.size + b.size) 1 (by omega)) := by
        have h1 := hle (acc.size + a.size + b.size) 1 (by omega) (by omega)
        have h2 := hSupAll (acc.size + a.size + b.size) 1 (by omega) (by omega) (by omega)
        have heR : QVal.eqv (evalDiagram (L ++ [a, b] ++ R) (allPos_append (allPos_append hL hab) hR) (acc.size + a.size + b.size) 1 (by omega))
                            ⟨acc.fee + a.fee + b.fee, 1, by omega⟩ := by
          unfold evalDiagram
          have he2 := evalDiagramFrom_append_ge (L ++ [a, b]) R (allPos_append hL hab) hR FeeFrac.empty (acc.size + a.size + b.size) 1 (by omega)
            (by simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, acc]; omega)
          have hacc1 : FeeFrac.add FeeFrac.empty (sumFeeFrac (L ++ [a, b])) = ⟨acc.fee + a.fee + b.fee, acc.size + a.size + b.size⟩ := by
            simp only [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, acc]
            congr 1 <;> omega
          rw [hacc1] at he2
          have he3 := evalDiagramFrom_at_start R hR ⟨acc.fee + a.fee + b.fee, acc.size + a.size + b.size⟩ 1 (by omega)
          simp only [Int.mul_one] at he3
          exact QVal.eqv_trans he2 he3
        exact QVal.le_of_eqv_left (QVal.eqv_symm heR) (QVal.le_trans h1 h2)
      have hszM : acc.size + (a.size + b.size) = acc.size + a.size + b.size := by omega
      have heChord : QVal.eqv (evalDiagram (L ++ [FeeFrac.add a b] ++ R) (allPos_append (allPos_append hL hmab) hR) p d hd)
                              (evalDiagramFrom [FeeFrac.add a b] hmab acc p d hd) := by
        unfold evalDiagram
        have h1 : L ++ [FeeFrac.add a b] ++ R = L ++ ([FeeFrac.add a b] ++ R) := List.append_assoc _ _ _
        have heq : QVal.eqv (evalDiagramFrom (L ++ [FeeFrac.add a b] ++ R) (allPos_append (allPos_append hL hmab) hR) FeeFrac.empty p d hd)
                            (evalDiagramFrom (L ++ ([FeeFrac.add a b] ++ R)) (allPos_append hL (allPos_append hmab hR)) FeeFrac.empty p d hd) := by
          simp only [h1]; unfold QVal.eqv; rfl
        have he2 := evalDiagramFrom_append_ge L ([FeeFrac.add a b] ++ R) hL (allPos_append hmab hR) FeeFrac.empty p d hd
          (by simp only [FeeFrac.empty, Int.zero_add]; exact Int.le_of_lt (Int.lt_of_not_ge hpL))
        have haccEq : FeeFrac.add FeeFrac.empty acc = acc := by cases acc; simp [FeeFrac.add, FeeFrac.empty]
        rw [haccEq] at he2
        have he3 := evalDiagramFrom_append_le [FeeFrac.add a b] R hmab hR acc p d hd
          (by omega) (by simp only [sumFeeFrac, FeeFrac.add, FeeFrac.empty, Int.add_zero, hszM]; exact hpM)
        exact QVal.eqv_trans heq (QVal.eqv_trans he2 he3)
      apply QVal.le_of_eqv_left heChord
      have hpM' : p ≤ (acc.size + (a.size + b.size)) * d := by rw [hszM]; exact hpM
      simp only [evalDiagramFrom, FeeFrac.add]
      simp only [hpM', ite_true, supportingLine, QVal.le]
      have hEndL' : (acc.fee * (a.size + b.size) - (a.fee + b.fee) * acc.size + (a.fee + b.fee) * acc.size) * sc.size ≤
                    (sAcc.fee * sc.size - sc.fee * sAcc.size + sc.fee * acc.size) * (a.size + b.size) := by
        simp only [supportingLine, QVal.le, Int.mul_one] at hEndL
        have hmul := Int.mul_le_mul_of_nonneg_right hEndL (by omega : 0 ≤ a.size + b.size)
        have h0 : acc.fee * (a.size + b.size) - (a.fee + b.fee) * acc.size + (a.fee + b.fee) * acc.size =
                  acc.fee * (a.size + b.size) := by omega
        have e1 : acc.fee * (a.size + b.size) * sc.size = acc.fee * sc.size * (a.size + b.size) := by
          rw [Int.mul_assoc, Int.mul_comm (a.size + b.size) sc.size, ← Int.mul_assoc]
        rw [h0, e1]; exact hmul
      have hEndR' : (acc.fee * (a.size + b.size) - (a.fee + b.fee) * acc.size + (a.fee + b.fee) * (acc.size + a.size + b.size)) * sc.size ≤
                    (sAcc.fee * sc.size - sc.fee * sAcc.size + sc.fee * (acc.size + a.size + b.size)) * (a.size + b.size) := by
        simp only [supportingLine, QVal.le, Int.mul_one] at hEndR
        have hmul := Int.mul_le_mul_of_nonneg_right hEndR (by omega : 0 ≤ a.size + b.size)
        have hrew : acc.fee * (a.size + b.size) - (a.fee + b.fee) * acc.size + (a.fee + b.fee) * (acc.size + a.size + b.size) =
                    (acc.fee + a.fee + b.fee) * (a.size + b.size) := by
          have hs1 : acc.size + a.size + b.size = acc.size + (a.size + b.size) := by omega
          have hf1 : acc.fee + a.fee + b.fee = acc.fee + (a.fee + b.fee) := by omega
          rw [hs1, Int.mul_add (a.fee + b.fee) acc.size (a.size + b.size), hf1, Int.add_mul acc.fee (a.fee + b.fee) (a.size + b.size)]
          omega
        have e1 : (acc.fee + a.fee + b.fee) * (a.size + b.size) * sc.size = (acc.fee + a.fee + b.fee) * sc.size * (a.size + b.size) := by
          rw [Int.mul_assoc, Int.mul_comm (a.size + b.size) sc.size, ← Int.mul_assoc]
        rw [hrew, e1]; exact hmul
      exact linear_seg_le_of_endpoints
        (acc.fee * (a.size + b.size) - (a.fee + b.fee) * acc.size) (a.fee + b.fee) (a.size + b.size)
        (sAcc.fee * sc.size - sc.fee * sAcc.size) sc.fee sc.size
        acc.size (acc.size + a.size + b.size) p d hd (by omega) hpM hEndL' hEndR'
    · have hszM : (sumFeeFrac L).size + (a.size + b.size) = acc.size + a.size + b.size := by simp only [acc]; omega
      have hge1 : (FeeFrac.empty.size + (sumFeeFrac (L ++ [FeeFrac.add a b])).size) * d ≤ p := by
        simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, hszM]; omega
      have hge2 : (FeeFrac.empty.size + (sumFeeFrac (L ++ [a, b])).size) * d ≤ p := by
        simp [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, hszM]; omega
      have he1 := evalDiagramFrom_append_ge (L ++ [FeeFrac.add a b]) R (allPos_append hL hmab) hR FeeFrac.empty p d hd hge1
      have he2 := evalDiagramFrom_append_ge (L ++ [a, b]) R (allPos_append hL hab) hR FeeFrac.empty p d hd hge2
      have hsumEq : sumFeeFrac (L ++ [FeeFrac.add a b]) = sumFeeFrac (L ++ [a, b]) := by
        simp only [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
        congr 1 <;> omega
      rw [hsumEq] at he1
      exact QVal.le_of_eqv_left (QVal.eqv_trans he1 (QVal.eqv_symm he2)) (hle p d hd hp)

theorem absorbChunk_diagram_le_concave (cur : FeeFrac) (acc R cs : List FeeFrac)
    (hcur : 0 < cur.size) (hacc : AllPos acc) (hR : AllPos R) (hcs : AllPos cs)
    (hm : MonotoneChunks cs)
    (hsum : sumFeeFrac (acc.reverse ++ [cur] ++ R) = sumFeeFrac cs)
    (hle : ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (acc.reverse ++ [cur] ++ R) (allPos_append (allPos_append (allPos_reverse hacc) (by intro x hx; simp at hx; subst hx; exact hcur)) hR) p d hd)
              (evalDiagram cs hcs p d hd)) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram ((absorbChunk cur acc).reverse ++ R) (allPos_append (allPos_reverse (absorbChunk_allPos cur acc hcur hacc)) hR) p d hd)
              (evalDiagram cs hcs p d hd) := by
  induction acc generalizing cur with
  | nil =>
    intro p d hd hp
    simpa [absorbChunk] using hle p d hd hp
  | cons top rest ih =>
    have htop : 0 < top.size := hacc top (by simp)
    have hrest : AllPos rest := fun x hx => hacc x (by simp [hx])
    simp only [absorbChunk]
    split
    · have hcur' : 0 < (FeeFrac.add top cur).size := by simp [FeeFrac.add]; omega
      have hEq1 : (top :: rest).reverse ++ [cur] ++ R = rest.reverse ++ [top, cur] ++ R := by
        simp [List.reverse_cons, List.append_assoc]
      have hsum' : sumFeeFrac (rest.reverse ++ [FeeFrac.add top cur] ++ R) = sumFeeFrac cs := by
        rw [← hsum, hEq1]
        simp only [sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
        congr 1 <;> omega
      have hle1 : ∀ p d (hd : 0 < d), 0 ≤ p →
          QVal.le (evalDiagram (rest.reverse ++ [top, cur] ++ R)
                    (allPos_append (allPos_append (allPos_reverse hrest) (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact htop; exact hcur)) hR) p d hd)
                  (evalDiagram cs hcs p d hd) := by
        intro p d hd hp
        have hEqEval : QVal.eqv
            (evalDiagram (rest.reverse ++ [top, cur] ++ R) (allPos_append (allPos_append (allPos_reverse hrest) (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact htop; exact hcur)) hR) p d hd)
            (evalDiagram ((top :: rest).reverse ++ [cur] ++ R) (allPos_append (allPos_append (allPos_reverse hacc) (by intro x hx; simp at hx; subst hx; exact hcur)) hR) p d hd) := by
          unfold evalDiagram; simp only [hEq1]; unfold QVal.eqv; rfl
        exact QVal.le_of_eqv_left hEqEval (hle p d hd hp)
      have hle2 := evalDiagram_chord_le_concave rest.reverse top cur R cs (allPos_reverse hrest) htop hcur hR hcs hm (by rw [← hEq1]; exact hsum) hle1
      exact ih (FeeFrac.add top cur) hcur' hrest hsum' hle2
    · intro p d hd hp
      have hEq2 : (cur :: top :: rest).reverse ++ R = (top :: rest).reverse ++ [cur] ++ R := by
        simp [List.reverse_cons, List.append_assoc]
      have hEqEval : QVal.eqv
          (evalDiagram ((cur :: top :: rest).reverse ++ R) (allPos_append (allPos_reverse (by intro x hx; cases hx with | head => exact hcur | tail _ h => exact hacc x h)) hR) p d hd)
          (evalDiagram ((top :: rest).reverse ++ [cur] ++ R) (allPos_append (allPos_append (allPos_reverse hacc) (by intro x hx; simp at hx; subst hx; exact hcur)) hR) p d hd) := by
        unfold evalDiagram; simp only [hEq2]; unfold QVal.eqv; rfl
      exact QVal.le_of_eqv_left hEqEval (hle p d hd hp)

theorem evalDiagram_chunkList_le_of_concave (xs cs : List FeeFrac)
    (hxs : AllPos xs) (hcs : AllPos cs) (hm : MonotoneChunks cs)
    (hsum : sumFeeFrac xs = sumFeeFrac cs)
    (hle : ∀ p d (hd : 0 < d), 0 ≤ p → QVal.le (evalDiagram xs hxs p d hd) (evalDiagram cs hcs p d hd)) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (chunkList xs) (chunkList_allPos xs hxs) p d hd) (evalDiagram cs hcs p d hd) := by
  suffices h : ∀ (rem acc : List FeeFrac) (hrem : AllPos rem) (hacc : AllPos acc),
      sumFeeFrac (acc.reverse ++ rem) = sumFeeFrac cs →
      (∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram (acc.reverse ++ rem) (allPos_append (allPos_reverse hacc) hrem) p d hd)
                (evalDiagram cs hcs p d hd)) →
      ∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram (chunkListRev rem acc).reverse (allPos_reverse (chunkListRev_allPos rem acc hrem hacc)) p d hd)
                (evalDiagram cs hcs p d hd) by
    exact h xs [] hxs (fun _ hx => by simp at hx) (by simpa using hsum) (by simpa using hle)
  intro rem
  induction rem with
  | nil =>
    intro acc _ hacc _ hle' p d hd hp
    simpa [chunkListRev] using hle' p d hd hp
  | cons x rest ih =>
    intro acc hrem hacc hsum' hle'
    have hx : 0 < x.size := hrem x (by simp)
    have hrest : AllPos rest := fun z hz => hrem z (by simp [hz])
    have hEq : acc.reverse ++ [x] ++ rest = acc.reverse ++ x :: rest := by simp [List.append_assoc]
    have hsum1 : sumFeeFrac (acc.reverse ++ [x] ++ rest) = sumFeeFrac cs := by rw [hEq]; exact hsum'
    have hle1 : ∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram (acc.reverse ++ [x] ++ rest) (allPos_append (allPos_append (allPos_reverse hacc) (by intro z hz; simp at hz; subst hz; exact hx)) hrest) p d hd)
                (evalDiagram cs hcs p d hd) := by
      intro p d hd hp
      have hEqE : QVal.eqv
          (evalDiagram (acc.reverse ++ [x] ++ rest) (allPos_append (allPos_append (allPos_reverse hacc) (by intro z hz; simp at hz; subst hz; exact hx)) hrest) p d hd)
          (evalDiagram (acc.reverse ++ x :: rest) (allPos_append (allPos_reverse hacc) hrem) p d hd) := by
        unfold evalDiagram; simp only [hEq]; unfold QVal.eqv; rfl
      exact QVal.le_of_eqv_left hEqE (hle' p d hd hp)
    have hstep := absorbChunk_diagram_le_concave x acc rest cs hx hacc hrest hcs hm hsum1 hle1
    have hsum2 : sumFeeFrac ((absorbChunk x acc).reverse ++ rest) = sumFeeFrac cs := by
      rw [sumFeeFrac_append, sumFeeFrac_reverse, absorbChunk_sum]
      rw [← hsum', sumFeeFrac_append, sumFeeFrac_reverse]
      simp only [sumFeeFrac, FeeFrac.add]; congr 1 <;> omega
    exact ih (absorbChunk x acc) hrest (absorbChunk_allPos x acc hx hacc) hsum2 hstep

def StrongPrefixInv (xs : List FeeFrac) : Prop :=
  ∀ u v, u ≠ [] → v ≠ [] → xs = u ++ v → feeRateLt (sumFeeFrac u) (sumFeeFrac xs) = true

theorem strongPrefixInv_singleton (x : FeeFrac) : StrongPrefixInv [x] := by
  intro u v hu hv heq
  cases u with
  | nil => contradiction
  | cons _ u' =>
    cases u' with
    | nil => cases v with | nil => contradiction | cons _ _ => simp at heq
    | cons _ _ => simp at heq

theorem feeRateLt_of_add_right {a b : FeeFrac} (h : feeRateLt a (FeeFrac.add a b) = true) :
    feeRateLt a b = true := by
  simp only [feeRateLt, decide_eq_true_eq] at h ⊢
  simp only [FeeFrac.add] at h
  rw [Int.mul_add, Int.add_mul] at h
  omega

theorem strongPrefixInv_append (a b : List FeeFrac)
    (ha : AllPos a) (hb : AllPos b) (hna : a ≠ []) (hnb : b ≠ [])
    (hpa : StrongPrefixInv a) (hpb : StrongPrefixInv b)
    (hlt : feeRateLt (sumFeeFrac a) (sumFeeFrac b) = true) :
    StrongPrefixInv (a ++ b) := by
  intro u v hu hv heq
  have hSa : 0 < (sumFeeFrac a).size := allPos_sum_pos a ha hna
  have hSb : 0 < (sumFeeFrac b).size := allPos_sum_pos b hb hnb
  rw [sumFeeFrac_append]
  rcases List.append_eq_append_iff.mp heq with ⟨w, rfl, hbw⟩ | ⟨w, rfl, haw⟩
  · cases w with
    | nil =>
      simp only [List.append_nil]
      exact feeRateLt_add_left (sumFeeFrac a) (sumFeeFrac b) hlt
    | cons x xs =>
      have hwne : x :: xs ≠ [] := by simp
      have hpb' := hpb (x :: xs) v hwne hv hbw
      rw [hbw] at hpb'
      have hw_lt_v : feeRateLt (sumFeeFrac (x :: xs)) (sumFeeFrac v) = true := by
        rw [sumFeeFrac_append] at hpb'
        exact feeRateLt_of_add_right hpb'
      have hSw : 0 < (sumFeeFrac (x :: xs)).size :=
        allPos_sum_pos (x :: xs) (fun z hz => hb z (by rw [hbw]; exact List.mem_append_left v hz)) hwne
      have hSv : 0 < (sumFeeFrac v).size :=
        allPos_sum_pos v (fun z hz => hb z (by rw [hbw]; simp [hz])) hv
      have hb_lt_v : feeRateLt (sumFeeFrac b) (sumFeeFrac v) = true := by
        rw [hbw, sumFeeFrac_append]
        exact feeRateLt_add_right (sumFeeFrac (x :: xs)) (sumFeeFrac v) hw_lt_v
      have ha_lt_v : feeRateLt (sumFeeFrac a) (sumFeeFrac v) = true :=
        feeRateLt_trans _ _ _ hSa hSb hSv hlt hb_lt_v
      have haw_lt_v : feeRateLt (FeeFrac.add (sumFeeFrac a) (sumFeeFrac (x :: xs))) (sumFeeFrac v) = true := by
        simp only [feeRateLt, decide_eq_true_eq] at ha_lt_v hw_lt_v ⊢
        simp only [FeeFrac.add]
        rw [Int.add_mul, Int.mul_add]
        omega
      have hrew : FeeFrac.add (sumFeeFrac a) (sumFeeFrac b) =
                  FeeFrac.add (FeeFrac.add (sumFeeFrac a) (sumFeeFrac (x :: xs))) (sumFeeFrac v) := by
        rw [hbw, sumFeeFrac_append]
        simp only [FeeFrac.add]; congr 1 <;> omega
      rw [sumFeeFrac_append, hrew]
      exact feeRateLt_add_left _ _ haw_lt_v
  · cases w with
    | nil =>
      simp only [List.append_nil] at hlt ⊢
      exact feeRateLt_add_left (sumFeeFrac u) (sumFeeFrac b) hlt
    | cons x xs =>
      have hwne : x :: xs ≠ [] := by simp
      have hpa' := hpa u (x :: xs) hu hwne rfl
      have hSu : 0 < (sumFeeFrac u).size :=
        allPos_sum_pos u (fun z hz => ha z (by simp [hz])) hu
      have hSab : 0 < (FeeFrac.add (sumFeeFrac (u ++ x :: xs)) (sumFeeFrac b)).size := by
        simp [FeeFrac.add]; omega
      exact feeRateLt_trans _ _ _ hSu hSa hSab hpa' (feeRateLt_add_left (sumFeeFrac (u ++ x :: xs)) (sumFeeFrac b) hlt)

theorem monotone_sum_le_head (c : FeeFrac) (rest : List FeeFrac)
    (hc : 0 < c.size) (hrest : AllPos rest) (hm : MonotoneChunks (c :: rest)) :
    feeRateLe (sumFeeFrac (c :: rest)) c = true := by
  have hall := monotone_head_ge_all c rest hc hrest hm
  suffices h : ∀ xs, (∀ x ∈ xs, feeRateLe x c = true) →
      (sumFeeFrac xs).fee * c.size ≤ c.fee * (sumFeeFrac xs).size by
    simp only [feeRateLe, decide_eq_true_eq]
    simp only [sumFeeFrac, FeeFrac.add]
    have hr := h rest hall
    rw [Int.add_mul, Int.mul_add]
    omega
  intro xs
  induction xs with
  | nil => intro _; simp [sumFeeFrac, FeeFrac.empty]
  | cons y ys ih =>
    intro hy
    have h1 : feeRateLe y c = true := hy y (by simp)
    simp only [feeRateLe, decide_eq_true_eq] at h1
    have h2 := ih (fun z hz => hy z (by simp [hz]))
    simp only [sumFeeFrac, FeeFrac.add]
    rw [Int.add_mul, Int.mul_add]
    omega

theorem absorbChunk_parts (curPart : List FeeFrac) (parts : List (List FeeFrac)) (acc : List FeeFrac)
    (hcur : curPart ≠ [])
    (hparts : ∀ p ∈ parts, p ≠ [])
    (hprefix : ∀ top rest, acc = top :: rest →
      feeRateLe (sumFeeFrac (parts.reverse.flatten ++ curPart)) top = true) :
    ∃ parts' : List (List FeeFrac), (∀ p ∈ parts', p ≠ []) ∧
      parts'.reverse.flatten = parts.reverse.flatten ++ curPart ∧
      absorbChunk (sumFeeFrac curPart) (parts.map sumFeeFrac ++ acc) = parts'.map sumFeeFrac ++ acc := by
  induction parts generalizing curPart with
  | nil =>
    cases acc with
    | nil =>
      refine ⟨[curPart], ?_, ?_, ?_⟩
      · intro p hp; simp at hp; subst hp; exact hcur
      · simp
      · simp [absorbChunk]
    | cons top rest =>
      have hle := hprefix top rest rfl
      simp only [feeRateLe, decide_eq_true_eq] at hle
      simp only [List.reverse_nil, List.flatten_nil, List.nil_append] at hle
      have hnotlt : feeRateLt top (sumFeeFrac curPart) = false := by
        simp only [feeRateLt, decide_eq_false_iff_not]; omega
      refine ⟨[curPart], ?_, ?_, ?_⟩
      · intro p hp; simp at hp; subst hp; exact hcur
      · simp
      · simp [absorbChunk, hnotlt]
  | cons topPart restParts ih =>
    simp only [List.map_cons, List.cons_append, absorbChunk]
    split
    · have hmerged : topPart ++ curPart ≠ [] := by
        intro h; have := List.append_eq_nil_iff.mp h; exact hcur this.2
      have hrest : ∀ p ∈ restParts, p ≠ [] := fun p hp => hparts p (by simp [hp])
      have hpref' : ∀ top rest, acc = top :: rest →
          feeRateLe (sumFeeFrac (restParts.reverse.flatten ++ (topPart ++ curPart))) top = true := by
        intro top rest hacc
        have heq : restParts.reverse.flatten ++ (topPart ++ curPart) =
                   (topPart :: restParts).reverse.flatten ++ curPart := by
          simp [List.reverse_cons, List.flatten_append, List.append_assoc]
        rw [heq]
        exact hprefix top rest hacc
      rcases ih (topPart ++ curPart) hmerged hrest hpref' with ⟨parts', hne', hflat', habs⟩
      refine ⟨parts', hne', ?_, ?_⟩
      · rw [hflat']; simp [List.reverse_cons, List.flatten_append, List.append_assoc]
      · rw [← sumFeeFrac_append]; exact habs
    · refine ⟨curPart :: topPart :: restParts, ?_, ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact hcur
        | tail _ h => exact hparts p h
      · simp [List.reverse_cons, List.flatten_append, List.append_assoc]
      · rfl

theorem chunkListRev_strongPrefix (xs : List FeeFrac) (acc : List FeeFrac)
    (hxs : AllPos xs) (hne : xs ≠ []) (hsp : StrongPrefixInv xs)
    (haccPos : AllPos acc)
    (hacc : ∀ top rest, acc = top :: rest → feeRateLe (sumFeeFrac xs) top = true) :
    chunkListRev xs acc = sumFeeFrac xs :: acc := by
  have hprefLe : ∀ u v, u ≠ [] → xs = u ++ v →
      ∀ top rest, acc = top :: rest → feeRateLe (sumFeeFrac u) top = true := by
    intro u v hu heq top rest haccEq
    cases v with
    | nil =>
      simp only [List.append_nil] at heq; rw [← heq]; exact hacc top rest haccEq
    | cons y ys =>
      have hlt := hsp u (y :: ys) hu (by simp) heq
      have hle := hacc top rest haccEq
      have hSu : 0 < (sumFeeFrac u).size := allPos_sum_pos u (fun z hz => hxs z (by rw [heq]; simp [hz])) hu
      have hSxs : 0 < (sumFeeFrac xs).size := allPos_sum_pos xs hxs hne
      have hStop : 0 < top.size := haccPos top (by rw [haccEq]; simp)
      have hle1 : feeRateLe (sumFeeFrac u) (sumFeeFrac xs) = true := by
        simp only [feeRateLt, decide_eq_true_eq] at hlt
        simp only [feeRateLe, decide_eq_true_eq]; omega
      exact feeRateLe_trans _ _ _ hSu hSxs hStop hle1 hle
  suffices h : ∀ (rem : List FeeFrac) (parts : List (List FeeFrac)),
      (∀ p ∈ parts, p ≠ []) →
      StackSorted (parts.map sumFeeFrac) →
      xs = parts.reverse.flatten ++ rem →
      ∃ parts' : List (List FeeFrac), (∀ p ∈ parts', p ≠ []) ∧
        StackSorted (parts'.map sumFeeFrac) ∧
        parts'.reverse.flatten = xs ∧
        chunkListRev rem (parts.map sumFeeFrac ++ acc) = parts'.map sumFeeFrac ++ acc by
    rcases h xs [] (fun _ hp => by simp at hp) trivial (by simp) with ⟨parts', hne', hsort', hflat', hrev⟩
    simp only [List.map_nil, List.nil_append] at hrev
    rw [hrev]
    cases hpr : parts'.reverse with
    | nil =>
      rw [hpr] at hflat'; simp at hflat'; exact absurd hflat' hne
    | cons p1 restP =>
      cases restP with
      | nil =>
        have hpeq : parts' = [p1] := by
          have := congrArg List.reverse hpr; simpa using this
        rw [hpeq]
        rw [hpr] at hflat'; simp at hflat'; rw [hflat']; rfl
      | cons p2 moreP =>
        have hp1ne : p1 ≠ [] := hne' p1 (List.mem_reverse.mp (by rw [hpr]; simp))
        have hp2ne : p2 ≠ [] := hne' p2 (List.mem_reverse.mp (by rw [hpr]; simp))
        have htailne : (p2 :: moreP).flatten ≠ [] := by
          intro hnil
          simp only [List.flatten_cons, List.append_eq_nil_iff] at hnil
          exact hp2ne hnil.1
        have hxsEq : xs = p1 ++ (p2 :: moreP).flatten := by
          rw [← hflat', hpr]; simp
        have hlt := hsp p1 (p2 :: moreP).flatten hp1ne htailne hxsEq
        have hm : MonotoneChunks (parts'.map sumFeeFrac).reverse :=
          stackSorted_reverse_monotone _ hsort'
        have hmapRev : (parts'.map sumFeeFrac).reverse = sumFeeFrac p1 :: (p2 :: moreP).map sumFeeFrac := by
          rw [← List.map_reverse, hpr]; simp
        rw [hmapRev] at hm
        have hAllParts : AllPos (sumFeeFrac p1 :: (p2 :: moreP).map sumFeeFrac) := by
          intro c hc
          cases hc with
          | head => exact allPos_sum_pos p1 (fun z hz => hxs z (by rw [hxsEq]; exact List.mem_append_left _ hz)) hp1ne
          | tail _ hmem =>
            rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
            have hpne : p ≠ [] := hne' p (List.mem_reverse.mp (by rw [hpr]; exact List.mem_cons_of_mem _ hp))
            have hpSub : ∀ z ∈ p, z ∈ xs := by
              intro z hz
              rw [← hflat', hpr, List.flatten_cons, List.mem_append]
              right; exact List.mem_flatten.mpr ⟨p, hp, hz⟩
            exact allPos_sum_pos p (fun z hz => hxs z (hpSub z hz)) hpne
        have hsumLe := monotone_sum_le_head (sumFeeFrac p1) ((p2 :: moreP).map sumFeeFrac)
          (hAllParts _ (by simp)) (fun c hc => hAllParts c (List.mem_cons_of_mem _ hc)) hm
        have hsumEq : sumFeeFrac (sumFeeFrac p1 :: (p2 :: moreP).map sumFeeFrac) = sumFeeFrac xs := by
          have hfl : ∀ ps : List (List FeeFrac), sumFeeFrac (ps.map sumFeeFrac) = sumFeeFrac ps.flatten := by
            intro ps
            induction ps with
            | nil => simp [sumFeeFrac]
            | cons a as iha => simp [sumFeeFrac, sumFeeFrac_append, iha]
          have : sumFeeFrac (sumFeeFrac p1 :: (p2 :: moreP).map sumFeeFrac) =
                 sumFeeFrac ((p1 :: p2 :: moreP).map sumFeeFrac) := rfl
          rw [this, hfl, ← hpr, hflat']
        rw [hsumEq] at hsumLe
        simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at hlt hsumLe
        omega
  intro rem
  induction rem with
  | nil =>
    intro parts hneP hsortP hEq
    simp only [List.append_nil] at hEq
    exact ⟨parts, hneP, hsortP, hEq.symm, rfl⟩
  | cons x rest ih =>
    intro parts hneP hsortP hEq
    simp only [chunkListRev]
    have hxEq : x = sumFeeFrac [x] := by cases x; simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty]
    have habs := absorbChunk_parts [x] parts acc (by simp) hneP (fun top restA haccA => by
      have hxsEq : xs = (parts.reverse.flatten ++ [x]) ++ rest := by
        rw [hEq]; simp [List.append_assoc]
      exact hprefLe (parts.reverse.flatten ++ [x]) rest (by simp) hxsEq top restA haccA)
    rcases habs with ⟨parts1, hne1, hflat1, habsEq⟩
    rw [hxEq, habsEq]
    have hsort1 : StackSorted (parts1.map sumFeeFrac) := by
      have hsAux : ∀ (cur : FeeFrac) (st : List FeeFrac), StackSorted st →
          ∀ (st1 : List FeeFrac), absorbChunk cur (st ++ acc) = st1 ++ acc →
          st1.length ≤ st.length + 1 →
          StackSorted st1 := by
        intro cur st
        induction st generalizing cur with
        | nil =>
          intro _ st1 heq hlen
          cases acc with
          | nil =>
            simp [absorbChunk] at heq; subst heq; trivial
          | cons top _ =>
            simp only [List.nil_append] at heq
            cases st1 with
            | nil => trivial
            | cons a st1' =>
              cases st1' with
              | nil => trivial
              | cons _ _ => simp at hlen
        | cons s sr ihs =>
          intro hss st1 heq hlen
          simp only [List.cons_append, absorbChunk] at heq
          split at heq
          · have hsr : StackSorted sr := by cases sr with | nil => trivial | cons _ _ => exact hss.2
            have hltLen : st1.length ≤ sr.length + 1 := by
              have hlenEq := congrArg List.length heq
              have hleA : ∀ c l, (absorbChunk c l).length ≤ l.length + 1 := by
                intro c l
                induction l generalizing c with
                | nil => simp [absorbChunk]
                | cons h ls ihl =>
                  simp only [absorbChunk]
                  split
                  · have := ihl (FeeFrac.add h c); simp at this ⊢; omega
                  · simp
              have := hleA (FeeFrac.add s cur) (sr ++ acc)
              simp only [List.length_append] at hlenEq this
              omega
            exact ihs (FeeFrac.add s cur) hsr st1 heq hltLen
          · rename_i hnot
            have hst1Eq : st1 = cur :: s :: sr := by
              have : (cur :: s :: sr) ++ acc = st1 ++ acc := by simpa using heq
              exact (List.append_cancel_right this).symm
            rw [hst1Eq]
            simp only [StackSorted]
            refine ⟨?_, hss⟩
            simp only [feeRateLt, decide_eq_true_eq] at hnot
            simp only [feeRateLe, decide_eq_true_eq]; omega
      have hlen1 : (parts1.map sumFeeFrac).length ≤ (parts.map sumFeeFrac).length + 1 := by
        have hlenEq := congrArg List.length habsEq
        have hleA : ∀ c l, (absorbChunk c l).length ≤ l.length + 1 := by
          intro c l
          induction l generalizing c with
          | nil => simp [absorbChunk]
          | cons h ls ihl =>
            simp only [absorbChunk]
            split
            · have := ihl (FeeFrac.add h c); simp at this ⊢; omega
            · simp
        have := hleA (sumFeeFrac [x]) (parts.map sumFeeFrac ++ acc)
        simp only [List.length_append, List.length_map] at hlenEq this ⊢
        omega
      exact hsAux (sumFeeFrac [x]) (parts.map sumFeeFrac) hsortP (parts1.map sumFeeFrac) habsEq hlen1
    apply ih parts1 hne1 hsort1
    rw [hflat1, hEq]
    simp [List.append_assoc]

theorem chunkList_of_strong_groups (gs : List (List FeeFrac))
    (hpos : ∀ g ∈ gs, AllPos g)
    (hne : ∀ g ∈ gs, g ≠ [])
    (hsp : ∀ g ∈ gs, StrongPrefixInv g)
    (hm : MonotoneChunks (gs.map sumFeeFrac)) :
    chunkList gs.flatten = gs.map sumFeeFrac := by
  suffices h : ∀ (rem : List (List FeeFrac)) (acc : List FeeFrac),
      (∀ g ∈ rem, AllPos g) →
      (∀ g ∈ rem, g ≠ []) →
      (∀ g ∈ rem, StrongPrefixInv g) →
      AllPos acc →
      MonotoneChunks (rem.map sumFeeFrac) →
      (∀ g restG, rem = g :: restG → ∀ top restA, acc = top :: restA → feeRateLe (sumFeeFrac g) top = true) →
      chunkListRev rem.flatten acc = (rem.map sumFeeFrac).reverse ++ acc by
    unfold chunkList
    have h0 := h gs [] hpos hne hsp (fun _ hx => by simp at hx) hm (fun _ _ _ _ _ hacc => by simp at hacc)
    simp only [List.append_nil] at h0
    rw [h0, List.reverse_reverse]
  intro rem
  induction rem with
  | nil =>
    intro acc _ _ _ _ _ _
    simp [chunkListRev]
  | cons g restG ih =>
    intro acc hp hn hsp' haccP hm' hleA
    have hflApp : ∀ a b acc', chunkListRev (a ++ b) acc' = chunkListRev b (chunkListRev a acc') := by
      intro a b
      induction a with
      | nil => intro acc'; simp [chunkListRev]
      | cons x xs iha => intro acc'; simp [chunkListRev, iha]
    simp only [List.flatten_cons]
    rw [hflApp]
    have hgP : AllPos g := hp g (by simp)
    have hgNe : g ≠ [] := hn g (by simp)
    have hgSp : StrongPrefixInv g := hsp' g (by simp)
    have hstep := chunkListRev_strongPrefix g acc hgP hgNe hgSp haccP (hleA g restG rfl)
    rw [hstep]
    have haccP' : AllPos (sumFeeFrac g :: acc) := by
      intro c hc; simp only [List.mem_cons] at hc
      rcases hc with rfl | h; exact allPos_sum_pos g hgP hgNe; exact haccP c h
    have hmRest : MonotoneChunks (restG.map sumFeeFrac) := by
      cases restG with
      | nil => trivial
      | cons _ _ => exact hm'.2
    have hleA' : ∀ g' restG', restG = g' :: restG' → ∀ top restA, sumFeeFrac g :: acc = top :: restA →
        feeRateLe (sumFeeFrac g') top = true := by
      intro g' restG' hEq top restA htop
      cases htop
      rw [hEq] at hm'
      exact hm'.1
    have hrec := ih (sumFeeFrac g :: acc) (fun x hx => hp x (by simp [hx])) (fun x hx => hn x (by simp [hx]))
      (fun x hx => hsp' x (by simp [hx])) haccP' hmRest hleA'
    rw [hrec]
    simp [List.reverse_cons, List.append_assoc]

theorem evalDiagram_absorbChunk_ge (cur : FeeFrac) (acc R : List FeeFrac)
    (hcur : 0 < cur.size) (hacc : AllPos acc) (hR : AllPos R) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (acc.reverse ++ [cur] ++ R)
                (allPos_append (allPos_append (allPos_reverse hacc) (by intro x hx; simp at hx; subst hx; exact hcur)) hR) p d hd)
              (evalDiagram ((absorbChunk cur acc).reverse ++ R)
                (allPos_append (allPos_reverse (absorbChunk_allPos cur acc hcur hacc)) hR) p d hd) := by
  induction acc generalizing cur with
  | nil =>
    intro p d hd _
    simp only [absorbChunk, List.reverse_nil, List.nil_append, List.reverse_singleton]
    exact QVal.le_refl _
  | cons top rest ih =>
    have htop : 0 < top.size := hacc top (by simp)
    have hrest : AllPos rest := fun x hx => hacc x (by simp [hx])
    simp only [absorbChunk]
    split
    · rename_i hlt
      have hcur' : 0 < (FeeFrac.add top cur).size := by simp [FeeFrac.add]; omega
      intro p d hd hp
      have hEq1 : (top :: rest).reverse ++ [cur] ++ R = rest.reverse ++ [top, cur] ++ R := by
        simp [List.reverse_cons, List.append_assoc]
      have hEqE1 : QVal.eqv
          (evalDiagram ((top :: rest).reverse ++ [cur] ++ R)
            (allPos_append (allPos_append (allPos_reverse hacc) (by intro x hx; simp at hx; subst hx; exact hcur)) hR) p d hd)
          (evalDiagram (rest.reverse ++ [top, cur] ++ R)
            (allPos_append (allPos_append (allPos_reverse hrest) (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact htop; exact hcur)) hR) p d hd) := by
        unfold evalDiagram; simp only [hEq1]; unfold QVal.eqv; rfl
      have hsp := evalDiagramFrom_splice_le rest.reverse [top, cur] [FeeFrac.add top cur] R
        (allPos_reverse hrest)
        (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact htop; exact hcur)
        (by intro x hx; simp at hx; subst hx; exact hcur')
        hR
        (by simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty])
        (fun acc' p' d' hd' hge' => evalDiagramFrom_merge_le top cur htop hcur hlt _ _ acc' p' d' hd' hge')
        p d hd hp
      have hrec := ih (FeeFrac.add top cur) hcur' hrest p d hd hp
      exact QVal.le_of_eqv_left hEqE1 (QVal.le_trans hsp hrec)
    · intro p d hd _
      have hEq2 : (cur :: top :: rest).reverse ++ R = (top :: rest).reverse ++ [cur] ++ R := by
        simp [List.reverse_cons, List.append_assoc]
      have hEqE2 : QVal.eqv
          (evalDiagram ((top :: rest).reverse ++ [cur] ++ R)
            (allPos_append (allPos_append (allPos_reverse hacc) (by intro x hx; simp at hx; subst hx; exact hcur)) hR) p d hd)
          (evalDiagram ((cur :: top :: rest).reverse ++ R)
            (allPos_append (allPos_reverse (by intro x hx; cases hx with | head => exact hcur | tail _ h => exact hacc x h)) hR) p d hd) := by
        unfold evalDiagram; simp only [hEq2]; unfold QVal.eqv; rfl
      exact QVal.le_of_eqv_left hEqE2 (QVal.le_refl _)

theorem evalDiagram_chunkList_ge_raw (xs : List FeeFrac) (hxs : AllPos xs) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram xs hxs p d hd) (evalDiagram (chunkList xs) (chunkList_allPos xs hxs) p d hd) := by
  suffices h : ∀ (rem acc : List FeeFrac) (hrem : AllPos rem) (hacc : AllPos acc),
      ∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram (acc.reverse ++ rem) (allPos_append (allPos_reverse hacc) hrem) p d hd)
                (evalDiagram (chunkListRev rem acc).reverse (allPos_reverse (chunkListRev_allPos rem acc hrem hacc)) p d hd) by
    intro p d hd hp
    have h0 := h xs [] hxs (fun _ hx => by simp at hx) p d hd hp
    simpa [chunkList] using h0
  intro rem
  induction rem with
  | nil =>
    intro acc _ hacc p d hd _
    simp only [chunkListRev, List.append_nil]
    exact QVal.le_refl _
  | cons x rest ih =>
    intro acc hrem hacc p d hd hp
    have hx : 0 < x.size := hrem x (by simp)
    have hrest : AllPos rest := fun z hz => hrem z (by simp [hz])
    have hEq : acc.reverse ++ x :: rest = acc.reverse ++ [x] ++ rest := by simp [List.append_assoc]
    have hEqE : QVal.eqv
        (evalDiagram (acc.reverse ++ x :: rest) (allPos_append (allPos_reverse hacc) hrem) p d hd)
        (evalDiagram (acc.reverse ++ [x] ++ rest) (allPos_append (allPos_append (allPos_reverse hacc) (by intro z hz; simp at hz; subst hz; exact hx)) hrest) p d hd) := by
      unfold evalDiagram; simp only [hEq]; unfold QVal.eqv; rfl
    have h1 := evalDiagram_absorbChunk_ge x acc rest hx hacc hrest p d hd hp
    have h2 := ih (absorbChunk x acc) hrest (absorbChunk_allPos x acc hx hacc) p d hd hp
    exact QVal.le_of_eqv_left hEqE (QVal.le_trans h1 h2)

def GroupFeeInv (feeFn : Nat → FeeFrac) (gr : Group) : Prop :=
  gr.txs ≠ [] ∧
  AllPos (gr.txs.map feeFn) ∧
  gr.fr = sumFeeFrac (gr.txs.map feeFn) ∧
  StrongPrefixInv (gr.txs.map feeFn)

theorem groupFeeInv_merge (feeFn : Nat → FeeFrac) (p c : Group)
    (hp : GroupFeeInv feeFn p) (hc : GroupFeeInv feeFn c)
    (hlt : feeRateLt p.fr c.fr = true) :
    GroupFeeInv feeFn { txs := p.txs ++ c.txs, mask := p.mask ||| c.mask, deps := p.deps ||| c.deps, fr := FeeFrac.add p.fr c.fr } := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; exact hp.1 (List.append_eq_nil_iff.mp h).1
  · rw [List.map_append]; exact allPos_append hp.2.1 hc.2.1
  · rw [List.map_append, sumFeeFrac_append, ← hp.2.2.1, ← hc.2.2.1]
  · rw [List.map_append]
    apply strongPrefixInv_append (p.txs.map feeFn) (c.txs.map feeFn) hp.2.1 hc.2.1
      (by simp [hp.1]) (by simp [hc.1]) hp.2.2.2 hc.2.2.2
    rw [← hp.2.2.1, ← hc.2.2.1]; exact hlt

theorem stackSorted_append_monotone (b a : List FeeFrac)
    (hb : StackSorted b) (ha : MonotoneChunks a)
    (hlink : ∀ x bx y ay, b = x :: bx → a = y :: ay → feeRateLe y x = true) :
    MonotoneChunks (b.reverse ++ a) := by
  induction b generalizing a with
  | nil => simpa using ha
  | cons x bx ih =>
    have hbx : StackSorted bx := by cases bx with | nil => trivial | cons _ _ => exact hb.2
    have hxa : MonotoneChunks (x :: a) := by
      cases a with
      | nil => simp [MonotoneChunks]
      | cons y ay => exact ⟨hlink x bx y ay rfl rfl, ha⟩
    have hlink' : ∀ u bu v av, bx = u :: bu → x :: a = v :: av → feeRateLe v u = true := by
      intro u bu v av hbxEq hxaEq
      cases hxaEq
      rw [hbxEq] at hb
      exact hb.1
    have hrec := ih (x :: a) hbx hxa hlink'
    simpa [List.reverse_cons, List.append_assoc] using hrec

theorem monotone_reverse_stackSorted (xs : List FeeFrac) (hm : MonotoneChunks xs) :
    StackSorted xs.reverse := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => simp [StackSorted]
    | cons y ys =>
      have hih := ih hm.2
      have hrev : (x :: y :: ys).reverse = (y :: ys).reverse ++ [x] := by simp
      rw [hrev]
      have hApp : ∀ l b, StackSorted l → (∀ a, l.getLast? = some a → feeRateLe a b = true) →
          StackSorted (l ++ [b]) := by
        intro l b hsl hlast
        induction l with
        | nil => simp [StackSorted]
        | cons u us ihl =>
          cases us with
          | nil =>
            simp only [List.cons_append, List.nil_append, StackSorted]
            exact ⟨hlast u (by simp), trivial⟩
          | cons v vs =>
            simp only [List.cons_append, StackSorted] at hsl ⊢
            refine ⟨hsl.1, ihl hsl.2 ?_⟩
            intro a hl; apply hlast a; simp [hl]
      apply hApp (y :: ys).reverse x hih
      intro a hl
      have : (y :: ys).reverse.getLast? = some y := by simp [List.reverse_cons]
      rw [this] at hl; cases hl; exact hm.1

theorem bubbleGroupRev_preserves_feeInv (feeFn : Nat → FeeFrac) (cur : Group) (after before : List Group)
    (hcur : GroupFeeInv feeFn cur)
    (hafter : ∀ gr ∈ after, GroupFeeInv feeFn gr)
    (hbefore : ∀ gr ∈ before, GroupFeeInv feeFn gr) :
    ∀ gr ∈ bubbleGroupRev cur after before, GroupFeeInv feeFn gr := by
  induction before generalizing cur after with
  | nil =>
    intro gr hgr
    simp only [bubbleGroupRev, List.mem_append, List.mem_reverse, List.mem_singleton] at hgr
    rcases hgr with h | rfl; exact hafter gr h; exact hcur
  | cons prev rest ih =>
    intro gr hgr
    simp only [bubbleGroupRev] at hgr
    have hpI := hbefore prev (by simp)
    have hrI : ∀ x ∈ rest, GroupFeeInv feeFn x := fun x hx => hbefore x (by simp [hx])
    split at hgr
    · rename_i hlt
      split at hgr
      · exact ih _ after (groupFeeInv_merge feeFn prev cur hpI hcur hlt) hafter hrI gr hgr
      · exact ih cur (prev :: after) hcur (fun x hx => by simp at hx; rcases hx with rfl | h; exact hpI; exact hafter x h) hrI gr hgr
    · simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hgr
      rcases hgr with h | rfl | rfl | h
      · exact hafter gr h
      · exact hcur
      · exact hpI
      · exact hrI gr h

theorem bubbleGroupRev_props (feeFn : Nat → FeeFrac) (cur : Group) (after before : List Group)
    (hcur : GroupFeeInv feeFn cur)
    (hafter : ∀ gr ∈ after, GroupFeeInv feeFn gr)
    (hbefore : ∀ gr ∈ before, GroupFeeInv feeFn gr)
    (hsortB : StackSorted (before.map Group.fr))
    (hsortA : MonotoneChunks (after.map Group.fr))
    (hcurGtA : ∀ a restA, after = a :: restA → feeRateLe a.fr cur.fr = true)
    (hbGtA : ∀ b restB a restA, before = b :: restB → after = a :: restA → feeRateLe a.fr b.fr = true) :
    let res := bubbleGroupRev cur after before
    StackSorted (res.map Group.fr) ∧
    sumFeeFrac (res.reverse.map Group.fr) = sumFeeFrac ((before.reverse ++ cur :: after).map Group.fr) ∧
    (∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram ((before.reverse ++ cur :: after).map Group.fr)
                (by intro f hf; simp only [List.mem_map, List.mem_append, List.mem_reverse, List.mem_cons] at hf
                    rcases hf with ⟨gr, hgr, rfl⟩
                    rcases hgr with h | rfl | h
                    · have := hbefore gr h; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
                    · rw [hcur.2.2.1]; exact allPos_sum_pos _ hcur.2.1 (by simp [hcur.1])
                    · have := hafter gr h; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])) p d hd)
              (evalDiagram (res.reverse.map Group.fr)
                (by intro f hf; simp only [List.mem_map, List.mem_reverse] at hf
                    rcases hf with ⟨gr, hgr, rfl⟩
                    have := bubbleGroupRev_preserves_feeInv feeFn cur after before hcur hafter hbefore gr hgr
                    rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])) p d hd)) := by
  induction before generalizing cur after with
  | nil =>
    have hMono : MonotoneChunks ((cur :: after).map Group.fr) := by
      cases after with
      | nil => simp [MonotoneChunks]
      | cons a restA => exact ⟨hcurGtA a restA rfl, hsortA⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [bubbleGroupRev, List.map_append, List.map_reverse, List.map_singleton]
      have hEq : (after.map Group.fr).reverse ++ [cur.fr] = ((cur :: after).map Group.fr).reverse := by
        simp [List.reverse_cons]
      rw [hEq]
      exact monotone_reverse_stackSorted _ hMono
    · simp [bubbleGroupRev]
    · intro p d hd _
      simp only [bubbleGroupRev, List.reverse_append, List.reverse_reverse, List.reverse_singleton,
        List.singleton_append, List.reverse_nil, List.nil_append]
      exact QVal.le_refl _
  | cons prev rest ih =>
    have hpI : GroupFeeInv feeFn prev := hbefore prev (by simp)
    have hrI : ∀ gr ∈ rest, GroupFeeInv feeFn gr := fun gr hgr => hbefore gr (by simp [hgr])
    have hpPos : 0 < prev.fr.size := by rw [hpI.2.2.1]; exact allPos_sum_pos _ hpI.2.1 (by simp [hpI.1])
    have hcPos : 0 < cur.fr.size := by rw [hcur.2.2.1]; exact allPos_sum_pos _ hcur.2.1 (by simp [hcur.1])
    have hsortRest : StackSorted (rest.map Group.fr) := by
      cases rest with | nil => trivial | cons _ _ => exact hsortB.2
    have hrestAllPos : AllPos (rest.reverse.map Group.fr) := by
      intro f hf; simp only [List.mem_map, List.mem_reverse] at hf
      rcases hf with ⟨gr, hgr, rfl⟩
      have := hrI gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
    have hafterAllPos : AllPos (after.map Group.fr) := by
      intro f hf; simp only [List.mem_map] at hf
      rcases hf with ⟨gr, hgr, rfl⟩
      have := hafter gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
    simp only [bubbleGroupRev]
    split
    · rename_i hlt
      split
      · let merged : Group := { txs := prev.txs ++ cur.txs, mask := prev.mask ||| cur.mask, deps := prev.deps ||| cur.deps, fr := FeeFrac.add prev.fr cur.fr }
        have hmI : GroupFeeInv feeFn merged := groupFeeInv_merge feeFn prev cur hpI hcur hlt
        have hmPos : 0 < merged.fr.size := by simp [merged, FeeFrac.add]; omega
        have hmGtA : ∀ a restA, after = a :: restA → feeRateLe a.fr merged.fr = true := by
          intro a restA hA
          have hap := hbGtA prev rest a restA rfl hA
          have haI := hafter a (by rw [hA]; simp)
          have haPos : 0 < a.fr.size := by rw [haI.2.2.1]; exact allPos_sum_pos _ haI.2.1 (by simp [haI.1])
          have hpc : feeRateLe prev.fr cur.fr = true := by
            simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at hlt ⊢; omega
          exact feeRateLe_trans a.fr prev.fr merged.fr haPos hpPos hmPos hap (feeRateLe_add_left prev.fr cur.fr hpc)
        have hrGtA : ∀ b restB a restA, rest = b :: restB → after = a :: restA → feeRateLe a.fr b.fr = true := by
          intro b restB a restA hR hA
          have hap := hbGtA prev rest a restA rfl hA
          have hpb : feeRateLe prev.fr b.fr = true := by rw [hR] at hsortB; exact hsortB.1
          have haI := hafter a (by rw [hA]; simp)
          have hbI := hrI b (by rw [hR]; simp)
          have haPos : 0 < a.fr.size := by rw [haI.2.2.1]; exact allPos_sum_pos _ haI.2.1 (by simp [haI.1])
          have hbPos : 0 < b.fr.size := by rw [hbI.2.2.1]; exact allPos_sum_pos _ hbI.2.1 (by simp [hbI.1])
          exact feeRateLe_trans a.fr prev.fr b.fr haPos hpPos hbPos hap hpb
        have hrec := ih merged after hmI hafter hrI hsortRest hsortA hmGtA hrGtA
        refine ⟨hrec.1, ?_, ?_⟩
        · rw [hrec.2.1]
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, merged]
          congr 1 <;> omega
        · intro p d hd hp
          have hEq1 : ((prev :: rest).reverse ++ cur :: after).map Group.fr =
                      rest.reverse.map Group.fr ++ [prev.fr, cur.fr] ++ after.map Group.fr := by
            simp [List.reverse_cons, List.append_assoc]
          have hEq2 : (rest.reverse ++ merged :: after).map Group.fr =
                      rest.reverse.map Group.fr ++ [FeeFrac.add prev.fr cur.fr] ++ after.map Group.fr := by
            simp [merged, List.append_assoc]
          have hsp := evalDiagramFrom_splice_le (rest.reverse.map Group.fr) [prev.fr, cur.fr] [FeeFrac.add prev.fr cur.fr] (after.map Group.fr)
            hrestAllPos
            (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact hpPos; exact hcPos)
            (by intro x hx; simp at hx; subst hx; exact hmPos)
            hafterAllPos
            (by simp [sumFeeFrac, FeeFrac.add, FeeFrac.empty])
            (fun acc' p' d' hd' hge' => evalDiagramFrom_merge_le prev.fr cur.fr hpPos hcPos hlt _ _ acc' p' d' hd' hge')
            p d hd hp
          exact QVal.le_of_eqv_left (evalDiagram_congr hEq1 _ _ p d hd)
            (QVal.le_trans hsp (QVal.le_of_eqv_left (evalDiagram_congr hEq2.symm _ _ p d hd) (hrec.2.2 p d hd hp)))
      · have hafter' : ∀ gr ∈ prev :: after, GroupFeeInv feeFn gr := by
          intro gr hgr; simp only [List.mem_cons] at hgr
          rcases hgr with rfl | h; exact hpI; exact hafter gr h
        have hsortA' : MonotoneChunks ((prev :: after).map Group.fr) := by
          cases after with
          | nil => simp [MonotoneChunks]
          | cons a restA => exact ⟨hbGtA prev rest a restA rfl rfl, hsortA⟩
        have hcurGtA' : ∀ a restA, prev :: after = a :: restA → feeRateLe a.fr cur.fr = true := by
          intro a restA hEq; cases hEq
          simp only [feeRateLt, feeRateLe, decide_eq_true_eq] at hlt ⊢; omega
        have hrGtA' : ∀ b restB a restA, rest = b :: restB → prev :: after = a :: restA → feeRateLe a.fr b.fr = true := by
          intro b restB a restA hR hA; cases hA
          rw [hR] at hsortB; exact hsortB.1
        have hrec := ih cur (prev :: after) hcur hafter' hrI hsortRest hsortA' hcurGtA' hrGtA'
        refine ⟨hrec.1, ?_, ?_⟩
        · rw [hrec.2.1]
          simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
          congr 1 <;> omega
        · intro p d hd hp
          have hEq1 : ((prev :: rest).reverse ++ cur :: after).map Group.fr =
                      rest.reverse.map Group.fr ++ [prev.fr, cur.fr] ++ after.map Group.fr := by
            simp [List.reverse_cons, List.append_assoc]
          have hEq2 : (rest.reverse ++ cur :: prev :: after).map Group.fr =
                      rest.reverse.map Group.fr ++ [cur.fr, prev.fr] ++ after.map Group.fr := by
            simp [List.append_assoc]
          have hsp := evalDiagramFrom_splice_le (rest.reverse.map Group.fr) [prev.fr, cur.fr] [cur.fr, prev.fr] (after.map Group.fr)
            hrestAllPos
            (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact hpPos; exact hcPos)
            (by intro x hx; simp at hx; rcases hx with rfl | rfl; exact hcPos; exact hpPos)
            hafterAllPos
            (by simp only [sumFeeFrac, FeeFrac.add, FeeFrac.empty]; congr 1 <;> omega)
            (fun acc' p' d' hd' hge' => evalDiagramFrom_swap_le prev.fr cur.fr hpPos hcPos hlt _ _ acc' p' d' hd' hge')
            p d hd hp
          exact QVal.le_of_eqv_left (evalDiagram_congr hEq1 _ _ p d hd)
            (QVal.le_trans hsp (QVal.le_of_eqv_left (evalDiagram_congr hEq2.symm _ _ p d hd) (hrec.2.2 p d hd hp)))
    · rename_i hnot
      have hcurLeP : feeRateLe cur.fr prev.fr = true := by
        simp only [feeRateLt, decide_eq_true_eq] at hnot
        simp only [feeRateLe, decide_eq_true_eq]; omega
      have hMono : MonotoneChunks (((prev :: rest).reverse ++ cur :: after).map Group.fr) := by
        rw [List.map_append, List.map_reverse]
        apply stackSorted_append_monotone ((prev :: rest).map Group.fr) ((cur :: after).map Group.fr) hsortB
        · cases after with
          | nil => simp [MonotoneChunks]
          | cons a restA => exact ⟨hcurGtA a restA rfl, hsortA⟩
        · intro x bx y ay hx hy
          cases hx; cases hy; exact hcurLeP
      refine ⟨?_, ?_, ?_⟩
      · have hEq : (after.reverse ++ cur :: prev :: rest).map Group.fr =
                   (((prev :: rest).reverse ++ cur :: after).map Group.fr).reverse := by
          simp [List.reverse_append, List.reverse_cons, List.append_assoc]
        rw [hEq]
        exact monotone_reverse_stackSorted _ hMono
      · have hEq : (after.reverse ++ cur :: prev :: rest).reverse = (prev :: rest).reverse ++ cur :: after := by
          simp [List.reverse_append, List.reverse_cons, List.append_assoc]
        rw [hEq]
      · intro p d hd _
        have hEq : (after.reverse ++ cur :: prev :: rest).reverse = (prev :: rest).reverse ++ cur :: after := by
          simp [List.reverse_append, List.reverse_cons, List.append_assoc]
        simp only [hEq]
        exact QVal.le_refl _

theorem foldl_bubbleGroupRev_feeInv (feeFn : Nat → FeeFrac) (depsFn : Nat → Nat)
    (rem : List Nat) (acc : List Group)
    (hrem : AllPos (rem.map feeFn))
    (hacc : ∀ gr ∈ acc, GroupFeeInv feeFn gr) :
    ∀ gr ∈ rem.foldl (fun a idx =>
      let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := depsFn idx, fr := feeFn idx }
      bubbleGroupRev cur [] a) acc, GroupFeeInv feeFn gr := by
  induction rem generalizing acc with
  | nil => exact hacc
  | cons idx rs ihr =>
    simp only [List.foldl_cons]
    have hcur : GroupFeeInv feeFn { txs := [idx], mask := 1 <<< idx, deps := depsFn idx, fr := feeFn idx } := by
      refine ⟨by simp, by intro x hx; simp at hx; subst hx; exact hrem (feeFn idx) (by simp),
        by cases hfe : feeFn idx; simp [hfe, sumFeeFrac, FeeFrac.add, FeeFrac.empty],
        strongPrefixInv_singleton _⟩
    exact ihr _ (fun x hx => hrem x (by simp [hx]))
      (bubbleGroupRev_preserves_feeInv feeFn _ [] acc hcur (fun _ h => by simp at h) hacc)

theorem postLinearizePass_core (feeFn : Nat → FeeFrac) (depsFn : Nat → Nat) (order : List Nat)
    (hpos : AllPos (order.map feeFn)) :
    let groups := (order.foldl (fun acc idx =>
      let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := depsFn idx, fr := feeFn idx }
      bubbleGroupRev cur [] acc
    ) []).reverse
    (∀ gr ∈ groups, GroupFeeInv feeFn gr) ∧
    MonotoneChunks (groups.map Group.fr) ∧
    sumFeeFrac (groups.map Group.fr) = sumFeeFrac (order.map feeFn) ∧
    chunkList (((groups.map Group.txs).flatten).map feeFn) = groups.map Group.fr ∧
    (∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (order.map feeFn) hpos p d hd)
              (evalDiagram (groups.map Group.fr)
                (by intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨gr, hgr, rfl⟩
                    have hinv := foldl_bubbleGroupRev_feeInv feeFn depsFn order [] hpos (fun _ h => by simp at h) gr (List.mem_reverse.mp hgr)
                    rw [hinv.2.2.1]; exact allPos_sum_pos _ hinv.2.1 (by simp [hinv.1])) p d hd)) := by
  suffices h : ∀ (rem : List Nat) (accRev : List Group) (hrem : AllPos (rem.map feeFn))
      (haccInv : ∀ gr ∈ accRev, GroupFeeInv feeFn gr),
      StackSorted (accRev.map Group.fr) →
      let groups := (rem.foldl (fun acc idx =>
        let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := depsFn idx, fr := feeFn idx }
        bubbleGroupRev cur [] acc
      ) accRev).reverse
      (∀ gr ∈ groups, GroupFeeInv feeFn gr) ∧
      MonotoneChunks (groups.map Group.fr) ∧
      sumFeeFrac (groups.map Group.fr) = sumFeeFrac (accRev.reverse.map Group.fr ++ rem.map feeFn) ∧
      (∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram (accRev.reverse.map Group.fr ++ rem.map feeFn)
                  (allPos_append (by intro f hf; simp only [List.mem_map, List.mem_reverse] at hf; rcases hf with ⟨gr, hgr, rfl⟩; have := haccInv gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])) hrem) p d hd)
                (evalDiagram (groups.map Group.fr)
                  (by intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨gr, hgr, rfl⟩
                      have hinv := foldl_bubbleGroupRev_feeInv feeFn depsFn rem accRev hrem haccInv gr (List.mem_reverse.mp hgr)
                      rw [hinv.2.2.1]; exact allPos_sum_pos _ hinv.2.1 (by simp [hinv.1])) p d hd)) by
    rcases h order [] hpos (fun _ hx => by simp at hx) trivial with ⟨hinv, hm, hsum, hle⟩
    simp only [List.reverse_nil, List.map_nil, List.nil_append] at hsum hle
    refine ⟨hinv, hm, hsum, ?_, hle⟩
    let groups := (order.foldl (fun acc idx =>
      let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := depsFn idx, fr := feeFn idx }
      bubbleGroupRev cur [] acc
    ) []).reverse
    have hmapFl : ((groups.map Group.txs).flatten).map feeFn = (groups.map (fun gr => gr.txs.map feeFn)).flatten := by
      rw [List.map_flatten, List.map_map]; rfl
    have hmapFr : groups.map Group.fr = (groups.map (fun gr => gr.txs.map feeFn)).map sumFeeFrac := by
      rw [List.map_map]
      apply List.map_congr_left
      intro gr hgr
      exact (hinv gr hgr).2.2.1
    rw [hmapFl, hmapFr]
    apply chunkList_of_strong_groups
    · intro g hg; simp only [List.mem_map] at hg; rcases hg with ⟨gr, hgr, rfl⟩; exact (hinv gr hgr).2.1
    · intro g hg; simp only [List.mem_map] at hg; rcases hg with ⟨gr, hgr, rfl⟩; simp [(hinv gr hgr).1]
    · intro g hg; simp only [List.mem_map] at hg; rcases hg with ⟨gr, hgr, rfl⟩; exact (hinv gr hgr).2.2.2
    · rw [← hmapFr]; exact hm
  intro rem
  induction rem with
  | nil =>
    intro accRev _ ha hsort
    refine ⟨fun gr hgr => ha gr (List.mem_reverse.mp hgr), ?_, ?_, ?_⟩
    · rw [List.map_reverse]; exact stackSorted_reverse_monotone _ hsort
    · simp
    · intro p d hd _
      simp only [List.foldl_nil, List.map_nil, List.append_nil]
      exact QVal.le_refl _
  | cons idx rest ih =>
    intro accRev hrem ha hsort
    simp only [List.foldl_cons]
    let cur : Group := { txs := [idx], mask := 1 <<< idx, deps := depsFn idx, fr := feeFn idx }
    have hcur : GroupFeeInv feeFn cur := by
      refine ⟨by simp [cur], by intro x hx; simp [cur] at hx; subst hx; exact hrem (feeFn idx) (by simp),
        by cases hfe : feeFn idx; simp [cur, hfe, sumFeeFrac, FeeFrac.add, FeeFrac.empty],
        strongPrefixInv_singleton _⟩
    have hrest : AllPos (rest.map feeFn) := fun x hx => hrem x (by simp [hx])
    have hbubInv := bubbleGroupRev_preserves_feeInv feeFn cur [] accRev hcur (fun _ hx => by simp at hx) ha
    have hbub := bubbleGroupRev_props feeFn cur [] accRev hcur (fun _ hx => by simp at hx) ha hsort trivial
      (fun _ _ h => by simp at h) (fun _ _ _ _ _ h => by simp at h)
    rcases ih (bubbleGroupRev cur [] accRev) hrest hbubInv hbub.1 with ⟨hinv', hm', hsum', hle'⟩
    refine ⟨hinv', hm', ?_, ?_⟩
    · rw [hsum', sumFeeFrac_append, hbub.2.1]
      simp only [List.map_append, List.map_cons, List.map_nil, sumFeeFrac_append, sumFeeFrac, FeeFrac.add, FeeFrac.empty, cur]
      congr 1 <;> omega
    · intro p d hd hp
      have hEq1 : accRev.reverse.map Group.fr ++ (idx :: rest).map feeFn =
                  [] ++ ((accRev.reverse ++ [cur]).map Group.fr) ++ rest.map feeFn := by
        simp [cur, List.append_assoc]
      have hEq2 : (bubbleGroupRev cur [] accRev).reverse.map Group.fr ++ rest.map feeFn =
                  [] ++ ((bubbleGroupRev cur [] accRev).reverse.map Group.fr) ++ rest.map feeFn := by
        simp
      have hPosL : AllPos (accRev.reverse.map Group.fr ++ (idx :: rest).map feeFn) :=
        allPos_append (by intro f hf; simp only [List.mem_map, List.mem_reverse] at hf; rcases hf with ⟨gr, hgr, rfl⟩; have := ha gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])) hrem
      have hPosR : AllPos ((bubbleGroupRev cur [] accRev).reverse.map Group.fr ++ rest.map feeFn) :=
        allPos_append (by intro f hf; simp only [List.mem_map, List.mem_reverse] at hf; rcases hf with ⟨gr, hgr, rfl⟩; have := hbubInv gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])) hrest
      have hStep : QVal.le
          (evalDiagram (accRev.reverse.map Group.fr ++ (idx :: rest).map feeFn) hPosL p d hd)
          (evalDiagram ((bubbleGroupRev cur [] accRev).reverse.map Group.fr ++ rest.map feeFn) hPosR p d hd) := by
        have hPosMid1 : AllPos ((accRev.reverse ++ [cur]).map Group.fr) := by
          intro f hf; simp only [List.mem_map, List.mem_append, List.mem_reverse, List.mem_singleton] at hf
          rcases hf with ⟨gr, hgr, rfl⟩
          rcases hgr with h | rfl
          · have := ha gr h; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
          · rw [hcur.2.2.1]; exact allPos_sum_pos _ hcur.2.1 (by simp [hcur.1])
        have hPosMid2 : AllPos ((bubbleGroupRev cur [] accRev).reverse.map Group.fr) := by
          intro f hf; simp only [List.mem_map, List.mem_reverse] at hf
          rcases hf with ⟨gr, hgr, rfl⟩
          have := hbubInv gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
        have hsp := evalDiagramFrom_splice_le [] ((accRev.reverse ++ [cur]).map Group.fr) ((bubbleGroupRev cur [] accRev).reverse.map Group.fr) (rest.map feeFn)
          (fun _ hx => by simp at hx) hPosMid1 hPosMid2 hrest
          hbub.2.1.symm
          (fun acc' p' d' hd' hge' => by
            have hshift : ∀ cs (hc : AllPos cs) (q : Int),
                QVal.eqv (evalDiagramFrom cs hc acc' q d' hd')
                         ⟨(evalDiagram cs hc (q - acc'.size * d') d' hd').num + acc'.fee * (evalDiagram cs hc (q - acc'.size * d') d' hd').den,
                          (evalDiagram cs hc (q - acc'.size * d') d' hd').den,
                          (evalDiagram cs hc (q - acc'.size * d') d' hd').hden⟩ := by
              intro cs
              suffices hs : ∀ cs (hc : AllPos cs) a0 q,
                  QVal.eqv (evalDiagramFrom cs hc (FeeFrac.add acc' a0) q d' hd')
                           ⟨(evalDiagramFrom cs hc a0 (q - acc'.size * d') d' hd').num + acc'.fee * (evalDiagramFrom cs hc a0 (q - acc'.size * d') d' hd').den,
                            (evalDiagramFrom cs hc a0 (q - acc'.size * d') d' hd').den,
                            (evalDiagramFrom cs hc a0 (q - acc'.size * d') d' hd').hden⟩ by
                intro hc q
                have h0 := hs cs hc FeeFrac.empty q
                have hae : FeeFrac.add acc' FeeFrac.empty = acc' := by cases acc'; simp [FeeFrac.add, FeeFrac.empty]
                rw [hae] at h0; exact h0
              intro cs'
              induction cs' with
              | nil =>
                intro _ a0 q
                simp [evalDiagramFrom, FeeFrac.add, QVal.eqv]; omega
              | cons c rs ihc =>
                intro hc a0 q
                have hcond : q ≤ ((FeeFrac.add acc' a0).size + c.size) * d' ↔ q - acc'.size * d' ≤ (a0.size + c.size) * d' := by
                  simp only [FeeFrac.add]
                  have : (acc'.size + a0.size + c.size) * d' = acc'.size * d' + (a0.size + c.size) * d' := by
                    rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
                  omega
                by_cases hq : q - acc'.size * d' ≤ (a0.size + c.size) * d'
                · have hq' : q ≤ (acc'.size + a0.size + c.size) * d' := by
                    have htmp := hcond.mpr hq; simpa [FeeFrac.add] using htmp
                  simp only [evalDiagramFrom, FeeFrac.add, hq, hq', ite_true, QVal.eqv]
                  have h1 : ((acc'.fee + a0.fee) * c.size - c.fee * (acc'.size + a0.size)) * d' + c.fee * q =
                            (a0.fee * c.size - c.fee * a0.size) * d' + c.fee * (q - acc'.size * d') + acc'.fee * (c.size * d') := by
                    rw [Int.add_mul, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
                    have e1 : c.fee * acc'.size * d' = c.fee * (acc'.size * d') := Int.mul_assoc _ _ _
                    omega
                  rw [h1]
                · have hq' : ¬ q ≤ ((FeeFrac.add acc' a0).size + c.size) * d' := fun h => hq (hcond.mp h)
                  simp only [evalDiagramFrom, hq, hq', ite_false]
                  have hae : FeeFrac.add (FeeFrac.add acc' a0) c = FeeFrac.add acc' (FeeFrac.add a0 c) := by
                    simp only [FeeFrac.add]; congr 1 <;> omega
                  rw [hae]
                  exact ihc (fun x hx => hc x (by simp [hx])) (FeeFrac.add a0 c) q
            have hA := hshift _ hPosMid1 p'
            have hB := hshift _ hPosMid2 p'
            have hMid := hbub.2.2 (p' - acc'.size * d') d' hd' (by omega)
            apply QVal.le_of_eqv_left hA
            apply QVal.le_of_eqv_right hB
            unfold QVal.le at hMid ⊢
            dsimp only
            rw [Int.add_mul, Int.add_mul]
            have e : acc'.fee * (evalDiagram ((accRev.reverse ++ [cur]).map Group.fr) hPosMid1 (p' - acc'.size * d') d' hd').den *
                       (evalDiagram ((bubbleGroupRev cur [] accRev).reverse.map Group.fr) hPosMid2 (p' - acc'.size * d') d' hd').den =
                     acc'.fee * (evalDiagram ((bubbleGroupRev cur [] accRev).reverse.map Group.fr) hPosMid2 (p' - acc'.size * d') d' hd').den *
                       (evalDiagram ((accRev.reverse ++ [cur]).map Group.fr) hPosMid1 (p' - acc'.size * d') d' hd').den := by
              rw [Int.mul_assoc, Int.mul_comm _ (evalDiagram ((bubbleGroupRev cur [] accRev).reverse.map Group.fr) hPosMid2 (p' - acc'.size * d') d' hd').den, ← Int.mul_assoc]
            omega)
          p d hd hp
        have hE1 : QVal.eqv
            (evalDiagram (accRev.reverse.map Group.fr ++ (idx :: rest).map feeFn) hPosL p d hd)
            (evalDiagram ([] ++ (accRev.reverse ++ [cur]).map Group.fr ++ rest.map feeFn) (allPos_append (allPos_append (fun _ hx => by simp at hx) hPosMid1) hrest) p d hd) :=
          evalDiagram_congr hEq1 _ _ p d hd
        have hE2 : QVal.eqv
            (evalDiagram ([] ++ (bubbleGroupRev cur [] accRev).reverse.map Group.fr ++ rest.map feeFn) (allPos_append (allPos_append (fun _ hx => by simp at hx) hPosMid2) hrest) p d hd)
            (evalDiagram ((bubbleGroupRev cur [] accRev).reverse.map Group.fr ++ rest.map feeFn) hPosR p d hd) :=
          evalDiagram_congr hEq2.symm _ _ p d hd
        exact QVal.le_of_eqv_left hE1 (QVal.le_trans hsp (QVal.le_of_eqv_left hE2 (QVal.le_refl _)))
      exact QVal.le_trans hStep (hle' p d hd hp)

def revNeg (xs : List FeeFrac) : List FeeFrac :=
  (xs.map FeeFrac.negFee).reverse

theorem allPos_revNeg {xs : List FeeFrac} (h : AllPos xs) : AllPos (revNeg xs) := by
  intro x hx
  simp only [revNeg, List.mem_reverse, List.mem_map] at hx
  rcases hx with ⟨y, hy, rfl⟩
  exact h y hy

theorem sumFeeFrac_revNeg (xs : List FeeFrac) :
    sumFeeFrac (revNeg xs) = (sumFeeFrac xs).negFee := by
  unfold revNeg
  rw [sumFeeFrac_reverse]
  induction xs with
  | nil => simp [sumFeeFrac, FeeFrac.empty, FeeFrac.negFee]
  | cons x rest ih =>
    simp only [List.map_cons, sumFeeFrac, ih, FeeFrac.negFee, FeeFrac.add]
    congr 1; omega

theorem revNeg_revNeg (xs : List FeeFrac) : revNeg (revNeg xs) = xs := by
  unfold revNeg
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : (FeeFrac.negFee ∘ FeeFrac.negFee) = id := by
    funext x; cases x; simp [FeeFrac.negFee]
  rw [hid, List.map_id]

theorem monotone_revNeg {xs : List FeeFrac} (hm : MonotoneChunks xs) :
    MonotoneChunks (revNeg xs) := by
  unfold revNeg
  apply stackSorted_reverse_monotone
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => simp [StackSorted]
    | cons y ys =>
      simp only [List.map_cons, StackSorted]
      refine ⟨?_, ih hm.2⟩
      have h1 := hm.1
      simp only [feeRateLe, decide_eq_true_eq] at h1 ⊢
      simp only [FeeFrac.negFee]
      rw [Int.neg_mul, Int.neg_mul]; omega

theorem evalDiagram_revNeg (xs : List FeeFrac) (h : AllPos xs) (p d : Int) (hd : 0 < d)
    (hp0 : 0 ≤ p) (hpS : p ≤ (sumFeeFrac xs).size * d) :
    let v1 := evalDiagram xs h p d hd
    let v2 := evalDiagram (revNeg xs) (allPos_revNeg h) ((sumFeeFrac xs).size * d - p) d hd
    v2.num * v1.den = (v1.num - (sumFeeFrac xs).fee * v1.den) * v2.den := by
  induction xs generalizing p with
  | nil =>
    simp only [sumFeeFrac, FeeFrac.empty, Int.zero_mul] at hpS
    have hp : p = 0 := by omega
    subst hp
    simp [revNeg, evalDiagram, evalDiagramFrom, sumFeeFrac, FeeFrac.empty]
  | cons c rest ih =>
    have hc : 0 < c.size := h c (by simp)
    have hr : AllPos rest := fun z hz => h z (by simp [hz])
    have hSr : 0 ≤ (sumFeeFrac rest).size := allPos_sum_nonneg rest hr
    have htotS : (sumFeeFrac (c :: rest)).size = c.size + (sumFeeFrac rest).size := rfl
    have htotF : (sumFeeFrac (c :: rest)).fee = c.fee + (sumFeeFrac rest).fee := rfl
    have hrevCons : revNeg (c :: rest) = revNeg rest ++ [c.negFee] := by
      simp [revNeg, List.reverse_cons]
    let q := (sumFeeFrac (c :: rest)).size * d - p
    have hqEq : q = (c.size + (sumFeeFrac rest).size) * d - p := rfl
    by_cases hpc : p ≤ c.size * d
    · have hqGe : (sumFeeFrac (revNeg rest)).size * d ≤ q := by
        rw [sumFeeFrac_revNeg]
        simp only [FeeFrac.negFee, q, htotS]
        rw [Int.add_mul]; omega
      have hEq1 : QVal.eqv
          (evalDiagram (revNeg (c :: rest)) (allPos_revNeg h) q d hd)
          (evalDiagramFrom [c.negFee] (fun z hz => by simp at hz; subst hz; exact hc) (sumFeeFrac (revNeg rest)) q d hd) := by
        unfold evalDiagram
        have hE : QVal.eqv (evalDiagramFrom (revNeg (c :: rest)) (allPos_revNeg h) FeeFrac.empty q d hd)
                           (evalDiagramFrom (revNeg rest ++ [c.negFee]) (allPos_append (allPos_revNeg hr) (fun z hz => by simp at hz; subst hz; exact hc)) FeeFrac.empty q d hd) := by
          simp only [hrevCons]; unfold QVal.eqv; rfl
        have hA := evalDiagramFrom_append_ge (revNeg rest) [c.negFee] (allPos_revNeg hr) (fun z hz => by simp at hz; subst hz; exact hc) FeeFrac.empty q d hd
          (by simp [FeeFrac.empty]; exact hqGe)
        have hadd : FeeFrac.add FeeFrac.empty (sumFeeFrac (revNeg rest)) = sumFeeFrac (revNeg rest) := by
          cases sumFeeFrac (revNeg rest); simp [FeeFrac.add, FeeFrac.empty]
        rw [hadd] at hA
        exact QVal.eqv_trans hE hA
      have hqLe : q ≤ ((sumFeeFrac (revNeg rest)).size + c.negFee.size) * d := by
        rw [sumFeeFrac_revNeg]
        simp only [FeeFrac.negFee, q, htotS]
        have : (sumFeeFrac rest).size + c.size = c.size + (sumFeeFrac rest).size := by omega
        rw [this]; omega
      have hv1 : evalDiagram (c :: rest) h p d hd = ⟨c.fee * p, c.size * d, Int.mul_pos hc hd⟩ := by
        simp only [evalDiagram, evalDiagramFrom, FeeFrac.empty, Int.zero_add, hpc, ite_true]
        simp only [Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.zero_add]
      have hv2 : QVal.eqv (evalDiagram (revNeg (c :: rest)) (allPos_revNeg h) q d hd)
                          ⟨c.fee * p - (c.fee + (sumFeeFrac rest).fee) * (c.size * d), c.size * d, Int.mul_pos hc hd⟩ := by
        apply QVal.eqv_trans hEq1
        have hqLe' : q ≤ ((sumFeeFrac rest).size + c.size) * d := by
          rw [sumFeeFrac_revNeg] at hqLe
          simpa [FeeFrac.negFee] using hqLe
        simp only [evalDiagramFrom, sumFeeFrac_revNeg, FeeFrac.negFee, hqLe', ite_true, QVal.eqv]
        have hnum : (-(sumFeeFrac rest).fee * c.size - -c.fee * (sumFeeFrac rest).size) * d + -c.fee * q =
                    c.fee * p - (c.fee + (sumFeeFrac rest).fee) * (c.size * d) := by
          rw [hqEq, Int.add_mul, Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul]
          simp only [Int.neg_mul]
          have e1 : (sumFeeFrac rest).fee * c.size * d = (sumFeeFrac rest).fee * (c.size * d) := Int.mul_assoc _ _ _
          have e2 : c.fee * (sumFeeFrac rest).size * d = c.fee * ((sumFeeFrac rest).size * d) := Int.mul_assoc _ _ _
          omega
        rw [hnum]
      unfold QVal.eqv at hv2
      rw [hv1]
      simp only [htotF]
      exact hv2
    · have hpGt : c.size * d < p := by omega
      have hqLe : q ≤ (sumFeeFrac (revNeg rest)).size * d := by
        rw [sumFeeFrac_revNeg]
        simp only [FeeFrac.negFee, q, htotS]
        rw [Int.add_mul]; omega
      have hqNonneg : 0 ≤ q := by simp only [q]; omega
      have hEq2 : QVal.eqv
          (evalDiagram (revNeg (c :: rest)) (allPos_revNeg h) q d hd)
          (evalDiagram (revNeg rest) (allPos_revNeg hr) q d hd) := by
        unfold evalDiagram
        have hE : QVal.eqv (evalDiagramFrom (revNeg (c :: rest)) (allPos_revNeg h) FeeFrac.empty q d hd)
                           (evalDiagramFrom (revNeg rest ++ [c.negFee]) (allPos_append (allPos_revNeg hr) (fun z hz => by simp at hz; subst hz; exact hc)) FeeFrac.empty q d hd) := by
          simp only [hrevCons]; unfold QVal.eqv; rfl
        have hA := evalDiagramFrom_append_le (revNeg rest) [c.negFee] (allPos_revNeg hr) (fun z hz => by simp at hz; subst hz; exact hc) FeeFrac.empty q d hd
          (by simp [FeeFrac.empty]; exact hqNonneg) (by simp [FeeFrac.empty]; exact hqLe)
        exact QVal.eqv_trans hE hA
      have hq' : (sumFeeFrac rest).size * d - (p - c.size * d) = q := by
        simp only [q, htotS]; rw [Int.add_mul]; omega
      have hrec := ih hr (p - c.size * d) (by omega) (by rw [htotS, Int.add_mul] at hpS; omega)
      rw [hq'] at hrec
      have hShift : QVal.eqv
          (evalDiagram (c :: rest) h p d hd)
          ⟨(evalDiagram rest hr (p - c.size * d) d hd).num + c.fee * (evalDiagram rest hr (p - c.size * d) d hd).den,
           (evalDiagram rest hr (p - c.size * d) d hd).den,
           (evalDiagram rest hr (p - c.size * d) d hd).hden⟩ := by
        have hnot : ¬ p ≤ (FeeFrac.empty.size + c.size) * d := by simp [FeeFrac.empty]; omega
        simp only [evalDiagram, evalDiagramFrom, hnot, ite_false]
        have hae : FeeFrac.add FeeFrac.empty c = c := by cases c; simp [FeeFrac.add, FeeFrac.empty]
        rw [hae]
        suffices hs : ∀ cs (hcs : AllPos cs) a0 q0,
            QVal.eqv (evalDiagramFrom cs hcs (FeeFrac.add c a0) q0 d hd)
                     ⟨(evalDiagramFrom cs hcs a0 (q0 - c.size * d) d hd).num + c.fee * (evalDiagramFrom cs hcs a0 (q0 - c.size * d) d hd).den,
                      (evalDiagramFrom cs hcs a0 (q0 - c.size * d) d hd).den,
                      (evalDiagramFrom cs hcs a0 (q0 - c.size * d) d hd).hden⟩ by
          have h0 := hs rest hr FeeFrac.empty p
          have hce : FeeFrac.add c FeeFrac.empty = c := by cases c; simp [FeeFrac.add, FeeFrac.empty]
          rw [hce] at h0; exact h0
        intro cs
        induction cs with
        | nil => intro _ a0 q0; simp [evalDiagramFrom, FeeFrac.add, QVal.eqv]; omega
        | cons x xs ihx =>
          intro hcs a0 q0
          have hcond : q0 ≤ ((FeeFrac.add c a0).size + x.size) * d ↔ q0 - c.size * d ≤ (a0.size + x.size) * d := by
            simp only [FeeFrac.add]
            have : (c.size + a0.size + x.size) * d = c.size * d + (a0.size + x.size) * d := by
              rw [Int.add_mul, Int.add_mul, Int.add_mul]; omega
            omega
          by_cases hqx : q0 - c.size * d ≤ (a0.size + x.size) * d
          · have hqx' : q0 ≤ (c.size + a0.size + x.size) * d := by
              have htmp := hcond.mpr hqx; simpa [FeeFrac.add] using htmp
            simp only [evalDiagramFrom, FeeFrac.add, hqx, hqx', ite_true, QVal.eqv]
            have h1 : ((c.fee + a0.fee) * x.size - x.fee * (c.size + a0.size)) * d + x.fee * q0 =
                      (a0.fee * x.size - x.fee * a0.size) * d + x.fee * (q0 - c.size * d) + c.fee * (x.size * d) := by
              rw [Int.add_mul, Int.mul_add, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
              have e1 : x.fee * c.size * d = x.fee * (c.size * d) := Int.mul_assoc _ _ _
              omega
            rw [h1]
          · have hqx' : ¬ q0 ≤ ((FeeFrac.add c a0).size + x.size) * d := fun h => hqx (hcond.mp h)
            simp only [evalDiagramFrom, hqx, hqx', ite_false]
            have hca : FeeFrac.add (FeeFrac.add c a0) x = FeeFrac.add c (FeeFrac.add a0 x) := by
              simp only [FeeFrac.add]; congr 1 <;> omega
            rw [hca]
            exact ihx (fun z hz => hcs z (by simp [hz])) (FeeFrac.add a0 x) q0
      let v1 := evalDiagram (c :: rest) h p d hd
      let v1r := evalDiagram rest hr (p - c.size * d) d hd
      let v2 := evalDiagram (revNeg (c :: rest)) (allPos_revNeg h) q d hd
      let v2r := evalDiagram (revNeg rest) (allPos_revNeg hr) q d hd
      change v2.num * v1.den = (v1.num - (sumFeeFrac (c :: rest)).fee * v1.den) * v2.den
      unfold QVal.eqv at hEq2 hShift
      change v2.num * v2r.den = v2r.num * v2.den at hEq2
      change v1.num * v1r.den = (v1r.num + c.fee * v1r.den) * v1.den at hShift
      change v2r.num * v1r.den = (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2r.den at hrec
      have hmul1 : v2.num * v2r.den * v1r.den = v2r.num * v2.den * v1r.den := by
        rw [hEq2]
      have hmul2 : v2r.num * v1r.den * v2.den = (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2r.den * v2.den := by
        rw [hrec]
      have hmul3 : v2.num * v1r.den = (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2.den := by
        have hstep1 : v2.num * v1r.den * v2r.den = (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2.den * v2r.den := by
          have e1 : v2.num * v1r.den * v2r.den = v2.num * v2r.den * v1r.den := by
            rw [Int.mul_assoc, Int.mul_comm v1r.den v2r.den, ← Int.mul_assoc]
          have e2 : v2r.num * v2.den * v1r.den = v2r.num * v1r.den * v2.den := by
            rw [Int.mul_assoc, Int.mul_comm v2.den v1r.den, ← Int.mul_assoc]
          have e3 : (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2r.den * v2.den =
                    (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2.den * v2r.den := by
            rw [Int.mul_assoc, Int.mul_comm v2r.den v2.den, ← Int.mul_assoc]
          omega
        have hle1 := int_mul_le_of_pos v2r.hden (by omega : v2.num * v1r.den * v2r.den ≤ (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2.den * v2r.den)
        have hle2 := int_mul_le_of_pos v2r.hden (by omega : (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v2.den * v2r.den ≤ v2.num * v1r.den * v2r.den)
        omega
      have hfinal : (v2.num * v1.den) * v1r.den = ((v1.num - (sumFeeFrac (c :: rest)).fee * v1.den) * v2.den) * v1r.den := by
        have h1 : v2.num * v1.den * v1r.den = (v2.num * v1r.den) * v1.den := by
          rw [Int.mul_assoc, Int.mul_comm v1.den v1r.den, ← Int.mul_assoc]
        rw [h1, hmul3]
        have h2 : ((v1.num - (sumFeeFrac (c :: rest)).fee * v1.den) * v2.den) * v1r.den =
                  (v1.num * v1r.den - (sumFeeFrac (c :: rest)).fee * v1.den * v1r.den) * v2.den := by
          rw [Int.mul_assoc _ v2.den v1r.den, Int.mul_comm v2.den v1r.den, ← Int.mul_assoc, Int.sub_mul]
        rw [h2, hShift, htotF]
        have h3 : (v1r.num + c.fee * v1r.den) * v1.den - (c.fee + (sumFeeFrac rest).fee) * v1.den * v1r.den =
                  (v1r.num - (sumFeeFrac rest).fee * v1r.den) * v1.den := by
          rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.sub_mul]
          have e1 : c.fee * v1r.den * v1.den = c.fee * v1.den * v1r.den := by
            rw [Int.mul_assoc, Int.mul_comm v1r.den v1.den, ← Int.mul_assoc]
          have e2 : (sumFeeFrac rest).fee * v1.den * v1r.den = (sumFeeFrac rest).fee * v1r.den * v1.den := by
            rw [Int.mul_assoc, Int.mul_comm v1.den v1r.den, ← Int.mul_assoc]
          omega
        rw [h3, Int.mul_assoc, Int.mul_comm v2.den v1.den, ← Int.mul_assoc]
      have hleA := int_mul_le_of_pos v1r.hden (by omega : (v2.num * v1.den) * v1r.den ≤ ((v1.num - (sumFeeFrac (c :: rest)).fee * v1.den) * v2.den) * v1r.den)
      have hleB := int_mul_le_of_pos v1r.hden (by omega : ((v1.num - (sumFeeFrac (c :: rest)).fee * v1.den) * v2.den) * v1r.den ≤ (v2.num * v1.den) * v1r.den)
      omega

theorem evalDiagram_le_of_revNeg_le (xs ys : List FeeFrac)
    (hx : AllPos xs) (hy : AllPos ys) (hsum : sumFeeFrac xs = sumFeeFrac ys)
    (hrev : ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (revNeg xs) (allPos_revNeg hx) p d hd)
              (evalDiagram (revNeg ys) (allPos_revNeg hy) p d hd)) :
    ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram xs hx p d hd) (evalDiagram ys hy p d hd) := by
  intro p d hd hp
  by_cases hpS : p ≤ (sumFeeFrac xs).size * d
  · have hpSy : p ≤ (sumFeeFrac ys).size * d := by rw [← hsum]; exact hpS
    have hq : 0 ≤ (sumFeeFrac xs).size * d - p := by omega
    have hle := hrev ((sumFeeFrac xs).size * d - p) d hd hq
    have hxR := evalDiagram_revNeg xs hx p d hd hp hpS
    have hyR := evalDiagram_revNeg ys hy p d hd hp hpSy
    rw [← hsum] at hyR
    let x1 := evalDiagram xs hx p d hd
    let y1 := evalDiagram ys hy p d hd
    let x2 := evalDiagram (revNeg xs) (allPos_revNeg hx) ((sumFeeFrac xs).size * d - p) d hd
    let y2 := evalDiagram (revNeg ys) (allPos_revNeg hy) ((sumFeeFrac xs).size * d - p) d hd
    change x1.num * y1.den ≤ y1.num * x1.den
    unfold QVal.le at hle
    change x2.num * y2.den ≤ y2.num * x2.den at hle
    change x2.num * x1.den = (x1.num - (sumFeeFrac xs).fee * x1.den) * x2.den at hxR
    change y2.num * y1.den = (y1.num - (sumFeeFrac xs).fee * y1.den) * y2.den at hyR
    have hmul : x2.num * y2.den * x1.den * y1.den ≤ y2.num * x2.den * x1.den * y1.den :=
      Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right hle (Int.le_of_lt x1.hden)) (Int.le_of_lt y1.hden)
    have eL : x2.num * y2.den * x1.den * y1.den = (x1.num - (sumFeeFrac xs).fee * x1.den) * y1.den * (x2.den * y2.den) := by
      have c1 : x2.num * y2.den * x1.den = (x2.num * x1.den) * y2.den := by
        rw [Int.mul_assoc, Int.mul_comm y2.den x1.den, ← Int.mul_assoc]
      rw [c1, hxR]
      rw [Int.mul_assoc _ x2.den y2.den, Int.mul_assoc _ (x2.den * y2.den) y1.den, Int.mul_comm (x2.den * y2.den) y1.den, ← Int.mul_assoc]
    have eR : y2.num * x2.den * x1.den * y1.den = (y1.num - (sumFeeFrac xs).fee * y1.den) * x1.den * (x2.den * y2.den) := by
      have c1 : y2.num * x2.den * x1.den * y1.den = (y2.num * y1.den) * (x2.den * x1.den) := by
        rw [Int.mul_assoc (y2.num * x2.den) x1.den y1.den, Int.mul_comm x1.den y1.den, ← Int.mul_assoc (y2.num * x2.den) y1.den x1.den]
        rw [Int.mul_assoc y2.num x2.den y1.den, Int.mul_comm x2.den y1.den, ← Int.mul_assoc y2.num y1.den x2.den, Int.mul_assoc (y2.num * y1.den) x2.den x1.den]
      rw [c1, hyR]
      rw [Int.mul_assoc _ y2.den (x2.den * x1.den), Int.mul_comm x2.den x1.den, ← Int.mul_assoc y2.den x1.den x2.den, Int.mul_comm y2.den x1.den]
      rw [Int.mul_assoc x1.den y2.den x2.den, Int.mul_comm y2.den x2.den, ← Int.mul_assoc]
    have hposD : 0 < x2.den * y2.den := Int.mul_pos x2.hden y2.hden
    have hcancel := int_mul_le_of_pos hposD (by omega : (x1.num - (sumFeeFrac xs).fee * x1.den) * y1.den * (x2.den * y2.den) ≤
      (y1.num - (sumFeeFrac xs).fee * y1.den) * x1.den * (x2.den * y2.den))
    rw [Int.sub_mul, Int.sub_mul] at hcancel
    have eF : (sumFeeFrac xs).fee * x1.den * y1.den = (sumFeeFrac xs).fee * y1.den * x1.den := by
      rw [Int.mul_assoc, Int.mul_comm x1.den y1.den, ← Int.mul_assoc]
    omega
  · have hgeX : (FeeFrac.empty.size + (sumFeeFrac xs).size) * d ≤ p := by simp [FeeFrac.empty]; omega
    have hgeY : (FeeFrac.empty.size + (sumFeeFrac ys).size) * d ≤ p := by rw [← hsum]; exact hgeX
    have ex := evalDiagramFrom_after_end xs hx FeeFrac.empty p d hd hgeX
    have ey := evalDiagramFrom_after_end ys hy FeeFrac.empty p d hd hgeY
    unfold evalDiagram
    apply QVal.le_of_eqv_left ex
    apply QVal.le_of_eqv_right ey
    rw [hsum]; unfold QVal.le; omega

theorem postLinearizePass_fwd_never_worsens (g : GraphOps) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) :
    AllPos ((postLinearizePass g false lin).map g.feeRate) ∧
    (compareChunks (chunkLinearization g (postLinearizePass g false lin)) (chunkLinearization g lin)).isGe = true := by
  have hcore := postLinearizePass_core g.feeRate g.ancestors lin hpos
  rcases hcore with ⟨hinv, hm, hsum, hch, hle⟩
  simp only [postLinearizePass, postLinearizePassGroups, Bool.false_eq_true, ite_false]
  let groups := (lin.foldl (fun acc idx =>
    bubbleGroupRev { txs := [idx], mask := 1 <<< idx, deps := g.ancestors idx, fr := g.feeRate idx } [] acc
  ) []).reverse
  have hposOut : AllPos (((groups.map Group.txs).flatten).map g.feeRate) := by
    intro f hf
    simp only [List.mem_map, List.mem_flatten] at hf
    rcases hf with ⟨tx, ⟨ts, ⟨gr, hgr, rfl⟩, htx⟩, rfl⟩
    exact (hinv gr hgr).2.1 (g.feeRate tx) (List.mem_map.mpr ⟨tx, htx, rfl⟩)
  refine ⟨hposOut, ?_⟩
  have hposGr : AllPos (groups.map Group.fr) := by
    intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨gr, hgr, rfl⟩
    have := hinv gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
  have hchIn := chunkLinearization_allPos g lin hpos
  have hchOut := chunkLinearization_allPos g ((groups.map Group.txs).flatten) hposOut
  rw [compareChunks_isGe_iff _ _ hchOut hchIn]
  intro p d hd hp
  have h1 := evalDiagram_chunkList_le_of_concave (lin.map g.feeRate) (groups.map Group.fr) hpos hposGr hm hsum.symm hle p d hd hp
  have hEq : QVal.eqv
      (evalDiagram (groups.map Group.fr) hposGr p d hd)
      (evalDiagram (chunkLinearization g ((groups.map Group.txs).flatten)) hchOut p d hd) :=
    evalDiagram_congr hch.symm hposGr hchOut p d hd
  exact QVal.le_of_eqv_right (QVal.eqv_symm hEq) h1

theorem postLinearizePass_bwd_never_worsens (g : GraphOps) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) :
    AllPos ((postLinearizePass g true lin).map g.feeRate) ∧
    (compareChunks (chunkLinearization g (postLinearizePass g true lin)) (chunkLinearization g lin)).isGe = true := by
  let feeNeg : Nat → FeeFrac := fun idx => (g.feeRate idx).negFee
  have hmapRevNeg : ∀ xs : List Nat, xs.reverse.map feeNeg = revNeg (xs.map g.feeRate) := by
    intro xs
    simp [revNeg, feeNeg, List.map_reverse, List.map_map]
  have hposRev : AllPos (lin.reverse.map feeNeg) := by
    rw [hmapRevNeg]; exact allPos_revNeg hpos
  have hcore := postLinearizePass_core feeNeg g.descendants lin.reverse hposRev
  rcases hcore with ⟨hinv, hm, hsum, hch, hle⟩
  simp only [postLinearizePass, postLinearizePassGroups, ite_true]
  let groups := (lin.reverse.foldl (fun acc idx =>
    bubbleGroupRev { txs := [idx], mask := 1 <<< idx, deps := g.descendants idx, fr := feeNeg idx } [] acc
  ) []).reverse
  let outLin := ((groups.map Group.txs).flatten).reverse
  have hposFlat : AllPos (((groups.map Group.txs).flatten).map feeNeg) := by
    intro f hf
    simp only [List.mem_map, List.mem_flatten] at hf
    rcases hf with ⟨tx, ⟨ts, ⟨gr, hgr, rfl⟩, htx⟩, rfl⟩
    exact (hinv gr hgr).2.1 (feeNeg tx) (List.mem_map.mpr ⟨tx, htx, rfl⟩)
  have hposOut : AllPos (outLin.map g.feeRate) := by
    intro f hf
    simp only [outLin, List.mem_map, List.mem_reverse] at hf
    rcases hf with ⟨tx, htx, rfl⟩
    have := hposFlat (feeNeg tx) (List.mem_map.mpr ⟨tx, htx, rfl⟩)
    exact this
  refine ⟨hposOut, ?_⟩
  have hposGr : AllPos (groups.map Group.fr) := by
    intro f hf; simp only [List.mem_map] at hf; rcases hf with ⟨gr, hgr, rfl⟩
    have := hinv gr hgr; rw [this.2.2.1]; exact allPos_sum_pos _ this.2.1 (by simp [this.1])
  have hOutRevNeg : ((groups.map Group.txs).flatten).map feeNeg = revNeg (outLin.map g.feeRate) := by
    have h1 := hmapRevNeg outLin
    simp only [outLin, List.reverse_reverse] at h1
    exact h1
  have hsumOutIn : sumFeeFrac (outLin.map g.feeRate) = sumFeeFrac (lin.map g.feeRate) := by
    have h1 : sumFeeFrac (revNeg (outLin.map g.feeRate)) = sumFeeFrac (revNeg (lin.map g.feeRate)) := by
      rw [← hOutRevNeg, ← hmapRevNeg lin, ← hsum, ← hch, chunkList_sum]
    rw [sumFeeFrac_revNeg, sumFeeFrac_revNeg] at h1
    cases hA : sumFeeFrac (outLin.map g.feeRate)
    cases hB : sumFeeFrac (lin.map g.feeRate)
    rw [hA, hB] at h1
    simp only [FeeFrac.negFee, FeeFrac.mk.injEq] at h1
    congr 1 <;> omega
  let csBwd := revNeg (groups.map Group.fr)
  have hposCsBwd : AllPos csBwd := allPos_revNeg hposGr
  have hmCsBwd : MonotoneChunks csBwd := monotone_revNeg hm
  have hsumCsBwd : sumFeeFrac csBwd = sumFeeFrac (lin.map g.feeRate) := by
    rw [sumFeeFrac_revNeg, hsum, hmapRevNeg lin, sumFeeFrac_revNeg]
    cases sumFeeFrac (lin.map g.feeRate); simp [FeeFrac.negFee]
  have hLinLeCsBwd : ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram (lin.map g.feeRate) hpos p d hd) (evalDiagram csBwd hposCsBwd p d hd) := by
    apply evalDiagram_le_of_revNeg_le (lin.map g.feeRate) csBwd hpos hposCsBwd hsumCsBwd.symm
    intro p d hd hp
    have h1 : QVal.eqv (evalDiagram (revNeg (lin.map g.feeRate)) (allPos_revNeg hpos) p d hd)
                       (evalDiagram (lin.reverse.map feeNeg) hposRev p d hd) := by
      unfold evalDiagram; simp only [hmapRevNeg lin]; unfold QVal.eqv; rfl
    have h2 : QVal.eqv (evalDiagram (groups.map Group.fr) hposGr p d hd)
                       (evalDiagram (revNeg csBwd) (allPos_revNeg hposCsBwd) p d hd) := by
      unfold evalDiagram; simp only [csBwd, revNeg_revNeg]; unfold QVal.eqv; rfl
    exact QVal.le_of_eqv_left h1 (QVal.le_of_eqv_right (QVal.eqv_symm h2) (hle p d hd hp))
  have hChInLeCsBwd := evalDiagram_chunkList_le_of_concave (lin.map g.feeRate) csBwd hpos hposCsBwd hmCsBwd hsumCsBwd.symm hLinLeCsBwd
  have hCsBwdLeChOut : ∀ p d (hd : 0 < d), 0 ≤ p →
      QVal.le (evalDiagram csBwd hposCsBwd p d hd)
              (evalDiagram (chunkLinearization g outLin) (chunkLinearization_allPos g outLin hposOut) p d hd) := by
    have hsumChOut : sumFeeFrac csBwd = sumFeeFrac (chunkLinearization g outLin) := by
      rw [hsumCsBwd, chunkLinearization_sum, hsumOutIn]
    apply evalDiagram_le_of_revNeg_le csBwd (chunkLinearization g outLin) hposCsBwd (chunkLinearization_allPos g outLin hposOut) hsumChOut
    intro p d hd hp
    have hRawLeChOut := evalDiagram_chunkList_ge_raw (outLin.map g.feeRate) hposOut
    have hRevRawLeRevCh : ∀ q e (he : 0 < e), 0 ≤ q →
        QVal.le (evalDiagram (revNeg (outLin.map g.feeRate)) (allPos_revNeg hposOut) q e he)
                (evalDiagram (revNeg (chunkLinearization g outLin)) (allPos_revNeg (chunkLinearization_allPos g outLin hposOut)) q e he) := by
      apply evalDiagram_le_of_revNeg_le (revNeg (outLin.map g.feeRate)) (revNeg (chunkLinearization g outLin))
        (allPos_revNeg hposOut) (allPos_revNeg (chunkLinearization_allPos g outLin hposOut))
        (by rw [sumFeeFrac_revNeg, sumFeeFrac_revNeg, chunkLinearization_sum])
      intro q e he hq
      exact QVal.le_of_eqv_left (evalDiagram_congr (revNeg_revNeg _) _ hposOut q e he)
        (QVal.le_of_eqv_right (evalDiagram_congr (revNeg_revNeg _) _ (chunkLinearization_allPos g outLin hposOut) q e he) (hRawLeChOut q e he hq))
    have hhmRevCh : MonotoneChunks (revNeg (chunkLinearization g outLin)) :=
      monotone_revNeg (chunkLinearization_monotone g outLin)
    have hChRevLe := evalDiagram_chunkList_le_of_concave
      (revNeg (outLin.map g.feeRate))
      (revNeg (chunkLinearization g outLin))
      (allPos_revNeg hposOut)
      (allPos_revNeg (chunkLinearization_allPos g outLin hposOut))
      hhmRevCh
      (by rw [sumFeeFrac_revNeg, sumFeeFrac_revNeg, chunkLinearization_sum])
      hRevRawLeRevCh
      p d hd hp
    have hEqGr : QVal.eqv
        (evalDiagram (revNeg csBwd) (allPos_revNeg hposCsBwd) p d hd)
        (evalDiagram (chunkList (revNeg (outLin.map g.feeRate))) (chunkList_allPos _ (allPos_revNeg hposOut)) p d hd) := by
      unfold evalDiagram
      have hch' : chunkList (revNeg (outLin.map g.feeRate)) = groups.map Group.fr := by
        rw [← hOutRevNeg]; exact hch
      simp only [csBwd, revNeg_revNeg, hch']
      unfold QVal.eqv; rfl
    exact QVal.le_of_eqv_left hEqGr hChRevLe
  rw [compareChunks_isGe_iff _ _ (chunkLinearization_allPos g outLin hposOut) (chunkLinearization_allPos g lin hpos)]
  intro p d hd hp
  exact QVal.le_trans (hChInLeCsBwd p d hd hp) (hCsBwdLeChOut p d hd hp)

theorem postLinearize_never_worsens (g : GraphOps) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) :
    (compareChunks (chunkLinearization g (postLinearize g lin)) (chunkLinearization g lin)).isGe = true := by
  unfold postLinearize
  have ⟨hpos1, hge1⟩ := postLinearizePass_bwd_never_worsens g lin hpos
  have ⟨hpos2, hge2⟩ := postLinearizePass_fwd_never_worsens g (postLinearizePass g true lin) hpos1
  exact compareChunks_trans_ge _ _ _
    (chunkLinearization_allPos g _ hpos2)
    (chunkLinearization_allPos g _ hpos1)
    (chunkLinearization_allPos g _ hpos)
    hge2 hge1

end Common.ChunkLinearize
