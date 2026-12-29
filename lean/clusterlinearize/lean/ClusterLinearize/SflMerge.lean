import ClusterLinearize.SflActivate

open Common

namespace ClusterLinearize

def SpanningForestState.reachMask (st : SpanningForestState) (d : Bool) (s : Nat) : Nat :=
  if d then st.reachableDown.getD s 0 else st.reachableUp.getD s 0

def mergeOk (d : Bool) (cur cand : FeeFrac) : Bool :=
  if d then feeRateLe cur cand else feeRateLe cand cur

def candBetter (d : Bool) (best other : FeeFrac) : Bool :=
  if d then feeRateLe other best else feeRateLe best other

def SpanningForestState.reachChunk (st : SpanningForestState) (d : Bool) (s m : Nat) : Prop :=
  st.isChunk m ∧ ∃ y, maskHas (st.reachMask d s) y = true ∧ st.slot y = m

theorem smw_len_aux (m idx : Nat) : (maskToListAux m idx).length = maskCount m := by
  induction m using Nat.strongRecOn generalizing idx with
  | ind m ih =>
    unfold maskToListAux maskCount
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, dite_false]
      have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have := ih (m / 2) hlt (idx + 1)
      by_cases h2 : m % 2 = 1
      · rw [ite_eq_left h2, List.length_cons, this, h2]; omega
      · rw [ite_eq_right h2, this]; omega

theorem smw_count_len (m : Nat) : maskCount m = (maskToList m).length := (smw_len_aux m 0).symm

def smwCnt (st : SpanningForestState) (botTx a : Nat) : Nat :=
  maskCount (st.txChildren.getD a 0 &&& botTx)

def smwStep (st : SpanningForestState) (botTx : Nat) (s : Nat × Nat × Nat × Nat × Bool) (x : Nat × Nat) :
    Nat × Nat × Nat × Nat × Bool :=
  if (!s.2.2.2.2) = true then
    if s.1 < x.2 then (s.1, s.2.1 + 1, x.1, (maskToList (st.txChildren.getD x.1 0 &&& botTx)).getD s.1 0, true)
    else (s.1 - x.2, s.2.1 + 1, s.2.2.1, s.2.2.2.1, s.2.2.2.2)
  else s

def smwQ (st : SpanningForestState) (topTx botTx : Nat) : Nat × Array (Nat × Nat) :=
  (maskToList topTx).foldl (fun p a => (p.1 + smwCnt st botTx a, p.2.push (a, smwCnt st botTx a))) (0, #[])

def smwMC (st : SpanningForestState) (t b : Nat) : SpanningForestState × Nat :=
  let Q := smwQ st (st.info t).transactions (st.info b).transactions
  let r := randRange st.rngState Q.1
  let F := Q.2.toList.foldl (smwStep st (st.info b).transactions) (r.1, 0, 0, 0, false)
  let k := st.cost + (2 * (maskToList (st.info t).transactions).length + 3 * F.2.1 + 5)
  let st1 := { st with rngState := r.2, cost := k }
  if F.2.2.2.2 = true then st1.activate F.2.2.1 F.2.2.2.1 else (st1, b)

theorem smw_mc_eq (st : SpanningForestState) (t b : Nat) : st.mergeChunks t b = smwMC st t b := by
  simp only [SpanningForestState.mergeChunks, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure, Array.forIn_pure_yield_eq_foldl, ← Array.foldl_toList]
  rfl

theorem smw_Q_gen (f : Nat → Nat) (L : List Nat) (n : Nat) (arr : Array (Nat × Nat)) :
    (L.foldl (fun p a => (p.1 + f a, p.2.push (a, f a))) (n, arr)).1 = n + (L.map f).sum ∧
    (L.foldl (fun p a => (p.1 + f a, p.2.push (a, f a))) (n, arr)).2.toList =
      arr.toList ++ L.map (fun a => (a, f a)) := by
  induction L generalizing n arr with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (n + f x) (arr.push (x, f x))
    refine ⟨?_, ?_⟩
    · rw [h1, List.map_cons, List.sum_cons]; omega
    · rw [h2]; simp

theorem smw_Q (st : SpanningForestState) (T B : Nat) :
    (smwQ st T B).1 = ((maskToList T).map (smwCnt st B)).sum ∧
    (smwQ st T B).2.toList = (maskToList T).map (fun a => (a, smwCnt st B a)) := by
  have h := smw_Q_gen (smwCnt st B) (maskToList T) 0 #[]
  unfold smwQ
  rw [h.1, h.2]
  simp

theorem smw_found_fix (st : SpanningForestState) (B : Nat) (L : List (Nat × Nat))
    (s : Nat × Nat × Nat × Nat × Bool) (hs : s.2.2.2.2 = true) : L.foldl (smwStep st B) s = s := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    have : smwStep st B s x = s := by
      unfold smwStep; rw [hs]; rfl
    rw [this, ih]

theorem smw_loop (st : SpanningForestState) (B : Nat) (L : List (Nat × Nat))
    (s : Nat × Nat × Nat × Nat × Bool) (hs : s.2.2.2.2 = false) (hp : s.1 < (L.map Prod.snd).sum) :
    (L.foldl (smwStep st B) s).2.2.2.2 = true ∧ ∃ x ∈ L, ∃ p, p < x.2 ∧
      (L.foldl (smwStep st B) s).2.2.1 = x.1 ∧
      (L.foldl (smwStep st B) s).2.2.2.1 = (maskToList (st.txChildren.getD x.1 0 &&& B)).getD p 0 := by
  induction L generalizing s with
  | nil => simp at hp
  | cons x xs ih =>
    rw [List.foldl_cons]
    rw [List.map_cons, List.sum_cons] at hp
    obtain ⟨a1, a2, a3, a4, a5⟩ := s
    dsimp only at hs hp
    subst hs
    by_cases hlt : a1 < x.2
    · have hstep : smwStep st B (a1, a2, a3, a4, false) x =
          (a1, a2 + 1, x.1, (maskToList (st.txChildren.getD x.1 0 &&& B)).getD a1 0, true) := by
        unfold smwStep; dsimp only; rw [ite_eq_left (show (!false) = true from rfl), ite_eq_left hlt]
      rw [hstep, smw_found_fix st B xs _ rfl]
      exact ⟨rfl, x, List.mem_cons_self .., a1, hlt, rfl, rfl⟩
    · have hstep : smwStep st B (a1, a2, a3, a4, false) x = (a1 - x.2, a2 + 1, a3, a4, false) := by
        unfold smwStep; dsimp only; rw [ite_eq_left (show (!false) = true from rfl), ite_eq_right hlt]
      rw [hstep]
      obtain ⟨h1, y, hy, p, hp', h3, h4⟩ := ih (a1 - x.2, a2 + 1, a3, a4, false) rfl (by dsimp only; omega)
      exact ⟨h1, y, List.mem_cons_of_mem x hy, p, hp', h3, h4⟩

theorem smw_rrl_le (maxval bits : Nat) : ∀ (fuel : Nat) (r : RngState),
    (randRangeLoop r maxval bits fuel).1 ≤ maxval := by
  intro fuel
  induction fuel with
  | zero => intro r; simp [randRangeLoop]
  | succ k ih =>
    intro r
    simp only [randRangeLoop]
    by_cases h : (randBits r bits).1.toNat ≤ maxval
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]; exact ih _

theorem smw_randRange_lt (r : RngState) (n : Nat) (hn : 0 < n) : (randRange r n).1 < n := by
  unfold randRange
  by_cases h : n ≤ 1
  · rw [ite_eq_left h]; exact hn
  · rw [ite_eq_right h]
    dsimp only
    have := smw_rrl_le (n - 1) (natBitWidth (n - 1)) 1024 r
    omega

theorem smw_inv_rc {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) (r : RngState) (k : Nat) :
    Inv g { st with rngState := r, cost := k } := by
  cases hI
  constructor <;> assumption

theorem smw_key (st : SpanningForestState) (t b : Nat)
    (hpos : 0 < ((maskToList (st.info t).transactions).map (smwCnt st (st.info b).transactions)).sum) :
    ∃ R K u v, smwMC st t b = ({ st with rngState := R, cost := K }).activate u v ∧
      maskHas (st.info t).transactions u = true ∧
      maskHas (st.txChildren.getD u 0 &&& (st.info b).transactions) v = true := by
  unfold smwMC
  dsimp only
  obtain ⟨hQ1, hQ2⟩ := smw_Q st (st.info t).transactions (st.info b).transactions
  rw [hQ2, hQ1]
  have hr := smw_randRange_lt st.rngState _ hpos
  generalize randRange st.rngState ((maskToList (st.info t).transactions).map (smwCnt st (st.info b).transactions)).sum = r at hr ⊢
  have hsum : ((maskToList (st.info t).transactions).map (smwCnt st (st.info b).transactions)).sum =
      (((maskToList (st.info t).transactions).map (fun a => (a, smwCnt st (st.info b).transactions a))).map
        Prod.snd).sum := by
    rw [List.map_map]; rfl
  rw [hsum] at hr
  obtain ⟨hf, x, hx, p, hp, hpar, hchl⟩ := smw_loop st (st.info b).transactions _ (r.1, 0, 0, 0, false) rfl hr
  generalize List.foldl (smwStep st (st.info b).transactions) (r.1, 0, 0, 0, false)
    ((maskToList (st.info t).transactions).map (fun a => (a, smwCnt st (st.info b).transactions a))) = F at hf hpar hchl ⊢
  rw [List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨r.2, _, F.2.2.1, F.2.2.2.1, by rw [hf]; rfl, ?_, ?_⟩
  · rw [hpar]; exact (mem_maskToList_iff _ _).mp ha
  · rw [hpar, hchl]
    apply (mem_maskToList_iff _ _).mp
    have hp' : p < (maskToList (st.txChildren.getD a 0 &&& (st.info b).transactions)).length := by
      rw [← smw_count_len]; exact hp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp']
    exact List.getElem_mem hp'

def smwPStep (st : SpanningForestState) (d : Bool) (b : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat)
    (todo' : Nat) : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat :=
  let ri := st.setInfo.getD (st.txChunkIdx.getD (maskFirst b.2.2.2.1) 0) SetInfo.empty
  let cmp := if d = true then feeRateCompare b.1 ri.feerate else feeRateCompare ri.feerate b.1
  if (cmp != Ordering.gt) = true then
    if (cmp == Ordering.lt || decide ((nextRand64 b.2.2.2.2.1).1 ≥ b.2.2.1)) = true then
      (ri.feerate, some (st.txChunkIdx.getD (maskFirst b.2.2.2.1) 0), (nextRand64 b.2.2.2.2.1).1, todo',
        (nextRand64 b.2.2.2.2.1).2, b.2.2.2.2.2 + 1)
    else (b.1, b.2.1, b.2.2.1, todo', (nextRand64 b.2.2.2.2.1).2, b.2.2.2.2.2 + 1)
  else (b.1, b.2.1, b.2.2.1, todo', b.2.2.2.2.1, b.2.2.2.2.2 + 1)

def smwPick (st : SpanningForestState) (d : Bool) (b : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat)
    (_ : Nat) : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat :=
  if (b.2.2.2.1 != 0) = true then
    if (maskSub b.2.2.2.1 (st.setInfo.getD (st.txChunkIdx.getD (maskFirst b.2.2.2.1) 0) SetInfo.empty).transactions
        == b.2.2.2.1) = true then smwPStep st d b 0
    else smwPStep st d b (maskSub b.2.2.2.1
      (st.setInfo.getD (st.txChunkIdx.getD (maskFirst b.2.2.2.1) 0) SetInfo.empty).transactions)
  else b

theorem smw_pmc_eq (st : SpanningForestState) (d : Bool) (s : Nat) : st.pickMergeCandidate d s =
    (let F := (List.range' 0 [:st.numTx + 1].size).foldl (smwPick st d)
        ((st.setInfo.getD s SetInfo.empty).feerate, none, 0,
          if d = true then st.reachableDown.getD s 0 else st.reachableUp.getD s 0, st.rngState, 0)
     ({ st with rngState := F.2.2.2.2.1, cost := st.cost + 8 * F.2.2.2.2.2 }, F.2.1)) := by
  simp only [SpanningForestState.pickMergeCandidate, ite_pure_yield, List.forIn_pure_yield_eq_foldl, Id.run,
    bind_pure_comp, map_pure, Std.Legacy.Range.forIn_eq_forIn_range']
  rfl

theorem smw_mok_refl (d : Bool) (a : FeeFrac) : mergeOk d a a = true := by
  cases d <;> simp [mergeOk, feeRateLe_refl]

theorem smw_mok_total (d : Bool) (a b : FeeFrac) (h : mergeOk d a b = false) : mergeOk d b a = true := by
  cases d <;> simp [mergeOk, feeRateLe] at h ⊢ <;> omega

theorem smw_mok_trans (d : Bool) (a b c : FeeFrac) (ha : 0 < a.size) (hb : 0 < b.size) (hc : 0 < c.size)
    (h1 : mergeOk d a b = true) (h2 : mergeOk d b c = true) : mergeOk d a c = true := by
  cases d
  · simp only [mergeOk, Bool.false_eq_true, ite_false] at h1 h2 ⊢
    exact feeRateLe_trans c b a hc hb ha h2 h1
  · simp only [mergeOk, ite_true] at h1 h2 ⊢
    exact feeRateLe_trans a b c ha hb hc h1 h2

theorem smw_fc_ne_gt (x y : FeeFrac) : (feeRateCompare x y != Ordering.gt) = feeRateLe x y := by
  unfold feeRateCompare feeRateLe
  rcases Int.lt_trichotomy (x.fee * y.size) (y.fee * x.size) with hl | he | hg
  · have : x.fee * y.size ≤ y.fee * x.size := by omega
    simp [compare, compareOfLessAndEq, hl, this]
  · have : x.fee * y.size ≤ y.fee * x.size := by omega
    have hn : ¬ (x.fee * y.size < y.fee * x.size) := by omega
    simp [compare, compareOfLessAndEq, he]
  · have hn : ¬ (x.fee * y.size < y.fee * x.size) := by omega
    have hn2 : ¬ (x.fee * y.size = y.fee * x.size) := by omega
    have hn3 : ¬ (x.fee * y.size ≤ y.fee * x.size) := by omega
    simp [compare, compareOfLessAndEq, hn, hn2, hn3]

theorem smw_fc_eq (x y : FeeFrac) (h1 : feeRateCompare x y ≠ Ordering.gt) (h2 : feeRateCompare x y ≠ Ordering.lt) :
    feeRateLe y x = true := by
  unfold feeRateCompare at h1 h2
  unfold feeRateLe
  rcases Int.lt_trichotomy (x.fee * y.size) (y.fee * x.size) with hl | he | hg
  · simp [compare, compareOfLessAndEq, hl] at h2
  · simp only [decide_eq_true_eq]; omega
  · have hn : ¬ (x.fee * y.size < y.fee * x.size) := by omega
    have hn2 : ¬ (x.fee * y.size = y.fee * x.size) := by omega
    simp [compare, compareOfLessAndEq, hn, hn2] at h1

theorem smw_cmp_ok (d : Bool) (a c : FeeFrac) :
    ((if d = true then feeRateCompare a c else feeRateCompare c a) != Ordering.gt) = mergeOk d a c := by
  cases d
  · simp only [Bool.false_eq_true, ite_false, mergeOk]; exact smw_fc_ne_gt c a
  · simp only [ite_true, mergeOk]; exact smw_fc_ne_gt a c

theorem smw_cmp_eq (d : Bool) (a c : FeeFrac)
    (h1 : (if d = true then feeRateCompare a c else feeRateCompare c a) ≠ Ordering.gt)
    (h2 : (if d = true then feeRateCompare a c else feeRateCompare c a) ≠ Ordering.lt) :
    mergeOk d c a = true := by
  cases d
  · simp only [Bool.false_eq_true, ite_false, mergeOk] at h1 h2 ⊢; exact smw_fc_eq c a h1 h2
  · simp only [ite_true, mergeOk] at h1 h2 ⊢; exact smw_fc_eq a c h1 h2

theorem smw_nodup_len_le : ∀ (l1 l2 : List Nat), l1.Nodup → (∀ y ∈ l1, y ∈ l2) → l1.length ≤ l2.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, l2, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ l2 := hsub a (List.mem_cons_self ..)
    have ht : ∀ y ∈ t, y ∈ l2.erase a := by
      intro y hy
      have hne : y ≠ a := fun h => hnd.1 (h ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem a hy))
    have := smw_nodup_len_le t (l2.erase a) hnd.2 ht
    rw [List.length_erase_of_mem ha] at this
    have hpos := List.length_pos_of_mem ha
    rw [List.length_cons]; omega

theorem smw_mask_len_le {a b : Nat} (h : ∀ y, maskHas a y = true → maskHas b y = true) :
    (maskToList a).length ≤ (maskToList b).length :=
  smw_nodup_len_le _ _ (maskToList_nodup a) (fun y hy => (mem_maskToList_iff _ _).mpr (h y ((mem_maskToList_iff _ _).mp hy)))

theorem smw_mask_len_lt {a b x : Nat} (h : ∀ y, maskHas a y = true → maskHas b y = true)
    (hbx : maskHas b x = true) (hax : maskHas a x = false) :
    (maskToList a).length < (maskToList b).length := by
  have hb : x ∈ maskToList b := (mem_maskToList_iff _ _).mpr hbx
  have := smw_nodup_len_le _ ((maskToList b).erase x) (maskToList_nodup a) (by
    intro y hy
    rw [mem_maskToList_iff] at hy
    have hne : y ≠ x := fun h' => by rw [h', hax] at hy; contradiction
    exact (List.mem_erase_of_ne hne).mpr ((mem_maskToList_iff _ _).mpr (h y hy)))
  rw [List.length_erase_of_mem hb] at this
  have hpos := List.length_pos_of_mem hb
  omega

theorem smw_sum_pos (g : DepGraph) : ∀ (l : List Nat), l ≠ [] → (∀ x ∈ l, 0 < (g.feeRate x).size) →
    0 < (sumFeeFrac (l.map g.feeRate)).size
  | [], h, _ => absurd rfl h
  | [a], _, hp => by
    simp only [List.map_cons, List.map_nil, sumFeeFrac, FeeFrac.add, FeeFrac.empty]
    have := hp a (List.mem_cons_self ..); omega
  | a :: b :: t, _, hp => by
    have h1 := smw_sum_pos g (b :: t) (by simp) (fun x hx => hp x (List.mem_cons_of_mem a hx))
    have h2 := hp a (List.mem_cons_self ..)
    rw [List.map_cons, sumFeeFrac]
    show 0 < (g.feeRate a).size + (sumFeeFrac ((b :: t).map g.feeRate)).size
    omega

theorem smw_fee_pos {g : DepGraph} (hg : GraphWF g) {m x : Nat} (hx : maskHas m x = true)
    (hsub : ∀ y, maskHas m y = true → inV g y) : 0 < (maskFee g m).size := by
  unfold maskFee
  apply smw_sum_pos
  · intro h
    have : x ∈ maskToList m := (mem_maskToList_iff _ _).mpr hx
    rw [h] at this; simp at this
  · intro y hy
    exact hg.valid.posSize y (hsub y ((mem_maskToList_iff _ _).mp hy))

theorem smw_slot_pos {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {x : Nat} (hx : inV g x) : 0 < (st.info (st.slot x)).feerate.size := by
  obtain ⟨_, _, hmem, hfee⟩ := hI.chunk x hx
  rw [hfee]
  exact smw_fee_pos hg ((hmem x).mpr ⟨hx, Conn.refl x⟩) (fun y hy => ((hmem y).mp hy).1)

theorem smw_mem_slot_iff {g : DepGraph} {st : SpanningForestState} (hI : Inv g st) {x y : Nat}
    (hx : inV g x) (hy : inV g y) : maskHas (st.info (st.slot x)).transactions y = true ↔ st.slot y = st.slot x := by
  constructor
  · intro h
    exact (hI.slotConn x y hx hy ((hI.mem_chunk hx y).mp h).2).symm
  · intro h
    have := (hI.mem_chunk hy y).mpr ⟨hy, Conn.refl y⟩
    rwa [h] at this

theorem smw_reach {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) (d : Bool) {y : Nat} (hy : maskHas (st.reachMask d s) y = true) :
    inV g y ∧ maskHas (st.info s).transactions y = false := by
  unfold SpanningForestState.reachMask at hy
  cases d
  · simp only [Bool.false_eq_true, ite_false] at hy
    obtain ⟨⟨x, _, hr⟩, hn⟩ := (hI.up s hs y).mp hy
    exact ⟨redpar_parent_inV hg hr, hn⟩
  · simp only [ite_true] at hy
    obtain ⟨⟨x, _, hr⟩, hn⟩ := (hI.down s hs y).mp hy
    exact ⟨hr.1, hn⟩

def smwPInv (st : SpanningForestState) (d : Bool) (s : Nat)
    (b : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat) : Prop :=
  ∃ Vis : Nat → Prop,
    (∀ y, maskHas b.2.2.2.1 y = true ↔ maskHas (st.reachMask d s) y = true ∧ ¬Vis (st.slot y)) ∧
    (∀ m, Vis m → ∃ y, maskHas (st.reachMask d s) y = true ∧ st.slot y = m) ∧
    (b.2.1 = none → b.1 = (st.info s).feerate ∧ b.2.2.1 = 0 ∧
      ∀ m, Vis m → mergeOk d (st.info s).feerate (st.info m).feerate = false) ∧
    (∀ m, b.2.1 = some m → Vis m ∧ b.1 = (st.info m).feerate ∧
      mergeOk d (st.info s).feerate (st.info m).feerate = true ∧
      ∀ m', Vis m' → mergeOk d (st.info s).feerate (st.info m').feerate = true →
        mergeOk d (st.info m').feerate b.1 = true)

theorem smw_step {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) (d : Bool) (b : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat)
    (a : Nat) (hinv : smwPInv st d s b) (htodo : b.2.2.2.1 ≠ 0) :
    smwPInv st d s (smwPick st d b a) ∧
      (maskToList (smwPick st d b a).2.2.2.1).length < (maskToList b.2.2.2.1).length := by
  obtain ⟨bf, bi, bt, todo, rng, steps⟩ := b
  obtain ⟨Vis, hT, hV, hN, hS⟩ := hinv
  dsimp only at hT hV hN hS htodo ⊢
  have hc0 : 0 < (st.info s).feerate.size := by
    obtain ⟨_, x, hx, hxs⟩ := hI.chunkSlot s hs
    rw [← hxs]; exact smw_slot_pos hg hI hx
  have hxT : maskHas todo (maskFirst todo) = true := maskFirst_mem todo htodo
  unfold smwPick smwPStep
  dsimp only
  rw [ite_eq_left (by simpa using htodo)]
  generalize maskFirst todo = x at hxT ⊢
  have hxR := ((hT x).mp hxT).1
  have hxV := (smw_reach hg hI hs d hxR).1
  generalize hr : st.txChunkIdx.getD x 0 = r
  have hr' : st.slot x = r := hr
  have hrx : maskHas (st.info r).transactions x = true := by
    rw [← hr']; exact (hI.mem_chunk hxV x).mpr ⟨hxV, Conn.refl x⟩
  have hntx : maskHas (maskSub todo (st.info r).transactions) x = false := by
    rw [maskHas_maskSub, hrx]; simp
  have hne : ¬ (maskSub todo (st.setInfo.getD r SetInfo.empty).transactions == todo) = true := by
    intro h
    have h' := beq_iff_eq.mp h
    have : maskHas (maskSub todo (st.info r).transactions) x = false := hntx
    rw [show st.info r = st.setInfo.getD r SetInfo.empty from rfl, h'] at this
    rw [hxT] at this; contradiction
  have hTodo' : ∀ y, maskHas (maskSub todo (st.setInfo.getD r SetInfo.empty).transactions) y = true ↔
      maskHas (st.reachMask d s) y = true ∧ ¬(Vis (st.slot y) ∨ st.slot y = r) := by
    intro y
    rw [maskHas_maskSub_iff, hT y]
    constructor
    · rintro ⟨⟨hyR, hyv⟩, hyr⟩
      refine ⟨hyR, ?_⟩
      rintro (h | h)
      · exact hyv h
      · have hyV := (smw_reach hg hI hs d hyR).1
        have := (smw_mem_slot_iff hI hxV hyV).mpr (h.trans hr'.symm)
        rw [hr'] at this
        have h2 : maskHas (st.info r).transactions y = false := hyr
        rw [this] at h2; contradiction
    · rintro ⟨hyR, hy⟩
      refine ⟨⟨hyR, fun h => hy (Or.inl h)⟩, ?_⟩
      have hyV := (smw_reach hg hI hs d hyR).1
      cases h3 : maskHas (st.info r).transactions y
      · exact h3
      · exfalso
        rw [← hr'] at h3
        exact hy (Or.inr (((smw_mem_slot_iff hI hxV hyV).mp h3).trans hr'))
  have hVis' : ∀ m, (Vis m ∨ m = r) → ∃ y, maskHas (st.reachMask d s) y = true ∧ st.slot y = m := by
    rintro m (h | rfl)
    · exact hV m h
    · exact ⟨x, hxR, hr'⟩
  have hVpos : ∀ m, (Vis m ∨ m = r) → 0 < (st.info m).feerate.size := by
    intro m hm
    obtain ⟨y, hyR, rfl⟩ := hVis' m hm
    exact smw_slot_pos hg hI (smw_reach hg hI hs d hyR).1
  have hbf : 0 < bf.size := by
    cases hbi : bi with
    | none => rw [(hN hbi).1]; exact hc0
    | some m0 => rw [(hS m0 hbi).2.1]; exact hVpos m0 (Or.inl (hS m0 hbi).1)
  have hLen : (maskToList (maskSub todo (st.setInfo.getD r SetInfo.empty).transactions)).length <
      (maskToList todo).length :=
    smw_mask_len_lt (fun y hy => ((maskHas_maskSub_iff _ _ _).mp hy).1) hxT hntx
  rw [ite_eq_right hne]
  have hok := smw_cmp_ok d bf (st.setInfo.getD r SetInfo.empty).feerate
  have heqc := smw_cmp_eq d bf (st.setInfo.getD r SetInfo.empty).feerate
  generalize (if d = true then feeRateCompare bf (st.setInfo.getD r SetInfo.empty).feerate
    else feeRateCompare (st.setInfo.getD r SetInfo.empty).feerate bf) = cmp at hok heqc ⊢
  have hrpos : 0 < (st.info r).feerate.size := hVpos r (Or.inr rfl)
  by_cases hc1 : (cmp != Ordering.gt) = true
  · rw [ite_eq_left hc1]
    rw [hok] at hc1
    by_cases hc2 : (cmp == Ordering.lt || decide ((nextRand64 rng).1 ≥ bt)) = true
    · rw [ite_eq_left hc2]
      refine ⟨⟨fun m => Vis m ∨ m = r, hTodo', hVis', by intro h; simp at h, ?_⟩, hLen⟩
      intro m hm
      cases hm
      refine ⟨Or.inr rfl, rfl, ?_, ?_⟩
      · cases hbi : bi with
        | none =>
          have := (hN hbi).1
          rw [this] at hc1; exact hc1
        | some m0 =>
          obtain ⟨hm0, hbf0, hok0, -⟩ := hS m0 hbi
          rw [hbf0] at hc1
          exact smw_mok_trans d _ _ _ hc0 (hVpos m0 (Or.inl hm0)) hrpos hok0 hc1
      · rintro m' (hm' | rfl) hokm'
        · cases hbi : bi with
          | none =>
            have := (hN hbi).2.2 m' hm'
            rw [this] at hokm'; contradiction
          | some m0 =>
            have h1 := (hS m0 hbi).2.2.2 m' hm' hokm'
            exact smw_mok_trans d _ _ _ (hVpos m' (Or.inl hm')) hbf hrpos h1 hc1
        · exact smw_mok_refl d _
    · rw [ite_eq_right hc2]
      cases hbi : bi with
      | none =>
        exfalso; apply hc2
        rw [(hN hbi).2.1]; simp
      | some m0 =>
        refine ⟨⟨fun m => Vis m ∨ m = r, hTodo', hVis', by intro h; simp at h, ?_⟩, hLen⟩
        intro m hm
        cases hm
        obtain ⟨hm0, hbf0, hok0, hall⟩ := hS m0 hbi
        refine ⟨Or.inl hm0, hbf0, hok0, ?_⟩
        rintro m' (hm' | rfl) hokm'
        · exact hall m' hm' hokm'
        · apply heqc
          · intro h; rw [h, hc1] at hok; simp at hok
          · intro h; apply hc2; rw [h]; rfl
  · rw [ite_eq_right hc1]
    have hng : mergeOk d bf (st.setInfo.getD r SetInfo.empty).feerate = false := by
      rw [← hok]; simpa using hc1
    refine ⟨⟨fun m => Vis m ∨ m = r, hTodo', hVis', ?_, ?_⟩, hLen⟩
    · intro hbi
      obtain ⟨h1, h2, h3⟩ := hN hbi
      refine ⟨h1, h2, ?_⟩
      rintro m (hm | rfl)
      · exact h3 m hm
      · rw [← h1]; exact hng
    · intro m hbi
      obtain ⟨hm0, hbf0, hok0, hall⟩ := hS m hbi
      refine ⟨Or.inl hm0, hbf0, hok0, ?_⟩
      rintro m' (hm' | rfl) hokm'
      · exact hall m' hm' hokm'
      · exact smw_mok_total d _ _ hng

theorem smw_pick_zero (st : SpanningForestState) (d : Bool)
    (b : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat) (a : Nat) (h : b.2.2.2.1 = 0) :
    smwPick st d b a = b := by
  unfold smwPick
  rw [ite_eq_right (by simp [h])]

theorem smw_fold {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) (d : Bool) : ∀ (L : List Nat)
    (b : FeeFrac × Option Nat × UInt64 × Nat × RngState × Nat), smwPInv st d s b →
    (b.2.2.2.1 = 0 ∨ (maskToList b.2.2.2.1).length < L.length) →
    smwPInv st d s (L.foldl (smwPick st d) b) ∧ (L.foldl (smwPick st d) b).2.2.2.1 = 0
  | [], b, hinv, hl => by
    refine ⟨hinv, ?_⟩
    rcases hl with h | h
    · exact h
    · simp at h
  | a :: L, b, hinv, hl => by
    rw [List.foldl_cons]
    by_cases h0 : b.2.2.2.1 = 0
    · rw [smw_pick_zero st d b a h0]
      exact smw_fold hg hI hs d L b hinv (Or.inl h0)
    · obtain ⟨h1, h2⟩ := smw_step hg hI hs d b a hinv h0
      apply smw_fold hg hI hs d L _ h1
      right
      rcases hl with h | h
      · exact absurd h h0
      · rw [List.length_cons] at h; omega

theorem pickMergeCandidate_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {s : Nat} (hs : st.isChunk s) (d : Bool) :
    (∃ r k, (st.pickMergeCandidate d s).1 = { st with rngState := r, cost := k }) ∧
    (∀ m, (st.pickMergeCandidate d s).2 = some m →
      st.reachChunk d s m ∧ m ≠ s ∧ mergeOk d (st.info s).feerate (st.info m).feerate = true ∧
      ∀ m', st.reachChunk d s m' → mergeOk d (st.info s).feerate (st.info m').feerate = true →
        candBetter d (st.info m).feerate (st.info m').feerate = true) ∧
    ((st.pickMergeCandidate d s).2 = none →
      ∀ m', st.reachChunk d s m' → mergeOk d (st.info s).feerate (st.info m').feerate = false) := by
  rw [smw_pmc_eq]
  dsimp only
  have hinit : smwPInv st d s ((st.setInfo.getD s SetInfo.empty).feerate, none, 0,
      if d = true then st.reachableDown.getD s 0 else st.reachableUp.getD s 0, st.rngState, 0) :=
    ⟨fun _ => False, fun y => ⟨fun h => ⟨h, id⟩, fun h => h.1⟩, fun _ h => h.elim,
      fun _ => ⟨rfl, rfl, fun _ h => h.elim⟩, fun _ h => by simp at h⟩
  have hlen : (maskToList (st.reachMask d s)).length < (List.range' 0 [:st.numTx + 1].size).length := by
    have h1 := smw_mask_len_le (a := st.reachMask d s) (b := g.used)
      (fun y hy => (smw_reach hg hI hs d hy).1)
    rw [← hI.numTx] at h1
    simp only [List.length_range', Std.Legacy.Range.size]
    omega
  obtain ⟨hF, hF0⟩ := smw_fold hg hI hs d _ _ hinit (Or.inr hlen)
  generalize List.foldl (smwPick st d) _ (List.range' 0 [:st.numTx + 1].size) = F at hF hF0 ⊢
  obtain ⟨Vis, hT, hV, hN, hS⟩ := hF
  have hall : ∀ y, maskHas (st.reachMask d s) y = true → Vis (st.slot y) := by
    intro y hy
    apply Classical.byContradiction
    intro hn
    have := (hT y).mpr ⟨hy, hn⟩
    rw [hF0, maskHas_zero] at this; contradiction
  have hrc : ∀ m', st.reachChunk d s m' → Vis m' := by
    rintro m' ⟨_, y, hy, rfl⟩
    exact hall y hy
  refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩
  · intro m hm
    obtain ⟨hVm, hbf, hok, hbest⟩ := hS m hm
    obtain ⟨y, hyR, hys⟩ := hV m hVm
    have hyV := (smw_reach hg hI hs d hyR).1
    refine ⟨⟨hys ▸ (hI.chunk y hyV).2.1, y, hyR, hys⟩, ?_, hok, ?_⟩
    · intro hms
      have h1 := (hI.mem_chunk hyV y).mpr ⟨hyV, Conn.refl y⟩
      rw [hys, hms, (smw_reach hg hI hs d hyR).2] at h1
      contradiction
    · intro m' hm' hok'
      have := hbest m' (hrc m' hm') hok'
      rw [hbf] at this
      exact this
  · intro hnone m' hm'
    exact (hN hnone).2.2 m' (hrc m' hm')

theorem smw_le_sum (f : Nat → Nat) (L : List Nat) (a : Nat) (ha : a ∈ L) : f a ≤ (L.map f).sum := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih h; omega

theorem mergeChunks_spec {g : DepGraph} {st : SpanningForestState} (hg : GraphWF g) (hI : Inv g st)
    {t b : Nat} (ht : st.isChunk t) (hb : st.isChunk b) (htb : t ≠ b)
    (hadj : ∃ x y, maskHas (st.info t).transactions x = true ∧ maskHas (st.info b).transactions y = true ∧
      redpar g x y) :
    ∃ u v, maskHas (st.info t).transactions u = true ∧ maskHas (st.info b).transactions v = true ∧
      redpar g u v ∧ Inv g (st.mergeChunks t b).1 ∧ (st.mergeChunks t b).1.act = edgePlus st.act u v ∧
      (∀ x, inV g x → (st.mergeChunks t b).1.slot x =
        if maskHas (st.info t).transactions x = true then b else st.slot x) ∧
      (st.mergeChunks t b).2 = b ∧
      (∀ s, (st.mergeChunks t b).1.isChunk s ↔ st.isChunk s ∧ s ≠ t) ∧
      (st.mergeChunks t b).1.suboptimalChunks = st.suboptimalChunks ∧
      (st.mergeChunks t b).1.suboptimalIdxs = st.suboptimalIdxs ∧
      (st.mergeChunks t b).1.nonminimalChunks = st.nonminimalChunks ∧
      (st.mergeChunks t b).1.numTx = st.numTx := by
  obtain ⟨x0, y0, hx0, hy0, hxy0⟩ := hadj
  have hpos : 0 < ((maskToList (st.info t).transactions).map (smwCnt st (st.info b).transactions)).sum := by
    have hx0V := (hI.chunk_mem_slot hg ht hx0).1
    have hmem : y0 ∈ maskToList (st.txChildren.getD x0 0 &&& (st.info b).transactions) := by
      rw [mem_maskToList_iff, maskHas_and_iff]
      exact ⟨(hI.children x0 hx0V y0).mpr hxy0, hy0⟩
    have h1 : 0 < smwCnt st (st.info b).transactions x0 := by
      unfold smwCnt; rw [smw_count_len]; exact List.length_pos_of_mem hmem
    have h2 := smw_le_sum (smwCnt st (st.info b).transactions) _ x0 ((mem_maskToList_iff _ _).mpr hx0)
    omega
  obtain ⟨R, K, u, v, heq, hu, huv⟩ := smw_key st t b hpos
  rw [smw_mc_eq, heq]
  rw [maskHas_and_iff] at huv
  obtain ⟨huvc, hv⟩ := huv
  obtain ⟨huV, hsu⟩ := hI.chunk_mem_slot hg ht hu
  obtain ⟨hvV, hsv⟩ := hI.chunk_mem_slot hg hb hv
  have hred : redpar g u v := (hI.children u huV v).mp huvc
  have hnc : ¬Conn st.act u v := by
    intro hc
    exact htb (hsu.symm.trans ((hI.slotConn u v huV hvV hc).trans hsv))
  have hI1 := smw_inv_rc hI R K
  obtain ⟨A1, A2, A3, A4, A5⟩ := activate_spec hg hI1 hred hnc
  obtain ⟨-, -, -, -, -, -, -, -, -, E10, -, E12, E13, E14, -, -, -⟩ :=
    activate_eqs { st with rngState := R, cost := K } u v
  refine ⟨u, v, hu, hv, hred, A1, A2, ?_, ?_, ?_, E12, E13, E14, E10⟩
  · intro x hx
    have A3' : ({ st with rngState := R, cost := K }.activate u v).1.slot x =
        @ite _ (Conn st.act u x) (Classical.propDecidable _) (st.slot v) (st.slot x) := A3 x hx
    rw [A3']
    have hm := hI.mem_chunk huV x
    rw [hsu] at hm
    by_cases hc : Conn st.act u x
    · rw [ite_eq_left hc, ite_eq_left (hm.mpr ⟨hx, hc⟩)]
      exact hsv
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hm.mp h).2)]
  · rw [A4]; exact hsv
  · intro s
    rw [A5 s]
    show st.isChunk s ∧ s ≠ st.slot u ↔ st.isChunk s ∧ s ≠ t
    rw [hsu]

end ClusterLinearize
