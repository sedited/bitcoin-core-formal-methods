import Eviction

namespace Eviction

structure StrictWeakOrder {α : Type} (cmp : α → α → Bool) : Prop where
  irrefl : ∀ a, cmp a a = false
  asym : ∀ a b, cmp a b = true → cmp b a = false
  trans : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true
  trans_incomp : ∀ a b c, cmp a b = false → cmp b c = false → cmp a c = false

private def lex4 (a b : Int × Int × Int × Int) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else a.2.2.2 < b.2.2.2

private def boolInt (b : Bool) : Int := if b then 1 else 0

private theorem swo_lex4 : StrictWeakOrder lex4 where
  irrefl := by
    intro ⟨a1, a2, a3, a4⟩
    simp [lex4]
  asym := by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ h
    unfold lex4 at h ⊢
    by_cases h1 : a1 = b1
    · subst h1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h2 : a2 = b2
      · subst h2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases h3 : a3 = b3
        · subst h3; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
        · simp only [bne_iff_ne, ne_eq, h3, not_false_eq_true, ↓reduceIte,
            Ne.symm h3, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
      · simp only [bne_iff_ne, ne_eq, h2, not_false_eq_true, ↓reduceIte,
          Ne.symm h2, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
    · simp only [bne_iff_ne, ne_eq, h1, not_false_eq_true, ↓reduceIte,
        Ne.symm h1, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢; omega
  trans := by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ h1 h2
    unfold lex4 at h1 h2 ⊢
    by_cases e1 : a1 = b1 <;> by_cases f1 : b1 = c1
    · subst e1 f1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      by_cases e2 : a2 = b2 <;> by_cases f2 : b2 = c2
      · subst e2 f2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        by_cases e3 : a3 = b3 <;> by_cases f3 : b3 = c3
        · subst e3 f3
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h1 h2 ⊢
          omega
        · subst e3
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
            f3, not_false_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega
        · subst f3
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
            e3, not_false_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega
        · simp only [bne_iff_ne, ne_eq, e3, f3, not_false_eq_true, ↓reduceIte,
            decide_eq_true_eq] at h1 h2
          have g3 : a3 ≠ c3 := by omega
          simp only [bne_iff_ne, ne_eq, g3, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
          omega
      · subst e2
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
          f2, not_false_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega
      · subst f2
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
          e2, not_false_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega
      · simp only [bne_iff_ne, ne_eq, e2, f2, not_false_eq_true, ↓reduceIte,
          decide_eq_true_eq] at h1 h2
        have g2 : a2 ≠ c2 := by omega
        simp only [bne_iff_ne, ne_eq, g2, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
        omega
    · subst e1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        f1, not_false_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega
    · subst f1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        e1, not_false_eq_true, decide_eq_true_eq] at h1 h2 ⊢; omega
    · simp only [bne_iff_ne, ne_eq, e1, f1, not_false_eq_true, ↓reduceIte,
        decide_eq_true_eq] at h1 h2
      have g1 : a1 ≠ c1 := by omega
      simp only [bne_iff_ne, ne_eq, g1, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
      omega
  trans_incomp := by
    intro ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ ⟨c1, c2, c3, c4⟩ h1 h2
    unfold lex4 at h1 h2 ⊢
    by_cases e1 : a1 = b1 <;> by_cases f1 : b1 = c1
    · subst e1 f1; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      by_cases e2 : a2 = b2 <;> by_cases f2 : b2 = c2
      · subst e2 f2; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
        by_cases e3 : a3 = b3 <;> by_cases f3 : b3 = c3
        · subst e3 f3
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not] at h1 h2 ⊢; omega
        · subst e3
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
            f3, not_false_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢; omega
        · subst f3
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
            e3, not_false_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢; omega
        · simp only [bne_iff_ne, ne_eq, e3, f3, not_false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not] at h1 h2
          have g3 : a3 ≠ c3 := by omega
          simp only [bne_iff_ne, ne_eq, g3, not_false_eq_true, ↓reduceIte,
            decide_eq_false_iff_not]
          omega
      · subst e2
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
          f2, not_false_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢; omega
      · subst f2
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
          e2, not_false_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢; omega
      · simp only [bne_iff_ne, ne_eq, e2, f2, not_false_eq_true, ↓reduceIte,
          decide_eq_false_iff_not] at h1 h2
        have g2 : a2 ≠ c2 := by omega
        simp only [bne_iff_ne, ne_eq, g2, not_false_eq_true, ↓reduceIte,
          decide_eq_false_iff_not]
        omega
    · subst e1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        f1, not_false_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢; omega
    · subst f1
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq,
        e1, not_false_eq_true, decide_eq_false_iff_not] at h1 h2 ⊢; omega
    · simp only [bne_iff_ne, ne_eq, e1, f1, not_false_eq_true, ↓reduceIte,
        decide_eq_false_iff_not] at h1 h2
      have g1 : a1 ≠ c1 := by omega
      simp only [bne_iff_ne, ne_eq, g1, not_false_eq_true, ↓reduceIte,
        decide_eq_false_iff_not]
      omega

private theorem swo_of_key {α : Type} {cmp : α → α → Bool} (f : α → Int × Int × Int × Int)
    (heq : ∀ a b, cmp a b = lex4 (f a) (f b)) : StrictWeakOrder cmp where
  irrefl := fun a => by rw [heq]; exact swo_lex4.irrefl (f a)
  asym := fun a b h => by rw [heq] at h ⊢; exact swo_lex4.asym (f a) (f b) h
  trans := fun a b c h1 h2 => by rw [heq] at h1 h2 ⊢; exact swo_lex4.trans (f a) (f b) (f c) h1 h2
  trans_incomp := fun a b c h1 h2 => by
    rw [heq] at h1 h2 ⊢; exact swo_lex4.trans_incomp (f a) (f b) (f c) h1 h2

theorem swo_reverseCompareNodeMinPingTime : StrictWeakOrder reverseCompareNodeMinPingTime :=
  swo_of_key (fun c => (-c.m_min_ping_time, 0, 0, 0)) (by
    intro a b
    unfold reverseCompareNodeMinPingTime lex4
    dsimp only
    by_cases h : a.m_min_ping_time = b.m_min_ping_time
    · simp [h]
    · have hne : (-a.m_min_ping_time != -b.m_min_ping_time) = true := by simp; omega
      simp only [hne, ↓reduceIte]
      by_cases hgt : a.m_min_ping_time > b.m_min_ping_time <;> simp [hgt] <;> omega)

theorem swo_reverseCompareNodeTimeConnected : StrictWeakOrder reverseCompareNodeTimeConnected :=
  swo_of_key (fun c => (-c.m_connected, 0, 0, 0)) (by
    intro a b
    unfold reverseCompareNodeTimeConnected lex4
    dsimp only
    by_cases h : a.m_connected = b.m_connected
    · simp [h]
    · have hne : (-a.m_connected != -b.m_connected) = true := by simp; omega
      simp only [hne, ↓reduceIte]
      by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega)

theorem swo_compareNetGroupKeyed : StrictWeakOrder compareNetGroupKeyed :=
  swo_of_key (fun c => (Int.ofNat c.nKeyedNetGroup, 0, 0, 0)) (by
    intro a b
    unfold compareNetGroupKeyed lex4
    dsimp only
    by_cases h : a.nKeyedNetGroup = b.nKeyedNetGroup
    · simp [h]
    · have hne : (Int.ofNat a.nKeyedNetGroup != Int.ofNat b.nKeyedNetGroup) = true := by
        simp; omega
      simp only [hne, ↓reduceIte]
      by_cases hlt : a.nKeyedNetGroup < b.nKeyedNetGroup <;> simp [hlt] <;> omega)

theorem swo_compareIndexedNetGroup :
    StrictWeakOrder (fun a b : NodeEvictionCandidate × Nat => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) :=
  swo_of_key (fun c => (Int.ofNat c.1.nKeyedNetGroup, 0, 0, 0)) (by
    intro a b
    unfold lex4
    dsimp only
    by_cases h : a.1.nKeyedNetGroup = b.1.nKeyedNetGroup
    · simp [h]
    · have hne : (Int.ofNat a.1.nKeyedNetGroup != Int.ofNat b.1.nKeyedNetGroup) = true := by
        simp; omega
      simp only [hne, ↓reduceIte]
      by_cases hlt : a.1.nKeyedNetGroup < b.1.nKeyedNetGroup <;> simp [hlt] <;> omega)

theorem swo_compareNodeBlockTime : StrictWeakOrder compareNodeBlockTime :=
  swo_of_key (fun c => (c.m_last_block_time, boolInt c.fRelevantServices, -c.m_connected, 0)) (by
    intro a b
    unfold compareNodeBlockTime lex4
    dsimp only
    by_cases h1 : a.m_last_block_time = b.m_last_block_time
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases ha : a.fRelevantServices <;> cases hb : b.fRelevantServices <;> simp only [boolInt]
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : a.m_connected = b.m_connected
        · simp [hc]
        · have hne : (-a.m_connected != -b.m_connected) = true := by simp; omega
          simp only [hne, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega
      · simp
      · simp
      · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : a.m_connected = b.m_connected
        · simp [hc]
        · have hne : (-a.m_connected != -b.m_connected) = true := by simp; omega
          simp only [hne, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega
    · have hne : (a.m_last_block_time != b.m_last_block_time) = true := by simp [h1]
      simp only [hne, ↓reduceIte])

theorem swo_compareNodeTXTime : StrictWeakOrder compareNodeTXTime :=
  swo_of_key (fun c => (c.m_last_tx_time, boolInt c.m_relay_txs, boolInt (!c.fBloomFilter), -c.m_connected)) (by
    intro a b
    unfold compareNodeTXTime lex4
    dsimp only
    by_cases h1 : a.m_last_tx_time = b.m_last_tx_time
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      cases ha1 : a.m_relay_txs <;> cases hb1 : b.m_relay_txs <;>
      cases ha2 : a.fBloomFilter <;> cases hb2 : b.fBloomFilter <;>
      simp only [boolInt, Bool.not_true, Bool.not_false]
      all_goals
        first | decide | (
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega)
    · have hne : (a.m_last_tx_time != b.m_last_tx_time) = true := by simp [h1]
      simp only [hne, ↓reduceIte])

theorem swo_compareNodeBlockRelayOnlyTime : StrictWeakOrder compareNodeBlockRelayOnlyTime :=
  swo_of_key (fun c => (boolInt (!c.m_relay_txs), c.m_last_block_time, boolInt c.fRelevantServices, -c.m_connected)) (by
    intro a b
    unfold compareNodeBlockRelayOnlyTime lex4
    dsimp only
    cases ha1 : a.m_relay_txs <;> cases hb1 : b.m_relay_txs <;>
    simp only [boolInt, Bool.not_true, Bool.not_false]
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : a.m_last_block_time = b.m_last_block_time
      · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases ha2 : a.fRelevantServices <;> cases hb2 : b.fRelevantServices
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega
        · simp
        · simp
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega
      · have hne : (a.m_last_block_time != b.m_last_block_time) = true := by simp [h1]
        simp only [hne, ↓reduceIte]
    · simp
    · simp
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : a.m_last_block_time = b.m_last_block_time
      · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases ha2 : a.fRelevantServices <;> cases hb2 : b.fRelevantServices
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega
        · simp
        · simp
        · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega
      · have hne : (a.m_last_block_time != b.m_last_block_time) = true := by simp [h1]
        simp only [hne, ↓reduceIte])

theorem swo_compareNodeNetworkTime (isLocal : Bool) (net : Network) :
    StrictWeakOrder (compareNodeNetworkTime isLocal net) :=
  swo_of_key (fun c => (boolInt (isLocal && c.m_is_local), boolInt (c.m_network == net), -c.m_connected, 0)) (by
    intro a b
    unfold compareNodeNetworkTime lex4
    dsimp only
    cases isLocal <;>
    cases ha1 : a.m_is_local <;> cases hb1 : b.m_is_local <;>
    cases ha2 : (a.m_network == net) <;> cases hb2 : (b.m_network == net) <;>
    simp only [boolInt, Bool.false_and, Bool.true_and]
    all_goals
      first | decide | (
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hc : a.m_connected = b.m_connected
        · simp [hc]
        · have hne : (-a.m_connected != -b.m_connected) = true := by simp; omega
          simp only [hne, ↓reduceIte]
          by_cases hgt : a.m_connected > b.m_connected <;> simp [hgt] <;> omega))

theorem ceilLog2Aux_eq : ∀ fuel1 fuel2 n, n ≤ fuel1 → n ≤ fuel2 →
    ceilLog2Aux fuel1 n = ceilLog2Aux fuel2 n :=
  Common.ceilLog2Aux_eq

theorem ceilLog2_le_one {n : Nat} (h : n ≤ 1) : ceilLog2 n = 0 :=
  Common.ceilLog2_le_one h

theorem ceilLog2_gt_one {n : Nat} (h : 2 ≤ n) :
    ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) :=
  Common.ceilLog2_gt_one h

theorem ceilLog2_mono : ∀ {m n : Nat}, m ≤ n → ceilLog2 m ≤ ceilLog2 n :=
  Common.ceilLog2_mono

theorem ceilLog2_189 : ceilLog2 MAX_INBOUND_CONNECTIONS = 8 := by decide

theorem ceilLog2_2000 : ceilLog2 MAX_STRESS_PEERS = 11 := by decide

theorem mergeWithCost_perm {α : Type} (cmp : α → α → Bool) :
    ∀ xs ys : List α, List.Perm (mergeWithCost cmp xs ys).1 (xs ++ ys)
  | [], ys => by simp [mergeWithCost]
  | x :: xs, [] => by simp [mergeWithCost]
  | x :: xs, y :: ys => by
    unfold mergeWithCost
    split
    · have ih := mergeWithCost_perm cmp (x :: xs) ys
      have h1 : List.Perm (y :: (mergeWithCost cmp (x :: xs) ys).1) (y :: ((x :: xs) ++ ys)) :=
        ih.cons y
      have h2 : List.Perm (y :: ((x :: xs) ++ ys)) ((x :: xs) ++ (y :: ys)) := by
        simpa [List.cons_append] using (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm
      exact h1.trans h2
    · have ih := mergeWithCost_perm cmp xs (y :: ys)
      simpa [List.cons_append] using ih.cons x

theorem mergeWithCost_length {α : Type} (cmp : α → α → Bool) (xs ys : List α) :
    (mergeWithCost cmp xs ys).1.length = xs.length + ys.length := by
  have h := (mergeWithCost_perm cmp xs ys).length_eq
  simpa [List.length_append] using h

theorem mergeWithCost_cost_le {α : Type} (cmp : α → α → Bool) :
    ∀ xs ys : List α, (mergeWithCost cmp xs ys).2 ≤ xs.length + ys.length
  | [], ys => by simp [mergeWithCost]
  | x :: xs, [] => by simp [mergeWithCost]
  | x :: xs, y :: ys => by
    unfold mergeWithCost
    split
    · have ih := mergeWithCost_cost_le cmp (x :: xs) ys
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mergeWithCost_cost_le cmp xs (y :: ys)
      simp only [List.length_cons] at ih ⊢
      omega

theorem mergeWithCost_sorted {α : Type} {cmp : α → α → Bool} (hSwo : StrictWeakOrder cmp) :
    ∀ xs ys : List α,
      List.Pairwise (fun a b => cmp b a = false) xs →
      List.Pairwise (fun a b => cmp b a = false) ys →
      List.Pairwise (fun a b => cmp b a = false) (mergeWithCost cmp xs ys).1
  | [], ys, _, hys => by simpa [mergeWithCost] using hys
  | x :: xs, [], hxs, _ => by simpa [mergeWithCost] using hxs
  | x :: xs, y :: ys, hxs, hys => by
    unfold mergeWithCost
    split
    · rename_i hyx
      have hys_tail := (List.pairwise_cons.mp hys).2
      have ih := mergeWithCost_sorted hSwo (x :: xs) ys hxs hys_tail
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro z hz
      have hmem : z ∈ (x :: xs) ++ ys := (mergeWithCost_perm cmp (x :: xs) ys).subset hz
      rw [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hzx) | hzy
      · exact hSwo.asym y z hyx
      · have hzx' : cmp z x = false := (List.pairwise_cons.mp hxs).1 z hzx
        exact hSwo.trans_incomp z x y hzx' (hSwo.asym y x hyx)
      · exact (List.pairwise_cons.mp hys).1 z hzy
    · rename_i hnyx
      have hyx_false : cmp y x = false := by cases h : cmp y x <;> simp_all
      have hxs_tail := (List.pairwise_cons.mp hxs).2
      have ih := mergeWithCost_sorted hSwo xs (y :: ys) hxs_tail hys
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro z hz
      have hmem : z ∈ xs ++ (y :: ys) := (mergeWithCost_perm cmp xs (y :: ys)).subset hz
      rw [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hzx | (rfl | hzy)
      · exact (List.pairwise_cons.mp hxs).1 z hzx
      · exact hyx_false
      · have hzy' : cmp z y = false := (List.pairwise_cons.mp hys).1 z hzy
        exact hSwo.trans_incomp z y x hzy' hyx_false

theorem mergeSortWithCost_perm {α : Type} (cmp : α → α → Bool) (xs : List α) :
    List.Perm (mergeSortWithCost cmp xs).1 xs := by
  refine Nat.strongRecOn (motive := fun n => ∀ xs : List α, xs.length = n →
      List.Perm (mergeSortWithCost cmp xs).1 xs) xs.length ?_ xs rfl
  intro n ih xs hn
  unfold mergeSortWithCost
  split
  · exact List.Perm.refl xs
  · have hlen1 : (xs.take (xs.length / 2)).length < n := by
      simp only [List.length_take]; omega
    have hlen2 : (xs.drop (xs.length / 2)).length < n := by
      simp only [List.length_drop]; omega
    have p1 := ih _ hlen1 (xs.take (xs.length / 2)) rfl
    have p2 := ih _ hlen2 (xs.drop (xs.length / 2)) rfl
    have pm := mergeWithCost_perm cmp (mergeSortWithCost cmp (xs.take (xs.length / 2))).1
      (mergeSortWithCost cmp (xs.drop (xs.length / 2))).1
    have papp : List.Perm ((mergeSortWithCost cmp (xs.take (xs.length / 2))).1 ++
        (mergeSortWithCost cmp (xs.drop (xs.length / 2))).1)
        (xs.take (xs.length / 2) ++ xs.drop (xs.length / 2)) := p1.append p2
    simpa [List.take_append_drop] using pm.trans papp

theorem mergeSortWithCost_length {α : Type} (cmp : α → α → Bool) (xs : List α) :
    (mergeSortWithCost cmp xs).1.length = xs.length :=
  (mergeSortWithCost_perm cmp xs).length_eq

theorem mergeSort_perm {α : Type} (cmp : α → α → Bool) (xs : List α) :
    List.Perm (mergeSort cmp xs) xs :=
  mergeSortWithCost_perm cmp xs

theorem mergeSort_length {α : Type} (cmp : α → α → Bool) (xs : List α) :
    (mergeSort cmp xs).length = xs.length :=
  mergeSortWithCost_length cmp xs

theorem mergeSort_sorted {α : Type} {cmp : α → α → Bool} (hSwo : StrictWeakOrder cmp)
    (xs : List α) :
    List.Pairwise (fun a b => cmp b a = false) (mergeSort cmp xs) := by
  refine Nat.strongRecOn (motive := fun n => ∀ xs : List α, xs.length = n →
      List.Pairwise (fun a b => cmp b a = false) (mergeSort cmp xs)) xs.length ?_ xs rfl
  intro n ih xs hn
  unfold mergeSort mergeSortWithCost
  split
  · rename_i hle
    cases xs with
    | nil => simp
    | cons a rest =>
      cases rest with
      | nil => simp
      | cons b rest' => simp at hle
  · have hlen1 : (xs.take (xs.length / 2)).length < n := by
      simp only [List.length_take]; omega
    have hlen2 : (xs.drop (xs.length / 2)).length < n := by
      simp only [List.length_drop]; omega
    have s1 := ih _ hlen1 (xs.take (xs.length / 2)) rfl
    have s2 := ih _ hlen2 (xs.drop (xs.length / 2)) rfl
    exact mergeWithCost_sorted hSwo _ _ s1 s2

theorem mergeSortWithCost_cost_le {α : Type} (cmp : α → α → Bool) (xs : List α) :
    (mergeSortWithCost cmp xs).2 ≤ xs.length * ceilLog2 xs.length := by
  refine Nat.strongRecOn (motive := fun n => ∀ xs : List α, xs.length = n →
      (mergeSortWithCost cmp xs).2 ≤ xs.length * ceilLog2 xs.length) xs.length ?_ xs rfl
  intro n ih xs hn
  unfold mergeSortWithCost
  split
  · simp
  · rename_i hgt
    dsimp only
    have hn2 : 2 ≤ n := by omega
    have hlen1 : (xs.take (xs.length / 2)).length = n / 2 := by
      simp only [List.length_take]; omega
    have hlen2 : (xs.drop (xs.length / 2)).length = (n + 1) / 2 := by
      simp only [List.length_drop]; omega
    have hc1 : (mergeSortWithCost cmp (xs.take (xs.length / 2))).2 ≤
        (n / 2) * ceilLog2 (n / 2) := by
      have h := ih (n / 2) (by omega) (xs.take (xs.length / 2)) hlen1
      simpa [hlen1] using h
    have hc2 : (mergeSortWithCost cmp (xs.drop (xs.length / 2))).2 ≤
        ((n + 1) / 2) * ceilLog2 ((n + 1) / 2) := by
      have h := ih ((n + 1) / 2) (by omega) (xs.drop (xs.length / 2)) hlen2
      simpa [hlen2] using h
    have hcm : (mergeWithCost cmp (mergeSortWithCost cmp (xs.take (xs.length / 2))).1
        (mergeSortWithCost cmp (xs.drop (xs.length / 2))).1).2 ≤ n := by
      have h := mergeWithCost_cost_le cmp
        (mergeSortWithCost cmp (xs.take (xs.length / 2))).1
        (mergeSortWithCost cmp (xs.drop (xs.length / 2))).1
      rw [mergeSortWithCost_length, mergeSortWithCost_length, hlen1, hlen2] at h
      omega
    have hlog_mono : ceilLog2 (n / 2) ≤ ceilLog2 ((n + 1) / 2) :=
      ceilLog2_mono (by omega)
    have hmul1 : (n / 2) * ceilLog2 (n / 2) ≤ (n / 2) * ceilLog2 ((n + 1) / 2) :=
      Nat.mul_le_mul_left _ hlog_mono
    have hlog_eq : ceilLog2 n = 1 + ceilLog2 ((n + 1) / 2) := ceilLog2_gt_one hn2
    have hsum : (n / 2) + ((n + 1) / 2) = n := by omega
    have hdist : (n / 2) * ceilLog2 ((n + 1) / 2) + ((n + 1) / 2) * ceilLog2 ((n + 1) / 2) =
        n * ceilLog2 ((n + 1) / 2) := by
      rw [← Nat.add_mul, hsum]
    have hgoal : n * ceilLog2 ((n + 1) / 2) + n = n * ceilLog2 n := by
      rw [hlog_eq, Nat.mul_add, Nat.mul_one]
      omega
    rw [hn] at hc1 hc2 hcm ⊢
    omega

theorem eraseLastKElements_mem (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) (pred : NodeEvictionCandidate → Bool) {c : NodeEvictionCandidate}
    (hc : c ∈ eraseLastKElements xs cmp k pred) : c ∈ xs := by
  unfold eraseLastKElements eraseLastKElementsWithCost at hc
  simp only at hc
  rw [List.mem_append, List.mem_filter] at hc
  have hmem_sorted : c ∈ (mergeSortWithCost cmp xs).1 := by
    rcases hc with h1 | ⟨h2, _⟩
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop h2
  exact (mergeSortWithCost_perm cmp xs).subset hmem_sorted

theorem eraseLastKElements_length_le (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) (pred : NodeEvictionCandidate → Bool) :
    (eraseLastKElements xs cmp k pred).length ≤ xs.length := by
  unfold eraseLastKElements eraseLastKElementsWithCost
  simp only [List.length_append, List.length_take, mergeSortWithCost_length]
  have hfilt : (((mergeSortWithCost cmp xs).1.drop (xs.length - min k xs.length)).filter
      (fun n => !pred n)).length ≤
      ((mergeSortWithCost cmp xs).1.drop (xs.length - min k xs.length)).length :=
    List.length_filter_le _ _
  simp only [List.length_drop, mergeSortWithCost_length] at hfilt
  omega

theorem eraseLastKElements_length_ge (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) (pred : NodeEvictionCandidate → Bool) :
    xs.length - min k xs.length ≤ (eraseLastKElements xs cmp k pred).length := by
  unfold eraseLastKElements eraseLastKElementsWithCost
  simp only [List.length_append, List.length_take, mergeSortWithCost_length]
  omega

theorem eraseLastKElements_length_true (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) :
    (eraseLastKElements xs cmp k (fun _ => true)).length = xs.length - min k xs.length := by
  unfold eraseLastKElements eraseLastKElementsWithCost
  dsimp only
  have hnil : ((mergeSortWithCost cmp xs).1.drop
      ((mergeSortWithCost cmp xs).1.length - min k (mergeSortWithCost cmp xs).1.length)).filter
      (fun _ => !true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro _ _
    simp
  rw [hnil, List.append_nil, List.length_take, mergeSortWithCost_length]
  omega

theorem eraseLastKElements_sorted {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp)
    (xs : List NodeEvictionCandidate) (k : Nat) (pred : NodeEvictionCandidate → Bool) :
    List.Pairwise (fun a b => cmp b a = false) (eraseLastKElements xs cmp k pred) := by
  unfold eraseLastKElements eraseLastKElementsWithCost
  simp only
  have hs : List.Pairwise (fun a b => cmp b a = false) (mergeSortWithCost cmp xs).1 :=
    mergeSort_sorted hSwo xs
  have hsub : List.Sublist
      ((mergeSortWithCost cmp xs).1.take ((mergeSortWithCost cmp xs).1.length -
          min k (mergeSortWithCost cmp xs).1.length) ++
        ((mergeSortWithCost cmp xs).1.drop ((mergeSortWithCost cmp xs).1.length -
          min k (mergeSortWithCost cmp xs).1.length)).filter (fun n => !pred n))
      ((mergeSortWithCost cmp xs).1.take ((mergeSortWithCost cmp xs).1.length -
          min k (mergeSortWithCost cmp xs).1.length) ++
        (mergeSortWithCost cmp xs).1.drop ((mergeSortWithCost cmp xs).1.length -
          min k (mergeSortWithCost cmp xs).1.length)) :=
    List.Sublist.append (List.Sublist.refl _) List.filter_sublist
  rw [List.take_append_drop] at hsub
  exact hs.sublist hsub

theorem pairwise_split_by_pred {α : Type} {cmp : α → α → Bool}
    {pred : α → Bool}
    (hSep : ∀ a b, pred a = false → pred b = true → cmp a b = true)
    {l : List α} (hSorted : List.Pairwise (fun a b => cmp b a = false) l) :
    l = l.filter (fun x => !pred x) ++ l.filter pred := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have hrest := (List.pairwise_cons.mp hSorted).2
    have hhead := (List.pairwise_cons.mp hSorted).1
    have ih_eq := ih hrest
    cases ha : pred a
    · simp only [List.filter_cons, ha, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact congrArg (a :: ·) ih_eq
    · have hall : ∀ b ∈ rest, pred b = true := by
        intro b hb
        cases hpb : pred b
        · have h1 := hSep b a hpb ha
          have h2 := hhead b hb
          rw [h1] at h2
          cases h2
        · rfl
      have hnf : rest.filter (fun x => !pred x) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb
        simp [hall b hb]
      have hf : rest.filter pred = rest := by
        rw [List.filter_eq_self]
        exact hall
      simp [ha, hnf, hf]

theorem filter_count_of_take_drop {α : Type} (l1 l2 : List α) (k : Nat) (pred : α → Bool)
    (h1 : ∀ x ∈ l1, pred x = false) (h2 : ∀ x ∈ l2, pred x = true) :
    let l := l1 ++ l2
    let e := min k l.length
    let keep := l.length - e
    (l.take keep ++ (l.drop keep).filter (fun x => !pred x)).length = l.length - min k l2.length ∧
    ((l.take keep ++ (l.drop keep).filter (fun x => !pred x)).filter pred).length =
      l2.length - min k l2.length ∧
    ∀ q : α → Bool, (∀ x ∈ l, pred x = true → q x = false) →
      ((l.take keep ++ (l.drop keep).filter (fun x => !pred x)).filter q).length =
        (l.filter q).length := by
  intro l e keep
  have hl_len : l.length = l1.length + l2.length := List.length_append
  by_cases hk : e ≤ l2.length
  · have hkeep_ge : l1.length ≤ keep := by omega
    have htake : l.take keep = l1 ++ l2.take (keep - l1.length) := by
      simp only [l, List.take_append]
      have : l1.take keep = l1 := List.take_of_length_le hkeep_ge
      rw [this]
    have hdrop : l.drop keep = l2.drop (keep - l1.length) := by
      simp only [l, List.drop_append]
      have : l1.drop keep = [] := List.drop_eq_nil_of_le hkeep_ge
      rw [this, List.nil_append]
    have hdrop_filt : (l.drop keep).filter (fun x => !pred x) = [] := by
      rw [hdrop, List.filter_eq_nil_iff]
      intro x hx
      have hx2 := List.mem_of_mem_drop hx
      simp [h2 x hx2]
    have htake_pred : (l.take keep).filter pred = l2.take (keep - l1.length) := by
      rw [htake, List.filter_append]
      have hf1 : l1.filter pred = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp [h1 x hx]
      have hf2 : (l2.take (keep - l1.length)).filter pred = l2.take (keep - l1.length) := by
        rw [List.filter_eq_self]; intro x hx; exact h2 x (List.mem_of_mem_take hx)
      rw [hf1, hf2, List.nil_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdrop_filt, List.append_nil, List.length_take]; omega
    · rw [hdrop_filt, List.append_nil, htake_pred, List.length_take]; omega
    · intro q hq
      rw [hdrop_filt, List.append_nil, htake]
      have hq2 : ∀ x ∈ l2, q x = false := by
        intro x hx; exact hq x (List.mem_append_right l1 hx) (h2 x hx)
      have hql2 : l2.filter q = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp [hq2 x hx]
      have hqtk : (l2.take (keep - l1.length)).filter q = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp [hq2 x (List.mem_of_mem_take hx)]
      simp [l, List.filter_append, hql2, hqtk]
  · have hkeep_le : keep ≤ l1.length := by omega
    have htake : l.take keep = l1.take keep := by
      simp only [l, List.take_append]
      have h0 : keep - l1.length = 0 := by omega
      simp [h0]
    have hdrop : l.drop keep = l1.drop keep ++ l2 := by
      simp only [l, List.drop_append]
      have h0 : keep - l1.length = 0 := by omega
      simp [h0]
    have hdrop_filt : (l.drop keep).filter (fun x => !pred x) = l1.drop keep := by
      rw [hdrop, List.filter_append]
      have hf1 : (l1.drop keep).filter (fun x => !pred x) = l1.drop keep := by
        rw [List.filter_eq_self]; intro x hx; simp [h1 x (List.mem_of_mem_drop hx)]
      have hf2 : l2.filter (fun x => !pred x) = [] := by
        rw [List.filter_eq_nil_iff]; intro x hx; simp [h2 x hx]
      rw [hf1, hf2, List.append_nil]
    have hres : l.take keep ++ (l.drop keep).filter (fun x => !pred x) = l1 := by
      rw [htake, hdrop_filt, List.take_append_drop]
    have hf1 : l1.filter pred = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; simp [h1 x hx]
    refine ⟨?_, ?_, ?_⟩
    · rw [hres]; omega
    · rw [hres, hf1]; simp; omega
    · intro q hq
      rw [hres]
      have hql2 : l2.filter q = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp [hq x (List.mem_append_right l1 hx) (h2 x hx)]
      simp [l, List.filter_append, hql2]

theorem eraseLastKElements_separated_exact
    (xs : List NodeEvictionCandidate)
    {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp)
    (k : Nat) (pred : NodeEvictionCandidate → Bool)
    (hSep : ∀ a b, pred a = false → pred b = true → cmp a b = true) :
    let res := eraseLastKElements xs cmp k pred
    res.length = xs.length - min k (xs.filter pred).length ∧
    (res.filter pred).length = (xs.filter pred).length - min k (xs.filter pred).length ∧
    ∀ q : NodeEvictionCandidate → Bool, (∀ x ∈ xs, pred x = true → q x = false) →
      (res.filter q).length = (xs.filter q).length := by
  intro res
  let sorted := (mergeSortWithCost cmp xs).1
  have hperm : List.Perm sorted xs := mergeSortWithCost_perm cmp xs
  have hsort : List.Pairwise (fun a b => cmp b a = false) sorted := mergeSort_sorted hSwo xs
  have hsplit : sorted = sorted.filter (fun x => !pred x) ++ sorted.filter pred :=
    pairwise_split_by_pred hSep hsort
  have h1 : ∀ x ∈ sorted.filter (fun x => !pred x), pred x = false := by
    intro x hx; rw [List.mem_filter] at hx; simpa using hx.2
  have h2 : ∀ x ∈ sorted.filter pred, pred x = true := by
    intro x hx; rw [List.mem_filter] at hx; exact hx.2
  have hmain := filter_count_of_take_drop (sorted.filter (fun x => !pred x)) (sorted.filter pred)
    k pred h1 h2
  rw [← hsplit] at hmain
  have hlen_eq : sorted.length = xs.length := hperm.length_eq
  have hfp_eq : (sorted.filter pred).length = (xs.filter pred).length :=
    (hperm.filter pred).length_eq
  have hres_eq : res = sorted.take (sorted.length - min k sorted.length) ++
      (sorted.drop (sorted.length - min k sorted.length)).filter (fun n => !pred n) := rfl
  rcases hmain with ⟨hl, hp, hq⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hres_eq, hl, hlen_eq, hfp_eq]
  · rw [hres_eq, hp, hfp_eq]
  · intro q hdisj
    rw [hres_eq]
    have hdisj_s : ∀ x ∈ sorted, pred x = true → q x = false := fun x hx =>
      hdisj x (hperm.subset hx)
    rw [hq q hdisj_s, (hperm.filter q).length_eq]

theorem compareNodeNetworkTime_separates_matchesNet (n : DisadvantagedNet) :
    ∀ a b : NodeEvictionCandidate,
      matchesNet n a = false → matchesNet n b = true →
      compareNodeNetworkTime n.isLocal n.net a b = true := by
  intro a b ha hb
  unfold matchesNet at ha hb
  unfold compareNodeNetworkTime
  cases hloc : n.isLocal <;> simp_all

theorem pairwise_take_drop_partition {α : Type} {cmp : α → α → Bool} (hSwo : StrictWeakOrder cmp)
    {s : List α} (hSorted : List.Pairwise (fun a b => cmp b a = false) s)
    {keep : Nat} (hk1 : 0 < keep) (hk2 : keep < s.length)
    (hStrict : cmp s[keep - 1] s[keep] = true) :
    s.take keep = s.filter (fun x => cmp x s[keep]) ∧
    s.drop keep = s.filter (fun x => !cmp x s[keep]) := by
  let piv := s[keep]
  have hLeft : ∀ x ∈ s.take keep, cmp x piv = true := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [List.length_take] at hi
    have hi_k : i < keep := by omega
    have hi_s : i < s.length := by omega
    simp only [List.getElem_take]
    by_cases heq : i = keep - 1
    · subst heq; exact hStrict
    · have hlt : i < keep - 1 := by omega
      have hge : cmp s[keep - 1] s[i] = false :=
        List.pairwise_iff_getElem.mp hSorted i (keep - 1) hi_s (by omega) hlt
      cases hxp : cmp s[i] piv
      · have hbad : cmp s[keep - 1] piv = false := hSwo.trans_incomp s[keep - 1] s[i] piv hge hxp
        rw [hStrict] at hbad; cases hbad
      · rfl
  have hRight : ∀ x ∈ s.drop keep, cmp x piv = false := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨i, hi, rfl⟩
    simp only [List.length_drop] at hi
    simp only [List.getElem_drop]
    by_cases hi0 : i = 0
    · subst hi0; simpa [piv] using hSwo.irrefl s[keep]
    · have hlt : keep < keep + i := by omega
      exact List.pairwise_iff_getElem.mp hSorted keep (keep + i) hk2 (by omega) hlt
  have hf1 : (s.take keep).filter (fun x => cmp x piv) = s.take keep := by
    rw [List.filter_eq_self]; exact hLeft
  have hf2 : (s.drop keep).filter (fun x => cmp x piv) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hRight x hx]
  have hnf1 : (s.take keep).filter (fun x => !cmp x piv) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [hLeft x hx]
  have hnf2 : (s.drop keep).filter (fun x => !cmp x piv) = s.drop keep := by
    rw [List.filter_eq_self]; intro x hx; simp [hRight x hx]
  constructor
  · have hsplit := congrArg (List.filter (fun x => cmp x piv)) (List.take_append_drop keep s)
    rw [List.filter_append, hf1, hf2, List.append_nil] at hsplit
    exact hsplit
  · have hsplit := congrArg (List.filter (fun x => !cmp x piv)) (List.take_append_drop keep s)
    rw [List.filter_append, hnf1, hnf2, List.nil_append] at hsplit
    exact hsplit

theorem boundary_strict_any_sort_perm
    {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp)
    (xs : List NodeEvictionCandidate) (k : Nat) (pred : NodeEvictionCandidate → Bool)
    (hStrict : isBoundaryStrict xs cmp k = true)
    (s2 : List NodeEvictionCandidate)
    (hPerm : List.Perm s2 xs)
    (hSorted2 : List.Pairwise (fun a b => cmp b a = false) s2) :
    let e2 := min k s2.length
    let keep2 := s2.length - e2
    List.Perm (eraseLastKElements xs cmp k pred)
      (s2.take keep2 ++ (s2.drop keep2).filter (fun n => !pred n)) := by
  intro e2 keep2
  let s1 := mergeSort cmp xs
  have hSorted1 : List.Pairwise (fun a b => cmp b a = false) s1 := mergeSort_sorted hSwo xs
  have hPerm12 : List.Perm s1 s2 := (mergeSort_perm cmp xs).trans hPerm.symm
  have hLen12 : s1.length = s2.length := hPerm12.length_eq
  let e1 := min k s1.length
  let keep1 := s1.length - e1
  have he : e1 = e2 := by simp [e1, e2, hLen12]
  have hkeep : keep1 = keep2 := by simp [keep1, keep2, hLen12, he]
  have hres1 : eraseLastKElements xs cmp k pred =
      s1.take keep1 ++ (s1.drop keep1).filter (fun n => !pred n) := rfl
  rw [hres1]
  by_cases hk0 : keep1 = 0
  · have hk20 : keep2 = 0 := by omega
    simp only [hk0, hk20, List.take_zero, List.drop_zero, List.nil_append]
    exact hPerm12.filter (fun n => !pred n)
  · by_cases he0 : e1 = 0
    · have he20 : e2 = 0 := by omega
      have hk1l : keep1 = s1.length := by omega
      have hk2l : keep2 = s2.length := by omega
      simp only [hk1l, hk2l, List.take_length, List.drop_length, List.filter_nil, List.append_nil]
      exact hPerm12
    · have hk1_pos : 0 < keep1 := by omega
      have hk1_lt : keep1 < s1.length := by omega
      have hcmp_ab : cmp s1[keep1 - 1] s1[keep1] = true := by
        unfold isBoundaryStrict at hStrict
        dsimp only at hStrict
        have hcond : ((s1.length - min k s1.length == 0) || (min k s1.length == 0)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨Nat.ne_of_gt hk1_pos, he0⟩
        change (if ((s1.length - min k s1.length == 0) || (min k s1.length == 0)) = true then true
          else match s1[keep1 - 1]?, s1[keep1]? with | some a, some b => cmp a b | _, _ => true) = true at hStrict
        rw [hcond] at hStrict
        simp only [Bool.false_eq_true, ↓reduceIte] at hStrict
        have hget1 : s1[keep1 - 1]? = some s1[keep1 - 1] :=
          List.getElem?_eq_getElem (by omega)
        have hget2 : s1[keep1]? = some s1[keep1] :=
          List.getElem?_eq_getElem hk1_lt
        rw [hget1, hget2] at hStrict
        exact hStrict
      have ⟨ht1, hd1⟩ := pairwise_take_drop_partition hSwo hSorted1 hk1_pos hk1_lt hcmp_ab
      let piv := s1[keep1]
      have hSepPiv : ∀ a b, (!cmp a piv) = false → (!cmp b piv) = true → cmp a b = true := by
        intro a b ha hb
        simp only [Bool.not_eq_false', Bool.not_eq_true'] at ha hb
        cases hab : cmp a b
        · have hbad : cmp a piv = false := hSwo.trans_incomp a b piv hab hb
          rw [ha] at hbad; cases hbad
        · rfl
      have hsplit2 : s2 = s2.filter (fun x => cmp x piv) ++ s2.filter (fun x => !cmp x piv) := by
        have hs := pairwise_split_by_pred hSepPiv hSorted2
        simpa [Bool.not_not] using hs
      have hfl_eq : (s2.filter (fun x => cmp x piv)).length = keep2 := by
        have h1 := (hPerm12.filter (fun x => cmp x piv)).length_eq
        rw [← ht1, List.length_take] at h1
        omega
      have ht2 : s2.take keep2 = s2.filter (fun x => cmp x piv) := by
        have h1 := congrArg (List.take keep2) hsplit2
        rw [List.take_append_of_le_length (by omega), show keep2 = (s2.filter (fun x => cmp x piv)).length from hfl_eq.symm,
          List.take_length] at h1
        rw [← hfl_eq]
        exact h1
      have hd2 : s2.drop keep2 = s2.filter (fun x => !cmp x piv) := by
        have h1 := congrArg (List.drop keep2) hsplit2
        rw [List.drop_append_of_le_length (by omega), show keep2 = (s2.filter (fun x => cmp x piv)).length from hfl_eq.symm,
          List.drop_length, List.nil_append] at h1
        rw [← hfl_eq]
        exact h1
      rw [ht1, hd1, ht2, hd2]
      exact (hPerm12.filter _).append ((hPerm12.filter _).filter _)

theorem eraseLastKElements_boundary_strict_perm
    {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp)
    {xs ys : List NodeEvictionCandidate} (hPerm : List.Perm xs ys)
    (k : Nat) (pred : NodeEvictionCandidate → Bool)
    (hStrict : isBoundaryStrict xs cmp k = true) :
    List.Perm (eraseLastKElements xs cmp k pred) (eraseLastKElements ys cmp k pred) :=
  boundary_strict_any_sort_perm hSwo xs k pred hStrict
    (mergeSort cmp ys) ((mergeSort_perm cmp ys).trans hPerm.symm) (mergeSort_sorted hSwo ys)

theorem protectByNetPassWithCost_inv
    (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt perNet : Nat) (protAny : Bool)
    (hnp : numProtected ≤ maxProt)
    (hstep : (perNet = 1 ∧ numProtected < maxProt) ∨
      numProtected + (nets.filter (fun n => n.count > 0)).length * perNet ≤ maxProt) :
    let r := protectByNetPassWithCost nets cs numProtected maxProt perNet protAny
    r.2.2.1 + r.2.1.length = numProtected + cs.length ∧
    r.2.2.1 ≤ maxProt ∧
    numProtected ≤ r.2.2.1 ∧
    (r.2.2.2.1 = true → protAny = true ∨ numProtected < r.2.2.1) ∧
    (∀ c ∈ r.2.1, c ∈ cs) ∧
    r.1.length = nets.length := by
  induction nets generalizing cs numProtected protAny with
  | nil =>
    simp [protectByNetPassWithCost, hnp]
  | cons n rest ih =>
    unfold protectByNetPassWithCost
    dsimp only
    by_cases h0 : n.count = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hstep' : (perNet = 1 ∧ numProtected < maxProt) ∨
          numProtected + (rest.filter (fun n => n.count > 0)).length * perNet ≤ maxProt := by
        rcases hstep with h1 | h2
        · exact Or.inl h1
        · right
          simp only [List.filter_cons, h0, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
            ↓reduceIte] at h2
          exact h2
      have hih := ih cs numProtected protAny hnp hstep'
      simpa using hih
    · have hne : (n.count == 0) = false := by simp [h0]
      have hpos : decide (n.count > 0) = true := by simp; omega
      have hfilt_cons : ((n :: rest).filter (fun n => n.count > 0)).length =
          (rest.filter (fun n => n.count > 0)).length + 1 := by
        simp [hpos]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hle1 : (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
        (matchesNet n)).1.length ≤ cs.length := eraseLastKElements_length_le cs _ _ _
      have hge1 : cs.length - min perNet cs.length ≤
        (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
          (matchesNet n)).1.length := eraseLastKElements_length_ge cs _ _ _
      have hmem1 : ∀ c ∈ (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
        (matchesNet n)).1, c ∈ cs := fun c hc => eraseLastKElements_mem cs _ _ _ hc
      by_cases hgt : cs.length > (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
        (matchesNet n)).1.length
      · simp only [hgt, ↓reduceIte]
        have hdelta_le : cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
          (matchesNet n)).1.length ≤ perNet := by omega
        by_cases hreach : numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
          (matchesNet n)).1.length) ≥ maxProt
        · simp only [hreach, ↓reduceIte]
          have hnp1_le : numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
            (matchesNet n)).1.length) ≤ maxProt := by
            rcases hstep with ⟨h1, hlt⟩ | h2
            · omega
            · rw [hfilt_cons] at h2
              have : ((rest.filter (fun n => n.count > 0)).length + 1) * perNet =
                  (rest.filter (fun n => n.count > 0)).length * perNet + perNet := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
          refine ⟨by omega, hnp1_le, by omega, fun _ => Or.inr (by omega), hmem1, trivial⟩
        · simp only [hreach, ↓reduceIte]
          have hnp1 : numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
            (matchesNet n)).1.length) ≤ maxProt := by omega
          have hstep' : (perNet = 1 ∧ numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
              (matchesNet n)).1.length) < maxProt) ∨
              numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
                (matchesNet n)).1.length) +
                (rest.filter (fun n => n.count > 0)).length * perNet ≤ maxProt := by
            rcases hstep with ⟨h1, _⟩ | h2
            · exact Or.inl ⟨h1, by omega⟩
            · right
              rw [hfilt_cons] at h2
              have : ((rest.filter (fun n => n.count > 0)).length + 1) * perNet =
                  (rest.filter (fun n => n.count > 0)).length * perNet + perNet := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
          have hih := ih (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
            (matchesNet n)).1 (numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
            (matchesNet n)).1.length)) true hnp1 hstep'
          rcases hih with ⟨ha, hb, hc, _, he, hf⟩
          refine ⟨by omega, hb, by omega, fun _ => Or.inr (by omega),
            fun c hc' => hmem1 c (he c hc'), by simp [hf]⟩
      · simp only [hgt, ↓reduceIte]
        have heq1 : (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
          (matchesNet n)).1.length = cs.length := by omega
        have hstep' : (perNet = 1 ∧ numProtected < maxProt) ∨
            numProtected + (rest.filter (fun n => n.count > 0)).length * perNet ≤ maxProt := by
          rcases hstep with h1 | h2
          · exact Or.inl h1
          · right
            rw [hfilt_cons] at h2
            have : (rest.filter (fun n => n.count > 0)).length * perNet ≤
                ((rest.filter (fun n => n.count > 0)).length + 1) * perNet :=
              Nat.mul_le_mul_right perNet (Nat.le_succ _)
            omega
        have hih := ih (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet
          (matchesNet n)).1 numProtected protAny hnp hstep'
        rcases hih with ⟨ha, hb, hc, hd, he, hf⟩
        refine ⟨by omega, hb, hc, hd, fun c hc' => hmem1 c (he c hc'), by simp [hf]⟩

theorem protectByNetLoopWithCost_inv
    (fuel : Nat) (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt : Nat) (hnp : numProtected ≤ maxProt) :
    let r := protectByNetLoopWithCost fuel nets cs numProtected maxProt
    r.2.1 + r.1.length = numProtected + cs.length ∧
    r.2.1 ≤ maxProt ∧
    (∀ c ∈ r.1, c ∈ cs) := by
  induction fuel generalizing nets cs numProtected with
  | zero =>
    simp [protectByNetLoopWithCost, hnp]
  | succ fuel' ih =>
    unfold protectByNetLoopWithCost
    dsimp only
    by_cases hdone : numProtected ≥ maxProt
    · simp only [hdone, ↓reduceIte]
      exact ⟨trivial, hnp, fun _ h => h⟩
    · simp only [hdone, ↓reduceIte]
      let numNets := (nets.filter (fun n => n.count > 0)).length
      by_cases hnn0 : numNets = 0
      · have hnn_eq : (nets.filter (fun n => n.count > 0)).length = 0 := hnn0
        simp only [hnn_eq, beq_self_eq_true, ↓reduceIte]
        exact ⟨trivial, hnp, fun _ h => h⟩
      · have hnn_ne : ((nets.filter (fun n => n.count > 0)).length == 0) = false := by
          change (numNets == 0) = false; simp [hnn0]
        simp only [hnn_ne, Bool.false_eq_true, ↓reduceIte]
        let perNet := max ((maxProt - numProtected) / numNets) 1
        have hstep : (perNet = 1 ∧ numProtected < maxProt) ∨ numProtected + numNets * perNet ≤ maxProt := by
          by_cases hdiv : (maxProt - numProtected) / numNets ≤ 1
          · left; exact ⟨by omega, by omega⟩
          · right
            have hper : perNet = (maxProt - numProtected) / numNets := by omega
            rw [hper]
            have hmul : numNets * ((maxProt - numProtected) / numNets) ≤ maxProt - numProtected :=
              Nat.mul_div_le (maxProt - numProtected) numNets
            omega
        have hpass := protectByNetPassWithCost_inv nets cs numProtected maxProt perNet false hnp hstep
        rcases hpass with ⟨ha, hb, _, _, he, _⟩
        by_cases hbreak : (!(protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.1 ||
            (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 >= maxProt) = true
        · simp only [perNet, numNets] at hbreak
          simp only [hbreak, ↓reduceIte]
          exact ⟨ha, hb, he⟩
        · simp only [perNet, numNets] at hbreak
          simp only [hbreak, Bool.false_eq_true, ↓reduceIte]
          have hih := ih (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
            (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
            (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 hb
          rcases hih with ⟨ia, ib, ie⟩
          dsimp only [perNet, numNets] at ha hb ia ib ⊢
          exact ⟨by omega, ib, fun c hc' => he c (ie c hc')⟩

theorem protectEvictionCandidatesByRatio_length (cs : List NodeEvictionCandidate) :
    (protectEvictionCandidatesByRatio cs).length = cs.length - cs.length / 2 := by
  unfold protectEvictionCandidatesByRatio protectEvictionCandidatesByRatioWithCost
  dsimp only
  let nets := mergeSort (fun a b => a.count < b.count)
    (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length }))
  have hloop := protectByNetLoopWithCost_inv (cs.length / 2 / 2) nets cs 0 (cs.length / 2 / 2)
    (Nat.zero_le _)
  rcases hloop with ⟨hsum, hle, _⟩
  let lres := protectByNetLoopWithCost (cs.length / 2 / 2) nets cs 0 (cs.length / 2 / 2)
  have hfinal := eraseLastKElements_length_true lres.1 reverseCompareNodeTimeConnected
    (cs.length / 2 - lres.2.1)
  have hres_eq : (eraseLastKElementsWithCost lres.1 reverseCompareNodeTimeConnected
      (cs.length / 2 - lres.2.1)).1 =
      eraseLastKElements lres.1 reverseCompareNodeTimeConnected (cs.length / 2 - lres.2.1)
        (fun _ => true) := rfl
  rw [hres_eq, hfinal]
  dsimp only [lres, nets] at hsum hle ⊢
  omega

theorem protectEvictionCandidatesByRatio_mem (cs : List NodeEvictionCandidate)
    {c : NodeEvictionCandidate} (hc : c ∈ protectEvictionCandidatesByRatio cs) : c ∈ cs := by
  unfold protectEvictionCandidatesByRatio protectEvictionCandidatesByRatioWithCost at hc
  dsimp only at hc
  let nets := mergeSort (fun a b => a.count < b.count)
    (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length }))
  have hloop := protectByNetLoopWithCost_inv (cs.length / 2 / 2) nets cs 0 (cs.length / 2 / 2)
    (Nat.zero_le _)
  have hc1 := eraseLastKElements_mem _ _ _ _ hc
  exact hloop.2.2 c hc1

theorem protectEvictionCandidatesByRatio_sorted (cs : List NodeEvictionCandidate) :
    List.Pairwise (fun a b => b.m_connected ≤ a.m_connected)
      (protectEvictionCandidatesByRatio cs) := by
  unfold protectEvictionCandidatesByRatio protectEvictionCandidatesByRatioWithCost
  dsimp only
  have hs := eraseLastKElements_sorted swo_reverseCompareNodeTimeConnected
    (protectByNetLoopWithCost (cs.length / 2 / 2)
      (mergeSort (fun a b => a.count < b.count)
        (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length })))
      cs 0 (cs.length / 2 / 2)).1
    (cs.length / 2 - (protectByNetLoopWithCost (cs.length / 2 / 2)
      (mergeSort (fun a b => a.count < b.count)
        (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length })))
      cs 0 (cs.length / 2 / 2)).2.1)
    (fun _ => true)
  refine hs.imp ?_
  intro a b h
  simp only [reverseCompareNodeTimeConnected, decide_eq_false_iff_not] at h
  omega

def activeCount (nets : List DisadvantagedNet) : Nat :=
  (nets.filter (fun n => n.count > 0)).length

theorem activeCount_le_length (nets : List DisadvantagedNet) :
    activeCount nets ≤ nets.length :=
  List.length_filter_le _ _

theorem decayPassesAux_eq : ∀ fuel1 fuel2 r, r ≤ fuel1 → r ≤ fuel2 →
    decayPassesAux fuel1 r = decayPassesAux fuel2 r
  | 0, fuel2, r, h1, _ => by
    have hr : r = 0 := by omega
    subst hr
    cases fuel2 <;> simp [decayPassesAux]
  | fuel1 + 1, 0, r, _, h2 => by
    have hr : r = 0 := by omega
    subst hr
    simp [decayPassesAux]
  | fuel1 + 1, fuel2 + 1, r, h1, h2 => by
    unfold decayPassesAux
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]
      have hrec := decayPassesAux_eq fuel1 fuel2 (r - max (r / DISADVANTAGED_NET_COUNT) 1)
        (by unfold DISADVANTAGED_NET_COUNT; omega) (by unfold DISADVANTAGED_NET_COUNT; omega)
      omega

theorem decayPasses_zero : decayPasses 0 = 0 := rfl

theorem decayPasses_pos {r : Nat} (h : 0 < r) :
    decayPasses r = 1 + decayPasses (r - max (r / DISADVANTAGED_NET_COUNT) 1) := by
  unfold decayPasses
  cases r with
  | zero => omega
  | succ k =>
    have hstep : decayPassesAux (k + 1) (k + 1) =
        1 + decayPassesAux k ((k + 1) - max ((k + 1) / DISADVANTAGED_NET_COUNT) 1) := by
      rw [decayPassesAux]
      simp
    have heq := decayPassesAux_eq k ((k + 1) - max ((k + 1) / DISADVANTAGED_NET_COUNT) 1)
      ((k + 1) - max ((k + 1) / DISADVANTAGED_NET_COUNT) 1)
      (by unfold DISADVANTAGED_NET_COUNT; omega) (Nat.le_refl _)
    omega

theorem decayStep_mono {a b : Nat} (h : a ≤ b) :
    a - max (a / DISADVANTAGED_NET_COUNT) 1 ≤ b - max (b / DISADVANTAGED_NET_COUNT) 1 := by
  unfold DISADVANTAGED_NET_COUNT
  omega

theorem decayPasses_mono : ∀ {a b : Nat}, a ≤ b → decayPasses a ≤ decayPasses b := by
  intro a b
  refine Nat.strongRecOn (motive := fun k => ∀ a, a ≤ k → decayPasses a ≤ decayPasses k) b ?_ a
  intro k ih a hle
  by_cases ha : a = 0
  · subst ha; rw [decayPasses_zero]; exact Nat.zero_le _
  · have ha_pos : 0 < a := by omega
    have hk_pos : 0 < k := by omega
    rw [decayPasses_pos ha_pos, decayPasses_pos hk_pos]
    have hstep := ih (k - max (k / DISADVANTAGED_NET_COUNT) 1) (by unfold DISADVANTAGED_NET_COUNT; omega)
      (a - max (a / DISADVANTAGED_NET_COUNT) 1) (decayStep_mono hle)
    omega

theorem decayPasses_ge_one {r : Nat} (h : 1 ≤ r) : 1 ≤ decayPasses r := by
  rw [decayPasses_pos (by omega)]
  omega

theorem decayPasses_ge_two {r : Nat} (h : 2 ≤ r) : 2 ≤ decayPasses r := by
  rw [decayPasses_pos (by omega)]
  have hsub : 1 ≤ r - max (r / DISADVANTAGED_NET_COUNT) 1 := by
    unfold DISADVANTAGED_NET_COUNT; omega
  have h1 := decayPasses_ge_one hsub
  omega

theorem decayPasses_le_log : ∀ r : Nat, decayPasses r ≤ 3 * ceilLog2 r + 1 := by
  intro r
  refine Nat.strongRecOn (motive := fun n => decayPasses n ≤ 3 * ceilLog2 n + 1) r ?_
  intro n ih
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | k + 8 =>
    have hn : k + 8 ≥ 8 := by omega
    let m := k + 8
    have h1_pos : 0 < m := by omega
    let n1 := m - max (m / DISADVANTAGED_NET_COUNT) 1
    have hn1_pos : 0 < n1 := by dsimp [n1, m, DISADVANTAGED_NET_COUNT]; omega
    let n2 := n1 - max (n1 / DISADVANTAGED_NET_COUNT) 1
    have hn2_pos : 0 < n2 := by dsimp [n2, n1, m, DISADVANTAGED_NET_COUNT]; omega
    let n3 := n2 - max (n2 / DISADVANTAGED_NET_COUNT) 1
    have hn3_le : n3 ≤ (m + 1) / 2 := by
      dsimp [n3, n2, n1, m, DISADVANTAGED_NET_COUNT]
      omega
    have hstep1 : decayPasses m = 1 + decayPasses n1 := decayPasses_pos h1_pos
    have hstep2 : decayPasses n1 = 1 + decayPasses n2 := decayPasses_pos hn1_pos
    have hstep3 : decayPasses n2 = 1 + decayPasses n3 := decayPasses_pos hn2_pos
    have hmono : decayPasses n3 ≤ decayPasses ((m + 1) / 2) := decayPasses_mono hn3_le
    have hih := ih ((m + 1) / 2) (by dsimp [m]; omega)
    have hlog := ceilLog2_gt_one (n := m) (by dsimp [m]; omega)
    change decayPasses m ≤ 3 * ceilLog2 m + 1
    omega

theorem decayPasses_47 : decayPasses (MAX_INBOUND_CONNECTIONS / 4) = 14 := by decide

theorem decayPasses_500 : decayPasses (MAX_STRESS_PEERS / 4) = 23 := by decide

theorem maxDisadvantagedSorts_mono {a b : Nat} (h : a ≤ b) :
    maxDisadvantagedSorts a ≤ maxDisadvantagedSorts b := by
  unfold maxDisadvantagedSorts
  exact Nat.mul_le_mul_left _ (decayPasses_mono (by omega))

theorem maxEvictionSorts_mono {a b : Nat} (h : a ≤ b) :
    maxEvictionSorts a ≤ maxEvictionSorts b := by
  unfold maxEvictionSorts
  exact Nat.add_le_add_left (maxDisadvantagedSorts_mono h) _

theorem maxScanSlope_mono {a b : Nat} (h : a ≤ b) :
    maxScanSlope a ≤ maxScanSlope b := by
  unfold maxScanSlope
  exact Nat.add_le_add_left (maxDisadvantagedSorts_mono h) _

theorem maxEvictionSorts_le_log (n : Nat) :
    maxEvictionSorts n ≤ 12 * ceilLog2 (n / 4) + 11 := by
  unfold maxEvictionSorts maxDisadvantagedSorts FIXED_EVICTION_SORTS DISADVANTAGED_NET_COUNT
  have h := decayPasses_le_log (n / 4)
  omega

theorem filter_empty_of_subset {α : Type} {p : α → Bool} {l1 l2 : List α}
    (hSub : ∀ x ∈ l1, x ∈ l2) (hEmpty : (l2.filter p).length = 0) :
    (l1.filter p).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hEmpty ⊢
  intro x hx
  exact hEmpty x (hSub x hx)

theorem protectByNetPassWithCost_unconditional
    (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt perNet : Nat) (protAny : Bool)
    (hnp : numProtected ≤ maxProt)
    (hper : 0 < perNet)
    (hstep : (perNet = 1 ∧ numProtected < maxProt) ∨
      numProtected + activeCount nets * perNet ≤ maxProt) :
    let r := protectByNetPassWithCost nets cs numProtected maxProt perNet protAny
    r.2.2.2.2.sorts ≤ activeCount nets ∧
    r.2.2.2.2.comparisons ≤ r.2.2.2.2.sorts * (cs.length * ceilLog2 cs.length) ∧
    r.2.2.2.2.scans ≤ r.2.2.2.2.sorts * cs.length ∧
    ((∀ m ∈ nets, m.count > 0 → (cs.filter (matchesNet m)).length = 0) →
      r.2.2.2.1 = protAny) ∧
    (r.2.2.1 < maxProt → r.2.2.1 < numProtected + perNet →
      ∀ m ∈ r.1, m.count > 0 → (r.2.1.filter (matchesNet m)).length = 0) := by
  induction nets generalizing cs numProtected protAny with
  | nil =>
    simp [protectByNetPassWithCost, EvictionCost.zero, activeCount]
  | cons n rest ih =>
    unfold protectByNetPassWithCost
    dsimp only
    by_cases h0 : n.count = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hact : activeCount (n :: rest) = activeCount rest := by
        simp [activeCount, h0]
      rw [hact] at hstep ⊢
      have hih := ih cs numProtected protAny hnp hstep
      rcases hih with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro hall
        exact h4 (fun m hm => hall m (List.mem_cons_of_mem n hm))
      · intro hlt hsmall m hm hmpos
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · exact h5 hlt hsmall m hm' hmpos
    · have hne : (n.count == 0) = false := by simp [h0]
      have hpos : decide (n.count > 0) = true := by simp; omega
      have hact : activeCount (n :: rest) = activeCount rest + 1 := by
        simp [activeCount, hpos]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hSep := compareNodeNetworkTime_separates_matchesNet n
      have hexact := eraseLastKElements_separated_exact cs
        (swo_compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n) hSep
      rcases hexact with ⟨hlen1, hfp1, _⟩
      let step := eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)
      have hcs1_eq : step.1 = eraseLastKElements cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n) := rfl
      have hlen_cs1 : step.1.length ≤ cs.length := eraseLastKElements_length_le cs _ _ _
      have hmem1 : ∀ c ∈ step.1, c ∈ cs := fun c hc => eraseLastKElements_mem cs _ _ _ hc
      have hdelta_eq : cs.length - step.1.length = min perNet (cs.filter (matchesNet n)).length := by
        have hfl_le : (cs.filter (matchesNet n)).length ≤ cs.length := List.length_filter_le _ _
        rw [hcs1_eq, hlen1]
        omega
      have hcStep_sorts : step.2.sorts = 1 := rfl
      have hcStep_cmp : step.2.comparisons ≤ cs.length * ceilLog2 cs.length :=
        mergeSortWithCost_cost_le _ cs
      have hcStep_scans : step.2.scans = cs.length := by
        dsimp only [step, eraseLastKElementsWithCost]
        exact mergeSortWithCost_length _ cs
      have hmul_mono : step.1.length * ceilLog2 step.1.length ≤ cs.length * ceilLog2 cs.length :=
        Nat.mul_le_mul hlen_cs1 (ceilLog2_mono hlen_cs1)
      by_cases hgt : cs.length > step.1.length
      · have hgt' : cs.length > (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).1.length := hgt
        simp only [hgt', ↓reduceIte]
        have hdelta_pos : 0 < cs.length - step.1.length := by omega
        have hdelta_le : cs.length - step.1.length ≤ perNet := by omega
        by_cases hreach : numProtected + (cs.length - step.1.length) ≥ maxProt
        · have hreach' : numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).1.length) ≥ maxProt := hreach
          simp only [hreach', ↓reduceIte]
          refine ⟨by rw [hact]; change step.2.sorts ≤ activeCount rest + 1; rw [hcStep_sorts]; omega,
            by change step.2.comparisons ≤ step.2.sorts * (cs.length * ceilLog2 cs.length); rw [hcStep_sorts, Nat.one_mul]; exact hcStep_cmp,
            by change step.2.scans ≤ step.2.sorts * cs.length; rw [hcStep_sorts, Nat.one_mul, hcStep_scans]; exact Nat.le_refl _,
            ?_, fun hlt _ => False.elim (by dsimp only [step] at hreach; omega)⟩
          intro hall
          have h0n := hall n (List.mem_cons_self ..) (by omega)
          omega
        · have hreach' : ¬ (numProtected + (cs.length - (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).1.length) ≥ maxProt) := hreach
          simp only [hreach', ↓reduceIte]
          let numProtected1 := numProtected + (cs.length - step.1.length)
          have hnp1 : numProtected1 ≤ maxProt := by omega
          have hstep1 : (perNet = 1 ∧ numProtected1 < maxProt) ∨
              numProtected1 + activeCount rest * perNet ≤ maxProt := by
            rcases hstep with ⟨h1, _⟩ | h2
            · exact Or.inl ⟨h1, by omega⟩
            · right
              rw [hact, Nat.add_mul, Nat.one_mul] at h2
              omega
          have hih := ih step.1 numProtected1 true hnp1 hstep1
          have hinv_rest := protectByNetPassWithCost_inv rest step.1 numProtected1 maxProt perNet true hnp1
            (by simpa [activeCount] using hstep1)
          rcases hih with ⟨i1, i2, i3, _, i5⟩
          let rRest := protectByNetPassWithCost rest step.1 numProtected1 maxProt perNet true
          have hcmp_add : (EvictionCost.add step.2 rRest.2.2.2.2).comparisons ≤
              (EvictionCost.add step.2 rRest.2.2.2.2).sorts * (cs.length * ceilLog2 cs.length) := by
            simp only [EvictionCost.add, hcStep_sorts]
            have hi := Nat.le_trans i2 (Nat.mul_le_mul_left _ hmul_mono)
            rw [Nat.add_mul, Nat.one_mul]
            dsimp only [rRest] at hi ⊢
            omega
          have hscans_add : (EvictionCost.add step.2 rRest.2.2.2.2).scans ≤
              (EvictionCost.add step.2 rRest.2.2.2.2).sorts * cs.length := by
            simp only [EvictionCost.add, hcStep_sorts, hcStep_scans]
            have hi := Nat.le_trans i3 (Nat.mul_le_mul_left _ hlen_cs1)
            rw [Nat.add_mul, Nat.one_mul]
            dsimp only [rRest] at hi ⊢
            omega
          refine ⟨?_, hcmp_add, hscans_add, ?_, ?_⟩
          · change (EvictionCost.add step.2 rRest.2.2.2.2).sorts ≤ activeCount (n :: rest)
            simp only [EvictionCost.add, hcStep_sorts, hact]
            dsimp only [rRest] at i1 ⊢
            omega
          · intro hall
            have h0n := hall n (List.mem_cons_self ..) (by omega)
            omega
          · intro hlt hsmall m hm hmpos
            rcases List.mem_cons.mp hm with rfl | hm'
            · have hnp_mono : numProtected1 ≤ rRest.2.2.1 := hinv_rest.2.2.1
              have hdelta_lt : cs.length - step.1.length < perNet := by
                dsimp only [rRest, numProtected1, step] at hnp_mono hsmall ⊢
                omega
              have hfp_zero : (step.1.filter (matchesNet n)).length = 0 := by
                rw [hcs1_eq, hfp1]
                omega
              have hmatch_eq : matchesNet { n with count := n.count - (cs.length - step.1.length) } = matchesNet n := rfl
              rw [hmatch_eq]
              exact filter_empty_of_subset hinv_rest.2.2.2.2.1 hfp_zero
            · exact i5 hlt (by dsimp only [numProtected1, step] at hsmall ⊢; omega) m hm' hmpos
      · have hgt' : ¬ (cs.length > (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).1.length) := hgt
        simp only [hgt', ↓reduceIte]
        have heq_len : step.1.length = cs.length := by omega
        have hfp_zero : (cs.filter (matchesNet n)).length = 0 := by omega
        have hstep1 : (perNet = 1 ∧ numProtected < maxProt) ∨
            numProtected + activeCount rest * perNet ≤ maxProt := by
          rcases hstep with h1 | h2
          · exact Or.inl h1
          · right
            rw [hact, Nat.add_mul, Nat.one_mul] at h2
            omega
        have hih := ih step.1 numProtected protAny hnp hstep1
        have hinv_rest := protectByNetPassWithCost_inv rest step.1 numProtected maxProt perNet protAny hnp
          (by simpa [activeCount] using hstep1)
        rcases hih with ⟨i1, i2, i3, i4, i5⟩
        let rRest := protectByNetPassWithCost rest step.1 numProtected maxProt perNet protAny
        have hcmp_add : (EvictionCost.add step.2 rRest.2.2.2.2).comparisons ≤
            (EvictionCost.add step.2 rRest.2.2.2.2).sorts * (cs.length * ceilLog2 cs.length) := by
          simp only [EvictionCost.add, hcStep_sorts]
          have hi := Nat.le_trans i2 (Nat.mul_le_mul_left _ hmul_mono)
          rw [Nat.add_mul, Nat.one_mul]
          dsimp only [rRest] at hi ⊢
          omega
        have hscans_add : (EvictionCost.add step.2 rRest.2.2.2.2).scans ≤
            (EvictionCost.add step.2 rRest.2.2.2.2).sorts * cs.length := by
          simp only [EvictionCost.add, hcStep_sorts, hcStep_scans]
          have hi := Nat.le_trans i3 (Nat.mul_le_mul_left _ hlen_cs1)
          rw [Nat.add_mul, Nat.one_mul]
          dsimp only [rRest] at hi ⊢
          omega
        refine ⟨?_, hcmp_add, hscans_add, ?_, ?_⟩
        · change (EvictionCost.add step.2 rRest.2.2.2.2).sorts ≤ activeCount (n :: rest)
          simp only [EvictionCost.add, hcStep_sorts, hact]
          dsimp only [rRest] at i1 ⊢
          omega
        · intro hall
          exact i4 (fun m hm hmpos => filter_empty_of_subset hmem1 (hall m (List.mem_cons_of_mem n hm) hmpos))
        · intro hlt hsmall m hm hmpos
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact filter_empty_of_subset (fun c hc => hmem1 c (hinv_rest.2.2.2.2.1 c hc)) hfp_zero
          · exact i5 hlt hsmall m hm' hmpos

theorem protectByNetLoopWithCost_empty_cost
    (fuel : Nat) (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt : Nat)
    (hLen : nets.length ≤ DISADVANTAGED_NET_COUNT)
    (hnp : numProtected ≤ maxProt)
    (hEmpty : ∀ m ∈ nets, m.count > 0 → (cs.filter (matchesNet m)).length = 0) :
    let r := protectByNetLoopWithCost fuel nets cs numProtected maxProt
    r.2.2.sorts ≤ DISADVANTAGED_NET_COUNT ∧
    r.2.2.comparisons ≤ r.2.2.sorts * (cs.length * ceilLog2 cs.length) ∧
    r.2.2.scans ≤ r.2.2.sorts * cs.length := by
  cases fuel with
  | zero =>
    simp [protectByNetLoopWithCost, EvictionCost.zero]
  | succ fuel' =>
    unfold protectByNetLoopWithCost
    dsimp only
    by_cases hdone : numProtected ≥ maxProt
    · simp only [hdone, ↓reduceIte, EvictionCost.zero]
      exact ⟨Nat.zero_le _, by simp, by simp⟩
    · simp only [hdone, ↓reduceIte]
      let m := activeCount nets
      by_cases hm0 : m = 0
      · have hzero : (nets.filter (fun n => n.count > 0)).length = 0 := hm0
        simp only [hzero, beq_self_eq_true, ↓reduceIte, EvictionCost.zero]
        exact ⟨Nat.zero_le _, by simp, by simp⟩
      · have hmne : ((nets.filter (fun n => n.count > 0)).length == 0) = false := by
          change (m == 0) = false; simp [hm0]
        simp only [hmne, Bool.false_eq_true, ↓reduceIte]
        let perNet := max ((maxProt - numProtected) / m) 1
        have hstep : (perNet = 1 ∧ numProtected < maxProt) ∨ numProtected + activeCount nets * perNet ≤ maxProt := by
          by_cases hdiv : (maxProt - numProtected) / m ≤ 1
          · left; exact ⟨by omega, by omega⟩
          · right
            have hper : perNet = (maxProt - numProtected) / m := by omega
            change numProtected + m * perNet ≤ maxProt
            rw [hper]
            have hmul : m * ((maxProt - numProtected) / m) ≤ maxProt - numProtected :=
              Nat.mul_div_le (maxProt - numProtected) m
            omega
        have hpass := protectByNetPassWithCost_unconditional nets cs numProtected maxProt perNet false
          hnp (by omega) hstep
        rcases hpass with ⟨pSorts, pCmp, pScans, pEmpty, _⟩
        have hprotFalse : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.1 = false :=
          pEmpty hEmpty
        have hbreak : (!(protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.1 ||
            (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 >= maxProt) = true := by
          simp [hprotFalse]
        simp only [perNet, m, activeCount] at hbreak
        simp only [hbreak, ↓reduceIte]
        have hm_le : activeCount nets ≤ DISADVANTAGED_NET_COUNT :=
          Nat.le_trans (activeCount_le_length nets) hLen
        exact ⟨Nat.le_trans pSorts hm_le, pCmp, pScans⟩

theorem protectByNetLoopWithCost_unconditional_cost
    (fuel : Nat) (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt : Nat)
    (hLen : nets.length ≤ DISADVANTAGED_NET_COUNT)
    (hnp : numProtected ≤ maxProt) :
    let r := protectByNetLoopWithCost fuel nets cs numProtected maxProt
    r.2.2.sorts ≤ DISADVANTAGED_NET_COUNT * decayPasses (maxProt - numProtected) ∧
    r.2.2.comparisons ≤ r.2.2.sorts * (cs.length * ceilLog2 cs.length) ∧
    r.2.2.scans ≤ r.2.2.sorts * cs.length := by
  induction fuel generalizing nets cs numProtected with
  | zero =>
    simp [protectByNetLoopWithCost, EvictionCost.zero]
  | succ fuel' ih =>
    unfold protectByNetLoopWithCost
    dsimp only
    by_cases hdone : numProtected ≥ maxProt
    · simp only [hdone, ↓reduceIte, EvictionCost.zero]
      exact ⟨Nat.zero_le _, by simp, by simp⟩
    · simp only [hdone, ↓reduceIte]
      let m := activeCount nets
      have hm_le : m ≤ DISADVANTAGED_NET_COUNT := Nat.le_trans (activeCount_le_length nets) hLen
      by_cases hm0 : m = 0
      · have hzero : (nets.filter (fun n => n.count > 0)).length = 0 := hm0
        simp only [hzero, beq_self_eq_true, ↓reduceIte, EvictionCost.zero]
        exact ⟨Nat.zero_le _, by simp, by simp⟩
      · have hmne : ((nets.filter (fun n => n.count > 0)).length == 0) = false := by
          change (m == 0) = false; simp [hm0]
        simp only [hmne, Bool.false_eq_true, ↓reduceIte]
        let perNet := max ((maxProt - numProtected) / m) 1
        have hstep : (perNet = 1 ∧ numProtected < maxProt) ∨ numProtected + activeCount nets * perNet ≤ maxProt := by
          by_cases hdiv : (maxProt - numProtected) / m ≤ 1
          · left; exact ⟨by omega, by omega⟩
          · right
            have hper : perNet = (maxProt - numProtected) / m := by omega
            change numProtected + m * perNet ≤ maxProt
            rw [hper]
            have hmul : m * ((maxProt - numProtected) / m) ≤ maxProt - numProtected :=
              Nat.mul_div_le (maxProt - numProtected) m
            omega
        have hpass := protectByNetPassWithCost_unconditional nets cs numProtected maxProt perNet false
          hnp (by omega) hstep
        have hinv := protectByNetPassWithCost_inv nets cs numProtected maxProt perNet false hnp
          (by simpa [activeCount] using hstep)
        rcases hpass with ⟨pSorts, pCmp, pScans, _, pDrop⟩
        have hlen_le : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1.length ≤ cs.length := by
          have := hinv.1; have := hinv.2.2.1; omega
        have hnets_len' : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1.length ≤
            DISADVANTAGED_NET_COUNT := by
          rw [hinv.2.2.2.2.2]; exact hLen
        have hrem_pos : 1 ≤ maxProt - numProtected := by omega
        by_cases hbreak : (!(protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.1 ||
            (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 >= maxProt) = true
        · have hbreak' := hbreak
          simp only [perNet, m, activeCount] at hbreak'
          simp only [hbreak', ↓reduceIte]
          have hd1 := decayPasses_ge_one hrem_pos
          have h4_le : DISADVANTAGED_NET_COUNT ≤ DISADVANTAGED_NET_COUNT * decayPasses (maxProt - numProtected) :=
            Nat.le_trans (by simp) (Nat.mul_le_mul_left DISADVANTAGED_NET_COUNT hd1)
          exact ⟨Nat.le_trans (Nat.le_trans pSorts hm_le) h4_le, pCmp, pScans⟩
        · have hbreak' := hbreak
          simp only [perNet, m, activeCount] at hbreak'
          simp only [hbreak', Bool.false_eq_true, ↓reduceIte]
          have hprotTrue : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.1 = true := by
            cases h : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.1
            · exfalso; apply hbreak; simp [h]
            · rfl
          have hlt : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 < maxProt := by
            by_cases hge : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 ≥ maxProt
            · exfalso; apply hbreak; simp [hge]
            · omega
          have hgt_np : numProtected < (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 := by
            rcases hinv.2.2.2.1 hprotTrue with h | h
            · cases h
            · exact h
          have hmul_mono : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1.length *
              ceilLog2 (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1.length ≤
              cs.length * ceilLog2 cs.length :=
            Nat.mul_le_mul hlen_le (ceilLog2_mono hlen_le)
          by_cases hbig : (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 ≥ numProtected + perNet
          · have hih := ih (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
              (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
              (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1
              hnets_len' (by omega)
            rcases hih with ⟨iSorts, iCmp, iScans⟩
            have hper_ge : max ((maxProt - numProtected) / DISADVANTAGED_NET_COUNT) 1 ≤ perNet := by
              have hdiv_ge : (maxProt - numProtected) / DISADVANTAGED_NET_COUNT ≤ (maxProt - numProtected) / m :=
                Nat.div_le_div_left hm_le (by omega)
              dsimp only [perNet]
              omega
            have hrem'_le : maxProt - (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 ≤
                (maxProt - numProtected) - max ((maxProt - numProtected) / DISADVANTAGED_NET_COUNT) 1 := by
              omega
            have hd_step : decayPasses (maxProt - numProtected) =
                1 + decayPasses ((maxProt - numProtected) - max ((maxProt - numProtected) / DISADVANTAGED_NET_COUNT) 1) :=
              decayPasses_pos (by omega)
            have hd_mono := decayPasses_mono hrem'_le
            have hcmp_tot : (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).comparisons ≤
                (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).sorts *
                  (cs.length * ceilLog2 cs.length) := by
              simp only [EvictionCost.add]
              have hi := Nat.le_trans iCmp (Nat.mul_le_mul_left _ hmul_mono)
              rw [Nat.add_mul]
              omega
            have hscans_tot : (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).scans ≤
                (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).sorts *
                  cs.length := by
              simp only [EvictionCost.add]
              have hi := Nat.le_trans iScans (Nat.mul_le_mul_left _ hlen_le)
              rw [Nat.add_mul]
              omega
            refine ⟨?_, hcmp_tot, hscans_tot⟩
            simp only [EvictionCost.add]
            rw [hd_step, Nat.mul_add, Nat.mul_one]
            have hi2 := Nat.le_trans iSorts (Nat.mul_le_mul_left DISADVANTAGED_NET_COUNT hd_mono)
            dsimp only [perNet, m, activeCount] at pSorts hm_le hi2 ⊢
            omega
          · have hEmpty' := pDrop hlt (by omega)
            have hrest := protectByNetLoopWithCost_empty_cost fuel'
              (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
              (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
              (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1
              maxProt hnets_len' (by omega) hEmpty'
            rcases hrest with ⟨iSorts, iCmp, iScans⟩
            have hd2 : 2 ≤ decayPasses (maxProt - numProtected) := decayPasses_ge_two (by omega)
            have h8_le : DISADVANTAGED_NET_COUNT + DISADVANTAGED_NET_COUNT ≤
                DISADVANTAGED_NET_COUNT * decayPasses (maxProt - numProtected) := by
              have hmul := Nat.mul_le_mul_left DISADVANTAGED_NET_COUNT hd2
              omega
            have hcmp_tot : (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).comparisons ≤
                (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).sorts *
                  (cs.length * ceilLog2 cs.length) := by
              simp only [EvictionCost.add]
              have hi := Nat.le_trans iCmp (Nat.mul_le_mul_left _ hmul_mono)
              rw [Nat.add_mul]
              omega
            have hscans_tot : (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).scans ≤
                (EvictionCost.add (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.2.2
                (protectByNetLoopWithCost fuel' (protectByNetPassWithCost nets cs numProtected maxProt perNet false).1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.1
                  (protectByNetPassWithCost nets cs numProtected maxProt perNet false).2.2.1 maxProt).2.2).sorts *
                  cs.length := by
              simp only [EvictionCost.add]
              have hi := Nat.le_trans iScans (Nat.mul_le_mul_left _ hlen_le)
              rw [Nat.add_mul]
              omega
            refine ⟨?_, hcmp_tot, hscans_tot⟩
            simp only [EvictionCost.add]
            dsimp only [perNet, m, activeCount] at pSorts hm_le iSorts h8_le ⊢
            omega

theorem protectEvictionCandidatesByRatioWithCost_cost
    (cs : List NodeEvictionCandidate) :
    let (_, cost) := protectEvictionCandidatesByRatioWithCost cs
    cost.sorts ≤ maxDisadvantagedSorts cs.length + 1 ∧
    cost.comparisons ≤ (maxDisadvantagedSorts cs.length + 1) * (cs.length * ceilLog2 cs.length) ∧
    cost.scans ≤ (5 + maxDisadvantagedSorts cs.length) * cs.length := by
  unfold protectEvictionCandidatesByRatioWithCost
  dsimp only
  let nets := mergeSort (fun a b => a.count < b.count)
    (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length }))
  have hLen4 : nets.length ≤ DISADVANTAGED_NET_COUNT := by
    dsimp only [nets]
    rw [mergeSort_length, List.length_map]
    simp [initDisadvantagedNets, DISADVANTAGED_NET_COUNT]
  have hloop_cost := protectByNetLoopWithCost_unconditional_cost (cs.length / 2 / 2) nets cs 0
    (cs.length / 2 / 2) hLen4 (Nat.zero_le _)
  have hloop_inv := protectByNetLoopWithCost_inv (cs.length / 2 / 2) nets cs 0
    (cs.length / 2 / 2) (Nat.zero_le _)
  let lres := protectByNetLoopWithCost (cs.length / 2 / 2) nets cs 0 (cs.length / 2 / 2)
  have hdiv4 : cs.length / 2 / 2 - 0 = cs.length / 4 := by omega
  have hsorts_loop : lres.2.2.sorts ≤ maxDisadvantagedSorts cs.length := by
    unfold maxDisadvantagedSorts
    have h := hloop_cost.1
    rw [hdiv4] at h
    exact h
  have hcs1_le : lres.1.length ≤ cs.length := by
    dsimp only [lres]; have := hloop_inv.1; omega
  have hcmp_uptime : (eraseLastKElementsWithCost lres.1 reverseCompareNodeTimeConnected
      (cs.length / 2 - lres.2.1)).2.comparisons ≤ cs.length * ceilLog2 cs.length := by
    unfold eraseLastKElementsWithCost
    exact Nat.le_trans (mergeSortWithCost_cost_le _ lres.1)
      (Nat.mul_le_mul hcs1_le (ceilLog2_mono hcs1_le))
  have hscans_uptime : (eraseLastKElementsWithCost lres.1 reverseCompareNodeTimeConnected
      (cs.length / 2 - lres.2.1)).2.scans ≤ cs.length := by
    unfold eraseLastKElementsWithCost
    simp only [mergeSortWithCost_length]
    exact hcs1_le
  simp only [EvictionCost.add]
  refine ⟨?_, ?_, ?_⟩
  · change 0 + (lres.2.2.sorts + 1) ≤ maxDisadvantagedSorts cs.length + 1
    omega
  · have hcmp_loop : lres.2.2.comparisons ≤ maxDisadvantagedSorts cs.length * (cs.length * ceilLog2 cs.length) :=
      Nat.le_trans hloop_cost.2.1 (Nat.mul_le_mul_right _ hsorts_loop)
    change 0 + (lres.2.2.comparisons + (eraseLastKElementsWithCost lres.1
      reverseCompareNodeTimeConnected (cs.length / 2 - lres.2.1)).2.comparisons) ≤
      (maxDisadvantagedSorts cs.length + 1) * (cs.length * ceilLog2 cs.length)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  · have hscans_loop : lres.2.2.scans ≤ maxDisadvantagedSorts cs.length * cs.length :=
      Nat.le_trans hloop_cost.2.2 (Nat.mul_le_mul_right _ hsorts_loop)
    change 4 * cs.length + (lres.2.2.scans + (eraseLastKElementsWithCost lres.1
      reverseCompareNodeTimeConnected (cs.length / 2 - lres.2.1)).2.scans) ≤
      (5 + maxDisadvantagedSorts cs.length) * cs.length
    rw [Nat.add_mul]
    omega

theorem selectNodeToEvict_eq (cs : List NodeEvictionCandidate) :
    selectNodeToEvict cs =
      if (survivingAfterProtection cs).isEmpty then none
      else selectFromGroups (applyPreferEvict (survivingAfterProtection cs)) := by
  unfold selectNodeToEvict selectNodeToEvictWithCost survivingAfterProtection
    protectEvictionCandidatesByRatio eraseLastKElements selectFromGroups
  dsimp only
  split <;> rfl

theorem selectNodeToEvict_nil : selectNodeToEvict [] = none := by
  have hlen : (survivingAfterProtection []).length = 0 := by
    unfold survivingAfterProtection
    let v2 := protectOutboundConnections (protectNoBanConnections [])
    let v3 := eraseLastKElements v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT
    let v4 := eraseLastKElements v3 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
    let v5 := eraseLastKElements v4 compareNodeTXTime PROTECT_TX_COUNT
    let v6 := eraseLastKElements v5 compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
      (fun n => !n.m_relay_txs && n.fRelevantServices)
    let v7 := eraseLastKElements v6 compareNodeBlockTime PROTECT_BLOCK_COUNT
    have h0 : v2.length = 0 := rfl
    have h3 : v3.length ≤ v2.length := eraseLastKElements_length_le _ _ _ _
    have h4 : v4.length ≤ v3.length := eraseLastKElements_length_le _ _ _ _
    have h5 : v5.length ≤ v4.length := eraseLastKElements_length_le _ _ _ _
    have h6 : v6.length ≤ v5.length := eraseLastKElements_length_le _ _ _ _
    have h7 : v7.length ≤ v6.length := eraseLastKElements_length_le _ _ _ _
    have h8 : (protectEvictionCandidatesByRatio v7).length = v7.length - v7.length / 2 :=
      protectEvictionCandidatesByRatio_length v7
    dsimp only [v2, v3, v4, v5, v6, v7] at h0 h3 h4 h5 h6 h7 h8 ⊢
    omega
  have hnil : survivingAfterProtection [] = [] := List.eq_nil_of_length_eq_zero hlen
  rw [selectNodeToEvict_eq, hnil]
  rfl

theorem protectNoBanConnections_mem {xs : List NodeEvictionCandidate} {c : NodeEvictionCandidate}
    (hc : c ∈ protectNoBanConnections xs) : c ∈ xs ∧ c.m_noban = false := by
  unfold protectNoBanConnections at hc
  rw [List.mem_filter] at hc
  simpa using hc

theorem protectOutboundConnections_mem {xs : List NodeEvictionCandidate} {c : NodeEvictionCandidate}
    (hc : c ∈ protectOutboundConnections xs) : c ∈ xs ∧ c.m_conn_type = .inbound := by
  unfold protectOutboundConnections at hc
  rw [List.mem_filter] at hc
  simpa using hc

theorem survivingAfterProtection_mem {xs : List NodeEvictionCandidate} {c : NodeEvictionCandidate}
    (hc : c ∈ survivingAfterProtection xs) :
    c ∈ xs ∧ c.m_noban = false ∧ c.m_conn_type = .inbound := by
  unfold survivingAfterProtection at hc
  have h1 := protectEvictionCandidatesByRatio_mem _ hc
  have h2 := eraseLastKElements_mem _ _ _ _ h1
  have h3 := eraseLastKElements_mem _ _ _ _ h2
  have h4 := eraseLastKElements_mem _ _ _ _ h3
  have h5 := eraseLastKElements_mem _ _ _ _ h4
  have h6 := eraseLastKElements_mem _ _ _ _ h5
  have ⟨h7, hconn⟩ := protectOutboundConnections_mem h6
  have ⟨h8, hnoban⟩ := protectNoBanConnections_mem h7
  exact ⟨h8, hnoban, hconn⟩

theorem survivingAfterProtection_sorted (xs : List NodeEvictionCandidate) :
    List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) (survivingAfterProtection xs) :=
  protectEvictionCandidatesByRatio_sorted _

theorem applyPreferEvict_mem {v : List NodeEvictionCandidate} {c : NodeEvictionCandidate}
    (hc : c ∈ applyPreferEvict v) : c ∈ v := by
  unfold applyPreferEvict at hc
  split at hc
  · exact (List.mem_filter.mp hc).1
  · exact hc

theorem applyPreferEvict_sorted {v : List NodeEvictionCandidate}
    (hs : List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) v) :
    List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) (applyPreferEvict v) := by
  unfold applyPreferEvict
  split
  · exact hs.sublist List.filter_sublist
  · exact hs

theorem applyPreferEvict_nonempty {v : List NodeEvictionCandidate} (hne : v ≠ []) :
    applyPreferEvict v ≠ [] := by
  unfold applyPreferEvict
  split
  · rename_i hany
    rw [List.any_eq_true] at hany
    rcases hany with ⟨c, hc, hp⟩
    intro hemp
    have hmem : c ∈ v.filter (fun n => n.prefer_evict) := List.mem_filter.mpr ⟨hc, hp⟩
    rw [hemp] at hmem
    cases hmem
  · exact hne

theorem indexList_map_fst {α : Type} : ∀ (i : Nat) (xs : List α),
    (indexList i xs).map Prod.fst = xs
  | _, [] => rfl
  | i, x :: xs => by simp [indexList, indexList_map_fst (i + 1) xs]

theorem indexList_length {α : Type} (i : Nat) (xs : List α) :
    (indexList i xs).length = xs.length := by
  have := congrArg List.length (indexList_map_fst i xs)
  simpa using this

theorem indexList_mem_fst {α : Type} {i : Nat} {xs : List α} {p : α × Nat}
    (hp : p ∈ indexList i xs) : p.1 ∈ xs := by
  have h := List.mem_map_of_mem (f := Prod.fst) hp
  rwa [indexList_map_fst] at h

theorem scanGroupsLoop_mem_orig
    (cur : GroupSummary) (best : Option GroupSummary)
    (rest : List (NodeEvictionCandidate × Nat))
    (S : NodeEvictionCandidate → Prop)
    (hCur : ∃ c, S c ∧ c.id = cur.firstId ∧ c.nKeyedNetGroup = cur.netGroup ∧
      c.m_connected = cur.firstConnected)
    (hBest : ∀ b, best = some b → ∃ c, S c ∧ c.id = b.firstId ∧
      c.nKeyedNetGroup = b.netGroup ∧ c.m_connected = b.firstConnected)
    (hRest : ∀ p ∈ rest, S p.1) :
    let res := scanGroupsLoop cur best rest
    ∃ c, S c ∧ c.id = res.firstId ∧ c.nKeyedNetGroup = res.netGroup ∧
      c.m_connected = res.firstConnected := by
  induction rest generalizing cur best with
  | nil =>
    unfold scanGroupsLoop pickBestGroup
    cases h : best with
    | none => exact hCur
    | some b =>
      dsimp only
      by_cases hbet : isBetterGroup cur b = true
      · simp only [hbet, ↓reduceIte]; exact hCur
      · simp only [hbet, Bool.false_eq_true, ↓reduceIte]; exact hBest b h
  | cons p ps ih =>
    rcases p with ⟨c, idx⟩
    unfold scanGroupsLoop
    split
    · exact ih _ best hCur hBest (fun q hq => hRest q (List.mem_cons_of_mem _ hq))
    · have hBest' : ∀ b, some (pickBestGroup cur best) = some b →
          ∃ x, S x ∧ x.id = b.firstId ∧ x.nKeyedNetGroup = b.netGroup ∧
            x.m_connected = b.firstConnected := by
        intro b hb
        injection hb with hbe
        subst hbe
        unfold pickBestGroup
        cases h : best with
        | none => exact hCur
        | some b0 =>
          dsimp only
          by_cases hbet : isBetterGroup cur b0 = true
          · simp only [hbet, ↓reduceIte]; exact hCur
          · simp only [hbet, Bool.false_eq_true, ↓reduceIte]; exact hBest b0 h
      exact ih _ _ ⟨c, hRest (c, idx) (List.mem_cons_self ..), rfl, rfl, rfl⟩ hBest'
        (fun q hq => hRest q (List.mem_cons_of_mem _ hq))

theorem selectFromGroups_mem {v : List NodeEvictionCandidate} {id : Int}
    (h : selectFromGroups v = some id) :
    ∃ c ∈ v, c.id = id := by
  unfold selectFromGroups selectFromGroupsWithCost at h
  dsimp only at h
  generalize hs_def : (mergeSortWithCost (fun a b : NodeEvictionCandidate × Nat =>
    a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) (indexList 0 v)).1 = sorted at h
  have hperm : List.Perm sorted (indexList 0 v) := hs_def ▸ mergeSortWithCost_perm _ _
  cases sorted with
  | nil => simp at h
  | cons hd tl =>
    rcases hd with ⟨c0, idx0⟩
    simp only [Option.some.injEq] at h
    have hmem : ∀ p ∈ (c0, idx0) :: tl, p.1 ∈ v := fun p hp => indexList_mem_fst (hperm.subset hp)
    have hres := scanGroupsLoop_mem_orig ⟨c0.nKeyedNetGroup, 1, c0.m_connected, c0.id, idx0⟩ none tl
      (fun x => x ∈ v)
      ⟨c0, hmem (c0, idx0) (List.mem_cons_self ..), rfl, rfl, rfl⟩
      (fun _ hno => by cases hno)
      (fun p hp => hmem p (List.mem_cons_of_mem _ hp))
    rcases hres with ⟨c, hc, hid, _, _⟩
    exact ⟨c, hc, hid.trans h⟩

theorem selectFromGroups_isSome_iff (v : List NodeEvictionCandidate) :
    (selectFromGroups v).isSome = !v.isEmpty := by
  unfold selectFromGroups selectFromGroupsWithCost
  dsimp only
  generalize hs_def : (mergeSortWithCost (fun a b : NodeEvictionCandidate × Nat =>
    a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) (indexList 0 v)).1 = sorted
  have hlen : sorted.length = v.length := by
    rw [← hs_def, mergeSortWithCost_length, indexList_length]
  cases sorted with
  | nil =>
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    simp [hv]
  | cons hd tl =>
    have hv : v.length ≠ 0 := by simp at hlen; omega
    cases v with
    | nil => simp at hv
    | cons _ _ => simp

theorem selectNodeToEvict_mem {cs : List NodeEvictionCandidate} {id : Int}
    (h : selectNodeToEvict cs = some id) :
    ∃ c ∈ cs, c.id = id ∧ c.m_noban = false ∧ c.m_conn_type = .inbound := by
  rw [selectNodeToEvict_eq] at h
  split at h
  · cases h
  · rcases selectFromGroups_mem h with ⟨c, hc, hid⟩
    have hc_surv := applyPreferEvict_mem hc
    rcases survivingAfterProtection_mem hc_surv with ⟨hmem, hnoban, hconn⟩
    exact ⟨c, hmem, hid, hnoban, hconn⟩

theorem selectNodeToEvict_prefer_evict {cs : List NodeEvictionCandidate} {id : Int}
    (hany : (survivingAfterProtection cs).any (fun n => n.prefer_evict) = true)
    (h : selectNodeToEvict cs = some id) :
    ∃ c ∈ survivingAfterProtection cs, c.id = id ∧ c.prefer_evict = true := by
  rw [selectNodeToEvict_eq] at h
  split at h
  · cases h
  · rcases selectFromGroups_mem h with ⟨c, hc, hid⟩
    unfold applyPreferEvict at hc
    simp only [hany, ↓reduceIte, List.mem_filter] at hc
    exact ⟨c, hc.1, hid, hc.2⟩

theorem selectNodeToEvict_some_iff (cs : List NodeEvictionCandidate) :
    (selectNodeToEvict cs).isSome = !(survivingAfterProtection cs).isEmpty := by
  rw [selectNodeToEvict_eq]
  by_cases hemp : (survivingAfterProtection cs).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [selectFromGroups_isSome_iff]
    have hne : survivingAfterProtection cs ≠ [] := by
      intro h0; rw [h0] at hemp; simp at hemp
    have hne2 := applyPreferEvict_nonempty hne
    cases h : applyPreferEvict (survivingAfterProtection cs) with
    | nil => exact False.elim (hne2 h)
    | cons _ _ => rfl

theorem selectNodeToEvict_some_of_ge_29 (cs : List NodeEvictionCandidate)
    (hge : FIXED_PROTECT_TOTAL + 1 ≤
      (protectOutboundConnections (protectNoBanConnections cs)).length) :
    (selectNodeToEvict cs).isSome = true := by
  rw [selectNodeToEvict_some_iff]
  unfold survivingAfterProtection
  let v2 := protectOutboundConnections (protectNoBanConnections cs)
  let v3 := eraseLastKElements v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT
  let v4 := eraseLastKElements v3 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
  let v5 := eraseLastKElements v4 compareNodeTXTime PROTECT_TX_COUNT
  let v6 := eraseLastKElements v5 compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
    (fun n => !n.m_relay_txs && n.fRelevantServices)
  let v7 := eraseLastKElements v6 compareNodeBlockTime PROTECT_BLOCK_COUNT
  have h3 : v2.length - 4 ≤ v3.length := by
    have := eraseLastKElements_length_ge v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT (fun _ => true)
    change v2.length - min 4 v2.length ≤ v3.length at this; omega
  have h4 : v3.length - 8 ≤ v4.length := by
    have := eraseLastKElements_length_ge v3 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT (fun _ => true)
    change v3.length - min 8 v3.length ≤ v4.length at this; omega
  have h5 : v4.length - 4 ≤ v5.length := by
    have := eraseLastKElements_length_ge v4 compareNodeTXTime PROTECT_TX_COUNT (fun _ => true)
    change v4.length - min 4 v4.length ≤ v5.length at this; omega
  have h6 : v5.length - 8 ≤ v6.length := by
    have := eraseLastKElements_length_ge v5 compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
      (fun n => !n.m_relay_txs && n.fRelevantServices)
    change v5.length - min 8 v5.length ≤ v6.length at this; omega
  have h7 : v6.length - 4 ≤ v7.length := by
    have := eraseLastKElements_length_ge v6 compareNodeBlockTime PROTECT_BLOCK_COUNT (fun _ => true)
    change v6.length - min 4 v6.length ≤ v7.length at this; omega
  have h8 : (protectEvictionCandidatesByRatio v7).length = v7.length - v7.length / 2 :=
    protectEvictionCandidatesByRatio_length v7
  have h2ge : 29 ≤ v2.length := by
    change 28 + 1 ≤ v2.length at hge; omega
  have hpos : 0 < (protectEvictionCandidatesByRatio v7).length := by omega
  cases h : protectEvictionCandidatesByRatio v7 with
  | nil => rw [h] at hpos; simp at hpos
  | cons _ _ => rfl

theorem indexList_pairwise_lt {α : Type} (i : Nat) (xs : List α) :
    List.Pairwise (fun a b => a.2 < b.2) (indexList i xs) := by
  induction xs generalizing i with
  | nil => simp [indexList]
  | cons x rest ih =>
    simp only [indexList, List.pairwise_cons]
    refine ⟨?_, ih (i + 1)⟩
    intro r hr
    have hge : ∀ (j : Nat) (l : List α) (y : α × Nat), y ∈ indexList j l → j ≤ y.2 := by
      intro j l
      induction l generalizing j with
      | nil => intro y hy; cases hy
      | cons a as ihj =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact Nat.le_refl _
        · have := ihj (j + 1) y hy'; omega
    have := hge (i + 1) rest r hr
    omega

theorem indexList_connected_order {v : List NodeEvictionCandidate}
    (hSorted : List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) v) :
    ∀ i p q, p ∈ indexList i v → q ∈ indexList i v → p.2 < q.2 →
      q.1.m_connected ≤ p.1.m_connected := by
  induction v with
  | nil => intro _ _ _ hp; cases hp
  | cons a rest ih =>
    have hrest := (List.pairwise_cons.mp hSorted).2
    have hhead := (List.pairwise_cons.mp hSorted).1
    intro i p q hp hq hlt
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · omega
      · exact hhead q.1 (indexList_mem_fst hq')
    · rcases List.mem_cons.mp hq with rfl | hq'
      · have hge : ∀ (j : Nat) (l : List NodeEvictionCandidate) (y : NodeEvictionCandidate × Nat),
            y ∈ indexList j l → j ≤ y.2 := by
          intro j l
          induction l generalizing j with
          | nil => intro y hy; cases hy
          | cons b bs ihj =>
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact Nat.le_refl _
            · have := ihj (j + 1) y hy'; omega
        have := hge (i + 1) rest p hp'
        omega
      · exact ih hrest (i + 1) p q hp' hq' hlt

theorem mergeWithCost_stable_sorted
    {cmp : (NodeEvictionCandidate × Nat) → (NodeEvictionCandidate × Nat) → Bool}
    (hKey : ∀ a b, cmp a b = decide (a.1.nKeyedNetGroup < b.1.nKeyedNetGroup)) :
    ∀ xs ys : List (NodeEvictionCandidate × Nat),
      List.Pairwise (fun a b => a.1.nKeyedNetGroup ≤ b.1.nKeyedNetGroup) xs →
      List.Pairwise (fun a b => a.1.nKeyedNetGroup ≤ b.1.nKeyedNetGroup) ys →
      List.Pairwise (fun a b => a.1.nKeyedNetGroup = b.1.nKeyedNetGroup → a.2 < b.2) xs →
      List.Pairwise (fun a b => a.1.nKeyedNetGroup = b.1.nKeyedNetGroup → a.2 < b.2) ys →
      (∀ a ∈ xs, ∀ b ∈ ys, a.2 < b.2) →
      List.Pairwise (fun a b => a.1.nKeyedNetGroup = b.1.nKeyedNetGroup → a.2 < b.2)
        (mergeWithCost cmp xs ys).1
  | [], ys, _, _, _, hys, _ => by simpa [mergeWithCost] using hys
  | x :: xs, [], _, _, hxs, _, _ => by simpa [mergeWithCost] using hxs
  | x :: xs, y :: ys, hsx, hsy, hxs, hys, hxy => by
    unfold mergeWithCost
    split
    · rename_i hyx
      have hyx_lt : y.1.nKeyedNetGroup < x.1.nKeyedNetGroup := by
        rw [hKey] at hyx; simpa using hyx
      have hys_tail := (List.pairwise_cons.mp hys).2
      have hsy_tail := (List.pairwise_cons.mp hsy).2
      have ih := mergeWithCost_stable_sorted hKey (x :: xs) ys hsx hsy_tail hxs hys_tail
        (fun a ha b hb => hxy a ha b (List.mem_cons_of_mem y hb))
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro z hz hsame
      have hmem : z ∈ (x :: xs) ++ ys := (mergeWithCost_perm cmp (x :: xs) ys).subset hz
      rw [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (rfl | hzx) | hzy
      · omega
      · have hle := (List.pairwise_cons.mp hsx).1 z hzx
        omega
      · exact (List.pairwise_cons.mp hys).1 z hzy hsame
    · have hxs_tail := (List.pairwise_cons.mp hxs).2
      have hsx_tail := (List.pairwise_cons.mp hsx).2
      have ih := mergeWithCost_stable_sorted hKey xs (y :: ys) hsx_tail hsy hxs_tail hys
        (fun a ha b hb => hxy a (List.mem_cons_of_mem x ha) b hb)
      rw [List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro z hz hsame
      have hmem : z ∈ xs ++ (y :: ys) := (mergeWithCost_perm cmp xs (y :: ys)).subset hz
      rw [List.mem_append] at hmem
      rcases hmem with hzx | hzy
      · exact (List.pairwise_cons.mp hxs).1 z hzx hsame
      · exact hxy x (List.mem_cons_self ..) z hzy

theorem mergeSort_indexed_stable (xs : List (NodeEvictionCandidate × Nat))
    (hInc : List.Pairwise (fun a b => a.2 < b.2) xs) :
    List.Pairwise (fun a b => a.1.nKeyedNetGroup = b.1.nKeyedNetGroup → a.2 < b.2)
      (mergeSort (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) xs) := by
  refine Nat.strongRecOn (motive := fun n => ∀ xs : List (NodeEvictionCandidate × Nat),
      xs.length = n → List.Pairwise (fun a b => a.2 < b.2) xs →
      List.Pairwise (fun a b => a.1.nKeyedNetGroup = b.1.nKeyedNetGroup → a.2 < b.2)
        (mergeSort (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) xs))
    xs.length ?_ xs rfl hInc
  intro n ih xs hn hInc
  unfold mergeSort mergeSortWithCost
  split
  · dsimp only; exact hInc.imp (fun {a b} (h : a.2 < b.2) (_ : a.1.nKeyedNetGroup = b.1.nKeyedNetGroup) => h)
  · let mid := xs.length / 2
    have hlen1 : (xs.take mid).length < n := by simp [mid, List.length_take]; omega
    have hlen2 : (xs.drop mid).length < n := by simp [mid, List.length_drop]; omega
    have hsplit : xs = xs.take mid ++ xs.drop mid := (List.take_append_drop mid xs).symm
    rw [hsplit] at hInc
    have hpw := List.pairwise_append.mp hInc
    have hst1 := ih _ hlen1 (xs.take mid) rfl hpw.1
    have hst2 := ih _ hlen2 (xs.drop mid) rfl hpw.2.1
    have hs1 : List.Pairwise (fun a b => a.1.nKeyedNetGroup ≤ b.1.nKeyedNetGroup)
        (mergeSort (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) (xs.take mid)) :=
      (mergeSort_sorted swo_compareIndexedNetGroup _).imp (by intro a b h; simp at h; omega)
    have hs2 : List.Pairwise (fun a b => a.1.nKeyedNetGroup ≤ b.1.nKeyedNetGroup)
        (mergeSort (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) (xs.drop mid)) :=
      (mergeSort_sorted swo_compareIndexedNetGroup _).imp (by intro a b h; simp at h; omega)
    have hcross : ∀ a ∈ (mergeSortWithCost (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup)
        (xs.take mid)).1,
        ∀ b ∈ (mergeSortWithCost (fun a b => a.1.nKeyedNetGroup < b.1.nKeyedNetGroup)
        (xs.drop mid)).1, a.2 < b.2 := by
      intro a ha b hb
      exact hpw.2.2 a ((mergeSortWithCost_perm _ _).subset ha)
        b ((mergeSortWithCost_perm _ _).subset hb)
    exact mergeWithCost_stable_sorted (fun _ _ => rfl) _ _ hs1 hs2 hst1 hst2 hcross

theorem scanGroupsLoop_optimality
    (all : List (NodeEvictionCandidate × Nat))
    (cur : GroupSummary) (best : Option GroupSummary)
    (rest : List (NodeEvictionCandidate × Nat))
    (hSorted : List.Pairwise (fun a b => a.1.nKeyedNetGroup ≤ b.1.nKeyedNetGroup) rest)
    (hCurLe : ∀ p ∈ rest, cur.netGroup ≤ p.1.nKeyedNetGroup)
    (hCurMaxConn : ∀ p ∈ all, p.1.nKeyedNetGroup = cur.netGroup → p.1.m_connected ≤ cur.firstConnected)
    (hCurCount : cur.count + (rest.filter (fun p => p.1.nKeyedNetGroup == cur.netGroup)).length =
      (all.filter (fun p => p.1.nKeyedNetGroup == cur.netGroup)).length)
    (hRestCount : ∀ ng, cur.netGroup < ng →
      (rest.filter (fun p => p.1.nKeyedNetGroup == ng)).length =
      (all.filter (fun p => p.1.nKeyedNetGroup == ng)).length)
    (hRestFirstMax : ∀ ng p l1 l2, cur.netGroup < ng → rest = l1 ++ p :: l2 → p.1.nKeyedNetGroup = ng →
      (∀ q ∈ l1, q.1.nKeyedNetGroup < ng) →
      ∀ q ∈ all, q.1.nKeyedNetGroup = ng → q.1.m_connected ≤ p.1.m_connected)
    (hBestValid : ∀ b, best = some b →
      b.count = (all.filter (fun p => p.1.nKeyedNetGroup == b.netGroup)).length ∧
      (∀ p ∈ all, p.1.nKeyedNetGroup = b.netGroup → p.1.m_connected ≤ b.firstConnected) ∧
      (∀ ng, ng < cur.netGroup →
        (all.filter (fun p => p.1.nKeyedNetGroup == ng)).length ≤ b.count) ∧
      (∀ p ∈ all, p.1.nKeyedNetGroup < cur.netGroup →
        (all.filter (fun q => q.1.nKeyedNetGroup == p.1.nKeyedNetGroup)).length = b.count →
        p.1.m_connected ≤ b.firstConnected))
    (hNoneBound : best = none → ∀ p ∈ all, cur.netGroup ≤ p.1.nKeyedNetGroup) :
    let res := scanGroupsLoop cur best rest
    res.count = (all.filter (fun p => p.1.nKeyedNetGroup == res.netGroup)).length ∧
    (∀ p ∈ all, p.1.nKeyedNetGroup = res.netGroup → p.1.m_connected ≤ res.firstConnected) ∧
    (∀ ng, (all.filter (fun p => p.1.nKeyedNetGroup == ng)).length ≤ res.count) ∧
    (∀ p ∈ all,
      (all.filter (fun q => q.1.nKeyedNetGroup == p.1.nKeyedNetGroup)).length = res.count →
      p.1.m_connected ≤ res.firstConnected) := by
  induction rest generalizing cur best with
  | nil =>
    unfold scanGroupsLoop pickBestGroup
    have hCurCnt : cur.count = (all.filter (fun p => p.1.nKeyedNetGroup == cur.netGroup)).length := by
      simpa using hCurCount
    cases hb_eq : best with
    | none =>
      refine ⟨hCurCnt, hCurMaxConn, ?_, ?_⟩
      · intro ng
        by_cases hlt : ng < cur.netGroup
        · have h0 : all.filter (fun p => p.1.nKeyedNetGroup == ng) = [] := by
            rw [List.filter_eq_nil_iff]
            intro p hp
            have := hNoneBound hb_eq p hp
            simp; omega
          rw [h0]; simp
        · by_cases heq : ng = cur.netGroup
          · rw [heq, ← hCurCnt]; exact Nat.le_refl _
          · have h0 := hRestCount ng (by omega); simp at h0; omega
      · intro p hp hcnt
        have hge := hNoneBound hb_eq p hp
        by_cases heq : p.1.nKeyedNetGroup = cur.netGroup
        · exact hCurMaxConn p hp heq
        · have h0 := hRestCount p.1.nKeyedNetGroup (by omega)
          simp at h0
          have hmem : p ∈ all.filter (fun q => q.1.nKeyedNetGroup == p.1.nKeyedNetGroup) :=
            List.mem_filter.mpr ⟨hp, by simp⟩
          have hpos := List.length_pos_of_mem hmem
          omega
    | some b =>
      rcases hBestValid b hb_eq with ⟨hbCnt, hbMax, hbLe, hbTie⟩
      by_cases hbet : isBetterGroup cur b = true
      · simp only [hbet, ↓reduceIte]
        have hcb : b.count < cur.count ∨ (b.count = cur.count ∧ b.firstConnected ≤ cur.firstConnected) := by
          unfold isBetterGroup at hbet
          by_cases h1 : cur.count = b.count
          · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbet
            by_cases h2 : cur.firstConnected = b.firstConnected
            · right; exact ⟨h1.symm, by omega⟩
            · have hne2 : (cur.firstConnected != b.firstConnected) = true := by simp [h2]
              simp only [hne2, ↓reduceIte, decide_eq_true_eq] at hbet
              right; exact ⟨h1.symm, by omega⟩
          · have hne1 : (cur.count != b.count) = true := by simp [h1]
            simp only [hne1, ↓reduceIte, decide_eq_true_eq] at hbet
            left; omega
        refine ⟨hCurCnt, hCurMaxConn, ?_, ?_⟩
        · intro ng
          by_cases hlt : ng < cur.netGroup
          · have := hbLe ng hlt; rcases hcb with h | ⟨h, _⟩ <;> omega
          · by_cases heq : ng = cur.netGroup
            · rw [heq, ← hCurCnt]; exact Nat.le_refl _
            · have h0 := hRestCount ng (by omega); simp at h0; omega
        · intro p hp hcnt
          by_cases hlt : p.1.nKeyedNetGroup < cur.netGroup
          · rcases hcb with hgt | ⟨heqc, hle⟩
            · have := hbLe p.1.nKeyedNetGroup hlt; omega
            · have := hbTie p hp hlt (by omega); omega
          · by_cases heq : p.1.nKeyedNetGroup = cur.netGroup
            · exact hCurMaxConn p hp heq
            · have h0 := hRestCount p.1.nKeyedNetGroup (by omega)
              simp at h0
              have hmem : p ∈ all.filter (fun q => q.1.nKeyedNetGroup == p.1.nKeyedNetGroup) :=
                List.mem_filter.mpr ⟨hp, by simp⟩
              have hpos := List.length_pos_of_mem hmem
              omega
      · simp only [hbet, Bool.false_eq_true, ↓reduceIte]
        have hbc : cur.count < b.count ∨ (cur.count = b.count ∧ cur.firstConnected ≤ b.firstConnected) := by
          unfold isBetterGroup at hbet
          by_cases h1 : cur.count = b.count
          · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbet
            by_cases h2 : cur.firstConnected = b.firstConnected
            · right; exact ⟨h1, by omega⟩
            · have hne2 : (cur.firstConnected != b.firstConnected) = true := by simp [h2]
              simp only [hne2, ↓reduceIte, decide_eq_true_eq] at hbet
              right; exact ⟨h1, by omega⟩
          · have hne1 : (cur.count != b.count) = true := by simp [h1]
            simp only [hne1, ↓reduceIte, decide_eq_true_eq] at hbet
            left; omega
        refine ⟨hbCnt, hbMax, ?_, ?_⟩
        · intro ng
          by_cases hlt : ng < cur.netGroup
          · exact hbLe ng hlt
          · by_cases heq : ng = cur.netGroup
            · rw [heq, ← hCurCnt]; rcases hbc with h | ⟨h, _⟩ <;> omega
            · have h0 := hRestCount ng (by omega); simp at h0; omega
        · intro p hp hcnt
          by_cases hlt : p.1.nKeyedNetGroup < cur.netGroup
          · exact hbTie p hp hlt hcnt
          · by_cases heq : p.1.nKeyedNetGroup = cur.netGroup
            · have hm := hCurMaxConn p hp heq
              rcases hbc with hltc | ⟨heqc, hle⟩
              · rw [heq, ← hCurCnt] at hcnt; omega
              · omega
            · have h0 := hRestCount p.1.nKeyedNetGroup (by omega)
              simp at h0
              have hmem : p ∈ all.filter (fun q => q.1.nKeyedNetGroup == p.1.nKeyedNetGroup) :=
                List.mem_filter.mpr ⟨hp, by simp⟩
              have hpos := List.length_pos_of_mem hmem
              omega
  | cons p ps ih =>
    rcases p with ⟨c, idx⟩
    unfold scanGroupsLoop
    have hps_sorted := (List.pairwise_cons.mp hSorted).2
    have hhead_le := (List.pairwise_cons.mp hSorted).1
    by_cases hsame : c.nKeyedNetGroup = cur.netGroup
    · simp only [hsame, beq_self_eq_true, ↓reduceIte]
      have hCurCount' : (cur.count + 1) + (ps.filter (fun q => q.1.nKeyedNetGroup == cur.netGroup)).length =
          (all.filter (fun q => q.1.nKeyedNetGroup == cur.netGroup)).length := by
        simp only [List.filter_cons, hsame, beq_self_eq_true, ↓reduceIte, List.length_cons] at hCurCount
        omega
      have hRestCount' : ∀ ng, cur.netGroup < ng →
          (ps.filter (fun q => q.1.nKeyedNetGroup == ng)).length =
          (all.filter (fun q => q.1.nKeyedNetGroup == ng)).length := by
        intro ng hgt
        have h := hRestCount ng hgt
        have hne : (c.nKeyedNetGroup == ng) = false := by simp [hsame]; omega
        simpa [List.filter_cons, hne] using h
      have hRestFirst' : ∀ ng q l1 l2, cur.netGroup < ng → ps = l1 ++ q :: l2 → q.1.nKeyedNetGroup = ng →
          (∀ r ∈ l1, r.1.nKeyedNetGroup < ng) →
          ∀ r ∈ all, r.1.nKeyedNetGroup = ng → r.1.m_connected ≤ q.1.m_connected := by
        intro ng q l1 l2 hng_gt hps hqng hl1 r hr hrng
        exact hRestFirstMax ng q ((c, idx) :: l1) l2 hng_gt (by simp [hps]) hqng
          (by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · dsimp only; omega
            · exact hl1 u hu')
          r hr hrng
      exact ih { cur with count := cur.count + 1, lastIdx := idx } best hps_sorted
        (fun q hq => hCurLe q (List.mem_cons_of_mem _ hq)) hCurMaxConn
        hCurCount' hRestCount' hRestFirst' hBestValid hNoneBound
    · have hne : (c.nKeyedNetGroup == cur.netGroup) = false := by simp [hsame]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hgt : cur.netGroup < c.nKeyedNetGroup := by
        have h := hCurLe (c, idx) (List.mem_cons_self ..)
        dsimp only at h
        omega
      have hCurDone : cur.count = (all.filter (fun q => q.1.nKeyedNetGroup == cur.netGroup)).length := by
        have h0 : ((c, idx) :: ps).filter (fun q => q.1.nKeyedNetGroup == cur.netGroup) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp [hsame]
          · have h := hhead_le q hq'
            dsimp only at h
            simp; omega
        rw [h0] at hCurCount
        simpa using hCurCount
      have hGap : ∀ ng, cur.netGroup < ng → ng < c.nKeyedNetGroup →
          (all.filter (fun q => q.1.nKeyedNetGroup == ng)).length = 0 := by
        intro ng h1 h2
        rw [← hRestCount ng h1]
        have h0 : ((c, idx) :: ps).filter (fun q => q.1.nKeyedNetGroup == ng) = [] := by
          rw [List.filter_eq_nil_iff]
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · simp; omega
          · have h := hhead_le q hq'
            dsimp only at h
            simp; omega
        rw [h0]; rfl
      have hNewMax : ∀ q ∈ all, q.1.nKeyedNetGroup = c.nKeyedNetGroup →
          q.1.m_connected ≤ c.m_connected :=
        hRestFirstMax c.nKeyedNetGroup (c, idx) [] ps hgt rfl rfl (by intro _ h; cases h)
      have hNewCount : 1 + (ps.filter (fun q => q.1.nKeyedNetGroup == c.nKeyedNetGroup)).length =
          (all.filter (fun q => q.1.nKeyedNetGroup == c.nKeyedNetGroup)).length := by
        have h := hRestCount c.nKeyedNetGroup hgt
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons] at h
        omega
      have hRestCount' : ∀ ng, c.nKeyedNetGroup < ng →
          (ps.filter (fun q => q.1.nKeyedNetGroup == ng)).length =
          (all.filter (fun q => q.1.nKeyedNetGroup == ng)).length := by
        intro ng hng
        have h := hRestCount ng (by omega)
        have hne' : (c.nKeyedNetGroup == ng) = false := by simp; omega
        simpa [List.filter_cons, hne'] using h
      have hRestFirst' : ∀ ng q l1 l2, c.nKeyedNetGroup < ng → ps = l1 ++ q :: l2 →
          q.1.nKeyedNetGroup = ng → (∀ r ∈ l1, r.1.nKeyedNetGroup < ng) →
          ∀ r ∈ all, r.1.nKeyedNetGroup = ng → r.1.m_connected ≤ q.1.m_connected := by
        intro ng q l1 l2 hng_gt hps hqng hl1 r hr hrng
        exact hRestFirstMax ng q ((c, idx) :: l1) l2 (by omega) (by simp [hps]) hqng
          (by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu'
            · dsimp only; omega
            · exact hl1 u hu')
          r hr hrng
      have hBestValid' : ∀ b, some (pickBestGroup cur best) = some b →
          b.count = (all.filter (fun q => q.1.nKeyedNetGroup == b.netGroup)).length ∧
          (∀ q ∈ all, q.1.nKeyedNetGroup = b.netGroup → q.1.m_connected ≤ b.firstConnected) ∧
          (∀ ng, ng < c.nKeyedNetGroup →
            (all.filter (fun q => q.1.nKeyedNetGroup == ng)).length ≤ b.count) ∧
          (∀ q ∈ all, q.1.nKeyedNetGroup < c.nKeyedNetGroup →
            (all.filter (fun r => r.1.nKeyedNetGroup == q.1.nKeyedNetGroup)).length = b.count →
            q.1.m_connected ≤ b.firstConnected) := by
        intro b hb
        injection hb with hbe
        subst hbe
        unfold pickBestGroup
        cases hb_eq : best with
        | none =>
          refine ⟨hCurDone, hCurMaxConn, ?_, ?_⟩
          · intro ng hlt
            by_cases h1 : ng < cur.netGroup
            · have h0 : all.filter (fun q => q.1.nKeyedNetGroup == ng) = [] := by
                rw [List.filter_eq_nil_iff]
                intro q hq
                have := hNoneBound hb_eq q hq
                simp; omega
              rw [h0]; simp
            · by_cases h2 : ng = cur.netGroup
              · rw [h2, ← hCurDone]; exact Nat.le_refl _
              · rw [hGap ng (by omega) hlt]; omega
          · intro q hq hlt hcnt
            have hge := hNoneBound hb_eq q hq
            by_cases h2 : q.1.nKeyedNetGroup = cur.netGroup
            · exact hCurMaxConn q hq h2
            · have h0 := hGap q.1.nKeyedNetGroup (by omega) hlt
              have hmem : q ∈ all.filter (fun r => r.1.nKeyedNetGroup == q.1.nKeyedNetGroup) :=
                List.mem_filter.mpr ⟨hq, by simp⟩
              have hpos := List.length_pos_of_mem hmem
              omega
        | some b0 =>
          rcases hBestValid b0 hb_eq with ⟨hbCnt, hbMax, hbLe, hbTie⟩
          by_cases hbet : isBetterGroup cur b0 = true
          · simp only [hbet, ↓reduceIte]
            have hcb : b0.count < cur.count ∨
                (b0.count = cur.count ∧ b0.firstConnected ≤ cur.firstConnected) := by
              unfold isBetterGroup at hbet
              by_cases h1 : cur.count = b0.count
              · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbet
                by_cases h2 : cur.firstConnected = b0.firstConnected
                · right; exact ⟨h1.symm, by omega⟩
                · have hne2 : (cur.firstConnected != b0.firstConnected) = true := by simp [h2]
                  simp only [hne2, ↓reduceIte, decide_eq_true_eq] at hbet
                  right; exact ⟨h1.symm, by omega⟩
              · have hne1 : (cur.count != b0.count) = true := by simp [h1]
                simp only [hne1, ↓reduceIte, decide_eq_true_eq] at hbet
                left; omega
            refine ⟨hCurDone, hCurMaxConn, ?_, ?_⟩
            · intro ng hlt
              by_cases h1 : ng < cur.netGroup
              · have := hbLe ng h1; rcases hcb with h | ⟨h, _⟩ <;> omega
              · by_cases h2 : ng = cur.netGroup
                · rw [h2, ← hCurDone]; exact Nat.le_refl _
                · rw [hGap ng (by omega) hlt]; omega
            · intro q hq hlt hcnt
              by_cases h1 : q.1.nKeyedNetGroup < cur.netGroup
              · rcases hcb with hgt' | ⟨heqc, hle⟩
                · have := hbLe q.1.nKeyedNetGroup h1; omega
                · have := hbTie q hq h1 (by omega); omega
              · by_cases h2 : q.1.nKeyedNetGroup = cur.netGroup
                · exact hCurMaxConn q hq h2
                · have h0 := hGap q.1.nKeyedNetGroup (by omega) hlt
                  have hmem : q ∈ all.filter (fun r => r.1.nKeyedNetGroup == q.1.nKeyedNetGroup) :=
                    List.mem_filter.mpr ⟨hq, by simp⟩
                  have hpos := List.length_pos_of_mem hmem
                  omega
          · simp only [hbet, Bool.false_eq_true, ↓reduceIte]
            have hbc : cur.count < b0.count ∨
                (cur.count = b0.count ∧ cur.firstConnected ≤ b0.firstConnected) := by
              unfold isBetterGroup at hbet
              by_cases h1 : cur.count = b0.count
              · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hbet
                by_cases h2 : cur.firstConnected = b0.firstConnected
                · right; exact ⟨h1, by omega⟩
                · have hne2 : (cur.firstConnected != b0.firstConnected) = true := by simp [h2]
                  simp only [hne2, ↓reduceIte, decide_eq_true_eq] at hbet
                  right; exact ⟨h1, by omega⟩
              · have hne1 : (cur.count != b0.count) = true := by simp [h1]
                simp only [hne1, ↓reduceIte, decide_eq_true_eq] at hbet
                left; omega
            refine ⟨hbCnt, hbMax, ?_, ?_⟩
            · intro ng hlt
              by_cases h1 : ng < cur.netGroup
              · exact hbLe ng h1
              · by_cases h2 : ng = cur.netGroup
                · rw [h2, ← hCurDone]; rcases hbc with h | ⟨h, _⟩ <;> omega
                · rw [hGap ng (by omega) hlt]; omega
            · intro q hq hlt hcnt
              by_cases h1 : q.1.nKeyedNetGroup < cur.netGroup
              · exact hbTie q hq h1 hcnt
              · by_cases h2 : q.1.nKeyedNetGroup = cur.netGroup
                · have hm := hCurMaxConn q hq h2
                  rcases hbc with hltc | ⟨heqc, hle⟩
                  · rw [h2, ← hCurDone] at hcnt; omega
                  · omega
                · have h0 := hGap q.1.nKeyedNetGroup (by omega) hlt
                  have hmem : q ∈ all.filter (fun r => r.1.nKeyedNetGroup == q.1.nKeyedNetGroup) :=
                    List.mem_filter.mpr ⟨hq, by simp⟩
                  have hpos := List.length_pos_of_mem hmem
                  omega
      exact ih ⟨c.nKeyedNetGroup, 1, c.m_connected, c.id, idx⟩ (some (pickBestGroup cur best))
        hps_sorted hhead_le hNewMax hNewCount hRestCount' hRestFirst' hBestValid'
        (fun h => by cases h)

theorem selectFromGroups_optimality {v : List NodeEvictionCandidate} {id : Int}
    (hsorted : List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) v)
    (h : selectFromGroups v = some id) :
    ∃ c ∈ v, c.id = id ∧
      (∀ ng, countGroup v ng ≤ countGroup v c.nKeyedNetGroup) ∧
      (∀ x ∈ v, x.nKeyedNetGroup = c.nKeyedNetGroup → x.m_connected ≤ c.m_connected) ∧
      (∀ x ∈ v, countGroup v x.nKeyedNetGroup = countGroup v c.nKeyedNetGroup →
        x.m_connected ≤ c.m_connected) := by
  unfold selectFromGroups selectFromGroupsWithCost at h
  dsimp only at h
  let indexed := indexList 0 v
  generalize hs_def : (mergeSortWithCost (fun a b : NodeEvictionCandidate × Nat =>
    a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) indexed).1 = sorted at h
  have hperm : List.Perm sorted indexed := hs_def ▸ mergeSortWithCost_perm _ indexed
  have hSortedNG : List.Pairwise (fun a b => a.1.nKeyedNetGroup ≤ b.1.nKeyedNetGroup) sorted :=
    hs_def ▸ (mergeSort_sorted swo_compareIndexedNetGroup indexed).imp (by intro a b hab; simp at hab; omega)
  have hIncIdx : List.Pairwise (fun a b => a.2 < b.2) indexed := indexList_pairwise_lt 0 v
  have hStable : List.Pairwise (fun a b => a.1.nKeyedNetGroup = b.1.nKeyedNetGroup → a.2 < b.2) sorted :=
    hs_def ▸ mergeSort_indexed_stable indexed hIncIdx
  have hConnOrder := indexList_connected_order hsorted
  have hCountEq : ∀ ng, (sorted.filter (fun p => p.1.nKeyedNetGroup == ng)).length = countGroup v ng := by
    intro ng
    unfold countGroup
    rw [(hperm.filter _).length_eq]
    have hmap : (indexed.filter (fun p => p.1.nKeyedNetGroup == ng)).map Prod.fst =
        v.filter (fun c => c.nKeyedNetGroup == ng) := by
      have hf : ∀ l : List (NodeEvictionCandidate × Nat),
          (l.filter (fun p => p.1.nKeyedNetGroup == ng)).map Prod.fst =
          (l.map Prod.fst).filter (fun c => c.nKeyedNetGroup == ng) := by
        intro l
        induction l with
        | nil => rfl
        | cons a as ihl =>
          simp only [List.filter_cons, List.map_cons]
          split <;> simp [ihl]
      rw [hf, indexList_map_fst]
    rw [← hmap, List.length_map]
  cases hs : sorted with
  | nil => simp [hs] at h
  | cons hd tl =>
    rcases hd with ⟨c0, idx0⟩
    simp only [hs, Option.some.injEq] at h
    have hSortedCons := hs ▸ hSortedNG
    have htl_sorted := (List.pairwise_cons.mp hSortedCons).2
    have hhd_le := (List.pairwise_cons.mp hSortedCons).1
    have hFirstMaxAll : ∀ ng p l1 l2, sorted = l1 ++ p :: l2 → p.1.nKeyedNetGroup = ng →
        (∀ q ∈ l1, q.1.nKeyedNetGroup < ng) →
        ∀ q ∈ sorted, q.1.nKeyedNetGroup = ng → q.1.m_connected ≤ p.1.m_connected := by
      intro ng p l1 l2 heq hpng hl1 q hq hqng
      rw [heq] at hq hStable
      have hq_not_l1 : q ∉ l1 := fun hql => by have := hl1 q hql; omega
      rw [List.mem_append, List.mem_cons] at hq
      rcases hq with hql | (rfl | hql2)
      · exact False.elim (hq_not_l1 hql)
      · exact Int.le_refl _
      · have hst_app := List.pairwise_append.mp hStable
        have hst_cons := List.pairwise_cons.mp hst_app.2.1
        have hlt_idx : p.2 < q.2 := hst_cons.1 q hql2 (hpng.trans hqng.symm)
        have hp_idx : p ∈ indexed := hperm.subset (by rw [heq]; simp)
        have hq_idx : q ∈ indexed :=
          hperm.subset (by rw [heq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hql2))
        exact hConnOrder 0 p q hp_idx hq_idx hlt_idx
    have hc0_max : ∀ p ∈ sorted, p.1.nKeyedNetGroup = c0.nKeyedNetGroup →
        p.1.m_connected ≤ c0.m_connected :=
      hFirstMaxAll c0.nKeyedNetGroup (c0, idx0) [] tl hs rfl (by intro _ h; cases h)
    have hRestFirst : ∀ ng p l1 l2, c0.nKeyedNetGroup < ng → tl = l1 ++ p :: l2 → p.1.nKeyedNetGroup = ng →
        (∀ q ∈ l1, q.1.nKeyedNetGroup < ng) →
        ∀ q ∈ sorted, q.1.nKeyedNetGroup = ng → q.1.m_connected ≤ p.1.m_connected := by
      intro ng p l1 l2 hng_gt htl hpng hl1 q hq hqng
      exact hFirstMaxAll ng p ((c0, idx0) :: l1) l2 (by simp [hs, htl]) hpng
        (by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr'
          · dsimp only; omega
          · exact hl1 r hr')
        q hq hqng
    have hmem_v : ∀ p ∈ (c0, idx0) :: tl, p.1 ∈ v := by
      intro p hp
      rw [← hs] at hp
      exact indexList_mem_fst (hperm.subset hp)
    have hres_mem := scanGroupsLoop_mem_orig
      ⟨c0.nKeyedNetGroup, 1, c0.m_connected, c0.id, idx0⟩ none tl
      (fun x => x ∈ v)
      ⟨c0, hmem_v (c0, idx0) (List.mem_cons_self ..), rfl, rfl, rfl⟩
      (fun _ hno => by cases hno)
      (fun p hp => hmem_v p (List.mem_cons_of_mem _ hp))
    have hopt := scanGroupsLoop_optimality sorted
      ⟨c0.nKeyedNetGroup, 1, c0.m_connected, c0.id, idx0⟩ none tl
      htl_sorted hhd_le hc0_max
      (by rw [hs]; simp; omega)
      (by
        intro ng hgt
        dsimp only at hgt
        rw [hs]
        have hne : (c0.nKeyedNetGroup == ng) = false := by simp; omega
        simp [hne])
      hRestFirst
      (fun _ hno => by cases hno)
      (by
        intro _ p hp
        rw [hs] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Nat.le_refl _
        · exact hhd_le p hp')
    rcases hres_mem with ⟨c, hcv, hcid, hcng, hcconn⟩
    rcases hopt with ⟨hrcnt, hrmax, hrle, hrtie⟩
    refine ⟨c, hcv, hcid.trans h, ?_, ?_, ?_⟩
    · intro ng
      rw [← hCountEq ng, ← hCountEq c.nKeyedNetGroup, hcng, ← hrcnt]
      exact hrle ng
    · intro x hx hxng
      have hx_idx : ∃ idx, (x, idx) ∈ sorted := by
        have : x ∈ indexed.map Prod.fst := by rw [indexList_map_fst]; exact hx
        rcases List.mem_map.mp this with ⟨p, hp, rfl⟩
        exact ⟨p.2, hperm.symm.subset hp⟩
      rcases hx_idx with ⟨idx, hxs⟩
      rw [hcconn]
      exact hrmax (x, idx) hxs (hxng.trans hcng)
    · intro x hx hxcnt
      have hx_idx : ∃ idx, (x, idx) ∈ sorted := by
        have : x ∈ indexed.map Prod.fst := by rw [indexList_map_fst]; exact hx
        rcases List.mem_map.mp this with ⟨p, hp, rfl⟩
        exact ⟨p.2, hperm.symm.subset hp⟩
      rcases hx_idx with ⟨idx, hxs⟩
      rw [hcconn]
      rw [← hCountEq x.nKeyedNetGroup, ← hCountEq c.nKeyedNetGroup, hcng, ← hrcnt] at hxcnt
      exact hrtie (x, idx) hxs hxcnt

theorem selectNodeToEvict_surviving_optimality
    {cs : List NodeEvictionCandidate} {id : Int}
    (h : selectNodeToEvict cs = some id) :
    let v := applyPreferEvict (survivingAfterProtection cs)
    ∃ c ∈ v, c.id = id ∧
      (∀ ng, countGroup v ng ≤ countGroup v c.nKeyedNetGroup) ∧
      (∀ x ∈ v, x.nKeyedNetGroup = c.nKeyedNetGroup → x.m_connected ≤ c.m_connected) ∧
      (∀ x ∈ v, countGroup v x.nKeyedNetGroup = countGroup v c.nKeyedNetGroup →
        x.m_connected ≤ c.m_connected) := by
  intro v
  rw [selectNodeToEvict_eq] at h
  split at h
  · cases h
  · exact selectFromGroups_optimality (applyPreferEvict_sorted (survivingAfterProtection_sorted cs)) h

theorem selectNodeToEvictWithCost_spec (cs : List NodeEvictionCandidate) :
    (selectNodeToEvictWithCost cs).1 = selectNodeToEvict cs ∧
    (selectNodeToEvictWithCost cs).2.sorts ≤ maxEvictionSorts cs.length ∧
    (selectNodeToEvictWithCost cs).2.comparisons ≤ maxComparisonsBound cs.length ∧
    (selectNodeToEvictWithCost cs).2.totalSteps ≤ maxStepsBound cs.length := by
  refine ⟨rfl, ?_⟩
  unfold selectNodeToEvictWithCost
  dsimp only
  let v1 := protectNoBanConnections cs
  let v2 := protectOutboundConnections v1
  let r3 := eraseLastKElementsWithCost v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT
  let r4 := eraseLastKElementsWithCost r3.1 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
  let r5 := eraseLastKElementsWithCost r4.1 compareNodeTXTime PROTECT_TX_COUNT
  let r6 := eraseLastKElementsWithCost r5.1 compareNodeBlockRelayOnlyTime
    PROTECT_BLOCK_RELAY_ONLY_COUNT (fun n => !n.m_relay_txs && n.fRelevantServices)
  let r7 := eraseLastKElementsWithCost r6.1 compareNodeBlockTime PROTECT_BLOCK_COUNT
  let r8 := protectEvictionCandidatesByRatioWithCost r7.1
  have h1 : v1.length ≤ cs.length := List.length_filter_le _ _
  have h2 : v2.length ≤ cs.length := Nat.le_trans (List.length_filter_le _ _) h1
  have h3 : r3.1.length ≤ cs.length := Nat.le_trans (eraseLastKElements_length_le _ _ _ _) h2
  have h4 : r4.1.length ≤ cs.length := Nat.le_trans (eraseLastKElements_length_le _ _ _ _) h3
  have h5 : r5.1.length ≤ cs.length := Nat.le_trans (eraseLastKElements_length_le _ _ _ _) h4
  have h6 : r6.1.length ≤ cs.length := Nat.le_trans (eraseLastKElements_length_le _ _ _ _) h5
  have h7 : r7.1.length ≤ cs.length := Nat.le_trans (eraseLastKElements_length_le _ _ _ _) h6
  have h8 : r8.1.length ≤ cs.length := by
    have : r8.1.length = r7.1.length - r7.1.length / 2 :=
      protectEvictionCandidatesByRatio_length r7.1
    omega
  have hcost8 := protectEvictionCandidatesByRatioWithCost_cost r7.1
  have hdisadv_mono : maxDisadvantagedSorts r7.1.length ≤ maxDisadvantagedSorts cs.length :=
    maxDisadvantagedSorts_mono h7
  have hlog : ∀ m, m ≤ cs.length → m * ceilLog2 m ≤ cs.length * ceilLog2 cs.length :=
    fun m hm => Nat.mul_le_mul hm (ceilLog2_mono hm)
  have hc3 : r3.2.comparisons ≤ cs.length * ceilLog2 cs.length :=
    Nat.le_trans (mergeSortWithCost_cost_le _ v2) (hlog _ h2)
  have hc4 : r4.2.comparisons ≤ cs.length * ceilLog2 cs.length :=
    Nat.le_trans (mergeSortWithCost_cost_le _ r3.1) (hlog _ h3)
  have hc5 : r5.2.comparisons ≤ cs.length * ceilLog2 cs.length :=
    Nat.le_trans (mergeSortWithCost_cost_le _ r4.1) (hlog _ h4)
  have hc6 : r6.2.comparisons ≤ cs.length * ceilLog2 cs.length :=
    Nat.le_trans (mergeSortWithCost_cost_le _ r5.1) (hlog _ h5)
  have hc7 : r7.2.comparisons ≤ cs.length * ceilLog2 cs.length :=
    Nat.le_trans (mergeSortWithCost_cost_le _ r6.1) (hlog _ h6)
  have hc8 : r8.2.comparisons ≤ (maxDisadvantagedSorts cs.length + 1) * (cs.length * ceilLog2 cs.length) :=
    Nat.le_trans hcost8.2.1 (Nat.mul_le_mul (Nat.add_le_add_right hdisadv_mono 1) (hlog _ h7))
  have hs3 : r3.2.scans ≤ cs.length := by
    change (mergeSortWithCost _ v2).1.length ≤ cs.length
    rw [mergeSortWithCost_length]; exact h2
  have hs4 : r4.2.scans ≤ cs.length := by
    change (mergeSortWithCost _ r3.1).1.length ≤ cs.length
    rw [mergeSortWithCost_length]; exact h3
  have hs5 : r5.2.scans ≤ cs.length := by
    change (mergeSortWithCost _ r4.1).1.length ≤ cs.length
    rw [mergeSortWithCost_length]; exact h4
  have hs6 : r6.2.scans ≤ cs.length := by
    change (mergeSortWithCost _ r5.1).1.length ≤ cs.length
    rw [mergeSortWithCost_length]; exact h5
  have hs7 : r7.2.scans ≤ cs.length := by
    change (mergeSortWithCost _ r6.1).1.length ≤ cs.length
    rw [mergeSortWithCost_length]; exact h6
  have hs8 : r8.2.scans ≤ (5 + maxDisadvantagedSorts cs.length) * cs.length :=
    Nat.le_trans hcost8.2.2 (Nat.mul_le_mul (Nat.add_le_add_left hdisadv_mono 5) h7)
  have hso3 : r3.2.sorts = 1 := rfl
  have hso4 : r4.2.sorts = 1 := rfl
  have hso5 : r5.2.sorts = 1 := rfl
  have hso6 : r6.2.sorts = 1 := rfl
  have hso7 : r7.2.sorts = 1 := rfl
  have hso8 : r8.2.sorts ≤ maxDisadvantagedSorts cs.length + 1 :=
    Nat.le_trans hcost8.1 (Nat.add_le_add_right hdisadv_mono 1)
  have hmul_cmp : maxEvictionSorts cs.length * cs.length * ceilLog2 cs.length =
      (7 + maxDisadvantagedSorts cs.length) * (cs.length * ceilLog2 cs.length) := by
    unfold maxEvictionSorts FIXED_EVICTION_SORTS
    exact Nat.mul_assoc _ _ _
  have hmul_cmp_exp : (7 + maxDisadvantagedSorts cs.length) * (cs.length * ceilLog2 cs.length) =
      6 * (cs.length * ceilLog2 cs.length) +
      (maxDisadvantagedSorts cs.length + 1) * (cs.length * ceilLog2 cs.length) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have hmul_scan_exp : maxScanSlope cs.length * cs.length =
      11 * cs.length + (5 + maxDisadvantagedSorts cs.length) * cs.length := by
    unfold maxScanSlope FIXED_SCAN_SLOPE
    rw [← Nat.add_mul]
    congr 1
    omega
  by_cases hemp : r8.1.isEmpty = true
  · have hemp' : (protectEvictionCandidatesByRatioWithCost
        (eraseLastKElementsWithCost
          (eraseLastKElementsWithCost
            (eraseLastKElementsWithCost
              (eraseLastKElementsWithCost
                (eraseLastKElementsWithCost (protectOutboundConnections (protectNoBanConnections cs))
                  compareNetGroupKeyed PROTECT_NETGROUP_COUNT).1
                reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT).1
              compareNodeTXTime PROTECT_TX_COUNT).1
            compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
            (fun n => !n.m_relay_txs && n.fRelevantServices)).1
          compareNodeBlockTime PROTECT_BLOCK_COUNT).1).1.isEmpty = true := hemp
    simp only [hemp', ↓reduceIte, EvictionCost.add, EvictionCost.totalSteps,
      maxComparisonsBound, maxStepsBound] at *
    rw [hmul_cmp, hmul_cmp_exp, hmul_scan_exp]
    unfold maxEvictionSorts FIXED_EVICTION_SORTS
    dsimp only [v1, v2, r3, r4, r5, r6, r7, r8] at h1 h2 hc3 hc4 hc5 hc6 hc7 hc8 hs3 hs4 hs5 hs6 hs7 hs8 hso3 hso4 hso5 hso6 hso7 hso8 ⊢
    omega
  · have hemp' : (protectEvictionCandidatesByRatioWithCost
        (eraseLastKElementsWithCost
          (eraseLastKElementsWithCost
            (eraseLastKElementsWithCost
              (eraseLastKElementsWithCost
                (eraseLastKElementsWithCost (protectOutboundConnections (protectNoBanConnections cs))
                  compareNetGroupKeyed PROTECT_NETGROUP_COUNT).1
                reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT).1
              compareNodeTXTime PROTECT_TX_COUNT).1
            compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
            (fun n => !n.m_relay_txs && n.fRelevantServices)).1
          compareNodeBlockTime PROTECT_BLOCK_COUNT).1).1.isEmpty = false := by
      cases h : r8.1.isEmpty
      · rfl
      · exact False.elim (hemp h)
    simp only [hemp', Bool.false_eq_true, ↓reduceIte]
    let v9 := applyPreferEvict r8.1
    have h9 : v9.length ≤ cs.length := by
      have : v9.length ≤ r8.1.length := by
        unfold v9 applyPreferEvict
        split
        · exact List.length_filter_le _ _
        · exact Nat.le_refl _
      exact Nat.le_trans this h8
    let r10 := selectFromGroupsWithCost v9
    have hc10 : r10.2.comparisons ≤ cs.length * ceilLog2 cs.length := by
      unfold r10 selectFromGroupsWithCost
      have h := mergeSortWithCost_cost_le (fun a b : NodeEvictionCandidate × Nat =>
        a.1.nKeyedNetGroup < b.1.nKeyedNetGroup) (indexList 0 v9)
      rw [indexList_length] at h
      exact Nat.le_trans h (hlog _ h9)
    have hs10 : r10.2.scans ≤ 2 * cs.length := by
      unfold r10 selectFromGroupsWithCost
      change 2 * v9.length ≤ 2 * cs.length
      omega
    have hso10 : r10.2.sorts = 1 := rfl
    simp only [EvictionCost.add, EvictionCost.totalSteps, maxComparisonsBound, maxStepsBound] at *
    rw [hmul_cmp, hmul_cmp_exp, hmul_scan_exp]
    unfold maxEvictionSorts FIXED_EVICTION_SORTS
    dsimp only [v1, v2, r3, r4, r5, r6, r7, r8, v9, r10] at h1 h2 h8 hc3 hc4 hc5 hc6 hc7 hc8 hc10 hs3 hs4 hs5 hs6 hs7 hs8 hs10 hso3 hso4 hso5 hso6 hso7 hso8 hso10 ⊢
    omega

theorem mainnet_inbound_bound (cs : List NodeEvictionCandidate)
    (hlen : cs.length ≤ MAX_INBOUND_CONNECTIONS) :
    (selectNodeToEvictWithCost cs).2.comparisons ≤ maxComparisonsBound MAX_INBOUND_CONNECTIONS ∧
    (selectNodeToEvictWithCost cs).2.totalSteps ≤ maxStepsBound MAX_INBOUND_CONNECTIONS ∧
    maxComparisonsBound MAX_INBOUND_CONNECTIONS = 95256 ∧
    maxStepsBound MAX_INBOUND_CONNECTIONS = 108864 := by
  have h := selectNodeToEvictWithCost_spec cs
  have hmono_c : maxComparisonsBound cs.length ≤ maxComparisonsBound MAX_INBOUND_CONNECTIONS := by
    unfold maxComparisonsBound
    have h1 := Nat.mul_le_mul (maxEvictionSorts_mono hlen) hlen
    exact Nat.mul_le_mul h1 (ceilLog2_mono hlen)
  have hmono_s : maxStepsBound cs.length ≤ maxStepsBound MAX_INBOUND_CONNECTIONS := by
    unfold maxStepsBound
    have h1 : maxEvictionSorts cs.length * cs.length * ceilLog2 cs.length ≤
        maxEvictionSorts MAX_INBOUND_CONNECTIONS * MAX_INBOUND_CONNECTIONS * ceilLog2 MAX_INBOUND_CONNECTIONS :=
      Nat.mul_le_mul (Nat.mul_le_mul (maxEvictionSorts_mono hlen) hlen) (ceilLog2_mono hlen)
    have h2 : maxScanSlope cs.length * cs.length ≤ maxScanSlope MAX_INBOUND_CONNECTIONS * MAX_INBOUND_CONNECTIONS :=
      Nat.mul_le_mul (maxScanSlope_mono hlen) hlen
    omega
  refine ⟨Nat.le_trans h.2.2.1 hmono_c, Nat.le_trans h.2.2.2 hmono_s, ?_, ?_⟩
  · unfold maxComparisonsBound maxEvictionSorts maxDisadvantagedSorts
    rw [decayPasses_47, ceilLog2_189]; decide
  · unfold maxStepsBound maxEvictionSorts maxScanSlope maxDisadvantagedSorts
    rw [decayPasses_47, ceilLog2_189]; decide

theorem stress_peers_bound (cs : List NodeEvictionCandidate)
    (hlen : cs.length ≤ MAX_STRESS_PEERS) :
    (selectNodeToEvictWithCost cs).2.comparisons ≤ maxComparisonsBound MAX_STRESS_PEERS ∧
    (selectNodeToEvictWithCost cs).2.totalSteps ≤ maxStepsBound MAX_STRESS_PEERS ∧
    maxComparisonsBound MAX_STRESS_PEERS = 2178000 ∧
    maxStepsBound MAX_STRESS_PEERS = 2394000 := by
  have h := selectNodeToEvictWithCost_spec cs
  have hmono_c : maxComparisonsBound cs.length ≤ maxComparisonsBound MAX_STRESS_PEERS := by
    unfold maxComparisonsBound
    have h1 := Nat.mul_le_mul (maxEvictionSorts_mono hlen) hlen
    exact Nat.mul_le_mul h1 (ceilLog2_mono hlen)
  have hmono_s : maxStepsBound cs.length ≤ maxStepsBound MAX_STRESS_PEERS := by
    unfold maxStepsBound
    have h1 : maxEvictionSorts cs.length * cs.length * ceilLog2 cs.length ≤
        maxEvictionSorts MAX_STRESS_PEERS * MAX_STRESS_PEERS * ceilLog2 MAX_STRESS_PEERS :=
      Nat.mul_le_mul (Nat.mul_le_mul (maxEvictionSorts_mono hlen) hlen) (ceilLog2_mono hlen)
    have h2 : maxScanSlope cs.length * cs.length ≤ maxScanSlope MAX_STRESS_PEERS * MAX_STRESS_PEERS :=
      Nat.mul_le_mul (maxScanSlope_mono hlen) hlen
    omega
  refine ⟨Nat.le_trans h.2.2.1 hmono_c, Nat.le_trans h.2.2.2 hmono_s, ?_, ?_⟩
  · unfold maxComparisonsBound maxEvictionSorts maxDisadvantagedSorts
    rw [decayPasses_500, ceilLog2_2000]; decide
  · unfold maxStepsBound maxEvictionSorts maxScanSlope maxDisadvantagedSorts
    rw [decayPasses_500, ceilLog2_2000]; decide

def ValidSorter (srt : Sorter) : Prop :=
  ∀ cmp xs, List.Perm (srt cmp xs) xs ∧
    (StrictWeakOrder cmp → List.Pairwise (fun a b => cmp b a = false) (srt cmp xs))

theorem msorter_valid : ValidSorter msorter :=
  fun _ xs => ⟨mergeSort_perm _ xs, fun hSwo => mergeSort_sorted hSwo xs⟩

theorem sortedAdj_pairwise {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp) :
    ∀ l : List NodeEvictionCandidate, sortedAdj cmp l = true →
      List.Pairwise (fun a b => cmp b a = false) l
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [sortedAdj, Bool.and_eq_true, Bool.not_eq_true'] at h
    have ih := sortedAdj_pairwise hSwo (b :: rest) h.2
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1
    · exact hSwo.trans_incomp y b a ((List.pairwise_cons.mp ih).1 y hy') h.1

theorem stdSorter_valid : ValidSorter stdSorter := by
  intro cmp xs
  unfold stdSorter
  dsimp only
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact ⟨List.isPerm_iff.mp h.1, fun hSwo => sortedAdj_pairwise hSwo _ h.2⟩
  · exact ⟨mergeSort_perm _ xs, fun hSwo => mergeSort_sorted hSwo xs⟩

theorem eraseLastKWith_msorter (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool) (k : Nat)
    (pred : NodeEvictionCandidate → Bool) :
    eraseLastKWith msorter xs cmp k pred = eraseLastKElements xs cmp k pred := rfl

theorem eraseLastKWith_mem {srt : Sorter} (hsrt : ValidSorter srt)
    (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) (pred : NodeEvictionCandidate → Bool) {c : NodeEvictionCandidate}
    (hc : c ∈ eraseLastKWith srt xs cmp k pred) : c ∈ xs := by
  unfold eraseLastKWith at hc
  simp only at hc
  rw [List.mem_append, List.mem_filter] at hc
  have hmem_sorted : c ∈ srt cmp xs := by
    rcases hc with h1 | ⟨h2, _⟩
    · exact List.mem_of_mem_take h1
    · exact List.mem_of_mem_drop h2
  exact (hsrt cmp xs).1.subset hmem_sorted

theorem eraseLastKWith_length_le {srt : Sorter} (hsrt : ValidSorter srt)
    (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) (pred : NodeEvictionCandidate → Bool) :
    (eraseLastKWith srt xs cmp k pred).length ≤ xs.length := by
  unfold eraseLastKWith
  have hl : (srt cmp xs).length = xs.length := (hsrt cmp xs).1.length_eq
  simp only [List.length_append, List.length_take]
  have hfilt := List.length_filter_le (fun n => !pred n)
    ((srt cmp xs).drop ((srt cmp xs).length - min k (srt cmp xs).length))
  simp only [List.length_drop] at hfilt
  omega

theorem eraseLastKWith_length_ge {srt : Sorter} (hsrt : ValidSorter srt)
    (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) (pred : NodeEvictionCandidate → Bool) :
    xs.length - min k xs.length ≤ (eraseLastKWith srt xs cmp k pred).length := by
  unfold eraseLastKWith
  have hl : (srt cmp xs).length = xs.length := (hsrt cmp xs).1.length_eq
  simp only [List.length_append, List.length_take]
  omega

theorem eraseLastKWith_length_true {srt : Sorter} (hsrt : ValidSorter srt)
    (xs : List NodeEvictionCandidate)
    (cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool)
    (k : Nat) :
    (eraseLastKWith srt xs cmp k (fun _ => true)).length = xs.length - min k xs.length := by
  unfold eraseLastKWith
  have hl : (srt cmp xs).length = xs.length := (hsrt cmp xs).1.length_eq
  dsimp only
  have hnil : ((srt cmp xs).drop ((srt cmp xs).length - min k (srt cmp xs).length)).filter
      (fun _ => !true) = [] := by
    rw [List.filter_eq_nil_iff]
    intro _ _
    simp
  rw [hnil, List.append_nil, List.length_take]
  omega

theorem eraseLastKWith_sorted {srt : Sorter} (hsrt : ValidSorter srt)
    {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp)
    (xs : List NodeEvictionCandidate) (k : Nat) (pred : NodeEvictionCandidate → Bool) :
    List.Pairwise (fun a b => cmp b a = false) (eraseLastKWith srt xs cmp k pred) := by
  unfold eraseLastKWith
  simp only
  have hs : List.Pairwise (fun a b => cmp b a = false) (srt cmp xs) := (hsrt cmp xs).2 hSwo
  have hsub : List.Sublist
      ((srt cmp xs).take ((srt cmp xs).length - min k (srt cmp xs).length) ++
        ((srt cmp xs).drop ((srt cmp xs).length - min k (srt cmp xs).length)).filter
          (fun n => !pred n))
      ((srt cmp xs).take ((srt cmp xs).length - min k (srt cmp xs).length) ++
        (srt cmp xs).drop ((srt cmp xs).length - min k (srt cmp xs).length)) :=
    List.Sublist.append (List.Sublist.refl _) List.filter_sublist
  rw [List.take_append_drop] at hsub
  exact hs.sublist hsub

theorem eraseLastKWith_boundary_strict_perm {srt : Sorter} (hsrt : ValidSorter srt)
    {cmp : NodeEvictionCandidate → NodeEvictionCandidate → Bool}
    (hSwo : StrictWeakOrder cmp)
    (xs : List NodeEvictionCandidate) (k : Nat) (pred : NodeEvictionCandidate → Bool)
    (hStrict : isBoundaryStrict xs cmp k = true) :
    List.Perm (eraseLastKWith srt xs cmp k pred) (eraseLastKElements xs cmp k pred) :=
  (boundary_strict_any_sort_perm hSwo xs k pred hStrict (srt cmp xs) (hsrt cmp xs).1
    ((hsrt cmp xs).2 hSwo)).symm

theorem protectByNetPassWith_inv {srt : Sorter} (hsrt : ValidSorter srt)
    (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt perNet : Nat) (protAny : Bool)
    (hnp : numProtected ≤ maxProt)
    (hstep : (perNet = 1 ∧ numProtected < maxProt) ∨
      numProtected + (nets.filter (fun n => n.count > 0)).length * perNet ≤ maxProt) :
    let r := protectByNetPassWith srt nets cs numProtected maxProt perNet protAny
    r.2.2.1 + r.2.1.length = numProtected + cs.length ∧
    r.2.2.1 ≤ maxProt ∧
    numProtected ≤ r.2.2.1 ∧
    (r.2.2.2 = true → protAny = true ∨ numProtected < r.2.2.1) ∧
    (∀ c ∈ r.2.1, c ∈ cs) ∧
    r.1.length = nets.length := by
  induction nets generalizing cs numProtected protAny with
  | nil =>
    simp [protectByNetPassWith, hnp]
  | cons n rest ih =>
    unfold protectByNetPassWith
    dsimp only
    by_cases h0 : n.count = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte]
      have hstep' : (perNet = 1 ∧ numProtected < maxProt) ∨
          numProtected + (rest.filter (fun n => n.count > 0)).length * perNet ≤ maxProt := by
        rcases hstep with h1 | h2
        · exact Or.inl h1
        · right
          simp only [List.filter_cons, h0, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
            ↓reduceIte] at h2
          exact h2
      have hih := ih cs numProtected protAny hnp hstep'
      simpa using hih
    · have hne : (n.count == 0) = false := by simp [h0]
      have hpos : decide (n.count > 0) = true := by simp; omega
      have hfilt_cons : ((n :: rest).filter (fun n => n.count > 0)).length =
          (rest.filter (fun n => n.count > 0)).length + 1 := by
        simp [hpos]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hle1 : (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length ≤ cs.length := eraseLastKWith_length_le hsrt cs _ _ _
      have hge1 : cs.length - min perNet cs.length ≤
        (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length := eraseLastKWith_length_ge hsrt cs _ _ _
      have hmem1 : ∀ c ∈ (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)), c ∈ cs := fun c hc => eraseLastKWith_mem hsrt cs _ _ _ hc
      by_cases hgt : cs.length > (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length
      · simp only [hgt, ↓reduceIte]
        have hdelta_le : cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length ≤ perNet := by omega
        by_cases hreach : numProtected + (cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length) ≥ maxProt
        · simp only [hreach, ↓reduceIte]
          have hnp1_le : numProtected + (cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length) ≤ maxProt := by
            rcases hstep with ⟨h1, hlt⟩ | h2
            · omega
            · rw [hfilt_cons] at h2
              have : ((rest.filter (fun n => n.count > 0)).length + 1) * perNet =
                  (rest.filter (fun n => n.count > 0)).length * perNet + perNet := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
          refine ⟨by omega, hnp1_le, by omega, fun _ => Or.inr (by omega), hmem1, trivial⟩
        · simp only [hreach, ↓reduceIte]
          have hnp1 : numProtected + (cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length) ≤ maxProt := by omega
          have hstep' : (perNet = 1 ∧ numProtected + (cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length) < maxProt) ∨
              numProtected + (cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length) +
                (rest.filter (fun n => n.count > 0)).length * perNet ≤ maxProt := by
            rcases hstep with ⟨h1, _⟩ | h2
            · exact Or.inl ⟨h1, by omega⟩
            · right
              rw [hfilt_cons] at h2
              have : ((rest.filter (fun n => n.count > 0)).length + 1) * perNet =
                  (rest.filter (fun n => n.count > 0)).length * perNet + perNet := by
                rw [Nat.add_mul, Nat.one_mul]
              omega
          have hih := ih (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)) (numProtected + (cs.length - (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length)) true hnp1 hstep'
          rcases hih with ⟨ha, hb, hc, _, he, hf⟩
          refine ⟨by omega, hb, by omega, fun _ => Or.inr (by omega),
            fun c hc' => hmem1 c (he c hc'), by simp [hf]⟩
      · simp only [hgt, ↓reduceIte]
        have heq1 : (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).length = cs.length := by omega
        have hstep' : (perNet = 1 ∧ numProtected < maxProt) ∨
            numProtected + (rest.filter (fun n => n.count > 0)).length * perNet ≤ maxProt := by
          rcases hstep with h1 | h2
          · exact Or.inl h1
          · right
            rw [hfilt_cons] at h2
            have : (rest.filter (fun n => n.count > 0)).length * perNet ≤
                ((rest.filter (fun n => n.count > 0)).length + 1) * perNet :=
              Nat.mul_le_mul_right perNet (Nat.le_succ _)
            omega
        have hih := ih (eraseLastKWith srt cs (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)) numProtected protAny hnp hstep'
        rcases hih with ⟨ha, hb, hc, hd, he, hf⟩
        refine ⟨by omega, hb, hc, hd, fun c hc' => hmem1 c (he c hc'), by simp [hf]⟩

theorem protectByNetLoopWith_inv {srt : Sorter} (hsrt : ValidSorter srt)
    (fuel : Nat) (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt : Nat) (hnp : numProtected ≤ maxProt) :
    let r := protectByNetLoopWith srt fuel nets cs numProtected maxProt
    r.2 + r.1.length = numProtected + cs.length ∧
    r.2 ≤ maxProt ∧
    (∀ c ∈ r.1, c ∈ cs) := by
  induction fuel generalizing nets cs numProtected with
  | zero =>
    simp [protectByNetLoopWith, hnp]
  | succ fuel' ih =>
    unfold protectByNetLoopWith
    dsimp only
    by_cases hdone : numProtected ≥ maxProt
    · simp only [hdone, ↓reduceIte]
      exact ⟨trivial, hnp, fun _ h => h⟩
    · simp only [hdone, ↓reduceIte]
      let numNets := (nets.filter (fun n => n.count > 0)).length
      by_cases hnn0 : numNets = 0
      · have hnn_eq : (nets.filter (fun n => n.count > 0)).length = 0 := hnn0
        simp only [hnn_eq, beq_self_eq_true, ↓reduceIte]
        exact ⟨trivial, hnp, fun _ h => h⟩
      · have hnn_ne : ((nets.filter (fun n => n.count > 0)).length == 0) = false := by
          change (numNets == 0) = false; simp [hnn0]
        simp only [hnn_ne, Bool.false_eq_true, ↓reduceIte]
        let perNet := max ((maxProt - numProtected) / numNets) 1
        have hstep : (perNet = 1 ∧ numProtected < maxProt) ∨ numProtected + numNets * perNet ≤ maxProt := by
          by_cases hdiv : (maxProt - numProtected) / numNets ≤ 1
          · left; exact ⟨by omega, by omega⟩
          · right
            have hper : perNet = (maxProt - numProtected) / numNets := by omega
            rw [hper]
            have hmul : numNets * ((maxProt - numProtected) / numNets) ≤ maxProt - numProtected :=
              Nat.mul_div_le (maxProt - numProtected) numNets
            omega
        have hpass := protectByNetPassWith_inv hsrt nets cs numProtected maxProt perNet false hnp hstep
        rcases hpass with ⟨ha, hb, _, _, he, _⟩
        by_cases hbreak : (!(protectByNetPassWith srt nets cs numProtected maxProt perNet false).2.2.2 ||
            (protectByNetPassWith srt nets cs numProtected maxProt perNet false).2.2.1 >= maxProt) = true
        · simp only [perNet, numNets] at hbreak
          simp only [hbreak, ↓reduceIte]
          exact ⟨ha, hb, he⟩
        · simp only [perNet, numNets] at hbreak
          simp only [hbreak, Bool.false_eq_true, ↓reduceIte]
          have hih := ih (protectByNetPassWith srt nets cs numProtected maxProt perNet false).1
            (protectByNetPassWith srt nets cs numProtected maxProt perNet false).2.1
            (protectByNetPassWith srt nets cs numProtected maxProt perNet false).2.2.1 hb
          rcases hih with ⟨ia, ib, ie⟩
          dsimp only [perNet, numNets] at ha hb ia ib ⊢
          exact ⟨by omega, ib, fun c hc' => he c (ie c hc')⟩

theorem protectRatioWith_length {srt : Sorter} (hsrt : ValidSorter srt)
    (cs : List NodeEvictionCandidate) :
    (protectRatioWith srt cs).length = cs.length - cs.length / 2 := by
  unfold protectRatioWith
  dsimp only
  have hloop := protectByNetLoopWith_inv hsrt (cs.length / 2 / 2)
    (mergeSort (fun a b => a.count < b.count)
      (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length })))
    cs 0 (cs.length / 2 / 2) (Nat.zero_le _)
  rcases hloop with ⟨hsum, hle, _⟩
  rw [eraseLastKWith_length_true hsrt]
  omega

theorem protectRatioWith_mem {srt : Sorter} (hsrt : ValidSorter srt)
    (cs : List NodeEvictionCandidate)
    {c : NodeEvictionCandidate} (hc : c ∈ protectRatioWith srt cs) : c ∈ cs := by
  unfold protectRatioWith at hc
  dsimp only at hc
  have hloop := protectByNetLoopWith_inv hsrt (cs.length / 2 / 2)
    (mergeSort (fun a b => a.count < b.count)
      (initDisadvantagedNets.map (fun n => { n with count := (cs.filter (matchesNet n)).length })))
    cs 0 (cs.length / 2 / 2) (Nat.zero_le _)
  exact hloop.2.2 c (eraseLastKWith_mem hsrt _ _ _ _ hc)

theorem protectRatioWith_sorted {srt : Sorter} (hsrt : ValidSorter srt)
    (cs : List NodeEvictionCandidate) :
    List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) (protectRatioWith srt cs) := by
  unfold protectRatioWith
  dsimp only
  refine (eraseLastKWith_sorted hsrt swo_reverseCompareNodeTimeConnected _ _ _).imp ?_
  intro a b h
  simp only [reverseCompareNodeTimeConnected, decide_eq_false_iff_not] at h
  omega

theorem survivingWith_mem {srt : Sorter} (hsrt : ValidSorter srt)
    {xs : List NodeEvictionCandidate} {c : NodeEvictionCandidate}
    (hc : c ∈ survivingWith srt xs) :
    c ∈ xs ∧ c.m_noban = false ∧ c.m_conn_type = .inbound := by
  unfold survivingWith at hc
  have h1 := protectRatioWith_mem hsrt _ hc
  have h2 := eraseLastKWith_mem hsrt _ _ _ _ h1
  have h3 := eraseLastKWith_mem hsrt _ _ _ _ h2
  have h4 := eraseLastKWith_mem hsrt _ _ _ _ h3
  have h5 := eraseLastKWith_mem hsrt _ _ _ _ h4
  have h6 := eraseLastKWith_mem hsrt _ _ _ _ h5
  have ⟨h7, hconn⟩ := protectOutboundConnections_mem h6
  have ⟨h8, hnoban⟩ := protectNoBanConnections_mem h7
  exact ⟨h8, hnoban, hconn⟩

theorem survivingWith_sorted {srt : Sorter} (hsrt : ValidSorter srt)
    (xs : List NodeEvictionCandidate) :
    List.Pairwise (fun a b => b.m_connected ≤ a.m_connected) (survivingWith srt xs) :=
  protectRatioWith_sorted hsrt _

theorem selectWith_eq (srt : Sorter) (cs : List NodeEvictionCandidate) :
    selectWith srt cs =
      if (survivingWith srt cs).isEmpty then none
      else selectFromGroups (applyPreferEvict (survivingWith srt cs)) := rfl

theorem selectWith_mem {srt : Sorter} (hsrt : ValidSorter srt)
    {cs : List NodeEvictionCandidate} {id : Int}
    (h : selectWith srt cs = some id) :
    ∃ c ∈ cs, c.id = id ∧ c.m_noban = false ∧ c.m_conn_type = .inbound := by
  rw [selectWith_eq] at h
  split at h
  · cases h
  · rcases selectFromGroups_mem h with ⟨c, hc, hid⟩
    have hc_surv := applyPreferEvict_mem hc
    rcases survivingWith_mem hsrt hc_surv with ⟨hmem, hnoban, hconn⟩
    exact ⟨c, hmem, hid, hnoban, hconn⟩

theorem selectWith_prefer_evict (srt : Sorter) {cs : List NodeEvictionCandidate} {id : Int}
    (hany : (survivingWith srt cs).any (fun n => n.prefer_evict) = true)
    (h : selectWith srt cs = some id) :
    ∃ c ∈ survivingWith srt cs, c.id = id ∧ c.prefer_evict = true := by
  rw [selectWith_eq] at h
  split at h
  · cases h
  · rcases selectFromGroups_mem h with ⟨c, hc, hid⟩
    unfold applyPreferEvict at hc
    simp only [hany, ↓reduceIte, List.mem_filter] at hc
    exact ⟨c, hc.1, hid, hc.2⟩

theorem selectWith_some_iff (srt : Sorter) (cs : List NodeEvictionCandidate) :
    (selectWith srt cs).isSome = !(survivingWith srt cs).isEmpty := by
  rw [selectWith_eq]
  by_cases hemp : (survivingWith srt cs).isEmpty = true
  · simp [hemp]
  · simp only [hemp, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [selectFromGroups_isSome_iff]
    have hne : survivingWith srt cs ≠ [] := by
      intro h0; rw [h0] at hemp; simp at hemp
    have hne2 := applyPreferEvict_nonempty hne
    cases h : applyPreferEvict (survivingWith srt cs) with
    | nil => exact False.elim (hne2 h)
    | cons _ _ => rfl

theorem selectWith_some_of_ge_29 {srt : Sorter} (hsrt : ValidSorter srt)
    (cs : List NodeEvictionCandidate)
    (hge : FIXED_PROTECT_TOTAL + 1 ≤
      (protectOutboundConnections (protectNoBanConnections cs)).length) :
    (selectWith srt cs).isSome = true := by
  rw [selectWith_some_iff]
  unfold survivingWith
  let v2 := protectOutboundConnections (protectNoBanConnections cs)
  let v3 := eraseLastKWith srt v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT
  let v4 := eraseLastKWith srt v3 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT
  let v5 := eraseLastKWith srt v4 compareNodeTXTime PROTECT_TX_COUNT
  let v6 := eraseLastKWith srt v5 compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
    (fun n => !n.m_relay_txs && n.fRelevantServices)
  let v7 := eraseLastKWith srt v6 compareNodeBlockTime PROTECT_BLOCK_COUNT
  have h3 : v2.length - 4 ≤ v3.length := by
    have := eraseLastKWith_length_ge hsrt v2 compareNetGroupKeyed PROTECT_NETGROUP_COUNT (fun _ => true)
    change v2.length - min 4 v2.length ≤ v3.length at this; omega
  have h4 : v3.length - 8 ≤ v4.length := by
    have := eraseLastKWith_length_ge hsrt v3 reverseCompareNodeMinPingTime PROTECT_MIN_PING_COUNT (fun _ => true)
    change v3.length - min 8 v3.length ≤ v4.length at this; omega
  have h5 : v4.length - 4 ≤ v5.length := by
    have := eraseLastKWith_length_ge hsrt v4 compareNodeTXTime PROTECT_TX_COUNT (fun _ => true)
    change v4.length - min 4 v4.length ≤ v5.length at this; omega
  have h6 : v5.length - 8 ≤ v6.length := by
    have := eraseLastKWith_length_ge hsrt v5 compareNodeBlockRelayOnlyTime PROTECT_BLOCK_RELAY_ONLY_COUNT
      (fun n => !n.m_relay_txs && n.fRelevantServices)
    change v5.length - min 8 v5.length ≤ v6.length at this; omega
  have h7 : v6.length - 4 ≤ v7.length := by
    have := eraseLastKWith_length_ge hsrt v6 compareNodeBlockTime PROTECT_BLOCK_COUNT (fun _ => true)
    change v6.length - min 4 v6.length ≤ v7.length at this; omega
  have h8 : (protectRatioWith srt v7).length = v7.length - v7.length / 2 :=
    protectRatioWith_length hsrt v7
  have h2ge : 29 ≤ v2.length := by
    change 28 + 1 ≤ v2.length at hge; omega
  have hpos : 0 < (protectRatioWith srt v7).length := by omega
  cases h : protectRatioWith srt v7 with
  | nil => rw [h] at hpos; simp at hpos
  | cons _ _ => rfl

theorem selectWith_surviving_optimality {srt : Sorter} (hsrt : ValidSorter srt)
    {cs : List NodeEvictionCandidate} {id : Int}
    (h : selectWith srt cs = some id) :
    let v := applyPreferEvict (survivingWith srt cs)
    ∃ c ∈ v, c.id = id ∧
      (∀ ng, countGroup v ng ≤ countGroup v c.nKeyedNetGroup) ∧
      (∀ x ∈ v, x.nKeyedNetGroup = c.nKeyedNetGroup → x.m_connected ≤ c.m_connected) ∧
      (∀ x ∈ v, countGroup v x.nKeyedNetGroup = countGroup v c.nKeyedNetGroup →
        x.m_connected ≤ c.m_connected) := by
  intro v
  rw [selectWith_eq] at h
  split at h
  · cases h
  · exact selectFromGroups_optimality (applyPreferEvict_sorted (survivingWith_sorted hsrt cs)) h

theorem protectByNetPassWith_msorter (nets : List DisadvantagedNet) (cs : List NodeEvictionCandidate)
    (numProtected maxProt perNet : Nat) (protAny : Bool) :
    protectByNetPassWith msorter nets cs numProtected maxProt perNet protAny =
      let r := protectByNetPassWithCost nets cs numProtected maxProt perNet protAny
      (r.1, r.2.1, r.2.2.1, r.2.2.2.1) := by
  induction nets generalizing cs numProtected protAny with
  | nil => rfl
  | cons n rest ih =>
    simp only [protectByNetPassWith, protectByNetPassWithCost, eraseLastKWith_msorter, eraseLastKElements]
    by_cases h0 : (n.count == 0) = true
    · simp only [h0, ↓reduceIte, ih]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hgt : cs.length > (eraseLastKElementsWithCost cs (compareNodeNetworkTime n.isLocal n.net)
          perNet (matchesNet n)).1.length
      · simp only [hgt, ↓reduceIte]
        by_cases hge : numProtected + (cs.length - (eraseLastKElementsWithCost cs
            (compareNodeNetworkTime n.isLocal n.net) perNet (matchesNet n)).1.length) ≥ maxProt
        · simp only [hge, ↓reduceIte]
        · simp only [hge, ↓reduceIte, ih]
      · simp only [hgt, ↓reduceIte, ih]

theorem protectByNetLoopWith_msorter (fuel : Nat) (nets : List DisadvantagedNet)
    (cs : List NodeEvictionCandidate) (numProtected maxProt : Nat) :
    protectByNetLoopWith msorter fuel nets cs numProtected maxProt =
      let r := protectByNetLoopWithCost fuel nets cs numProtected maxProt
      (r.1, r.2.1) := by
  induction fuel generalizing nets cs numProtected with
  | zero => rfl
  | succ fuel' ih =>
    simp only [protectByNetLoopWith, protectByNetLoopWithCost, protectByNetPassWith_msorter]
    by_cases h1 : numProtected ≥ maxProt
    · simp only [h1, ↓reduceIte]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : ((nets.filter (fun n => n.count > 0)).length == 0) = true
      · simp only [h2, ↓reduceIte]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (!(protectByNetPassWithCost nets cs numProtected maxProt
          (max ((maxProt - numProtected) / (nets.filter (fun n => n.count > 0)).length) 1) false).2.2.2.1 ||
          decide ((protectByNetPassWithCost nets cs numProtected maxProt
          (max ((maxProt - numProtected) / (nets.filter (fun n => n.count > 0)).length) 1) false).2.2.1 ≥ maxProt)) = true
        · simp only [h3, ↓reduceIte]
        · simp only [h3, Bool.false_eq_true, ↓reduceIte, ih]

theorem protectRatioWith_msorter (cs : List NodeEvictionCandidate) :
    protectRatioWith msorter cs = protectEvictionCandidatesByRatio cs := by
  simp only [protectRatioWith, protectEvictionCandidatesByRatio,
    protectEvictionCandidatesByRatioWithCost, protectByNetLoopWith_msorter, eraseLastKWith_msorter,
    eraseLastKElements]

theorem survivingWith_msorter (xs : List NodeEvictionCandidate) :
    survivingWith msorter xs = survivingAfterProtection xs := by
  simp only [survivingWith, survivingAfterProtection, protectRatioWith_msorter, eraseLastKWith_msorter]

theorem selectWith_msorter (xs : List NodeEvictionCandidate) :
    selectWith msorter xs = selectNodeToEvict xs := by
  rw [selectWith_eq, selectNodeToEvict_eq, survivingWith_msorter]

theorem max_inbound_connections_eq : MAX_INBOUND_CONNECTIONS = 189 := rfl

theorem max_stress_peers_eq : MAX_STRESS_PEERS = 2000 := rfl

theorem mainnet_inbound_comparisons_bound (cs : List NodeEvictionCandidate)
    (hlen : cs.length ≤ MAX_INBOUND_CONNECTIONS) :
    (selectNodeToEvictWithCost cs).2.comparisons ≤ 95256 :=
  (mainnet_inbound_bound cs hlen).2.2.1 ▸ (mainnet_inbound_bound cs hlen).1

theorem mainnet_inbound_total_steps_bound (cs : List NodeEvictionCandidate)
    (hlen : cs.length ≤ MAX_INBOUND_CONNECTIONS) :
    (selectNodeToEvictWithCost cs).2.totalSteps ≤ 108864 :=
  (mainnet_inbound_bound cs hlen).2.2.2 ▸ (mainnet_inbound_bound cs hlen).2.1

theorem stress_peers_comparisons_bound (cs : List NodeEvictionCandidate)
    (hlen : cs.length ≤ MAX_STRESS_PEERS) :
    (selectNodeToEvictWithCost cs).2.comparisons ≤ 2178000 :=
  (stress_peers_bound cs hlen).2.2.1 ▸ (stress_peers_bound cs hlen).1

theorem stress_peers_total_steps_bound (cs : List NodeEvictionCandidate)
    (hlen : cs.length ≤ MAX_STRESS_PEERS) :
    (selectNodeToEvictWithCost cs).2.totalSteps ≤ 2394000 :=
  (stress_peers_bound cs hlen).2.2.2 ▸ (stress_peers_bound cs hlen).2.1

end Eviction
