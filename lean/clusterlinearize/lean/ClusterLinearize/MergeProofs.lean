import ClusterLinearize.Proofs
import ClusterLinearize.SflOptProofs

open Common
open Common.ChunkLinearize hiding chunkLinearization postLinearizePass postLinearize TopoValid chunkLinearization_sum chunkLinearization_allPos chunkLinearization_monotone postLinearizePass_preserves_topo_fwd postLinearizePass_preserves_topo_bwd postLinearize_preserves_topo postLinearizePass_fwd_never_worsens postLinearizePass_bwd_never_worsens postLinearize_never_worsens

namespace ClusterLinearize

theorem absorbChunkTxs_props (g : DepGraph) (curTxs : List Nat) (curFr : FeeFrac)
    (acc : List (List Nat × FeeFrac))
    (hcurNe : curTxs ≠ []) (hcurFr : curFr = sumFeeFrac (curTxs.map g.feeRate))
    (hcurPos : AllPos (curTxs.map g.feeRate))
    (hcurStr : StrongPrefixInv (curTxs.map g.feeRate))
    (hacc : ∀ p ∈ acc, p.1 ≠ [] ∧ p.2 = sumFeeFrac (p.1.map g.feeRate) ∧
      AllPos (p.1.map g.feeRate) ∧ StrongPrefixInv (p.1.map g.feeRate)) :
    (((absorbChunkTxs curTxs curFr acc).reverse.map Prod.fst).flatten =
      ((acc.reverse.map Prod.fst).flatten ++ curTxs)) ∧
    ((absorbChunkTxs curTxs curFr acc).map Prod.snd = absorbChunk curFr (acc.map Prod.snd)) ∧
    (∀ p ∈ absorbChunkTxs curTxs curFr acc, p.1 ≠ [] ∧ p.2 = sumFeeFrac (p.1.map g.feeRate) ∧
      AllPos (p.1.map g.feeRate) ∧ StrongPrefixInv (p.1.map g.feeRate)) := by
  induction acc generalizing curTxs curFr with
  | nil =>
    simp [absorbChunkTxs, absorbChunk, hcurNe, hcurFr, hcurPos, hcurStr]
  | cons top rest ih =>
    rcases top with ⟨topTxs, topFr⟩
    have ⟨htNe, htFr, htPos, htStr⟩ := hacc (topTxs, topFr) (List.mem_cons_self ..)
    dsimp only at htNe htFr htPos htStr
    have hrest : ∀ p ∈ rest, p.1 ≠ [] ∧ p.2 = sumFeeFrac (p.1.map g.feeRate) ∧
        AllPos (p.1.map g.feeRate) ∧ StrongPrefixInv (p.1.map g.feeRate) :=
      fun p hp => hacc p (List.mem_cons_of_mem _ hp)
    simp only [absorbChunkTxs, absorbChunk, List.map_cons]
    by_cases hlt : feeRateLt topFr curFr = true
    · simp only [hlt, ↓reduceIte]
      have hmNe : topTxs ++ curTxs ≠ [] := by simp [htNe]
      have hmFr : FeeFrac.add topFr curFr = sumFeeFrac ((topTxs ++ curTxs).map g.feeRate) := by
        rw [List.map_append, sumFeeFrac_append, htFr, hcurFr]
      have hmPos : AllPos ((topTxs ++ curTxs).map g.feeRate) := by
        rw [List.map_append]; exact allPos_append htPos hcurPos
      have hmStr : StrongPrefixInv ((topTxs ++ curTxs).map g.feeRate) := by
        rw [List.map_append]
        apply strongPrefixInv_append (topTxs.map g.feeRate) (curTxs.map g.feeRate)
          htPos hcurPos (by simp [htNe]) (by simp [hcurNe]) htStr hcurStr
        rwa [← htFr, ← hcurFr]
      have ⟨h1, h2, h3⟩ := ih (topTxs ++ curTxs) (FeeFrac.add topFr curFr) hmNe hmFr hmPos hmStr hrest
      refine ⟨?_, h2, h3⟩
      rw [h1]
      simp [List.reverse_cons, List.map_append, List.flatten_append, List.append_assoc]
    · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, rfl, ?_⟩
      · simp [List.reverse_cons, List.map_append, List.flatten_append, List.append_assoc]
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hr
        · exact ⟨hcurNe, hcurFr, hcurPos, hcurStr⟩
        · exact ⟨htNe, htFr, htPos, htStr⟩
        · exact hrest p hr

theorem chunkTxsRev_props (g : DepGraph) (xs : List Nat) (acc : List (List Nat × FeeFrac))
    (hxs : AllPos (xs.map g.feeRate))
    (hacc : ∀ p ∈ acc, p.1 ≠ [] ∧ p.2 = sumFeeFrac (p.1.map g.feeRate) ∧
      AllPos (p.1.map g.feeRate) ∧ StrongPrefixInv (p.1.map g.feeRate)) :
    (((chunkTxsRev g xs acc).reverse.map Prod.fst).flatten =
      ((acc.reverse.map Prod.fst).flatten ++ xs)) ∧
    ((chunkTxsRev g xs acc).map Prod.snd = chunkListRev (xs.map g.feeRate) (acc.map Prod.snd)) ∧
    (∀ p ∈ chunkTxsRev g xs acc, p.1 ≠ [] ∧ p.2 = sumFeeFrac (p.1.map g.feeRate) ∧
      AllPos (p.1.map g.feeRate) ∧ StrongPrefixInv (p.1.map g.feeRate)) := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨by simp [chunkTxsRev], by simp [chunkTxsRev, chunkListRev], ?_⟩
    simpa [chunkTxsRev] using hacc
  | cons x rest ih =>
    have hxPos : 0 < (g.feeRate x).size := hxs (g.feeRate x) (by simp)
    have hrestPos : AllPos (rest.map g.feeRate) := fun f hf => hxs f (by simp [hf])
    have hxAll : AllPos ([x].map g.feeRate) := fun f hf => by simp at hf; subst hf; exact hxPos
    have hxFr : g.feeRate x = sumFeeFrac ([x].map g.feeRate) := by
      simp [sumFeeFrac, FeeFrac.empty, FeeFrac.add]
    have ⟨ha1, ha2, ha3⟩ := absorbChunkTxs_props g [x] (g.feeRate x) acc (by simp) hxFr hxAll
      (strongPrefixInv_singleton (g.feeRate x)) hacc
    have ⟨h1, h2, h3⟩ := ih (absorbChunkTxs [x] (g.feeRate x) acc) hrestPos ha3
    simp only [chunkTxsRev, chunkListRev, List.map_cons]
    refine ⟨?_, ?_, h3⟩
    · rw [h1, ha1, List.append_assoc]; rfl
    · rw [h2, ha2]

theorem chunkTxsList_props (g : DepGraph) (lin : List Nat) (hpos : AllPos (lin.map g.feeRate)) :
    (((chunkTxsList g lin).map Prod.fst).flatten = lin) ∧
    ((chunkTxsList g lin).map Prod.snd = chunkLinearization g lin) ∧
    (∀ p ∈ chunkTxsList g lin, p.1 ≠ [] ∧ p.2 = sumFeeFrac (p.1.map g.feeRate) ∧
      AllPos (p.1.map g.feeRate) ∧ StrongPrefixInv (p.1.map g.feeRate)) := by
  unfold chunkTxsList chunkLinearization Common.ChunkLinearize.chunkLinearization DepGraph.toGraphOps chunkList
  have ⟨h1, h2, h3⟩ := chunkTxsRev_props g lin [] hpos (fun _ h => by simp at h)
  refine ⟨?_, ?_, ?_⟩
  · simp only [List.reverse_nil, List.map_nil, List.flatten_nil, List.nil_append] at h1
    exact h1
  · rw [List.map_reverse, h2]; rfl
  · intro p hp
    exact h3 p (List.mem_reverse.mp hp)

theorem firstChunkOf_props (g : DepGraph) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) (hne : lin ≠ []) :
    ∃ rest,
      lin = (firstChunkOf g lin).1 ++ rest ∧
      (firstChunkOf g lin).1 ≠ [] ∧
      (firstChunkOf g lin).2 = sumFeeFrac ((firstChunkOf g lin).1.map g.feeRate) ∧
      StrongPrefixInv ((firstChunkOf g lin).1.map g.feeRate) ∧
      (∃ csRest, chunkLinearization g lin = (firstChunkOf g lin).2 :: csRest) := by
  have ⟨hflat, hsnd, hall⟩ := chunkTxsList_props g lin hpos
  unfold firstChunkOf
  cases hch : chunkTxsList g lin with
  | nil =>
    rw [hch] at hflat
    simp at hflat
    exact absurd hflat hne
  | cons p ps =>
    rw [hch] at hflat hsnd hall
    have hp := hall p (List.mem_cons_self ..)
    refine ⟨(ps.map Prod.fst).flatten, ?_, hp.1, hp.2.1, hp.2.2.2, ps.map Prod.snd, ?_⟩
    · simp only [List.map_cons, List.flatten_cons] at hflat
      exact hflat.symm
    · simp only [List.map_cons] at hsnd
      exact hsnd.symm

theorem evalDiagram_at_prefix_ge (xs : List FeeFrac) (hxs : AllPos xs)
    (pre suf : List FeeFrac) (hsplit : xs = pre ++ suf) :
    QVal.eqv (evalDiagram xs hxs (sumFeeFrac pre).size 1 (by omega))
      ⟨(sumFeeFrac pre).fee, 1, by omega⟩ := by
  have hprePos : AllPos pre := fun f hf => hxs f (by rw [hsplit]; exact List.mem_append_left _ hf)
  have hsufPos : AllPos suf := fun f hf => hxs f (by rw [hsplit]; exact List.mem_append_right _ hf)
  have hcongr := evalDiagram_congr hsplit hxs (allPos_append hprePos hsufPos) (sumFeeFrac pre).size 1 (by omega)
  have hge := evalDiagramFrom_append_ge pre suf hprePos hsufPos FeeFrac.empty (sumFeeFrac pre).size 1 (by omega)
    (by simp [FeeFrac.empty])
  have hadd : FeeFrac.add FeeFrac.empty (sumFeeFrac pre) = sumFeeFrac pre := by
    cases sumFeeFrac pre; simp [FeeFrac.empty, FeeFrac.add]
  rw [hadd] at hge
  have hstart := evalDiagramFrom_at_start suf hsufPos (sumFeeFrac pre) 1 (by omega)
  simp only [Int.mul_one] at hstart
  exact QVal.eqv_trans hcongr (QVal.eqv_trans hge hstart)

theorem prefix_legendre_le_chunkList (xs : List FeeFrac) (hxs : AllPos xs)
    (pre suf : List FeeFrac) (hsplit : xs = pre ++ suf) (p q : Int) (hq : 0 < q) :
    (sumFeeFrac pre).fee * q - p * (sumFeeFrac pre).size ≤
      legendreExcess (chunkList xs) p q := by
  have hprePos : AllPos pre := fun f hf => hxs f (by rw [hsplit]; exact List.mem_append_left _ hf)
  have hsufPos : AllPos suf := fun f hf => hxs f (by rw [hsplit]; exact List.mem_append_right _ hf)
  have hpreNN : 0 ≤ (sumFeeFrac pre).size := allPos_sum_nonneg pre hprePos
  have hsufNN : 0 ≤ (sumFeeFrac suf).size := allPos_sum_nonneg suf hsufPos
  have hszLe : (sumFeeFrac pre).size ≤ (sumFeeFrac (chunkList xs)).size * 1 := by
    rw [chunkList_sum, hsplit, sumFeeFrac_append]
    simp only [FeeFrac.add, Int.mul_one]; omega
  have hraw := evalDiagram_at_prefix_ge xs hxs pre suf hsplit
  have hge := evalDiagram_chunkList_ge_raw xs hxs (sumFeeFrac pre).size 1 (by omega) hpreNN
  have hleQ : QVal.le ⟨(sumFeeFrac pre).fee, 1, by omega⟩
      (evalDiagram (chunkList xs) (chunkList_allPos xs hxs) (sumFeeFrac pre).size 1 (by omega)) :=
    QVal.le_of_eqv_left (QVal.eqv_symm hraw) hge
  have hup := evalDiagram_legendre_upper (chunkList xs) (chunkList_allPos xs hxs)
    (sumFeeFrac pre).size 1 (by omega) hpreNN hszLe p q hq
  let v := evalDiagram (chunkList xs) (chunkList_allPos xs hxs) (sumFeeFrac pre).size 1 (by omega)
  change (sumFeeFrac pre).fee * v.den ≤ v.num * 1 at hleQ
  change v.num * q * 1 - p * (sumFeeFrac pre).size * v.den ≤ legendreExcess (chunkList xs) p q * 1 * v.den at hup
  have hmul : (sumFeeFrac pre).fee * v.den * q ≤ v.num * q := by
    have := Int.mul_le_mul_of_nonneg_right hleQ (Int.le_of_lt hq)
    simpa [Int.mul_one] using this
  have he1 : (sumFeeFrac pre).fee * v.den * q = (sumFeeFrac pre).fee * q * v.den := by
    rw [Int.mul_assoc, Int.mul_comm v.den q, ← Int.mul_assoc]
  rw [he1] at hmul
  have hsub : ((sumFeeFrac pre).fee * q - p * (sumFeeFrac pre).size) * v.den ≤
      legendreExcess (chunkList xs) p q * v.den := by
    rw [Int.sub_mul]
    simp only [Int.mul_one] at hup
    omega
  exact int_mul_le_of_pos v.hden hsub

theorem firstChunkOf_ge_prefix (g : DepGraph) (lin : List Nat) (hpos : AllPos (lin.map g.feeRate))
    (hne : lin ≠ []) (pre suf : List Nat) (hsplit : lin = pre ++ suf) :
    feeRateLe (sumFeeFrac (pre.map g.feeRate)) (firstChunkOf g lin).2 = true := by
  obtain ⟨_, _, _, _, _, csRest, hch⟩ := firstChunkOf_props g lin hpos hne
  have hchPos := chunkLinearization_allPos g lin hpos
  have hchMono := chunkLinearization_monotone g lin
  rw [hch] at hchPos hchMono
  have hcPos : 0 < (firstChunkOf g lin).2.size := hchPos _ (List.mem_cons_self ..)
  have hprePos : AllPos (pre.map g.feeRate) := fun f hf => hpos f (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hf)
  have hpreNN : 0 ≤ (sumFeeFrac (pre.map g.feeRate)).size := allPos_sum_nonneg _ hprePos
  have hraw := evalDiagram_at_prefix_ge (lin.map g.feeRate) hpos (pre.map g.feeRate) (suf.map g.feeRate)
    (by rw [hsplit, List.map_append])
  have hge := evalDiagram_chunkList_ge_raw (lin.map g.feeRate) hpos (sumFeeFrac (pre.map g.feeRate)).size 1 (by omega) hpreNN
  have hle1 : QVal.le ⟨(sumFeeFrac (pre.map g.feeRate)).fee, 1, by omega⟩
      (evalDiagram ((firstChunkOf g lin).2 :: csRest) hchPos (sumFeeFrac (pre.map g.feeRate)).size 1 (by omega)) := by
    have hcongr := evalDiagram_congr hch (chunkLinearization_allPos g lin hpos) hchPos
      (sumFeeFrac (pre.map g.feeRate)).size 1 (by omega)
    exact QVal.le_of_eqv_left (QVal.eqv_symm hraw) (QVal.le_of_eqv_right (QVal.eqv_symm hcongr) hge)
  have hpreLe : (sumFeeFrac (pre.map g.feeRate)).size ≤
      (FeeFrac.empty.size + (sumFeeFrac ((firstChunkOf g lin).2 :: csRest)).size) * 1 := by
    rw [← hch, chunkLinearization_sum, hsplit, List.map_append, sumFeeFrac_append]
    have hsufNN : 0 ≤ (sumFeeFrac (suf.map g.feeRate)).size :=
      allPos_sum_nonneg _ (fun f hf => hpos f (by rw [hsplit, List.map_append]; exact List.mem_append_right _ hf))
    simp only [FeeFrac.empty, FeeFrac.add, Int.zero_add, Int.mul_one]; omega
  have hle2 := monotone_eval_le_head_line (firstChunkOf g lin).2 csRest hchPos hchMono
    FeeFrac.empty (sumFeeFrac (pre.map g.feeRate)).size 1 (by omega)
    (by simp [FeeFrac.empty]; exact hpreNN) hpreLe
  have hle3 := QVal.le_trans hle1 hle2
  unfold QVal.le supportingLine at hle3
  unfold feeRateLe
  simp only [FeeFrac.empty, Int.zero_mul, Int.mul_zero, Int.sub_zero, Int.zero_add, Int.mul_one] at hle3
  exact decide_eq_true hle3

theorem evalDiagram_chunkList_le_of_prefix_legendre (xs cs : List FeeFrac)
    (hxs : AllPos xs) (hcs : AllPos cs) (hm : MonotoneChunks cs)
    (hsum : sumFeeFrac xs = sumFeeFrac cs)
    (hpre : ∀ (pre suf : List FeeFrac), xs = pre ++ suf →
      ∀ p q : Int, 0 < q → (sumFeeFrac pre).fee * q - p * (sumFeeFrac pre).size ≤ legendreExcess cs p q) :
    (compareChunks cs (chunkList xs)).isGe = true := by
  have hrawLe : ∀ x d (hd : 0 < d), 0 ≤ x →
      QVal.le (evalDiagram xs hxs x d hd) (evalDiagram cs hcs x d hd) := by
    intro x d hd hx
    by_cases hxS : x ≤ (sumFeeFrac cs).size * d
    · obtain ⟨p, q, hq, hexact⟩ := evalDiagram_monotone_legendre_exact cs hcs hm x d hd hx hxS
      have hseg : ∀ (pre suf : List FeeFrac) (hSuf : AllPos suf),
          xs = pre ++ suf → (sumFeeFrac pre).size * d ≤ x →
          let v := evalDiagramFrom suf hSuf (sumFeeFrac pre) x d hd
          v.num * q * d - p * x * v.den ≤ legendreExcess cs p q * d * v.den := by
        intro pre suf
        induction suf generalizing pre with
        | nil =>
          intro _ hsp hge
          have hsz : (sumFeeFrac cs).size = (sumFeeFrac pre).size := by rw [← hsum, hsp, List.append_nil]
          have hxeq : x = (sumFeeFrac pre).size * d := by rw [hsz] at hxS; omega
          simp only [evalDiagramFrom]
          have hp := hpre pre [] hsp p q hq
          rw [hxeq]
          have e1 : (sumFeeFrac pre).fee * q * d - p * ((sumFeeFrac pre).size * d) * 1 =
              ((sumFeeFrac pre).fee * q - p * (sumFeeFrac pre).size) * d := by
            rw [Int.mul_one, Int.sub_mul, ← Int.mul_assoc p]
          rw [e1, Int.mul_one]
          exact Int.mul_le_mul_of_nonneg_right hp (Int.le_of_lt hd)
        | cons y ys ih =>
          intro hSuf hsp hge
          have hyPos := hSuf y (List.mem_cons_self ..)
          have hysPos : AllPos ys := fun f hf => hSuf f (List.mem_cons_of_mem y hf)
          simp only [evalDiagramFrom]
          by_cases hle : x ≤ ((sumFeeFrac pre).size + y.size) * d
          · simp only [hle, ↓reduceIte]
            have hp0 := hpre pre (y :: ys) hsp p q hq
            have hp1 := hpre (pre ++ [y]) ys (by rw [hsp]; simp [List.append_assoc]) p q hq
            rw [sumFeeFrac_append] at hp1
            simp only [sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero] at hp1
            let P := sumFeeFrac pre
            let M := legendreExcess cs p q
            have h0 : P.fee * q - p * P.size ≤ M := hp0
            have h1 : (P.fee + y.fee) * q - p * (P.size + y.size) ≤ M := hp1
            have hdx0 : 0 ≤ x - P.size * d := by change 0 ≤ x - (sumFeeFrac pre).size * d; omega
            have hdx1 : 0 ≤ y.size * d - (x - P.size * d) := by
              change 0 ≤ y.size * d - (x - (sumFeeFrac pre).size * d); rw [Int.add_mul] at hle; omega
            have hconv : (y.size * d - (x - P.size * d)) * (P.fee * q - p * P.size) +
                (x - P.size * d) * ((P.fee + y.fee) * q - p * (P.size + y.size)) ≤
                y.size * d * M := by
              have ha := Int.mul_le_mul_of_nonneg_left h0 hdx1
              have hb := Int.mul_le_mul_of_nonneg_left h1 hdx0
              have hsumW : (y.size * d - (x - P.size * d)) * M + (x - P.size * d) * M = y.size * d * M := by
                rw [← Int.add_mul]; congr 1; omega
              omega
            have hnumEq : (P.fee * y.size - y.fee * P.size) * d + y.fee * x =
                P.fee * (y.size * d) + y.fee * (x - P.size * d) := by
              rw [Int.sub_mul, Int.mul_sub, Int.mul_assoc P.fee y.size d, Int.mul_assoc y.fee P.size d]
              omega
            have hidentL : ((P.fee * y.size - y.fee * P.size) * d + y.fee * x) * q * d - p * x * (y.size * d) =
                d * ((y.size * d - (x - P.size * d)) * (P.fee * q - p * P.size) +
                  (x - P.size * d) * ((P.fee + y.fee) * q - p * (P.size + y.size))) := by
              rw [hnumEq]
              have e0 : (y.size * d - (x - P.size * d)) * (P.fee * q - p * P.size) +
                  (x - P.size * d) * ((P.fee + y.fee) * q - p * (P.size + y.size)) =
                  y.size * d * (P.fee * q - p * P.size) + (x - P.size * d) * (y.fee * q - p * y.size) := by
                rw [Int.sub_mul (y.size * d) (x - P.size * d) (P.fee * q - p * P.size)]
                rw [Int.add_mul P.fee y.fee q, Int.mul_add p P.size y.size]
                rw [Int.mul_sub (x - P.size * d) (P.fee * q) (p * P.size)]
                rw [Int.mul_sub (x - P.size * d) (P.fee * q + y.fee * q) (p * P.size + p * y.size)]
                rw [Int.mul_add (x - P.size * d) (P.fee * q) (y.fee * q)]
                rw [Int.mul_add (x - P.size * d) (p * P.size) (p * y.size)]
                rw [Int.mul_sub (x - P.size * d) (y.fee * q) (p * y.size)]
                omega
              rw [e0]
              have e1 : (P.fee * (y.size * d) + y.fee * (x - P.size * d)) * q * d =
                  d * (y.size * d * (P.fee * q) + (x - P.size * d) * (y.fee * q)) := by
                rw [Int.add_mul, Int.add_mul, Int.mul_add]
                congr 1
                · rw [Int.mul_assoc P.fee (y.size * d) q, Int.mul_comm (y.size * d) q]
                  rw [← Int.mul_assoc P.fee q (y.size * d), Int.mul_comm (P.fee * q) (y.size * d), Int.mul_comm _ d]
                · rw [Int.mul_assoc y.fee (x - P.size * d) q, Int.mul_comm (x - P.size * d) q]
                  rw [← Int.mul_assoc y.fee q (x - P.size * d), Int.mul_comm (y.fee * q) (x - P.size * d), Int.mul_comm _ d]
              have e2 : p * x * (y.size * d) =
                  d * (y.size * d * (p * P.size) + (x - P.size * d) * (p * y.size)) := by
                have hxsp : x = P.size * d + (x - P.size * d) := by omega
                conv => lhs; rw [hxsp]
                rw [Int.mul_add, Int.add_mul, Int.mul_add]
                congr 1
                · rw [← Int.mul_assoc p P.size d, Int.mul_assoc (p * P.size) d (y.size * d)]
                  rw [Int.mul_comm d (y.size * d), ← Int.mul_assoc (p * P.size) (y.size * d) d]
                  rw [Int.mul_comm (p * P.size) (y.size * d), Int.mul_comm _ d]
                · rw [Int.mul_assoc p (x - P.size * d) (y.size * d)]
                  rw [Int.mul_comm (x - P.size * d) (y.size * d), ← Int.mul_assoc p (y.size * d) (x - P.size * d)]
                  rw [← Int.mul_assoc p y.size d, Int.mul_assoc (p * y.size) d (x - P.size * d)]
                  rw [Int.mul_comm d (x - P.size * d), ← Int.mul_assoc (p * y.size) (x - P.size * d) d]
                  rw [Int.mul_comm (p * y.size) (x - P.size * d), Int.mul_comm _ d]
              rw [e1, e2, ← Int.mul_sub]
              congr 1
              rw [Int.mul_sub, Int.mul_sub]; omega
            have hidentR : M * d * (y.size * d) = d * (y.size * d * M) := by
              rw [Int.mul_assoc M d (y.size * d), Int.mul_comm d (y.size * d)]
              rw [← Int.mul_assoc M (y.size * d) d, Int.mul_comm M (y.size * d), Int.mul_comm _ d]
            change ((P.fee * y.size - y.fee * P.size) * d + y.fee * x) * q * d - p * x * (y.size * d) ≤ M * d * (y.size * d)
            rw [hidentL, hidentR]
            exact Int.mul_le_mul_of_nonneg_left hconv (Int.le_of_lt hd)
          · simp only [hle, ↓reduceIte]
            have haddEq : FeeFrac.add (sumFeeFrac pre) y = sumFeeFrac (pre ++ [y]) := by
              rw [sumFeeFrac_append]; simp only [sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.add_zero]
            have hge' : (sumFeeFrac (pre ++ [y])).size * d ≤ x := by
              rw [← haddEq]; simp only [FeeFrac.add]; omega
            have hrec := ih (pre ++ [y]) (fun f hf => hSuf f (by simp [hf])) (by rw [hsp]; simp [List.append_assoc]) hge'
            simpa only [haddEq] using hrec
      have hup := hseg [] xs hxs rfl (by simp [sumFeeFrac, FeeFrac.empty]; exact hx)
      unfold evalDiagram
      simp only [sumFeeFrac, FeeFrac.empty] at hup
      let v1 := evalDiagramFrom xs hxs FeeFrac.empty x d hd
      let v2 := evalDiagram cs hcs x d hd
      change v1.num * v2.den ≤ v2.num * v1.den
      change v1.num * q * d - p * x * v1.den ≤ legendreExcess cs p q * d * v1.den at hup
      change v2.num * q * d - p * x * v2.den = legendreExcess cs p q * d * v2.den at hexact
      have hmul1 : (v1.num * q * d - p * x * v1.den) * v2.den ≤
          (legendreExcess cs p q * d * v1.den) * v2.den :=
        Int.mul_le_mul_of_nonneg_right hup (Int.le_of_lt v2.hden)
      have hmul2 : (legendreExcess cs p q * d * v1.den) * v2.den =
          (v2.num * q * d - p * x * v2.den) * v1.den := by
        rw [hexact]
        rw [Int.mul_assoc _ v1.den v2.den, Int.mul_comm v1.den v2.den, ← Int.mul_assoc]
      have hcomb : (v1.num * q * d - p * x * v1.den) * v2.den ≤ (v2.num * q * d - p * x * v2.den) * v1.den := by
        rw [← hmul2]; exact hmul1
      rw [Int.sub_mul, Int.sub_mul] at hcomb
      have hcancelP : p * x * v1.den * v2.den = p * x * v2.den * v1.den := by
        rw [Int.mul_assoc (p * x) v1.den v2.den, Int.mul_comm v1.den v2.den, ← Int.mul_assoc]
      have hqd : v1.num * v2.den * (q * d) ≤ v2.num * v1.den * (q * d) := by
        have e1 : v1.num * q * d * v2.den = v1.num * v2.den * (q * d) := by
          rw [Int.mul_assoc v1.num q d, Int.mul_assoc v1.num (q * d) v2.den, Int.mul_comm (q * d) v2.den, ← Int.mul_assoc]
        have e2 : v2.num * q * d * v1.den = v2.num * v1.den * (q * d) := by
          rw [Int.mul_assoc v2.num q d, Int.mul_assoc v2.num (q * d) v1.den, Int.mul_comm (q * d) v1.den, ← Int.mul_assoc]
        rw [e1, e2] at hcomb; omega
      exact int_mul_le_of_pos (Int.mul_pos hq hd) hqd
    · have hge2 : (FeeFrac.empty.size + (sumFeeFrac cs).size) * d ≤ x := by simp [FeeFrac.empty]; omega
      have hge1 : (FeeFrac.empty.size + (sumFeeFrac xs).size) * d ≤ x := by rw [hsum]; exact hge2
      have e1 := evalDiagramFrom_after_end xs hxs FeeFrac.empty x d hd hge1
      have e2 := evalDiagramFrom_after_end cs hcs FeeFrac.empty x d hd hge2
      unfold evalDiagram
      apply QVal.le_of_eqv_left e1
      apply QVal.le_of_eqv_right e2
      rw [hsum]; unfold QVal.le; omega
  rw [compareChunks_isGe_iff cs (chunkList xs) hcs (chunkList_allPos xs hxs)]
  exact evalDiagram_chunkList_le_of_concave xs cs hxs hcs hm hsum hrawLe

theorem list_prefix_filter_split (l : List Nat) (P : List Nat) (S : List Nat)
    (hS : ∃ rest, l.filter (fun x => maskHas (listToMask P) x) = S ++ rest)
    (Q suf : List Nat) (hl : l = Q ++ suf) :
    (∃ u2, S = Q.filter (fun x => maskHas (listToMask P) x) ++ u2) ∨
    (∃ v2, Q.filter (fun x => maskHas (listToMask P) x) = S ++ v2) := by
  rcases hS with ⟨rest, hS⟩
  rw [hl, List.filter_append] at hS
  suffices h : ∀ (a b c d : List Nat), a ++ b = c ++ d →
      (∃ u2, c = a ++ u2) ∨ (∃ v2, a = c ++ v2) by
    exact h _ _ _ _ hS
  intro a
  induction a with
  | nil => intro b c d _; exact Or.inl ⟨c, by simp⟩
  | cons x xs ih =>
    intro b c d heq
    cases c with
    | nil => exact Or.inr ⟨x :: xs, by simp⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, htail⟩
      rcases ih b ys d htail with ⟨u2, hu⟩ | ⟨v2, hv⟩
      · exact Or.inl ⟨u2, by simp [hu]⟩
      · exact Or.inr ⟨v2, by simp [hv]⟩

theorem filter_perm_append (xs : List Nat) (p : Nat → Bool) :
    xs.Perm (xs.filter p ++ xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    cases hpx : p x
    · simp only [List.filter_cons, hpx, Bool.false_eq_true, Bool.not_false, ↓reduceIte]
      exact (ih.cons x).trans List.perm_middle.symm
    · simp only [List.filter_cons, hpx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact ih.cons x

theorem filter_sublist_perm_of_nodup (xs sub : List Nat) (hndX : xs.Nodup) (hndS : sub.Nodup)
    (hsub : ∀ x ∈ sub, x ∈ xs) :
    xs.Perm (sub ++ xs.filter (fun x => !maskHas (listToMask sub) x)) := by
  have hp := filter_perm_append xs (fun x => maskHas (listToMask sub) x)
  have h1 : (xs.filter (fun x => maskHas (listToMask sub) x)).Perm sub := by
    apply (List.perm_ext_iff_of_nodup (hndX.filter _) hndS).mpr
    intro x
    simp only [List.mem_filter, maskHas_listToMask, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨hsub x hx, hx⟩⟩
  exact hp.trans (List.Perm.append_right _ h1)

theorem extract_seg_ge_other (g : DepGraph) (l P S : List Nat)
    (hndL : l.Nodup) (hposL : AllPos (l.map g.feeRate)) (hneL : l ≠ [])
    (hPne : P ≠ []) (hPsub : ∀ x ∈ P, x ∈ l)
    (hPge : feeRateLe (firstChunkOf g l).2 (sumFeeFrac (P.map g.feeRate)) = true)
    (hPnd : P.Nodup)
    (hS : S = (firstChunkOf g (l.filter (fun x => maskHas (listToMask P) x))).1) :
    let l' := l.filter (fun x => !maskHas (listToMask S) x)
    (compareChunks (chunkLinearization g (S ++ l')) (chunkLinearization g l)).isGe = true := by
  let lSub := l.filter (fun x => maskHas (listToMask P) x)
  have hlSubPerm : lSub.Perm P := by
    apply (List.perm_ext_iff_of_nodup (hndL.filter _) hPnd).mpr
    intro x
    simp only [List.mem_filter, maskHas_listToMask, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨hPsub x hx, hx⟩⟩
  have hlSubNe : lSub ≠ [] := by
    intro hnil
    rw [hnil] at hlSubPerm
    exact hPne hlSubPerm.nil_eq.symm
  have hlSubPos : AllPos (lSub.map g.feeRate) := fun f hf => by
    simp only [lSub, List.mem_map, List.mem_filter] at hf
    rcases hf with ⟨x, ⟨hxl, _⟩, rfl⟩
    exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hxl, rfl⟩)
  obtain ⟨sRest, hsSplit, hSne, hSfr, hSstr, _⟩ := firstChunkOf_props g lSub hlSubPos hlSubNe
  rw [← hS] at hsSplit hSne hSfr hSstr
  have hSnd : S.Nodup := by
    have hndSub : lSub.Nodup := hndL.filter _
    rw [hsSplit] at hndSub
    exact (List.nodup_append.mp hndSub).1
  have hSsubP : ∀ x ∈ S, x ∈ P := fun x hx =>
    hlSubPerm.subset (by rw [hsSplit]; exact List.mem_append_left _ hx)
  have hSsubL : ∀ x ∈ S, x ∈ l := fun x hx => hPsub x (hSsubP x hx)
  let l' := l.filter (fun x => !maskHas (listToMask S) x)
  have hpermOut : (S ++ l').Perm l := (filter_sublist_perm_of_nodup l S hndL hSnd hSsubL).symm
  have hposOut : AllPos ((S ++ l').map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hpermOut.subset hx, rfl⟩)
  have hSgeP : feeRateLe (sumFeeFrac (P.map g.feeRate)) (sumFeeFrac (S.map g.feeRate)) = true := by
    have h1 := firstChunkOf_ge_prefix g lSub hlSubPos hlSubNe lSub [] (by simp)
    rw [hSfr, sumFeeFrac_perm (hlSubPerm.map g.feeRate)] at h1
    exact h1
  have hSpos : 0 < (sumFeeFrac (S.map g.feeRate)).size :=
    allPos_sum_pos _ (fun f hf => by
      simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
      exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hSsubL x hx, rfl⟩)) (by simp [hSne])
  have hPpos : 0 < (sumFeeFrac (P.map g.feeRate)).size :=
    allPos_sum_pos _ (fun f hf => by
      simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
      exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hPsub x hx, rfl⟩)) (by simp [hPne])
  have hFcPos : 0 < (firstChunkOf g l).2.size := by
    obtain ⟨_, _, hne1, hfr1, _, _⟩ := firstChunkOf_props g l hposL hneL
    rw [hfr1]
    exact allPos_sum_pos _ (fun f hf => by
      simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
      have ⟨r, hr, _, _, _, _⟩ := firstChunkOf_props g l hposL hneL
      exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, by rw [hr]; exact List.mem_append_left _ hx, rfl⟩)) (by simp [hne1])
  have hSgeFc : feeRateLe (firstChunkOf g l).2 (sumFeeFrac (S.map g.feeRate)) = true :=
    feeRateLe_trans _ _ _ hFcPos hPpos hSpos hPge hSgeP
  have hsumEq : sumFeeFrac (l.map g.feeRate) = sumFeeFrac (chunkLinearization g (S ++ l')) := by
    rw [chunkLinearization_sum]
    exact sumFeeFrac_perm (hpermOut.symm.map g.feeRate)
  apply evalDiagram_chunkList_le_of_prefix_legendre (l.map g.feeRate) (chunkLinearization g (S ++ l'))
    hposL (chunkLinearization_allPos g (S ++ l') hposOut) (chunkLinearization_monotone g (S ++ l')) hsumEq
  intro preF sufF hsplitF p q hq
  have hlenPre : preF.length ≤ l.length := by
    have := congrArg List.length hsplitF
    simp only [List.length_map, List.length_append] at this; omega
  let Q := l.take preF.length
  let Qsuf := l.drop preF.length
  have hlQ : l = Q ++ Qsuf := (List.take_append_drop preF.length l).symm
  have hQmap : preF = Q.map g.feeRate := by
    have h1 := congrArg (List.take preF.length) hsplitF
    rw [← List.map_take, List.take_left] at h1
    exact h1.symm
  rw [hQmap]
  have hndQ : Q.Nodup := by rw [hlQ] at hndL; exact (List.nodup_append.mp hndL).1
  have hQsubL : ∀ x ∈ Q, x ∈ l := fun x hx => by rw [hlQ]; exact List.mem_append_left _ hx
  have hQpos : AllPos (Q.map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hQsubL x hx, rfl⟩)
  let Qv := Q.filter (fun x => !maskHas (listToMask S) x)
  have hl'Split : l' = Qv ++ Qsuf.filter (fun x => !maskHas (listToMask S) x) := by
    simp only [l', Qv]; conv => lhs; rw [hlQ]; rw [List.filter_append]
  have hSVbound := prefix_legendre_le_chunkList ((S ++ l').map g.feeRate) hposOut
    ((S ++ Qv).map g.feeRate) ((Qsuf.filter (fun x => !maskHas (listToMask S) x)).map g.feeRate)
    (by rw [hl'Split, ← List.append_assoc, List.map_append]) p q hq
  rcases list_prefix_filter_split l P S ⟨sRest, hsSplit⟩ Q Qsuf hlQ with ⟨W, hSW⟩ | ⟨v2, hQv2⟩
  · have hQinterS : Q.filter (fun x => maskHas (listToMask S) x) = Q.filter (fun x => maskHas (listToMask P) x) := by
      have h1 : ∀ x ∈ Q, maskHas (listToMask S) x = maskHas (listToMask P) x := by
        intro x hx
        rw [maskHas_listToMask, maskHas_listToMask]
        by_cases hxS : x ∈ S
        · simp [hxS, hSsubP x hxS]
        · by_cases hxP : x ∈ P
          · exfalso
            have hxQP : x ∈ Q.filter (fun y => maskHas (listToMask P) y) :=
              List.mem_filter.mpr ⟨hx, by rw [maskHas_listToMask]; exact decide_eq_true hxP⟩
            exact hxS (by rw [hSW]; exact List.mem_append_left _ hxQP)
          · simp [hxS, hxP]
      exact List.filter_congr (fun x hx => h1 x hx)
    let U := Q.filter (fun x => maskHas (listToMask P) x)
    have hQperm : Q.Perm (U ++ Qv) := by
      change Q.Perm (Q.filter (fun x => maskHas (listToMask P) x) ++ Qv)
      rw [← hQinterS]
      exact filter_perm_append Q (fun x => maskHas (listToMask S) x)
    have hsumQ : sumFeeFrac (Q.map g.feeRate) =
        FeeFrac.add (sumFeeFrac (U.map g.feeRate)) (sumFeeFrac (Qv.map g.feeRate)) := by
      rw [sumFeeFrac_perm (hQperm.map g.feeRate), List.map_append, sumFeeFrac_append]
    have hsumS : sumFeeFrac (S.map g.feeRate) =
        FeeFrac.add (sumFeeFrac (U.map g.feeRate)) (sumFeeFrac (W.map g.feeRate)) := by
      rw [hSW, List.map_append, sumFeeFrac_append]
    by_cases hSrate : (sumFeeFrac (S.map g.feeRate)).fee * q ≤ p * (sumFeeFrac (S.map g.feeRate)).size
    · have hQleFc := firstChunkOf_ge_prefix g l hposL hneL Q Qsuf hlQ
      have hQleS : (sumFeeFrac (Q.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size ≤
          (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (Q.map g.feeRate)).size := by
        cases hQn : Q with
        | nil => simp [sumFeeFrac, FeeFrac.empty]
        | cons q0 qs =>
          have hQposSz : 0 < (sumFeeFrac (Q.map g.feeRate)).size := by
            rw [hQn]; exact allPos_sum_pos _ (by rw [← hQn]; exact hQpos) (by simp)
          have htr := feeRateLe_trans _ _ _ hQposSz hFcPos hSpos hQleFc hSgeFc
          unfold feeRateLe at htr
          rw [← hQn]
          exact of_decide_eq_true htr
      have hQszNN : 0 ≤ (sumFeeFrac (Q.map g.feeRate)).size := allPos_sum_nonneg _ hQpos
      have h1 : (sumFeeFrac (Q.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size * q ≤
          (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (Q.map g.feeRate)).size * q :=
        Int.mul_le_mul_of_nonneg_right hQleS (Int.le_of_lt hq)
      have h2 : (sumFeeFrac (S.map g.feeRate)).fee * q * (sumFeeFrac (Q.map g.feeRate)).size ≤
          p * (sumFeeFrac (S.map g.feeRate)).size * (sumFeeFrac (Q.map g.feeRate)).size :=
        Int.mul_le_mul_of_nonneg_right hSrate hQszNN
      have h3 : (sumFeeFrac (Q.map g.feeRate)).fee * q * (sumFeeFrac (S.map g.feeRate)).size ≤
          p * (sumFeeFrac (Q.map g.feeRate)).size * (sumFeeFrac (S.map g.feeRate)).size := by
        have c1 : (sumFeeFrac (Q.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size * q =
            (sumFeeFrac (Q.map g.feeRate)).fee * q * (sumFeeFrac (S.map g.feeRate)).size := by
          rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (S.map g.feeRate)).size q, ← Int.mul_assoc]
        have c2 : (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (Q.map g.feeRate)).size * q =
            (sumFeeFrac (S.map g.feeRate)).fee * q * (sumFeeFrac (Q.map g.feeRate)).size := by
          rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (Q.map g.feeRate)).size q, ← Int.mul_assoc]
        have c3 : p * (sumFeeFrac (S.map g.feeRate)).size * (sumFeeFrac (Q.map g.feeRate)).size =
            p * (sumFeeFrac (Q.map g.feeRate)).size * (sumFeeFrac (S.map g.feeRate)).size := by
          rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (S.map g.feeRate)).size (sumFeeFrac (Q.map g.feeRate)).size, ← Int.mul_assoc]
        omega
      have h4 := int_mul_le_of_pos hSpos h3
      have hnn := legendreExcess_nonneg (chunkLinearization g (S ++ l')) p q
      omega
    · have hSgt : p * (sumFeeFrac (S.map g.feeRate)).size < (sumFeeFrac (S.map g.feeRate)).fee * q := by omega
      have hWpos : 0 ≤ (sumFeeFrac (W.map g.feeRate)).fee * q - p * (sumFeeFrac (W.map g.feeRate)).size := by
        cases hWn : W with
        | nil => simp [sumFeeFrac, FeeFrac.empty]
        | cons w0 ws =>
          rw [← hWn]
          have hWsz : 0 < (sumFeeFrac (W.map g.feeRate)).size := by
            have hWposL : AllPos (W.map g.feeRate) := fun f hf => by
              simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
              exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hSsubL x (by rw [hSW]; exact List.mem_append_right _ hx), rfl⟩)
            rw [hWn]; exact allPos_sum_pos _ (by rw [← hWn]; exact hWposL) (by simp)
          have hSltW : (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (W.map g.feeRate)).size ≤
              (sumFeeFrac (W.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size := by
            cases hUn : U with
            | nil =>
              rw [hUn] at hsumS
              simp only [List.map_nil, sumFeeFrac, FeeFrac.empty, FeeFrac.add, Int.zero_add] at hsumS
              rw [hsumS]; exact Int.le_refl _
            | cons u0 us =>
              have hUlt := hSstr (U.map g.feeRate) (W.map g.feeRate) (by simp [hUn]) (by simp [hWn])
                (by rw [hSW, List.map_append])
              have hUltI : (sumFeeFrac (U.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size <
                  (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (U.map g.feeRate)).size :=
                of_decide_eq_true hUlt
              rw [hsumS] at hUltI ⊢
              simp only [FeeFrac.add] at hUltI ⊢
              rw [Int.mul_add, Int.add_mul] at hUltI
              rw [Int.add_mul, Int.mul_add]
              omega
          have h1 : p * (sumFeeFrac (S.map g.feeRate)).size * (sumFeeFrac (W.map g.feeRate)).size ≤
              (sumFeeFrac (S.map g.feeRate)).fee * q * (sumFeeFrac (W.map g.feeRate)).size :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hWsz)
          have h2 : (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (W.map g.feeRate)).size * q ≤
              (sumFeeFrac (W.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size * q :=
            Int.mul_le_mul_of_nonneg_right hSltW (Int.le_of_lt hq)
          have h3 : p * (sumFeeFrac (W.map g.feeRate)).size * (sumFeeFrac (S.map g.feeRate)).size ≤
              (sumFeeFrac (W.map g.feeRate)).fee * q * (sumFeeFrac (S.map g.feeRate)).size := by
            have c1 : p * (sumFeeFrac (W.map g.feeRate)).size * (sumFeeFrac (S.map g.feeRate)).size =
                p * (sumFeeFrac (S.map g.feeRate)).size * (sumFeeFrac (W.map g.feeRate)).size := by
              rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (W.map g.feeRate)).size (sumFeeFrac (S.map g.feeRate)).size, ← Int.mul_assoc]
            have c2 : (sumFeeFrac (S.map g.feeRate)).fee * q * (sumFeeFrac (W.map g.feeRate)).size =
                (sumFeeFrac (S.map g.feeRate)).fee * (sumFeeFrac (W.map g.feeRate)).size * q := by
              rw [Int.mul_assoc, Int.mul_comm q (sumFeeFrac (W.map g.feeRate)).size, ← Int.mul_assoc]
            have c3 : (sumFeeFrac (W.map g.feeRate)).fee * (sumFeeFrac (S.map g.feeRate)).size * q =
                (sumFeeFrac (W.map g.feeRate)).fee * q * (sumFeeFrac (S.map g.feeRate)).size := by
              rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac (S.map g.feeRate)).size q, ← Int.mul_assoc]
            omega
          have h4 := int_mul_le_of_pos hSpos h3
          omega
      rw [List.map_append, sumFeeFrac_append, hsumS] at hSVbound
      rw [hsumQ]
      unfold chunkLinearization Common.ChunkLinearize.chunkLinearization DepGraph.toGraphOps
      simp only [FeeFrac.add, Int.add_mul, Int.mul_add] at hSVbound ⊢
      omega
  · have hSsubQ : ∀ x ∈ S, x ∈ Q := fun x hx =>
      (List.mem_filter.mp (by rw [hQv2]; exact List.mem_append_left _ hx)).1
    have hQperm : Q.Perm (S ++ Qv) := filter_sublist_perm_of_nodup Q S hndQ hSnd hSsubQ
    have hsumEqQ : sumFeeFrac (Q.map g.feeRate) = sumFeeFrac ((S ++ Qv).map g.feeRate) :=
      sumFeeFrac_perm (hQperm.map g.feeRate)
    rw [hsumEqQ]
    exact hSVbound

theorem extract_sub_firstChunk_ge (g : DepGraph) (l S : List Nat)
    (hndL : l.Nodup) (hposL : AllPos (l.map g.feeRate)) (hneL : l ≠ [])
    (hSnd : S.Nodup) (hSsub : ∀ x ∈ S, x ∈ (firstChunkOf g l).1) :
    let l' := l.filter (fun x => !maskHas (listToMask S) x)
    (compareChunks (chunkLinearization g (S ++ l')) (chunkLinearization g l)).isGe = true := by
  have ⟨hflat, hsnd, hall⟩ := chunkTxsList_props g l hposL
  obtain ⟨restP, hlP, _, _, _, _⟩ := firstChunkOf_props g l hposL hneL
  have hSsubL : ∀ x ∈ S, x ∈ l := fun x hx => by rw [hlP]; exact List.mem_append_left _ (hSsub x hx)
  let l' := l.filter (fun x => !maskHas (listToMask S) x)
  have hpermOut : (S ++ l').Perm l := (filter_sublist_perm_of_nodup l S hndL hSnd hSsubL).symm
  have hposOut : AllPos ((S ++ l').map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hposL (g.feeRate x) (List.mem_map.mpr ⟨x, hpermOut.subset hx, rfl⟩)
  have hsumEq : sumFeeFrac (chunkLinearization g l) = sumFeeFrac (chunkLinearization g (S ++ l')) := by
    rw [chunkLinearization_sum, chunkLinearization_sum]
    exact sumFeeFrac_perm (hpermOut.symm.map g.feeRate)
  have hchLpos := chunkLinearization_allPos g l hposL
  have hchOutPos := chunkLinearization_allPos g (S ++ l') hposOut
  have hchOutMono := chunkLinearization_monotone g (S ++ l')
  have hchListEq : chunkList (chunkLinearization g l) = chunkLinearization g l := by
    have hmap : ((chunkLinearization g l).map (fun c => [c])).map sumFeeFrac = chunkLinearization g l := by
      induction chunkLinearization g l with
      | nil => rfl
      | cons c cs ih => simp [sumFeeFrac, FeeFrac.empty, FeeFrac.add, ih]
    have hfl : ((chunkLinearization g l).map (fun c => [c])).flatten = chunkLinearization g l := by
      induction chunkLinearization g l with
      | nil => rfl
      | cons c cs ih => simp [ih]
    have h := chunkList_of_strong_groups ((chunkLinearization g l).map (fun c => [c]))
      (fun x hx => by
        simp only [List.mem_map] at hx; rcases hx with ⟨c, hc, rfl⟩
        intro f hf; simp at hf; subst hf; exact hchLpos f hc)
      (fun x hx => by simp only [List.mem_map] at hx; rcases hx with ⟨c, hc, rfl⟩; simp)
      (fun x hx => by
        simp only [List.mem_map] at hx; rcases hx with ⟨c, hc, rfl⟩
        exact strongPrefixInv_singleton c)
      (by rw [hmap]; exact chunkLinearization_monotone g l)
    rw [hfl, hmap] at h
    exact h
  have hge := evalDiagram_chunkList_le_of_prefix_legendre (chunkLinearization g l) (chunkLinearization g (S ++ l'))
    hchLpos hchOutPos hchOutMono hsumEq
  rw [hchListEq] at hge
  apply hge
  intro preC sufC hsplitC p q hq
  cases hpreN : preC with
  | nil =>
    simp only [sumFeeFrac, FeeFrac.empty, Int.zero_mul, Int.mul_zero, Int.sub_self]
    exact legendreExcess_nonneg _ p q
  | cons c0 cs0 =>
    rw [← hsnd] at hsplitC
    let k := preC.length
    have hkPos : 0 < k := by simp [k, hpreN]
    let prePairs := (chunkTxsList g l).take k
    let sufPairs := (chunkTxsList g l).drop k
    have hsplitPairs : chunkTxsList g l = prePairs ++ sufPairs := (List.take_append_drop k _).symm
    have hpreMap : preC = prePairs.map Prod.snd := by
      have h1 := congrArg (List.take k) hsplitC
      rw [← List.map_take, List.take_left] at h1
      exact h1.symm
    let Q := (prePairs.map Prod.fst).flatten
    let Qsuf := (sufPairs.map Prod.fst).flatten
    have hlQ : l = Q ++ Qsuf := by
      rw [← hflat, hsplitPairs, List.map_append, List.flatten_append]
    have hsumPreC : sumFeeFrac preC = sumFeeFrac (Q.map g.feeRate) := by
      rw [hpreMap]
      have hallPre : ∀ pr ∈ prePairs, pr.2 = sumFeeFrac (pr.1.map g.feeRate) := fun pr hpr =>
        (hall pr (by rw [hsplitPairs]; exact List.mem_append_left _ hpr)).2.1
      suffices h : ∀ ps : List (List Nat × FeeFrac),
          (∀ pr ∈ ps, pr.2 = sumFeeFrac (pr.1.map g.feeRate)) →
          sumFeeFrac (ps.map Prod.snd) = sumFeeFrac ((ps.map Prod.fst).flatten.map g.feeRate) by
        exact h prePairs hallPre
      intro ps
      induction ps with
      | nil => intro _; simp [sumFeeFrac]
      | cons pr prs ih =>
        intro hallP
        have h1 := hallP pr (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hallP x (List.mem_cons_of_mem pr hx))
        simp only [List.map_cons, sumFeeFrac, List.flatten_cons, List.map_append, sumFeeFrac_append, h1, h2]
    have hfirstInQ : ∀ x ∈ (firstChunkOf g l).1, x ∈ Q := by
      unfold firstChunkOf
      cases hch : chunkTxsList g l with
      | nil =>
        rw [hch] at hflat; simp at hflat; exact absurd hflat hneL
      | cons p0 ps0 =>
        intro x hx
        have htake : prePairs = p0 :: ps0.take (k - 1) := by
          simp only [prePairs, hch]
          cases hk : k with
          | zero => omega
          | succ m => simp
        simp only [Q, htake, List.map_cons, List.flatten_cons]
        exact List.mem_append_left _ hx
    have hSsubQ : ∀ x ∈ S, x ∈ Q := fun x hx => hfirstInQ x (hSsub x hx)
    have hndQ : Q.Nodup := by rw [hlQ] at hndL; exact (List.nodup_append.mp hndL).1
    let Qv := Q.filter (fun x => !maskHas (listToMask S) x)
    have hl'Split : l' = Qv ++ Qsuf.filter (fun x => !maskHas (listToMask S) x) := by
      simp only [l', Qv]; conv => lhs; rw [hlQ]; rw [List.filter_append]
    have hQperm : Q.Perm (S ++ Qv) := filter_sublist_perm_of_nodup Q S hndQ hSnd hSsubQ
    rw [← hpreN, hsumPreC, sumFeeFrac_perm (hQperm.map g.feeRate)]
    exact prefix_legendre_le_chunkList ((S ++ l').map g.feeRate) hposOut
      ((S ++ Qv).map g.feeRate) ((Qsuf.filter (fun x => !maskHas (listToMask S) x)).map g.feeRate)
      (by rw [hl'Split, ← List.append_assoc, List.map_append]) p q hq

theorem chunkList_append_prefix_ge (S A B : List FeeFrac)
    (hS : AllPos S) (hA : AllPos A) (hB : AllPos B)
    (hsumAB : sumFeeFrac A = sumFeeFrac B)
    (hge : (compareChunks (chunkList B) (chunkList A)).isGe = true) :
    (compareChunks (chunkList (S ++ B)) (chunkList (S ++ A))).isGe = true := by
  have hsumAll : sumFeeFrac (S ++ A) = sumFeeFrac (chunkList (S ++ B)) := by
    rw [chunkList_sum, sumFeeFrac_append, sumFeeFrac_append, hsumAB]
  have hSBpos := chunkList_allPos (S ++ B) (allPos_append hS hB)
  have hSBmono := chunkList_monotone (S ++ B)
  apply evalDiagram_chunkList_le_of_prefix_legendre (S ++ A) (chunkList (S ++ B))
    (allPos_append hS hA) hSBpos hSBmono hsumAll
  intro pre suf hsp p q hq
  by_cases hlen : pre.length ≤ S.length
  · have hSsplit : S = pre ++ S.drop pre.length := by
      have h1 := congrArg (List.take pre.length) hsp
      rw [List.take_left, List.take_append_of_le_length hlen] at h1
      have h2 := (List.take_append_drop pre.length S).symm
      rw [h1] at h2
      exact h2
    exact prefix_legendre_le_chunkList (S ++ B) (allPos_append hS hB) pre (S.drop pre.length ++ B)
      (by conv => lhs; rw [hSsplit]; rw [List.append_assoc]) p q hq
  · have hSge : S.length ≤ pre.length := by omega
    have hpreSplit : pre = S ++ pre.drop S.length := by
      have h1 := congrArg (List.take S.length) hsp
      rw [List.take_left, List.take_append_of_le_length hSge] at h1
      have h2 := (List.take_append_drop S.length pre).symm
      rw [← h1] at h2
      exact h2
    let Q := pre.drop S.length
    have hAsplit : A = Q ++ suf := by
      rw [hpreSplit, List.append_assoc] at hsp
      exact List.append_cancel_left hsp
    have hQleA := prefix_legendre_le_chunkList A hA Q suf hAsplit p q hq
    have hAlegB : legendreExcess (chunkList A) p q ≤ legendreExcess (chunkList B) p q := by
      have hsumCh : sumFeeFrac (chunkList A) = sumFeeFrac (chunkList B) := by
        rw [chunkList_sum, chunkList_sum, hsumAB]
      have hdiag := (compareChunks_isGe_iff (chunkList B) (chunkList A)
        (chunkList_allPos B hB) (chunkList_allPos A hA)).mp hge
      have hsplitA : ∃ pa sa, chunkList A = pa ++ sa ∧
          legendreExcess (chunkList A) p q = (sumFeeFrac pa).fee * q - p * (sumFeeFrac pa).size := by
        suffices h : ∀ cs, AllPos cs → MonotoneChunks cs →
            ∃ pa sa, cs = pa ++ sa ∧
              legendreExcess cs p q = (sumFeeFrac pa).fee * q - p * (sumFeeFrac pa).size by
          exact h (chunkList A) (chunkList_allPos A hA) (chunkList_monotone A)
        intro cs
        induction cs with
        | nil => intro _ _; exact ⟨[], [], rfl, by simp [legendreExcess, sumFeeFrac, FeeFrac.empty]⟩
        | cons c rest ih =>
          intro hpA hmA
          have hcPos := hpA c (List.mem_cons_self ..)
          have hrestPos : AllPos rest := fun y hy => hpA y (List.mem_cons_of_mem c hy)
          have hmRest : MonotoneChunks rest := by
            cases rest with | nil => simp [MonotoneChunks] | cons _ _ => exact hmA.2
          by_cases hcSign : 0 ≤ c.fee * q - p * c.size
          · obtain ⟨pa, sa, hspa, heq⟩ := ih hrestPos hmRest
            refine ⟨c :: pa, sa, by simp [hspa], ?_⟩
            simp only [legendreExcess, legendreTerm, sumFeeFrac, FeeFrac.add, heq]
            have hmax : max 0 (c.fee * q - p * c.size) = c.fee * q - p * c.size := by omega
            rw [hmax, Int.add_mul, Int.mul_add]; omega
          · refine ⟨[], c :: rest, rfl, ?_⟩
            have hallNeg : ∀ y ∈ c :: rest, y.fee * q - p * y.size ≤ 0 := by
              intro y hy
              simp only [List.mem_cons] at hy
              rcases hy with rfl | hmem
              · omega
              · have hyPos := hrestPos y hmem
                have hle := monotone_head_ge_all c rest hcPos hrestPos hmA y hmem
                have hleI : y.fee * c.size ≤ c.fee * y.size := of_decide_eq_true hle
                have h1' : c.fee * q * y.size ≤ p * c.size * y.size :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hyPos)
                have h2' : y.fee * c.size * q ≤ c.fee * y.size * q :=
                  Int.mul_le_mul_of_nonneg_right hleI (Int.le_of_lt hq)
                have h3' : y.fee * q * c.size ≤ p * y.size * c.size := by
                  have c1 : y.fee * c.size * q = y.fee * q * c.size := by
                    rw [Int.mul_assoc, Int.mul_comm c.size q, ← Int.mul_assoc]
                  have c2 : c.fee * y.size * q = c.fee * q * y.size := by
                    rw [Int.mul_assoc, Int.mul_comm y.size q, ← Int.mul_assoc]
                  have c3 : p * c.size * y.size = p * y.size * c.size := by
                    rw [Int.mul_assoc, Int.mul_comm c.size y.size, ← Int.mul_assoc]
                  omega
                have h4' := int_mul_le_of_pos hcPos h3'
                omega
            rw [legendreExcess_eq_zero_of_nonpos (c :: rest) p q hallNeg]
            simp [sumFeeFrac, FeeFrac.empty]
      rcases hsplitA with ⟨pa, sa, hspa, heq⟩
      rw [heq]
      have hpaPos : AllPos pa := fun f hf => chunkList_allPos A hA f (by rw [hspa]; exact List.mem_append_left _ hf)
      have hsaPos : AllPos sa := fun f hf => chunkList_allPos A hA f (by rw [hspa]; exact List.mem_append_right _ hf)
      have hpaNN : 0 ≤ (sumFeeFrac pa).size := allPos_sum_nonneg pa hpaPos
      have hszLe : (sumFeeFrac pa).size ≤ (sumFeeFrac (chunkList B)).size * 1 := by
        rw [← hsumCh, hspa, sumFeeFrac_append]
        have := allPos_sum_nonneg sa hsaPos
        simp only [FeeFrac.add, Int.mul_one]; omega
      have hraw := evalDiagram_at_prefix_ge (chunkList A) (chunkList_allPos A hA) pa sa hspa
      have hleD := hdiag (sumFeeFrac pa).size 1 (by omega) hpaNN
      have hleQ : QVal.le ⟨(sumFeeFrac pa).fee, 1, by omega⟩
          (evalDiagram (chunkList B) (chunkList_allPos B hB) (sumFeeFrac pa).size 1 (by omega)) :=
        QVal.le_of_eqv_left (QVal.eqv_symm hraw) hleD
      have hup := evalDiagram_legendre_upper (chunkList B) (chunkList_allPos B hB)
        (sumFeeFrac pa).size 1 (by omega) hpaNN hszLe p q hq
      let v := evalDiagram (chunkList B) (chunkList_allPos B hB) (sumFeeFrac pa).size 1 (by omega)
      change (sumFeeFrac pa).fee * v.den ≤ v.num * 1 at hleQ
      change v.num * q * 1 - p * (sumFeeFrac pa).size * v.den ≤ legendreExcess (chunkList B) p q * 1 * v.den at hup
      have hmul : (sumFeeFrac pa).fee * q * v.den ≤ v.num * q := by
        have := Int.mul_le_mul_of_nonneg_right hleQ (Int.le_of_lt hq)
        have c1 : (sumFeeFrac pa).fee * v.den * q = (sumFeeFrac pa).fee * q * v.den := by
          rw [Int.mul_assoc, Int.mul_comm v.den q, ← Int.mul_assoc]
        simpa [Int.mul_one, c1] using this
      have hsub : ((sumFeeFrac pa).fee * q - p * (sumFeeFrac pa).size) * v.den ≤
          legendreExcess (chunkList B) p q * v.den := by
        rw [Int.sub_mul]; simp only [Int.mul_one] at hup; omega
      exact int_mul_le_of_pos v.hden hsub
    have hBsplit : ∃ pb sb, B = pb ++ sb ∧
        legendreExcess (chunkList B) p q = (sumFeeFrac pb).fee * q - p * (sumFeeFrac pb).size := by
      have hrec : ∀ (xs : List FeeFrac) (acc : List (List FeeFrac)),
          (∀ part ∈ acc, part ≠ [] ∧ AllPos part ∧ StrongPrefixInv part) →
          AllPos xs →
          ∃ parts : List (List FeeFrac),
            parts.flatten = acc.reverse.flatten ++ xs ∧
            parts.map sumFeeFrac = (chunkListRev xs (acc.map sumFeeFrac)).reverse := by
        intro xs
        induction xs with
        | nil =>
          intro acc _ _
          exact ⟨acc.reverse, by simp, by simp [chunkListRev, List.map_reverse]⟩
        | cons x rest ih =>
          intro acc hacc hxs
          have hxPos := hxs x (List.mem_cons_self ..)
          have hrestPos : AllPos rest := fun y hy => hxs y (List.mem_cons_of_mem x hy)
          have habs : ∀ (cur : List FeeFrac) (st : List (List FeeFrac)),
              cur ≠ [] → AllPos cur → StrongPrefixInv cur →
              (∀ part ∈ st, part ≠ [] ∧ AllPos part ∧ StrongPrefixInv part) →
              ∃ st' : List (List FeeFrac), st'.reverse.flatten = st.reverse.flatten ++ cur ∧
                st'.map sumFeeFrac = absorbChunk (sumFeeFrac cur) (st.map sumFeeFrac) ∧
                (∀ part ∈ st', part ≠ [] ∧ AllPos part ∧ StrongPrefixInv part) := by
            intro cur st
            induction st generalizing cur with
            | nil =>
              intro hne hcp hcs _
              exact ⟨[cur], by simp, by simp [absorbChunk], fun p hp => by simp at hp; subst hp; exact ⟨hne, hcp, hcs⟩⟩
            | cons top restSt ihst =>
              intro hne hcp hcs hst
              have ⟨htne, htp, hts⟩ := hst top (List.mem_cons_self ..)
              have hrestSt := fun p hp => hst p (List.mem_cons_of_mem top hp)
              simp only [List.map_cons, absorbChunk]
              by_cases hlt : feeRateLt (sumFeeFrac top) (sumFeeFrac cur) = true
              · simp only [hlt, ↓reduceIte]
                have ⟨st', hfl', hmp', hall'⟩ := ihst (top ++ cur) (by simp [htne]) (allPos_append htp hcp)
                  (strongPrefixInv_append top cur htp hcp htne hne hts hcs hlt) hrestSt
                refine ⟨st', ?_, ?_, hall'⟩
                · rw [hfl']; simp [List.reverse_cons, List.flatten_append, List.append_assoc]
                · rw [hmp', sumFeeFrac_append]
              · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
                refine ⟨cur :: top :: restSt, ?_, rfl, ?_⟩
                · simp [List.reverse_cons, List.flatten_append, List.append_assoc]
                · intro p hp; simp only [List.mem_cons] at hp
                  rcases hp with rfl | rfl | hr
                  · exact ⟨hne, hcp, hcs⟩
                  · exact ⟨htne, htp, hts⟩
                  · exact hrestSt p hr
          have hxSum : sumFeeFrac [x] = x := by simp [sumFeeFrac, FeeFrac.empty, FeeFrac.add]
          have ⟨st', hfl', hmp', hall'⟩ := habs [x] acc (by simp) (fun y hy => by simp at hy; subst hy; exact hxPos)
            (strongPrefixInv_singleton x) hacc
          have ⟨parts, hflP, hmpP⟩ := ih st' hall' hrestPos
          refine ⟨parts, ?_, ?_⟩
          · rw [hflP, hfl', List.append_assoc]; rfl
          · simp only [chunkListRev]
            rw [← hxSum, ← hmp', hmpP]
      obtain ⟨parts, hflP, hmpP⟩ := hrec B [] (fun _ h => by simp at h) hB
      simp only [List.reverse_nil, List.flatten_nil, List.nil_append, List.map_nil] at hflP hmpP
      have hmB := chunkList_monotone B
      have hpB := chunkList_allPos B hB
      unfold chunkList at hmB hpB ⊢
      rw [← hmpP] at hmB hpB ⊢
      clear hQleA hAlegB hge hsumAB hsumAll hSBpos hSBmono hsp hpreSplit hAsplit hmpP hrec
      have hpartsSplit : ∀ (ps : List (List FeeFrac)),
          AllPos (ps.map sumFeeFrac) → MonotoneChunks (ps.map sumFeeFrac) →
          ∃ p1 p2, ps = p1 ++ p2 ∧
            legendreExcess (ps.map sumFeeFrac) p q =
              (sumFeeFrac p1.flatten).fee * q - p * (sumFeeFrac p1.flatten).size := by
        intro ps
        induction ps with
        | nil => intro _ _; exact ⟨[], [], rfl, by simp [legendreExcess, sumFeeFrac, FeeFrac.empty]⟩
        | cons pt restPs ihp =>
          intro hpp hmp
          have hptPos := hpp (sumFeeFrac pt) (by simp)
          have hrestPos : AllPos (restPs.map sumFeeFrac) := fun y hy => hpp y (by simp [hy])
          have hmRest : MonotoneChunks (restPs.map sumFeeFrac) := by
            cases restPs with | nil => simp [MonotoneChunks] | cons _ _ => exact hmp.2
          by_cases hsign : 0 ≤ (sumFeeFrac pt).fee * q - p * (sumFeeFrac pt).size
          · obtain ⟨p1, p2, hspP, heqP⟩ := ihp hrestPos hmRest
            refine ⟨pt :: p1, p2, by simp [hspP], ?_⟩
            simp only [List.map_cons, legendreExcess, legendreTerm, List.flatten_cons, sumFeeFrac_append, FeeFrac.add, heqP]
            have hmax : max 0 ((sumFeeFrac pt).fee * q - p * (sumFeeFrac pt).size) =
                (sumFeeFrac pt).fee * q - p * (sumFeeFrac pt).size := by omega
            rw [hmax, Int.add_mul, Int.mul_add]; omega
          · refine ⟨[], pt :: restPs, rfl, ?_⟩
            have hallNeg : ∀ y ∈ (pt :: restPs).map sumFeeFrac, y.fee * q - p * y.size ≤ 0 := by
              intro y hy
              simp only [List.map_cons, List.mem_cons] at hy
              rcases hy with rfl | hmem
              · omega
              · have hyPos := hrestPos y hmem
                have hle := monotone_head_ge_all (sumFeeFrac pt) (restPs.map sumFeeFrac) hptPos hrestPos hmp y hmem
                have hleI : y.fee * (sumFeeFrac pt).size ≤ (sumFeeFrac pt).fee * y.size := of_decide_eq_true hle
                have h1' : (sumFeeFrac pt).fee * q * y.size ≤ p * (sumFeeFrac pt).size * y.size :=
                  Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hyPos)
                have h2' : y.fee * (sumFeeFrac pt).size * q ≤ (sumFeeFrac pt).fee * y.size * q :=
                  Int.mul_le_mul_of_nonneg_right hleI (Int.le_of_lt hq)
                have h3' : y.fee * q * (sumFeeFrac pt).size ≤ p * y.size * (sumFeeFrac pt).size := by
                  have c1 : y.fee * (sumFeeFrac pt).size * q = y.fee * q * (sumFeeFrac pt).size := by
                    rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac pt).size q, ← Int.mul_assoc]
                  have c2 : (sumFeeFrac pt).fee * y.size * q = (sumFeeFrac pt).fee * q * y.size := by
                    rw [Int.mul_assoc, Int.mul_comm y.size q, ← Int.mul_assoc]
                  have c3 : p * (sumFeeFrac pt).size * y.size = p * y.size * (sumFeeFrac pt).size := by
                    rw [Int.mul_assoc, Int.mul_comm (sumFeeFrac pt).size y.size, ← Int.mul_assoc]
                  omega
                have h4' := int_mul_le_of_pos hptPos h3'
                omega
            rw [legendreExcess_eq_zero_of_nonpos _ p q hallNeg]
            simp [sumFeeFrac, FeeFrac.empty]
      obtain ⟨p1, p2, hspP, heqP⟩ := hpartsSplit parts hpB hmB
      refine ⟨p1.flatten, p2.flatten, ?_, heqP⟩
      rw [← hflP, hspP, List.flatten_append]
    rcases hBsplit with ⟨pb, sb, hBsp, hBleg⟩
    have hSpbBound := prefix_legendre_le_chunkList (S ++ B) (allPos_append hS hB)
      (S ++ pb) sb (by rw [hBsp, List.append_assoc]) p q hq
    rw [hpreSplit, sumFeeFrac_append]
    rw [sumFeeFrac_append] at hSpbBound
    simp only [FeeFrac.add] at hSpbBound ⊢
    rw [Int.add_mul, Int.mul_add] at hSpbBound ⊢
    dsimp only [Q] at hQleA
    omega

theorem mergeLinearizations_step_props (g : DepGraph) (l1 l2 : List Nat)
    (hnd1 : l1.Nodup) (hp : l1.Perm l2) (hpos1 : AllPos (l1.map g.feeRate))
    (hne1 : l1 ≠ []) :
    let (p1, fr1) := firstChunkOf g l1
    let (p2, fr2) := firstChunkOf g l2
    let seg :=
      if feeRateLt fr1 fr2 then
        (firstChunkOf g (l1.filter (fun x => maskHas (listToMask p2) x))).1
      else
        (firstChunkOf g (l2.filter (fun x => maskHas (listToMask p1) x))).1
    let segMask := listToMask seg
    let l1' := l1.filter (fun x => !maskHas segMask x)
    let l2' := l2.filter (fun x => !maskHas segMask x)
    seg ≠ [] ∧
    seg.Nodup ∧
    l1'.length < l1.length ∧
    (seg ++ l1').Perm l1 ∧
    (seg ++ l2').Perm l2 ∧
    l1'.Perm l2' ∧
    (compareChunks (chunkLinearization g (seg ++ l1')) (chunkLinearization g l1)).isGe = true ∧
    (compareChunks (chunkLinearization g (seg ++ l2')) (chunkLinearization g l2)).isGe = true ∧
    (∀ seen, IsTopoFrom g seen l1 → IsTopoFrom g seen l2 →
      IsTopoFrom g seen seg ∧
      IsTopoFrom g (seg.foldl (fun s x => maskSet s x) seen) l1' ∧
      IsTopoFrom g (seg.foldl (fun s x => maskSet s x) seen) l2') := by
  have hnd2 : l2.Nodup := (hp.nodup_iff).mp hnd1
  have hne2 : l2 ≠ [] := fun h => hne1 (by rw [h] at hp; exact hp.symm.nil_eq.symm)
  have hpos2 : AllPos (l2.map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hpos1 (g.feeRate x) (List.mem_map.mpr ⟨x, hp.symm.subset hx, rfl⟩)
  obtain ⟨r1, hl1, hp1ne, hp1fr, _, _⟩ := firstChunkOf_props g l1 hpos1 hne1
  obtain ⟨r2, hl2, hp2ne, hp2fr, _, _⟩ := firstChunkOf_props g l2 hpos2 hne2
  have hp1nd : (firstChunkOf g l1).1.Nodup := by rw [hl1] at hnd1; exact (List.nodup_append.mp hnd1).1
  have hp2nd : (firstChunkOf g l2).1.Nodup := by rw [hl2] at hnd2; exact (List.nodup_append.mp hnd2).1
  have hp1sub2 : ∀ x ∈ (firstChunkOf g l1).1, x ∈ l2 := fun x hx =>
    hp.subset (by rw [hl1]; exact List.mem_append_left _ hx)
  have hp2sub1 : ∀ x ∈ (firstChunkOf g l2).1, x ∈ l1 := fun x hx =>
    hp.symm.subset (by rw [hl2]; exact List.mem_append_left _ hx)
  have htopoSub : ∀ (A B P S : List Nat) (seen : Nat),
      A.Nodup → B.Nodup → A.Perm B →
      (∃ rB, B = P ++ rB) →
      (∃ rS, A.filter (fun x => maskHas (listToMask P) x) = S ++ rS) →
      IsTopoFrom g seen A → IsTopoFrom g seen B →
      IsTopoFrom g seen S ∧
      IsTopoFrom g (S.foldl (fun s x => maskSet s x) seen) (A.filter (fun x => !maskHas (listToMask S) x)) ∧
      IsTopoFrom g (S.foldl (fun s x => maskSet s x) seen) (B.filter (fun x => !maskHas (listToMask S) x)) := by
    intro A B P S seen hndA hndB hpAB ⟨rB, hB⟩ ⟨rS, hS⟩ htA htB
    have hPclosed : ∀ x ∈ P, ∀ a, maskHas (g.ancestors x) a = true → maskHas seen a = true ∨ a ∈ P := by
      have htP : IsTopoFrom g seen P := by rw [hB, isTopoFrom_append] at htB; exact htB.1
      clear hS htA htB hB hpAB hndA hndB rB rS
      suffices hf : ∀ (xs : List Nat) (s0 : Nat), IsTopoFrom g s0 xs →
          ∀ x ∈ xs, ∀ a, maskHas (g.ancestors x) a = true → maskHas s0 a = true ∨ a ∈ xs by
        exact hf P seen htP
      intro xs
      induction xs with
      | nil => intro _ _ x hx; simp at hx
      | cons y ys ihy =>
        intro s0 ⟨hy, hys⟩ x hx a ha
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · have hsub := (maskIsSubset_iff _ _).mp hy a ha
          rw [maskHas_maskSet] at hsub
          rcases Bool.or_eq_true_iff.mp hsub with hs | heq
          · exact Or.inl hs
          · have : x = a := of_decide_eq_true heq
            subst this; exact Or.inr (List.mem_cons_self ..)
        · rcases ihy (maskSet s0 y) hys x hmem a ha with hs | hm
          · rw [maskHas_maskSet] at hs
            rcases Bool.or_eq_true_iff.mp hs with hs0 | heq
            · exact Or.inl hs0
            · have : y = a := of_decide_eq_true heq
              subst this; exact Or.inr (List.mem_cons_self ..)
          · exact Or.inr (List.mem_cons_of_mem y hm)
    have htFilt : IsTopoFrom g seen (A.filter (fun x => maskHas (listToMask P) x)) := by
      suffices hf : ∀ (xs : List Nat) (s0 : Nat),
          (∀ i, maskHas seen i = true → maskHas s0 i = true) →
          (∀ x ∈ xs, x ∈ P → ∀ a, maskHas (g.ancestors x) a = true →
            maskHas s0 a = true ∨ a ∈ xs.filter (fun y => maskHas (listToMask P) y)) →
          IsTopoFrom g s0 xs →
          ∀ s1 : Nat,
            (∀ i, maskHas seen i = true → maskHas s1 i = true) →
            (∀ i, maskHas s0 i = true → (i ∈ P ∨ maskHas seen i = true) → maskHas s1 i = true) →
            IsTopoFrom g s1 (xs.filter (fun x => maskHas (listToMask P) x)) by
        exact hf A seen (fun _ h => h) (fun x hx hxP a ha => by
          rcases hPclosed x hxP a ha with hs | haP
          · exact Or.inl hs
          · exact Or.inr (List.mem_filter.mpr ⟨hpAB.symm.subset (by rw [hB]; exact List.mem_append_left _ haP),
              by rw [maskHas_listToMask]; exact decide_eq_true haP⟩)) htA seen (fun _ h => h) (fun _ h _ => h)
      intro xs
      induction xs with
      | nil => intro _ _ _ _ _ _ _; simp [IsTopoFrom]
      | cons y ys ihy =>
        intro s0 hs0 hcl ⟨hy, hys⟩ s1 hs1 hlink
        by_cases hyP : y ∈ P
        · have hyM : maskHas (listToMask P) y = true := by rw [maskHas_listToMask]; exact decide_eq_true hyP
          simp only [List.filter_cons, hyM, ↓reduceIte, IsTopoFrom]
          refine ⟨?_, ?_⟩
          · rw [maskIsSubset_iff]
            intro a ha
            have ha0 := (maskIsSubset_iff _ _).mp hy a ha
            rw [maskHas_maskSet] at ha0 ⊢
            rcases Bool.or_eq_true_iff.mp ha0 with hs | heq
            · rcases hPclosed y hyP a ha with hseen | haP
              · exact Bool.or_eq_true_iff.mpr (Or.inl (hs1 a hseen))
              · exact Bool.or_eq_true_iff.mpr (Or.inl (hlink a hs (Or.inl haP)))
            · exact Bool.or_eq_true_iff.mpr (Or.inr heq)
          · apply ihy (maskSet s0 y)
              (fun i hi => by rw [maskHas_maskSet]; exact Bool.or_eq_true_iff.mpr (Or.inl (hs0 i hi)))
              (fun x hx hxP a ha => by
                rcases hcl x (List.mem_cons_of_mem y hx) hxP a ha with hs | hm
                · left; rw [maskHas_maskSet]; exact Bool.or_eq_true_iff.mpr (Or.inl hs)
                · simp only [List.filter_cons, hyM, ↓reduceIte, List.mem_cons] at hm
                  rcases hm with rfl | hmr
                  · left; rw [maskHas_maskSet]; simp
                  · exact Or.inr hmr)
              hys (maskSet s1 y)
              (fun i hi => by rw [maskHas_maskSet]; exact Bool.or_eq_true_iff.mpr (Or.inl (hs1 i hi)))
              (fun i hi hok => by
                rw [maskHas_maskSet] at hi ⊢
                rcases Bool.or_eq_true_iff.mp hi with hs | heq
                · exact Bool.or_eq_true_iff.mpr (Or.inl (hlink i hs hok))
                · exact Bool.or_eq_true_iff.mpr (Or.inr heq))
        · have hyM : maskHas (listToMask P) y = false := by rw [maskHas_listToMask]; exact decide_eq_false hyP
          simp only [List.filter_cons, hyM, Bool.false_eq_true, ↓reduceIte]
          apply ihy (maskSet s0 y)
            (fun i hi => by rw [maskHas_maskSet]; exact Bool.or_eq_true_iff.mpr (Or.inl (hs0 i hi)))
            (fun x hx hxP a ha => by
              rcases hcl x (List.mem_cons_of_mem y hx) hxP a ha with hs | hm
              · left; rw [maskHas_maskSet]; exact Bool.or_eq_true_iff.mpr (Or.inl hs)
              · simp only [List.filter_cons, hyM, Bool.false_eq_true, ↓reduceIte] at hm
                exact Or.inr hm)
            hys s1 hs1
            (fun i hi hok => by
              rw [maskHas_maskSet] at hi
              rcases Bool.or_eq_true_iff.mp hi with hs | heq
              · exact hlink i hs hok
              · have : y = i := of_decide_eq_true heq
                subst this
                rcases hok with h1 | h2
                · exact absurd h1 hyP
                · exact hs1 y h2)
    have htS : IsTopoFrom g seen S := by
      rw [hS, isTopoFrom_append] at htFilt; exact htFilt.1
    have hfoldHas : ∀ i, maskHas (S.foldl (fun s x => maskSet s x) seen) i =
        (maskHas seen i || decide (i ∈ S)) := maskHas_listToMask_fold S seen
    have hseenSub : ∀ i, maskHas seen i = true → maskHas (S.foldl (fun s x => maskSet s x) seen) i = true := by
      intro i hi; rw [hfoldHas]; simp [hi]
    have hclosedS : ∀ x, (!maskHas (listToMask S) x) = false →
        maskHas (S.foldl (fun s x => maskSet s x) seen) x = true := by
      intro x hx
      have h1 : maskHas (listToMask S) x = true := by
        cases h : maskHas (listToMask S) x
        · rw [h] at hx; simp at hx
        · rfl
      rw [maskHas_listToMask] at h1
      rw [hfoldHas]; simp [of_decide_eq_true h1]
    refine ⟨htS, ?_, ?_⟩
    · exact isTopoFrom_filter g A _ _ (isTopoFrom_mono g A seen _ hseenSub htA) (fun x _ hx => hclosedS x hx)
    · exact isTopoFrom_filter g B _ _ (isTopoFrom_mono g B seen _ hseenSub htB) (fun x _ hx => hclosedS x hx)
  dsimp only
  by_cases hlt : feeRateLt (firstChunkOf g l1).2 (firstChunkOf g l2).2 = true
  · simp only [hlt, ↓reduceIte]
    let l1Sub := l1.filter (fun x => maskHas (listToMask (firstChunkOf g l2).1) x)
    have hl1SubPerm : l1Sub.Perm (firstChunkOf g l2).1 := by
      apply (List.perm_ext_iff_of_nodup (hnd1.filter _) hp2nd).mpr
      intro x
      simp only [List.mem_filter, maskHas_listToMask, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hx => ⟨hp2sub1 x hx, hx⟩⟩
    have hl1SubNe : l1Sub ≠ [] := fun h => hp2ne (by rw [h] at hl1SubPerm; exact hl1SubPerm.nil_eq.symm)
    have hl1SubPos : AllPos (l1Sub.map g.feeRate) := fun f hf => by
      simp only [l1Sub, List.mem_map, List.mem_filter] at hf
      rcases hf with ⟨x, ⟨hx1, _⟩, rfl⟩
      exact hpos1 (g.feeRate x) (List.mem_map.mpr ⟨x, hx1, rfl⟩)
    obtain ⟨sRest, hsSplit, hSne, _, _, _⟩ := firstChunkOf_props g l1Sub hl1SubPos hl1SubNe
    let seg := (firstChunkOf g l1Sub).1
    have hSnd : seg.Nodup := by
      have hndS : l1Sub.Nodup := hnd1.filter _
      rw [hsSplit] at hndS
      exact (List.nodup_append.mp hndS).1
    have hSsubP2 : ∀ x ∈ seg, x ∈ (firstChunkOf g l2).1 := fun x hx =>
      hl1SubPerm.subset (by rw [hsSplit]; exact List.mem_append_left _ hx)
    have hSsub1 : ∀ x ∈ seg, x ∈ l1 := fun x hx => hp2sub1 x (hSsubP2 x hx)
    have hSsub2 : ∀ x ∈ seg, x ∈ l2 := fun x hx => by rw [hl2]; exact List.mem_append_left _ (hSsubP2 x hx)
    have hp1' : (seg ++ l1.filter (fun x => !maskHas (listToMask seg) x)).Perm l1 :=
      (filter_sublist_perm_of_nodup l1 seg hnd1 hSnd hSsub1).symm
    have hp2' : (seg ++ l2.filter (fun x => !maskHas (listToMask seg) x)).Perm l2 :=
      (filter_sublist_perm_of_nodup l2 seg hnd2 hSnd hSsub2).symm
    have hlenLt : (l1.filter (fun x => !maskHas (listToMask seg) x)).length < l1.length := by
      have hlen := hp1'.length_eq
      rw [List.length_append] at hlen
      have hspos : 0 < seg.length := by
        cases hseg : seg with | nil => exact absurd hseg hSne | cons _ _ => simp
      omega
    have hpermRem : (l1.filter (fun x => !maskHas (listToMask seg) x)).Perm
        (l2.filter (fun x => !maskHas (listToMask seg) x)) :=
      (List.perm_append_left_iff seg).mp (hp1'.trans (hp.trans hp2'.symm))
    have hP2ge : feeRateLe (firstChunkOf g l1).2 (sumFeeFrac ((firstChunkOf g l2).1.map g.feeRate)) = true := by
      rw [← hp2fr]
      unfold feeRateLt at hlt; unfold feeRateLe
      have := of_decide_eq_true hlt
      exact decide_eq_true (by omega)
    have hge1 := extract_seg_ge_other g l1 (firstChunkOf g l2).1 seg hnd1 hpos1 hne1 hp2ne hp2sub1 hP2ge hp2nd rfl
    have hge2 := extract_sub_firstChunk_ge g l2 seg hnd2 hpos2 hne2 hSnd hSsubP2
    refine ⟨hSne, hSnd, hlenLt, hp1', hp2', hpermRem, hge1, hge2, ?_⟩
    intro seen ht1 ht2
    exact htopoSub l1 l2 (firstChunkOf g l2).1 seg seen hnd1 hnd2 hp ⟨r2, hl2⟩ ⟨sRest, hsSplit⟩ ht1 ht2
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    let l2Sub := l2.filter (fun x => maskHas (listToMask (firstChunkOf g l1).1) x)
    have hl2SubPerm : l2Sub.Perm (firstChunkOf g l1).1 := by
      apply (List.perm_ext_iff_of_nodup (hnd2.filter _) hp1nd).mpr
      intro x
      simp only [List.mem_filter, maskHas_listToMask, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun hx => ⟨hp1sub2 x hx, hx⟩⟩
    have hl2SubNe : l2Sub ≠ [] := fun h => hp1ne (by rw [h] at hl2SubPerm; exact hl2SubPerm.nil_eq.symm)
    have hl2SubPos : AllPos (l2Sub.map g.feeRate) := fun f hf => by
      simp only [l2Sub, List.mem_map, List.mem_filter] at hf
      rcases hf with ⟨x, ⟨hx2, _⟩, rfl⟩
      exact hpos2 (g.feeRate x) (List.mem_map.mpr ⟨x, hx2, rfl⟩)
    obtain ⟨sRest, hsSplit, hSne, _, _, _⟩ := firstChunkOf_props g l2Sub hl2SubPos hl2SubNe
    let seg := (firstChunkOf g l2Sub).1
    have hSnd : seg.Nodup := by
      have hndS : l2Sub.Nodup := hnd2.filter _
      rw [hsSplit] at hndS
      exact (List.nodup_append.mp hndS).1
    have hSsubP1 : ∀ x ∈ seg, x ∈ (firstChunkOf g l1).1 := fun x hx =>
      hl2SubPerm.subset (by rw [hsSplit]; exact List.mem_append_left _ hx)
    have hSsub1 : ∀ x ∈ seg, x ∈ l1 := fun x hx => by rw [hl1]; exact List.mem_append_left _ (hSsubP1 x hx)
    have hSsub2 : ∀ x ∈ seg, x ∈ l2 := fun x hx => hp1sub2 x (hSsubP1 x hx)
    have hp1' : (seg ++ l1.filter (fun x => !maskHas (listToMask seg) x)).Perm l1 :=
      (filter_sublist_perm_of_nodup l1 seg hnd1 hSnd hSsub1).symm
    have hp2' : (seg ++ l2.filter (fun x => !maskHas (listToMask seg) x)).Perm l2 :=
      (filter_sublist_perm_of_nodup l2 seg hnd2 hSnd hSsub2).symm
    have hlenLt : (l1.filter (fun x => !maskHas (listToMask seg) x)).length < l1.length := by
      have hlen := hp1'.length_eq
      rw [List.length_append] at hlen
      have hspos : 0 < seg.length := by
        cases hseg : seg with | nil => exact absurd hseg hSne | cons _ _ => simp
      omega
    have hpermRem : (l1.filter (fun x => !maskHas (listToMask seg) x)).Perm
        (l2.filter (fun x => !maskHas (listToMask seg) x)) :=
      (List.perm_append_left_iff seg).mp (hp1'.trans (hp.trans hp2'.symm))
    have hP1ge : feeRateLe (firstChunkOf g l2).2 (sumFeeFrac ((firstChunkOf g l1).1.map g.feeRate)) = true := by
      rw [← hp1fr]
      unfold feeRateLt at hlt; unfold feeRateLe
      have hnot : ¬ (firstChunkOf g l1).2.fee * (firstChunkOf g l2).2.size <
          (firstChunkOf g l2).2.fee * (firstChunkOf g l1).2.size := by
        intro h; exact hlt (decide_eq_true h)
      exact decide_eq_true (by omega)
    have hge1 := extract_sub_firstChunk_ge g l1 seg hnd1 hpos1 hne1 hSnd hSsubP1
    have hge2 := extract_seg_ge_other g l2 (firstChunkOf g l1).1 seg hnd2 hpos2 hne2 hp1ne hp1sub2 hP1ge hp1nd rfl
    refine ⟨hSne, hSnd, hlenLt, hp1', hp2', hpermRem, hge1, hge2, ?_⟩
    intro seen ht1 ht2
    have ⟨htS, ht2', ht1'⟩ := htopoSub l2 l1 (firstChunkOf g l1).1 seg seen hnd2 hnd1 hp.symm ⟨r1, hl1⟩ ⟨sRest, hsSplit⟩ ht2 ht1
    exact ⟨htS, ht1', ht2'⟩

theorem mergeLinearizations_main (g : DepGraph) :
    ∀ (n : Nat) (l1 l2 : List Nat),
      l1.length ≤ n → l1.Nodup → l1.Perm l2 → AllPos (l1.map g.feeRate) →
      (mergeLinearizations g l1 l2).Perm l1 ∧
      (compareChunks (chunkLinearization g (mergeLinearizations g l1 l2)) (chunkLinearization g l1)).isGe = true ∧
      (compareChunks (chunkLinearization g (mergeLinearizations g l1 l2)) (chunkLinearization g l2)).isGe = true ∧
      (∀ seen, IsTopoFrom g seen l1 → IsTopoFrom g seen l2 → IsTopoFrom g seen (mergeLinearizations g l1 l2)) := by
  intro n
  induction n with
  | zero =>
    intro l1 l2 hle _ hp _
    cases l1 with
    | nil =>
      have hl2 : l2 = [] := hp.nil_eq.symm
      subst hl2
      unfold mergeLinearizations
      simp [chunkLinearization, Common.ChunkLinearize.chunkLinearization, DepGraph.toGraphOps, chunkList, chunkListRev, compareChunks, compareChunksLoop, PartOrd.isGe, IsTopoFrom]
    | cons _ _ => simp at hle
  | succ k ih =>
    intro l1 l2 hle hnd1 hp hpos1
    cases l1 with
    | nil =>
      have hl2 : l2 = [] := hp.nil_eq.symm
      subst hl2
      unfold mergeLinearizations
      simp [chunkLinearization, Common.ChunkLinearize.chunkLinearization, DepGraph.toGraphOps, chunkList, chunkListRev, compareChunks, compareChunksLoop, PartOrd.isGe, IsTopoFrom]
    | cons a as =>
      have hne1 : a :: as ≠ [] := by simp
      have hstep := mergeLinearizations_step_props g (a :: as) l2 hnd1 hp hpos1 hne1
      rcases hstep with ⟨hSne, hSnd, hlenLt, hp1', hp2', hpermRem, hge1, hge2, htopoStep⟩
      let seg :=
        if feeRateLt (firstChunkOf g (a :: as)).2 (firstChunkOf g l2).2 then
          (firstChunkOf g ((a :: as).filter (fun x => maskHas (listToMask (firstChunkOf g l2).1) x))).1
        else
          (firstChunkOf g (l2.filter (fun x => maskHas (listToMask (firstChunkOf g (a :: as)).1) x))).1
      let l1' := (a :: as).filter (fun x => !maskHas (listToMask seg) x)
      let l2' := l2.filter (fun x => !maskHas (listToMask seg) x)
      have hSne' : seg ≠ [] := hSne
      have hlenLt' : l1'.length < (a :: as).length := hlenLt
      have hsegNotEmpty : seg.isEmpty = false := by
        cases h : seg with | nil => exact absurd h hSne' | cons _ _ => rfl
      have hunfold : mergeLinearizations g (a :: as) l2 = seg ++ mergeLinearizations g l1' l2' := by
        conv => lhs; unfold mergeLinearizations
        dsimp only
        change (if (a :: as).isEmpty then [] else
          let seg' := if seg.isEmpty then (firstChunkOf g (a :: as)).1 else seg
          let l1x := (a :: as).filter (fun x => !maskHas (listToMask seg') x)
          let l2x := l2.filter (fun x => !maskHas (listToMask seg') x)
          if h : l1x.length < (a :: as).length then seg' ++ mergeLinearizations g l1x l2x else a :: as) =
          seg ++ mergeLinearizations g l1' l2'
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hsegNotEmpty]
        split
        · rfl
        · exact absurd hlenLt' ‹_›
      rw [hunfold]
      have hlen' : l1'.length ≤ k := by simp only [List.length_cons] at hle hlenLt'; omega
      have hnd1' : l1'.Nodup := hnd1.filter _
      have hpos1' : AllPos (l1'.map g.feeRate) := fun f hf => by
        simp only [l1', List.mem_map, List.mem_filter] at hf
        rcases hf with ⟨x, ⟨hx1, _⟩, rfl⟩
        exact hpos1 (g.feeRate x) (List.mem_map.mpr ⟨x, hx1, rfl⟩)
      have ⟨hpermRec, hgeRec1, hgeRec2, htopoRec⟩ := ih l1' l2' hlen' hnd1' hpermRem hpos1'
      have hpermOut : (seg ++ mergeLinearizations g l1' l2').Perm (a :: as) :=
        (List.Perm.append_left seg hpermRec).trans hp1'
      have hposS : AllPos (seg.map g.feeRate) := fun f hf => by
        simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
        exact hpos1 (g.feeRate x) (List.mem_map.mpr ⟨x, hp1'.subset (List.mem_append_left _ hx), rfl⟩)
      have hpos2' : AllPos (l2'.map g.feeRate) := fun f hf => by
        simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
        exact hpos1' (g.feeRate x) (List.mem_map.mpr ⟨x, hpermRem.symm.subset hx, rfl⟩)
      have hposM : AllPos ((mergeLinearizations g l1' l2').map g.feeRate) := fun f hf => by
        simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
        exact hpos1' (g.feeRate x) (List.mem_map.mpr ⟨x, hpermRec.subset hx, rfl⟩)
      have hpos2 : AllPos (l2.map g.feeRate) := fun f hf => by
        simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
        exact hpos1 (g.feeRate x) (List.mem_map.mpr ⟨x, hp.symm.subset hx, rfl⟩)
      have hApp1 := chunkList_append_prefix_ge (seg.map g.feeRate) (l1'.map g.feeRate)
        ((mergeLinearizations g l1' l2').map g.feeRate) hposS hpos1' hposM
        (sumFeeFrac_perm (hpermRec.symm.map g.feeRate)) hgeRec1
      have hApp2 := chunkList_append_prefix_ge (seg.map g.feeRate) (l2'.map g.feeRate)
        ((mergeLinearizations g l1' l2').map g.feeRate) hposS hpos2' hposM
        (sumFeeFrac_perm ((hpermRec.trans hpermRem).symm.map g.feeRate)) hgeRec2
      rw [← List.map_append, ← List.map_append] at hApp1 hApp2
      have hFinal1 := compareChunks_trans_ge _ _ _
        (chunkLinearization_allPos g (seg ++ mergeLinearizations g l1' l2') (by rw [List.map_append]; exact allPos_append hposS hposM))
        (chunkLinearization_allPos g (seg ++ l1') (by rw [List.map_append]; exact allPos_append hposS hpos1'))
        (chunkLinearization_allPos g (a :: as) hpos1)
        hApp1 hge1
      have hFinal2 := compareChunks_trans_ge _ _ _
        (chunkLinearization_allPos g (seg ++ mergeLinearizations g l1' l2') (by rw [List.map_append]; exact allPos_append hposS hposM))
        (chunkLinearization_allPos g (seg ++ l2') (by rw [List.map_append]; exact allPos_append hposS hpos2'))
        (chunkLinearization_allPos g l2 hpos2)
        hApp2 hge2
      refine ⟨hpermOut, hFinal1, hFinal2, ?_⟩
      intro seen ht1 ht2
      have ⟨htS, ht1', ht2'⟩ := htopoStep seen ht1 ht2
      rw [isTopoFrom_append]
      exact ⟨htS, htopoRec _ ht1' ht2'⟩

theorem mergeLinearizations_perm (g : DepGraph) (l1 l2 : List Nat)
    (hvalid : ValidAcyclic g) (h1 : l1.Perm g.positionsList) (h2 : l2.Perm g.positionsList) :
    (mergeLinearizations g l1 l2).Perm g.positionsList := by
  have hnd1 : l1.Nodup := (h1.nodup_iff).mpr (maskToList_nodup g.used)
  have hpos1 : AllPos (l1.map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hvalid.posSize x ((mem_maskToList_iff g.used x).mp (h1.subset hx))
  have h := mergeLinearizations_main g l1.length l1 l2 (Nat.le_refl _) hnd1 (h1.trans h2.symm) hpos1
  exact h.1.trans h1

theorem mergeLinearizations_isTopoValid (g : DepGraph) (l1 l2 : List Nat)
    (hvalid : ValidAcyclic g) (h1 : l1.Perm g.positionsList) (h2 : l2.Perm g.positionsList)
    (ht1 : g.isTopoValid l1 = true) (ht2 : g.isTopoValid l2 = true) :
    g.isTopoValid (mergeLinearizations g l1 l2) = true := by
  rw [isTopoValid_eq_true_iff_from] at ht1 ht2 ⊢
  have hnd1 : l1.Nodup := (h1.nodup_iff).mpr (maskToList_nodup g.used)
  have hpos1 : AllPos (l1.map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hvalid.posSize x ((mem_maskToList_iff g.used x).mp (h1.subset hx))
  have h := mergeLinearizations_main g l1.length l1 l2 (Nat.le_refl _) hnd1 (h1.trans h2.symm) hpos1
  exact h.2.2.2 0 ht1 ht2

theorem mergeLinearizations_ge_left (g : DepGraph) (l1 l2 : List Nat)
    (hvalid : ValidAcyclic g) (h1 : l1.Perm g.positionsList) (h2 : l2.Perm g.positionsList) :
    (compareChunks (chunkLinearization g (mergeLinearizations g l1 l2)) (chunkLinearization g l1)).isGe = true := by
  have hnd1 : l1.Nodup := (h1.nodup_iff).mpr (maskToList_nodup g.used)
  have hpos1 : AllPos (l1.map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hvalid.posSize x ((mem_maskToList_iff g.used x).mp (h1.subset hx))
  exact (mergeLinearizations_main g l1.length l1 l2 (Nat.le_refl _) hnd1 (h1.trans h2.symm) hpos1).2.1

theorem mergeLinearizations_ge_right (g : DepGraph) (l1 l2 : List Nat)
    (hvalid : ValidAcyclic g) (h1 : l1.Perm g.positionsList) (h2 : l2.Perm g.positionsList) :
    (compareChunks (chunkLinearization g (mergeLinearizations g l1 l2)) (chunkLinearization g l2)).isGe = true := by
  have hnd1 : l1.Nodup := (h1.nodup_iff).mpr (maskToList_nodup g.used)
  have hpos1 : AllPos (l1.map g.feeRate) := fun f hf => by
    simp only [List.mem_map] at hf; rcases hf with ⟨x, hx, rfl⟩
    exact hvalid.posSize x ((mem_maskToList_iff g.used x).mp (h1.subset hx))
  exact (mergeLinearizations_main g l1.length l1 l2 (Nat.le_refl _) hnd1 (h1.trans h2.symm) hpos1).2.2.1

end ClusterLinearize
