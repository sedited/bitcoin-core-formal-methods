import Common.FeeFrac
import RbfPolicy

open Common

namespace Mempool

theorem improvesFeerateDiagram_eq (oldChunks newChunks : List FeeFrac) :
    improvesFeerateDiagram oldChunks newChunks = (compareChunks newChunks oldChunks == .gt) := rfl

theorem improvesFeerateDiagram_iff_compareChunks_lt (oldChunks newChunks : List FeeFrac)
    (hOld : AllPos oldChunks) (hNew : AllPos newChunks) :
    improvesFeerateDiagram oldChunks newChunks = true ↔ compareChunks oldChunks newChunks = .lt := by
  unfold improvesFeerateDiagram
  simp only [beq_iff_eq]
  rw [compareChunks_flip newChunks oldChunks hNew hOld]
  cases compareChunks oldChunks newChunks <;> simp [PartOrd.flip]

theorem improvesFeerateDiagram_iff_dominates (oldChunks newChunks : List FeeFrac)
    (hOld : AllPos oldChunks) (hNew : AllPos newChunks) :
    improvesFeerateDiagram oldChunks newChunks = true ↔
      (∀ p d (hd : 0 < d), 0 ≤ p →
        QVal.le (evalDiagram oldChunks hOld p d hd) (evalDiagram newChunks hNew p d hd)) ∧
      (∃ p d, ∃ hd : 0 < d, 0 ≤ p ∧
        QVal.lt (evalDiagram oldChunks hOld p d hd) (evalDiagram newChunks hNew p d hd)) := by
  have hspec := compareChunks_spec newChunks oldChunks hNew hOld
  unfold improvesFeerateDiagram
  simp only [beq_iff_eq]
  constructor
  · intro h
    rw [h] at hspec
    exact ⟨hspec.1, hspec.2⟩
  · rintro ⟨hle, ⟨pw, dw, hdw, hpw, hlt⟩⟩
    cases hcmp : compareChunks newChunks oldChunks with
    | gt => rfl
    | eq =>
      rw [hcmp] at hspec
      have heqv := hspec pw dw hdw hpw
      unfold QVal.eqv QVal.lt at *
      omega
    | lt =>
      rw [hcmp] at hspec
      have hge := hspec.1 pw dw hdw hpw
      unfold QVal.le QVal.lt at *
      omega
    | unordered =>
      rw [hcmp] at hspec
      rcases hspec.2 with ⟨p2, d2, hd2, hp2, hlt2⟩
      have hle2 := hle p2 d2 hd2 hp2
      unfold QVal.le QVal.lt at *
      omega

theorem improvesFeerateDiagram_iff_dominates_bounded (oldChunks newChunks : List FeeFrac)
    (hOld : AllPos oldChunks) (hNew : AllPos newChunks) :
    let S := max (sumFeeFrac oldChunks).size (sumFeeFrac newChunks).size
    improvesFeerateDiagram oldChunks newChunks = true ↔
      (∀ p d (hd : 0 < d), 0 ≤ p → p ≤ S * d →
        QVal.le (evalDiagram oldChunks hOld p d hd) (evalDiagram newChunks hNew p d hd)) ∧
      (∃ p d, ∃ hd : 0 < d, 0 ≤ p ∧ p ≤ S * d ∧
        QVal.lt (evalDiagram oldChunks hOld p d hd) (evalDiagram newChunks hNew p d hd)) := by
  intro S
  rw [improvesFeerateDiagram_iff_dominates oldChunks newChunks hOld hNew]
  have hS_nonneg : 0 ≤ S := by
    have := sumFeeFrac_nonneg_size oldChunks hOld
    omega
  have hOldS := evalDiagram_ge_total oldChunks hOld S 1 (by omega) (by simp only [Int.mul_one]; omega)
  have hNewS := evalDiagram_ge_total newChunks hNew S 1 (by omega) (by simp only [Int.mul_one]; omega)
  constructor
  · rintro ⟨hle, ⟨p, d, hd, hp, hlt⟩⟩
    refine ⟨fun p' d' hd' hp' _ => hle p' d' hd' hp', ?_⟩
    by_cases hbound : p ≤ S * d
    · exact ⟨p, d, hd, hp, hbound, hlt⟩
    · have hgeOld : (sumFeeFrac oldChunks).size * d ≤ p := by
        have h1 : (sumFeeFrac oldChunks).size * d ≤ S * d :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hgeNew : (sumFeeFrac newChunks).size * d ≤ p := by
        have h1 : (sumFeeFrac newChunks).size * d ≤ S * d :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hOldP := evalDiagram_ge_total oldChunks hOld p d hd hgeOld
      have hNewP := evalDiagram_ge_total newChunks hNew p d hd hgeNew
      have hltEnd : QVal.lt ⟨(sumFeeFrac oldChunks).fee, 1, by omega⟩ ⟨(sumFeeFrac newChunks).fee, 1, by omega⟩ :=
        QVal.lt_of_eqv_left (QVal.eqv_symm hOldP) (QVal.lt_of_eqv_right (QVal.eqv_symm hNewP) hlt)
      refine ⟨S, 1, by omega, hS_nonneg, by simp, ?_⟩
      exact QVal.lt_of_eqv_left hOldS (QVal.lt_of_eqv_right hNewS hltEnd)
  · rintro ⟨hle, ⟨p, d, hd, hp, _, hlt⟩⟩
    refine ⟨?_, ⟨p, d, hd, hp, hlt⟩⟩
    intro p' d' hd' hp'
    by_cases hbound : p' ≤ S * d'
    · exact hle p' d' hd' hp' hbound
    · have hleS := hle S 1 (by omega) hS_nonneg (by simp)
      have hgeOld : (sumFeeFrac oldChunks).size * d' ≤ p' := by
        have h1 : (sumFeeFrac oldChunks).size * d' ≤ S * d' :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hgeNew : (sumFeeFrac newChunks).size * d' ≤ p' := by
        have h1 : (sumFeeFrac newChunks).size * d' ≤ S * d' :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have hOldP := evalDiagram_ge_total oldChunks hOld p' d' hd' hgeOld
      have hNewP := evalDiagram_ge_total newChunks hNew p' d' hd' hgeNew
      have hEnd : QVal.le ⟨(sumFeeFrac oldChunks).fee, 1, by omega⟩ ⟨(sumFeeFrac newChunks).fee, 1, by omega⟩ :=
        QVal.le_of_eqv_left (QVal.eqv_symm hOldS) (QVal.le_of_eqv_right (QVal.eqv_symm hNewS) hleS)
      exact QVal.le_of_eqv_left hOldP (QVal.le_of_eqv_right hNewP hEnd)

theorem improvesFeerateDiagram_no_regression (oldChunks newChunks : List FeeFrac)
    (h : improvesFeerateDiagram oldChunks newChunks = true)
    (hOld : AllPos oldChunks) (hNew : AllPos newChunks)
    (p d : Int) (hd : 0 < d) (hp : 0 ≤ p) :
    QVal.le (evalDiagram oldChunks hOld p d hd) (evalDiagram newChunks hNew p d hd) :=
  ((improvesFeerateDiagram_iff_dominates oldChunks newChunks hOld hNew).mp h).1 p d hd hp

theorem improvesFeerateDiagram_total_fee_le (oldChunks newChunks : List FeeFrac)
    (hOld : AllPos oldChunks) (hNew : AllPos newChunks)
    (h : improvesFeerateDiagram oldChunks newChunks = true) :
    (sumFeeFrac oldChunks).fee ≤ (sumFeeFrac newChunks).fee := by
  have hle := ((improvesFeerateDiagram_iff_dominates oldChunks newChunks hOld hNew).mp h).1
  let S := max (sumFeeFrac oldChunks).size (sumFeeFrac newChunks).size
  have hS : 0 ≤ S := by
    have := sumFeeFrac_nonneg_size oldChunks hOld
    omega
  have hleS := hle S 1 (by omega) hS
  have hOldS := evalDiagram_ge_total oldChunks hOld S 1 (by omega) (by simp only [Int.mul_one]; omega)
  have hNewS := evalDiagram_ge_total newChunks hNew S 1 (by omega) (by simp only [Int.mul_one]; omega)
  have hEnd := QVal.le_of_eqv_left (QVal.eqv_symm hOldS) (QVal.le_of_eqv_right (QVal.eqv_symm hNewS) hleS)
  simp only [QVal.le, Int.mul_one] at hEnd
  exact hEnd

theorem improvesFeerateDiagram_empty_false :
    improvesFeerateDiagram [] [] = false := by
  simp [improvesFeerateDiagram, compareChunks, compareChunksLoop]

theorem buildDiagramFrom_sizes_strictly_increasing (acc : FeeFrac) (cs : List FeeFrac)
    (h : AllPos cs) :
    ∀ i (hi : i + 1 < (buildDiagramFrom acc cs).length),
      (buildDiagramFrom acc cs)[i].size < (buildDiagramFrom acc cs)[i + 1].size := by
  induction cs generalizing acc with
  | nil =>
    intro i hi
    simp [buildDiagramFrom] at hi
  | cons c rest ih =>
    intro i hi
    have hc : 0 < c.size := h c (by simp)
    have hrest : AllPos rest := fun x hx => h x (by simp [hx])
    cases i with
    | zero =>
      cases rest with
      | nil =>
        simp [buildDiagramFrom, FeeFrac.add]
        omega
      | cons c2 r2 =>
        simp [buildDiagramFrom, FeeFrac.add]
        omega
    | succ j =>
      simp only [buildDiagramFrom, List.getElem_cons_succ] at hi ⊢
      exact ih (FeeFrac.add acc c) hrest j (by simpa [buildDiagramFrom] using hi)

theorem buildDiagram_sizes_strictly_increasing (cs : List FeeFrac) (h : AllPos cs) :
    ∀ i (hi : i + 1 < (buildDiagram cs).length),
      (buildDiagram cs)[i].size < (buildDiagram cs)[i + 1].size :=
  buildDiagramFrom_sizes_strictly_increasing FeeFrac.empty cs h

theorem improvesFeerateDiagram_irrefl (d : List FeeFrac) (hpos : AllPos d) :
    improvesFeerateDiagram d d = false := by
  unfold improvesFeerateDiagram
  rw [compareChunks_refl d hpos]
  rfl

theorem improvesFeerateDiagram_asym (d0 d1 : List FeeFrac) (hpos0 : AllPos d0) (hpos1 : AllPos d1)
    (h01 : improvesFeerateDiagram d0 d1 = true) :
    improvesFeerateDiagram d1 d0 = false := by
  unfold improvesFeerateDiagram at h01 ⊢
  simp only [beq_iff_eq] at h01
  rw [compareChunks_flip d0 d1 hpos0 hpos1, h01]
  rfl

theorem improvesFeerateDiagram_trans (d0 d1 d2 : List FeeFrac)
    (hpos0 : AllPos d0) (hpos1 : AllPos d1) (hpos2 : AllPos d2)
    (h01 : improvesFeerateDiagram d0 d1 = true)
    (h12 : improvesFeerateDiagram d1 d2 = true) :
    improvesFeerateDiagram d0 d2 = true := by
  unfold improvesFeerateDiagram at h01 h12 ⊢
  simp only [beq_iff_eq] at h01 h12 ⊢
  exact compareChunks_trans_gt d2 d1 d0 hpos2 hpos1 hpos0 h12 (by simp [h01, PartOrd.isGe])

inductive RbfChain : List FeeFrac → List FeeFrac → Prop where
  | single {d0 d1 : List FeeFrac} :
      AllPos d0 → AllPos d1 → improvesFeerateDiagram d0 d1 = true → RbfChain d0 d1
  | step {d0 d1 d2 : List FeeFrac} :
      AllPos d0 → AllPos d1 → improvesFeerateDiagram d0 d1 = true → RbfChain d1 d2 → RbfChain d0 d2

theorem rbf_chain_pos {d0 dk : List FeeFrac} (h : RbfChain d0 dk) : AllPos d0 ∧ AllPos dk := by
  induction h with
  | single h0 h1 _ => exact ⟨h0, h1⟩
  | step h0 _ _ _ ih => exact ⟨h0, ih.2⟩

theorem rbf_chain_trans {d0 dk : List FeeFrac} (h : RbfChain d0 dk) :
    improvesFeerateDiagram d0 dk = true := by
  induction h with
  | single _ _ hstep => exact hstep
  | step h0 h1 h01 hrest ih =>
    exact improvesFeerateDiagram_trans _ _ _ h0 h1 (rbf_chain_pos hrest).2 h01 ih

theorem rbf_no_cycle (d : List FeeFrac) : ¬ RbfChain d d := by
  intro h
  have himp := rbf_chain_trans h
  rw [improvesFeerateDiagram_irrefl d (rbf_chain_pos h).1] at himp
  cases himp

def IsImprovingSeq : List (List FeeFrac) → Prop
  | [] => True
  | [d] => AllPos d
  | d0 :: d1 :: rest => AllPos d0 ∧ improvesFeerateDiagram d0 d1 = true ∧ IsImprovingSeq (d1 :: rest)

theorem isImprovingSeq_head_pos (d : List FeeFrac) (ds : List (List FeeFrac))
    (hseq : IsImprovingSeq (d :: ds)) : AllPos d := by
  cases ds with
  | nil => exact hseq
  | cons _ _ => exact hseq.1

theorem isImprovingSeq_head_lt_mem (d : List FeeFrac) (ds : List (List FeeFrac))
    (hseq : IsImprovingSeq (d :: ds)) :
    ∀ x ∈ ds, AllPos x ∧ improvesFeerateDiagram d x = true := by
  induction ds generalizing d with
  | nil =>
    intro x hx
    simp at hx
  | cons d1 rest ih =>
    intro x hx
    rcases hseq with ⟨h0, h01, htail⟩
    have h1 := isImprovingSeq_head_pos d1 rest htail
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨h1, h01⟩
    · have hx := ih d1 htail x hmem
      exact ⟨hx.1, improvesFeerateDiagram_trans d d1 x h0 h1 hx.1 h01 hx.2⟩

theorem rbf_sequence_nodup (ds : List (List FeeFrac)) (hseq : IsImprovingSeq ds) :
    ds.Nodup := by
  induction ds with
  | nil => exact List.nodup_nil
  | cons d rest ih =>
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have himp := (isImprovingSeq_head_lt_mem d rest hseq d hmem).2
      rw [improvesFeerateDiagram_irrefl d (isImprovingSeq_head_pos d rest hseq)] at himp
      cases himp
    · cases rest with
      | nil => exact List.nodup_nil
      | cons d1 r1 => exact ih hseq.2.2

theorem diagramCheck_true {tape : Tape} (h : (diagramCheck tape).1 = true) :
    ∃ o n rest, tape = (o, n) :: rest ∧ improvesFeerateDiagram o n = true ∧ (diagramCheck tape).2 = rest := by
  cases tape with
  | nil => simp [diagramCheck, improvesFeerateDiagram, compareChunks, compareChunksLoop] at h
  | cons hd rest =>
    obtain ⟨o, n⟩ := hd
    exact ⟨o, n, rest, rfl, h, rfl⟩

theorem mkFeeRate_empty_of_nonpos (fee vsize : Int) (h : vsize ≤ 0) :
    mkFeeRate fee vsize = FeeFrac.empty := by
  unfold mkFeeRate
  have hnot : ¬ vsize > 0 := by omega
  simp [hnot]

theorem mkFeeRatePerK_size_pos (feePerK : Int) :
    0 < (mkFeeRatePerK feePerK).size := by
  simp [mkFeeRatePerK]

theorem getFee_nonneg (relayFee : FeeFrac) (vsize : Int)
    (hfee : 0 ≤ relayFee.fee) (hvsize : 0 ≤ vsize) :
    0 ≤ getFee relayFee vsize := by
  unfold getFee
  split
  · omega
  · next hpos =>
    unfold FeeFrac.evalFeeUp
    have hs : 0 < relayFee.size := by omega
    have hprod : 0 ≤ relayFee.fee * vsize := Int.mul_nonneg hfee hvsize
    have hdiv := Int.mul_ediv_add_emod (-(relayFee.fee * vsize)) relayFee.size
    have hmod : 0 ≤ (-(relayFee.fee * vsize)) % relayFee.size := Int.emod_nonneg _ (by omega)
    have hle : relayFee.size * ((-(relayFee.fee * vsize)) / relayFee.size) ≤ 0 := by omega
    have hle' : ((-(relayFee.fee * vsize)) / relayFee.size) * relayFee.size ≤ 0 * relayFee.size := by
      rw [Int.mul_comm, Int.zero_mul]; exact hle
    have := int_mul_le_of_pos hs hle'
    omega

theorem getFee_pos_of_pos (relayFee : FeeFrac) (vsize : Int)
    (hfee : 0 < relayFee.fee) (hsize : 0 < relayFee.size) (hvsize : 0 < vsize) :
    0 < getFee relayFee vsize := by
  unfold getFee
  have hnot : ¬ relayFee.size ≤ 0 := by omega
  simp only [hnot, ite_false, FeeFrac.evalFeeUp]
  have hprod : 0 < relayFee.fee * vsize := Int.mul_pos hfee hvsize
  have hdiv := Int.mul_ediv_add_emod (-(relayFee.fee * vsize)) relayFee.size
  have hmod : 0 ≤ (-(relayFee.fee * vsize)) % relayFee.size := Int.emod_nonneg _ (by omega)
  have hlt : relayFee.size * ((-(relayFee.fee * vsize)) / relayFee.size) < 0 := by omega
  have hlt' : ((-(relayFee.fee * vsize)) / relayFee.size) * relayFee.size < 0 * relayFee.size := by
    rw [Int.mul_comm, Int.zero_mul]; exact hlt
  have := int_mul_lt_of_pos hsize hlt'
  omega

theorem getFee_mono (relayFee : FeeFrac) (v1 v2 : Int)
    (hfee : 0 ≤ relayFee.fee) (hv : v1 ≤ v2) :
    getFee relayFee v1 ≤ getFee relayFee v2 := by
  unfold getFee
  split
  · omega
  · next hpos =>
    unfold FeeFrac.evalFeeUp
    have hs : 0 < relayFee.size := by omega
    have hprod : relayFee.fee * v1 ≤ relayFee.fee * v2 :=
      Int.mul_le_mul_of_nonneg_left hv hfee
    have hdiv1 := Int.mul_ediv_add_emod (-(relayFee.fee * v1)) relayFee.size
    have hdiv2 := Int.mul_ediv_add_emod (-(relayFee.fee * v2)) relayFee.size
    have hmod1 : (-(relayFee.fee * v1)) % relayFee.size < relayFee.size := Int.emod_lt_of_pos _ hs
    have hmod2 : 0 ≤ (-(relayFee.fee * v2)) % relayFee.size := Int.emod_nonneg _ (by omega)
    have hlt : relayFee.size * ((-(relayFee.fee * v2)) / relayFee.size) <
               relayFee.size * (((-(relayFee.fee * v1)) / relayFee.size) + 1) := by
      rw [Int.mul_add, Int.mul_one]
      omega
    have hlt' : ((-(relayFee.fee * v2)) / relayFee.size) * relayFee.size <
                (((-(relayFee.fee * v1)) / relayFee.size) + 1) * relayFee.size := by
      rw [Int.mul_comm _ relayFee.size, Int.mul_comm _ relayFee.size]
      exact hlt
    have := int_mul_lt_of_pos hs hlt'
    omega

theorem paysForRBF_sound (originalFees replacementFees replacementVsize : Int) (relayFee : FeeFrac)
    (h : paysForRBF originalFees replacementFees replacementVsize relayFee = true) :
    originalFees ≤ replacementFees ∧
    originalFees + getFee relayFee replacementVsize ≤ replacementFees := by
  unfold paysForRBF at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem paysForRBF_strict_increase (originalFees replacementFees replacementVsize : Int)
    (relayFee : FeeFrac)
    (h : paysForRBF originalFees replacementFees replacementVsize relayFee = true)
    (hinc : 0 < getFee relayFee replacementVsize) :
    originalFees < replacementFees := by
  have hs := paysForRBF_sound originalFees replacementFees replacementVsize relayFee h
  omega

theorem paysForRBF_strict_of_pos_feerate (originalFees replacementFees replacementVsize : Int)
    (relayFee : FeeFrac)
    (h : paysForRBF originalFees replacementFees replacementVsize relayFee = true)
    (hfee : 0 < relayFee.fee) (hsize : 0 < relayFee.size) (hvsize : 0 < replacementVsize) :
    originalFees < replacementFees := by
  exact paysForRBF_strict_increase originalFees replacementFees replacementVsize relayFee h
    (getFee_pos_of_pos relayFee replacementVsize hfee hsize hvsize)

inductive FeePayChain (delta : Int) : Nat → Int → Int → Prop where
  | zero (f : Int) : FeePayChain delta 0 f f
  | step {k : Nat} {f0 f1 f2 vsize : Int} {relayFee : FeeFrac} :
      paysForRBF f0 f1 vsize relayFee = true →
      delta ≤ getFee relayFee vsize →
      FeePayChain delta k f1 f2 →
      FeePayChain delta (k + 1) f0 f2

theorem paysForRBF_chain_fee_bound {delta : Int} {k : Nat} {fInit fFinal : Int}
    (h : FeePayChain delta k fInit fFinal) :
    fInit + (k : Int) * delta ≤ fFinal := by
  induction h with
  | zero f => simp
  | @step k' _ _ _ _ _ hpays hdelta _ ih =>
    have hs := paysForRBF_sound _ _ _ _ hpays
    have hnat : ((k' + 1 : Nat) : Int) * delta = (k' : Int) * delta + delta := by
      simp [Int.add_mul]
    omega

theorem entriesAndTxidsDisjoint_iff (ancestors directConflicts : List Nat) :
    entriesAndTxidsDisjoint ancestors directConflicts = true ↔
      ∀ a ∈ ancestors, a ∉ directConflicts := by
  unfold entriesAndTxidsDisjoint
  simp [List.all_eq_true]

theorem paysForRBFError_none_iff (originalFees replacementFees replacementVsize : Int) (relayFee : FeeFrac) :
    paysForRBFError originalFees replacementFees replacementVsize relayFee = none ↔
      paysForRBF originalFees replacementFees replacementVsize relayFee = true := by
  unfold paysForRBFError paysForRBF
  by_cases h1 : replacementFees < originalFees <;>
    by_cases h2 : replacementFees - originalFees < getFee relayFee replacementVsize <;>
    simp [h1, h2] <;> omega

theorem replacementChecks_work_bounds (env : Env) (pool : List Tx) (tape : Tape) (t : Tx)
    (conflicts all : List Nat) (h : (replacementChecks env pool tape t conflicts).1 = .ok all) :
    countDistinctClusters pool conflicts ≤ MAX_REPLACEMENT_CANDIDATES ∧
    all = descendants pool conflicts ∧
    paysForRBF (sumFee (pool.filter (fun p => all.contains p.id))) t.fee t.vsize
      env.cfg.incrementalRelayFee = true ∧
    withinClusterLimits env.cfg (without pool all ++ [t]) = true ∧
    ∃ o n, tape.head? = some (o, n) ∧ improvesFeerateDiagram o n = true ∧
      compareChunksSteps n o ≤ n.length + o.length := by
  unfold replacementChecks at h
  dsimp only at h
  split at h
  · simp at h
  · next hcount =>
    split at h
    · simp at h
    · next hpays =>
      split at h
      · simp at h
      · next hlim =>
        split at h
        · simp at h
        · next himp =>
          simp only [Except.ok.injEq] at h
          subst h
          have hd : (diagramCheck tape).1 = true := by simpa using himp
          obtain ⟨o, n, rest, htape, hon, _⟩ := diagramCheck_true hd
          exact ⟨by omega, rfl, (paysForRBFError_none_iff _ _ _ _).mp hpays, by simpa using hlim,
            o, n, by simp [htape], hon, compareChunksSteps_le n o⟩

theorem preChecks_ok_conflicts (env : Env) (pool view : List Tx) (pf : Bool) (t : Tx) (pre : PreOk)
    (h : preChecks env pool view pf t = .ok pre) :
    pre.conflicts = directConflicts pool t ∧ pre.parents = ids (pool.filter (fun p => t.spendsFrom p.id)) := by
  unfold preChecks at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, rfl⟩

theorem acceptAfterPreChecks_valid_spec (env : Env) (pool : List Tx) (tape : Tape) (t : Tx) (pre : PreOk)
    (h : (acceptAfterPreChecks env pool tape t pre).result.rtype = .valid) :
    ∃ all, (rbfStage env pool tape t pre).1 = .ok all ∧
      (acceptAfterPreChecks env pool tape t pre).pool = without pool all ++ [t] ∧
      (acceptAfterPreChecks env pool tape t pre).result.replaced = all ∧
      withinClusterLimits env.cfg (without pool all ++ [t]) = true ∧
      (pre.conflicts.isEmpty = false →
        entriesAndTxidsDisjoint (ancestors pool pre.parents) pre.conflicts = true) := by
  unfold acceptAfterPreChecks at h ⊢
  dsimp only at h ⊢
  split at h
  · simp [AcceptResult.fail] at h
  · next all hall =>
    split at h
    · simp [AcceptResult.fail] at h
    · next hlim =>
      split at h
      · simp [AcceptResult.fail] at h
      · next hdisj =>
        simp only [hall, hlim, hdisj]
        refine ⟨all, rfl, rfl, rfl, by simpa using hlim, ?_⟩
        intro hne
        simpa [hne] using hdisj

theorem acceptSingle_valid_spec (env : Env) (pool : List Tx) (tape : Tape) (t : Tx)
    (h : (acceptSingle env pool tape t).result.rtype = .valid) :
    ∃ all, (acceptSingle env pool tape t).pool = without pool all ++ [t] ∧
      (acceptSingle env pool tape t).result.replaced = all ∧
      withinClusterLimits env.cfg (without pool all ++ [t]) = true ∧
      (directConflicts pool t = [] → all = []) ∧
      (directConflicts pool t ≠ [] →
        (replacementChecks env pool tape t (directConflicts pool t)).1 = .ok all ∧
        entriesAndTxidsDisjoint (ancestors pool (ids (pool.filter (fun p => t.spendsFrom p.id))))
          (directConflicts pool t) = true) := by
  unfold acceptSingle at h ⊢
  split at h
  · simp [AcceptResult.fail] at h
  · next pre hpre =>
    obtain ⟨hc, hp⟩ := preChecks_ok_conflicts env pool pool false t pre hpre
    obtain ⟨all, hrb, hpool, hrep, hlim, hdisj⟩ := acceptAfterPreChecks_valid_spec env pool tape t pre h
    refine ⟨all, hpool, hrep, hlim, ?_, ?_⟩
    · intro hnil
      have he : pre.conflicts.isEmpty = true := by simp [hc, hnil]
      simp [rbfStage, he] at hrb
      exact hrb
    · intro hne
      have he : pre.conflicts.isEmpty = false := by
        rw [hc]; cases hd : directConflicts pool t <;> simp_all
      simp only [rbfStage, he, Bool.false_eq_true, ite_false] at hrb
      rw [← hc, ← hp]
      exact ⟨hrb, hdisj he⟩

theorem acceptSingle_rbf_improves (env : Env) (pool : List Tx) (tape : Tape) (t : Tx)
    (h : (acceptSingle env pool tape t).result.rtype = .valid) (hne : directConflicts pool t ≠ []) :
    ∃ o n, tape.head? = some (o, n) ∧ improvesFeerateDiagram o n = true := by
  obtain ⟨all, _, _, _, _, hrbf⟩ := acceptSingle_valid_spec env pool tape t h
  obtain ⟨_, _, _, _, o, n, ho, hi, _⟩ :=
    replacementChecks_work_bounds env pool tape t _ all (hrbf hne).1
  exact ⟨o, n, ho, hi⟩

inductive AcceptedRbfTrace : List FeeFrac → List FeeFrac → Prop where
  | single (env : Env) (pool : List Tx) (rest : Tape) (t : Tx) {o n : List FeeFrac} :
      AllPos o → AllPos n →
      (acceptSingle env pool ((o, n) :: rest) t).result.rtype = .valid →
      directConflicts pool t ≠ [] → AcceptedRbfTrace o n
  | step (env : Env) (pool : List Tx) (rest : Tape) (t : Tx) {o n final : List FeeFrac} :
      AllPos o → AllPos n →
      (acceptSingle env pool ((o, n) :: rest) t).result.rtype = .valid →
      directConflicts pool t ≠ [] → AcceptedRbfTrace n final → AcceptedRbfTrace o final

theorem acceptedRbfTrace_to_chain {d0 dk : List FeeFrac} (h : AcceptedRbfTrace d0 dk) :
    RbfChain d0 dk := by
  induction h with
  | single env pool rest t ho hn hv hne =>
    obtain ⟨o', n', hh, hi⟩ := acceptSingle_rbf_improves env pool _ t hv hne
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact RbfChain.single ho hn hi
  | step env pool rest t ho hn hv hne _ ih =>
    obtain ⟨o', n', hh, hi⟩ := acceptSingle_rbf_improves env pool _ t hv hne
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    exact RbfChain.step ho hn hi ih

theorem acceptedRbf_no_cycle (d : List FeeFrac) : ¬ AcceptedRbfTrace d d := by
  intro h
  exact rbf_no_cycle d (acceptedRbfTrace_to_chain h)

theorem packageRbfChecks_work_bounds (env : Env) (pool : List Tx) (tape : Tape) (txns : List Tx)
    (pres : List PreOk) (all : List Nat)
    (h : (packageRbfChecks env pool tape txns pres).1 = .ok all) :
    txns.length = 2 ∧ isChildWithParents txns = true ∧
    (∀ p ∈ pres, p.parents.isEmpty = true) ∧
    countDistinctClusters pool (pres.flatMap (·.conflicts)).eraseDups ≤ MAX_REPLACEMENT_CANDIDATES ∧
    all = descendants pool (pres.flatMap (·.conflicts)).eraseDups ∧
    paysForRBF (sumFee (pool.filter (fun p => all.contains p.id))) (sumFee txns) (sumVsize txns)
      env.cfg.incrementalRelayFee = true ∧
    feeRateCompare (mkFeeRate (sumFee txns) (sumVsize txns))
      (mkFeeRate (txns.headD ⟨0, [], 0, 0, 0, 0⟩).fee (txns.headD ⟨0, [], 0, 0, 0, 0⟩).vsize) = .gt ∧
    withinClusterLimits env.cfg (without pool all ++ txns) = true ∧
    ∃ o n, tape.head? = some (o, n) ∧ improvesFeerateDiagram o n = true := by
  unfold packageRbfChecks at h
  dsimp only at h
  split at h
  · simp at h
  · next hshape =>
    split at h
    · simp at h
    · next hpar =>
      split at h
      · simp at h
      · next hcount =>
        split at h
        · simp at h
        · next hpays =>
          split at h
          · simp at h
          · next hrate =>
            split at h
            · simp at h
            · next hlim =>
              split at h
              · simp at h
              · next himp =>
                simp only [Except.ok.injEq] at h
                subst h
                have hd : (diagramCheck tape).1 = true := by simpa using himp
                obtain ⟨o, n, rest, htape, hon, _⟩ := diagramCheck_true hd
                have hs : txns.length = 2 ∧ isChildWithParents txns = true := by
                  cases h1 : txns.length == 2 <;> cases h2 : isChildWithParents txns <;> simp_all
                refine ⟨hs.1, hs.2, ?_, by omega, rfl, (paysForRBFError_none_iff _ _ _ _).mp hpays, ?_,
                  by simpa using hlim, o, n, by simp [htape], hon⟩
                · intro p hp
                  cases hx : p.parents.isEmpty
                  · exfalso; apply hpar; simp only [List.any_eq_true]; exact ⟨p, hp, by simp [hx]⟩
                  · rfl
                · revert hrate
                  cases feeRateCompare (mkFeeRate (sumFee txns) (sumVsize txns))
                    (mkFeeRate (txns.headD ⟨0, [], 0, 0, 0, 0⟩).fee (txns.headD ⟨0, [], 0, 0, 0, 0⟩).vsize) <;>
                    simp

theorem acceptPackage_wellformed (env : Env) (pool : List Tx) (tape : Tape) (pkg : List Tx)
    (h : (acceptPackage env pool tape pkg).state.result = .unset) :
    isWellFormedPackage pkg = none := by
  unfold acceptPackage at h
  split at h
  · next st hst =>
    unfold isWellFormedPackage at hst
    split at hst
    · simp only [Option.some.injEq] at hst; subst hst; simp [PkgState.invalid] at h
    · split at hst
      · simp only [Option.some.injEq] at hst; subst hst; simp [PkgState.invalid] at h
      · split at hst
        · simp only [Option.some.injEq] at hst; subst hst; simp [PkgState.invalid] at h
        · split at hst
          · simp only [Option.some.injEq] at hst; subst hst; simp [PkgState.invalid] at h
          · split at hst
            · simp only [Option.some.injEq] at hst; subst hst; simp [PkgState.invalid] at h
            · simp at hst
  · next hnone => exact hnone

private theorem list_flatten_length_le {α : Type} (xs : List (List α)) (k : Nat)
    (h : ∀ c ∈ xs, c.length ≤ k) :
    xs.flatten.length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hc : c.length ≤ k := h c (List.mem_cons_self ..)
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    omega

theorem replacementChecks_staging_bound (env : Env) (pool : List Tx) (tape : Tape) (t : Tx)
    (conflicts all : List Nat) (stagedClusters : List (List Tx))
    (h : (replacementChecks env pool tape t conflicts).1 = .ok all)
    (hclusters : stagedClusters.length ≤ countDistinctClusters pool conflicts)
    (hsize : ∀ c ∈ stagedClusters, c.length ≤ MAX_CLUSTER_COUNT) :
    stagedClusters.flatten.length ≤ MAX_REPLACEMENT_CANDIDATES * MAX_CLUSTER_COUNT := by
  have hwork := (replacementChecks_work_bounds env pool tape t conflicts all h).1
  have hflat := list_flatten_length_le stagedClusters MAX_CLUSTER_COUNT hsize
  have hmul := Nat.mul_le_mul_right MAX_CLUSTER_COUNT (Nat.le_trans hclusters hwork)
  exact Nat.le_trans hflat hmul

theorem wellFormedPackage_staging_bound (pkg : List Tx) (stagedClusters : List (List Tx))
    (hwf : isWellFormedPackage pkg = none)
    (hclusters : stagedClusters.length ≤ pkg.length)
    (hsize : ∀ c ∈ stagedClusters, c.length ≤ MAX_CLUSTER_COUNT) :
    stagedClusters.flatten.length ≤ MAX_PACKAGE_COUNT * MAX_CLUSTER_COUNT := by
  have hlen : pkg.length ≤ MAX_PACKAGE_COUNT := by
    unfold isWellFormedPackage at hwf
    split at hwf
    · simp at hwf
    · omega
  have hflat := list_flatten_length_le stagedClusters MAX_CLUSTER_COUNT hsize
  have hmul := Nat.mul_le_mul_right MAX_CLUSTER_COUNT (Nat.le_trans hclusters hlen)
  exact Nat.le_trans hflat hmul

theorem replacementChecks_compare_steps_bound (env : Env) (pool : List Tx) (tape : Tape) (t : Tx)
    (conflicts all : List Nat)
    (h : (replacementChecks env pool tape t conflicts).1 = .ok all)
    (hdiag : ∀ o n, tape.head? = some (o, n) →
      o.length ≤ MAX_REPLACEMENT_CANDIDATES * MAX_CLUSTER_COUNT ∧ n.length ≤ MAX_CLUSTER_COUNT) :
    ∃ p : List FeeFrac × List FeeFrac, tape.head? = some p ∧
      compareChunksSteps p.2 p.1 ≤ MAX_REPLACEMENT_CANDIDATES * MAX_CLUSTER_COUNT + MAX_CLUSTER_COUNT := by
  obtain ⟨o, n, hhead, _, hsteps⟩ := (replacementChecks_work_bounds env pool tape t conflicts all h).2.2.2.2
  have ⟨ho, hn⟩ := hdiag o n hhead
  exact ⟨(o, n), hhead, by dsimp only; omega⟩

theorem packageRbfChecks_ok_witness :
    ∃ x : Env × List Tx × Tape × List Tx × List PreOk × List Nat,
      (packageRbfChecks x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).1 = .ok x.2.2.2.2.2 := by
  let cfg : Config := ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, 2, 10⟩
  let env : Env := ⟨cfg, []⟩
  let parent : Tx := ⟨1, [], 1, 1, 1, 1⟩
  let child : Tx := ⟨2, [⟨1, 0⟩], 1, 5, 1, 1⟩
  let txns : List Tx := [parent, child]
  let tape : Tape := [([], [⟨1, 1⟩])]
  let pres : List PreOk := [⟨[], []⟩, ⟨[], []⟩]
  have himp : improvesFeerateDiagram [] [⟨1, 1⟩] = true := by
    unfold improvesFeerateDiagram compareChunks
    rw [compareChunksLoop]
    split
    · rename_i hbot
      have hf : ((false || (feeRateCompare (FeeFrac.sub (FeeFrac.add FeeFrac.empty ⟨1, 1⟩) FeeFrac.empty) ⟨0, 1⟩ == .gt)) &&
          (false || (feeRateCompare (FeeFrac.sub (FeeFrac.add FeeFrac.empty ⟨1, 1⟩) FeeFrac.empty) ⟨0, 1⟩ == .lt))) = false := by
        decide
      rw [hf] at hbot
      cases hbot
    · rw [compareChunksLoop]
      decide
  refine ⟨(env, [], tape, txns, pres, []), ?_⟩
  unfold packageRbfChecks diagramCheck
  dsimp only
  have h1 : (txns.length != 2 || !isChildWithParents txns) = false := by decide
  have h2 : pres.any (fun p => !p.parents.isEmpty) = false := by decide
  have h3 : ¬ (countDistinctClusters [] (pres.flatMap (·.conflicts)).eraseDups >
      MAX_REPLACEMENT_CANDIDATES) := by decide
  have h4 : paysForRBFError
      (sumFee (([] : List Tx).filter (fun p => (descendants [] (pres.flatMap (·.conflicts)).eraseDups).contains p.id)))
      (sumFee txns) (sumVsize txns) env.cfg.incrementalRelayFee = none := by decide
  have h5 : (feeRateCompare (mkFeeRate (sumFee txns) (sumVsize txns))
      (mkFeeRate (txns.headD ⟨0, [], 0, 0, 0, 0⟩).fee
        (txns.headD ⟨0, [], 0, 0, 0, 0⟩).vsize) != .gt) = false := by decide
  have h6 : (!withinClusterLimits env.cfg
      (without [] (descendants [] (pres.flatMap (·.conflicts)).eraseDups) ++ txns)) = false := by
    decide
  simp only [h1, h2, h3, h4, h5, h6, tape, himp, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  rfl

theorem replacementChecks_staging_bound_spec
    (x : Env × List Tx × Tape × Tx × List Nat × List Nat × List (List Tx))
    (h : (replacementChecks x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).1 = .ok x.2.2.2.2.2.1 ∧
      x.2.2.2.2.2.2.length ≤ countDistinctClusters x.2.1 x.2.2.2.2.1 ∧
      ∀ c ∈ x.2.2.2.2.2.2, c.length ≤ MAX_CLUSTER_COUNT) :
    x.2.2.2.2.2.2.flatten.length ≤ MAX_REPLACEMENT_CANDIDATES * MAX_CLUSTER_COUNT :=
  replacementChecks_staging_bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2 h.1 h.2.1 h.2.2

theorem wellFormedPackage_staging_bound_spec (pkg : List Tx) (stagedClusters : List (List Tx))
    (h : isWellFormedPackage pkg = none ∧
      stagedClusters.length ≤ pkg.length ∧
      ∀ c ∈ stagedClusters, c.length ≤ MAX_CLUSTER_COUNT) :
    stagedClusters.flatten.length ≤ MAX_PACKAGE_COUNT * MAX_CLUSTER_COUNT :=
  wellFormedPackage_staging_bound pkg stagedClusters h.1 h.2.1 h.2.2

theorem replacementChecks_compare_steps_bound_spec
    (x : Env × List Tx × Tape × Tx × List Nat × List Nat)
    (h : (replacementChecks x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).1 = .ok x.2.2.2.2.2 ∧
      ∀ o n, x.2.2.1.head? = some (o, n) →
        o.length ≤ MAX_REPLACEMENT_CANDIDATES * MAX_CLUSTER_COUNT ∧ n.length ≤ MAX_CLUSTER_COUNT) :
    ∃ p : List FeeFrac × List FeeFrac, x.2.2.1.head? = some p ∧
      compareChunksSteps p.2 p.1 ≤ MAX_REPLACEMENT_CANDIDATES * MAX_CLUSTER_COUNT + MAX_CLUSTER_COUNT :=
  replacementChecks_compare_steps_bound x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
    h.1 h.2

theorem packageRbfChecks_txns_length
    (x : Env × List Tx × Tape × List Tx × List PreOk × List Nat)
    (h : (packageRbfChecks x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1).1 = .ok x.2.2.2.2.2) :
    x.2.2.2.1.length = 2 :=
  (packageRbfChecks_work_bounds x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 h).1

end Mempool
