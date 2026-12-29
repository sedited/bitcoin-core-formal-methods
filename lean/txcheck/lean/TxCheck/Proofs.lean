import TxCheck.Core
import TxCheck.Verify

open TxCheck TxVerify

namespace Proofs

theorem moneyRange_iff (v : Int) : moneyRange v = true ↔ (0 ≤ v ∧ v ≤ MAX_MONEY) := by
  unfold moneyRange
  simp

theorem checkVoutLoop_sound (vout : List TxOut) (acc : Int) (hacc : 0 ≤ acc ∧ acc ≤ MAX_MONEY)
    (hok : checkVoutLoop vout acc = .ok) :
    (∀ o ∈ vout, 0 ≤ o.value ∧ o.value ≤ MAX_MONEY) ∧
    (0 ≤ acc + sumVout vout ∧ acc + sumVout vout ≤ MAX_MONEY) := by
  induction vout generalizing acc with
  | nil =>
    simp [sumVout, hacc]
  | cons o rest ih =>
    unfold checkVoutLoop at hok
    split at hok
    · contradiction
    · split at hok
      · contradiction
      · simp only at hok
        split at hok
        · contradiction
        · rename_i hneg hlarge hmr
          have hacc' : moneyRange (acc + o.value) = true := by
            cases hm : moneyRange (acc + o.value) <;> simp_all
          have hmr' := (moneyRange_iff (acc + o.value)).mp hacc'
          have hih := ih (acc + o.value) hmr' hok
          refine ⟨?_, ?_⟩
          · intro x hx
            cases hx with
            | head => omega
            | tail _ hmem => exact hih.1 x hmem
          · simp only [sumVout]
            have heq : acc + (o.value + sumVout rest) = (acc + o.value) + sumVout rest := by omega
            rw [heq]
            exact hih.2

theorem checkNoDupPrevoutsAux_sound (vin : List TxIn) (seen : List OutPoint)
    (hok : checkNoDupPrevoutsAux vin seen = true) :
    (vin.map (fun i => i.prevout)).Pairwise (· ≠ ·) ∧
    (∀ inp ∈ vin, inp.prevout ∉ seen) := by
  induction vin generalizing seen with
  | nil =>
    simp
  | cons inp rest ih =>
    unfold checkNoDupPrevoutsAux at hok
    split at hok
    · contradiction
    · rename_i hnotc
      have hih := ih (inp.prevout :: seen) hok
      have hnotin : inp.prevout ∉ seen := by
        intro hmem
        have hc : seen.contains inp.prevout = true := List.contains_iff_mem.mpr hmem
        exact hnotc hc
      refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, hih.1⟩
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨inp2, hmem2, rfl⟩
        have hnot2 := hih.2 inp2 hmem2
        intro heq
        apply hnot2
        rw [heq]
        exact List.mem_cons_self
      · intro x hx
        cases hx with
        | head => exact hnotin
        | tail _ hmem =>
          have hnot2 := hih.2 x hmem
          intro hms
          exact hnot2 (List.mem_cons_of_mem _ hms)

theorem checkNonNullPrevouts_sound (vin : List TxIn)
    (hok : checkNonNullPrevouts vin = true) :
    ∀ inp ∈ vin, inp.prevout.isNull = false := by
  induction vin with
  | nil =>
    intro inp hmem
    cases hmem
  | cons inp rest ih =>
    unfold checkNonNullPrevouts at hok
    split at hok
    · contradiction
    · rename_i hnn
      have hfalse : inp.prevout.isNull = false := by
        cases hb : inp.prevout.isNull
        · rfl
        · exact absurd hb hnn
      intro x hx
      cases hx with
      | head => exact hfalse
      | tail _ hmem => exact ih hok x hmem

theorem checkTransaction_sound (tx : Transaction) (hok : checkTransaction tx = .ok) :
    tx.vin ≠ [] ∧
    tx.vout ≠ [] ∧
    baseSerializeSize tx * WITNESS_SCALE_FACTOR ≤ MAX_BLOCK_WEIGHT ∧
    (∀ o ∈ tx.vout, 0 ≤ o.value ∧ o.value ≤ MAX_MONEY) ∧
    (0 ≤ sumVout tx.vout ∧ sumVout tx.vout ≤ MAX_MONEY) ∧
    (tx.vin.map (fun i => i.prevout)).Pairwise (· ≠ ·) ∧
    (tx.isCoinBase = true →
      ∃ inp, tx.vin = [inp] ∧ inp.prevout.isNull = true ∧ 2 ≤ inp.scriptSig.size ∧ inp.scriptSig.size ≤ 100) ∧
    (tx.isCoinBase = false → ∀ inp ∈ tx.vin, inp.prevout.isNull = false) := by
  unfold checkTransaction at hok
  split at hok
  · contradiction
  · rename_i hvin_ne
    split at hok
    · contradiction
    · rename_i hvout_ne
      split at hok
      · contradiction
      · rename_i hsize
        cases hv : checkVoutLoop tx.vout 0 with
        | err e => rw [hv] at hok; contradiction
        | ok =>
          rw [hv] at hok
          dsimp only at hok
          split at hok
          · contradiction
          · rename_i hdup
            have hdup_true : checkNoDupPrevouts tx.vin = true := by
              cases hd : checkNoDupPrevouts tx.vin
              · simp [hd] at hdup
              · rfl
            have hvin_nonempty : tx.vin ≠ [] := by
              intro hemp
              simp [hemp] at hvin_ne
            have hvout_nonempty : tx.vout ≠ [] := by
              intro hemp
              simp [hemp] at hvout_ne
            have hzero : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ MAX_MONEY := by
              unfold MAX_MONEY COIN; omega
            have hvout_ok := checkVoutLoop_sound tx.vout 0 hzero hv
            have hvout_sum : 0 ≤ sumVout tx.vout ∧ sumVout tx.vout ≤ MAX_MONEY := by
              have h := hvout_ok.2
              omega
            have hnodup := (checkNoDupPrevoutsAux_sound tx.vin [] hdup_true).1
            refine ⟨hvin_nonempty, hvout_nonempty, Nat.le_of_not_lt hsize, hvout_ok.1, hvout_sum, hnodup, ?_, ?_⟩
            · intro hcb
              simp only [hcb, ↓reduceIte] at hok
              cases hvin_eq : tx.vin with
              | nil => exact absurd hvin_eq hvin_nonempty
              | cons inp rest =>
                cases rest with
                | nil =>
                  rw [hvin_eq] at hok
                  dsimp only at hok
                  split at hok
                  · contradiction
                  · rename_i hlen
                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hlen
                    have hnull : inp.prevout.isNull = true := by
                      unfold Transaction.isCoinBase at hcb
                      rw [hvin_eq] at hcb
                      exact hcb
                    exact ⟨inp, rfl, hnull, by omega, by omega⟩
                | cons _ _ =>
                  rw [hvin_eq] at hok
                  contradiction
            · intro hncb
              simp only [hncb, Bool.false_eq_true, ↓reduceIte] at hok
              split at hok
              · contradiction
              · rename_i hnn
                have hnn_true : checkNonNullPrevouts tx.vin = true := by
                  cases hb : checkNonNullPrevouts tx.vin
                  · simp [hb] at hnn
                  · rfl
                exact checkNonNullPrevouts_sound tx.vin hnn_true

theorem isFinalTx_lockTime_zero (tx : Transaction) (h mtp : Int)
    (hz : tx.lockTime = 0) : isFinalTx tx h mtp = true := by
  unfold isFinalTx
  simp [hz]

theorem isFinalTx_all_sequence_final (tx : Transaction) (h mtp : Int)
    (hseq : ∀ inp ∈ tx.vin, inp.sequence = SEQUENCE_FINAL) :
    isFinalTx tx h mtp = true := by
  unfold isFinalTx
  simp only
  split
  · rfl
  · split
    · split
      · rfl
      · rw [List.all_eq_true]
        intro inp hmem
        simp [hseq inp hmem]
    · split
      · rfl
      · rw [List.all_eq_true]
        intro inp hmem
        simp [hseq inp hmem]

theorem isFinalTx_monotone (tx : Transaction) (h h' mtp mtp' : Int)
    (hh : h ≤ h') (hmtp : mtp ≤ mtp')
    (hok : isFinalTx tx h mtp = true) :
    isFinalTx tx h' mtp' = true := by
  unfold isFinalTx at hok ⊢
  simp only at hok ⊢
  by_cases hz : (tx.lockTime == 0) = true
  · simp [hz]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hth : (tx.lockTime.toNat : Int) < LOCKTIME_THRESHOLD
    · simp only [hth, ↓reduceIte] at hok ⊢
      by_cases hlt : (tx.lockTime.toNat : Int) < h
      · have hlt' : (tx.lockTime.toNat : Int) < h' := by omega
        simp [hlt']
      · simp only [hlt, ↓reduceIte] at hok
        by_cases hlt' : (tx.lockTime.toNat : Int) < h'
        · simp [hlt']
        · simp [hlt', hok]
    · simp only [hth, ↓reduceIte] at hok ⊢
      by_cases hlt : (tx.lockTime.toNat : Int) < mtp
      · have hlt' : (tx.lockTime.toNat : Int) < mtp' := by omega
        simp [hlt']
      · simp only [hlt, ↓reduceIte] at hok
        by_cases hlt' : (tx.lockTime.toNat : Int) < mtp'
        · simp [hlt']
        · simp [hlt', hok]

theorem evaluateSequenceLocks_monotone (h h' mtp mtp' : Int) (locks : SeqLocks)
    (hh : h ≤ h') (hmtp : mtp ≤ mtp')
    (hok : evaluateSequenceLocks h mtp locks = true) :
    evaluateSequenceLocks h' mtp' locks = true := by
  unfold evaluateSequenceLocks at hok ⊢
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not] at hok ⊢
  omega

theorem sequenceLocks_monotone (tx : Transaction) (flags : UInt32) (prevHeights : List Int)
    (h h' mtp mtp' : Int) (getMtp : Int → Int)
    (hh : h ≤ h') (hmtp : mtp ≤ mtp')
    (hok : sequenceLocks tx flags prevHeights h mtp getMtp = true) :
    sequenceLocks tx flags prevHeights h' mtp' getMtp = true := by
  unfold sequenceLocks at hok ⊢
  exact evaluateSequenceLocks_monotone h h' mtp mtp' _ hh hmtp hok

theorem calculateSequenceLocks_not_enforced (tx : Transaction) (flags : UInt32)
    (prevHeights : List Int) (getMtp : Int → Int)
    (h : tx.version.toNat < 2 ∨ (flags &&& LOCKTIME_VERIFY_SEQUENCE) = 0) :
    calculateSequenceLocks tx flags prevHeights getMtp = ⟨-1, -1⟩ := by
  unfold calculateSequenceLocks
  cases h with
  | inl hv =>
    have hge : decide (tx.version.toNat ≥ 2) = false := decide_eq_false (by omega)
    simp [hge]
  | inr hf =>
    simp [hf]

theorem evaluateSequenceLocks_unconstrained (h mtp : Int) (hh : 0 ≤ h) (hmtp : 0 ≤ mtp) :
    evaluateSequenceLocks h mtp ⟨-1, -1⟩ = true := by
  unfold evaluateSequenceLocks
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
  omega

theorem getSigOpCount_accurate_le_inaccurate (script : ByteArray) :
    getSigOpCount script true ≤ getSigOpCount script false :=
  SigOps.accurate_le_inaccurate script.toList

theorem sumWitnessVin_eq (vin : List TxIn) (coins : OutPoint → Option Coin) (flags : UInt64) :
    sumWitnessVin vin coins flags =
      if hasWitnessFlag flags then sumWitnessVinRaw vin coins else 0 := by
  induction vin with
  | nil =>
    simp [sumWitnessVin, sumWitnessVinRaw]
  | cons inp rest ih =>
    unfold sumWitnessVin sumWitnessVinRaw countWitnessSigOps SigOps.countWitnessSigOpsIf
      countWitnessSigOpsRaw
    rw [ih]
    cases hw : hasWitnessFlag flags
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      cases coins inp.prevout with
      | none => simp
      | some c =>
        cases c.isSpent <;> simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]

theorem getTransactionSigOpCost_coinbase (tx : Transaction) (coins : OutPoint → Option Coin)
    (flags : UInt64) (hcb : tx.isCoinBase = true) :
    getTransactionSigOpCost tx coins flags = WITNESS_SCALE_FACTOR * getLegacySigOpCount tx := by
  unfold getTransactionSigOpCost SigOps.txSigOpCost
  simp [hcb, Nat.mul_comm, WITNESS_SCALE_FACTOR, SigOps.WITNESS_SCALE_FACTOR]

theorem getTransactionSigOpCost_decomp (tx : Transaction) (coins : OutPoint → Option Coin)
    (flags : UInt64) :
    getTransactionSigOpCost tx coins flags =
      WITNESS_SCALE_FACTOR * getLegacySigOpCount tx
      + (if !tx.isCoinBase && hasP2SHFlag flags then WITNESS_SCALE_FACTOR * getP2SHSigOpCount tx coins else 0)
      + (if !tx.isCoinBase && hasWitnessFlag flags then sumWitnessVinRaw tx.vin coins else 0) := by
  unfold getTransactionSigOpCost SigOps.txSigOpCost
  change (if tx.isCoinBase = true then getLegacySigOpCount tx * WITNESS_SCALE_FACTOR
    else getLegacySigOpCount tx * WITNESS_SCALE_FACTOR +
      (if hasP2SHFlag flags = true then getP2SHSigOpCount tx coins * WITNESS_SCALE_FACTOR else 0) +
      sumWitnessVin tx.vin coins flags) = _
  cases hcb : tx.isCoinBase
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, sumWitnessVin_eq]
    rw [Nat.mul_comm (getLegacySigOpCount tx) WITNESS_SCALE_FACTOR]
    cases hp : hasP2SHFlag flags
    · simp
    · simp [Nat.mul_comm]
  · simp [Nat.mul_comm]

theorem getTransactionSigOpCost_mono_flags (tx : Transaction) (coins : OutPoint → Option Coin)
    (f1 f2 : UInt64)
    (hp : hasP2SHFlag f1 = true → hasP2SHFlag f2 = true)
    (hw : hasWitnessFlag f1 = true → hasWitnessFlag f2 = true) :
    getTransactionSigOpCost tx coins f1 ≤ getTransactionSigOpCost tx coins f2 := by
  rw [getTransactionSigOpCost_decomp tx coins f1, getTransactionSigOpCost_decomp tx coins f2]
  have h1 :
      (if (!tx.isCoinBase && hasP2SHFlag f1) = true then WITNESS_SCALE_FACTOR * getP2SHSigOpCount tx coins else 0)
      ≤ (if (!tx.isCoinBase && hasP2SHFlag f2) = true then WITNESS_SCALE_FACTOR * getP2SHSigOpCount tx coins else 0) := by
    cases hcb : tx.isCoinBase
    · cases hp1 : hasP2SHFlag f1
      · simp
      · have hp2 := hp hp1
        simp [hp2]
    · simp
  have h2 :
      (if (!tx.isCoinBase && hasWitnessFlag f1) = true then sumWitnessVinRaw tx.vin coins else 0)
      ≤ (if (!tx.isCoinBase && hasWitnessFlag f2) = true then sumWitnessVinRaw tx.vin coins else 0) := by
    cases hcb : tx.isCoinBase
    · cases hw1 : hasWitnessFlag f1
      · simp
      · have hw2 := hw hw1
        simp [hw2]
    · simp
  omega

theorem getTransactionSigOpCost_witness_discount (tx : Transaction) (coins : OutPoint → Option Coin)
    (flags : UInt64) :
    getTransactionSigOpCost tx coins flags ≤
      WITNESS_SCALE_FACTOR * (getLegacySigOpCount tx + getP2SHSigOpCount tx coins + sumWitnessVinRaw tx.vin coins) := by
  rw [getTransactionSigOpCost_decomp]
  unfold WITNESS_SCALE_FACTOR
  split <;> split <;> omega

theorem getValueOutAux_sound (vout : List TxOut) (acc res : Int)
    (hacc : 0 ≤ acc ∧ acc ≤ MAX_MONEY)
    (hok : getValueOutAux vout acc = some res) :
    res = acc + sumVout vout ∧
    (∀ o ∈ vout, 0 ≤ o.value ∧ o.value ≤ MAX_MONEY) ∧
    (0 ≤ res ∧ res ≤ MAX_MONEY) := by
  induction vout generalizing acc with
  | nil =>
    unfold getValueOutAux at hok
    injection hok with heq
    subst heq
    refine ⟨by simp [sumVout], ?_, hacc⟩
    intro o hm
    cases hm
  | cons o rest ih =>
    unfold getValueOutAux at hok
    split at hok
    · contradiction
    · rename_i hcond
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hcond
      have ho_mr : moneyRange o.value = true := by
        cases hm : moneyRange o.value
        · exact absurd hm hcond.1
        · rfl
      have hacc'_mr : moneyRange (acc + o.value) = true := by
        cases hm : moneyRange (acc + o.value)
        · exact absurd hm hcond.2
        · rfl
      have ho_b := (moneyRange_iff o.value).mp ho_mr
      have hacc'_b := (moneyRange_iff (acc + o.value)).mp hacc'_mr
      have hih := ih (acc + o.value) hacc'_b hok
      refine ⟨?_, ?_, hih.2.2⟩
      · simp only [sumVout]
        omega
      · intro x hx
        cases hx with
        | head => exact ho_b
        | tail _ hm => exact hih.2.1 x hm

theorem checkTxInputsLoop_sound (vin : List TxIn) (coins : OutPoint → Option Coin)
    (spendHeight acc valIn : Int) (hacc : 0 ≤ acc ∧ acc ≤ MAX_MONEY)
    (hok : checkTxInputsLoop vin coins spendHeight acc = .inr valIn) :
    valIn = acc + sumVinCoins vin coins ∧
    (0 ≤ valIn ∧ valIn ≤ MAX_MONEY) ∧
    (∀ inp ∈ vin, ∃ c, coins inp.prevout = some c ∧ c.isSpent = false ∧
      0 ≤ c.out.value ∧ c.out.value ≤ MAX_MONEY ∧
      (c.isCoinBase = true → spendHeight - c.height ≥ COINBASE_MATURITY)) := by
  induction vin generalizing acc with
  | nil =>
    unfold checkTxInputsLoop at hok
    injection hok with heq
    subst heq
    refine ⟨by simp [sumVinCoins], hacc, by intro inp hm; cases hm⟩
  | cons inp rest ih =>
    unfold checkTxInputsLoop at hok
    cases hc : coins inp.prevout with
    | none => rw [hc] at hok; contradiction
    | some c =>
      rw [hc] at hok
      dsimp only at hok
      split at hok
      · contradiction
      · rename_i hnotspent
        have hsp_false : c.isSpent = false := by
          cases hs : c.isSpent
          · rfl
          · exact absurd hs hnotspent
        split at hok
        · contradiction
        · rename_i hmat
          split at hok
          · contradiction
          · rename_i hmr
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hmr
            have hc_mr : moneyRange c.out.value = true := by
              cases hm : moneyRange c.out.value
              · exact absurd hm hmr.1
              · rfl
            have hacc'_mr : moneyRange (acc + c.out.value) = true := by
              cases hm : moneyRange (acc + c.out.value)
              · exact absurd hm hmr.2
              · rfl
            have hc_b := (moneyRange_iff c.out.value).mp hc_mr
            have hacc'_b := (moneyRange_iff (acc + c.out.value)).mp hacc'_mr
            have hih := ih (acc + c.out.value) hacc'_b hok
            refine ⟨?_, hih.2.1, ?_⟩
            · unfold sumVinCoins
              simp only [hc]
              omega
            · intro x hx
              cases hx with
              | head =>
                refine ⟨c, hc, hsp_false, hc_b.1, hc_b.2, ?_⟩
                intro hcb
                simp only [hcb, Bool.true_and, decide_eq_true_eq] at hmat
                omega
              | tail _ hm => exact hih.2.2 x hm

theorem checkTxInputs_sound (tx : Transaction) (coins : OutPoint → Option Coin)
    (spendHeight fee : Int)
    (hok : checkTxInputs tx coins spendHeight = .ok fee) :
    (∀ inp ∈ tx.vin, ∃ c, coins inp.prevout = some c ∧ c.isSpent = false ∧
      0 ≤ c.out.value ∧ c.out.value ≤ MAX_MONEY ∧
      (c.isCoinBase = true → spendHeight - c.height ≥ COINBASE_MATURITY)) ∧
    0 ≤ sumVout tx.vout ∧
    sumVout tx.vout ≤ sumVinCoins tx.vin coins ∧
    sumVinCoins tx.vin coins ≤ MAX_MONEY ∧
    fee = sumVinCoins tx.vin coins - sumVout tx.vout ∧
    0 ≤ fee ∧ fee ≤ MAX_MONEY := by
  unfold checkTxInputs at hok
  split at hok
  · contradiction
  · cases hl : checkTxInputsLoop tx.vin coins spendHeight 0 with
    | inl e => rw [hl] at hok; contradiction
    | inr valIn =>
      rw [hl] at hok
      dsimp only at hok
      cases hv : getValueOutOpt tx.vout with
      | none => rw [hv] at hok; contradiction
      | some valOut =>
        rw [hv] at hok
        dsimp only at hok
        split at hok
        · contradiction
        · rename_i hge
          split at hok
          · contradiction
          · injection hok with hfee
            have hzero : (0 : Int) ≤ 0 ∧ (0 : Int) ≤ MAX_MONEY := by
              unfold MAX_MONEY COIN; omega
            have hlin := checkTxInputsLoop_sound tx.vin coins spendHeight 0 valIn hzero hl
            have hvout := getValueOutAux_sound tx.vout 0 valOut hzero hv
            refine ⟨hlin.2.2, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem checkVoutLoopSteps_spec (vout : List TxOut) (acc : Int) :
    (checkVoutLoopSteps vout acc).1 = checkVoutLoop vout acc ∧
    (checkVoutLoopSteps vout acc).2 ≤ vout.length := by
  induction vout generalizing acc with
  | nil => simp [checkVoutLoopSteps, checkVoutLoop]
  | cons o rest ih =>
    unfold checkVoutLoopSteps checkVoutLoop
    split
    · simp
    · split
      · simp
      · simp only
        split
        · simp
        · have hih := ih (acc + o.value)
          simp only [List.length_cons]
          exact ⟨hih.1, Nat.succ_le_succ hih.2⟩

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

theorem checkNoDupPrevoutsStepsAux_spec (vin : List TxIn) (seen : List OutPoint) :
    (checkNoDupPrevoutsStepsAux vin seen).1 = checkNoDupPrevoutsAux vin seen ∧
    (checkNoDupPrevoutsStepsAux vin seen).2 ≤ vin.length * ceilLog2 (seen.length + vin.length + 1) := by
  induction vin generalizing seen with
  | nil => simp [checkNoDupPrevoutsStepsAux, checkNoDupPrevoutsAux]
  | cons inp rest ih =>
    unfold checkNoDupPrevoutsStepsAux checkNoDupPrevoutsAux setInsertCost
    dsimp only
    have hstep_le : ceilLog2 (seen.length + 2) ≤ ceilLog2 (seen.length + (inp :: rest).length + 1) :=
      ceilLog2_mono (by simp)
    split
    · refine ⟨rfl, ?_⟩
      have h1 : 1 * ceilLog2 (seen.length + (inp :: rest).length + 1) ≤
          (inp :: rest).length * ceilLog2 (seen.length + (inp :: rest).length + 1) :=
        Nat.mul_le_mul_right _ (by simp)
      rw [Nat.one_mul] at h1
      exact Nat.le_trans hstep_le h1
    · have hih := ih (inp.prevout :: seen)
      have hsum_eq : (inp.prevout :: seen).length + rest.length + 1 =
          seen.length + (inp :: rest).length + 1 := by
        simp; omega
      rw [hsum_eq] at hih
      refine ⟨hih.1, ?_⟩
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      have h2 := hih.2
      simp only [List.length_cons] at hstep_le h2 ⊢
      omega

theorem checkNoDupPrevoutsSteps_spec (vin : List TxIn) :
    (checkNoDupPrevoutsStepsAux vin []).1 = checkNoDupPrevouts vin ∧
    (checkNoDupPrevoutsStepsAux vin []).2 ≤ vin.length * ceilLog2 (vin.length + 1) := by
  simpa [checkNoDupPrevouts] using checkNoDupPrevoutsStepsAux_spec vin []

theorem checkNonNullPrevoutsSteps_spec (vin : List TxIn) :
    (checkNonNullPrevoutsSteps vin).1 = checkNonNullPrevouts vin ∧
    (checkNonNullPrevoutsSteps vin).2 ≤ vin.length := by
  induction vin with
  | nil => simp [checkNonNullPrevoutsSteps, checkNonNullPrevouts]
  | cons inp rest ih =>
    unfold checkNonNullPrevoutsSteps checkNonNullPrevouts
    split
    · simp
    · simp only [List.length_cons]
      exact ⟨ih.1, Nat.succ_le_succ ih.2⟩

theorem checkTransactionWithSteps_spec (tx : Transaction) :
    (checkTransactionWithSteps tx).1 = checkTransaction tx ∧
    (checkTransactionWithSteps tx).2 ≤
      2 * (tx.vin.length + tx.vout.length) + tx.vin.length * ceilLog2 (tx.vin.length + 1) + 4 := by
  unfold checkTransactionWithSteps checkTransaction
  simp only
  split
  · exact ⟨rfl, by omega⟩
  · split
    · exact ⟨rfl, by omega⟩
    · split
      · exact ⟨rfl, by omega⟩
      · have hv := checkVoutLoopSteps_spec tx.vout 0
        have hd := checkNoDupPrevoutsSteps_spec tx.vin
        have hnn := checkNonNullPrevoutsSteps_spec tx.vin
        cases hvs : checkVoutLoopSteps tx.vout 0 with
        | mk vr vs =>
          simp only [hvs] at hv ⊢
          rw [← hv.1]
          cases vr with
          | err e =>
            simp only
            exact ⟨trivial, by omega⟩
          | ok =>
            simp only
            cases hds : checkNoDupPrevoutsStepsAux tx.vin [] with
            | mk dupOk ds =>
              simp only [hds] at hd ⊢
              rw [← hd.1]
              cases dupOk with
              | false =>
                simp only [Bool.not_false, ↓reduceIte]
                exact ⟨trivial, by omega⟩
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases tx.isCoinBase with
                | true =>
                  simp only [↓reduceIte]
                  cases hvin_eq : tx.vin with
                  | nil =>
                    rw [hvin_eq] at hd
                    simp only
                    exact ⟨trivial, by omega⟩
                  | cons inp rest =>
                    cases rest with
                    | nil =>
                      simp only [hvin_eq] at hd ⊢
                      split <;> exact ⟨rfl, by omega⟩
                    | cons _ _ =>
                      rw [hvin_eq] at hd
                      simp only
                      exact ⟨trivial, by omega⟩
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hnns : checkNonNullPrevoutsSteps tx.vin with
                  | mk nnOk nns =>
                    simp only [hnns] at hnn ⊢
                    rw [← hnn.1]
                    cases nnOk with
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte]
                      exact ⟨trivial, by omega⟩
                    | true =>
                      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨trivial, by omega⟩

theorem haveInputsSteps_go_spec (coins : OutPoint → Option Coin) (vin : List TxIn) :
    (haveInputsSteps.go coins vin).1 = vin.all (fun inp => haveCoin coins inp.prevout) ∧
    (haveInputsSteps.go coins vin).2 ≤ vin.length := by
  induction vin with
  | nil => simp [haveInputsSteps.go]
  | cons inp rest ih =>
    unfold haveInputsSteps.go
    cases hc : haveCoin coins inp.prevout
    · simp only [hc, Bool.not_false, ↓reduceIte, List.all_cons, Bool.false_and, List.length_cons]
      exact ⟨trivial, by omega⟩
    · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_cons, Bool.true_and,
        List.length_cons]
      exact ⟨ih.1, Nat.succ_le_succ ih.2⟩

theorem haveInputsSteps_spec (coins : OutPoint → Option Coin) (tx : Transaction) :
    (haveInputsSteps coins tx).1 = haveInputs coins tx ∧
    (haveInputsSteps coins tx).2 ≤ tx.vin.length + 1 := by
  unfold haveInputsSteps haveInputs
  split
  · exact ⟨rfl, by omega⟩
  · have h := haveInputsSteps_go_spec coins tx.vin
    exact ⟨h.1, by omega⟩

theorem checkTxInputsLoopSteps_spec (vin : List TxIn) (coins : OutPoint → Option Coin)
    (spendHeight acc : Int) :
    (checkTxInputsLoopSteps vin coins spendHeight acc).1 = checkTxInputsLoop vin coins spendHeight acc ∧
    (checkTxInputsLoopSteps vin coins spendHeight acc).2 ≤ vin.length := by
  induction vin generalizing acc with
  | nil => simp [checkTxInputsLoopSteps, checkTxInputsLoop]
  | cons inp rest ih =>
    unfold checkTxInputsLoopSteps checkTxInputsLoop
    cases coins inp.prevout with
    | none => simp
    | some c =>
      dsimp only
      split
      · simp
      · split
        · simp
        · split
          · simp
          · have hih := ih (acc + c.out.value)
            simp only [List.length_cons]
            exact ⟨hih.1, Nat.succ_le_succ hih.2⟩

theorem getValueOutSteps_spec (vout : List TxOut) (acc : Int) :
    (getValueOutSteps vout acc).1 = getValueOutAux vout acc ∧
    (getValueOutSteps vout acc).2 ≤ vout.length := by
  induction vout generalizing acc with
  | nil => simp [getValueOutSteps, getValueOutAux]
  | cons o rest ih =>
    unfold getValueOutSteps getValueOutAux
    split
    · simp
    · have hih := ih (acc + o.value)
      simp only [List.length_cons]
      exact ⟨hih.1, Nat.succ_le_succ hih.2⟩

theorem checkTxInputsWithSteps_spec (tx : Transaction) (coins : OutPoint → Option Coin)
    (spendHeight : Int) :
    (checkTxInputsWithSteps tx coins spendHeight).1 = checkTxInputs tx coins spendHeight ∧
    (checkTxInputsWithSteps tx coins spendHeight).2 ≤ 2 * (tx.vin.length + tx.vout.length) + 3 := by
  unfold checkTxInputsWithSteps checkTxInputs
  have hh := haveInputsSteps_spec coins tx
  have hl := checkTxInputsLoopSteps_spec tx.vin coins spendHeight 0
  have hv := getValueOutSteps_spec tx.vout 0
  cases hhs : haveInputsSteps coins tx with
  | mk hasIn hs =>
    simp only [hhs] at hh ⊢
    rw [← hh.1]
    cases hasIn with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact ⟨trivial, by omega⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hls : checkTxInputsLoopSteps tx.vin coins spendHeight 0 with
      | mk lr ls =>
        simp only [hls] at hl ⊢
        rw [← hl.1]
        cases lr with
        | inl e =>
          simp only
          exact ⟨trivial, by omega⟩
        | inr valIn =>
          simp only
          cases hvs : getValueOutSteps tx.vout 0 with
          | mk vr vs =>
            simp only [hvs] at hv ⊢
            unfold getValueOutOpt
            rw [← hv.1]
            cases vr with
            | none =>
              simp only
              exact ⟨trivial, by omega⟩
            | some valOut =>
              simp only
              by_cases hlt : valIn < valOut
              · simp only [hlt, ↓reduceIte]
                exact ⟨trivial, by omega⟩
              · simp only [hlt, ↓reduceIte]
                cases hmf : moneyRange (valIn - valOut) with
                | false =>
                  simp only [Bool.not_false, ↓reduceIte]
                  exact ⟨trivial, by omega⟩
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨trivial, by omega⟩

theorem checkTransaction_max_base_size (tx : Transaction) (hok : checkTransaction tx = .ok) :
    baseSerializeSize tx ≤ MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR := by
  have h := (checkTransaction_sound tx hok).2.2.1
  unfold MAX_BLOCK_WEIGHT WITNESS_SCALE_FACTOR at h ⊢
  omega

theorem checkTransaction_max_base_size_witness :
    ∃ tx : Transaction, checkTransaction tx = .ok ∧
      baseSerializeSize tx = MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR := by
  let op : OutPoint := ⟨#[], 0⟩
  let inp : TxIn := ⟨op, ByteArray.mk (Array.replicate 999936 0), 0, []⟩
  let out : TxOut := ⟨0, ByteArray.empty⟩
  let tx : Transaction := ⟨1, [inp], [out], 0⟩
  have hsig : inp.scriptSig.size = 999936 := by
    show (Array.replicate 999936 (0 : UInt8)).size = 999936
    exact Array.size_replicate
  have hspk : out.scriptPubKey.size = 0 := rfl
  have hcs1 : Common.CompactSize.encodedLen 1 = 1 := by decide
  have hcs0 : Common.CompactSize.encodedLen 0 = 1 := by decide
  have hcsSig : Common.CompactSize.encodedLen 999936 = 5 := by decide
  have hbase : baseSerializeSize tx = MAX_BLOCK_WEIGHT / WITNESS_SCALE_FACTOR := by
    unfold baseSerializeSize sumVinSize sumVoutSize txInSerializeSize txOutSerializeSize
    simp only [tx, List.length_cons, List.length_nil, hsig, hspk, hcs1, hcs0, hcsSig]
    decide
  have hok : checkTransaction tx = .ok := by
    unfold checkTransaction
    have hvin : tx.vin.isEmpty = false := rfl
    have hvout : tx.vout.isEmpty = false := rfl
    have hover : ¬ (baseSerializeSize tx * WITNESS_SCALE_FACTOR > MAX_BLOCK_WEIGHT) := by
      rw [hbase]; decide
    have hvloop : checkVoutLoop tx.vout 0 = .ok := by
      show checkVoutLoop [⟨0, ByteArray.empty⟩] 0 = .ok
      unfold checkVoutLoop moneyRange MAX_MONEY COIN
      decide
    have hnodup : checkNoDupPrevouts tx.vin = true := by
      show checkNoDupPrevoutsAux [inp] [] = true
      rfl
    have hnull : inp.prevout.isNull = false := by decide
    have hcb : tx.isCoinBase = false := by
      show inp.prevout.isNull = false
      exact hnull
    have hnn : checkNonNullPrevouts tx.vin = true := by
      show (if inp.prevout.isNull then false else true) = true
      simp [hnull]
    simp only [hvin, hvout, hover, hvloop, hnodup, hcb, hnn, Bool.false_eq_true, Bool.not_true,
      ↓reduceIte]
  exact ⟨tx, hok, hbase⟩

theorem getTransactionSigOpCost_unit_bound (tx : Transaction) (coins : OutPoint → Option Coin)
    (flags : UInt64)
    (h : getLegacySigOpCount tx + getP2SHSigOpCount tx coins + sumWitnessVinRaw tx.vin coins = 1) :
    getTransactionSigOpCost tx coins flags ≤ WITNESS_SCALE_FACTOR := by
  have hle := getTransactionSigOpCost_witness_discount tx coins flags
  rw [h, Nat.mul_one] at hle
  exact hle

theorem getTransactionSigOpCost_unit_witness :
    ∃ x : Transaction × (OutPoint → Option Coin) × UInt64,
      (getLegacySigOpCount x.1 + getP2SHSigOpCount x.1 x.2.1 + sumWitnessVinRaw x.1.vin x.2.1 = 1) ∧
      getTransactionSigOpCost x.1 x.2.1 x.2.2 = WITNESS_SCALE_FACTOR := by
  let tx : Transaction := ⟨1, [], [⟨0, ByteArray.mk #[OP_CHECKSIG]⟩], 0⟩
  have hlist : (ByteArray.mk #[OP_CHECKSIG]).toList = [0xac] := by
    unfold ByteArray.toList
    rw [ByteArray.toList.loop]
    simp only [show (ByteArray.mk #[OP_CHECKSIG]).size = 1 from rfl, Nat.zero_lt_one, ↓reduceIte]
    rw [ByteArray.toList.loop]
    simp only [show (ByteArray.mk #[OP_CHECKSIG]).size = 1 from rfl, Nat.lt_irrefl, ↓reduceIte]
    rfl
  have hget : SigOps.getSigOpCount false [0xac] = 1 := by
    unfold SigOps.getSigOpCount
    rw [SigOps.getSigOpCountAux]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i heq
      have hok : Bytes.getScriptOp [0xac] = .ok 0xac [] [] := rfl
      rw [hok] at heq
      cases heq
    · rename_i op data rest heq
      have hok : Bytes.getScriptOp [0xac] = .ok 0xac [] [] := rfl
      rw [hok] at heq
      cases heq
      rw [SigOps.getSigOpCountAux]
      decide
  have hleg : getLegacySigOpCount tx = 1 := by
    simp only [tx, getLegacySigOpCount, SigOps.legacySigOpCount, SigOps.sumLegacyScripts,
      List.map_nil, List.map_cons, hlist, hget]
  refine ⟨(tx, fun _ => none, 0), ?_, ?_⟩
  · simp [tx, hleg, getP2SHSigOpCount, sumP2SHVin, sumWitnessVinRaw]
  · simp [tx, getTransactionSigOpCost, SigOps.txSigOpCost, hleg, getP2SHSigOpCount, sumP2SHVin,
      sumWitnessVin, Transaction.isCoinBase, WITNESS_SCALE_FACTOR, SigOps.WITNESS_SCALE_FACTOR]

theorem getTransactionSigOpCost_unit_bound_spec
    (x : Transaction × (OutPoint → Option Coin) × UInt64)
    (h : getLegacySigOpCount x.1 + getP2SHSigOpCount x.1 x.2.1 + sumWitnessVinRaw x.1.vin x.2.1 = 1) :
    getTransactionSigOpCost x.1 x.2.1 x.2.2 ≤ WITNESS_SCALE_FACTOR :=
  getTransactionSigOpCost_unit_bound x.1 x.2.1 x.2.2 h

end Proofs
