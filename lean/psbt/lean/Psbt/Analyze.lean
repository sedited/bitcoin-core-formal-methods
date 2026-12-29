import Psbt.Types
import Psbt.Combiner
import Psbt.Finalize
import Common.SigOps

namespace Psbt

open Bytes
open ConsensusSer
open SigOps

def moneyRange (v : Int) : Bool :=
  decide (0 ≤ v ∧ v ≤ MAX_MONEY)

def isUnspendable (spk : List UInt8) : Bool :=
  (spk.length > 0 && spk.getD 0 0 == 0x6a) || spk.length > MAX_SCRIPT_SIZE

def isCoinBaseTx (tx : Transaction) : Bool :=
  match tx.vin with
  | [inp] => inp.prevout.hash == zeroHash32 && inp.prevout.n == 0xffffffff
  | _ => false

def getLegacySigOpCount (tx : Transaction) : Nat :=
  SigOps.legacySigOpCount (tx.vin.map (·.scriptSig)) (tx.vout.map (·.scriptPubKey))

abbrev CoinMap := List (OutPoint × TxOut)

def coinMapSet (m : CoinMap) (op : OutPoint) (o : TxOut) : CoinMap :=
  (op, o) :: m

def coinMapLookup (m : CoinMap) (op : OutPoint) : Option TxOut :=
  match m with
  | [] => none
  | (op', o) :: rest => if op == op' then some o else coinMapLookup rest op

def getTransactionSigOpCost (tx : Transaction) (coins : CoinMap) : Nat :=
  let p2shOps := tx.vin.foldl (fun acc inp =>
    match coinMapLookup coins inp.prevout with
    | none => acc
    | some prevOut =>
      if isPayToScriptHash prevOut.scriptPubKey then
        acc + getP2SHScriptSigOpCount prevOut.scriptPubKey inp.scriptSig
      else acc) 0
  let witOps := tx.vin.foldl (fun acc inp =>
    match coinMapLookup coins inp.prevout with
    | none => acc
    | some prevOut =>
      acc + countWitnessSigOpsRaw inp.scriptSig prevOut.scriptPubKey inp.witness) 0
  SigOps.txSigOpCost (isCoinBaseTx tx) true (getLegacySigOpCount tx) p2shOps witOps

def getVirtualTransactionSize (tx : Transaction) (sigOpCost : Nat) (bytesPerSigOp : Nat) : Nat :=
  let weight := max (getTransactionWeight tx) (sigOpCost * bytesPerSigOp)
  (weight + ConsensusSer.WITNESS_SCALE_FACTOR - 1) / ConsensusSer.WITNESS_SCALE_FACTOR

def feeRatePerK (fee : Int) (vsize : Nat) : Int :=
  if vsize == 0 then 0
  else Int.ediv (fee * 1000) (Int.ofNat vsize)

def sumOutputAmounts : List PSBTOutput → Int → Option Int
  | [], acc => if moneyRange acc then some acc else none
  | out :: rest, acc =>
    if !moneyRange acc || !moneyRange out.amount || !moneyRange (acc + out.amount) then none
    else sumOutputAmounts rest (acc + out.amount)

private def setInputAt : List PSBTInput → Nat → PSBTInput → List PSBTInput
  | [], _, _ => []
  | _ :: rest, 0, x => x :: rest
  | y :: rest, n + 1, x => y :: setInputAt rest n x

private structure AnalyzeLoopState where
  psbt : PartiallySignedTransaction
  inAmt : Int
  calcFee : Bool
  analyses : List PSBTInputAnalysis

private def analyzeInputStep (st : AnalyzeLoopState) (idx : Nat) :
    Except String AnalyzeLoopState :=
  match st.psbt.inputs[idx]? with
  | none => .ok st
  | some inp =>
    let utxoRes := inp.getUTXO
    match utxoRes with
    | some utxo =>
      if !moneyRange utxo.nValue || !moneyRange (st.inAmt + utxo.nValue) then
        .error "PSBT is not valid. Input has invalid value"
      else if isUnspendable utxo.scriptPubKey then
        .error "PSBT is not valid. Input spends unspendable output"
      else
        let inAmt' := st.inAmt + utxo.nValue
        if psbtInputSignedAndVerified st.psbt idx then
          let ia : PSBTInputAnalysis :=
            { hasUtxo := true, isFinal := true, next := .extractor }
          .ok { st with inAmt := inAmt', analyses := st.analyses ++ [ia] }
        else
          let sr := signPSBTInputAt st.psbt idx none true false
          let psbt' := { st.psbt with inputs := setInputAt st.psbt.inputs idx sr.inp }
          let ia : PSBTInputAnalysis :=
            if sr.ok then
              { hasUtxo := true, isFinal := false, next := .finalizer }
            else
              let role :=
                if !sr.missing.hasMissingPubkeys &&
                   isAllZeros sr.missing.missingRedeemScript &&
                   isAllZeros sr.missing.missingWitnessScript &&
                   sr.missing.hasMissingSigs then
                  PSBTRole.signer
                else
                  PSBTRole.updater
              { hasUtxo := true
                isFinal := false
                next := role
                hasMissingPubkeys := sr.missing.hasMissingPubkeys
                hasMissingSigs := sr.missing.hasMissingSigs
                missingRedeemScript := if isAllZeros sr.missing.missingRedeemScript then [] else sr.missing.missingRedeemScript
                missingWitnessScript := if isAllZeros sr.missing.missingWitnessScript then [] else sr.missing.missingWitnessScript }
          .ok { psbt := psbt', inAmt := inAmt', calcFee := st.calcFee, analyses := st.analyses ++ [ia] }
    | none =>
      let invalidPrevout : Bool :=
        match inp.nonWitnessUtxo with
        | some nwTx => decide (inp.prevOut.toNat ≥ nwTx.vout.length)
        | none => false
      if invalidPrevout then
        .error "PSBT is not valid. Input specifies invalid prevout"
      else
        let ia : PSBTInputAnalysis :=
          { hasUtxo := false, isFinal := false, next := .updater }
        .ok { st with calcFee := false, analyses := st.analyses ++ [ia] }

private def analyzeInputsLoop (count : Nat) (idx : Nat) (st : AnalyzeLoopState) :
    Except String AnalyzeLoopState :=
  match count with
  | 0 => .ok st
  | n + 1 =>
    match analyzeInputStep st idx with
    | .error msg => .error msg
    | .ok st' => analyzeInputsLoop n (idx + 1) st'

private def estimateVsizeLoop (count : Nat) (idx : Nat)
    (psbt : PartiallySignedTransaction) (vin : List TxIn) (coins : CoinMap) :
    Option (List TxIn × CoinMap) :=
  match count with
  | 0 => some (vin.reverse, coins)
  | n + 1 =>
    let sr := signPSBTInputAt psbt idx none true true
    if !sr.ok then none
    else
      match sr.inp.getUTXO with
      | none => none
      | some utxo =>
        let psbt' := { psbt with inputs := setInputAt psbt.inputs idx sr.inp }
        let txin : TxIn :=
          { prevout := { hash := sr.inp.prevTxid, n := sr.inp.prevOut }
            scriptSig := sr.inp.finalScriptSig
            nSequence := sr.inp.sequence.getD SEQUENCE_FINAL
            witness := sr.inp.finalScriptWitness }
        let coins' := coinMapSet coins txin.prevout utxo
        estimateVsizeLoop n (idx + 1) psbt' (txin :: vin) coins'

def minRoleList (ias : List PSBTInputAnalysis) : PSBTRole :=
  ias.foldl (fun acc ia => acc.minRole ia.next) .extractor

def analyzePSBT (psbt : PartiallySignedTransaction) : PSBTAnalysis :=
  match psbt.getUnsignedTx with
  | none => PSBTAnalysis.invalid "PSBT cannot be made into a valid transaction"
  | some utx =>
    let initSt : AnalyzeLoopState :=
      { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] }
    match analyzeInputsLoop psbt.inputs.length 0 initSt with
    | .error msg => PSBTAnalysis.invalid msg
    | .ok st =>
      let nextRole := minRoleList st.analyses
      if !st.calcFee then
        { estimatedVsize := none
          estimatedFeerate := none
          fee := none
          inputs := st.analyses
          next := nextRole
          error := "" }
      else
        match sumOutputAmounts psbt.outputs 0 with
        | none => PSBTAnalysis.invalid "PSBT is not valid. Output amount invalid"
        | some outAmt =>
          let fee := st.inAmt - outAmt
          match estimateVsizeLoop st.psbt.inputs.length 0 st.psbt [] [] with
          | none =>
            { estimatedVsize := none
              estimatedFeerate := none
              fee := some fee
              inputs := st.analyses
              next := nextRole
              error := "" }
          | some (finalVin, coins) =>
            let finalTx : Transaction := { utx with vin := finalVin }
            let sigOpCost := getTransactionSigOpCost finalTx coins
            let vsize := getVirtualTransactionSize finalTx sigOpCost DEFAULT_BYTES_PER_SIGOP
            let fr := feeRatePerK fee vsize
            { estimatedVsize := some vsize
              estimatedFeerate := some fr
              fee := some fee
              inputs := st.analyses
              next := nextRole
              error := "" }

/-! ### Analyzer Theorems -/

theorem moneyRange_bounds (v : Int) :
    moneyRange v = true ↔ 0 ≤ v ∧ v ≤ MAX_MONEY := by
  unfold moneyRange
  simp

theorem minRole_rank (a b : PSBTRole) :
    (a.minRole b).rank = min a.rank b.rank := by
  unfold PSBTRole.minRole
  split <;> omega

theorem minRole_gt_creator {a b : PSBTRole} (ha : a.rank > 0) (hb : b.rank > 0) :
    (a.minRole b).rank > 0 := by
  rw [minRole_rank]; omega

theorem minRole_le_left (a b : PSBTRole) : (a.minRole b).rank ≤ a.rank := by
  rw [minRole_rank]; exact Nat.min_le_left _ _

theorem minRole_le_right (a b : PSBTRole) : (a.minRole b).rank ≤ b.rank := by
  rw [minRole_rank]; exact Nat.min_le_right _ _

private theorem foldl_minRole_le (ias : List PSBTInputAnalysis) (init : PSBTRole) :
    (ias.foldl (fun acc ia => acc.minRole ia.next) init).rank ≤ init.rank ∧
    ∀ ia ∈ ias, (ias.foldl (fun acc ia => acc.minRole ia.next) init).rank ≤ ia.next.rank := by
  induction ias generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rcases ih (init.minRole x.next) with ⟨hle, hall⟩
    refine ⟨Nat.le_trans hle (minRole_le_left init x.next), ?_⟩
    intro ia hmem
    rcases List.mem_cons.mp hmem with rfl | hr
    · exact Nat.le_trans hle (minRole_le_right init ia.next)
    · exact hall ia hr

private theorem foldl_minRole_gt_creator (ias : List PSBTInputAnalysis) (init : PSBTRole)
    (hinit : init.rank > 0) (hall : ∀ ia ∈ ias, ia.next.rank > 0) :
    (ias.foldl (fun acc ia => acc.minRole ia.next) init).rank > 0 := by
  induction ias generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (init.minRole x.next)
      (minRole_gt_creator hinit (hall x (List.mem_cons_self ..)))
      (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem analyzeInputStep_invariants {st st' : AnalyzeLoopState} {idx : Nat}
    (h : analyzeInputStep st idx = .ok st')
    (hpos : ∀ ia ∈ st.analyses, ia.next.rank > 0)
    (hmr : moneyRange st.inAmt = true) :
    (∀ ia ∈ st'.analyses, ia.next.rank > 0) ∧ moneyRange st'.inAmt = true := by
  unfold analyzeInputStep at h
  cases hget : st.psbt.inputs[idx]? with
  | none =>
    simp only [hget, Except.ok.injEq] at h
    subst h
    exact ⟨hpos, hmr⟩
  | some inp =>
    simp only [hget] at h
    cases hu : inp.getUTXO with
    | some utxo =>
      simp only [hu] at h
      split at h
      · cases h
      · next hmr_ok =>
        split at h
        · cases h
        · split at h
          · injection h with hst; subst hst
            have hmr2 : moneyRange (st.inAmt + utxo.nValue) = true := by
              cases hc : moneyRange (st.inAmt + utxo.nValue)
              · simp [hc] at hmr_ok
              · rfl
            refine ⟨?_, hmr2⟩
            intro ia hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h1 | rfl
            · exact hpos ia h1
            · decide
          · injection h with hst; subst hst
            have hmr2 : moneyRange (st.inAmt + utxo.nValue) = true := by
              cases hc : moneyRange (st.inAmt + utxo.nValue)
              · simp [hc] at hmr_ok
              · rfl
            refine ⟨?_, hmr2⟩
            intro ia hmem
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h1 | rfl
            · exact hpos ia h1
            · split
              · decide
              · dsimp only
                split <;> decide
    | none =>
      simp only [hu] at h
      cases hnw : inp.nonWitnessUtxo with
      | none =>
        simp only [hnw, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h
        refine ⟨?_, hmr⟩
        intro ia hmem
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | rfl
        · exact hpos ia h1
        · decide
      | some nwTx =>
        simp only [hnw] at h
        split at h
        · cases h
        · injection h with hst; subst hst
          refine ⟨?_, hmr⟩
          intro ia hmem
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h1 | rfl
          · exact hpos ia h1
          · decide

private theorem analyzeInputsLoop_invariants (count idx : Nat) {st st' : AnalyzeLoopState}
    (h : analyzeInputsLoop count idx st = .ok st')
    (hpos : ∀ ia ∈ st.analyses, ia.next.rank > 0)
    (hmr : moneyRange st.inAmt = true) :
    (∀ ia ∈ st'.analyses, ia.next.rank > 0) ∧ moneyRange st'.inAmt = true := by
  induction count generalizing idx st with
  | zero =>
    simp only [analyzeInputsLoop, Except.ok.injEq] at h
    subst h
    exact ⟨hpos, hmr⟩
  | succ n ih =>
    unfold analyzeInputsLoop at h
    cases hstep : analyzeInputStep st idx with
    | error msg => simp [hstep] at h
    | ok st1 =>
      simp only [hstep] at h
      rcases analyzeInputStep_invariants hstep hpos hmr with ⟨hp1, hm1⟩
      exact ih (idx + 1) h hp1 hm1

theorem sumOutputAmounts_range {outs : List PSBTOutput} {acc total : Int}
    (h : sumOutputAmounts outs acc = some total) :
    moneyRange total = true := by
  induction outs generalizing acc with
  | nil =>
    unfold sumOutputAmounts at h
    split at h
    · injection h with heq; subst heq; assumption
    · cases h
  | cons out rest ih =>
    unfold sumOutputAmounts at h
    split at h
    · cases h
    · exact ih h

theorem sumOutputAmounts_eq_foldl {outs : List PSBTOutput} {acc total : Int}
    (h : sumOutputAmounts outs acc = some total) :
    total = outs.foldl (fun a o => a + o.amount) acc := by
  induction outs generalizing acc with
  | nil =>
    unfold sumOutputAmounts at h
    split at h
    · injection h with heq; exact heq.symm
    · cases h
  | cons out rest ih =>
    unfold sumOutputAmounts at h
    split at h
    · cases h
    · exact ih h

theorem analyzePSBT_invalid_tx_creator (psbt : PartiallySignedTransaction)
    (h : psbt.getUnsignedTx = none) :
    let res := analyzePSBT psbt
    res.next = .creator ∧ res.fee = none ∧ res.estimatedVsize = none ∧
    res.estimatedFeerate = none ∧ res.error ≠ "" := by
  unfold analyzePSBT
  simp [h, PSBTAnalysis.invalid]

private theorem analyzeInputStep_error_nonempty {st : AnalyzeLoopState} {idx : Nat} {msg : String}
    (h : analyzeInputStep st idx = .error msg) : msg ≠ "" := by
  unfold analyzeInputStep at h
  cases hget : st.psbt.inputs[idx]? with
  | none => simp [hget] at h
  | some inp =>
    simp only [hget] at h
    cases hu : inp.getUTXO with
    | some utxo =>
      simp only [hu] at h
      split at h
      · injection h with hm; subst hm; decide
      · split at h
        · injection h with hm; subst hm; decide
        · split at h <;> cases h
    | none =>
      simp only [hu] at h
      cases hnw : inp.nonWitnessUtxo with
      | none => simp [hnw] at h
      | some nwTx =>
        simp only [hnw] at h
        split at h
        · injection h with hm; subst hm; decide
        · cases h

private theorem analyzeInputsLoop_error_nonempty (count idx : Nat) {st : AnalyzeLoopState} {msg : String}
    (h : analyzeInputsLoop count idx st = .error msg) : msg ≠ "" := by
  induction count generalizing idx st with
  | zero => simp [analyzeInputsLoop] at h
  | succ n ih =>
    unfold analyzeInputsLoop at h
    cases hstep : analyzeInputStep st idx with
    | error m =>
      simp only [hstep, Except.error.injEq] at h
      subst h
      exact analyzeInputStep_error_nonempty hstep
    | ok st1 =>
      simp only [hstep] at h
      exact ih (idx + 1) h

theorem analyzePSBT_valid_next_gt_creator (psbt : PartiallySignedTransaction)
    (hok : (analyzePSBT psbt).error = "") :
    (analyzePSBT psbt).next.rank > 0 := by
  unfold analyzePSBT at hok ⊢
  cases htx : psbt.getUnsignedTx with
  | none => simp [htx, PSBTAnalysis.invalid] at hok
  | some utx =>
    simp only [htx] at hok ⊢
    cases hloop : analyzeInputsLoop psbt.inputs.length 0
        { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] } with
    | error msg =>
      simp only [hloop, PSBTAnalysis.invalid] at hok
      exact absurd hok (analyzeInputsLoop_error_nonempty _ _ hloop)
    | ok st =>
      have hinv := analyzeInputsLoop_invariants psbt.inputs.length 0 hloop
        (fun _ h => by cases h) (show moneyRange 0 = true by decide)
      have hgt : (minRoleList st.analyses).rank > 0 :=
        foldl_minRole_gt_creator st.analyses .extractor (by decide) hinv.1
      simp only [hloop] at hok ⊢
      by_cases hcf : (!st.calcFee) = true
      · simp [hcf, hgt]
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases hsum : sumOutputAmounts psbt.outputs 0 with
        | none => simp [hsum, PSBTAnalysis.invalid] at hok
        | some outAmt =>
          simp only [hsum] at hok ⊢
          cases estimateVsizeLoop st.psbt.inputs.length 0 st.psbt [] [] <;> simp [hgt]

theorem analyzePSBT_next_le_all_inputs (psbt : PartiallySignedTransaction)
    (hok : (analyzePSBT psbt).error = "") :
    ∀ ia ∈ (analyzePSBT psbt).inputs, (analyzePSBT psbt).next.rank ≤ ia.next.rank := by
  unfold analyzePSBT at hok ⊢
  cases htx : psbt.getUnsignedTx with
  | none => simp [htx, PSBTAnalysis.invalid] at hok
  | some utx =>
    simp only [htx] at hok ⊢
    cases hloop : analyzeInputsLoop psbt.inputs.length 0
        { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] } with
    | error msg =>
      simp only [hloop, PSBTAnalysis.invalid] at hok
      exact absurd hok (analyzeInputsLoop_error_nonempty _ _ hloop)
    | ok st =>
      simp only [hloop] at hok ⊢
      have hle := (foldl_minRole_le st.analyses .extractor).2
      by_cases hcf : (!st.calcFee) = true
      · simp only [hcf, ↓reduceIte, minRoleList]
        exact hle
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        cases hsum : sumOutputAmounts psbt.outputs 0 with
        | none => simp [hsum, PSBTAnalysis.invalid] at hok
        | some outAmt =>
          simp only [hsum] at hok ⊢
          cases estimateVsizeLoop st.psbt.inputs.length 0 st.psbt [] [] <;>
            (simp only [minRoleList]; exact hle)

theorem analyzePSBT_fee_bounded {psbt : PartiallySignedTransaction} {f : Int}
    (hf : (analyzePSBT psbt).fee = some f) :
    -MAX_MONEY ≤ f ∧ f ≤ MAX_MONEY := by
  unfold analyzePSBT at hf
  cases htx : psbt.getUnsignedTx with
  | none => simp [htx, PSBTAnalysis.invalid] at hf
  | some utx =>
    simp only [htx] at hf
    cases hloop : analyzeInputsLoop psbt.inputs.length 0
        { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] } with
    | error msg => simp [hloop, PSBTAnalysis.invalid] at hf
    | ok st =>
      simp only [hloop] at hf
      by_cases hcf : (!st.calcFee) = true
      · simp [hcf] at hf
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hf
        cases hsum : sumOutputAmounts psbt.outputs 0 with
        | none => simp [hsum, PSBTAnalysis.invalid] at hf
        | some outAmt =>
          simp only [hsum] at hf
          have hin := (moneyRange_bounds st.inAmt).mp
            (analyzeInputsLoop_invariants psbt.inputs.length 0 hloop
              (fun _ h => by cases h) (show moneyRange 0 = true by decide)).2
          have hout := (moneyRange_bounds outAmt).mp (sumOutputAmounts_range hsum)
          cases hest : estimateVsizeLoop st.psbt.inputs.length 0 st.psbt [] [] with
          | none =>
            simp only [hest, Option.some.injEq] at hf
            subst hf; omega
          | some p =>
            simp only [hest, Option.some.injEq] at hf
            subst hf; omega

theorem analyzePSBT_invalid_output_rejected (psbt : PartiallySignedTransaction)
    (hsum : sumOutputAmounts psbt.outputs 0 = none)
    (hfee : ∀ st, analyzeInputsLoop psbt.inputs.length 0
      { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] } = .ok st → st.calcFee = true) :
    (analyzePSBT psbt).next = .creator ∧ (analyzePSBT psbt).fee = none := by
  unfold analyzePSBT
  cases htx : psbt.getUnsignedTx with
  | none => exact ⟨rfl, rfl⟩
  | some utx =>
    simp only
    cases hloop : analyzeInputsLoop psbt.inputs.length 0
        { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] } with
    | error _ => exact ⟨rfl, rfl⟩
    | ok st =>
      have hcf := hfee st hloop
      simp [hcf, hsum, PSBTAnalysis.invalid]

theorem analyzePSBT_all_final_extractor (psbt : PartiallySignedTransaction)
    (hok : (analyzePSBT psbt).error = "")
    (hall : ∀ ia ∈ (analyzePSBT psbt).inputs, ia.next = .extractor) :
    (analyzePSBT psbt).next = .extractor := by
  have hfold : ∀ (ias : List PSBTInputAnalysis),
      (∀ ia ∈ ias, ia.next = .extractor) → minRoleList ias = .extractor := by
    intro ias h
    unfold minRoleList
    induction ias with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.foldl_cons, h x (List.mem_cons_self ..), PSBTRole.minRole,
        Nat.le_refl, ↓reduceIte]
      exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
  unfold analyzePSBT at hok hall ⊢
  cases htx : psbt.getUnsignedTx with
  | none => simp [htx, PSBTAnalysis.invalid] at hok
  | some utx =>
    simp only [htx] at hok hall ⊢
    cases hloop : analyzeInputsLoop psbt.inputs.length 0
        { psbt := psbt, inAmt := 0, calcFee := true, analyses := [] } with
    | error msg =>
      simp only [hloop, PSBTAnalysis.invalid] at hok
      exact absurd hok (analyzeInputsLoop_error_nonempty _ _ hloop)
    | ok st =>
      simp only [hloop] at hok hall ⊢
      by_cases hcf : (!st.calcFee) = true
      · simp only [hcf, ↓reduceIte] at hall ⊢
        exact hfold st.analyses hall
      · simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hok hall ⊢
        cases hsum : sumOutputAmounts psbt.outputs 0 with
        | none => simp [hsum, PSBTAnalysis.invalid] at hok
        | some outAmt =>
          simp only [hsum] at hok hall ⊢
          cases hest : estimateVsizeLoop st.psbt.inputs.length 0 st.psbt [] [] <;>
            (simp only [hest] at hall ⊢; exact hfold st.analyses hall)

theorem getVirtualTransactionSize_bounds (tx : Transaction) (sigOpCost bytesPerSigOp : Nat) :
    let w := max (getTransactionWeight tx) (sigOpCost * bytesPerSigOp)
    let vs := getVirtualTransactionSize tx sigOpCost bytesPerSigOp
    4 * vs ≥ w ∧ 4 * vs ≤ w + 3 := by
  unfold getVirtualTransactionSize ConsensusSer.WITNESS_SCALE_FACTOR
  dsimp only
  omega

theorem feeRatePerK_bounds (fee : Int) (vsize : Nat) (hpos : vsize > 0) :
    let fr := feeRatePerK fee vsize
    fr * (Int.ofNat vsize) ≤ fee * 1000 ∧ fee * 1000 < (fr + 1) * (Int.ofNat vsize) := by
  unfold feeRatePerK
  have hne : (vsize == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hvpos : (0 : Int) < Int.ofNat vsize := Int.ofNat_lt.mpr hpos
  have hne0 : (Int.ofNat vsize) ≠ 0 := Int.ne_of_gt hvpos
  have hmod_nonneg : 0 ≤ Int.emod (fee * 1000) (Int.ofNat vsize) :=
    Int.emod_nonneg _ hne0
  have hmod_lt : Int.emod (fee * 1000) (Int.ofNat vsize) < Int.ofNat vsize :=
    Int.emod_lt_of_pos _ hvpos
  have hdiv_add : Int.emod (fee * 1000) (Int.ofNat vsize) +
      Int.ofNat vsize * Int.ediv (fee * 1000) (Int.ofNat vsize) = fee * 1000 :=
    Int.emod_add_mul_ediv (fee * 1000) (Int.ofNat vsize)
  have hmul_comm : Int.ediv (fee * 1000) (Int.ofNat vsize) * Int.ofNat vsize =
      Int.ofNat vsize * Int.ediv (fee * 1000) (Int.ofNat vsize) := Int.mul_comm _ _
  have hadd_mul : (Int.ediv (fee * 1000) (Int.ofNat vsize) + 1) * Int.ofNat vsize =
      Int.ofNat vsize * Int.ediv (fee * 1000) (Int.ofNat vsize) + Int.ofNat vsize := by
    rw [Int.add_mul, Int.one_mul, hmul_comm]
  omega

theorem psbtRole_chain_monotonic :
    PSBTRole.creator.rank < PSBTRole.updater.rank ∧
    PSBTRole.updater.rank < PSBTRole.signer.rank ∧
    PSBTRole.signer.rank < PSBTRole.finalizer.rank ∧
    PSBTRole.finalizer.rank < PSBTRole.extractor.rank := by
  decide

end Psbt
