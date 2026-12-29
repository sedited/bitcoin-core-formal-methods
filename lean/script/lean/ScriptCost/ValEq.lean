import ScriptCost.Core

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify SigOps Cost

@[local simp] theorem costM_pure_val (x : α) (c : Cost) : ((pure x : CostM α) c).1 = x := rfl
@[local simp] theorem costM_bind_val (m : CostM α) (f : α → CostM β) (c : Cost) : ((m >>= f) c).1 = (f (m c).1 (m c).2).1 := rfl
@[local simp] theorem costM_map_val (f : α → β) (m : CostM α) (c : Cost) : ((f <$> m) c).1 = f (m c).1 := rfl
@[local simp] theorem costM_tick_val (n : Nat) (c : Cost) : (tick n c).1 = () := rfl
@[local simp] theorem costM_tickStackCopy_val (n : Nat) (c : Cost) : (tickStackCopy n c).1 = () := rfl
@[local simp] theorem costM_tickSha256_val (n calls : Nat) (c : Cost) : (tickSha256 n calls c).1 = () := rfl
@[local simp] theorem costM_tickRipemd160_val (n calls : Nat) (c : Cost) : (tickRipemd160 n calls c).1 = () := rfl
@[local simp] theorem costM_tickSha1_val (n calls : Nat) (c : Cost) : (tickSha1 n calls c).1 = () := rfl
@[local simp] theorem costM_tickFindAndDelete_val (n : Nat) (c : Cost) : (tickFindAndDelete n c).1 = () := rfl
@[local simp] theorem costM_alloc_val (n : Nat) (c : Cost) : (alloc n c).1 = () := rfl
@[local simp] theorem costM_free_val (n : Nat) (c : Cost) : (free n c).1 = () := rfl
@[local simp] theorem costM_withTempAlloc_val (n : Nat) (m : CostM α) (c : Cost) : (withTempAlloc n m c).1 = (m (alloc n c).2).1 := rfl

@[local simp] theorem costM_adjustAlloc_val (prev next : Nat) (c : Cost) :
    (adjustAlloc prev next c).1 = () := by
  unfold adjustAlloc
  split <;> rfl

private theorem decide_le_4e_false {op : UInt8} (h : 0x4e < op.toNat) :
    decide (op ≤ 0x4e) = false := by
  simp only [decide_eq_false_iff_not, UInt8.le_iff_toNat_le]
  have h4e : (0x4e : UInt8).toNat = 78 := rfl
  omega

theorem checkSignatureEncodingCost_val_eq (sig : List UInt8) (flags : VerifyFlags)
    (cc : CostChecker) (ch : Checker) (c : Cost)
    (hlow : ∀ s c0, (cc.checkLowS s c0).1 = ch.checkLowS s) :
    (checkSignatureEncodingCost sig flags cc c).1 = checkSignatureEncoding sig flags ch := by
  unfold checkSignatureEncodingCost checkSignatureEncoding
  cases sig.isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases ((flags.derSig || flags.lowS || flags.strictEnc) && !isValidSignatureEncoding sig)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases flags.lowS
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]; split <;> rfl
      · simp only [Bool.true_and, ↓reduceIte, costM_bind_val, hlow sig.dropLast c]
        cases ch.checkLowS sig.dropLast <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, costM_pure_val]
        split <;> rfl
    · simp
  · simp

theorem evalChecksigPreTapscriptCost_val_eq (sig pk codeSub : List UInt8) (flags : VerifyFlags)
    (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop) (sv : SigVersion)
    (shc : SigHashCache) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hp : P shc) :
    match (evalChecksigPreTapscriptCost sig pk codeSub flags cc sv shc c).1 with
    | .error e => evalChecksigPreTapscript sig pk codeSub flags ch sv = .error e
    | .ok (b, shc') => evalChecksigPreTapscript sig pk codeSub flags ch sv = .ok b ∧ P shc' := by
  unfold evalChecksigPreTapscriptCost evalChecksigPreTapscript
  rcases href with ⟨hlow, _, _, _, hec, _⟩
  simp only [Bind.bind, Pure.pure, Except.bind]
  cases (sv == .base)
  case' false => simp only [Bool.false_eq_true, ↓reduceIte]
  case' true =>
    simp only [↓reduceIte]
    generalize findAndDelete codeSub (scriptPush sig) = fd
    cases (decide (fd.1 > 0) && flags.constScriptCode)
    case' false => simp only [Bool.false_eq_true, ↓reduceIte]
    case true => simp
  all_goals
    simp only [checkSignatureEncodingCost_val_eq sig flags cc ch _ hlow]
    cases checkSignatureEncoding sig flags ch with
    | error e => rfl
    | ok _ =>
      cases checkPubKeyEncoding pk flags sv with
      | error e => rfl
      | ok _ =>
        dsimp only
        have h1 := fun sc c0 => hec sig pk sc shc c0 hp
        rw [(h1 _ _).1]
        cases (!ch.checkECDSA sig pk _ sv && flags.nullFail && !sig.isEmpty) <;> simp [(h1 _ _).2]

theorem evalChecksigTapscriptCost_val_eq (sig pk : List UInt8) (ed : ExecData) (flags : VerifyFlags)
    (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop) (c : Cost)
    (href : CostCheckerRefines cc ch P .tapscript) :
    (evalChecksigTapscriptCost sig pk ed flags cc c).1 =
      evalChecksigTapscript sig pk ed flags ch := by
  unfold evalChecksigTapscriptCost evalChecksigTapscript
  rcases href with ⟨_, _, _, _, _, hsch⟩
  cases tapscriptWeightStep sig ed with
  | error e => rfl
  | ok ed1 =>
    simp only [Bind.bind, Except.bind]
    split
    · rfl
    · split
      · split
        · dsimp only
          rw [hsch sig pk ed1 c]
          rfl
        · rfl
      · split <;> rfl

theorem evalChecksigCost_val_eq (sig pk codeSub : List UInt8) (ed : ExecData) (flags : VerifyFlags)
    (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop) (sv : SigVersion)
    (shc : SigHashCache) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hp : P shc) :
    match (evalChecksigCost sig pk codeSub ed flags cc sv shc c).1 with
    | .error e => evalChecksig sig pk codeSub ed flags ch sv = .error e
    | .ok (b, ed', shc') => evalChecksig sig pk codeSub ed flags ch sv = .ok (b, ed') ∧ P shc' := by
  unfold evalChecksigCost evalChecksig
  cases sv with
  | tapscript =>
    simp only [costM_bind_val, evalChecksigTapscriptCost_val_eq sig pk ed flags cc ch P c href]
    cases evalChecksigTapscript sig pk ed flags ch with
    | error e => rfl
    | ok p => exact ⟨rfl, hp⟩
  | base | witnessV0 | taproot =>
    simp only [Bind.bind, Except.bind]
    have h := evalChecksigPreTapscriptCost_val_eq sig pk codeSub flags cc ch P _ shc c href hp
    cases hr : (evalChecksigPreTapscriptCost sig pk codeSub flags cc _ shc c).1 with
    | error e => rw [hr] at h; rw [h]; rfl
    | ok p => rcases p with ⟨b, shc'⟩; rw [hr] at h; rw [h.1]; exact ⟨rfl, h.2⟩

theorem findAndDeleteSigsCost_val_eq (sigs : List (List UInt8)) (sc : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (c : Cost) :
    (findAndDeleteSigsCost sigs sc flags sv c).1 = findAndDeleteSigs sigs sc flags sv := by
  induction sigs generalizing sc c with
  | nil => rfl
  | cons sig rest ih =>
    unfold findAndDeleteSigsCost findAndDeleteSigs
    split
    · simp only [costM_bind_val]
      split
      · rfl
      · exact ih _ _
    · exact ih _ _

theorem multisigLoopCost_val_eq (sigs pks : List (List UInt8)) (scriptCode : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hp : P shc) :
    match (multisigLoopCost sigs pks scriptCode flags cc sv shc c).1 with
    | .error e => multisigLoop sigs pks scriptCode flags ch sv = .error e
    | .ok (b, shc') => multisigLoop sigs pks scriptCode flags ch sv = .ok b ∧ P shc' := by
  induction pks generalizing sigs shc c with
  | nil => cases sigs <;> simp [multisigLoopCost, multisigLoop, hp]
  | cons pk restPks ih =>
    cases sigs with
    | nil => simp [multisigLoopCost, multisigLoop, hp]
    | cons sig restSigs =>
      unfold multisigLoopCost multisigLoop
      by_cases hgt : (sig :: restSigs).length > (pk :: restPks).length
      · simp only [hgt, ↓reduceIte, costM_pure_val]; exact ⟨trivial, hp⟩
      · simp only [hgt, ↓reduceIte, Bind.bind, Except.bind,
          checkSignatureEncodingCost_val_eq sig flags cc ch c href.1]
        cases checkSignatureEncoding sig flags ch with
        | error e => rfl
        | ok _ =>
          cases checkPubKeyEncoding pk flags sv with
          | error e => rfl
          | ok _ =>
            dsimp only
            have h1 := href.2.2.2.2.1 sig pk scriptCode shc (checkSignatureEncodingCost sig flags cc c).2 hp
            rw [h1.1]
            cases ch.checkECDSA sig pk scriptCode sv with
            | true => simp only [↓reduceIte]; exact ih restSigs _ _ h1.2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hgt2 : (sig :: restSigs).length > restPks.length
              · simp only [hgt2, ↓reduceIte, costM_pure_val]; exact ⟨trivial, h1.2⟩
              · simp only [hgt2, ↓reduceIte]; exact ih (sig :: restSigs) _ _ h1.2

theorem evalOneOpBody_non_sig_congr (st0 : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (c1 c2 : Checker) (sv : SigVersion)
    (hnsig : op.toNat ≠ 0xac ∧ op.toNat ≠ 0xad ∧ op.toNat ≠ 0xba ∧ op.toNat ≠ 0xae ∧ op.toNat ≠ 0xaf ∧ op.toNat ≠ 0xb1 ∧ op.toNat ≠ 0xb2) :
    evalOneOpBody st0 op pushData rest flags c1 sv = evalOneOpBody st0 op pushData rest flags c2 sv := by
  unfold evalOneOpBody
  have h1 : (op.toNat == 0xac || op.toNat == 0xad) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hnsig.1, hnsig.2.1⟩
  have h2 : (op.toNat == 0xba) = false := beq_false_of_ne hnsig.2.2.1
  have h3 : (op.toNat == 0xae || op.toNat == 0xaf) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨hnsig.2.2.2.1, hnsig.2.2.2.2.1⟩
  have h4 : (op.toNat == 0xb1) = false := beq_false_of_ne hnsig.2.2.2.2.2.1
  have h5 : (op.toNat == 0xb2) = false := beq_false_of_ne hnsig.2.2.2.2.2.2
  dsimp only
  simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]

theorem stackSize_step_eq (st st1 : EvalState) (shc' : SigHashCache) (c' : Cost)
    (P : SigHashCache → Prop) (hp : P shc') :
    match ((do
            adjustAlloc (stateAlloc st) (stateAlloc st1)
            if st1.stack.length + st1.altstack.length > 1000 then do
              free (stateAlloc st1)
              pure (.error .stackSize : Except ScriptError (EvalState × SigHashCache))
            else
              pure (.ok ({ st1 with opcodePos := st1.opcodePos + 1 }, shc'))) c').1 with
    | .error e =>
      (if st1.stack.length + st1.altstack.length > 1000 then (.error .stackSize : Except ScriptError EvalState)
       else .ok { st1 with opcodePos := st1.opcodePos + 1 }) = .error e
    | .ok (st', shc'') =>
      (if st1.stack.length + st1.altstack.length > 1000 then (.error .stackSize : Except ScriptError EvalState)
       else .ok { st1 with opcodePos := st1.opcodePos + 1 }) = .ok st' ∧ P shc'' := by
  by_cases h : st1.stack.length + st1.altstack.length > 1000 <;> simp [h, hp]

theorem evalOneOpCost_val_eq (st : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop)
    (sv : SigVersion) (shc : SigHashCache) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hp : P shc) :
    match (evalOneOpCost st op pushData rest flags cc sv shc c).1 with
    | .error e => evalOneOp st op pushData rest flags ch sv = .error e
    | .ok (st', shc') => evalOneOp st op pushData rest flags ch sv = .ok st' ∧ P shc' := by
  unfold evalOneOpCost evalOneOp
  simp only [Bind.bind, Pure.pure, Except.bind]
  by_cases hpush : pushData.length > 520
  · simp [hpush]
  · simp only [hpush, ↓reduceIte]
    cases nextOpCount sv op st.nOpCount with
    | error e => simp
    | ok nOpCount' =>
      cases isDisabledOpcode op with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (op == 0xab && sv == .base && flags.constScriptCode) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          let st0 := { st with nOpCount := nOpCount' }
          let c1 := (tick 1 c).2
          cases hcs : (st.vfExec.allTrue && (op.toNat == 0xac || op.toNat == 0xad)) with
          | true =>
            simp only [↓reduceIte]
            have hfe : st.vfExec.allTrue = true := ((Bool.and_eq_true _ _).mp hcs).1
            have hop : op.toNat = 0xac ∨ op.toNat = 0xad := by
              simpa [Bool.or_eq_true, beq_iff_eq] using ((Bool.and_eq_true _ _).mp hcs).2
            rcases hop with h | h <;> (
              have hgt4e := decide_le_4e_false (op := op) (by omega)
              unfold evalOneOpBody
              simp +decide only [hfe, hgt4e, h, isUpgradableNop, isUnaryNumOp, isBinaryNumOp,
                Bool.true_or, ↓reduceIte]
              rcases st.stack with _ | ⟨pk, _ | ⟨sig, r⟩⟩ <;> try rfl
              dsimp only
              have hec := evalChecksigCost_val_eq sig pk st.pbegincodehash st.execdata flags cc ch P sv shc c1 href hp
              cases hr : (evalChecksigCost sig pk st.pbegincodehash st.execdata flags cc sv shc c1).1 with
              | error e => rw [hr] at hec; dsimp only [c1] at hec; rw [hec]; rfl
              | ok p =>
                rcases p with ⟨okSig, ed', shc'⟩
                rw [hr] at hec; dsimp only [c1] at hec; rw [hec.1]
                try (cases okSig with
                  | false => rfl
                  | true => exact stackSize_step_eq st { st0 with stack := r, execdata := ed' } shc' _ P hec.2)
                try exact stackSize_step_eq st { st0 with stack := (if okSig then vchTrue else vchFalse) :: r, execdata := ed' } shc' _ P hec.2)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hba : (st.vfExec.allTrue && (op.toNat == 0xba)) with
            | true =>
              simp only [↓reduceIte]
              have hfe : st.vfExec.allTrue = true := ((Bool.and_eq_true _ _).mp hba).1
              have h : op.toNat = 0xba := by simpa using ((Bool.and_eq_true _ _).mp hba).2
              have hgt4e := decide_le_4e_false (op := op) (by omega)
              unfold evalOneOpBody
              simp +decide only [hfe, hgt4e, h, isUpgradableNop, isUnaryNumOp, isBinaryNumOp,
                Bool.true_or, ↓reduceIte]
              cases (sv == .base || sv == .witnessV0) with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                rcases st.stack with _ | ⟨pk, _ | ⟨numBytes, _ | ⟨sig, r⟩⟩⟩ <;> try rfl
                dsimp only
                cases ScriptNum.decode numBytes flags.minimalData 4 with
                | none => rfl
                | some num =>
                  dsimp only
                  have hec := evalChecksigCost_val_eq sig pk st.pbegincodehash st.execdata flags cc ch P sv shc c1 href hp
                  cases hr : (evalChecksigCost sig pk st.pbegincodehash st.execdata flags cc sv shc c1).1 with
                  | error e => rw [hr] at hec; dsimp only [c1] at hec; rw [hec]; rfl
                  | ok p =>
                    rcases p with ⟨okSig, ed', shc'⟩
                    rw [hr] at hec; dsimp only [c1] at hec; rw [hec.1]
                    exact stackSize_step_eq st { st0 with stack := serialize (num + (if okSig then 1 else 0)) :: r, execdata := ed' } shc' _ P hec.2
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hms : (st.vfExec.allTrue && (op.toNat == 0xae || op.toNat == 0xaf)) with
              | true =>
                simp only [↓reduceIte]
                have hfe : st.vfExec.allTrue = true := ((Bool.and_eq_true _ _).mp hms).1
                have hop : op.toNat = 0xae ∨ op.toNat = 0xaf := by
                  simpa [Bool.or_eq_true, beq_iff_eq] using ((Bool.and_eq_true _ _).mp hms).2
                rcases hop with h | h <;> (
                  have hgt4e := decide_le_4e_false (op := op) (by omega)
                  unfold evalOneOpBody
                  simp +decide only [hfe, hgt4e, h, isUpgradableNop, isUnaryNumOp, isBinaryNumOp,
                    Bool.true_or, ↓reduceIte]
                  cases (sv == .tapscript) with
                  | true => rfl
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases st.stack with _ | ⟨nKeysBytes, r1⟩ <;> try rfl
                    dsimp only
                    cases ScriptNum.decode nKeysBytes flags.minimalData 4 with
                    | none => rfl
                    | some nkInt =>
                      dsimp only
                      cases (decide (nkInt < 0) || decide (nkInt > 20)) with
                      | true => rfl
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        by_cases hoc : nOpCount' + (ScriptNum.getInt nkInt).toNat > 201
                        · simp only [hoc, ↓reduceIte]
                        · simp only [hoc, ↓reduceIte]
                          by_cases hrl : r1.length < (ScriptNum.getInt nkInt).toNat
                          · simp only [hrl, ↓reduceIte]
                          · simp only [hrl, ↓reduceIte]
                            cases r1.drop (ScriptNum.getInt nkInt).toNat with
                            | nil => rfl
                            | cons nSigsBytes r2 =>
                              dsimp only
                              cases ScriptNum.decode nSigsBytes flags.minimalData 4 with
                              | none => rfl
                              | some nsInt =>
                                dsimp only
                                cases (decide (nsInt < 0) || decide (nsInt > nkInt)) with
                                | true => rfl
                                | false =>
                                  simp only [Bool.false_eq_true, ↓reduceIte]
                                  by_cases hrl2 : r2.length < (ScriptNum.getInt nsInt).toNat + 1
                                  · simp only [hrl2, ↓reduceIte]
                                  · simp only [hrl2, ↓reduceIte, findAndDeleteSigsCost_val_eq]
                                    cases findAndDeleteSigs (r2.take (ScriptNum.getInt nsInt).toNat) st.pbegincodehash flags sv with
                                    | error e => simp [Bind.bind, Except.bind]
                                    | ok scriptCode =>
                                      simp only [Bind.bind, Except.bind]
                                      have hml := multisigLoopCost_val_eq (r2.take (ScriptNum.getInt nsInt).toNat)
                                        (r1.take (ScriptNum.getInt nkInt).toNat) scriptCode flags cc ch P sv shc
                                        (findAndDeleteSigsCost (r2.take (ScriptNum.getInt nsInt).toNat) st.pbegincodehash flags sv c1).2
                                        href hp
                                      cases hmr : (multisigLoopCost (r2.take (ScriptNum.getInt nsInt).toNat)
                                        (r1.take (ScriptNum.getInt nkInt).toNat) scriptCode flags cc sv shc
                                        (findAndDeleteSigsCost (r2.take (ScriptNum.getInt nsInt).toNat) st.pbegincodehash flags sv c1).2).1 with
                                      | error e => dsimp only [c1] at hmr hml; rw [hmr] at hml; rw [hml]
                                      | ok p =>
                                        rcases p with ⟨fSuccess, shc'⟩
                                        dsimp only [c1] at hmr hml; rw [hmr] at hml; rw [hml.1]
                                        dsimp only
                                        cases (!fSuccess && flags.nullFail && (r2.take (ScriptNum.getInt nsInt).toNat).any (fun s => !s.isEmpty)) with
                                        | true => rfl
                                        | false =>
                                          simp only [Bool.false_eq_true, ↓reduceIte]
                                          cases r2.drop (ScriptNum.getInt nsInt).toNat with
                                          | nil => rfl
                                          | cons dummy finalRest =>
                                            dsimp only
                                            cases (flags.nullDummy && !dummy.isEmpty) with
                                            | true => rfl
                                            | false =>
                                              simp only [Bool.false_eq_true, ↓reduceIte]
                                              try (cases fSuccess with
                                                | false => rfl
                                                | true => exact stackSize_step_eq st { st0 with stack := finalRest, nOpCount := nOpCount' + (ScriptNum.getInt nkInt).toNat } shc' _ P hml.2)
                                              try exact stackSize_step_eq st { st0 with stack := (if fSuccess then vchTrue else vchFalse) :: finalRest, nOpCount := nOpCount' + (ScriptNum.getInt nkInt).toNat } shc' _ P hml.2)
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hcltv : (st.vfExec.allTrue && (op.toNat == 0xb1)) with
                | true =>
                  simp only [↓reduceIte]
                  have hfe : st.vfExec.allTrue = true := ((Bool.and_eq_true _ _).mp hcltv).1
                  have h : op.toNat = 0xb1 := by simpa using ((Bool.and_eq_true _ _).mp hcltv).2
                  have hgt4e := decide_le_4e_false (op := op) (by omega)
                  unfold evalOneOpBody
                  simp +decide only [hfe, hgt4e, h, Bool.true_or, ↓reduceIte]
                  cases !flags.checkLockTimeVerify with
                  | true => exact stackSize_step_eq st st0 shc _ P hp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hstk : st.stack with
                    | nil => rfl
                    | cons top _ =>
                      dsimp only
                      cases ScriptNum.decode top flags.minimalData 5 with
                      | none => rfl
                      | some nLockTime =>
                        dsimp only
                        by_cases hneg : nLockTime < 0
                        · simp [hneg]
                        · simp only [hneg, ↓reduceIte]
                          have hlt := href.2.1 nLockTime c1; dsimp only [c1] at hlt; rw [hlt]
                          cases ch.checkLockTime nLockTime with
                          | false => rfl
                          | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hstk]
                            exact stackSize_step_eq st st0 shc _ P hp
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases hcsv : (st.vfExec.allTrue && (op.toNat == 0xb2)) with
                  | true =>
                    simp only [↓reduceIte]
                    have hfe : st.vfExec.allTrue = true := ((Bool.and_eq_true _ _).mp hcsv).1
                    have h : op.toNat = 0xb2 := by simpa using ((Bool.and_eq_true _ _).mp hcsv).2
                    have hgt4e := decide_le_4e_false (op := op) (by omega)
                    unfold evalOneOpBody
                    simp +decide only [hfe, hgt4e, h, Bool.true_or, ↓reduceIte]
                    cases !flags.checkSequenceVerify with
                    | true => exact stackSize_step_eq st st0 shc _ P hp
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      cases hstk : st.stack with
                      | nil => rfl
                      | cons top _ =>
                        dsimp only
                        cases ScriptNum.decode top flags.minimalData 5 with
                        | none => rfl
                        | some nSequence =>
                          dsimp only
                          by_cases hneg : nSequence < 0
                          · simp [hneg]
                          · simp only [hneg, ↓reduceIte]
                            cases (Timelock.maskInt64 nSequence Timelock.SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0) with
                            | true =>
                              simp only [↓reduceIte, ← hstk]
                              exact stackSize_step_eq st st0 shc _ P hp
                            | false =>
                              simp only [Bool.false_eq_true, ↓reduceIte]
                              have hsq := href.2.2.1 nSequence c1; dsimp only [c1] at hsq; rw [hsq]
                              cases ch.checkSequence nSequence with
                              | false => rfl
                              | true =>
                                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← hstk]
                                exact stackSize_step_eq st st0 shc _ P hp
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hbody : evalOneOpBody st0 op pushData rest flags cc.toChecker sv =
                        evalOneOpBody st0 op pushData rest flags ch sv := by
                      cases hfe : st.vfExec.allTrue with
                      | false =>
                        cases hcf : (0x63 ≤ op && op ≤ 0x68) with
                        | false => unfold evalOneOpBody; simp [st0, hfe, hcf]
                        | true =>
                          have hle : op.toNat ≤ 0x68 := by
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcf; exact hcf.2
                          exact evalOneOpBody_non_sig_congr st0 op pushData rest flags cc.toChecker ch sv
                            ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
                      | true =>
                        simp only [hfe, Bool.true_and, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hcs hba hms hcltv hcsv
                        exact evalOneOpBody_non_sig_congr st0 op pushData rest flags cc.toChecker ch sv
                          ⟨hcs.1, hcs.2, hba, hms.1, hms.2, hcltv, hcsv⟩
                    rw [hbody]
                    cases evalOneOpBody st0 op pushData rest flags ch sv with
                    | error e => rfl
                    | ok st1 => exact stackSize_step_eq st st1 shc _ P hp

theorem evalScriptLoopCost_val_eq (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop) (sv : SigVersion)
    (shc : SigHashCache) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hp : P shc) :
    match (evalScriptLoopCost rem st flags cc sv shc c).1 with
    | .error e => evalScriptLoop rem st flags ch sv = .error e
    | .ok (st', shc') => evalScriptLoop rem st flags ch sv = .ok st' ∧ P shc' := by
  induction hn : rem.length using Nat.strongRecOn generalizing rem st shc c with
  | ind n ih =>
    cases rem with
    | nil => rw [evalScriptLoopCost_nil, evalScriptLoop_nil]; exact ⟨rfl, hp⟩
    | cons b r =>
      cases hgop : getScriptOp (b :: r) with
      | err rest => rw [evalScriptLoopCost_err rfl hgop, evalScriptLoop_err rfl hgop]; rfl
      | ok op pushData rest =>
        rw [evalScriptLoopCost_ok_op rfl hgop, evalScriptLoop_ok_op rfl hgop]
        simp only [costM_bind_val]
        have hop := evalOneOpCost_val_eq st op pushData rest flags cc ch P sv shc c href hp
        cases hr : (evalOneOpCost st op pushData rest flags cc sv shc c).1 with
        | error e => rw [hr] at hop; simp [hop]
        | ok p =>
          rcases p with ⟨st', shc'⟩
          rw [hr] at hop; rw [hop.1]
          exact ih rest.length (hn ▸ getScriptOp_rest_lt hgop) rest st' shc' _ hop.2 rfl

theorem evalScriptCost_val_eq (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (cc : CostChecker) (ch : Checker) (P : SigHashCache → Prop) (sv : SigVersion)
    (execdata : ExecData) (shc : SigHashCache) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hp : P shc) :
    match (evalScriptCost stack script flags cc sv execdata shc c).1 with
    | .error e => evalScript stack script flags ch sv execdata = .error e
    | .ok (stk', ed', shc') => evalScript stack script flags ch sv execdata = .ok (stk', ed') ∧ P shc' := by
  unfold evalScriptCost evalScript
  cases ((sv == .base || sv == .witnessV0) && decide (script.length > 10000)) with
  | true => simp [Bind.bind, Except.bind]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    let st0 : EvalState :=
      { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script,
        nOpCount := 0, opcodePos := 0,
        execdata := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
    let c0 := (alloc (stackBytes stack) c).2
    have hloop := evalScriptLoopCost_val_eq script st0 flags cc ch P sv shc c0 href hp
    cases hr : (evalScriptLoopCost script st0 flags cc sv shc c0).1 with
    | error e => rw [hr] at hloop; dsimp only [st0, c0] at hloop ⊢; rw [hloop]; rfl
    | ok p =>
      rcases p with ⟨stEnd, shc'⟩
      rw [hr] at hloop; dsimp only [st0, c0] at hloop ⊢; rw [hloop.1]; dsimp only
      cases stEnd.vfExec.empty <;> simp [hloop.2]

theorem executeWitnessScriptCost_val_eq (stack : List (List UInt8)) (execScript : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (cc : CostChecker) (ch : Checker)
    (P : SigHashCache → Prop) (execdata : ExecData) (c : Cost)
    (href : CostCheckerRefines cc ch P sv) (hemp : P SigHashCache.empty) :
    (executeWitnessScriptCost stack execScript flags sv cc execdata c).1 =
      executeWitnessScript stack execScript flags sv ch execdata := by
  unfold executeWitnessScriptCost executeWitnessScript
  cases (sv == .tapscript)
  case' false => simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  case' true =>
    simp only [↓reduceIte, Bind.bind, Except.bind]
    cases scanOpSuccessAux execScript
    case none => rfl
    case' some b =>
      cases b
      case true => split <;> rfl
      case' false =>
        dsimp only
        split
        case isTrue => simp
        case' isFalse => skip
  all_goals
    split
    · simp
    · dsimp only
      have hev := evalScriptCost_val_eq stack execScript flags cc ch P sv execdata SigHashCache.empty c href hemp
      cases hr : (evalScriptCost stack execScript flags cc sv execdata SigHashCache.empty c).1 with
      | error e => rw [hr] at hev; rw [hev]; rfl
      | ok p =>
        rcases p with ⟨stk', ed', shc'⟩
        rw [hr] at hev; rw [hev.1]; dsimp only
        split
        · rfl
        · rcases stk' with _ | ⟨top, _ | _⟩ <;> try rfl
          dsimp only; cases castToBool top <;> rfl

theorem verifyWitnessProgramCost_val_eq (witness : List (List UInt8)) (witVer : Nat)
    (program : List UInt8) (flags : VerifyFlags) (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (isP2sh : Bool) (c : Cost) :
    (verifyWitnessProgramCost witness witVer program flags (realCostChecker tx nIn amount txdata) isP2sh c).1 =
      verifyWitnessProgram witness witVer program flags (realTransactionChecker tx nIn amount txdata) isP2sh := by
  unfold verifyWitnessProgramCost verifyWitnessProgram
  cases (witVer == 0) with
  | true =>
    simp only [↓reduceIte]
    split
    · cases witness.reverse with
      | nil => rfl
      | cons execScript restStack =>
        simp only [costM_bind_val]
        split
        · rfl
        · simp only [costM_withTempAlloc_val]
          exact executeWitnessScriptCost_val_eq restStack execScript flags .witnessV0
            (realCostChecker tx nIn amount txdata) (realTransactionChecker tx nIn amount txdata)
            (fun shc => shc.Valid tx nIn amount .witnessV0 txdata) {} _
            (realCostChecker_refines tx nIn amount txdata .witnessV0)
            (SigHashCache.empty_valid tx nIn amount .witnessV0 txdata)
    · split
      · split
        · rfl
        · exact executeWitnessScriptCost_val_eq witness.reverse ([0x76, 0xa9, 0x14] ++ program ++ [0x88, 0xac])
            flags .witnessV0
            (realCostChecker tx nIn amount txdata) (realTransactionChecker tx nIn amount txdata)
            (fun shc => shc.Valid tx nIn amount .witnessV0 txdata) {} _
            (realCostChecker_refines tx nIn amount txdata .witnessV0)
            (SigHashCache.empty_valid tx nIn amount .witnessV0 txdata)
      · rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · split
      · rfl
      · split
        · rfl
        · rcases witness.reverse with _ | ⟨a, r0⟩
          · rfl
          · cases r0 with
            | nil =>
              simp only [Bind.bind, Pure.pure, costM_withTempAlloc_val]
              have hsch := (realCostChecker_refines tx nIn amount txdata .taproot).2.2.2.2.2 a program
                { annexInit := true, annexPresent := false }
              rw [hsch]
              cases (realTransactionChecker tx nIn amount txdata).checkSchnorr a program .taproot
                { annexInit := true, annexPresent := false } <;> rfl
            | cons b r1 =>
              dsimp only
              cases (!a.isEmpty && (a.getD 0 0 == 0x50))
              case' false => simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
              case' true =>
                simp only [↓reduceIte, Bind.bind, Pure.pure]
                cases r1
                case nil =>
                  simp only [costM_withTempAlloc_val]
                  have hsch := (realCostChecker_refines tx nIn amount txdata .taproot).2.2.2.2.2 b program
                    { annexInit := true, annexPresent := true, annexHash := sha256 (serBytes a) }
                  rw [hsch]
                  cases (realTransactionChecker tx nIn amount txdata).checkSchnorr b program .taproot
                    { annexInit := true, annexPresent := true, annexHash := sha256 (serBytes a) } <;> rfl
                case' cons script restStack => dsimp only
              all_goals
                split
                · rfl
                · dsimp only
                  have htc : ∀ ctrl sc c1,
                      ((realCostChecker tx nIn amount txdata).verifyTaprootCommitment ctrl program
                        (computeTapleafHash (ctrl.getD 0 0 &&& 0xfe) sc) c1).1 =
                      (realTransactionChecker tx nIn amount txdata).verifyTaprootCommitment ctrl program
                        (computeTapleafHash (ctrl.getD 0 0 &&& 0xfe) sc) := fun _ _ _ => rfl
                  rw [htc]
                  split
                  · rfl
                  · split
                    · simp only [costM_withTempAlloc_val]
                      exact executeWitnessScriptCost_val_eq _ _ flags .tapscript
                        (realCostChecker tx nIn amount txdata) (realTransactionChecker tx nIn amount txdata)
                        (fun shc => shc.Valid tx nIn amount .tapscript txdata) _ _
                        (realCostChecker_refines tx nIn amount txdata .tapscript)
                        (SigHashCache.empty_valid tx nIn amount .tapscript txdata)
                    · split <;> rfl
    · split
      · rfl
      · split <;> rfl

theorem verifyWitnessStep1Cost_val_eq (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) (stack1 : List (List UInt8)) (flags : VerifyFlags) (c : Cost) :
    (verifyWitnessStep1Cost scriptSig scriptPubKey witness stack1 flags
      (realCostChecker tx nIn amount txdata) c).1 =
    (if flags.witness then
      match isWitnessProgram scriptPubKey with
      | some (wv, wp) =>
        if !scriptSig.isEmpty then .error .witnessMalleated
        else do
          verifyWitnessProgram witness wv wp flags (realTransactionChecker tx nIn amount txdata) false
          .ok (true, stack1.take 1)
      | none => .ok (false, stack1)
    else .ok (false, stack1)) := by
  unfold verifyWitnessStep1Cost
  cases flags.witness with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    rcases isWitnessProgram scriptPubKey with _ | ⟨wv, wp⟩ <;> try rfl
    cases !scriptSig.isEmpty with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind,
        verifyWitnessProgramCost_val_eq]
      cases verifyWitnessProgram witness wv wp flags (realTransactionChecker tx nIn amount txdata) false <;> rfl

theorem verifyWitnessStep2Cost_val_eq (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) (stackCopy stack2 : List (List UInt8)) (hadWitness1 : Bool)
    (flags : VerifyFlags) (shc1 : SigHashCache) (c : Cost)
    (hshc : shc1.Valid tx nIn amount .base txdata) :
    (verifyWitnessStep2Cost scriptSig scriptPubKey witness stackCopy stack2 hadWitness1 flags
      (realCostChecker tx nIn amount txdata) shc1 c).1 =
    (if flags.p2sh && isPayToScriptHash scriptPubKey then
      if !isPushOnly scriptSig then .error .sigPushOnly
      else
        match stackCopy with
        | [] => .error .evalFalse
        | pubKey2 :: restCopy => do
          let (stackP2sh, _) ← evalScript restCopy pubKey2 flags (realTransactionChecker tx nIn amount txdata) .base {}
          match stackP2sh with
          | [] => .error .evalFalse
          | top2 :: _ =>
            if !castToBool top2 then .error .evalFalse
            else if flags.witness then
              match isWitnessProgram pubKey2 with
              | some (wv, wp) =>
                if scriptSig != scriptPush pubKey2 then .error .witnessMalleatedP2SH
                else do
                  verifyWitnessProgram witness wv wp flags (realTransactionChecker tx nIn amount txdata) true
                  .ok (true, stackP2sh.take 1)
              | none => .ok (hadWitness1, stackP2sh)
            else .ok (hadWitness1, stackP2sh)
    else .ok (hadWitness1, stack2)) := by
  unfold verifyWitnessStep2Cost
  cases (flags.p2sh && isPayToScriptHash scriptPubKey) with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    cases !isPushOnly scriptSig with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases stackCopy with _ | ⟨pubKey2, restCopy⟩ <;> try rfl
      simp only [costM_withTempAlloc_val, Bind.bind, Except.bind]
      let c' := (alloc (stackBytes stack2 + 24 + pubKey2.length) c).2
      have he2 := evalScriptCost_val_eq restCopy pubKey2 flags
        (realCostChecker tx nIn amount txdata) (realTransactionChecker tx nIn amount txdata)
        (fun shc => shc.Valid tx nIn amount .base txdata) .base {} shc1 c'
        (realCostChecker_refines tx nIn amount txdata .base) hshc
      cases hr2 : (evalScriptCost restCopy pubKey2 flags (realCostChecker tx nIn amount txdata) .base {} shc1 c').1 with
      | error e => rw [hr2] at he2; dsimp only [c'] at he2; rw [he2]; rfl
      | ok p2 =>
        rcases p2 with ⟨stackP2sh, ed2, shc2⟩
        rw [hr2] at he2; dsimp only [c'] at he2; rw [he2.1]
        rcases stackP2sh with _ | ⟨top2, rtop2⟩ <;> try rfl
        dsimp only
        cases !castToBool top2 with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases flags.witness with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rcases isWitnessProgram pubKey2 with _ | ⟨wv2, prog2⟩ <;> try rfl
            dsimp only
            cases (scriptSig != scriptPush pubKey2) with
            | true => rfl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, verifyWitnessProgramCost_val_eq]
              cases verifyWitnessProgram witness wv2 prog2 flags (realTransactionChecker tx nIn amount txdata) true <;> rfl

private def verifyStep1Pure (scriptSig scriptPubKey : List UInt8)
    (witness stack1 : List (List UInt8)) (flags : VerifyFlags) (ch : Checker) :
    Except ScriptError (Bool × List (List UInt8)) :=
  if flags.witness then
    match isWitnessProgram scriptPubKey with
    | some (wv, wp) =>
      if !scriptSig.isEmpty then .error .witnessMalleated
      else do
        verifyWitnessProgram witness wv wp flags ch false
        .ok (true, stack1.take 1)
    | none => .ok (false, stack1)
  else .ok (false, stack1)

private def verifyStep2Pure (scriptSig scriptPubKey : List UInt8)
    (witness stackCopy stack2 : List (List UInt8)) (hadWitness1 : Bool)
    (flags : VerifyFlags) (ch : Checker) :
    Except ScriptError (Bool × List (List UInt8)) :=
  if flags.p2sh && isPayToScriptHash scriptPubKey then
    if !isPushOnly scriptSig then .error .sigPushOnly
    else
      match stackCopy with
      | [] => .error .evalFalse
      | pubKey2 :: restCopy => do
        let (stackP2sh, _) ← evalScript restCopy pubKey2 flags ch .base {}
        match stackP2sh with
        | [] => .error .evalFalse
        | top2 :: _ =>
          if !castToBool top2 then .error .evalFalse
          else if flags.witness then
            match isWitnessProgram pubKey2 with
            | some (wv, wp) =>
              if scriptSig != scriptPush pubKey2 then .error .witnessMalleatedP2SH
              else do
                verifyWitnessProgram witness wv wp flags ch true
                .ok (true, stackP2sh.take 1)
            | none => .ok (hadWitness1, stackP2sh)
          else .ok (hadWitness1, stackP2sh)
  else .ok (hadWitness1, stack2)

private theorem verifyScript_steps_eq (scriptSig scriptPubKey : List UInt8)
    (witness stack0 stack1 : List (List UInt8)) (flags : VerifyFlags) (ch : Checker) :
    (do
      let (hadWitness1, stack2) ←
        if flags.witness then
          match isWitnessProgram scriptPubKey with
          | some (wv, wp) =>
            if !scriptSig.isEmpty then .error .witnessMalleated
            else do
              verifyWitnessProgram witness wv wp flags ch false
              .ok (true, stack1.take 1)
          | none => .ok (false, stack1)
        else .ok (false, stack1)
      let (hadWitness2, stack3) ←
        if flags.p2sh && isPayToScriptHash scriptPubKey then
          if !isPushOnly scriptSig then .error .sigPushOnly
          else
            match stack0 with
            | [] => .error .evalFalse
            | pubKey2 :: restCopy => do
              let (stackP2sh, _) ← evalScript restCopy pubKey2 flags ch .base {}
              match stackP2sh with
              | [] => .error .evalFalse
              | top2 :: _ =>
                if !castToBool top2 then .error .evalFalse
              if flags.witness then
                match isWitnessProgram pubKey2 with
                | some (wv, wp) =>
                  if scriptSig != scriptPush pubKey2 then .error .witnessMalleatedP2SH
                  else do
                    verifyWitnessProgram witness wv wp flags ch true
                    .ok (true, stackP2sh.take 1)
                | none => .ok (hadWitness1, stackP2sh)
              else .ok (hadWitness1, stackP2sh)
        else .ok (hadWitness1, stack2)
      if flags.cleanStack && stack3.length != 1 then .error .cleanStack
      if flags.witness && !hadWitness2 && !witness.isEmpty then .error .witnessUnexpected
      .ok ()) =
    (Except.bind (verifyStep1Pure scriptSig scriptPubKey witness stack1 flags ch) fun (hadWitness1, stack2) =>
      Except.bind (verifyStep2Pure scriptSig scriptPubKey witness stack0 stack2 hadWitness1 flags ch) fun (hadWitness2, stack3) =>
        if flags.cleanStack && stack3.length != 1 then .error .cleanStack
        else if flags.witness && !hadWitness2 && !witness.isEmpty then .error .witnessUnexpected
        else .ok ()) := by
  unfold verifyStep1Pure verifyStep2Pure
  repeat (first | rfl | simp only [Bind.bind, Except.bind] | split)

theorem verifyScriptRealCost_val_eq (tx : Tx) (nIn : Nat) (amount : Int64)
    (txdata : Option PrecomputedTxData) (scriptSig scriptPubKey : List UInt8)
    (witness : List (List UInt8)) (flags : VerifyFlags) (c : Cost) :
    (verifyScriptRealCost tx nIn amount txdata scriptSig scriptPubKey witness flags c).1 =
      verifyScriptReal tx nIn amount txdata scriptSig scriptPubKey witness flags := by
  unfold verifyScriptRealCost verifyScriptReal verifyScriptCost verifyScript
  cases (flags.sigPushOnly && !isPushOnly scriptSig) with
  | true => simp [Bind.bind, Except.bind]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    have href := realCostChecker_refines tx nIn amount txdata .base
    have he0 := evalScriptCost_val_eq [] scriptSig flags
      (realCostChecker tx nIn amount txdata) (realTransactionChecker tx nIn amount txdata)
      (fun shc => shc.Valid tx nIn amount .base txdata) .base {} SigHashCache.empty c href
      (SigHashCache.empty_valid tx nIn amount .base txdata)
    cases hr0 : (evalScriptCost [] scriptSig flags (realCostChecker tx nIn amount txdata) .base {} SigHashCache.empty c).1 with
    | error e => rw [hr0] at he0; rw [he0]; rfl
    | ok p0 =>
      rcases p0 with ⟨stack0, ed0, shc0⟩
      rw [hr0] at he0; rw [he0.1]; dsimp only
      let c1 := (evalScriptCost [] scriptSig flags (realCostChecker tx nIn amount txdata) .base {} SigHashCache.empty c).2
      let copyBytes := if flags.p2sh then stackBytes stack0 else 0
      let c1a := (alloc copyBytes c1).2
      have he1 := evalScriptCost_val_eq stack0 scriptPubKey flags
        (realCostChecker tx nIn amount txdata) (realTransactionChecker tx nIn amount txdata)
        (fun shc => shc.Valid tx nIn amount .base txdata) .base {} shc0 c1a href he0.2
      simp only [costM_withTempAlloc_val]
      cases hr1 : (evalScriptCost stack0 scriptPubKey flags (realCostChecker tx nIn amount txdata) .base {} shc0 c1a).1 with
      | error e => rw [hr1] at he1; dsimp only [c1a, copyBytes, c1] at he1; rw [he1]; rfl
      | ok p1 =>
        rcases p1 with ⟨stack1, ed1, shc1⟩
        rw [hr1] at he1; dsimp only [c1a, copyBytes, c1] at he1; rw [he1.1]
        rcases stack1 with _ | ⟨top, rtop⟩ <;> try rfl
        dsimp only
        cases !castToBool top with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Eq.trans ?_ (verifyScript_steps_eq scriptSig scriptPubKey witness stack0 (top :: rtop) flags (realTransactionChecker tx nIn amount txdata)).symm
          let c2 := (withTempAlloc copyBytes (evalScriptCost stack0 scriptPubKey flags (realCostChecker tx nIn amount txdata) .base {} shc0) c1).2
          have hw1 : (verifyWitnessStep1Cost scriptSig scriptPubKey witness (top :: rtop) flags (realCostChecker tx nIn amount txdata) c2).1 =
              verifyStep1Pure scriptSig scriptPubKey witness (top :: rtop) flags (realTransactionChecker tx nIn amount txdata) :=
            verifyWitnessStep1Cost_val_eq tx nIn amount txdata scriptSig scriptPubKey witness (top :: rtop) flags c2
          dsimp only [c2, copyBytes, c1] at hw1 ⊢
          rw [← hw1]
          cases (verifyWitnessStep1Cost scriptSig scriptPubKey witness (top :: rtop) flags (realCostChecker tx nIn amount txdata) c2).1 with
          | error e => rfl
          | ok pw1 =>
            rcases pw1 with ⟨hadWitness1, stack2⟩
            dsimp only
            let c3 := (verifyWitnessStep1Cost scriptSig scriptPubKey witness (top :: rtop) flags (realCostChecker tx nIn amount txdata) c2).2
            have hw2 : (verifyWitnessStep2Cost scriptSig scriptPubKey witness stack0 stack2 hadWitness1 flags (realCostChecker tx nIn amount txdata) shc1 c3).1 =
                verifyStep2Pure scriptSig scriptPubKey witness stack0 stack2 hadWitness1 flags (realTransactionChecker tx nIn amount txdata) :=
              verifyWitnessStep2Cost_val_eq tx nIn amount txdata scriptSig scriptPubKey witness stack0 stack2 hadWitness1 flags shc1 c3 he1.2
            dsimp only [c3, c2, copyBytes, c1] at hw2 ⊢
            simp only [Except.bind]
            rw [← hw2]
            cases (verifyWitnessStep2Cost scriptSig scriptPubKey witness stack0 stack2 hadWitness1 flags (realCostChecker tx nIn amount txdata) shc1 c3).1 with
            | error e => rfl
            | ok pw2 =>
              rcases pw2 with ⟨hadWitness2, stack3⟩
              dsimp only
              split
              · rfl
              · split <;> rfl

end ScriptCost
