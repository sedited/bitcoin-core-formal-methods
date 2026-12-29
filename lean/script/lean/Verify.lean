import Common.Bytes
import Ripemd160Sha1
import ScriptNum
import Timelock
import SigHash
import Secp256k1

namespace Verify

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1

inductive ScriptError where
  | ok
  | unknownError
  | evalFalse
  | opReturn
  | scriptNum
  | scriptSize
  | pushSize
  | opCount
  | stackSize
  | sigCount
  | pubkeyCount
  | verify
  | equalVerify
  | checkMultisigVerify
  | checkSigVerify
  | numEqualVerify
  | badOpcode
  | disabledOpcode
  | invalidStackOperation
  | invalidAltstackOperation
  | unbalancedConditional
  | negativeLocktime
  | unsatisfiedLocktime
  | sigHashType
  | sigDer
  | minimalData
  | sigPushOnly
  | sigHighS
  | sigNullDummy
  | pubkeyType
  | cleanStack
  | minimalIf
  | sigNullFail
  | discourageUpgradableNops
  | discourageUpgradableWitnessProgram
  | discourageUpgradableTaprootVersion
  | discourageOpSuccess
  | discourageUpgradablePubkeyType
  | witnessProgramWrongLength
  | witnessProgramWitnessEmpty
  | witnessProgramMismatch
  | witnessMalleated
  | witnessMalleatedP2SH
  | witnessUnexpected
  | witnessPubkeyType
  | schnorrSigSize
  | schnorrSigHashType
  | schnorrSig
  | taprootWrongControlSize
  | tapscriptValidationWeight
  | tapscriptCheckMultisig
  | tapscriptMinimalIf
  | tapscriptEmptyPubkey
  | opCodeSeparator
  | sigFindAndDelete
  deriving DecidableEq, Repr

def ScriptError.toNat : ScriptError → Nat
  | .ok => 0
  | .unknownError => 1
  | .evalFalse => 2
  | .opReturn => 3
  | .scriptNum => 4
  | .scriptSize => 5
  | .pushSize => 6
  | .opCount => 7
  | .stackSize => 8
  | .sigCount => 9
  | .pubkeyCount => 10
  | .verify => 11
  | .equalVerify => 12
  | .checkMultisigVerify => 13
  | .checkSigVerify => 14
  | .numEqualVerify => 15
  | .badOpcode => 16
  | .disabledOpcode => 17
  | .invalidStackOperation => 18
  | .invalidAltstackOperation => 19
  | .unbalancedConditional => 20
  | .negativeLocktime => 21
  | .unsatisfiedLocktime => 22
  | .sigHashType => 23
  | .sigDer => 24
  | .minimalData => 25
  | .sigPushOnly => 26
  | .sigHighS => 27
  | .sigNullDummy => 28
  | .pubkeyType => 29
  | .cleanStack => 30
  | .minimalIf => 31
  | .sigNullFail => 32
  | .discourageUpgradableNops => 33
  | .discourageUpgradableWitnessProgram => 34
  | .discourageUpgradableTaprootVersion => 35
  | .discourageOpSuccess => 36
  | .discourageUpgradablePubkeyType => 37
  | .witnessProgramWrongLength => 38
  | .witnessProgramWitnessEmpty => 39
  | .witnessProgramMismatch => 40
  | .witnessMalleated => 41
  | .witnessMalleatedP2SH => 42
  | .witnessUnexpected => 43
  | .witnessPubkeyType => 44
  | .schnorrSigSize => 45
  | .schnorrSigHashType => 46
  | .schnorrSig => 47
  | .taprootWrongControlSize => 48
  | .tapscriptValidationWeight => 49
  | .tapscriptCheckMultisig => 50
  | .tapscriptMinimalIf => 51
  | .tapscriptEmptyPubkey => 52
  | .opCodeSeparator => 53
  | .sigFindAndDelete => 54

structure VerifyFlags where
  p2sh : Bool := false
  strictEnc : Bool := false
  derSig : Bool := false
  lowS : Bool := false
  nullDummy : Bool := false
  sigPushOnly : Bool := false
  minimalData : Bool := false
  discourageUpgradableNops : Bool := false
  cleanStack : Bool := false
  checkLockTimeVerify : Bool := false
  checkSequenceVerify : Bool := false
  witness : Bool := false
  discourageUpgradableWitnessProgram : Bool := false
  minimalIf : Bool := false
  nullFail : Bool := false
  witnessPubKeyType : Bool := false
  constScriptCode : Bool := false
  taproot : Bool := false
  discourageUpgradableTaprootVersion : Bool := false
  discourageOpSuccess : Bool := false
  discourageUpgradablePubKeyType : Bool := false
  deriving DecidableEq, Repr

def VerifyFlags.ofUInt64 (x : UInt64) : VerifyFlags :=
  let bit (k : UInt64) : Bool := (x &&& (1 <<< k)) != 0
  { p2sh := bit 0
    strictEnc := bit 1
    derSig := bit 2
    lowS := bit 3
    nullDummy := bit 4
    sigPushOnly := bit 5
    minimalData := bit 6
    discourageUpgradableNops := bit 7
    cleanStack := bit 8
    checkLockTimeVerify := bit 9
    checkSequenceVerify := bit 10
    witness := bit 11
    discourageUpgradableWitnessProgram := bit 12
    minimalIf := bit 13
    nullFail := bit 14
    witnessPubKeyType := bit 15
    constScriptCode := bit 16
    taproot := bit 17
    discourageUpgradableTaprootVersion := bit 18
    discourageOpSuccess := bit 19
    discourageUpgradablePubKeyType := bit 20 }

def VerifyFlags.Subset (f1 f2 : VerifyFlags) : Prop :=
  (f1.p2sh = true → f2.p2sh = true) ∧
  (f1.strictEnc = true → f2.strictEnc = true) ∧
  (f1.derSig = true → f2.derSig = true) ∧
  (f1.lowS = true → f2.lowS = true) ∧
  (f1.nullDummy = true → f2.nullDummy = true) ∧
  (f1.sigPushOnly = true → f2.sigPushOnly = true) ∧
  (f1.minimalData = true → f2.minimalData = true) ∧
  (f1.discourageUpgradableNops = true → f2.discourageUpgradableNops = true) ∧
  (f1.cleanStack = true → f2.cleanStack = true) ∧
  (f1.checkLockTimeVerify = true → f2.checkLockTimeVerify = true) ∧
  (f1.checkSequenceVerify = true → f2.checkSequenceVerify = true) ∧
  (f1.witness = true → f2.witness = true) ∧
  (f1.discourageUpgradableWitnessProgram = true → f2.discourageUpgradableWitnessProgram = true) ∧
  (f1.minimalIf = true → f2.minimalIf = true) ∧
  (f1.nullFail = true → f2.nullFail = true) ∧
  (f1.witnessPubKeyType = true → f2.witnessPubKeyType = true) ∧
  (f1.constScriptCode = true → f2.constScriptCode = true) ∧
  (f1.taproot = true → f2.taproot = true) ∧
  (f1.discourageUpgradableTaprootVersion = true → f2.discourageUpgradableTaprootVersion = true) ∧
  (f1.discourageOpSuccess = true → f2.discourageOpSuccess = true) ∧
  (f1.discourageUpgradablePubKeyType = true → f2.discourageUpgradablePubKeyType = true)

def VerifyFlags.Valid (f : VerifyFlags) : Prop :=
  (f.witness = true → f.p2sh = true) ∧
  (f.cleanStack = true → f.p2sh = true ∧ f.witness = true)

structure ConditionStack where
  stackSize : Nat := 0
  firstFalsePos : Option Nat := none
  deriving DecidableEq, Repr

def ConditionStack.empty (c : ConditionStack) : Bool := c.stackSize == 0

def ConditionStack.allTrue (c : ConditionStack) : Bool := c.firstFalsePos.isNone

def ConditionStack.pushBack (c : ConditionStack) (f : Bool) : ConditionStack :=
  let ff :=
    match c.firstFalsePos with
    | none => if !f then some c.stackSize else none
    | some p => some p
  ⟨c.stackSize + 1, ff⟩

def ConditionStack.popBack (c : ConditionStack) : ConditionStack :=
  let sz := c.stackSize - 1
  let ff :=
    match c.firstFalsePos with
    | some p => if p == sz then none else some p
    | none => none
  ⟨sz, ff⟩

def ConditionStack.toggleTop (c : ConditionStack) : ConditionStack :=
  let ff :=
    match c.firstFalsePos with
    | none => some (c.stackSize - 1)
    | some p => if p == c.stackSize - 1 then none else some p
  ⟨c.stackSize, ff⟩

def firstFalseOfList : List Bool → Option Nat
  | [] => none
  | false :: _ => some 0
  | true :: rest => (firstFalseOfList rest).map (· + 1)

def modelToCondStack (l : List Bool) : ConditionStack :=
  ⟨l.length, firstFalseOfList l⟩

theorem firstFalseOfList_lt (l : List Bool) (p : Nat) (h : firstFalseOfList l = some p) : p < l.length := by
  induction l generalizing p with
  | nil => cases h
  | cons b r ih =>
    cases b
    · simp [firstFalseOfList] at h; subst h; simp
    · simp only [firstFalseOfList, Option.map_eq_some_iff] at h
      rcases h with ⟨q, hq, rfl⟩
      have := ih q hq
      simp; omega

theorem firstFalseOfList_none_iff (l : List Bool) :
    firstFalseOfList l = none ↔ l.all id = true := by
  induction l with
  | nil => simp [firstFalseOfList]
  | cons b r ih =>
    cases b <;> simp [firstFalseOfList, ih]

theorem firstFalseOfList_append_singleton (l : List Bool) (f : Bool) :
    firstFalseOfList (l ++ [f]) =
      match firstFalseOfList l with
      | none => if !f then some l.length else none
      | some p => some p := by
  induction l with
  | nil => cases f <;> simp [firstFalseOfList]
  | cons b r ih =>
    cases b
    · simp [firstFalseOfList]
    · simp only [List.cons_append, firstFalseOfList, ih]
      cases firstFalseOfList r with
      | none => cases f <;> simp
      | some p => simp

theorem conditionStack_push_equiv (l : List Bool) (f : Bool) :
    (modelToCondStack l).pushBack f = modelToCondStack (l ++ [f]) := by
  simp [modelToCondStack, ConditionStack.pushBack, firstFalseOfList_append_singleton]

theorem conditionStack_pop_equiv (l : List Bool) (f : Bool) :
    (modelToCondStack (l ++ [f])).popBack = modelToCondStack l := by
  simp only [modelToCondStack, ConditionStack.popBack, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, firstFalseOfList_append_singleton]
  cases hf : firstFalseOfList l with
  | none =>
    cases f <;> simp
  | some p =>
    have hlt := firstFalseOfList_lt l p hf
    have hne : (p == l.length) = false := by simp; omega
    simp [hne]

theorem conditionStack_toggle_equiv (l : List Bool) (f : Bool) :
    (modelToCondStack (l ++ [f])).toggleTop = modelToCondStack (l ++ [!f]) := by
  simp only [modelToCondStack, ConditionStack.toggleTop, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, firstFalseOfList_append_singleton]
  cases hf : firstFalseOfList l with
  | none =>
    cases f <;> simp
  | some p =>
    have hlt := firstFalseOfList_lt l p hf
    have hne : (p == l.length) = false := by simp; omega
    simp [hne]

theorem conditionStack_empty_iff (l : List Bool) :
    (modelToCondStack l).empty = l.isEmpty := by
  cases l <;> rfl

theorem conditionStack_allTrue_iff (l : List Bool) :
    (modelToCondStack l).allTrue = l.all id := by
  unfold modelToCondStack ConditionStack.allTrue
  cases hf : firstFalseOfList l with
  | none =>
    have h := (firstFalseOfList_none_iff l).mp hf
    simp [h]
  | some p =>
    have h : l.all id ≠ true := by
      intro ht
      have hn := (firstFalseOfList_none_iff l).mpr ht
      rw [hf] at hn
      cases hn
    cases ha : l.all id
    · rfl
    · exact absurd ha h

theorem conditionStack_push_nonempty (c : ConditionStack) (f : Bool) :
    (c.pushBack f).empty = false := by
  simp [ConditionStack.pushBack, ConditionStack.empty]

theorem conditionStack_allTrue_push_false (c : ConditionStack) :
    (c.pushBack false).allTrue = false := by
  unfold ConditionStack.pushBack ConditionStack.allTrue
  cases c.firstFalsePos <;> rfl

theorem conditionStack_allTrue_push_true (c : ConditionStack) :
    (c.pushBack true).allTrue = c.allTrue := by
  unfold ConditionStack.pushBack ConditionStack.allTrue
  cases c.firstFalsePos <;> rfl

structure Checker where
  checkECDSA : List UInt8 → List UInt8 → List UInt8 → SigVersion → Bool
  checkLowS : List UInt8 → Bool
  checkSchnorr : List UInt8 → List UInt8 → SigVersion → ExecData → Except ScriptError ExecData
  checkLockTime : Int → Bool
  checkSequence : Int → Bool
  verifyTaprootCommitment : List UInt8 → List UInt8 → List UInt8 → Bool

def isCompressedOrUncompressedPubKey (pk : List UInt8) : Bool :=
  if pk.length < 33 then false
  else
    let b0 := pk.getD 0 0
    if b0 == 0x04 then pk.length == 65
    else if b0 == 0x02 || b0 == 0x03 then pk.length == 33
    else false

def isCompressedPubKey (pk : List UInt8) : Bool :=
  pk.length == 33 && (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03)

def isValidSignatureEncoding (sig : List UInt8) : Bool :=
  if sig.length < 9 || sig.length > 73 then false
  else if sig.getD 0 0 != 0x30 then false
  else if (sig.getD 1 0).toNat != sig.length - 3 then false
  else
    let lenR := (sig.getD 3 0).toNat
    if 5 + lenR ≥ sig.length then false
    else
      let lenS := (sig.getD (5 + lenR) 0).toNat
      if lenR + lenS + 7 != sig.length then false
      else if sig.getD 2 0 != 0x02 then false
      else if lenR == 0 then false
      else if (sig.getD 4 0 &&& 0x80) != 0 then false
      else if lenR > 1 && sig.getD 4 0 == 0x00 && (sig.getD 5 0 &&& 0x80) == 0 then false
      else if sig.getD (lenR + 4) 0 != 0x02 then false
      else if lenS == 0 then false
      else if (sig.getD (lenR + 6) 0 &&& 0x80) != 0 then false
      else if lenS > 1 && sig.getD (lenR + 6) 0 == 0x00 && (sig.getD (lenR + 7) 0 &&& 0x80) == 0 then false
      else true

theorem isValidSignatureEncoding_length_bounds (sig : List UInt8)
    (h : isValidSignatureEncoding sig = true) :
    9 ≤ sig.length ∧ sig.length ≤ 73 := by
  unfold isValidSignatureEncoding at h
  by_cases hlt : sig.length < 9
  · simp [hlt] at h
  · by_cases hgt : sig.length > 73
    · simp [hgt] at h
    · omega

private theorem if_false_eq_true {c : Bool} {e : Bool}
    (h : (if c = true then false else e) = true) : c = false ∧ e = true := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

private theorem if_prop_false_eq_true {p : Prop} [Decidable p] {e : Bool}
    (h : (if p then false else e) = true) : ¬ p ∧ e = true := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; cases h
  · rw [ite_eq_right hp] at h; exact ⟨hp, h⟩

theorem isValidSignatureEncoding_compound_tag (sig : List UInt8)
    (h : isValidSignatureEncoding sig = true) :
    sig.getD 0 0 = 0x30 ∧ (sig.getD 1 0).toNat = sig.length - 3 := by
  unfold isValidSignatureEncoding at h
  have ⟨_, h⟩ := if_false_eq_true h
  have ⟨htag, h⟩ := if_false_eq_true h
  have ⟨hlen, _⟩ := if_false_eq_true h
  exact ⟨by simpa [bne] using htag, by simpa [bne] using hlen⟩

theorem isValidSignatureEncoding_rs_positive_and_nonneg (sig : List UInt8)
    (h : isValidSignatureEncoding sig = true) :
    let lenR := (sig.getD 3 0).toNat
    let lenS := (sig.getD (5 + lenR) 0).toNat
    lenR > 0 ∧ lenS > 0 ∧ lenR + lenS + 7 = sig.length ∧
    sig.getD 2 0 = 0x02 ∧ sig.getD (lenR + 4) 0 = 0x02 ∧
    (sig.getD 4 0 &&& 0x80) = 0 ∧ (sig.getD (lenR + 6) 0 &&& 0x80) = 0 := by
  unfold isValidSignatureEncoding at h
  have ⟨_, h⟩ := if_false_eq_true h
  have ⟨_, h⟩ := if_false_eq_true h
  have ⟨_, h⟩ := if_false_eq_true h
  have ⟨_, h⟩ := if_prop_false_eq_true h
  have ⟨hsum, h⟩ := if_false_eq_true h
  have ⟨hrtag, h⟩ := if_false_eq_true h
  have ⟨hrzero, h⟩ := if_false_eq_true h
  have ⟨hrneg, h⟩ := if_false_eq_true h
  have ⟨_, h⟩ := if_false_eq_true h
  have ⟨hstag, h⟩ := if_false_eq_true h
  have ⟨hszero, h⟩ := if_false_eq_true h
  have ⟨hsneg, _⟩ := if_false_eq_true h
  have hrpos : (sig.getD 3 0).toNat > 0 := by
    have hne : (sig.getD 3 0).toNat ≠ 0 := by simpa using hrzero
    omega
  have hspos : (sig.getD (5 + (sig.getD 3 0).toNat) 0).toNat > 0 := by
    have hne : (sig.getD (5 + (sig.getD 3 0).toNat) 0).toNat ≠ 0 := by simpa using hszero
    omega
  exact ⟨hrpos, hspos, by simpa [bne] using hsum, by simpa [bne] using hrtag,
    by simpa [bne] using hstag, by simpa [bne] using hrneg, by simpa [bne] using hsneg⟩

theorem isValidSignatureEncoding_minimal_example :
    isValidSignatureEncoding [0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x01] = true := by
  decide

def isDefinedHashtypeSignature (sig : List UInt8) : Bool :=
  match sig.getLast? with
  | none => false
  | some b =>
    let ht := b &&& (~~~0x80)
    1 ≤ ht.toNat && ht.toNat ≤ 3

def checkSignatureEncoding (sig : List UInt8) (flags : VerifyFlags) (checker : Checker) : Except ScriptError Unit :=
  if sig.isEmpty then .ok ()
  else if (flags.derSig || flags.lowS || flags.strictEnc) && !isValidSignatureEncoding sig then
    .error .sigDer
  else if flags.lowS && !checker.checkLowS (sig.dropLast) then
    .error .sigHighS
  else if flags.strictEnc && !isDefinedHashtypeSignature sig then
    .error .sigHashType
  else
    .ok ()

def checkPubKeyEncoding (pk : List UInt8) (flags : VerifyFlags) (sv : SigVersion) : Except ScriptError Unit :=
  if flags.strictEnc && !isCompressedOrUncompressedPubKey pk then
    .error .pubkeyType
  else if flags.witnessPubKeyType && sv == .witnessV0 && !isCompressedPubKey pk then
    .error .witnessPubkeyType
  else
    .ok ()

def evalChecksigPreTapscript (sig pk codeSub : List UInt8) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) : Except ScriptError Bool := do
  let scriptCode ←
    if sv == .base then
      let (found, sc') := findAndDelete codeSub (scriptPush sig)
      if found > 0 && flags.constScriptCode then .error .sigFindAndDelete
      else .ok sc'
    else .ok codeSub
  checkSignatureEncoding sig flags checker
  checkPubKeyEncoding pk flags sv
  let fSuccess := checker.checkECDSA sig pk scriptCode sv
  if !fSuccess && flags.nullFail && !sig.isEmpty then
    .error .sigNullFail
  else
    .ok fSuccess

def tapscriptWeightStep (sig : List UInt8) (execdata : ExecData) : Except ScriptError ExecData :=
  if !sig.isEmpty then
    let w' := execdata.validationWeightLeft - 50
    if w' < 0 then .error .tapscriptValidationWeight
    else .ok { execdata with validationWeightLeft := w' }
  else .ok execdata

def tapscriptSchnorrResult : Except ScriptError ExecData → Except ScriptError (Bool × ExecData)
  | .ok ed => .ok (true, ed)
  | .error .ok => .error .unknownError
  | .error e => .error e

def evalChecksigTapscript (sig pk : List UInt8) (execdata : ExecData) (flags : VerifyFlags)
    (checker : Checker) : Except ScriptError (Bool × ExecData) := do
  let success := !sig.isEmpty
  let execdata1 ← tapscriptWeightStep sig execdata
  if pk.isEmpty then
    .error .tapscriptEmptyPubkey
  else if pk.length == 32 then
    if success then
      tapscriptSchnorrResult (checker.checkSchnorr sig pk .tapscript execdata1)
    else
      .ok (false, execdata1)
  else
    if flags.discourageUpgradablePubKeyType then
      .error .discourageUpgradablePubkeyType
    else
      .ok (success, execdata1)

def evalChecksig (sig pk codeSub : List UInt8) (execdata : ExecData) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) : Except ScriptError (Bool × ExecData) :=
  match sv with
  | .tapscript => evalChecksigTapscript sig pk execdata flags checker
  | _ => do
    let b ← evalChecksigPreTapscript sig pk codeSub flags checker sv
    .ok (b, execdata)

def isDisabledOpcode (op : UInt8) : Bool :=
  op == 0x7e || op == 0x7f || op == 0x80 || op == 0x81 ||
  op == 0x83 || op == 0x84 || op == 0x85 || op == 0x86 ||
  op == 0x8d || op == 0x8e || op == 0x95 || op == 0x96 ||
  op == 0x97 || op == 0x98 || op == 0x99

def vchFalse : List UInt8 := []
def vchTrue : List UInt8 := [1]

def removeAt : Nat → List α → List α
  | _, [] => []
  | 0, _ :: xs => xs
  | n + 1, x :: xs => x :: removeAt n xs

def findAndDeleteSigs (sigs : List (List UInt8)) (sc : List UInt8) (flags : VerifyFlags)
    (sv : SigVersion) : Except ScriptError (List UInt8) :=
  match sigs with
  | [] => .ok sc
  | sig :: rest =>
    if sv == .base then
      let (found, sc') := findAndDelete sc (scriptPush sig)
      if found > 0 && flags.constScriptCode then .error .sigFindAndDelete
      else findAndDeleteSigs rest sc' flags sv
    else
      findAndDeleteSigs rest sc flags sv

def multisigLoop (sigs pks : List (List UInt8)) (scriptCode : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) : Except ScriptError Bool :=
  match sigs with
  | [] => .ok true
  | sig :: restSigs =>
    if sigs.length > pks.length then .ok false
    else
      match pks with
      | [] => .ok false
      | pk :: restPks => do
        checkSignatureEncoding sig flags checker
        checkPubKeyEncoding pk flags sv
        let fOk := checker.checkECDSA sig pk scriptCode sv
        if fOk then
          multisigLoop restSigs restPks scriptCode flags checker sv
        else
          if sigs.length > restPks.length then .ok false
          else multisigLoop (sig :: restSigs) restPks scriptCode flags checker sv

structure EvalState where
  stack : List (List UInt8)
  altstack : List (List UInt8)
  vfExec : ConditionStack
  pbegincodehash : List UInt8
  nOpCount : Nat
  opcodePos : UInt32
  execdata : ExecData
  deriving DecidableEq, Repr

def nextOpCount (sv : SigVersion) (op : UInt8) (nOpCount : Nat) : Except ScriptError Nat :=
  if sv == .base || sv == .witnessV0 then
    if op > 0x60 then
      if nOpCount + 1 > 201 then .error .opCount else .ok (nOpCount + 1)
    else .ok nOpCount
  else .ok nOpCount

def evalOneOpFlagFree (st0 : EvalState) (n : Nat) (rest : List UInt8) : Except ScriptError EvalState :=
  match n with
  | 0x61 => .ok st0
  | 0x67 =>
    if st0.vfExec.empty then .error .unbalancedConditional
    else .ok { st0 with vfExec := st0.vfExec.toggleTop }
  | 0x68 =>
    if st0.vfExec.empty then .error .unbalancedConditional
    else .ok { st0 with vfExec := st0.vfExec.popBack }
  | 0x69 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | top :: restStack =>
      if castToBool top then .ok { st0 with stack := restStack }
      else .error .verify
  | 0x6a => .error .opReturn
  | 0x6b =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | top :: restStack => .ok { st0 with stack := restStack, altstack := top :: st0.altstack }
  | 0x6c =>
    match st0.altstack with
    | [] => .error .invalidAltstackOperation
    | top :: restAlt => .ok { st0 with stack := top :: st0.stack, altstack := restAlt }
  | 0x6d =>
    match st0.stack with
    | _ :: _ :: r => .ok { st0 with stack := r }
    | _ => .error .invalidStackOperation
  | 0x6e =>
    match st0.stack with
    | x2 :: x1 :: r => .ok { st0 with stack := x2 :: x1 :: x2 :: x1 :: r }
    | _ => .error .invalidStackOperation
  | 0x6f =>
    match st0.stack with
    | x3 :: x2 :: x1 :: r => .ok { st0 with stack := x3 :: x2 :: x1 :: x3 :: x2 :: x1 :: r }
    | _ => .error .invalidStackOperation
  | 0x70 =>
    match st0.stack with
    | x4 :: x3 :: x2 :: x1 :: r => .ok { st0 with stack := x2 :: x1 :: x4 :: x3 :: x2 :: x1 :: r }
    | _ => .error .invalidStackOperation
  | 0x71 =>
    match st0.stack with
    | x6 :: x5 :: x4 :: x3 :: x2 :: x1 :: r => .ok { st0 with stack := x2 :: x1 :: x6 :: x5 :: x4 :: x3 :: r }
    | _ => .error .invalidStackOperation
  | 0x72 =>
    match st0.stack with
    | x4 :: x3 :: x2 :: x1 :: r => .ok { st0 with stack := x2 :: x1 :: x4 :: x3 :: r }
    | _ => .error .invalidStackOperation
  | 0x73 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r =>
      if castToBool x then .ok { st0 with stack := x :: x :: r }
      else .ok st0
  | 0x74 => .ok { st0 with stack := serialize st0.stack.length :: st0.stack }
  | 0x75 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | _ :: r => .ok { st0 with stack := r }
  | 0x76 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := x :: x :: r }
  | 0x77 =>
    match st0.stack with
    | x2 :: _ :: r => .ok { st0 with stack := x2 :: r }
    | _ => .error .invalidStackOperation
  | 0x78 =>
    match st0.stack with
    | x2 :: x1 :: r => .ok { st0 with stack := x1 :: x2 :: x1 :: r }
    | _ => .error .invalidStackOperation
  | 0x7b =>
    match st0.stack with
    | x3 :: x2 :: x1 :: r => .ok { st0 with stack := x1 :: x3 :: x2 :: r }
    | _ => .error .invalidStackOperation
  | 0x7c =>
    match st0.stack with
    | x2 :: x1 :: r => .ok { st0 with stack := x1 :: x2 :: r }
    | _ => .error .invalidStackOperation
  | 0x7d =>
    match st0.stack with
    | x2 :: x1 :: r => .ok { st0 with stack := x2 :: x1 :: x2 :: r }
    | _ => .error .invalidStackOperation
  | 0x82 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := serialize x.length :: x :: r }
  | 0x87 | 0x88 =>
    match st0.stack with
    | x2 :: x1 :: r =>
      let eq := x1 == x2
      if n == 0x88 then
        if eq then .ok { st0 with stack := r }
        else .error .equalVerify
      else
        .ok { st0 with stack := (if eq then vchTrue else vchFalse) :: r }
    | _ => .error .invalidStackOperation
  | 0xa6 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := ripemd160 x :: r }
  | 0xa7 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := sha1 x :: r }
  | 0xa8 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := sha256 x :: r }
  | 0xa9 =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := hash160 x :: r }
  | 0xaa =>
    match st0.stack with
    | [] => .error .invalidStackOperation
    | x :: r => .ok { st0 with stack := hash256 x :: r }
  | 0xab =>
    .ok { st0 with
      pbegincodehash := rest
      execdata := { st0.execdata with codeseparatorPos := st0.opcodePos } }
  | _ => .error .badOpcode

def isUpgradableNop (n : Nat) : Bool :=
  n == 0xb0 || n == 0xb3 || n == 0xb4 || n == 0xb5 || n == 0xb6 || n == 0xb7 || n == 0xb8 || n == 0xb9

def isUnaryNumOp (n : Nat) : Bool :=
  n == 0x8b || n == 0x8c || n == 0x8f || n == 0x90 || n == 0x91 || n == 0x92

def isBinaryNumOp (n : Nat) : Bool :=
  n == 0x93 || n == 0x94 || n == 0x9a || n == 0x9b || n == 0x9c || n == 0x9d ||
  n == 0x9e || n == 0x9f || n == 0xa0 || n == 0xa1 || n == 0xa2 || n == 0xa3 || n == 0xa4

def evalOneOpBody (st0 : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) : Except ScriptError EvalState := do
  let fExec := st0.vfExec.allTrue
  if fExec && op ≤ 0x4e then
    if flags.minimalData && !checkMinimalPush pushData op then
      .error .minimalData
    else
      .ok { st0 with stack := pushData :: st0.stack }
  else if fExec || (0x63 ≤ op && op ≤ 0x68) then
    let n := op.toNat
    if n == 0x4f then
      .ok { st0 with stack := [0x81] :: st0.stack }
    else if 0x51 ≤ n && n ≤ 0x60 then
      .ok { st0 with stack := [UInt8.ofNat (n - 0x50)] :: st0.stack }
    else if n == 0xb1 then
      if !flags.checkLockTimeVerify then .ok st0
      else
        match st0.stack with
        | [] => .error .invalidStackOperation
        | top :: _ =>
          match ScriptNum.decode top flags.minimalData 5 with
          | none => .error .scriptNum
          | some nLockTime =>
            if nLockTime < 0 then .error .negativeLocktime
            else if !checker.checkLockTime nLockTime then .error .unsatisfiedLocktime
            else .ok st0
    else if n == 0xb2 then
      if !flags.checkSequenceVerify then .ok st0
      else
        match st0.stack with
        | [] => .error .invalidStackOperation
        | top :: _ =>
          match ScriptNum.decode top flags.minimalData 5 with
          | none => .error .scriptNum
          | some nSequence =>
            if nSequence < 0 then .error .negativeLocktime
            else if Timelock.maskInt64 nSequence Timelock.SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat != 0 then .ok st0
            else if !checker.checkSequence nSequence then .error .unsatisfiedLocktime
            else .ok st0
    else if isUpgradableNop n then
      if flags.discourageUpgradableNops then .error .discourageUpgradableNops
      else .ok st0
    else if n == 0x63 || n == 0x64 then
      if fExec then
        match st0.stack with
        | [] => .error .invalidStackOperation
        | top :: restStack =>
          if sv == .tapscript && (top.length > 1 || (top.length == 1 && top.getD 0 0 != 1)) then
            .error .tapscriptMinimalIf
          else if sv == .witnessV0 && flags.minimalIf && (top.length > 1 || (top.length == 1 && top.getD 0 0 != 1)) then
            .error .minimalIf
          else
            let fv := castToBool top
            let fv' := if n == 0x64 then !fv else fv
            .ok { st0 with stack := restStack, vfExec := st0.vfExec.pushBack fv' }
      else
        .ok { st0 with vfExec := st0.vfExec.pushBack false }
    else if n == 0x79 || n == 0x7a then
      match st0.stack with
      | top :: r =>
        if r.isEmpty then .error .invalidStackOperation
        else
          match ScriptNum.decode top flags.minimalData 4 with
          | none => .error .scriptNum
          | some v =>
            let idx := ScriptNum.getInt v
            if idx < 0 || idx ≥ r.length then .error .invalidStackOperation
            else
              let k := idx.toNat
              let elem := r.getD k []
              let r' := if n == 0x7a then removeAt k r else r
              .ok { st0 with stack := elem :: r' }
      | [] => .error .invalidStackOperation
    else if isUnaryNumOp n then
      match st0.stack with
      | [] => .error .invalidStackOperation
      | x :: r =>
        match ScriptNum.decode x flags.minimalData 4 with
        | none => .error .scriptNum
        | some bn =>
          let out : Int :=
            match n with
            | 0x8b => bn + 1
            | 0x8c => bn - 1
            | 0x8f => -bn
            | 0x90 => if bn < 0 then -bn else bn
            | 0x91 => if bn == 0 then 1 else 0
            | _ => if bn != 0 then 1 else 0
          .ok { st0 with stack := serialize out :: r }
    else if isBinaryNumOp n then
      match st0.stack with
      | x2 :: x1 :: r =>
        match ScriptNum.decode x1 flags.minimalData 4, ScriptNum.decode x2 flags.minimalData 4 with
        | some bn1, some bn2 =>
          let out : Int :=
            match n with
            | 0x93 => bn1 + bn2
            | 0x94 => bn1 - bn2
            | 0x9a => if bn1 != 0 && bn2 != 0 then 1 else 0
            | 0x9b => if bn1 != 0 || bn2 != 0 then 1 else 0
            | 0x9c | 0x9d => if bn1 == bn2 then 1 else 0
            | 0x9e => if bn1 != bn2 then 1 else 0
            | 0x9f => if bn1 < bn2 then 1 else 0
            | 0xa0 => if bn1 > bn2 then 1 else 0
            | 0xa1 => if bn1 ≤ bn2 then 1 else 0
            | 0xa2 => if bn1 ≥ bn2 then 1 else 0
            | 0xa3 => if bn1 < bn2 then bn1 else bn2
            | _ => if bn1 > bn2 then bn1 else bn2
          if n == 0x9d then
            if out != 0 then .ok { st0 with stack := r }
            else .error .numEqualVerify
          else
            .ok { st0 with stack := serialize out :: r }
        | _, _ => .error .scriptNum
      | _ => .error .invalidStackOperation
    else if n == 0xa5 then
      match st0.stack with
      | x3 :: x2 :: x1 :: r =>
        match ScriptNum.decode x1 flags.minimalData 4,
              ScriptNum.decode x2 flags.minimalData 4,
              ScriptNum.decode x3 flags.minimalData 4 with
        | some bn1, some bn2, some bn3 =>
          let fv := bn2 ≤ bn1 && bn1 < bn3
          .ok { st0 with stack := (if fv then vchTrue else vchFalse) :: r }
        | _, _, _ => .error .scriptNum
      | _ => .error .invalidStackOperation
    else if n == 0xac || n == 0xad then
      match st0.stack with
      | pk :: sig :: r =>
        let (okSig, execdata') ← evalChecksig sig pk st0.pbegincodehash st0.execdata flags checker sv
        if n == 0xad then
          if okSig then .ok { st0 with stack := r, execdata := execdata' }
          else .error .checkSigVerify
        else
          .ok { st0 with stack := (if okSig then vchTrue else vchFalse) :: r, execdata := execdata' }
      | _ => .error .invalidStackOperation
    else if n == 0xba then
      if sv == .base || sv == .witnessV0 then .error .badOpcode
      else
        match st0.stack with
        | pk :: numBytes :: sig :: r =>
          match ScriptNum.decode numBytes flags.minimalData 4 with
          | none => .error .scriptNum
          | some num =>
            let (okSig, execdata') ← evalChecksig sig pk st0.pbegincodehash st0.execdata flags checker sv
            let out := serialize (num + (if okSig then 1 else 0))
            .ok { st0 with stack := out :: r, execdata := execdata' }
        | _ => .error .invalidStackOperation
    else if n == 0xae || n == 0xaf then
      if sv == .tapscript then .error .tapscriptCheckMultisig
      else
        match st0.stack with
        | [] => .error .invalidStackOperation
        | nKeysBytes :: r1 =>
          match ScriptNum.decode nKeysBytes flags.minimalData 4 with
          | none => .error .scriptNum
          | some nkInt =>
            if nkInt < 0 || nkInt > 20 then .error .pubkeyCount
            else
              let nkNat := (ScriptNum.getInt nkInt).toNat
              let nOpCount'' := st0.nOpCount + nkNat
              if nOpCount'' > 201 then .error .opCount
              else if r1.length < nkNat then .error .invalidStackOperation
              else
                let pks := r1.take nkNat
                let afterPks := r1.drop nkNat
                match afterPks with
                | [] => .error .invalidStackOperation
                | nSigsBytes :: r2 =>
                  match ScriptNum.decode nSigsBytes flags.minimalData 4 with
                  | none => .error .scriptNum
                  | some nsInt =>
                    if nsInt < 0 || nsInt > nkInt then .error .sigCount
                    else
                      let nsNat := (ScriptNum.getInt nsInt).toNat
                      if r2.length < nsNat + 1 then .error .invalidStackOperation
                      else
                        let sigs := r2.take nsNat
                        let afterSigs := r2.drop nsNat
                        let scriptCode ← findAndDeleteSigs sigs st0.pbegincodehash flags sv
                        let fSuccess ← multisigLoop sigs pks scriptCode flags checker sv
                        if !fSuccess && flags.nullFail && sigs.any (fun s => !s.isEmpty) then
                          .error .sigNullFail
                        else
                          match afterSigs with
                          | [] => .error .invalidStackOperation
                          | dummy :: finalRest =>
                            if flags.nullDummy && !dummy.isEmpty then .error .sigNullDummy
                            else if n == 0xaf then
                              if fSuccess then .ok { st0 with stack := finalRest, nOpCount := nOpCount'' }
                              else .error .checkMultisigVerify
                            else
                              .ok { st0 with stack := (if fSuccess then vchTrue else vchFalse) :: finalRest, nOpCount := nOpCount'' }
    else
      evalOneOpFlagFree st0 n rest
  else
    .ok st0
def evalOneOp (st : EvalState) (op : UInt8) (pushData rest : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) : Except ScriptError EvalState := do
  if pushData.length > 520 then
    .error .pushSize
  let nOpCount' ← nextOpCount sv op st.nOpCount
  if isDisabledOpcode op then
    .error .disabledOpcode
  if op == 0xab && sv == .base && flags.constScriptCode then
    .error .opCodeSeparator
  let st0 := { st with nOpCount := nOpCount' }
  let st1 ← evalOneOpBody st0 op pushData rest flags checker sv
  if st1.stack.length + st1.altstack.length > 1000 then
    .error .stackSize
  else
    .ok { st1 with opcodePos := st1.opcodePos + 1 }

def evalScriptLoop (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) : Except ScriptError EvalState :=
  if rem.isEmpty then .ok st
  else
    match h : getScriptOp rem with
    | .err _ => .error .badOpcode
    | .ok op pushData rest =>
      have _ := getScriptOp_rest_lt h
      match evalOneOp st op pushData rest flags checker sv with
      | .error e => .error e
      | .ok st' => evalScriptLoop rest st' flags checker sv
termination_by rem.length

def evalScript (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) (execdata : ExecData) :
    Except ScriptError (List (List UInt8) × ExecData) := do
  if (sv == .base || sv == .witnessV0) && script.length > 10000 then
    .error .scriptSize
  let ed0 := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }
  let st0 : EvalState :=
    { stack := stack
      altstack := []
      vfExec := ⟨0, none⟩
      pbegincodehash := script
      nOpCount := 0
      opcodePos := 0
      execdata := ed0 }
  let stEnd ← evalScriptLoop script st0 flags checker sv
  if !stEnd.vfExec.empty then
    .error .unbalancedConditional
  else
    .ok (stEnd.stack, stEnd.execdata)

def scanOpSuccessAux (s : List UInt8) : Option Bool :=
  if s.isEmpty then some false
  else
    match h : getScriptOp s with
    | .err _ => none
    | .ok op _ rest =>
      if isOpSuccess op then some true
      else
        have _ := getScriptOp_rest_lt h
        scanOpSuccessAux rest
termination_by s.length

def executeWitnessScript (stack : List (List UInt8)) (execScript : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (checker : Checker) (execdata : ExecData) :
    Except ScriptError Unit := do
  if sv == .tapscript then
    match scanOpSuccessAux execScript with
    | none => .error .badOpcode
    | some true =>
      if flags.discourageOpSuccess then .error .discourageOpSuccess
      else return ()
    | some false =>
      if stack.length > 1000 then .error .stackSize
  if stack.any (fun elem => elem.length > 520) then
    .error .pushSize
  let (stack', _) ← evalScript stack execScript flags checker sv execdata
  if stack'.length != 1 then
    .error .cleanStack
  match stack' with
  | [top] =>
    if !castToBool top then .error .evalFalse
    else .ok ()
  | _ => .error .cleanStack

def verifyWitnessProgram (witness : List (List UInt8)) (witVer : Nat) (program : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (isP2sh : Bool) : Except ScriptError Unit :=
  let stack := witness.reverse
  let execdata : ExecData := {}
  if witVer == 0 then
    if program.length == 32 then
      match stack with
      | [] => .error .witnessProgramWitnessEmpty
      | execScript :: restStack =>
        if sha256 execScript != program then .error .witnessProgramMismatch
        else executeWitnessScript restStack execScript flags .witnessV0 checker execdata
    else if program.length == 20 then
      if stack.length != 2 then .error .witnessProgramMismatch
      else
        let execScript := [0x76, 0xa9, 0x14] ++ program ++ [0x88, 0xac]
        executeWitnessScript stack execScript flags .witnessV0 checker execdata
    else
      .error .witnessProgramWrongLength
  else if witVer == 1 && program.length == 32 && !isP2sh then
    if !flags.taproot then .ok ()
    else if stack.isEmpty then .error .witnessProgramWitnessEmpty
    else
      let (stack1, execdata1) :=
        match stack with
        | annex :: b :: rest =>
          if !annex.isEmpty && annex.getD 0 0 == 0x50 then
            (b :: rest, { execdata with annexInit := true, annexPresent := true, annexHash := sha256 (serBytes annex) })
          else
            (stack, { execdata with annexInit := true, annexPresent := false })
        | _ => (stack, { execdata with annexInit := true, annexPresent := false })
      match stack1 with
      | [sig] =>
        match checker.checkSchnorr sig program .taproot execdata1 with
        | .ok _ => .ok ()
        | .error e => .error e
      | control :: script :: restStack =>
        if control.length < 33 || control.length > 33 + 32 * 128 || (control.length - 33) % 32 != 0 then
          .error .taprootWrongControlSize
        else
          let leafVer := control.getD 0 0 &&& 0xfe
          let tapleafHash := computeTapleafHash leafVer script
          if !checker.verifyTaprootCommitment control program tapleafHash then
            .error .witnessProgramMismatch
          else
            let execdata2 := { execdata1 with tapleafHashInit := true, tapleafHash := tapleafHash }
            if leafVer == 0xc0 then
              let execdata3 :=
                { execdata2 with
                  validationWeightLeftInit := true
                  validationWeightLeft := (witnessSerializeSize witness : Int) + 50 }
              executeWitnessScript restStack script flags .tapscript checker execdata3
            else if flags.discourageUpgradableTaprootVersion then
              .error .discourageUpgradableTaprootVersion
            else
              .ok ()
      | [] => .error .witnessProgramWitnessEmpty
  else if !isP2sh && isPayToAnchor witVer program then
    .ok ()
  else
    if flags.discourageUpgradableWitnessProgram then
      .error .discourageUpgradableWitnessProgram
    else
      .ok ()

def verifyScript (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (checker : Checker) : Except ScriptError Unit := do
  if flags.sigPushOnly && !isPushOnly scriptSig then
    .error .sigPushOnly
  let (stack0, _) ← evalScript [] scriptSig flags checker .base {}
  let stackCopy := stack0
  let (stack1, _) ← evalScript stack0 scriptPubKey flags checker .base {}
  match stack1 with
  | [] => .error .evalFalse
  | top :: _ =>
    if !castToBool top then .error .evalFalse
  let (hadWitness1, stack2) ←
    if flags.witness then
      match isWitnessProgram scriptPubKey with
      | some (wv, wp) =>
        if !scriptSig.isEmpty then .error .witnessMalleated
        else do
          verifyWitnessProgram witness wv wp flags checker false
          .ok (true, stack1.take 1)
      | none => .ok (false, stack1)
    else .ok (false, stack1)
  let (hadWitness2, stack3) ←
    if flags.p2sh && isPayToScriptHash scriptPubKey then
      if !isPushOnly scriptSig then .error .sigPushOnly
      else
        match stackCopy with
        | [] => .error .evalFalse
        | pubKey2 :: restCopy => do
          let (stackP2sh, _) ← evalScript restCopy pubKey2 flags checker .base {}
          match stackP2sh with
          | [] => .error .evalFalse
          | top2 :: _ =>
            if !castToBool top2 then .error .evalFalse
          if flags.witness then
            match isWitnessProgram pubKey2 with
            | some (wv, wp) =>
              if scriptSig != scriptPush pubKey2 then .error .witnessMalleatedP2SH
              else do
                verifyWitnessProgram witness wv wp flags checker true
                .ok (true, stackP2sh.take 1)
            | none => .ok (hadWitness1, stackP2sh)
          else .ok (hadWitness1, stackP2sh)
    else .ok (hadWitness1, stack2)
  if flags.cleanStack && stack3.length != 1 then
    .error .cleanStack
  if flags.witness && !hadWitness2 && !witness.isEmpty then
    .error .witnessUnexpected
  .ok ()

theorem decode_flag_mono {vch : List UInt8} {b1 b2 : Bool} {k : Nat} {v : Int}
    (hb : b1 = true → b2 = true) (h : ScriptNum.decode vch b2 k = some v) :
    ScriptNum.decode vch b1 k = some v := by
  cases b1
  · cases b2
    · exact h
    · exact ScriptNum.decode_minimal_mono vch k v h
  · rw [hb rfl] at h; exact h

theorem checkSignatureEncoding_mono {sig : List UInt8} {f1 f2 : VerifyFlags} {checker : Checker}
    (hsub : f1.Subset f2) (h : checkSignatureEncoding sig f2 checker = .ok ()) :
    checkSignatureEncoding sig f1 checker = .ok () := by
  unfold checkSignatureEncoding at h ⊢
  by_cases he : sig.isEmpty = true
  · simp [he]
  · have hef : sig.isEmpty = false := Bool.eq_false_iff.mpr he
    simp only [hef, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have h1 : f1.derSig = true → f2.derSig = true := hsub.2.2.1
    have h2 : f1.lowS = true → f2.lowS = true := hsub.2.2.2.1
    have h3 : f1.strictEnc = true → f2.strictEnc = true := hsub.2.1
    split at h
    · cases h
    · next hder2 =>
      split at h
      · cases h
      · next hlow2 =>
        split at h
        · cases h
        · next hstr2 =>
          have hder1 : ((f1.derSig || f1.lowS || f1.strictEnc) && !isValidSignatureEncoding sig) = false := by
            cases hv : isValidSignatureEncoding sig
            · cases hd1 : f1.derSig <;> cases hl1 : f1.lowS <;> cases hs1 : f1.strictEnc <;> simp_all
            · simp
          have hlow1 : (f1.lowS && !checker.checkLowS sig.dropLast) = false := by
            cases hl1 : f1.lowS <;> simp_all
          have hstr1 : (f1.strictEnc && !isDefinedHashtypeSignature sig) = false := by
            cases hs1 : f1.strictEnc <;> simp_all
          simp [hder1, hlow1, hstr1]

theorem checkPubKeyEncoding_mono {pk : List UInt8} {f1 f2 : VerifyFlags} {sv : SigVersion}
    (hsub : f1.Subset f2) (h : checkPubKeyEncoding pk f2 sv = .ok ()) :
    checkPubKeyEncoding pk f1 sv = .ok () := by
  unfold checkPubKeyEncoding at h ⊢
  have hs : f1.strictEnc = true → f2.strictEnc = true := hsub.2.1
  have hw : f1.witnessPubKeyType = true → f2.witnessPubKeyType = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  split at h
  · cases h
  · next h1 =>
    split at h
    · cases h
    · next h2 =>
      have ha : (f1.strictEnc && !isCompressedOrUncompressedPubKey pk) = false := by
        cases hc : f1.strictEnc <;> simp_all
      have hb : (f1.witnessPubKeyType && (sv == .witnessV0) && !isCompressedPubKey pk) = false := by
        cases hc : f1.witnessPubKeyType <;> simp_all
      simp [ha, hb]

theorem evalChecksigPreTapscript_mono {sig pk codeSub : List UInt8} {f1 f2 : VerifyFlags}
    {checker : Checker} {sv : SigVersion} {b : Bool}
    (hsub : f1.Subset f2)
    (h : evalChecksigPreTapscript sig pk codeSub f2 checker sv = .ok b) :
    evalChecksigPreTapscript sig pk codeSub f1 checker sv = .ok b := by
  unfold evalChecksigPreTapscript at h ⊢
  have hcs : f1.constScriptCode = true → f2.constScriptCode = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnf : f1.nullFail = true → f2.nullFail = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [Bind.bind, Except.bind] at h ⊢
  cases hsv : (sv == .base)
  · simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hs2 : checkSignatureEncoding sig f2 checker with
    | error e => simp [hs2] at h
    | ok _ =>
      have hs1 := checkSignatureEncoding_mono hsub hs2
      simp only [hs2] at h; simp only [hs1]
      cases hp2 : checkPubKeyEncoding pk f2 sv with
      | error e => simp [hp2] at h
      | ok _ =>
        have hp1 := checkPubKeyEncoding_mono hsub hp2
        simp only [hp2] at h; simp only [hp1]
        split at h
        · cases h
        · next hnf2 =>
          have hnf1 : (!checker.checkECDSA sig pk codeSub sv && f1.nullFail && !sig.isEmpty) = false := by
            cases hf1 : f1.nullFail <;> simp_all
          simp only [hnf1, Bool.false_eq_true, ↓reduceIte]
          exact h
  · simp only [hsv, ↓reduceIte] at h ⊢
    generalize hfd : findAndDelete codeSub (scriptPush sig) = fd at h ⊢
    split at h
    · cases h
    · next hfd2 =>
      have hfd1 : (decide (fd.1 > 0) && f1.constScriptCode) = false := by
        cases hc1 : f1.constScriptCode <;> simp_all
      simp only [hfd1, Bool.false_eq_true, ↓reduceIte]
      cases hs2 : checkSignatureEncoding sig f2 checker with
      | error e => simp [hs2] at h
      | ok _ =>
        have hs1 := checkSignatureEncoding_mono hsub hs2
        simp only [hs2] at h; simp only [hs1]
        cases hp2 : checkPubKeyEncoding pk f2 sv with
        | error e => simp [hp2] at h
        | ok _ =>
          have hp1 := checkPubKeyEncoding_mono hsub hp2
          simp only [hp2] at h; simp only [hp1]
          split at h
          · cases h
          · next hnf2 =>
            have hnf1 : (!checker.checkECDSA sig pk fd.2 sv && f1.nullFail && !sig.isEmpty) = false := by
              cases hf1 : f1.nullFail <;> simp_all
            simp only [hnf1, Bool.false_eq_true, ↓reduceIte]
            exact h

theorem evalChecksigTapscript_mono {sig pk : List UInt8} {ed ed' : ExecData} {f1 f2 : VerifyFlags}
    {checker : Checker} {b : Bool}
    (hsub : f1.Subset f2)
    (h : evalChecksigTapscript sig pk ed f2 checker = .ok (b, ed')) :
    evalChecksigTapscript sig pk ed f1 checker = .ok (b, ed') := by
  unfold evalChecksigTapscript at h ⊢
  have hdp : f1.discourageUpgradablePubKeyType = true → f2.discourageUpgradablePubKeyType = true :=
    hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  cases hstep : tapscriptWeightStep sig ed with
  | error e =>
    simp only [hstep, Bind.bind, Except.bind] at h
    cases h
  | ok ed1 =>
    simp only [hstep, Bind.bind, Except.bind] at h ⊢
    by_cases hne : pk.isEmpty = true
    · simp [hne] at h
    · have hnef : pk.isEmpty = false := Bool.eq_false_iff.mpr hne
      simp only [hnef, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases h32 : (pk.length == 32) = true
      · simp only [h32, ↓reduceIte] at h ⊢; exact h
      · have h32f : (pk.length == 32) = false := Bool.eq_false_iff.mpr h32
        simp only [h32f, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hd2 : f2.discourageUpgradablePubKeyType = true
        · simp [hd2] at h
        · have hd2f : f2.discourageUpgradablePubKeyType = false := Bool.eq_false_iff.mpr hd2
          have hd1 : f1.discourageUpgradablePubKeyType = false := by
            cases hc : f1.discourageUpgradablePubKeyType
            · rfl
            · exact absurd (hdp hc) hd2
          simp only [hd1, Bool.false_eq_true, ↓reduceIte]
          simp only [hd2f, Bool.false_eq_true, ↓reduceIte] at h
          exact h

theorem evalChecksig_mono {sig pk codeSub : List UInt8} {ed ed' : ExecData} {f1 f2 : VerifyFlags}
    {checker : Checker} {sv : SigVersion} {b : Bool}
    (hsub : f1.Subset f2)
    (h : evalChecksig sig pk codeSub ed f2 checker sv = .ok (b, ed')) :
    evalChecksig sig pk codeSub ed f1 checker sv = .ok (b, ed') := by
  unfold evalChecksig at h ⊢
  cases sv with
  | tapscript => exact evalChecksigTapscript_mono hsub h
  | base =>
    simp only [Bind.bind, Except.bind] at h ⊢
    cases hpre : evalChecksigPreTapscript sig pk codeSub f2 checker .base with
    | error e => simp [hpre] at h
    | ok b0 =>
      rw [evalChecksigPreTapscript_mono hsub hpre]
      simp only [hpre] at h; exact h
  | witnessV0 =>
    simp only [Bind.bind, Except.bind] at h ⊢
    cases hpre : evalChecksigPreTapscript sig pk codeSub f2 checker .witnessV0 with
    | error e => simp [hpre] at h
    | ok b0 =>
      rw [evalChecksigPreTapscript_mono hsub hpre]
      simp only [hpre] at h; exact h
  | taproot =>
    simp only [Bind.bind, Except.bind] at h ⊢
    cases hpre : evalChecksigPreTapscript sig pk codeSub f2 checker .taproot with
    | error e => simp [hpre] at h
    | ok b0 =>
      rw [evalChecksigPreTapscript_mono hsub hpre]
      simp only [hpre] at h; exact h

theorem findAndDeleteSigs_mono {sigs : List (List UInt8)} {sc sc' : List UInt8}
    {f1 f2 : VerifyFlags} {sv : SigVersion}
    (hsub : f1.Subset f2)
    (h : findAndDeleteSigs sigs sc f2 sv = .ok sc') :
    findAndDeleteSigs sigs sc f1 sv = .ok sc' := by
  have hcs : f1.constScriptCode = true → f2.constScriptCode = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  induction sigs generalizing sc with
  | nil => exact h
  | cons sig rest ih =>
    unfold findAndDeleteSigs at h ⊢
    by_cases hbase : (sv == .base) = true
    · simp only [hbase, ↓reduceIte] at h ⊢
      by_cases hfd2 : (decide ((findAndDelete sc (scriptPush sig)).1 > 0) && f2.constScriptCode) = true
      · simp [hfd2] at h
      · have hfd2f : (decide ((findAndDelete sc (scriptPush sig)).1 > 0) && f2.constScriptCode) = false :=
          Bool.eq_false_iff.mpr hfd2
        have hfd1 : (decide ((findAndDelete sc (scriptPush sig)).1 > 0) && f1.constScriptCode) = false := by
          cases hc : f1.constScriptCode <;> simp_all
        simp only [hfd1, Bool.false_eq_true, ↓reduceIte]
        simp only [hfd2f, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h
    · have hbasef : (sv == .base) = false := Bool.eq_false_iff.mpr hbase
      simp only [hbasef, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

theorem multisigLoop_mono {sigs pks : List (List UInt8)} {scriptCode : List UInt8}
    {f1 f2 : VerifyFlags} {checker : Checker} {sv : SigVersion} {b : Bool}
    (hsub : f1.Subset f2)
    (h : multisigLoop sigs pks scriptCode f2 checker sv = .ok b) :
    multisigLoop sigs pks scriptCode f1 checker sv = .ok b := by
  induction pks generalizing sigs with
  | nil =>
    cases sigs <;> exact h
  | cons pk restPks ih =>
    cases sigs with
    | nil => exact h
    | cons sig restSigs =>
      unfold multisigLoop at h ⊢
      by_cases hgt : (sig :: restSigs).length > (pk :: restPks).length
      · simp only [hgt, ↓reduceIte] at h ⊢; exact h
      · simp only [hgt, ↓reduceIte, Bind.bind, Except.bind] at h ⊢
        cases hs2 : checkSignatureEncoding sig f2 checker with
        | error e => simp [hs2] at h
        | ok _ =>
          rw [checkSignatureEncoding_mono hsub hs2]
          simp only [hs2] at h
          cases hp2 : checkPubKeyEncoding pk f2 sv with
          | error e => simp [hp2] at h
          | ok _ =>
            rw [checkPubKeyEncoding_mono hsub hp2]
            simp only [hp2] at h
            by_cases hok : checker.checkECDSA sig pk scriptCode sv = true
            · simp only [hok, ↓reduceIte] at h ⊢; exact ih h
            · have hokf : checker.checkECDSA sig pk scriptCode sv = false := Bool.eq_false_iff.mpr hok
              simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h ⊢
              by_cases hgt2 : (sig :: restSigs).length > restPks.length
              · simp only [hgt2, ↓reduceIte] at h ⊢; exact h
              · simp only [hgt2, ↓reduceIte] at h ⊢; exact ih h

set_option maxHeartbeats 600000 in
theorem evalOneOpBody_mono {st0 st1 : EvalState} {op : UInt8} {pushData rest : List UInt8}
    {f1 f2 : VerifyFlags} {checker : Checker} {sv : SigVersion}
    (hsub : f1.Subset f2)
    (h2 : evalOneOpBody st0 op pushData rest f2 checker sv = .ok st1) :
    evalOneOpBody st0 op pushData rest f1 checker sv = .ok st1 := by
  have hmin : f1.minimalData = true → f2.minimalData = true := hsub.2.2.2.2.2.2.1
  have hdnop : f1.discourageUpgradableNops = true → f2.discourageUpgradableNops = true := hsub.2.2.2.2.2.2.2.1
  have hcltv : f1.checkLockTimeVerify = true → f2.checkLockTimeVerify = true := hsub.2.2.2.2.2.2.2.2.2.1
  have hcsv : f1.checkSequenceVerify = true → f2.checkSequenceVerify = true := hsub.2.2.2.2.2.2.2.2.2.2.1
  have hmif : f1.minimalIf = true → f2.minimalIf = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnf : f1.nullFail = true → f2.nullFail = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hnd : f1.nullDummy = true → f2.nullDummy = true := hsub.2.2.2.2.1
  unfold evalOneOpBody at h2 ⊢
  dsimp only at h2 ⊢
  by_cases hpush : (st0.vfExec.allTrue && decide (op ≤ 0x4e)) = true
  · simp only [hpush, ↓reduceIte] at h2 ⊢
    split at h2
    · cases h2
    · next hm2 =>
      have hm1 : (f1.minimalData && !checkMinimalPush pushData op) = false := by
        cases hc : f1.minimalData <;> simp_all
      simp only [hm1, Bool.false_eq_true, ↓reduceIte]; exact h2
  · have hpushf : (st0.vfExec.allTrue && decide (op ≤ 0x4e)) = false := Bool.eq_false_iff.mpr hpush
    simp only [hpushf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
    by_cases hrun : (st0.vfExec.allTrue || (decide (0x63 ≤ op) && decide (op ≤ 0x68))) = true
    · simp only [hrun, ↓reduceIte] at h2 ⊢
      generalize hn : op.toNat = n at h2 ⊢
      by_cases h4f : (n == 0x4f) = true
      · simp only [h4f, ↓reduceIte] at h2 ⊢; exact h2
      · have h4ff := Bool.eq_false_iff.mpr h4f
        simp only [h4ff, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
        by_cases hsm : (decide (0x51 ≤ n) && decide (n ≤ 0x60)) = true
        · simp only [hsm, ↓reduceIte] at h2 ⊢; exact h2
        · have hsmf := Bool.eq_false_iff.mpr hsm
          simp only [hsmf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
          by_cases hb1 : (n == 0xb1) = true
          · simp only [hb1, ↓reduceIte] at h2 ⊢
            cases hc1 : f1.checkLockTimeVerify
            · cases hc2 : f2.checkLockTimeVerify
              · simp [hc2] at h2; simp [h2]
              · simp [hc2] at h2
                cases hst : st0.stack with
                | nil => simp [hst] at h2
                | cons top r =>
                  simp only [hst] at h2
                  cases hd : ScriptNum.decode top f2.minimalData 5 with
                  | none => simp [hd] at h2
                  | some v =>
                    simp only [hd] at h2
                    split at h2
                    · cases h2
                    · split at h2
                      · cases h2
                      · simp [h2]
            · have hc2 := hcltv hc1
              simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
              cases hst : st0.stack with
              | nil => simp [hst] at h2
              | cons top r =>
                simp only [hst] at h2 ⊢
                cases hd2 : ScriptNum.decode top f2.minimalData 5 with
                | none => simp [hd2] at h2
                | some v =>
                  rw [decode_flag_mono hmin hd2]
                  simp only [hd2] at h2; exact h2
          · have hb1f := Bool.eq_false_iff.mpr hb1
            simp only [hb1f, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
            by_cases hb2 : (n == 0xb2) = true
            · simp only [hb2, ↓reduceIte] at h2 ⊢
              cases hc1 : f1.checkSequenceVerify
              · cases hc2 : f2.checkSequenceVerify
                · simp [hc2] at h2; simp [h2]
                · simp [hc2] at h2
                  cases hst : st0.stack with
                  | nil => simp [hst] at h2
                  | cons top r =>
                    simp only [hst] at h2
                    cases hd : ScriptNum.decode top f2.minimalData 5 with
                    | none => simp [hd] at h2
                    | some v =>
                      simp only [hd] at h2
                      by_cases hneg : v < 0
                      · simp only [hneg, ↓reduceIte] at h2; cases h2
                      · simp only [hneg, ↓reduceIte] at h2
                        by_cases hdis : Timelock.maskInt64 v Timelock.SEQUENCE_LOCKTIME_DISABLE_FLAG.toNat = 0
                        · simp only [hdis, ↓reduceIte] at h2
                          by_cases hchk : checker.checkSequence v = true
                          · simp only [hchk] at h2
                            simp only [Bool.not_false, ↓reduceIte]; exact h2
                          · have hchkf := Bool.eq_false_iff.mpr hchk
                            simp only [hchkf, ↓reduceIte] at h2; cases h2
                        · simp only [hdis, ↓reduceIte] at h2
                          simp only [Bool.not_false, ↓reduceIte]; exact h2
              · have hc2 := hcsv hc1
                simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                cases hst : st0.stack with
                | nil => simp [hst] at h2
                | cons top r =>
                  simp only [hst] at h2 ⊢
                  cases hd2 : ScriptNum.decode top f2.minimalData 5 with
                  | none => simp [hd2] at h2
                  | some v =>
                    rw [decode_flag_mono hmin hd2]
                    simp only [hd2] at h2; exact h2
            · have hb2f := Bool.eq_false_iff.mpr hb2
              simp only [hb2f, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
              by_cases hnop : isUpgradableNop n = true
              · simp only [hnop, ↓reduceIte] at h2 ⊢
                cases hd1 : f1.discourageUpgradableNops
                · cases hd2 : f2.discourageUpgradableNops <;> simp_all
                · have hd2 := hdnop hd1; simp [hd2] at h2
              · have hnopf := Bool.eq_false_iff.mpr hnop
                simp only [hnopf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                by_cases hif : (n == 0x63 || n == 0x64) = true
                · simp only [hif, ↓reduceIte] at h2 ⊢
                  split at h2
                  · next hfex =>
                    simp only [hfex, ↓reduceIte]
                    cases hst : st0.stack with
                    | nil => simp [hst] at h2
                    | cons top rs =>
                      simp only [hst] at h2 ⊢
                      split at h2
                      · cases h2
                      · next htm =>
                        simp only [htm]
                        split at h2
                        · cases h2
                        · next hm2 =>
                          have hm1 : (sv == .witnessV0 && f1.minimalIf && (decide (top.length > 1) || ((top.length == 1) && (top.getD 0 0 != 1)))) = false := by
                            cases hc : f1.minimalIf <;> simp_all
                          simp only [hm1, Bool.false_eq_true, ↓reduceIte]; exact h2
                  · next hnfex => simp only [hnfex]; exact h2
                · have hiff := Bool.eq_false_iff.mpr hif
                  simp only [hiff, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                  by_cases hpr : (n == 0x79 || n == 0x7a) = true
                  · simp only [hpr, ↓reduceIte] at h2 ⊢
                    cases hst : st0.stack with
                    | nil => simp [hst] at h2
                    | cons top r =>
                      simp only [hst] at h2 ⊢
                      split at h2
                      · cases h2
                      · next hne =>
                        simp only [hne]
                        cases hd2 : ScriptNum.decode top f2.minimalData 4 with
                        | none => simp [hd2] at h2
                        | some v =>
                          rw [decode_flag_mono hmin hd2]
                          simp only [hd2] at h2; exact h2
                  · have hprf := Bool.eq_false_iff.mpr hpr
                    simp only [hprf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                    by_cases hun : isUnaryNumOp n = true
                    · simp only [hun, ↓reduceIte] at h2 ⊢
                      cases hst : st0.stack with
                      | nil => simp [hst] at h2
                      | cons x r =>
                        simp only [hst] at h2 ⊢
                        cases hd2 : ScriptNum.decode x f2.minimalData 4 with
                        | none => simp [hd2] at h2
                        | some v =>
                          rw [decode_flag_mono hmin hd2]
                          simp only [hd2] at h2; exact h2
                    · have hunf := Bool.eq_false_iff.mpr hun
                      simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                      by_cases hbin : isBinaryNumOp n = true
                      · simp only [hbin, ↓reduceIte] at h2 ⊢
                        cases hst : st0.stack with
                        | nil => simp [hst] at h2
                        | cons x2 r0 =>
                          cases r0 with
                          | nil => simp [hst] at h2
                          | cons x1 r =>
                            simp only [hst] at h2 ⊢
                            cases hd1 : ScriptNum.decode x1 f2.minimalData 4 with
                            | none => simp [hd1] at h2
                            | some bn1 =>
                              cases hd2 : ScriptNum.decode x2 f2.minimalData 4 with
                              | none => simp [hd1, hd2] at h2
                              | some bn2 =>
                                rw [decode_flag_mono hmin hd1, decode_flag_mono hmin hd2]
                                simp only [hd1, hd2] at h2; exact h2
                      · have hbinf := Bool.eq_false_iff.mpr hbin
                        simp only [hbinf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                        by_cases hw : (n == 0xa5) = true
                        · simp only [hw, ↓reduceIte] at h2 ⊢
                          cases hst : st0.stack with
                          | nil => simp [hst] at h2
                          | cons x3 r0 =>
                            cases r0 with
                            | nil => simp [hst] at h2
                            | cons x2 r1 =>
                              cases r1 with
                              | nil => simp [hst] at h2
                              | cons x1 r =>
                                simp only [hst] at h2 ⊢
                                cases hd1 : ScriptNum.decode x1 f2.minimalData 4 with
                                | none => simp [hd1] at h2
                                | some bn1 =>
                                  cases hd2 : ScriptNum.decode x2 f2.minimalData 4 with
                                  | none => simp [hd1, hd2] at h2
                                  | some bn2 =>
                                    cases hd3 : ScriptNum.decode x3 f2.minimalData 4 with
                                    | none => simp [hd1, hd2, hd3] at h2
                                    | some bn3 =>
                                      rw [decode_flag_mono hmin hd1, decode_flag_mono hmin hd2, decode_flag_mono hmin hd3]
                                      simp only [hd1, hd2, hd3] at h2; exact h2
                        · have hwf := Bool.eq_false_iff.mpr hw
                          simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                          by_cases hcsig : (n == 0xac || n == 0xad) = true
                          · simp only [hcsig, ↓reduceIte] at h2 ⊢
                            cases hst : st0.stack with
                            | nil => simp [hst] at h2
                            | cons pk r0 =>
                              cases r0 with
                              | nil => simp [hst] at h2
                              | cons sig r =>
                                simp only [hst] at h2 ⊢
                                cases hcs2 : evalChecksig sig pk st0.pbegincodehash st0.execdata f2 checker sv with
                                | error e => simp [hcs2, Bind.bind, Except.bind] at h2
                                | ok p =>
                                  rcases p with ⟨okSig, ed'⟩
                                  rw [evalChecksig_mono hsub hcs2]
                                  simp only [hcs2, Bind.bind, Except.bind] at h2 ⊢; exact h2
                          · have hcsigf := Bool.eq_false_iff.mpr hcsig
                            simp only [hcsigf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                            by_cases hcsa : (n == 0xba) = true
                            · simp only [hcsa, ↓reduceIte] at h2 ⊢
                              split at h2
                              · cases h2
                              · next hsv =>
                                simp only [hsv]
                                cases hst : st0.stack with
                                | nil => simp [hst] at h2
                                | cons pk r0 =>
                                  cases r0 with
                                  | nil => simp [hst] at h2
                                  | cons numBytes r1 =>
                                    cases r1 with
                                    | nil => simp [hst] at h2
                                    | cons sig r =>
                                      simp only [hst] at h2 ⊢
                                      cases hd2 : ScriptNum.decode numBytes f2.minimalData 4 with
                                      | none => simp [hd2] at h2
                                      | some num =>
                                        rw [decode_flag_mono hmin hd2]
                                        simp only [hd2] at h2
                                        cases hcs2 : evalChecksig sig pk st0.pbegincodehash st0.execdata f2 checker sv with
                                        | error e => simp [hcs2, Bind.bind, Except.bind] at h2
                                        | ok p =>
                                          rcases p with ⟨okSig, ed'⟩
                                          rw [evalChecksig_mono hsub hcs2]
                                          simp only [hcs2, Bind.bind, Except.bind] at h2 ⊢; exact h2
                            · have hcsaf := Bool.eq_false_iff.mpr hcsa
                              simp only [hcsaf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                              by_cases hms : (n == 0xae || n == 0xaf) = true
                              · simp only [hms, ↓reduceIte] at h2 ⊢
                                by_cases hsv : (sv == .tapscript) = true
                                · simp only [hsv, ↓reduceIte] at h2; cases h2
                                · have hsvf := Bool.eq_false_iff.mpr hsv
                                  simp only [hsvf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                                  cases hst : st0.stack with
                                  | nil => simp [hst] at h2
                                  | cons nKeysBytes r1 =>
                                    simp only [hst] at h2 ⊢
                                    cases hd2 : ScriptNum.decode nKeysBytes f2.minimalData 4 with
                                    | none => simp [hd2] at h2
                                    | some nkInt =>
                                      rw [decode_flag_mono hmin hd2]
                                      simp only [hd2] at h2
                                      split at h2
                                      · cases h2
                                      · next hnk =>
                                        simp only [hnk]
                                        split at h2
                                        · cases h2
                                        · next hop2 =>
                                          simp only [hop2]
                                          split at h2
                                          · cases h2
                                          · next hlen1 =>
                                            simp only [hlen1]
                                            cases hap : r1.drop (ScriptNum.getInt nkInt).toNat with
                                            | nil => simp [hap] at h2
                                            | cons nSigsBytes r2 =>
                                              simp only [hap] at h2 ⊢
                                              cases hds2 : ScriptNum.decode nSigsBytes f2.minimalData 4 with
                                              | none => simp [hds2] at h2
                                              | some nsInt =>
                                                rw [decode_flag_mono hmin hds2]
                                                simp only [hds2] at h2
                                                split at h2
                                                · cases h2
                                                · next hns =>
                                                  simp only [hns]
                                                  split at h2
                                                  · cases h2
                                                  · next hlen2 =>
                                                    simp only [hlen2]
                                                    cases hfd2 : findAndDeleteSigs (r2.take (ScriptNum.getInt nsInt).toNat) st0.pbegincodehash f2 sv with
                                                    | error e => simp [hfd2, Bind.bind, Except.bind] at h2
                                                    | ok sc =>
                                                      rw [findAndDeleteSigs_mono hsub hfd2]
                                                      simp only [hfd2, Bind.bind, Except.bind] at h2 ⊢
                                                      cases hml2 : multisigLoop (r2.take (ScriptNum.getInt nsInt).toNat) (r1.take (ScriptNum.getInt nkInt).toNat) sc f2 checker sv with
                                                      | error e => simp [hml2] at h2
                                                      | ok fSuccess =>
                                                        rw [multisigLoop_mono hsub hml2]
                                                        simp only [hml2] at h2 ⊢
                                                        split at h2
                                                        · cases h2
                                                        · next hnf2 =>
                                                          have hnf1 : (!fSuccess && f1.nullFail && (r2.take (ScriptNum.getInt nsInt).toNat).any (fun s => !s.isEmpty)) = false := by
                                                            cases hc : f1.nullFail
                                                            · simp
                                                            · have hc2 := hnf hc
                                                              cases fSuccess
                                                              · cases ha : (r2.take (ScriptNum.getInt nsInt).toNat).any (fun s => !s.isEmpty)
                                                                · rfl
                                                                · simp [hc2, ha] at hnf2
                                                              · simp
                                                          simp only [hnf1, Bool.false_eq_true, ↓reduceIte]
                                                          cases has : r2.drop (ScriptNum.getInt nsInt).toNat with
                                                          | nil => simp [has] at h2
                                                          | cons dummy finalRest =>
                                                            simp only [has] at h2 ⊢
                                                            split at h2
                                                            · cases h2
                                                            · next hnd2 =>
                                                              have hnd1 : (f1.nullDummy && !dummy.isEmpty) = false := by
                                                                cases hc : f1.nullDummy <;> simp_all
                                                              simp only [hnd1, Bool.false_eq_true, ↓reduceIte]
                                                              exact h2
                              · have hmsf := Bool.eq_false_iff.mpr hms
                                simp only [hmsf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                                exact h2
    · have hrunf : (st0.vfExec.allTrue || (decide (0x63 ≤ op) && decide (op ≤ 0x68))) = false := Bool.eq_false_iff.mpr hrun
      simp only [hrunf, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact h2
theorem evalOneOp_mono {st st' : EvalState} {op : UInt8} {pushData rest : List UInt8}
    {f1 f2 : VerifyFlags} {checker : Checker} {sv : SigVersion}
    (hsub : f1.Subset f2)
    (h : evalOneOp st op pushData rest f2 checker sv = .ok st') :
    evalOneOp st op pushData rest f1 checker sv = .ok st' := by
  have hcs : f1.constScriptCode = true → f2.constScriptCode = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold evalOneOp at h ⊢
  by_cases hps : pushData.length > 520
  · simp [hps, Bind.bind, Except.bind] at h
  · simp only [hps, ↓reduceIte] at h ⊢
    cases hopc : nextOpCount sv op st.nOpCount with
    | error e =>
      simp only [hopc, Bind.bind, Except.bind] at h
      cases h
    | ok nOpCount' =>
      simp only [hopc, Bind.bind, Except.bind] at h ⊢
      by_cases hdis : isDisabledOpcode op = true
      · simp [hdis] at h
      · have hdisf : isDisabledOpcode op = false := Bool.eq_false_iff.mpr hdis
        simp only [hdisf, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hcsep2 : ((op == 0xab) && (sv == .base) && f2.constScriptCode) = true
        · simp [hcsep2] at h
        · have hcsep2f : ((op == 0xab) && (sv == .base) && f2.constScriptCode) = false :=
            Bool.eq_false_iff.mpr hcsep2
          have hcsep1 : ((op == 0xab) && (sv == .base) && f1.constScriptCode) = false := by
            cases hc : f1.constScriptCode
            · simp
            · have hc2 := hcs hc
              simp only [hc2, Bool.and_true] at hcsep2f
              simp [hcsep2f]
          simp only [hcsep1, Bool.false_eq_true, ↓reduceIte]
          simp only [hcsep2f, Bool.false_eq_true, ↓reduceIte] at h
          cases hbody : evalOneOpBody { st with nOpCount := nOpCount' } op pushData rest f2 checker sv with
          | error e =>
            rw [hbody] at h
            cases h
          | ok st1 =>
            rw [evalOneOpBody_mono hsub hbody]
            rw [hbody] at h
            exact h

theorem evalScriptLoop_nil (st : EvalState) (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) :
    evalScriptLoop [] st flags checker sv = .ok st := by
  unfold evalScriptLoop; rfl

theorem evalScriptLoop_err {rem rest : List UInt8} {st : EvalState}
    {flags : VerifyFlags} {checker : Checker} {sv : SigVersion}
    (hne : rem.isEmpty = false) (hgop : getScriptOp rem = .err rest) :
    evalScriptLoop rem st flags checker sv = .error .badOpcode := by
  conv => lhs; unfold evalScriptLoop
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · next op pd r h => rw [hgop] at h; cases h

theorem evalScriptLoop_ok_op {rem : List UInt8} {op : UInt8} {pushData rest : List UInt8}
    {st : EvalState} {flags : VerifyFlags} {checker : Checker} {sv : SigVersion}
    (hne : rem.isEmpty = false) (hgop : getScriptOp rem = .ok op pushData rest) :
    evalScriptLoop rem st flags checker sv =
      match evalOneOp st op pushData rest flags checker sv with
      | .error e => .error e
      | .ok st' => evalScriptLoop rest st' flags checker sv := by
  conv => lhs; unfold evalScriptLoop
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · next r h => rw [hgop] at h; cases h
  · next op' pd' rest' h =>
    rw [hgop] at h
    injection h with ho hd hr
    subst ho hd hr
    rfl

theorem evalScriptLoop_mono {rem : List UInt8} {st st' : EvalState}
    {f1 f2 : VerifyFlags} {checker : Checker} {sv : SigVersion}
    (hsub : f1.Subset f2)
    (h : evalScriptLoop rem st f2 checker sv = .ok st') :
    evalScriptLoop rem st f1 checker sv = .ok st' := by
  induction hn : rem.length using Nat.strongRecOn generalizing rem st with
  | ind n ih =>
    cases rem with
    | nil =>
      rw [evalScriptLoop_nil] at h ⊢
      exact h
    | cons b r =>
      cases hgop : getScriptOp (b :: r) with
      | err rest =>
        rw [evalScriptLoop_err rfl hgop] at h; cases h
      | ok op pushData rest =>
        rw [evalScriptLoop_ok_op rfl hgop] at h ⊢
        cases hone2 : evalOneOp st op pushData rest f2 checker sv with
        | error e => rw [hone2] at h; cases h
        | ok st1 =>
          have hone1 := evalOneOp_mono hsub hone2
          rw [hone2] at h
          rw [hone1]
          have hlt : rest.length < n := hn ▸ getScriptOp_rest_lt hgop
          exact ih rest.length hlt h rfl

theorem evalScript_mono {stack stack' : List (List UInt8)} {script : List UInt8}
    {f1 f2 : VerifyFlags} {checker : Checker} {sv : SigVersion} {ed ed' : ExecData}
    (hsub : f1.Subset f2)
    (h : evalScript stack script f2 checker sv ed = .ok (stack', ed')) :
    evalScript stack script f1 checker sv ed = .ok (stack', ed') := by
  unfold evalScript at h ⊢
  simp only [Bind.bind, Except.bind] at h ⊢
  by_cases hsz : ((sv == .base || sv == .witnessV0) && decide (script.length > 10000)) = true
  · simp [hsz] at h
  · have hszf : ((sv == .base || sv == .witnessV0) && decide (script.length > 10000)) = false :=
      Bool.eq_false_iff.mpr hsz
    simp only [hszf, Bool.false_eq_true, ↓reduceIte] at h ⊢
    let st0 : EvalState :=
      { stack := stack, altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := script,
        nOpCount := 0, opcodePos := 0, execdata := { ed with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }
    cases hl2 : evalScriptLoop script st0 f2 checker sv with
    | error e => simp only [st0] at hl2; rw [hl2] at h; cases h
    | ok stEnd =>
      have hl1 := evalScriptLoop_mono hsub hl2
      simp only [st0] at hl2 hl1
      rw [hl2] at h; rw [hl1]; exact h

theorem executeWitnessScript_mono {stack : List (List UInt8)} {execScript : List UInt8}
    {f1 f2 : VerifyFlags} {sv : SigVersion} {checker : Checker} {ed : ExecData}
    (hsub : f1.Subset f2)
    (h : executeWitnessScript stack execScript f2 sv checker ed = .ok ()) :
    executeWitnessScript stack execScript f1 sv checker ed = .ok () := by
  have hdos : f1.discourageOpSuccess = true → f2.discourageOpSuccess = true :=
    hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold executeWitnessScript at h ⊢
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
  cases hsv : (sv == .tapscript)
  · simp only [hsv, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases hps : (stack.any (fun elem => decide (elem.length > 520))) = true
    · simp [hps] at h
    · have hpsf : (stack.any (fun elem => decide (elem.length > 520))) = false := Bool.eq_false_iff.mpr hps
      simp only [hpsf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases he2 : evalScript stack execScript f2 checker sv ed with
      | error e => simp [he2] at h
      | ok p =>
        rw [evalScript_mono hsub he2]
        simp only [he2] at h; exact h
  · simp only [hsv, ↓reduceIte] at h ⊢
    cases hsc : scanOpSuccessAux execScript with
    | none => simp [hsc] at h
    | some b =>
      cases b
      · simp only [hsc] at h ⊢
        by_cases hss : stack.length > 1000
        · simp [hss] at h
        · simp only [hss, ↓reduceIte] at h ⊢
          by_cases hps : (stack.any (fun elem => decide (elem.length > 520))) = true
          · simp [hps] at h
          · have hpsf : (stack.any (fun elem => decide (elem.length > 520))) = false := Bool.eq_false_iff.mpr hps
            simp only [hpsf, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases he2 : evalScript stack execScript f2 checker sv ed with
            | error e => simp [he2] at h
            | ok p =>
              rw [evalScript_mono hsub he2]
              simp only [he2] at h; exact h
      · simp only [hsc] at h ⊢
        cases hd1 : f1.discourageOpSuccess
        · simp
        · have hd2 := hdos hd1; simp [hd2] at h

theorem verifyWitnessProgram_mono {witness : List (List UInt8)} {witVer : Nat}
    {program : List UInt8} {f1 f2 : VerifyFlags} {checker : Checker} {isP2sh : Bool}
    (hsub : f1.Subset f2)
    (h : verifyWitnessProgram witness witVer program f2 checker isP2sh = .ok ()) :
    verifyWitnessProgram witness witVer program f1 checker isP2sh = .ok () := by
  have htap : f1.taproot = true → f2.taproot = true := hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdtv : f1.discourageUpgradableTaprootVersion = true → f2.discourageUpgradableTaprootVersion = true :=
    hsub.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdwp : f1.discourageUpgradableWitnessProgram = true → f2.discourageUpgradableWitnessProgram = true :=
    hsub.2.2.2.2.2.2.2.2.2.2.2.2.1
  unfold verifyWitnessProgram at h ⊢
  dsimp only at h ⊢
  by_cases hw0 : (witVer == 0) = true
  · simp only [hw0, ↓reduceIte] at h ⊢
    by_cases hp32 : (program.length == 32) = true
    · simp only [hp32, ↓reduceIte] at h ⊢
      cases hrev : witness.reverse with
      | nil => simp [hrev] at h
      | cons execScript restStack =>
        simp only [hrev] at h ⊢
        by_cases hsha : (sha256 execScript != program) = true
        · simp [hsha] at h
        · have hshaf : (sha256 execScript != program) = false := Bool.eq_false_iff.mpr hsha
          simp only [hshaf, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact executeWitnessScript_mono hsub h
    · have hp32f : (program.length == 32) = false := Bool.eq_false_iff.mpr hp32
      simp only [hp32f, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hp20 : (program.length == 20) = true
      · simp only [hp20, ↓reduceIte] at h ⊢
        by_cases hlen : (witness.reverse.length != 2) = true
        · simp only [hlen, ↓reduceIte] at h; cases h
        · have hlenf : (witness.reverse.length != 2) = false := Bool.eq_false_iff.mpr hlen
          simp only [hlenf, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact executeWitnessScript_mono hsub h
      · have hp20f : (program.length == 20) = false := Bool.eq_false_iff.mpr hp20
        simp [hp20f] at h
  · have hw0f : (witVer == 0) = false := Bool.eq_false_iff.mpr hw0
    simp only [hw0f, Bool.false_eq_true, ↓reduceIte] at h ⊢
    by_cases htr : ((witVer == 1) && (program.length == 32) && !isP2sh) = true
    · simp only [htr, ↓reduceIte] at h ⊢
      cases ht1 : f1.taproot
      · simp
      · have ht2 := htap ht1
        simp only [ht2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hemp : witness.reverse.isEmpty = true
        · simp [hemp] at h
        · have hempf : witness.reverse.isEmpty = false := Bool.eq_false_iff.mpr hemp
          simp only [hempf, Bool.false_eq_true, ↓reduceIte] at h ⊢
          generalize hsp : (match witness.reverse with
            | annex :: b :: rest =>
              if (!annex.isEmpty && annex.getD 0 0 == 0x50) = true then
                (b :: rest, ({ annexInit := true, annexPresent := true, annexHash := sha256 (serBytes annex) } : ExecData))
              else
                (witness.reverse, ({ annexInit := true, annexPresent := false } : ExecData))
            | _ => (witness.reverse, ({ annexInit := true, annexPresent := false } : ExecData))) = p at h ⊢
          rcases p with ⟨stack1, ed1⟩
          cases stack1 with
          | nil => cases h
          | cons a r =>
            cases r with
            | nil => exact h
            | cons script restStack =>
              by_cases hctrl : (decide (a.length < 33) || decide (a.length > 33 + 32 * 128) || ((a.length - 33) % 32 != 0)) = true
              · simp [hctrl] at h
              · have hctrlf : (decide (a.length < 33) || decide (a.length > 33 + 32 * 128) || ((a.length - 33) % 32 != 0)) = false :=
                  Bool.eq_false_iff.mpr hctrl
                simp only [hctrlf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                by_cases hcomm : (!checker.verifyTaprootCommitment a program (computeTapleafHash (a.getD 0 0 &&& 0xfe) script)) = true
                · simp only [hcomm, ↓reduceIte] at h; cases h
                · have hcommf : (!checker.verifyTaprootCommitment a program (computeTapleafHash (a.getD 0 0 &&& 0xfe) script)) = false :=
                    Bool.eq_false_iff.mpr hcomm
                  simp only [hcommf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hc0 : ((a.getD 0 0 &&& 0xfe) == 0xc0) = true
                  · simp only [hc0, ↓reduceIte] at h ⊢
                    exact executeWitnessScript_mono hsub h
                  · have hc0f : ((a.getD 0 0 &&& 0xfe) == 0xc0) = false := Bool.eq_false_iff.mpr hc0
                    simp only [hc0f, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases hd1 : f1.discourageUpgradableTaprootVersion
                    · simp
                    · have hd2 := hdtv hd1; simp [hd2] at h
    · have htrf : ((witVer == 1) && (program.length == 32) && !isP2sh) = false := Bool.eq_false_iff.mpr htr
      simp only [htrf, Bool.false_eq_true, ↓reduceIte] at h ⊢
      by_cases hp2a : (!isP2sh && isPayToAnchor witVer program) = true
      · simp [hp2a]
      · have hp2af : (!isP2sh && isPayToAnchor witVer program) = false := Bool.eq_false_iff.mpr hp2a
        simp only [hp2af, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hd1 : f1.discourageUpgradableWitnessProgram
        · simp
        · have hd2 := hdwp hd1; simp [hd2] at h

theorem isPayToScriptHash_not_witnessProgram (s : List UInt8)
    (hp : isPayToScriptHash s = true) : isWitnessProgram s = none := by
  unfold isPayToScriptHash at hp
  unfold isWitnessProgram
  have hlen : s.length = 23 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact hp.1.1.1
  have hb0 : s.getD 0 0 = 0xa9 := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact hp.1.1.2
  rw [hb0]
  simp [hlen]

theorem verifyScript_mono {scriptSig scriptPubKey : List UInt8} {witness : List (List UInt8)}
    {f1 f2 : VerifyFlags} {checker : Checker}
    (hv1 : f1.Valid) (hsub : f1.Subset f2)
    (h : verifyScript scriptSig scriptPubKey witness f2 checker = .ok ()) :
    verifyScript scriptSig scriptPubKey witness f1 checker = .ok () := by
  have hp2sh : f1.p2sh = true → f2.p2sh = true := hsub.1
  have hspo : f1.sigPushOnly = true → f2.sigPushOnly = true := hsub.2.2.2.2.2.1
  have hcs : f1.cleanStack = true → f2.cleanStack = true := hsub.2.2.2.2.2.2.2.2.1
  have hwit : f1.witness = true → f2.witness = true := hsub.2.2.2.2.2.2.2.2.2.2.2.1
  unfold verifyScript at h ⊢
  simp only [Bind.bind, Except.bind] at h ⊢
  by_cases hspo2 : (f2.sigPushOnly && !isPushOnly scriptSig) = true
  · simp [hspo2] at h
  · have hspo2f : (f2.sigPushOnly && !isPushOnly scriptSig) = false := Bool.eq_false_iff.mpr hspo2
    have hspo1 : (f1.sigPushOnly && !isPushOnly scriptSig) = false := by
      cases hc : f1.sigPushOnly
      · simp
      · have hc2 := hspo hc
        simp only [hc2, Bool.true_and] at hspo2f
        simp [hspo2f]
    simp only [hspo1, Bool.false_eq_true, ↓reduceIte]
    simp only [hspo2f, Bool.false_eq_true, ↓reduceIte] at h
    cases he1 : evalScript [] scriptSig f2 checker .base {} with
    | error e => rw [he1] at h; cases h
    | ok p0 =>
      rcases p0 with ⟨stack0, ed0⟩
      rw [evalScript_mono hsub he1]
      rw [he1] at h
      dsimp only at h ⊢
      cases he2 : evalScript stack0 scriptPubKey f2 checker .base {} with
      | error e => rw [he2] at h; cases h
      | ok p1 =>
        rcases p1 with ⟨stack1, ed1⟩
        rw [evalScript_mono hsub he2]
        rw [he2] at h
        dsimp only at h ⊢
        cases stack1 with
        | nil => cases h
        | cons top1 rest1 =>
          dsimp only at h ⊢
          by_cases hbool1 : (!castToBool top1) = true
          · simp only [hbool1, ↓reduceIte] at h; cases h
          · have hbool1f : (!castToBool top1) = false := Bool.eq_false_iff.mpr hbool1
            simp only [hbool1f, Bool.false_eq_true, ↓reduceIte] at h ⊢
            cases hw1 : f1.witness
            · have hcs1 : f1.cleanStack = false := by
                cases hc : f1.cleanStack
                · rfl
                · have := (hv1.2 hc).2; rw [hw1] at this; cases this
              simp only [hcs1, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
              cases hp1 : f1.p2sh
              · simp
              · have hp2 := hp2sh hp1
                simp only [hp2, Bool.true_and] at h ⊢
                cases hwp2 : isPayToScriptHash scriptPubKey
                · simp
                · have hnotw := isPayToScriptHash_not_witnessProgram scriptPubKey hwp2
                  simp only [hwp2, hnotw, ite_self, ↓reduceIte] at h ⊢
                  by_cases hpush : (!isPushOnly scriptSig) = true
                  · simp only [hpush, ↓reduceIte] at h; cases h
                  · have hpushf : (!isPushOnly scriptSig) = false := Bool.eq_false_iff.mpr hpush
                    simp only [hpushf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases stack0 with
                    | nil => cases h
                    | cons pubKey2 restCopy =>
                      dsimp only at h ⊢
                      cases he3 : evalScript restCopy pubKey2 f2 checker .base {} with
                      | error e => rw [he3] at h; cases h
                      | ok p3 =>
                        rcases p3 with ⟨stackP2sh, ed3⟩
                        rw [evalScript_mono hsub he3]
                        rw [he3] at h
                        dsimp only at h ⊢
                        cases stackP2sh with
                        | nil => cases h
                        | cons top2 rest2 =>
                          dsimp only at h ⊢
                          by_cases hbool2 : (!castToBool top2) = true
                          · simp only [hbool2, ↓reduceIte] at h; cases h
                          · have hbool2f : (!castToBool top2) = false := Bool.eq_false_iff.mpr hbool2
                            simp [hbool2f]
            · have hw2 := hwit hw1
              have hp1 := hv1.1 hw1
              have hp2 := hp2sh hp1
              simp only [hw2, hp1, hp2, Bool.true_and, ↓reduceIte] at h ⊢
              cases hbare : isWitnessProgram scriptPubKey with
              | some wp =>
                rcases wp with ⟨wv, prog⟩
                simp only [hbare] at h ⊢
                by_cases hsigemp : (!scriptSig.isEmpty) = true
                · simp only [hsigemp, ↓reduceIte] at h; cases h
                · have hsigempf : (!scriptSig.isEmpty) = false := Bool.eq_false_iff.mpr hsigemp
                  simp only [hsigempf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  cases hvwp2 : verifyWitnessProgram witness wv prog f2 checker false with
                  | error e => rw [hvwp2] at h; cases h
                  | ok _ =>
                    rw [verifyWitnessProgram_mono hsub hvwp2]
                    rw [hvwp2] at h
                    dsimp only at h ⊢
                    have hnotp : isPayToScriptHash scriptPubKey = false := by
                      cases hp : isPayToScriptHash scriptPubKey
                      · rfl
                      · have := isPayToScriptHash_not_witnessProgram scriptPubKey hp
                        rw [hbare] at this; cases this
                    simp only [hnotp, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    simp only [List.length_take, List.length_cons, Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le _)),
                      bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                      Bool.not_true, Bool.false_and]
              | none =>
                simp only [hbare] at h ⊢
                cases hp : isPayToScriptHash scriptPubKey
                · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
                  by_cases hcl2 : (f2.cleanStack && ((top1 :: rest1).length != 1)) = true
                  · simp only [hcl2, ↓reduceIte] at h; cases h
                  · have hcl2f : (f2.cleanStack && ((top1 :: rest1).length != 1)) = false := Bool.eq_false_iff.mpr hcl2
                    have hcl1 : (f1.cleanStack && ((top1 :: rest1).length != 1)) = false := by
                      cases hc : f1.cleanStack
                      · simp
                      · have hc2 := hcs hc
                        simp only [hc2, Bool.true_and] at hcl2f
                        simp only [Bool.true_and]
                        exact hcl2f
                    simp only [hcl1, Bool.false_eq_true, ↓reduceIte]
                    simp only [hcl2f, Bool.false_eq_true, ↓reduceIte] at h
                    exact h
                · simp only [hp, ↓reduceIte] at h ⊢
                  by_cases hpush : (!isPushOnly scriptSig) = true
                  · simp only [hpush, ↓reduceIte] at h; cases h
                  · have hpushf : (!isPushOnly scriptSig) = false := Bool.eq_false_iff.mpr hpush
                    simp only [hpushf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                    cases stack0 with
                    | nil => cases h
                    | cons pubKey2 restCopy =>
                      dsimp only at h ⊢
                      cases he3 : evalScript restCopy pubKey2 f2 checker .base {} with
                      | error e => rw [he3] at h; cases h
                      | ok p3 =>
                        rcases p3 with ⟨stackP2sh, ed3⟩
                        rw [evalScript_mono hsub he3]
                        rw [he3] at h
                        dsimp only at h ⊢
                        cases stackP2sh with
                        | nil => cases h
                        | cons top2 rest2 =>
                          dsimp only at h ⊢
                          by_cases hbool2 : (!castToBool top2) = true
                          · simp only [hbool2, ↓reduceIte] at h; cases h
                          · have hbool2f : (!castToBool top2) = false := Bool.eq_false_iff.mpr hbool2
                            simp only [hbool2f, Bool.false_eq_true, ↓reduceIte] at h ⊢
                            cases hp2w : isWitnessProgram pubKey2 with
                            | some wp =>
                              rcases wp with ⟨wv, prog⟩
                              simp only [hp2w] at h ⊢
                              by_cases hmal : (scriptSig != scriptPush pubKey2) = true
                              · simp only [hmal, ↓reduceIte] at h; cases h
                              · have hmalf : (scriptSig != scriptPush pubKey2) = false := Bool.eq_false_iff.mpr hmal
                                simp only [hmalf, Bool.false_eq_true, ↓reduceIte] at h ⊢
                                cases hvwp2 : verifyWitnessProgram witness wv prog f2 checker true with
                                | error e => rw [hvwp2] at h; cases h
                                | ok _ =>
                                  rw [verifyWitnessProgram_mono hsub hvwp2]
                                  rw [hvwp2] at h
                                  dsimp only at h ⊢
                                  simp only [List.length_take, List.length_cons,
                                    Nat.min_eq_left (Nat.succ_le_succ (Nat.zero_le _)),
                                    bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                                    Bool.not_true, Bool.false_and]
                            | none =>
                              simp only [hp2w] at h ⊢
                              by_cases hcl2 : (f2.cleanStack && ((top2 :: rest2).length != 1)) = true
                              · simp only [hcl2, ↓reduceIte] at h; cases h
                              · have hcl2f : (f2.cleanStack && ((top2 :: rest2).length != 1)) = false := Bool.eq_false_iff.mpr hcl2
                                have hcl1 : (f1.cleanStack && ((top2 :: rest2).length != 1)) = false := by
                                  cases hc : f1.cleanStack
                                  · simp
                                  · have hc2 := hcs hc
                                    simp only [hc2, Bool.true_and] at hcl2f
                                    simp only [Bool.true_and]
                                    exact hcl2f
                                simp only [hcl1, Bool.false_eq_true, ↓reduceIte]
                                simp only [hcl2f, Bool.false_eq_true, ↓reduceIte] at h
                                exact h

def dummyChecker : Checker :=
  { checkECDSA := fun _ _ _ _ => false
    checkLowS := fun _ => true
    checkSchnorr := fun _ _ _ ed => .ok ed
    checkLockTime := fun _ => false
    checkSequence := fun _ => false
    verifyTaprootCommitment := fun _ _ _ => false }

theorem hash160_length (m : List UInt8) : (hash160 m).length = 20 := by
  simp [hash160, ripemd160, Bytes.le32bytes]

theorem evalScriptLoop_step {rem : List UInt8} {op : UInt8} {pushData rest : List UInt8}
    {st st1 : EvalState} {flags : VerifyFlags} {checker : Checker} {sv : SigVersion}
    (hne : rem.isEmpty = false)
    (hgop : getScriptOp rem = .ok op pushData rest)
    (hstep : evalOneOp st op pushData rest flags checker sv = .ok st1) :
    evalScriptLoop rem st flags checker sv = evalScriptLoop rest st1 flags checker sv := by
  rw [evalScriptLoop_ok_op hne hgop, hstep]

theorem isPushOnlyAux_nil : isPushOnlyAux [] = true := by
  unfold isPushOnlyAux; rfl

theorem isPushOnlyAux_step {s : List UInt8} {op : UInt8} {d rest : List UInt8}
    (hne : s.isEmpty = false) (hgop : getScriptOp s = .ok op d rest) (hle : ¬ op > 0x60) :
    isPushOnlyAux s = isPushOnlyAux rest := by
  conv => lhs; unfold isPushOnlyAux
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => rw [hgop] at h; cases h
  · next op' d' rest' h =>
    rw [hgop] at h
    injection h with ho hd hr
    subst ho hd hr
    simp [hle]

def mkTestState (stack : List (List UInt8)) (pbeg : List UInt8) (nOp : Nat) (pos : UInt32) : EvalState :=
  { stack := stack
    altstack := []
    vfExec := ⟨0, none⟩
    pbegincodehash := pbeg
    nOpCount := nOp
    opcodePos := pos
    execdata := { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } }

theorem evalScript_base_eq {stack : List (List UInt8)} {script : List UInt8}
    {fl : VerifyFlags} {checker : Checker} {stEnd : EvalState}
    (hlen : script.length ≤ 10000)
    (hloop : evalScriptLoop script (mkTestState stack script 0 0) fl checker .base = .ok stEnd)
    (hemp : stEnd.vfExec.empty = true) :
    evalScript stack script fl checker .base {} = .ok (stEnd.stack, stEnd.execdata) := by
  unfold evalScript
  have hgt : ¬ (script.length > 10000) := Nat.not_lt.mpr hlen
  simp only [beq_self_eq_true, Bool.true_or, Bool.true_and, decide_eq_false hgt,
    Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  have hst0 : EvalState.mk stack [] ⟨0, none⟩ script 0 0
      { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true } =
      mkTestState stack script 0 0 := rfl
  rw [hst0, hloop]
  simp [hemp]

theorem cleanstack_requires_witness_counterexample :
    let scriptPubKey : List UInt8 := [0x51, 0x02, 0x4e, 0x73]
    let f1 : VerifyFlags := { p2sh := true, cleanStack := true }
    let f2 : VerifyFlags := { p2sh := true, witness := true, cleanStack := true }
    f1.Subset f2 ∧
    verifyScript [] scriptPubKey [] f2 dummyChecker = .ok () ∧
    verifyScript [] scriptPubKey [] f1 dummyChecker = .error .cleanStack := by
  have heSpk : ∀ (fl : VerifyFlags),
      fl.minimalData = false → fl.constScriptCode = false →
      evalScript [] [0x51, 0x02, 0x4e, 0x73] fl dummyChecker .base {} =
        .ok ([[0x4e, 0x73], [1]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
    intro fl hmin hcs
    have hs1 : evalOneOp (mkTestState [] [0x51, 0x02, 0x4e, 0x73] 0 0) 0x51 [] [0x02, 0x4e, 0x73]
        fl dummyChecker .base =
        .ok (mkTestState [[1]] [0x51, 0x02, 0x4e, 0x73] 0 1) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
    have hs2 : evalOneOp (mkTestState [[1]] [0x51, 0x02, 0x4e, 0x73] 0 1)
        0x02 [0x4e, 0x73] [] fl dummyChecker .base =
        .ok (mkTestState [[0x4e, 0x73], [1]] [0x51, 0x02, 0x4e, 0x73] 0 2) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hmin, hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
    apply evalScript_base_eq (stEnd := mkTestState [[0x4e, 0x73], [1]] [0x51, 0x02, 0x4e, 0x73] 0 2) (by decide) _ rfl
    rw [evalScriptLoop_step rfl (show getScriptOp [0x51, 0x02, 0x4e, 0x73] = .ok 0x51 [] [0x02, 0x4e, 0x73] from rfl) hs1]
    rw [evalScriptLoop_step rfl (show getScriptOp [0x02, 0x4e, 0x73] = .ok 0x02 [0x4e, 0x73] [] from rfl) hs2]
    exact evalScriptLoop_nil _ _ _ _
  refine ⟨by simp [VerifyFlags.Subset], ?_, ?_⟩
  · unfold verifyScript
    simp only [Bind.bind, Except.bind]
    have he0 : evalScript [] [] { p2sh := true, witness := true, cleanStack := true } dummyChecker .base {} =
        .ok ([], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
      unfold evalScript; simp [Bind.bind, Except.bind, evalScriptLoop_nil, ConditionStack.empty]
    rw [he0]; dsimp only; rw [heSpk _ rfl rfl]; rfl
  · unfold verifyScript
    simp only [Bind.bind, Except.bind]
    have he0 : evalScript [] [] { p2sh := true, cleanStack := true } dummyChecker .base {} =
        .ok ([], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
      unfold evalScript; simp [Bind.bind, Except.bind, evalScriptLoop_nil, ConditionStack.empty]
    rw [he0]; dsimp only; rw [heSpk _ rfl rfl]; rfl

theorem witness_requires_p2sh_counterexample :
    let redeem : List UInt8 := [0x51, 0x02, 0x4e, 0x73]
    let scriptSig := scriptPush redeem
    let scriptPubKey := [0xa9, 0x14] ++ hash160 redeem ++ [0x87]
    let witness : List (List UInt8) := [[0x01]]
    let f1 : VerifyFlags := { witness := true }
    let f2 : VerifyFlags := { p2sh := true, witness := true }
    f1.Subset f2 ∧
    verifyScript scriptSig scriptPubKey witness f2 dummyChecker = .ok () ∧
    verifyScript scriptSig scriptPubKey witness f1 dummyChecker = .error .witnessUnexpected := by
  dsimp only
  have hsp : scriptPush [0x51, 0x02, 0x4e, 0x73] = [0x04, 0x51, 0x02, 0x4e, 0x73] := rfl
  have hhlen : (hash160 [0x51, 0x02, 0x4e, 0x73]).length = 20 := hash160_length _
  generalize hh : hash160 [0x51, 0x02, 0x4e, 0x73] = h160 at hhlen ⊢
  have hpush : isPushOnly [0x04, 0x51, 0x02, 0x4e, 0x73] = true := by
    unfold isPushOnly
    rw [isPushOnlyAux_step (op := 0x04) (d := [0x51, 0x02, 0x4e, 0x73]) (rest := []) rfl rfl (by decide)]
    exact isPushOnlyAux_nil
  have hp2sh : isPayToScriptHash ([0xa9, 0x14] ++ h160 ++ [0x87]) = true := by
    unfold isPayToScriptHash
    have h4 : ([0xa9, 0x14] ++ h160 ++ [0x87]).getD 22 0 = 0x87 := by
      simp [List.getD_eq_getElem?_getD, hhlen]
    rw [h4]
    simp [hhlen]
  have hnotw : isWitnessProgram ([0xa9, 0x14] ++ h160 ++ [0x87]) = none :=
    isPayToScriptHash_not_witnessProgram _ hp2sh
  have he1 : ∀ (fl : VerifyFlags), fl.minimalData = false → fl.constScriptCode = false →
      evalScript [] [0x04, 0x51, 0x02, 0x4e, 0x73] fl dummyChecker .base {} =
        .ok ([[0x51, 0x02, 0x4e, 0x73]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
    intro fl hmin hcs
    have hs1 : evalOneOp (mkTestState [] [0x04, 0x51, 0x02, 0x4e, 0x73] 0 0)
        0x04 [0x51, 0x02, 0x4e, 0x73] [] fl dummyChecker .base =
        .ok (mkTestState [[0x51, 0x02, 0x4e, 0x73]] [0x04, 0x51, 0x02, 0x4e, 0x73] 0 1) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hmin, hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
    apply evalScript_base_eq (stEnd := mkTestState [[0x51, 0x02, 0x4e, 0x73]] [0x04, 0x51, 0x02, 0x4e, 0x73] 0 1) (by decide) _ rfl
    rw [evalScriptLoop_step rfl (show getScriptOp [0x04, 0x51, 0x02, 0x4e, 0x73] = .ok 0x04 [0x51, 0x02, 0x4e, 0x73] [] from rfl) hs1]
    exact evalScriptLoop_nil _ _ _ _
  have hevalSpk : ∀ (fl : VerifyFlags), fl.minimalData = false → fl.constScriptCode = false →
      evalScript [[0x51, 0x02, 0x4e, 0x73]] ([0xa9, 0x14] ++ h160 ++ [0x87]) fl dummyChecker .base {} =
        .ok ([[1]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
    intro fl hmin hcs
    let spk := [0xa9, 0x14] ++ h160 ++ [0x87]
    have hs1 : evalOneOp (mkTestState [[0x51, 0x02, 0x4e, 0x73]] spk 0 0)
        0xa9 [] (0x14 :: (h160 ++ [0x87])) fl dummyChecker .base =
        .ok (mkTestState [h160] spk 1 1) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind, hh]
    have hs2 : evalOneOp (mkTestState [h160] spk 1 1)
        0x14 h160 [0x87] fl dummyChecker .base =
        .ok (mkTestState [h160, h160] spk 1 2) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hmin, hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind, hhlen]
    have hs3 : evalOneOp (mkTestState [h160, h160] spk 1 2)
        0x87 [] [] fl dummyChecker .base =
        .ok (mkTestState [[1]] spk 2 3) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind, vchTrue]
    have hgop1 : getScriptOp spk = .ok 0xa9 [] (0x14 :: (h160 ++ [0x87])) := rfl
    have hgop2 : getScriptOp (0x14 :: (h160 ++ [0x87])) = .ok 0x14 h160 [0x87] := by
      unfold getScriptOp; simp [hhlen]
    have hgop3 : getScriptOp [0x87] = .ok 0x87 [] [] := rfl
    have hspklen : spk.length ≤ 10000 := by simp [spk, hhlen]
    apply evalScript_base_eq (stEnd := mkTestState [[1]] spk 2 3) hspklen _ rfl
    rw [evalScriptLoop_step rfl hgop1 hs1]
    rw [evalScriptLoop_step rfl hgop2 hs2]
    rw [evalScriptLoop_step rfl hgop3 hs3]
    exact evalScriptLoop_nil _ _ _ _
  refine ⟨by simp [VerifyFlags.Subset], ?_, ?_⟩
  · rw [hsp]; unfold verifyScript
    simp only [Bind.bind, Except.bind]
    rw [he1 _ rfl rfl]; dsimp only
    rw [hevalSpk _ rfl rfl]; dsimp only
    rw [hnotw, hp2sh, hpush]; dsimp only
    have he3 : evalScript [] [0x51, 0x02, 0x4e, 0x73] { p2sh := true, witness := true } dummyChecker .base {} =
        .ok ([[0x4e, 0x73], [1]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
      have hs1 : evalOneOp (mkTestState [] [0x51, 0x02, 0x4e, 0x73] 0 0) 0x51 [] [0x02, 0x4e, 0x73]
          { p2sh := true, witness := true } dummyChecker .base =
          .ok (mkTestState [[1]] [0x51, 0x02, 0x4e, 0x73] 0 1) := by
        unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
      have hs2 : evalOneOp (mkTestState [[1]] [0x51, 0x02, 0x4e, 0x73] 0 1)
          0x02 [0x4e, 0x73] [] { p2sh := true, witness := true } dummyChecker .base =
          .ok (mkTestState [[0x4e, 0x73], [1]] [0x51, 0x02, 0x4e, 0x73] 0 2) := by
        unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
      apply evalScript_base_eq (stEnd := mkTestState [[0x4e, 0x73], [1]] [0x51, 0x02, 0x4e, 0x73] 0 2) (by decide) _ rfl
      rw [evalScriptLoop_step rfl (show getScriptOp [0x51, 0x02, 0x4e, 0x73] = .ok 0x51 [] [0x02, 0x4e, 0x73] from rfl) hs1]
      rw [evalScriptLoop_step rfl (show getScriptOp [0x02, 0x4e, 0x73] = .ok 0x02 [0x4e, 0x73] [] from rfl) hs2]
      exact evalScriptLoop_nil _ _ _ _
    rw [he3]; rfl
  · rw [hsp]; unfold verifyScript
    simp only [Bind.bind, Except.bind]
    rw [he1 _ rfl rfl]; dsimp only
    rw [hevalSpk _ rfl rfl]; dsimp only
    rw [hnotw]; rfl

theorem cleanstack_requires_p2sh_counterexample :
    let redeem : List UInt8 := [0x75, 0x51]
    let scriptSig : List UInt8 := [0x51] ++ scriptPush redeem
    let scriptPubKey : List UInt8 := [0xa9, 0x14] ++ hash160 redeem ++ [0x87]
    let f1 : VerifyFlags := { cleanStack := true }
    let f2 : VerifyFlags := { p2sh := true, cleanStack := true }
    f1.Subset f2 ∧
    verifyScript scriptSig scriptPubKey [] f2 dummyChecker = .ok () ∧
    verifyScript scriptSig scriptPubKey [] f1 dummyChecker = .error .cleanStack := by
  dsimp only
  have hsp : [0x51] ++ scriptPush [0x75, 0x51] = [0x51, 0x02, 0x75, 0x51] := rfl
  have hhlen : (hash160 [0x75, 0x51]).length = 20 := hash160_length _
  generalize hh : hash160 [0x75, 0x51] = h160 at hhlen ⊢
  have hpush : isPushOnly [0x51, 0x02, 0x75, 0x51] = true := by
    unfold isPushOnly
    rw [isPushOnlyAux_step (op := 0x51) (d := []) (rest := [0x02, 0x75, 0x51]) rfl rfl (by decide)]
    rw [isPushOnlyAux_step (op := 0x02) (d := [0x75, 0x51]) (rest := []) rfl rfl (by decide)]
    exact isPushOnlyAux_nil
  have hp2sh : isPayToScriptHash ([0xa9, 0x14] ++ h160 ++ [0x87]) = true := by
    unfold isPayToScriptHash
    have h4 : ([0xa9, 0x14] ++ h160 ++ [0x87]).getD 22 0 = 0x87 := by
      simp [List.getD_eq_getElem?_getD, hhlen]
    rw [h4]
    simp [hhlen]
  have he1 : ∀ (fl : VerifyFlags), fl.minimalData = false → fl.constScriptCode = false →
      evalScript [] [0x51, 0x02, 0x75, 0x51] fl dummyChecker .base {} =
        .ok ([[0x75, 0x51], [1]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
    intro fl hmin hcs
    have hs1 : evalOneOp (mkTestState [] [0x51, 0x02, 0x75, 0x51] 0 0) 0x51 [] [0x02, 0x75, 0x51]
        fl dummyChecker .base =
        .ok (mkTestState [[1]] [0x51, 0x02, 0x75, 0x51] 0 1) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
    have hs2 : evalOneOp (mkTestState [[1]] [0x51, 0x02, 0x75, 0x51] 0 1)
        0x02 [0x75, 0x51] [] fl dummyChecker .base =
        .ok (mkTestState [[0x75, 0x51], [1]] [0x51, 0x02, 0x75, 0x51] 0 2) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hmin, hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
    apply evalScript_base_eq (stEnd := mkTestState [[0x75, 0x51], [1]] [0x51, 0x02, 0x75, 0x51] 0 2) (by decide) _ rfl
    rw [evalScriptLoop_step rfl (show getScriptOp [0x51, 0x02, 0x75, 0x51] = .ok 0x51 [] [0x02, 0x75, 0x51] from rfl) hs1]
    rw [evalScriptLoop_step rfl (show getScriptOp [0x02, 0x75, 0x51] = .ok 0x02 [0x75, 0x51] [] from rfl) hs2]
    exact evalScriptLoop_nil _ _ _ _
  have hevalSpk : ∀ (fl : VerifyFlags), fl.minimalData = false → fl.constScriptCode = false →
      evalScript [[0x75, 0x51], [1]] ([0xa9, 0x14] ++ h160 ++ [0x87]) fl dummyChecker .base {} =
        .ok ([[1], [1]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
    intro fl hmin hcs
    let spk := [0xa9, 0x14] ++ h160 ++ [0x87]
    have hs1 : evalOneOp (mkTestState [[0x75, 0x51], [1]] spk 0 0)
        0xa9 [] (0x14 :: (h160 ++ [0x87])) fl dummyChecker .base =
        .ok (mkTestState [h160, [1]] spk 1 1) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind, hh]
    have hs2 : evalOneOp (mkTestState [h160, [1]] spk 1 1)
        0x14 h160 [0x87] fl dummyChecker .base =
        .ok (mkTestState [h160, h160, [1]] spk 1 2) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hmin, hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind, hhlen]
    have hs3 : evalOneOp (mkTestState [h160, h160, [1]] spk 1 2)
        0x87 [] [] fl dummyChecker .base =
        .ok (mkTestState [[1], [1]] spk 2 3) := by
      unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [hcs, isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind, vchTrue]
    have hgop1 : getScriptOp spk = .ok 0xa9 [] (0x14 :: (h160 ++ [0x87])) := rfl
    have hgop2 : getScriptOp (0x14 :: (h160 ++ [0x87])) = .ok 0x14 h160 [0x87] := by
      unfold getScriptOp; simp [hhlen]
    have hgop3 : getScriptOp [0x87] = .ok 0x87 [] [] := rfl
    have hspklen : spk.length ≤ 10000 := by simp [spk, hhlen]
    apply evalScript_base_eq (stEnd := mkTestState [[1], [1]] spk 2 3) hspklen _ rfl
    rw [evalScriptLoop_step rfl hgop1 hs1]
    rw [evalScriptLoop_step rfl hgop2 hs2]
    rw [evalScriptLoop_step rfl hgop3 hs3]
    exact evalScriptLoop_nil _ _ _ _
  refine ⟨by simp [VerifyFlags.Subset], ?_, ?_⟩
  · rw [hsp]; unfold verifyScript
    simp only [Bind.bind, Except.bind]
    rw [he1 _ rfl rfl]; dsimp only
    rw [hevalSpk _ rfl rfl]; dsimp only
    rw [hp2sh, hpush]
    have he3 : evalScript [[1]] [0x75, 0x51] { p2sh := true, cleanStack := true } dummyChecker .base {} =
        .ok ([[1]], { codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }) := by
      have hs1 : evalOneOp (mkTestState [[1]] [0x75, 0x51] 0 0) 0x75 [] [0x51]
          { p2sh := true, cleanStack := true } dummyChecker .base =
          .ok (mkTestState [] [0x75, 0x51] 1 1) := by
        unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
      have hs2 : evalOneOp (mkTestState [] [0x75, 0x51] 1 1)
          0x51 [] [] { p2sh := true, cleanStack := true } dummyChecker .base =
          .ok (mkTestState [[1]] [0x75, 0x51] 1 2) := by
        unfold evalOneOp evalOneOpBody evalOneOpFlagFree nextOpCount isUpgradableNop isUnaryNumOp isBinaryNumOp mkTestState; simp [isDisabledOpcode, ConditionStack.allTrue, Bind.bind, Except.bind]
      apply evalScript_base_eq (stEnd := mkTestState [[1]] [0x75, 0x51] 1 2) (by decide) _ rfl
      rw [evalScriptLoop_step rfl (show getScriptOp [0x75, 0x51] = .ok 0x75 [] [0x51] from rfl) hs1]
      rw [evalScriptLoop_step rfl (show getScriptOp [0x51] = .ok 0x51 [] [] from rfl) hs2]
      exact evalScriptLoop_nil _ _ _ _
    rw [he3]; rfl
  · rw [hsp]; unfold verifyScript
    simp only [Bind.bind, Except.bind]
    rw [he1 _ rfl rfl]; dsimp only
    rw [hevalSpk _ rfl rfl]; rfl

def pubKeyHeaderValid (pk : List UInt8) : Bool :=
  (pk.length == 33 && (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03)) ||
  (pk.length == 65 && (pk.getD 0 0 == 0x04 || pk.getD 0 0 == 0x06 || pk.getD 0 0 == 0x07))

def transactionChecker (verifyECDSA verifySchnorr : List UInt8 → List UInt8 → List UInt8 → Bool)
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) : Checker :=
  { checkECDSA := fun sig pk scriptCode sv =>
      if sig.isEmpty then false
      else if sv == .witnessV0 && amount.toInt < 0 then false
      else if !pubKeyHeaderValid pk then false
      else
        let htByte := sig.getLastD 0
        let sigNoHt := sig.dropLast
        let ht : Int32 := Int32.ofInt (htByte.toNat : Int)
        let sh := signatureHashUncached scriptCode tx nIn ht amount sv txdata
        verifyECDSA sigNoHt pk sh
    checkLowS := Secp256k1.checkLowS
    checkSchnorr := fun sig pk sv ed =>
      if pk.length != 32 then .error .schnorrSig
      else
        match parseSchnorrSig sig with
        | .badSize => .error .schnorrSigSize
        | .badHashType => .error .schnorrSigHashType
        | .ok sig64 ht =>
          match txdata with
          | none => .error .ok
          | some pre =>
            match signatureHashSchnorr ed tx nIn ht sv pre with
            | none => .error .schnorrSigHashType
            | some (sh, ed') =>
              if verifySchnorr sig64 pk sh then .ok ed'
              else .error .schnorrSig
    checkLockTime :=
      match tx.vin[nIn]? with
      | some ti => Timelock.checkLockTime tx.nLockTime ti.nSequence
      | none => fun _ => false
    checkSequence :=
      match tx.vin[nIn]? with
      | some ti => Timelock.checkSequence tx.version ti.nSequence
      | none => fun _ => false
    verifyTaprootCommitment := Secp256k1.verifyTaprootCommitment }

def baseChecker : Checker :=
  { checkECDSA := fun _ _ _ _ => false
    checkLowS := Secp256k1.checkLowS
    checkSchnorr := fun _ _ _ _ => .error .ok
    checkLockTime := fun _ => false
    checkSequence := fun _ => false
    verifyTaprootCommitment := Secp256k1.verifyTaprootCommitment }

def realTransactionChecker (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData) : Checker :=
  transactionChecker Secp256k1.verifyECDSA Secp256k1.verifySchnorr tx nIn amount txdata

def verifyScriptReal (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8)) (flags : VerifyFlags) :
    Except ScriptError Unit :=
  verifyScript scriptSig scriptPubKey witness flags (realTransactionChecker tx nIn amount txdata)

theorem verifyScriptReal_flag_mono
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    {f1 f2 : VerifyFlags} (hv1 : f1.Valid) (hsub : f1.Subset f2)
    (h : verifyScriptReal tx nIn amount txdata scriptSig scriptPubKey witness f2 = .ok ()) :
    verifyScriptReal tx nIn amount txdata scriptSig scriptPubKey witness f1 = .ok () :=
  verifyScript_mono hv1 hsub h

theorem verifyWitnessProgram_taproot_keypath_real
    (tx : Tx) (nIn : Nat) (amount : Int64) (pre : PrecomputedTxData)
    (sig program : List UInt8) (flags : VerifyFlags)
    (hprog : program.length = 32) (htap : flags.taproot = true) :
    verifyWitnessProgram [sig] 1 program flags (realTransactionChecker tx nIn amount (some pre)) false = .ok () ↔
      ∃ sig64 ht sh ed',
        parseSchnorrSig sig = .ok sig64 ht ∧
        signatureHashSchnorr { annexInit := true, annexPresent := false } tx nIn ht .taproot pre = some (sh, ed') ∧
        Secp256k1.verifySchnorr sig64 program sh = true := by
  unfold verifyWitnessProgram
  have h10 : ((1 : Nat) == 0) = false := by decide
  simp only [h10, List.reverse_cons, List.reverse_nil, List.nil_append, hprog, htap,
    beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    List.isEmpty_cons, ↓reduceIte, realTransactionChecker, transactionChecker, bne_self_eq_false]
  cases hparse : parseSchnorrSig sig with
  | badSize =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, _, hp, _⟩; cases hp
  | badHashType =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, _, _, hp, _⟩; cases hp
  | ok sig64 ht =>
    simp only
    cases hsh : signatureHashSchnorr { annexInit := true, annexPresent := false } tx nIn ht .taproot pre with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨_, _, _, _, hp, hs, _⟩
        injection hp with h1 h2; subst h1 h2
        rw [hsh] at hs; cases hs
    | some p =>
      rcases p with ⟨sh, ed'⟩
      simp only
      cases hv : Secp256k1.verifySchnorr sig64 program sh with
      | false =>
        constructor
        · intro h; cases h
        · rintro ⟨_, _, _, _, hp, hs, hvv⟩
          injection hp with h1 h2; subst h1 h2
          rw [hsh] at hs
          injection hs with h3
          have h4 : sh = _ := congrArg Prod.fst h3
          subst h4
          rw [hv] at hvv; cases hvv
      | true =>
        constructor
        · intro _; exact ⟨sig64, ht, sh, ed', rfl, hsh, hv⟩
        · intro _; rfl

theorem verifyWitnessProgram_taproot_keypath_no_txdata
    (tx : Tx) (nIn : Nat) (amount : Int64) (sig program sig64 : List UInt8) (ht : UInt8)
    (flags : VerifyFlags) (hprog : program.length = 32) (htap : flags.taproot = true)
    (hparse : parseSchnorrSig sig = .ok sig64 ht) :
    verifyWitnessProgram [sig] 1 program flags (realTransactionChecker tx nIn amount none) false = .error .ok := by
  unfold verifyWitnessProgram
  have h10 : ((1 : Nat) == 0) = false := by decide
  simp only [h10, List.reverse_cons, List.reverse_nil, List.nil_append, hprog, htap,
    beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    List.isEmpty_cons, ↓reduceIte, realTransactionChecker, transactionChecker, bne_self_eq_false, hparse]

theorem evalChecksigTapscript_no_txdata_unknown
    (tx : Tx) (nIn : Nat) (amount : Int64) (sig pk sig64 : List UInt8) (ht : UInt8)
    (ed ed1 : ExecData) (flags : VerifyFlags) (hpk : pk.length = 32)
    (hw : tapscriptWeightStep sig ed = .ok ed1) (hne : sig.isEmpty = false)
    (hparse : parseSchnorrSig sig = .ok sig64 ht) :
    evalChecksigTapscript sig pk ed flags (realTransactionChecker tx nIn amount none) = .error .unknownError := by
  have hpe : pk.isEmpty = false := by
    cases pk with
    | nil => simp at hpk
    | cons _ _ => rfl
  unfold evalChecksigTapscript
  simp only [hw, hne, hpe, hpk, Bind.bind, Except.bind, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, realTransactionChecker, transactionChecker, bne_self_eq_false, hparse,
    tapscriptSchnorrResult]

theorem verifyWitnessProgram_taproot_scriptpath_real_commit
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (rest : List (List UInt8)) (script control program : List UInt8) (flags : VerifyFlags)
    (hprog : program.length = 32) (htap : flags.taproot = true)
    (hnoannex : control.isEmpty = true ∨ control.getD 0 0 ≠ 0x50)
    (hok : verifyWitnessProgram (rest ++ [script, control]) 1 program flags
      (realTransactionChecker tx nIn amount txdata) false = .ok ()) :
    control.length ≥ 33 ∧
    Secp256k1.createTapTweak ((control.drop 1).take 32)
      (some (computeTaprootMerkleRoot control (computeTapleafHash (control.getD 0 0 &&& 0xfe) script))) =
      some (program, ((control.getD 0 0) &&& 1) != 0) := by
  unfold verifyWitnessProgram at hok
  have hrev : (rest ++ [script, control]).reverse = control :: script :: rest.reverse := by
    simp [List.reverse_append]
  rw [hrev] at hok
  have hna : (!control.isEmpty && (control.getD 0 0 == 0x50)) = false := by
    rcases hnoannex with he | hne
    · simp only [he, Bool.not_true, Bool.false_and]
    · have hbeq : (control.getD 0 0 == 0x50) = false := beq_false_of_ne hne
      simp only [hbeq, Bool.and_false]
  have h10 : ((1 : Nat) == 0) = false := by decide
  simp only [h10, hprog, htap, hna, beq_self_eq_true, Bool.true_and, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, List.isEmpty_cons, ↓reduceIte, realTransactionChecker, transactionChecker] at hok
  split at hok
  · cases hok
  · next hsz =>
    split at hok
    · cases hok
    · next hcom =>
      have hct : Secp256k1.verifyTaprootCommitment control program
          (computeTapleafHash (control.getD 0 0 &&& 0xfe) script) = true := by
        cases hc : Secp256k1.verifyTaprootCommitment control program
            (computeTapleafHash (control.getD 0 0 &&& 0xfe) script) <;> simp_all
      rw [Secp256k1.verifyTaprootCommitment_iff_createTapTweak] at hct
      refine ⟨hct.1, ?_⟩
      have htake : program.take 32 = program := List.take_of_length_le (by omega)
      rw [htake] at hct
      exact hct.2.2

private theorem nat_and_128_eq_zero_of_lt (k : Nat) (hk : k < 128) : k &&& 0x80 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hi : i = 7
  · subst hi
    have hlt : k < 2 ^ 7 := by omega
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
  · have h0 : (0x80 : Nat).testBit i = false := by
      have hcases : i < 7 ∨ 8 ≤ i := by omega
      rcases hcases with hlt | hge
      · have h7 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have hpow : 128 < 2 ^ i := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) hge
          have h28 : (2 ^ 8 : Nat) = 256 := by decide
          omega
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hpow]
    simp [h0]

private theorem dropLast_toArray_getD (sig : List UInt8) (i : Nat) (hi : i < sig.length - 1) :
    sig.dropLast.toArray.getD i 0 = sig.getD i 0 := by
  have hlen : sig.dropLast.length = sig.length - 1 := List.length_dropLast
  have hi_dl : i < sig.dropLast.toArray.size := by simp [hlen, hi]
  have hi_s : i < sig.length := by omega
  simp only [Array.getD, hi_dl, ↓reduceDIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi_s, Option.getD_some]
  exact List.getElem_dropLast (by omega)

theorem isValidSignatureEncoding_implies_parseDerLax (sig : List UInt8)
    (h : isValidSignatureEncoding sig = true) :
    ∃ r s, Secp256k1.parseDerLax sig.dropLast = some (r, s) := by
  obtain ⟨hlo, hhi⟩ := isValidSignatureEncoding_length_bounds sig h
  obtain ⟨htag0, hlen1⟩ := isValidSignatureEncoding_compound_tag sig h
  obtain ⟨hrpos, hspos, hsum, hrtag, hstag, _, _⟩ := isValidSignatureEncoding_rs_positive_and_nonneg sig h
  let lenR := (sig.getD 3 0).toNat
  let lenS := (sig.getD (5 + lenR) 0).toNat
  have hsum' : lenR + lenS + 7 = sig.length := hsum
  have hrpos' : lenR > 0 := hrpos
  have hspos' : lenS > 0 := hspos
  let der := sig.dropLast
  let arr := der.toArray
  have hsz : arr.size = sig.length - 1 := by simp [arr, der]
  have ha0 : arr.getD 0 0 = 0x30 := by rw [dropLast_toArray_getD sig 0 (by omega), htag0]
  have ha1 : (arr.getD 1 0).toNat = sig.length - 3 := by rw [dropLast_toArray_getD sig 1 (by omega), hlen1]
  have ha2 : arr.getD 2 0 = 0x02 := by rw [dropLast_toArray_getD sig 2 (by omega), hrtag]
  have ha3 : (arr.getD 3 0).toNat = lenR := by rw [dropLast_toArray_getD sig 3 (by omega)]
  have ha_p2 : arr.getD (4 + lenR) 0 = 0x02 := by
    rw [dropLast_toArray_getD sig (4 + lenR) (by omega), Nat.add_comm 4 lenR, hstag]
  have ha_s : (arr.getD (4 + lenR + 1) 0).toNat = lenS := by
    rw [show 4 + lenR + 1 = 5 + lenR by omega, dropLast_toArray_getD sig (5 + lenR) (by omega)]
  have hlb0 : (arr.getD 1 0).toNat &&& 0x80 = 0 :=
    nat_and_128_eq_zero_of_lt _ (by omega)
  have hlr_and : lenR &&& 0x80 = 0 :=
    nat_and_128_eq_zero_of_lt lenR (by omega)
  have hls_and : lenS &&& 0x80 = 0 :=
    nat_and_128_eq_zero_of_lt lenS (by omega)
  have hpR : Secp256k1.parseDerIntLen arr 3 = some (lenR, 4) := by
    unfold Secp256k1.parseDerIntLen
    have hnot : ¬(3 ≥ arr.size) := by omega
    simp only [hnot, ↓reduceIte, ha3, hlr_and, bne_self_eq_false, Bool.false_eq_true]
  have hpS : Secp256k1.parseDerIntLen arr (4 + lenR + 1) = some (lenS, 4 + lenR + 2) := by
    unfold Secp256k1.parseDerIntLen
    have hnot : ¬(4 + lenR + 1 ≥ arr.size) := by omega
    simp only [hnot, ↓reduceIte, ha_s, hls_and, bne_self_eq_false, Bool.false_eq_true]
  unfold Secp256k1.parseDerLax
  dsimp only
  have hsz0 : (arr.size == 0 || arr.getD 0 0 != 0x30) = false := by
    simp [ha0, show arr.size ≠ 0 by omega]
  have h1sz : ¬(1 ≥ arr.size) := by omega
  have h2sz : (2 ≥ arr.size || arr.getD 2 0 != 0x02) = false := by
    simp [ha2, show ¬(2 ≥ arr.size) by omega]
  have hr_le : ¬(lenR > arr.size - 4) := by omega
  have hp2_sz : (4 + lenR ≥ arr.size || arr.getD (4 + lenR) 0 != 0x02) = false := by
    simp [ha_p2, show ¬(4 + lenR ≥ arr.size) by omega]
  have hs_le : ¬(lenS > arr.size - (4 + lenR + 2)) := by omega
  simp only [show sig.dropLast.toArray = arr from rfl, hsz0, h1sz, hlb0, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, h2sz, hpR, hr_le, hp2_sz, hpS, hs_le]
  split
  · exact ⟨0, 0, rfl⟩
  · split
    · exact ⟨0, 0, rfl⟩
    · exact ⟨_, _, rfl⟩

private theorem definedHashtype_u8_iff :
    ∀ b : UInt8,
      (1 ≤ (b &&& (~~~0x80)).toNat && (b &&& (~~~0x80)).toNat ≤ 3) = true ↔
      (b = 0x01 ∨ b = 0x02 ∨ b = 0x03 ∨ b = 0x81 ∨ b = 0x82 ∨ b = 0x83) := by
  decide

private theorem definedHashtype_u8_mask_iff :
    ∀ b : UInt8,
      (1 ≤ (b &&& (~~~0x80)).toNat && (b &&& (~~~0x80)).toNat ≤ 3) = true ↔
      (b &&& 0x7f = 0x01 ∨ b &&& 0x7f = 0x02 ∨ b &&& 0x7f = 0x03) := by
  decide

theorem isDefinedHashtypeSignature_iff_bytes (sig : List UInt8) :
    isDefinedHashtypeSignature sig = true ↔
      ∃ b, sig.getLast? = some b ∧
        (b = 0x01 ∨ b = 0x02 ∨ b = 0x03 ∨ b = 0x81 ∨ b = 0x82 ∨ b = 0x83) := by
  unfold isDefinedHashtypeSignature
  cases h : sig.getLast? with
  | none => simp
  | some b =>
    simp only [Option.some.injEq, exists_eq_left']
    exact definedHashtype_u8_iff b

theorem isDefinedHashtypeSignature_iff_mask (sig : List UInt8) :
    isDefinedHashtypeSignature sig = true ↔
      ∃ b, sig.getLast? = some b ∧
        (b &&& 0x7f = 0x01 ∨ b &&& 0x7f = 0x02 ∨ b &&& 0x7f = 0x03) := by
  unfold isDefinedHashtypeSignature
  cases h : sig.getLast? with
  | none => simp
  | some b =>
    simp only [Option.some.injEq, exists_eq_left']
    exact definedHashtype_u8_mask_iff b

theorem isCompressedPubKey_iff_bytes (pk : List UInt8) :
    isCompressedPubKey pk = true ↔
      pk.length = 33 ∧ (pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03) := by
  unfold isCompressedPubKey
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]

theorem isCompressedOrUncompressedPubKey_iff_bytes (pk : List UInt8) :
    isCompressedOrUncompressedPubKey pk = true ↔
      (pk.length = 33 ∧ (pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03)) ∨
      (pk.length = 65 ∧ pk.getD 0 0 = 0x04) := by
  unfold isCompressedOrUncompressedPubKey
  by_cases hlt : pk.length < 33
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    omega
  · simp only [hlt, ↓reduceIte]
    by_cases h04 : pk.getD 0 0 = 0x04
    · simp only [h04, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · intro h65; exact Or.inr ⟨h65, trivial⟩
      · intro h
        rcases h with ⟨_, h23 | h23⟩ | ⟨h65, _⟩
        · exact absurd h23 (by decide)
        · exact absurd h23 (by decide)
        · exact h65
    · have h04f : (pk.getD 0 0 == 0x04) = false := beq_false_of_ne h04
      simp only [h04f, Bool.false_eq_true, ↓reduceIte]
      by_cases h23 : pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03
      · have h23t : (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03) = true := by
          rcases h23 with h | h <;> simp only [h, beq_self_eq_true, Bool.true_or, Bool.or_true]
        simp only [h23t, ↓reduceIte, beq_iff_eq]
        constructor
        · intro h33; exact Or.inl ⟨h33, h23⟩
        · intro h
          rcases h with ⟨h33, _⟩ | ⟨_, h4⟩
          · exact h33
          · exact absurd h4 h04
      · have h23f : (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨fun h => h23 (Or.inl h), fun h => h23 (Or.inr h)⟩
        simp only [h23f, Bool.false_eq_true, ↓reduceIte, false_iff]
        intro h
        rcases h with ⟨_, h'⟩ | ⟨_, h4⟩
        · exact h23 h'
        · exact h04 h4

theorem parsePubKey_prefix_classification (pk : List UInt8) (Q : Secp256k1.Point)
    (h : Secp256k1.parsePubKey pk = some Q) :
    isCompressedOrUncompressedPubKey pk = true ∨
      (pk.length = 65 ∧ (pk.getD 0 0 = 0x06 ∨ pk.getD 0 0 = 0x07)) := by
  unfold Secp256k1.parsePubKey at h
  by_cases h33 : pk.length = 33
  · simp only [h33, beq_self_eq_true, ↓reduceIte] at h
    by_cases h23 : pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03
    · left
      exact (isCompressedOrUncompressedPubKey_iff_bytes pk).mpr (Or.inl ⟨h33, h23⟩)
    · have h23f : (pk.getD 0 0 == 0x02 || pk.getD 0 0 == 0x03) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        exact ⟨fun h' => h23 (Or.inl h'), fun h' => h23 (Or.inr h')⟩
      simp only [h23f, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · have h33f : (pk.length == 33) = false := beq_false_of_ne h33
    simp only [h33f, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h65 : pk.length = 65
    · simp only [h65, beq_self_eq_true, ↓reduceIte] at h
      by_cases h04 : pk.getD 0 0 = 0x04
      · left
        exact (isCompressedOrUncompressedPubKey_iff_bytes pk).mpr (Or.inr ⟨h65, h04⟩)
      · by_cases h67 : pk.getD 0 0 = 0x06 ∨ pk.getD 0 0 = 0x07
        · right
          exact ⟨h65, h67⟩
        · have hf : (pk.getD 0 0 == 0x04 || pk.getD 0 0 == 0x06 || pk.getD 0 0 == 0x07) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
            exact ⟨⟨h04, fun h' => h67 (Or.inl h')⟩, fun h' => h67 (Or.inr h')⟩
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
          cases h
    · have h65f : (pk.length == 65) = false := beq_false_of_ne h65
      simp only [h65f, Bool.false_eq_true, ↓reduceIte] at h
      cases h

theorem checkSignatureEncoding_ok_iff (sig : List UInt8) (flags : VerifyFlags) (checker : Checker) :
    checkSignatureEncoding sig flags checker = .ok () ↔
      sig = [] ∨
      (((flags.derSig = true ∨ flags.lowS = true ∨ flags.strictEnc = true) → isValidSignatureEncoding sig = true) ∧
       (flags.lowS = true → checker.checkLowS sig.dropLast = true) ∧
       (flags.strictEnc = true → isDefinedHashtypeSignature sig = true)) := by
  cases sig with
  | nil =>
    simp [checkSignatureEncoding]
  | cons b bs =>
    unfold checkSignatureEncoding
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_ne_nil, false_or]
    cases hd : flags.derSig <;> cases hl : flags.lowS <;> cases hs : flags.strictEnc <;>
      cases hv : isValidSignatureEncoding (b :: bs) <;>
      cases hls : checker.checkLowS (b :: bs).dropLast <;>
      cases hht : isDefinedHashtypeSignature (b :: bs) <;> simp

theorem checkSignatureEncoding_ok_semantic
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sig : List UInt8) (flags : VerifyFlags) (hne : sig ≠ [])
    (hok : checkSignatureEncoding sig flags (realTransactionChecker tx nIn amount txdata) = .ok ()) :
    ((flags.derSig = true ∨ flags.lowS = true ∨ flags.strictEnc = true) →
      ∃ r s, Secp256k1.parseDerLax sig.dropLast = some (r, s)) ∧
    (flags.lowS = true →
      ∃ r s, Secp256k1.parseDerLax sig.dropLast = some (r, s) ∧ s ≤ Secp256k1.halfN) ∧
    (flags.strictEnc = true →
      ∃ b, sig.getLast? = some b ∧
        (b = 0x01 ∨ b = 0x02 ∨ b = 0x03 ∨ b = 0x81 ∨ b = 0x82 ∨ b = 0x83)) := by
  have h := (checkSignatureEncoding_ok_iff sig flags _).mp hok
  rcases h with rfl | ⟨hder, hls, hht⟩
  · exact absurd rfl hne
  · refine ⟨fun hfl => isValidSignatureEncoding_implies_parseDerLax sig (hder hfl), ?_, ?_⟩
    · intro hlow
      have hchk := hls hlow
      simp only [realTransactionChecker, transactionChecker] at hchk
      cases hp : Secp256k1.parseDerLax sig.dropLast with
      | none =>
        rw [Secp256k1.checkLowS_none _ hp] at hchk
        cases hchk
      | some rs =>
        rcases rs with ⟨r, s⟩
        rw [Secp256k1.checkLowS_some _ r s hp] at hchk
        exact ⟨r, s, rfl, of_decide_eq_true hchk⟩
    · intro hst
      exact (isDefinedHashtypeSignature_iff_bytes sig).mp (hht hst)

theorem checkPubKeyEncoding_ok_bytes (pk : List UInt8) (flags : VerifyFlags) (sv : SigVersion) :
    checkPubKeyEncoding pk flags sv = .ok () ↔
      (flags.strictEnc = true →
        (pk.length = 33 ∧ (pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03)) ∨
        (pk.length = 65 ∧ pk.getD 0 0 = 0x04)) ∧
      (flags.witnessPubKeyType = true → sv = .witnessV0 →
        pk.length = 33 ∧ (pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03)) := by
  rw [← isCompressedOrUncompressedPubKey_iff_bytes, ← isCompressedPubKey_iff_bytes]
  unfold checkPubKeyEncoding
  cases hs : flags.strictEnc <;> cases hw : flags.witnessPubKeyType <;> cases sv <;>
    cases hcu : isCompressedOrUncompressedPubKey pk <;> cases hc : isCompressedPubKey pk <;> simp

theorem evalChecksigPreTapscript_rejects_invalid_der
    (sig pk codeSub : List UInt8) (flags : VerifyFlags) (checker : Checker) (sv : SigVersion)
    (hpre : sv ≠ .base ∨ flags.constScriptCode = false)
    (hne : sig ≠ [])
    (hflag : flags.derSig = true ∨ flags.lowS = true ∨ flags.strictEnc = true)
    (hbad : isValidSignatureEncoding sig = false) :
    evalChecksigPreTapscript sig pk codeSub flags checker sv = .error .sigDer := by
  have herr : checkSignatureEncoding sig flags checker = .error .sigDer := by
    cases sig with
    | nil => exact absurd rfl hne
    | cons b bs =>
      unfold checkSignatureEncoding
      have hf : (flags.derSig || flags.lowS || flags.strictEnc) = true := by
        rcases hflag with h | h | h <;> simp [h]
      simp [hf, hbad]
  unfold evalChecksigPreTapscript
  rcases hpre with hsv | hcs
  · have hsvf : (sv == .base) = false := by cases sv <;> simp_all
    simp [hsvf, herr, bind, Except.bind]
  · cases sv <;> simp [hcs, herr, bind, Except.bind]

theorem evalChecksigPreTapscript_rejects_high_s_real
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sig pk codeSub : List UInt8) (flags : VerifyFlags) (sv : SigVersion)
    (hpre : sv ≠ .base ∨ flags.constScriptCode = false)
    (hne : sig ≠ []) (hlow : flags.lowS = true)
    (hder : isValidSignatureEncoding sig = true)
    (r s : Nat) (hp : Secp256k1.parseDerLax sig.dropLast = some (r, s))
    (hhigh : Secp256k1.halfN < s) :
    evalChecksigPreTapscript sig pk codeSub flags (realTransactionChecker tx nIn amount txdata) sv =
      .error .sigHighS := by
  have hchk : (realTransactionChecker tx nIn amount txdata).checkLowS sig.dropLast = false := by
    simp only [realTransactionChecker, transactionChecker]
    rw [Secp256k1.checkLowS_some _ r s hp]
    simp [show ¬(s ≤ Secp256k1.halfN) by omega]
  have herr : checkSignatureEncoding sig flags (realTransactionChecker tx nIn amount txdata) = .error .sigHighS := by
    cases sig with
    | nil => exact absurd rfl hne
    | cons b bs =>
      unfold checkSignatureEncoding
      simp [hlow, hder, hchk]
  unfold evalChecksigPreTapscript
  rcases hpre with hsv | hcs
  · have hsvf : (sv == .base) = false := by cases sv <;> simp_all
    simp [hsvf, herr, bind, Except.bind]
  · cases sv <;> simp [hcs, herr, bind, Except.bind]

theorem evalChecksigPreTapscript_rejects_bad_hashtype
    (sig pk codeSub : List UInt8) (flags : VerifyFlags) (checker : Checker) (sv : SigVersion)
    (hpre : sv ≠ .base ∨ flags.constScriptCode = false)
    (hne : sig ≠ []) (hstrict : flags.strictEnc = true)
    (hder : isValidSignatureEncoding sig = true)
    (hlow : flags.lowS = true → checker.checkLowS sig.dropLast = true)
    (hbad : ∀ b, sig.getLast? = some b →
      b ≠ 0x01 ∧ b ≠ 0x02 ∧ b ≠ 0x03 ∧ b ≠ 0x81 ∧ b ≠ 0x82 ∧ b ≠ 0x83) :
    evalChecksigPreTapscript sig pk codeSub flags checker sv = .error .sigHashType := by
  have hhtf : isDefinedHashtypeSignature sig = false := by
    cases h : isDefinedHashtypeSignature sig with
    | false => rfl
    | true =>
      obtain ⟨b, hlast, hb⟩ := (isDefinedHashtypeSignature_iff_bytes sig).mp h
      have hne' := hbad b hlast
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hne'
  have herr : checkSignatureEncoding sig flags checker = .error .sigHashType := by
    cases sig with
    | nil => exact absurd rfl hne
    | cons b bs =>
      unfold checkSignatureEncoding
      cases hl : flags.lowS
      · simp [hstrict, hder, hhtf]
      · simp [hstrict, hder, hlow hl, hhtf]
  unfold evalChecksigPreTapscript
  rcases hpre with hsv | hcs
  · have hsvf : (sv == .base) = false := by cases sv <;> simp_all
    simp [hsvf, herr, bind, Except.bind]
  · cases sv <;> simp [hcs, herr, bind, Except.bind]

theorem evalChecksigPreTapscript_rejects_uncompressed_witnessV0
    (sig pk codeSub : List UInt8) (flags : VerifyFlags) (checker : Checker)
    (hsig : checkSignatureEncoding sig flags checker = .ok ())
    (hw : flags.witnessPubKeyType = true)
    (hpk65 : pk.length = 65) (h04 : pk.getD 0 0 = 0x04) :
    evalChecksigPreTapscript sig pk codeSub flags checker .witnessV0 = .error .witnessPubkeyType := by
  have hcu : isCompressedOrUncompressedPubKey pk = true :=
    (isCompressedOrUncompressedPubKey_iff_bytes pk).mpr (Or.inr ⟨hpk65, h04⟩)
  have hcf : isCompressedPubKey pk = false := by
    cases h : isCompressedPubKey pk with
    | false => rfl
    | true =>
      have h33 := ((isCompressedPubKey_iff_bytes pk).mp h).1
      omega
  have herr : checkPubKeyEncoding pk flags .witnessV0 = .error .witnessPubkeyType := by
    unfold checkPubKeyEncoding
    simp [hcu, hw, hcf]
  unfold evalChecksigPreTapscript
  simp [hsig, herr, bind, Except.bind]

theorem evalChecksigPreTapscript_ok_enforces_encodings_real
    (tx : Tx) (nIn : Nat) (amount : Int64) (txdata : Option PrecomputedTxData)
    (sig pk codeSub : List UInt8) (flags : VerifyFlags) (sv : SigVersion) (b : Bool)
    (hok : evalChecksigPreTapscript sig pk codeSub flags (realTransactionChecker tx nIn amount txdata) sv = .ok b) :
    (sig ≠ [] → (flags.derSig = true ∨ flags.lowS = true ∨ flags.strictEnc = true) →
      ∃ r s, Secp256k1.parseDerLax sig.dropLast = some (r, s)) ∧
    (sig ≠ [] → flags.lowS = true →
      ∃ r s, Secp256k1.parseDerLax sig.dropLast = some (r, s) ∧ s ≤ Secp256k1.halfN) ∧
    (sig ≠ [] → flags.strictEnc = true →
      ∃ ht, sig.getLast? = some ht ∧
        (ht = 0x01 ∨ ht = 0x02 ∨ ht = 0x03 ∨ ht = 0x81 ∨ ht = 0x82 ∨ ht = 0x83)) ∧
    (flags.strictEnc = true →
      (pk.length = 33 ∧ (pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03)) ∨
      (pk.length = 65 ∧ pk.getD 0 0 = 0x04)) ∧
    (flags.witnessPubKeyType = true → sv = .witnessV0 →
      pk.length = 33 ∧ (pk.getD 0 0 = 0x02 ∨ pk.getD 0 0 = 0x03)) := by
  unfold evalChecksigPreTapscript at hok
  have hsig_pk : checkSignatureEncoding sig flags (realTransactionChecker tx nIn amount txdata) = .ok () ∧
      checkPubKeyEncoding pk flags sv = .ok () := by
    simp only [bind, Except.bind] at hok
    split at hok
    · split at hok
      · cases hok
      · cases hs : checkSignatureEncoding sig flags (realTransactionChecker tx nIn amount txdata) with
        | error e => simp [hs] at hok
        | ok u =>
          cases u
          simp only [hs] at hok
          cases hp : checkPubKeyEncoding pk flags sv with
          | error e => simp [hp] at hok
          | ok u2 => cases u2; exact ⟨rfl, rfl⟩
    · cases hs : checkSignatureEncoding sig flags (realTransactionChecker tx nIn amount txdata) with
      | error e => simp [hs] at hok
      | ok u =>
        cases u
        simp only [hs] at hok
        cases hp : checkPubKeyEncoding pk flags sv with
        | error e => simp [hp] at hok
        | ok u2 => cases u2; exact ⟨rfl, rfl⟩
  have hpk := (checkPubKeyEncoding_ok_bytes pk flags sv).mp hsig_pk.2
  refine ⟨fun hne hfl => (checkSignatureEncoding_ok_semantic tx nIn amount txdata sig flags hne hsig_pk.1).1 hfl,
    fun hne hlow => (checkSignatureEncoding_ok_semantic tx nIn amount txdata sig flags hne hsig_pk.1).2.1 hlow,
    fun hne hst => (checkSignatureEncoding_ok_semantic tx nIn amount txdata sig flags hne hsig_pk.1).2.2 hst,
    hpk.1, hpk.2⟩

end Verify
