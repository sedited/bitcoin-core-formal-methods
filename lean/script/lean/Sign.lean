import Common.Bytes
import Ripemd160Sha1
import SigHash
import Secp256k1
import Verify
import Solver

namespace Sign

open Bytes Sha256 SigHash Secp256k1 Verify Solver

def standardFlags : VerifyFlags :=
  { p2sh := true
    strictEnc := true
    derSig := true
    lowS := true
    nullDummy := true
    sigPushOnly := false
    minimalData := true
    discourageUpgradableNops := true
    cleanStack := true
    checkLockTimeVerify := true
    checkSequenceVerify := true
    witness := true
    discourageUpgradableWitnessProgram := true
    minimalIf := true
    nullFail := true
    witnessPubKeyType := true
    constScriptCode := true
    taproot := true
    discourageUpgradableTaprootVersion := true
    discourageOpSuccess := true
    discourageUpgradablePubKeyType := true }

structure TaprootSpendData where
  internalKey : List UInt8 := []
  merkleRoot : List UInt8 := List.replicate 32 0
  scripts : List (List UInt8 × UInt8 × List (List UInt8)) := []
  deriving DecidableEq, Repr

structure SignatureData where
  complete : Bool := false
  witness : Bool := false
  scriptSig : List UInt8 := []
  redeemScript : List UInt8 := []
  witnessScript : List UInt8 := []
  scriptWitness : List (List UInt8) := []
  signatures : List (List UInt8 × List UInt8 × List UInt8) := []
  taprootKeyPathSig : List UInt8 := []
  taprootScriptSigs : List ((List UInt8 × List UInt8) × List UInt8) := []
  trSpendData : TaprootSpendData := {}
  deriving DecidableEq, Repr

structure SigningProvider where
  getPubKey : List UInt8 → Option (List UInt8) := fun _ => none
  getCScript : List UInt8 → Option (List UInt8) := fun _ => none
  getTaprootSpendData : List UInt8 → Option TaprootSpendData := fun _ => none

structure SignatureCreator where
  checker : Checker
  createSig : List UInt8 → List UInt8 → SigVersion → Option (List UInt8)
  createSchnorrSig : List UInt8 → Option (List UInt8) → Option (List UInt8) → SigVersion → Option (List UInt8)

def lookupSig (sigs : List (List UInt8 × List UInt8 × List UInt8)) (keyId : List UInt8) :
    Option (List UInt8 × List UInt8) :=
  match sigs.find? (fun p => p.1 == keyId) with
  | some (_, pk, sig) => some (pk, sig)
  | none => none

def insertSigIfAbsent (sigs : List (List UInt8 × List UInt8 × List UInt8))
    (keyId pk sig : List UInt8) : List (List UInt8 × List UInt8 × List UInt8) :=
  if sigs.any (fun p => p.1 == keyId) then sigs
  else sigs ++ [(keyId, pk, sig)]

def mergeSigMaps (a b : List (List UInt8 × List UInt8 × List UInt8)) :
    List (List UInt8 × List UInt8 × List UInt8) :=
  b.foldl (fun acc e => insertSigIfAbsent acc e.1 e.2.1 e.2.2) a

def lookupTapSig (sigs : List ((List UInt8 × List UInt8) × List UInt8))
    (xpk leafHash : List UInt8) : Option (List UInt8) :=
  match sigs.find? (fun p => p.1.1 == xpk && p.1.2 == leafHash) with
  | some (_, sig) => some sig
  | none => none

def insertTapSig (sigs : List ((List UInt8 × List UInt8) × List UInt8))
    (xpk leafHash sig : List UInt8) : List ((List UInt8 × List UInt8) × List UInt8) :=
  if sigs.any (fun p => p.1.1 == xpk && p.1.2 == leafHash) then sigs
  else sigs ++ [((xpk, leafHash), sig)]

def getCScript (provider : SigningProvider) (sd : SignatureData) (scriptId : List UInt8) :
    Option (List UInt8) :=
  match provider.getCScript scriptId with
  | some sc => some sc
  | none =>
    if !sd.redeemScript.isEmpty && hash160 sd.redeemScript == scriptId then some sd.redeemScript
    else if !sd.witnessScript.isEmpty && hash160 sd.witnessScript == scriptId then some sd.witnessScript
    else none

def getPubKey (provider : SigningProvider) (sd : SignatureData) (keyId : List UInt8) :
    Option (List UInt8) :=
  match lookupSig sd.signatures keyId with
  | some (pk, _) => some pk
  | none => provider.getPubKey keyId

def createSigStep (creator : SignatureCreator) (sd : SignatureData)
    (pk scriptCode : List UInt8) (sv : SigVersion) : Option (List UInt8 × SignatureData) :=
  let keyId := hash160 pk
  match lookupSig sd.signatures keyId with
  | some (_, sig) => some (sig, sd)
  | none =>
    match creator.createSig keyId scriptCode sv with
    | some sig =>
      some (sig, { sd with signatures := insertSigIfAbsent sd.signatures keyId pk sig })
    | none => none

def createTapScriptSigStep (creator : SignatureCreator) (sd : SignatureData)
    (xpk leafHash : List UInt8) : Option (List UInt8 × SignatureData) :=
  match lookupTapSig sd.taprootScriptSigs xpk leafHash with
  | some sig => some (sig, sd)
  | none =>
    match creator.createSchnorrSig xpk (some leafHash) none .tapscript with
    | some sig =>
      some (sig, { sd with taprootScriptSigs := insertTapSig sd.taprootScriptSigs xpk leafHash sig })
    | none => none

def signTaprootScript (creator : SignatureCreator) (sd : SignatureData)
    (leafVer : UInt8) (script : List UInt8) : Option (List (List UInt8) × SignatureData) :=
  if leafVer != 0xc0 then none
  else
    let leafHash := computeTapleafHash leafVer script
    if script.length == 34 && script.getD 0 0 == 32 && script.getD 33 0 == 0xac then
      let xpk := (script.drop 1).take 32
      match createTapScriptSigStep creator sd xpk leafHash with
      | some (sig, sd') => some ([sig], sd')
      | none => none
    else
      match matchMultiA script with
      | some (thres, pks) =>
        let (sigsRev, count, sd') :=
          pks.foldl
            (fun (acc : List (List UInt8) × Nat × SignatureData) xpk =>
              if acc.2.1 < thres then
                match createTapScriptSigStep creator acc.2.2 xpk leafHash with
                | some (sig, sd1) => (sig :: acc.1, acc.2.1 + 1, sd1)
                | none => ([] :: acc.1, acc.2.1, acc.2.2)
              else
                ([] :: acc.1, acc.2.1, acc.2.2))
            ([], 0, sd)
        if count == thres then some (sigsRev, sd') else none
      | none => none

def signTaproot (provider : SigningProvider) (creator : SignatureCreator)
    (outputKey : List UInt8) (sd : SignatureData) : Bool × List (List UInt8) × SignatureData :=
  let trData :=
    match provider.getTaprootSpendData outputKey with
    | some d => d
    | none => sd.trSpendData
  let sd0 := { sd with trSpendData := trData }
  let kpSig1 :=
    if !sd0.taprootKeyPathSig.isEmpty then sd0.taprootKeyPathSig
    else if trData.internalKey.length == 32 then
      match creator.createSchnorrSig trData.internalKey none (some trData.merkleRoot) .taproot with
      | some s => s
      | none => []
    else []
  let kpSig2 :=
    if !kpSig1.isEmpty then kpSig1
    else
      match creator.createSchnorrSig outputKey none none .taproot with
      | some s => s
      | none => []
  if !kpSig2.isEmpty then
    (true, [kpSig2], { sd0 with taprootKeyPathSig := kpSig2 })
  else
    let (best, sdFinal) :=
      trData.scripts.foldl
        (fun (acc : Option (List (List UInt8)) × SignatureData) entry =>
          let (sc, lver, cbs) := entry
          match cbs with
          | [] => acc
          | cb :: _ =>
            match signTaprootScript creator acc.2 lver sc with
            | none => acc
            | some (stk, sd1) =>
              let cand := stk ++ [sc, cb]
              match acc.1 with
              | none => (some cand, sd1)
              | some cur =>
                if witnessSerializeSize cand < witnessSerializeSize cur then (some cand, sd1)
                else (some cur, sd1))
        (none, sd0)
    match best with
    | some res => (true, res, sdFinal)
    | none => (false, [], sdFinal)

def pushAll (values : List (List UInt8)) : List UInt8 :=
  (values.map fun v =>
    match v with
    | [] => [0x00]
    | [b] =>
      if 1 ≤ b.toNat && b.toNat ≤ 16 then [UInt8.ofNat (0x50 + b.toNat)]
      else if b == 0x81 then [0x4f]
      else scriptPush v
    | _ => scriptPush v).flatten

def combineMultisigAux (req : Nat) (pks : List (List UInt8))
    (sigs : List (List UInt8 × List UInt8 × List UInt8))
    (acc : List (List UInt8)) : List (List UInt8) :=
  match pks with
  | [] => acc
  | pk :: rest =>
    if acc.length < req + 1 then
      match lookupSig sigs (hash160 pk) with
      | some (_, sig) => combineMultisigAux req rest sigs (acc ++ [sig])
      | none => combineMultisigAux req rest sigs acc
    else
      acc

def combineMultisig (req : Nat) (pks : List (List UInt8))
    (sigs : List (List UInt8 × List UInt8 × List UInt8)) : Bool × List (List UInt8) :=
  let collected := combineMultisigAux req pks sigs [[]]
  let ok := collected.length == req + 1
  let padded := collected ++ List.replicate (req + 1 - collected.length) []
  (ok, padded)

def signStep (provider : SigningProvider) (creator : SignatureCreator)
    (scriptPubKey : List UInt8) (sv : SigVersion) (sd : SignatureData) :
    Bool × List (List UInt8) × TxoutType × SignatureData :=
  let (whichType, sols) := solver scriptPubKey
  match whichType with
  | .nonstandard | .nullData | .witnessUnknown => (false, [], whichType, sd)
  | .anchor => (true, [], .anchor, sd)
  | .pubkey =>
    let pk := sols.getD 0 []
    match createSigStep creator sd pk scriptPubKey sv with
    | some (sig, sd') => (true, [sig], .pubkey, sd')
    | none => (false, [], .pubkey, sd)
  | .pubkeyhash =>
    let keyId := sols.getD 0 []
    match getPubKey provider sd keyId with
    | none => (false, [], .pubkeyhash, sd)
    | some pk =>
      match createSigStep creator sd pk scriptPubKey sv with
      | some (sig, sd') => (true, [sig, pk], .pubkeyhash, sd')
      | none => (false, [], .pubkeyhash, sd)
  | .scripthash =>
    let h160 := sols.getD 0 []
    match getCScript provider sd h160 with
    | some redeem => (true, [redeem], .scripthash, sd)
    | none => (false, [], .scripthash, sd)
  | .multisig =>
    let req := ((sols.getD 0 []).getD 0 0).toNat
    let pks := (sols.drop 1).dropLast
    let (ret, sd') :=
      pks.foldl
        (fun (acc : List (List UInt8) × SignatureData) pk =>
          match createSigStep creator acc.2 pk scriptPubKey sv with
          | some (sig, sd1) =>
            if acc.1.length < req + 1 then (acc.1 ++ [sig], sd1)
            else (acc.1, sd1)
          | none => acc)
        ([[]], sd)
    let ok := ret.length == req + 1
    let padded := ret ++ List.replicate (req + 1 - ret.length) []
    (ok, padded, .multisig, sd')
  | .witnessV0Keyhash =>
    (true, [sols.getD 0 []], .witnessV0Keyhash, sd)
  | .witnessV0Scripthash =>
    let h256 := sols.getD 0 []
    match getCScript provider sd (ripemd160 h256) with
    | some ws => (true, [ws], .witnessV0Scripthash, sd)
    | none => (false, [], .witnessV0Scripthash, sd)
  | .witnessV1Taproot =>
    let outKey := sols.getD 0 []
    let (ok, res, sd') := signTaproot provider creator outKey sd
    (ok, res, .witnessV1Taproot, sd')

def produceSignature (provider : SigningProvider) (creator : SignatureCreator)
    (fromPubKey : List UInt8) (sd : SignatureData) : Bool × SignatureData :=
  if sd.complete then (true, sd)
  else
    let (solved0, res0, wt0, sd0) := signStep provider creator fromPubKey .base sd
    let (solved1, res1, wt1, sd1, isP2sh, subscript) :=
      if solved0 && wt0 == .scripthash then
        let sub := res0.getD 0 []
        let sd' := { sd0 with redeemScript := sub }
        let (s', r', w', sd'') := signStep provider creator sub .base sd'
        (solved0 && s' && w' != .scripthash, r', w', sd'', true, sub)
      else
        (solved0, res0, wt0, sd0, false, [])
    let (solved2, res2, sd2) :=
      if solved1 && wt1 == .witnessV0Keyhash then
        let kh := res1.getD 0 []
        let ws := [0x76, 0xa9] ++ scriptPush kh ++ [0x88, 0xac]
        let (s', r', _, sd') := signStep provider creator ws .witnessV0 sd1
        (solved1 && s', [], { sd' with scriptWitness := r', witness := true })
      else if solved1 && wt1 == .witnessV0Scripthash then
        let ws := res1.getD 0 []
        let sd' := { sd1 with witnessScript := ws }
        let (s', r', subType, sd'') := signStep provider creator ws .witnessV0 sd'
        let okSub := solved1 && s' && subType != .scripthash &&
          subType != .witnessV0Scripthash && subType != .witnessV0Keyhash
        (okSub, [], { sd'' with scriptWitness := r' ++ [ws], witness := true })
      else if wt1 == .witnessV1Taproot && !isP2sh then
        let sd' :=
          if solved1 then { sd1 with witness := true, scriptWitness := res1 }
          else { sd1 with witness := true }
        (solved1, [], sd')
      else if solved1 && wt1 == .witnessUnknown then
        (solved1, res1, { sd1 with witness := true })
      else
        (solved1, res1, sd1)
    let sd3 := if !sd2.witness then { sd2 with scriptWitness := [] } else sd2
    let finalRes := if isP2sh then res2 ++ [subscript] else res2
    let ss := pushAll finalRes
    let sd4 := { sd3 with scriptSig := ss }
    let ok := solved2 && (match verifyScript ss fromPubKey sd4.scriptWitness standardFlags creator.checker with
      | .ok () => true
      | .error _ => false)
    let sd5 := { sd4 with complete := ok }
    (ok, sd5)

def mergeSignatureData (a b : SignatureData) : SignatureData :=
  if a.complete then a
  else if b.complete then b
  else
    { a with
      redeemScript := if a.redeemScript.isEmpty && !b.redeemScript.isEmpty then b.redeemScript else a.redeemScript
      witnessScript := if a.witnessScript.isEmpty && !b.witnessScript.isEmpty then b.witnessScript else a.witnessScript
      signatures := mergeSigMaps a.signatures b.signatures }

def combineSignatures (provider : SigningProvider) (creator : SignatureCreator)
    (fromPubKey : List UInt8) (a b : SignatureData) : SignatureData :=
  let merged := mergeSignatureData a b
  (produceSignature provider creator fromPubKey merged).2

def updateInput (ti : TxIn) (sd : SignatureData) : TxIn :=
  { ti with scriptSig := sd.scriptSig, scriptWitness := sd.scriptWitness }

structure LogM (α : Type) where
  log : List (List UInt8 × List UInt8)
  res : Except ScriptError α

def LogM.bind' {α β : Type} (x : LogM α) (f : α → LogM β) : LogM β :=
  match x.res with
  | .error e => ⟨x.log, .error e⟩
  | .ok a => ⟨x.log ++ (f a).log, (f a).res⟩

instance : Monad LogM where
  pure a := ⟨[], .ok a⟩
  bind := LogM.bind'

def LogM.lift {α : Type} (e : Except ScriptError α) : LogM α := ⟨[], e⟩

def LogM.tell (l : List (List UInt8 × List UInt8)) : LogM Unit := ⟨l, .ok ()⟩

theorem LogM.res_pure {α : Type} (a : α) : (pure a : LogM α).res = .ok a := rfl

theorem LogM.res_bind {α β : Type} (x : LogM α) (f : α → LogM β) :
    (x >>= f).res = (x.res >>= fun a => (f a).res) := by
  rcases x with ⟨l, r⟩
  cases r <;> rfl

theorem LogM.res_lift {α : Type} (e : Except ScriptError α) : (LogM.lift e).res = e := rfl

theorem LogM.res_tell (l : List (List UInt8 × List UInt8)) : (LogM.tell l).res = .ok () := rfl

theorem LogM.log_bind {α β : Type} (x : LogM α) (f : α → LogM β) :
    (x >>= f).log = (match x.res with | .error _ => x.log | .ok a => x.log ++ (f a).log) := by
  rcases x with ⟨l, r⟩
  cases r <;> rfl

def multisigLoopLog (sigs pks : List (List UInt8)) (scriptCode : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) : List (List UInt8 × List UInt8) :=
  match sigs with
  | [] => []
  | sig :: restSigs =>
    if sigs.length > pks.length then []
    else
      match pks with
      | [] => []
      | pk :: restPks =>
        match checkSignatureEncoding sig flags checker, checkPubKeyEncoding pk flags sv with
        | .ok (), .ok () =>
          if checker.checkECDSA sig pk scriptCode sv then
            (pk, sig) :: multisigLoopLog restSigs restPks scriptCode flags checker sv
          else if sigs.length > restPks.length then []
          else multisigLoopLog (sig :: restSigs) restPks scriptCode flags checker sv
        | _, _ => []

def multisigCallArgs (st0 : EvalState) (flags : VerifyFlags) (sv : SigVersion) :
    Option (List (List UInt8) × List (List UInt8) × List UInt8) :=
  match st0.stack with
  | [] => none
  | nKeysBytes :: r1 =>
    match ScriptNum.decode nKeysBytes flags.minimalData 4 with
    | none => none
    | some nkInt =>
      if nkInt < 0 || nkInt > 20 then none
      else
        let nkNat := (ScriptNum.getInt nkInt).toNat
        if st0.nOpCount + nkNat > 201 then none
        else if r1.length < nkNat then none
        else
          match r1.drop nkNat with
          | [] => none
          | nSigsBytes :: r2 =>
            match ScriptNum.decode nSigsBytes flags.minimalData 4 with
            | none => none
            | some nsInt =>
              if nsInt < 0 || nsInt > nkInt then none
              else
                let nsNat := (ScriptNum.getInt nsInt).toNat
                if r2.length < nsNat + 1 then none
                else
                  let sigs := r2.take nsNat
                  match findAndDeleteSigs sigs st0.pbegincodehash flags sv with
                  | .ok sc => some (sigs, r1.take nkNat, sc)
                  | .error _ => none

def opEcdsaLog (st : EvalState) (op : UInt8) (pushData : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) : List (List UInt8 × List UInt8) :=
  if pushData.length > 520 then []
  else
    match nextOpCount sv op st.nOpCount with
    | .error _ => []
    | .ok nOpCount' =>
      if isDisabledOpcode op || sv == .tapscript || !st.vfExec.allTrue then []
      else
        let st0 := { st with nOpCount := nOpCount' }
        if op.toNat == 0xac || op.toNat == 0xad then
          match st0.stack with
          | pk :: sig :: _ =>
            match evalChecksigPreTapscript sig pk st0.pbegincodehash flags checker sv with
            | .ok true => [(pk, sig)]
            | _ => []
          | _ => []
        else if op.toNat == 0xae || op.toNat == 0xaf then
          match multisigCallArgs st0 flags sv with
          | some (sigs, pks, sc) => multisigLoopLog sigs pks sc flags checker sv
          | none => []
        else []

def evalScriptLoopL (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) : LogM EvalState :=
  if rem.isEmpty then pure st
  else
    match h : getScriptOp rem with
    | .err _ => LogM.lift (.error .badOpcode)
    | .ok op pushData rest =>
      have _ := getScriptOp_rest_lt h
      LogM.tell (opEcdsaLog st op pushData flags checker sv) >>= fun _ =>
        match evalOneOp st op pushData rest flags checker sv with
        | .error e => LogM.lift (.error e)
        | .ok st' => evalScriptLoopL rest st' flags checker sv
termination_by rem.length

def evalScriptL (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) (execdata : ExecData) :
    LogM (List (List UInt8) × ExecData) := do
  if (sv == .base || sv == .witnessV0) && script.length > 10000 then
    LogM.lift (.error .scriptSize)
  let ed0 := { execdata with codeseparatorPos := 0xffffffff, codeseparatorPosInit := true }
  let st0 : EvalState :=
    { stack := stack
      altstack := []
      vfExec := ⟨0, none⟩
      pbegincodehash := script
      nOpCount := 0
      opcodePos := 0
      execdata := ed0 }
  let stEnd ← evalScriptLoopL script st0 flags checker sv
  if !stEnd.vfExec.empty then
    LogM.lift (.error .unbalancedConditional)
  else
    pure (stEnd.stack, stEnd.execdata)

def executeWitnessScriptL (stack : List (List UInt8)) (execScript : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (checker : Checker) (execdata : ExecData) :
    LogM Unit :=
  if sv == .tapscript then
    LogM.lift (executeWitnessScript stack execScript flags sv checker execdata)
  else if stack.any (fun elem => elem.length > 520) then
    LogM.lift (.error .pushSize)
  else
    evalScriptL stack execScript flags checker sv execdata >>= fun r =>
      if r.1.length != 1 then LogM.lift (.error .cleanStack)
      else
        match r.1 with
        | [top] => if !castToBool top then LogM.lift (.error .evalFalse) else pure ()
        | _ => LogM.lift (.error .cleanStack)

def verifyWitnessProgramL (witness : List (List UInt8)) (witVer : Nat) (program : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (isP2sh : Bool) : LogM Unit :=
  if witVer == 0 then
    if program.length == 32 then
      match witness.reverse with
      | [] => LogM.lift (.error .witnessProgramWitnessEmpty)
      | execScript :: restStack =>
        if sha256 execScript != program then LogM.lift (.error .witnessProgramMismatch)
        else executeWitnessScriptL restStack execScript flags .witnessV0 checker {}
    else if program.length == 20 then
      if witness.reverse.length != 2 then LogM.lift (.error .witnessProgramMismatch)
      else
        executeWitnessScriptL witness.reverse ([0x76, 0xa9, 0x14] ++ program ++ [0x88, 0xac])
          flags .witnessV0 checker {}
    else
      LogM.lift (.error .witnessProgramWrongLength)
  else
    LogM.lift (verifyWitnessProgram witness witVer program flags checker isP2sh)

def topTrue (stack : List (List UInt8)) : Bool :=
  match stack with
  | [] => false
  | top :: _ => castToBool top

def verifyScriptLog (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (checker : Checker) : List (List UInt8 × List UInt8) :=
  if flags.sigPushOnly && !isPushOnly scriptSig then []
  else
    let l0 := (evalScriptL [] scriptSig flags checker .base {}).log
    match evalScript [] scriptSig flags checker .base {} with
    | .error _ => l0
    | .ok (stack0, _) =>
      let l1 := (evalScriptL stack0 scriptPubKey flags checker .base {}).log
      match evalScript stack0 scriptPubKey flags checker .base {} with
      | .error _ => l0 ++ l1
      | .ok (stack1, _) =>
        if !topTrue stack1 then l0 ++ l1
        else
          let (lw, wok) : List (List UInt8 × List UInt8) × Bool :=
            if flags.witness then
              match isWitnessProgram scriptPubKey with
              | some (wv, wp) =>
                if !scriptSig.isEmpty then ([], false)
                else
                  ((verifyWitnessProgramL witness wv wp flags checker false).log,
                    (verifyWitnessProgram witness wv wp flags checker false).toBool)
              | none => ([], true)
            else ([], true)
          if !wok then l0 ++ l1 ++ lw
          else
            let lp :=
              if flags.p2sh && isPayToScriptHash scriptPubKey && isPushOnly scriptSig then
                match stack0 with
                | [] => []
                | pubKey2 :: restCopy =>
                  let la := (evalScriptL restCopy pubKey2 flags checker .base {}).log
                  match evalScript restCopy pubKey2 flags checker .base {} with
                  | .error _ => la
                  | .ok (stackP2sh, _) =>
                    if topTrue stackP2sh && flags.witness then
                      match isWitnessProgram pubKey2 with
                      | some (wv, wp) =>
                        if scriptSig != scriptPush pubKey2 then la
                        else la ++ (verifyWitnessProgramL witness wv wp flags checker true).log
                      | none => la
                    else la
              else []
            l0 ++ l1 ++ lw ++ lp

def extractMultisigSigs (sigs pks : List (List UInt8)) (nextScript : List UInt8)
    (sv : SigVersion) (checker : Checker)
    (sd : SignatureData) : SignatureData :=
  let (_, sd') :=
    sigs.foldl
      (fun (acc : Nat × SignatureData) sig =>
        let rec scan (i : Nat) (remPks : List (List UInt8)) : Nat × SignatureData :=
          match remPks with
          | [] => acc
          | pk :: rest =>
            let keyId := hash160 pk
            if (lookupSig acc.2.signatures keyId).isSome then
              (i + 1, acc.2)
            else if checker.checkECDSA sig pk nextScript sv then
              (i + 1, { acc.2 with signatures := insertSigIfAbsent acc.2.signatures keyId pk sig })
            else
              scan (i + 1) rest
        scan acc.1 (pks.drop acc.1))
      (0, sd)
  sd'

def dataFromTransaction (tx : Tx) (nIn : Nat) (txout : TxOut) (txdata : Option PrecomputedTxData) :
    SignatureData :=
  let ti := tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩
  let sd0 : SignatureData := { scriptSig := ti.scriptSig, scriptWitness := ti.scriptWitness }
  let checker := realTransactionChecker tx nIn txout.nValue txdata
  let vlog := verifyScriptLog sd0.scriptSig txout.scriptPubKey sd0.scriptWitness standardFlags checker
  let sdx : SignatureData :=
    { sd0 with signatures := vlog.foldl (fun acc e => insertSigIfAbsent acc (hash160 e.1) e.1 e.2) [] }
  match verifyScript sd0.scriptSig txout.scriptPubKey sd0.scriptWitness standardFlags checker with
  | .ok () => { sdx with complete := true }
  | .error _ =>
    let sd0 := sdx
    let stkScript :=
      match evalScript [] sd0.scriptSig { strictEnc := true } baseChecker .base {} with
      | .ok (st, _) => st.reverse
      | .error _ => []
    let stkWit := sd0.scriptWitness
    let (st0, sols0) := solver txout.scriptPubKey
    let (st1, sols1, next1, stkS1, sd1) :=
      if st0 == .scripthash && !stkScript.isEmpty && !(stkScript.getLastD []).isEmpty then
        let redeem := stkScript.getLastD []
        let (st', sols') := solver redeem
        (st', sols', redeem, stkScript.dropLast, { sd0 with redeemScript := redeem })
      else
        (st0, sols0, txout.scriptPubKey, stkScript, sd0)
    let (st2, sols2, next2, stkS2, sv2, sd2) :=
      if st1 == .witnessV0Scripthash && !stkWit.isEmpty && !(stkWit.getLastD []).isEmpty then
        let ws := stkWit.getLastD []
        let (st', sols') := solver ws
        (st', sols', ws, stkWit.dropLast, SigVersion.witnessV0, { sd1 with witnessScript := ws })
      else
        (st1, sols1, next1, stkS1, SigVersion.base, sd1)
    if st2 == .multisig && !stkS2.isEmpty then
      let pks := (sols2.drop 1).dropLast
      extractMultisigSigs stkS2 pks next2 sv2 checker sd2
    else
      sd2

theorem mergeSignatureData_complete_left (a b : SignatureData) (ha : a.complete = true) :
    mergeSignatureData a b = a := by
  simp [mergeSignatureData, ha]

theorem mergeSignatureData_complete_right (a b : SignatureData)
    (ha : a.complete = false) (hb : b.complete = true) :
    mergeSignatureData a b = b := by
  simp [mergeSignatureData, ha, hb]

theorem insertSigIfAbsent_of_mem (sigs : List (List UInt8 × List UInt8 × List UInt8))
    (k pk s : List UInt8) (h : sigs.any (fun p => p.1 == k) = true) :
    insertSigIfAbsent sigs k pk s = sigs := by
  simp [insertSigIfAbsent, h]

theorem mergeSigMaps_subset_self (a b : List (List UInt8 × List UInt8 × List UInt8))
    (h : ∀ e ∈ b, a.any (fun p => p.1 == e.1) = true) :
    mergeSigMaps a b = a := by
  unfold mergeSigMaps
  induction b generalizing a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx := h x (by simp)
    rw [insertSigIfAbsent_of_mem a x.1 x.2.1 x.2.2 hx]
    exact ih a (fun e he => h e (by simp [he]))

theorem mergeSignatureData_idempotent (a : SignatureData) :
    mergeSignatureData a a = a := by
  cases a with
  | mk comp wit ss rs ws sw sigs tkp tss trd =>
    unfold mergeSignatureData
    cases comp with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : (rs.isEmpty && !rs.isEmpty) = false := by cases rs.isEmpty <;> rfl
      have h2 : (ws.isEmpty && !ws.isEmpty) = false := by cases ws.isEmpty <;> rfl
      have h3 : mergeSigMaps sigs sigs = sigs :=
        mergeSigMaps_subset_self sigs sigs
          (fun e he => List.any_eq_true.mpr ⟨e, he, beq_self_eq_true e.1⟩)
      simp [h1, h2, h3]

theorem produceSignature_complete_preserves (provider : SigningProvider) (creator : SignatureCreator)
    (spk : List UInt8) (sd : SignatureData) (hc : sd.complete = true) :
    produceSignature provider creator spk sd = (true, sd) := by
  simp [produceSignature, hc]

theorem combineSignatures_complete_wins (provider : SigningProvider) (creator : SignatureCreator)
    (spk : List UInt8) (a b : SignatureData) (h : a.complete = true ∨ b.complete = true) :
    (combineSignatures provider creator spk a b).complete = true := by
  unfold combineSignatures
  dsimp only
  cases ha : a.complete with
  | true =>
    rw [mergeSignatureData_complete_left a b ha, produceSignature_complete_preserves _ _ _ _ ha]
    exact ha
  | false =>
    rcases h with h1 | hb
    · rw [ha] at h1; cases h1
    · rw [mergeSignatureData_complete_right a b ha hb, produceSignature_complete_preserves _ _ _ _ hb]
      exact hb

theorem combineSignatures_idempotent (provider : SigningProvider) (creator : SignatureCreator)
    (spk : List UInt8) (a : SignatureData) (hc : a.complete = true) :
    combineSignatures provider creator spk a a = a := by
  unfold combineSignatures
  dsimp only
  rw [mergeSignatureData_idempotent, produceSignature_complete_preserves _ _ _ _ hc]

theorem combineMultisigAux_len_le (req : Nat) (pks : List (List UInt8))
    (sigs : List (List UInt8 × List UInt8 × List UInt8)) (acc : List (List UInt8))
    (hacc : acc.length ≤ req + 1) :
    (combineMultisigAux req pks sigs acc).length ≤ req + 1 := by
  induction pks generalizing acc with
  | nil => exact hacc
  | cons pk rest ih =>
    unfold combineMultisigAux
    by_cases hlt : acc.length < req + 1
    · simp only [hlt, ↓reduceIte]
      cases lookupSig sigs (hash160 pk) with
      | none => exact ih acc hacc
      | some p => exact ih (acc ++ [p.2]) (by simp; omega)
    · simp only [hlt, ↓reduceIte]
      exact hacc

theorem combineMultisigAux_head_empty (req : Nat) (pks : List (List UInt8))
    (sigs : List (List UInt8 × List UInt8 × List UInt8)) (acc : List (List UInt8))
    (hhead : acc.head? = some []) :
    (combineMultisigAux req pks sigs acc).head? = some [] := by
  induction pks generalizing acc with
  | nil => exact hhead
  | cons pk rest ih =>
    unfold combineMultisigAux
    split
    · cases lookupSig sigs (hash160 pk) with
      | none => exact ih acc hhead
      | some p =>
        apply ih
        cases acc with
        | nil => cases hhead
        | cons x xs => exact hhead
    · exact hhead

theorem combineMultisig_dedup_order (req : Nat) (pks : List (List UInt8))
    (sigs : List (List UInt8 × List UInt8 × List UInt8)) :
    (combineMultisig req pks sigs).2.length = req + 1 ∧
    (combineMultisig req pks sigs).2.head? = some [] := by
  unfold combineMultisig
  have hle := combineMultisigAux_len_le req pks sigs [[]] (by simp)
  have hhd := combineMultisigAux_head_empty req pks sigs [[]] rfl
  refine ⟨by simp; omega, ?_⟩
  cases hcol : combineMultisigAux req pks sigs [[]] with
  | nil => rw [hcol] at hhd; cases hhd
  | cons x xs =>
    rw [hcol] at hhd
    simpa using hhd

def finalizeSignature (checker : Checker) (fromPubKey : List UInt8)
    (solved2 : Bool) (isP2sh : Bool) (res2 : List (List UInt8)) (subscript : List UInt8)
    (sd2 : SignatureData) : Bool × SignatureData :=
  let sd3 := if !sd2.witness then { sd2 with scriptWitness := [] } else sd2
  let finalRes := if isP2sh then res2 ++ [subscript] else res2
  let ss := pushAll finalRes
  let sd4 := { sd3 with scriptSig := ss }
  let ok := solved2 && (match verifyScript ss fromPubKey sd4.scriptWitness standardFlags checker with
    | .ok () => true
    | .error _ => false)
  (ok, { sd4 with complete := ok })

theorem finalizeSignature_passes_verify (checker : Checker) (spk : List UInt8)
    (solved2 isP2sh : Bool) (res2 : List (List UInt8)) (subscript : List UInt8)
    (sd2 sd' : SignatureData)
    (hok : finalizeSignature checker spk solved2 isP2sh res2 subscript sd2 = (true, sd')) :
    verifyScript sd'.scriptSig spk sd'.scriptWitness standardFlags checker = .ok () ∧
    sd'.complete = true := by
  unfold finalizeSignature at hok
  dsimp only at hok
  injection hok with h1 h2
  subst h2
  simp only [Bool.and_eq_true] at h1
  rcases h1 with ⟨hs2, hv⟩
  refine ⟨?_, ?_⟩
  · dsimp only
    cases hres : verifyScript (pushAll (if isP2sh = true then res2 ++ [subscript] else res2)) spk
        (if (!sd2.witness) = true then { sd2 with scriptWitness := [] } else sd2).scriptWitness
        standardFlags checker with
    | ok u => cases u; rfl
    | error e => rw [hres] at hv; cases hv
  · dsimp only
    rw [hs2, hv]; rfl

theorem produceSignature_eq_finalize (provider : SigningProvider) (creator : SignatureCreator)
    (fromPubKey : List UInt8) (sd : SignatureData) (hnc : sd.complete = false) :
    ∃ solved2 isP2sh res2 subscript sd2,
      produceSignature provider creator fromPubKey sd =
        finalizeSignature creator.checker fromPubKey solved2 isP2sh res2 subscript sd2 := by
  unfold produceSignature
  simp only [hnc, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, _, _, _, rfl⟩

theorem produceSignature_passes_verify (provider : SigningProvider) (creator : SignatureCreator)
    (spk : List UInt8) (sd sd' : SignatureData)
    (hnc : sd.complete = false)
    (hok : produceSignature provider creator spk sd = (true, sd')) :
    verifyScript sd'.scriptSig spk sd'.scriptWitness standardFlags creator.checker = .ok () ∧
    sd'.complete = true := by
  obtain ⟨solved2, isP2sh, res2, subscript, sd2, heq⟩ :=
    produceSignature_eq_finalize provider creator spk sd hnc
  rw [heq] at hok
  exact finalizeSignature_passes_verify creator.checker spk solved2 isP2sh res2 subscript sd2 sd' hok

theorem witness_vs_scriptsig_placement_native_wpkh (provider : SigningProvider) (creator : SignatureCreator)
    (h20 : List UInt8) (sd : SignatureData) (hlen : h20.length = 20) (hnc : sd.complete = false) :
    let spk := getScriptForDestination (.witnessV0KeyHash h20)
    let sd' := (produceSignature provider creator spk sd).2
    sd'.scriptSig = [] ∧ sd'.witness = true := by
  dsimp only
  unfold produceSignature
  simp only [hnc, Bool.false_eq_true, ↓reduceIte]
  have hstep : signStep provider creator (getScriptForDestination (.witnessV0KeyHash h20)) .base sd =
      (true, [h20], .witnessV0Keyhash, sd) := by
    unfold signStep
    rw [solver_getScriptFor_wpkh h20 hlen]
    rfl
  rw [hstep]
  simp [pushAll]

theorem witness_vs_scriptsig_placement_native_taproot (provider : SigningProvider) (creator : SignatureCreator)
    (x32 : List UInt8) (sd : SignatureData) (hlen : x32.length = 32) (hnc : sd.complete = false) :
    let spk := getScriptForDestination (.witnessV1Taproot x32)
    let sd' := (produceSignature provider creator spk sd).2
    sd'.scriptSig = [] ∧ sd'.witness = true := by
  dsimp only
  unfold produceSignature
  simp only [hnc, Bool.false_eq_true, ↓reduceIte]
  have hstep : signStep provider creator (getScriptForDestination (.witnessV1Taproot x32)) .base sd =
      let r := signTaproot provider creator x32 sd
      (r.1, r.2.1, .witnessV1Taproot, r.2.2) := by
    unfold signStep
    rw [solver_getScriptFor_taproot x32 hlen]
    rfl
  rw [hstep]
  dsimp only
  cases (signTaproot provider creator x32 sd).1 <;> simp [pushAll]

theorem produceSignature_pkh_fields (provider : SigningProvider) (creator : SignatureCreator)
    (fromPubKey : List UInt8) (sd : SignatureData) (hnc : sd.complete = false)
    (solved0 : Bool) (res0 : List (List UInt8)) (sd0 : SignatureData)
    (hstep : signStep provider creator fromPubKey .base sd = (solved0, res0, .pubkeyhash, sd0))
    (hnw : sd0.witness = false) :
    (produceSignature provider creator fromPubKey sd).2.scriptWitness = [] ∧
    (produceSignature provider creator fromPubKey sd).2.witness = false := by
  unfold produceSignature
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, hstep]
  cases solved0
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      show (TxoutType.pubkeyhash == TxoutType.witnessV1Taproot) = false by decide,
      hnw, Bool.not_false]
    exact ⟨trivial, trivial⟩
  · simp only [Bool.true_and,
      show (TxoutType.pubkeyhash == TxoutType.scripthash) = false by decide,
      show (TxoutType.pubkeyhash == TxoutType.witnessV0Keyhash) = false by decide,
      show (TxoutType.pubkeyhash == TxoutType.witnessV0Scripthash) = false by decide,
      show (TxoutType.pubkeyhash == TxoutType.witnessV1Taproot) = false by decide,
      show (TxoutType.pubkeyhash == TxoutType.witnessUnknown) = false by decide,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnw, Bool.not_false]
    exact ⟨trivial, trivial⟩

theorem witness_vs_scriptsig_placement_legacy_pkh (provider : SigningProvider) (creator : SignatureCreator)
    (h20 : List UInt8) (sd : SignatureData) (hlen : h20.length = 20)
    (hnc : sd.complete = false) (hnw : sd.witness = false) :
    let spk := getScriptForDestination (.pkHash h20)
    let sd' := (produceSignature provider creator spk sd).2
    sd'.scriptWitness = [] ∧ sd'.witness = false := by
  dsimp only
  cases hgp : getPubKey provider sd h20 with
  | none =>
    have hstep : signStep provider creator (getScriptForDestination (.pkHash h20)) .base sd =
        (false, [], .pubkeyhash, sd) := by
      unfold signStep; rw [solver_getScriptFor_pkh h20 hlen]; simp [hgp]
    exact produceSignature_pkh_fields provider creator _ sd hnc false [] sd hstep hnw
  | some pk =>
    cases hcs : createSigStep creator sd pk (getScriptForDestination (.pkHash h20)) .base with
    | none =>
      have hstep : signStep provider creator (getScriptForDestination (.pkHash h20)) .base sd =
          (false, [], .pubkeyhash, sd) := by
        unfold signStep; rw [solver_getScriptFor_pkh h20 hlen]; simp [hgp, hcs]
      exact produceSignature_pkh_fields provider creator _ sd hnc false [] sd hstep hnw
    | some p =>
      rcases p with ⟨sig, sd1⟩
      have hnw1 : sd1.witness = false := by
        unfold createSigStep at hcs
        dsimp only at hcs
        cases hl : lookupSig sd.signatures (hash160 pk) with
        | some _ => rw [hl] at hcs; simp at hcs; rcases hcs with ⟨_, rfl⟩; exact hnw
        | none =>
          rw [hl] at hcs
          cases hc : creator.createSig (hash160 pk) (getScriptForDestination (.pkHash h20)) .base with
          | none => rw [hc] at hcs; cases hcs
          | some _ => rw [hc] at hcs; simp at hcs; rcases hcs with ⟨_, rfl⟩; exact hnw
      have hstep : signStep provider creator (getScriptForDestination (.pkHash h20)) .base sd =
          (true, [sig, pk], .pubkeyhash, sd1) := by
        unfold signStep; rw [solver_getScriptFor_pkh h20 hlen]; simp [hgp, hcs]
      exact produceSignature_pkh_fields provider creator _ sd hnc true [sig, pk] sd1 hstep hnw1

theorem updateInput_sets_fields (ti : TxIn) (sd : SignatureData) :
    (updateInput ti sd).scriptSig = sd.scriptSig ∧
    (updateInput ti sd).scriptWitness = sd.scriptWitness :=
  ⟨rfl, rfl⟩

theorem evalScriptLoopL_res (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) :
    (evalScriptLoopL rem st flags checker sv).res = evalScriptLoop rem st flags checker sv := by
  rw [evalScriptLoopL, evalScriptLoop]
  by_cases hr : rem.isEmpty = true
  · simp only [hr, ↓reduceIte]; rfl
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    split
    · next e heq =>
      split
      · rfl
      · next heq2 => rw [heq] at heq2; cases heq2
    · next op pushData rest heq =>
      rw [LogM.res_bind, LogM.res_tell]
      have hlt := getScriptOp_rest_lt heq
      cases hev : evalOneOp st op pushData rest flags checker sv with
      | error e =>
        dsimp only
        split
        · next heq2 => rw [heq] at heq2; cases heq2
        · next op2 pushData2 rest2 heq2 =>
          rw [heq] at heq2
          cases heq2
          simp only [hev]
          rfl
      | ok st' =>
        dsimp only
        split
        · next heq2 => rw [heq] at heq2; cases heq2
        · next op2 pushData2 rest2 heq2 =>
          rw [heq] at heq2
          cases heq2
          simp only [hev]
          exact evalScriptLoopL_res rest st' flags checker sv
termination_by rem.length

theorem LogM.res_ite {α : Type} (c : Prop) [Decidable c] (x y : LogM α) :
    (if c then x else y).res = if c then x.res else y.res := by
  split <;> rfl

theorem evalScriptL_res (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) (execdata : ExecData) :
    (evalScriptL stack script flags checker sv execdata).res = evalScript stack script flags checker sv execdata := by
  unfold evalScriptL evalScript
  simp only [LogM.res_bind, LogM.res_pure, LogM.res_lift, LogM.res_ite, evalScriptLoopL_res]

theorem executeWitnessScriptL_res (stack : List (List UInt8)) (execScript : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (checker : Checker) (execdata : ExecData) :
    (executeWitnessScriptL stack execScript flags sv checker execdata).res =
      executeWitnessScript stack execScript flags sv checker execdata := by
  unfold executeWitnessScriptL
  by_cases ht : (sv == .tapscript) = true
  · simp only [ht, ↓reduceIte, LogM.res_lift]
  · have hsv : sv ≠ .tapscript := by intro h; subst h; exact ht rfl
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    unfold executeWitnessScript
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : (stack.any fun elem => decide (elem.length > 520)) = true
    · simp only [hp, ↓reduceIte, LogM.res_lift]; rfl
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, LogM.res_bind, evalScriptL_res]
      cases evalScript stack execScript flags checker sv execdata with
      | error e => rfl
      | ok r =>
        rcases r with ⟨stk, ed⟩
        by_cases hl : (stk.length != 1) = true
        · simp [hl, LogM.res_lift, Bind.bind, Except.bind]
        · simp only [Bind.bind, Except.bind, hl, Bool.false_eq_true, ↓reduceIte]
          match stk with
          | [top] =>
            by_cases hc : (!castToBool top) = true
            · simp [hc, LogM.res_lift]
            · simp [hc, LogM.res_pure]
          | [] => simp at hl
          | _ :: _ :: _ => simp at hl

theorem verifyWitnessProgramL_res (witness : List (List UInt8)) (witVer : Nat) (program : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (isP2sh : Bool) :
    (verifyWitnessProgramL witness witVer program flags checker isP2sh).res =
      verifyWitnessProgram witness witVer program flags checker isP2sh := by
  unfold verifyWitnessProgramL
  by_cases h0 : (witVer == 0) = true
  · unfold verifyWitnessProgram
    simp only [h0, ↓reduceIte]
    by_cases h32 : (program.length == 32) = true
    · simp only [h32, ↓reduceIte]
      cases witness.reverse with
      | nil => rfl
      | cons e r =>
        simp only
        by_cases hm : (sha256 e != program) = true
        · simp only [hm, ↓reduceIte]; rfl
        · simp only [hm, Bool.false_eq_true, ↓reduceIte, executeWitnessScriptL_res]
    · simp only [h32, Bool.false_eq_true, ↓reduceIte]
      by_cases h20 : (program.length == 20) = true
      · simp only [h20, ↓reduceIte]
        by_cases hl : (witness.reverse.length != 2) = true
        · simp only [hl, ↓reduceIte]; rfl
        · simp only [hl, Bool.false_eq_true, ↓reduceIte, executeWitnessScriptL_res]
      · simp only [h20, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte, LogM.res_lift]

def LogSound (checker : Checker) (l : List (List UInt8 × List UInt8)) : Prop :=
  ∀ e ∈ l, ∃ sc sv, checker.checkECDSA e.2 e.1 sc sv = true

theorem LogSound.nil (checker : Checker) : LogSound checker [] := by
  intro e he; cases he

theorem LogSound.append {checker : Checker} {a b : List (List UInt8 × List UInt8)}
    (ha : LogSound checker a) (hb : LogSound checker b) : LogSound checker (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hb e h

theorem multisigLoopLog_sound (sc : List UInt8) (flags : VerifyFlags) (checker : Checker)
    (sv : SigVersion) : ∀ (pks sigs : List (List UInt8)),
    LogSound checker (multisigLoopLog sigs pks sc flags checker sv)
  | _, [] => by unfold multisigLoopLog; exact LogSound.nil checker
  | [], _ :: _ => by
    unfold multisigLoopLog
    split
    · exact LogSound.nil checker
    · exact LogSound.nil checker
  | pk :: restPks, sig :: restSigs => by
    unfold multisigLoopLog
    split
    · exact LogSound.nil checker
    · simp only []
      split
      · split
        · next hok =>
          intro e he
          rcases List.mem_cons.mp he with h | h
          · subst h; exact ⟨sc, sv, hok⟩
          · exact multisigLoopLog_sound sc flags checker sv restPks restSigs e h
        · split
          · exact LogSound.nil checker
          · exact multisigLoopLog_sound sc flags checker sv restPks (sig :: restSigs)
      · exact LogSound.nil checker

theorem evalChecksigPre_true_sound {sig pk codeSub : List UInt8} {flags : VerifyFlags}
    {checker : Checker} {sv : SigVersion}
    (h : evalChecksigPreTapscript sig pk codeSub flags checker sv = .ok true) :
    ∃ sc, checker.checkECDSA sig pk sc sv = true := by
  unfold evalChecksigPreTapscript at h
  cases e1 : checkSignatureEncoding sig flags checker with
  | error err =>
    by_cases hb : (sv == .base) = true
    · by_cases hf : (decide ((findAndDelete codeSub (scriptPush sig)).1 > 0) && flags.constScriptCode) = true
      · simp [hb, hf, Bind.bind, Except.bind] at h
      · simp [hb, hf, e1, Bind.bind, Except.bind] at h
    · simp [hb, e1, Bind.bind, Except.bind] at h
  | ok u1 =>
    cases e2 : checkPubKeyEncoding pk flags sv with
    | error err =>
      by_cases hb : (sv == .base) = true
      · by_cases hf : (decide ((findAndDelete codeSub (scriptPush sig)).1 > 0) && flags.constScriptCode) = true
        · simp [hb, hf, Bind.bind, Except.bind] at h
        · simp [hb, hf, e1, e2, Bind.bind, Except.bind] at h
      · simp [hb, e1, e2, Bind.bind, Except.bind] at h
    | ok u2 =>
      by_cases hb : (sv == .base) = true
      · by_cases hf : (decide ((findAndDelete codeSub (scriptPush sig)).1 > 0) && flags.constScriptCode) = true
        · simp [hb, hf, Bind.bind, Except.bind] at h
        · refine ⟨(findAndDelete codeSub (scriptPush sig)).2, ?_⟩
          simp [hb, hf, e1, e2, Bind.bind, Except.bind] at h
          split at h
          · cases h
          · injection h
      · refine ⟨codeSub, ?_⟩
        simp [hb, e1, e2, Bind.bind, Except.bind] at h
        split at h
        · cases h
        · injection h

theorem opEcdsaLog_sound (st : EvalState) (op : UInt8) (pushData : List UInt8)
    (flags : VerifyFlags) (checker : Checker) (sv : SigVersion) :
    LogSound checker (opEcdsaLog st op pushData flags checker sv) := by
  intro e he
  unfold opEcdsaLog at he
  dsimp only at he
  repeat' split at he
  all_goals first
    | (simp at he; done)
    | exact multisigLoopLog_sound _ flags checker sv _ _ e he
    | (rename_i hcs
       obtain ⟨sc, hsc⟩ := evalChecksigPre_true_sound hcs
       simp only [List.mem_singleton] at he
       subst he
       exact ⟨sc, sv, hsc⟩)

theorem evalScriptLoopL_sound (rem : List UInt8) (st : EvalState) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) :
    LogSound checker (evalScriptLoopL rem st flags checker sv).log := by
  rw [evalScriptLoopL]
  by_cases hr : rem.isEmpty = true
  · simp only [hr, ↓reduceIte]; exact LogSound.nil checker
  · simp only [hr, Bool.false_eq_true, ↓reduceIte]
    split
    · exact LogSound.nil checker
    · next op pushData rest heq =>
      have _ := getScriptOp_rest_lt heq
      rw [LogM.log_bind]
      simp only [LogM.res_tell]
      apply LogSound.append (opEcdsaLog_sound st op pushData flags checker sv)
      split
      · exact LogSound.nil checker
      · next st' _ => exact evalScriptLoopL_sound rest st' flags checker sv
termination_by rem.length

theorem LogSound.bind {α β : Type} {checker : Checker} {x : LogM α} {f : α → LogM β}
    (hx : LogSound checker x.log) (hf : ∀ a, LogSound checker (f a).log) :
    LogSound checker (x >>= f).log := by
  rw [LogM.log_bind]
  split
  · exact hx
  · exact hx.append (hf _)

theorem LogSound.lift {α : Type} (checker : Checker) (e : Except ScriptError α) :
    LogSound checker (LogM.lift e).log := LogSound.nil checker

theorem LogSound.pure {α : Type} (checker : Checker) (a : α) :
    LogSound checker (Pure.pure a : LogM α).log := LogSound.nil checker

theorem evalScriptL_sound (stack : List (List UInt8)) (script : List UInt8) (flags : VerifyFlags)
    (checker : Checker) (sv : SigVersion) (execdata : ExecData) :
    LogSound checker (evalScriptL stack script flags checker sv execdata).log := by
  unfold evalScriptL
  dsimp only
  repeat' (first
    | exact LogSound.lift checker _
    | exact LogSound.pure checker _
    | exact evalScriptLoopL_sound _ _ flags checker sv
    | apply LogSound.bind
    | split
    | intro _)

theorem executeWitnessScriptL_sound (stack : List (List UInt8)) (execScript : List UInt8)
    (flags : VerifyFlags) (sv : SigVersion) (checker : Checker) (execdata : ExecData) :
    LogSound checker (executeWitnessScriptL stack execScript flags sv checker execdata).log := by
  unfold executeWitnessScriptL
  repeat' (first
    | exact LogSound.lift checker _
    | exact LogSound.pure checker _
    | exact evalScriptL_sound _ _ flags checker sv execdata
    | apply LogSound.bind
    | split
    | intro _)

theorem verifyWitnessProgramL_sound (witness : List (List UInt8)) (witVer : Nat)
    (program : List UInt8) (flags : VerifyFlags) (checker : Checker) (isP2sh : Bool) :
    LogSound checker (verifyWitnessProgramL witness witVer program flags checker isP2sh).log := by
  unfold verifyWitnessProgramL
  repeat' split
  all_goals first
    | exact LogSound.lift checker _
    | exact executeWitnessScriptL_sound _ _ flags _ checker _

theorem verifyScriptLog_sound (scriptSig scriptPubKey : List UInt8) (witness : List (List UInt8))
    (flags : VerifyFlags) (checker : Checker) :
    LogSound checker (verifyScriptLog scriptSig scriptPubKey witness flags checker) := by
  unfold verifyScriptLog
  dsimp only
  repeat' (first | apply LogSound.append | split)
  all_goals first
    | exact LogSound.nil checker
    | exact evalScriptL_sound _ _ flags checker _ _
    | exact verifyWitnessProgramL_sound _ _ _ flags checker _

def SigsSound (checker : Checker) (sigs : List (List UInt8 × List UInt8 × List UInt8)) : Prop :=
  ∀ x ∈ sigs, x.1 = hash160 x.2.1 ∧ ∃ sc sv, checker.checkECDSA x.2.2 x.2.1 sc sv = true

theorem insertSigIfAbsent_sound {checker : Checker} {sigs : List (List UInt8 × List UInt8 × List UInt8)}
    {pk sig : List UInt8} (h : SigsSound checker sigs)
    (hc : ∃ sc sv, checker.checkECDSA sig pk sc sv = true) :
    SigsSound checker (insertSigIfAbsent sigs (hash160 pk) pk sig) := by
  unfold insertSigIfAbsent
  split
  · exact h
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨rfl, hc⟩

theorem foldLog_sound {checker : Checker} :
    ∀ (l : List (List UInt8 × List UInt8)) (init : List (List UInt8 × List UInt8 × List UInt8)),
      LogSound checker l → SigsSound checker init →
      SigsSound checker (l.foldl (fun acc e => insertSigIfAbsent acc (hash160 e.1) e.1 e.2) init)
  | [], _, _, hi => hi
  | e :: rest, init, hl, hi => by
    simp only [List.foldl_cons]
    apply foldLog_sound rest
    · intro x hx; exact hl x (List.mem_cons_of_mem e hx)
    · exact insertSigIfAbsent_sound hi (hl e List.mem_cons_self)

def SdInv (checker : Checker) (c : Bool) (sd : SignatureData) : Prop :=
  SigsSound checker sd.signatures ∧ sd.complete = c

theorem scan_inv (nextScript : List UInt8) (sv : SigVersion) (checker : Checker)
    (acc : Nat × SignatureData) (sig : List UInt8) (c : Bool) (ha : SdInv checker c acc.2) :
    ∀ (i : Nat) (remPks : List (List UInt8)),
      SdInv checker c (extractMultisigSigs.scan nextScript sv checker acc sig i remPks).2
  | _, [] => by unfold extractMultisigSigs.scan; exact ha
  | i, pk :: rest => by
    unfold extractMultisigSigs.scan
    dsimp only
    split
    · exact ha
    · split
      · next hok =>
        exact ⟨insertSigIfAbsent_sound ha.1 ⟨nextScript, sv, hok⟩, ha.2⟩
      · exact scan_inv nextScript sv checker acc sig c ha (i + 1) rest

theorem extractMultisigSigs_inv (sigs pks : List (List UInt8)) (nextScript : List UInt8)
    (sv : SigVersion) (checker : Checker) (sd : SignatureData) (c : Bool) (h : SdInv checker c sd) :
    SdInv checker c (extractMultisigSigs sigs pks nextScript sv checker sd) := by
  unfold extractMultisigSigs
  have key : ∀ (l : List (List UInt8)) (acc : Nat × SignatureData), SdInv checker c acc.2 →
      SdInv checker c (l.foldl (fun acc sig =>
        extractMultisigSigs.scan nextScript sv checker acc sig acc.1 (pks.drop acc.1)) acc).2 := by
    intro l
    induction l with
    | nil => intro acc ha; exact ha
    | cons sig rest ih =>
      intro acc ha
      simp only [List.foldl_cons]
      exact ih _ (scan_inv nextScript sv checker acc sig c ha _ _)
  exact key sigs (0, sd) h

theorem dataFromTransaction_inv (tx : Tx) (nIn : Nat) (txout : TxOut)
    (txdata : Option PrecomputedTxData) :
    SdInv (realTransactionChecker tx nIn txout.nValue txdata)
      ((verifyScript (tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩).scriptSig txout.scriptPubKey
        (tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩).scriptWitness standardFlags
        (realTransactionChecker tx nIn txout.nValue txdata)).toBool)
      (dataFromTransaction tx nIn txout txdata) := by
  have hs := foldLog_sound _ [] (verifyScriptLog_sound
    (tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩).scriptSig txout.scriptPubKey
    (tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩).scriptWitness standardFlags
    (realTransactionChecker tx nIn txout.nValue txdata)) (fun _ hx => by simp at hx)
  unfold dataFromTransaction
  dsimp only
  split
  · next h => exact ⟨hs, by rw [h]; rfl⟩
  · next e h =>
    rw [h]
    repeat' split
    all_goals first
      | exact extractMultisigSigs_inv _ _ _ _ _ _ false ⟨hs, rfl⟩
      | exact ⟨hs, rfl⟩

theorem dataFromTransaction_complete_iff (tx : Tx) (nIn : Nat) (txout : TxOut)
    (txdata : Option PrecomputedTxData) :
    (dataFromTransaction tx nIn txout txdata).complete = true ↔
      verifyScript (tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩).scriptSig txout.scriptPubKey
        (tx.vin.getD nIn ⟨⟨zero32, 0⟩, [], 0, []⟩).scriptWitness standardFlags
        (realTransactionChecker tx nIn txout.nValue txdata) = .ok () := by
  rw [(dataFromTransaction_inv tx nIn txout txdata).2]
  cases verifyScript _ _ _ _ _ <;> simp [Except.toBool]

theorem dataFromTransaction_sigs_sound (tx : Tx) (nIn : Nat) (txout : TxOut)
    (txdata : Option PrecomputedTxData) :
    ∀ x ∈ (dataFromTransaction tx nIn txout txdata).signatures,
      x.1 = hash160 x.2.1 ∧
        ∃ sc sv, (realTransactionChecker tx nIn txout.nValue txdata).checkECDSA x.2.2 x.2.1 sc sv = true :=
  (dataFromTransaction_inv tx nIn txout txdata).1

end Sign
