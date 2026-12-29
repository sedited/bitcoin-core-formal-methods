import Psbt.Types
import Psbt.Combiner
import ConsensusSer.TxSer

namespace Psbt

open Bytes
open Common.CompactSize (encode readBytes readCompactSize_encode)
open ConsensusSer

abbrev readCS := Common.CompactSize.readCompactSize

/-! ### Low-level length-decreasing helpers for total parsing -/

theorem readBytes_len_lt {bs chunk rest : List UInt8} {n : Nat}
    (h : readBytes bs n = some (chunk, rest)) (hn : n > 0) :
    rest.length < bs.length := by
  rcases ConsensusSer.readBytes_some h with ⟨hbs, hlen⟩
  rw [hbs, List.length_append, hlen]
  omega

theorem readBytes_len_le {bs chunk rest : List UInt8} {n : Nat}
    (h : readBytes bs n = some (chunk, rest)) :
    rest.length ≤ bs.length := by
  rcases ConsensusSer.readBytes_some h with ⟨hbs, _⟩
  rw [hbs, List.length_append]
  omega

theorem readCS_len_lt {bs rest : List UInt8} {rc : Bool} {n : UInt64}
    (h : readCS bs rc = some (n, rest)) :
    rest.length < bs.length := by
  unfold readCS Common.CompactSize.readCompactSize at h
  cases h1 : readBytes bs 1 with
  | none => simp [h1] at h
  | some p1 =>
    rcases p1 with ⟨c, is1⟩
    simp only [h1, Option.bind_eq_bind, Option.bind_some] at h
    have hlt1 : is1.length < bs.length := readBytes_len_lt h1 (by omega)
    split at h
    · split at h
      · cases h
      · injection h with hp; injection hp with _ hrest; subst hrest; exact hlt1
    · split at h
      · cases h2 : readBytes is1 2 with
        | none => simp [h2] at h
        | some p2 =>
          rcases p2 with ⟨b, is2⟩
          simp only [h2, Option.bind_some] at h
          have hle2 : is2.length ≤ is1.length := readBytes_len_le h2
          split at h
          · simp at h
          · split at h
            · cases h
            · injection h with hp; injection hp with _ hrest; subst hrest; omega
      · split at h
        · cases h2 : readBytes is1 4 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨b, is2⟩
            simp only [h2, Option.bind_some] at h
            have hle2 : is2.length ≤ is1.length := readBytes_len_le h2
            split at h
            · simp at h
            · split at h
              · cases h
              · injection h with hp; injection hp with _ hrest; subst hrest; omega
        · cases h2 : readBytes is1 8 with
          | none => simp [h2] at h
          | some p2 =>
            rcases p2 with ⟨b, is2⟩
            simp only [h2, Option.bind_some] at h
            have hle2 : is2.length ≤ is1.length := readBytes_len_le h2
            split at h
            · simp at h
            · split at h
              · cases h
              · injection h with hp; injection hp with _ hrest; subst hrest; omega

theorem readVarBytes_len_lt {bs data rest : List UInt8}
    (h : readVarBytes bs = some (data, rest)) :
    rest.length < bs.length := by
  unfold readVarBytes at h
  cases hcs : Common.CompactSize.readCompactSize bs true with
  | none => simp [hcs] at h
  | some p1 =>
    rcases p1 with ⟨len, bs1⟩
    simp only [hcs, Option.bind_eq_bind, Option.bind_some] at h
    have hlt1 := readCS_len_lt hcs
    have hle2 := readBytes_len_le h
    omega

/-! ### Generic PSBT key-value map framing -/

def serializeKVList : List KVEntry → List UInt8
  | [] => []
  | (k, v) :: rest => serBytes k ++ serBytes v ++ serializeKVList rest

def readKVMapAux (bs : List UInt8) (seen : List (List UInt8)) (acc : List KVEntry) :
    Option (List KVEntry × List UInt8) :=
  if bs.isEmpty then none
  else
    match hk : readVarBytes bs with
    | none => none
    | some (k, bs1) =>
      if k.isEmpty then
        some (acc.reverse, bs1)
      else if seen.contains k then
        none
      else
        match hv : readVarBytes bs1 with
        | none => none
        | some (v, bs2) =>
          have _ : bs2.length < bs.length :=
            Nat.lt_trans (readVarBytes_len_lt hv) (readVarBytes_len_lt hk)
          readKVMapAux bs2 (k :: seen) ((k, v) :: acc)
termination_by bs.length

def readKVMap (bs : List UInt8) : Option (List KVEntry × List UInt8) :=
  readKVMapAux bs [] []

def parseExact {α : Type} (f : List UInt8 → Option (α × List UInt8)) (bs : List UInt8) : Option α :=
  match f bs with
  | some (x, []) => some x
  | _ => none

def parseUInt8Exact (bs : List UInt8) : Option UInt8 :=
  match bs with
  | [b] => some b
  | _ => none

def parseUInt32Exact (bs : List UInt8) : Option UInt32 :=
  parseExact readUInt32LE bs

def parseInt32Exact (bs : List UInt8) : Option Int :=
  (parseUInt32Exact bs).map (fun u => (Int32.ofUInt32 u).toInt)

def parseInt64Exact (bs : List UInt8) : Option Int :=
  (parseExact readUInt64LE bs).map (fun u => u.toInt64.toInt)

def parseCompactSizeExact (bs : List UInt8) : Option UInt64 :=
  parseExact (fun s => readCS s true) bs

def parseHash32Exact (bs : List UInt8) : Option (List UInt8) :=
  if bs.length == 32 then some bs else none

def validateProprietaryKey (keyRest : List UInt8) : Bool :=
  match readVarBytes keyRest with
  | none => false
  | some (_, r1) => (readCS r1 true).isSome

/-! ### Serialization -/

def typeKey (t : UInt64) : List UInt8 := encode t.toNat

def PSBTInput.toKVList (inp : PSBTInput) : List KVEntry :=
  let e0 : List KVEntry :=
    match inp.nonWitnessUtxo with
    | some tx => [(typeKey PSBT_IN_NON_WITNESS_UTXO, serializeTransaction tx false)]
    | none => []
  let e1 : List KVEntry :=
    if !txOutIsNull inp.witnessUtxo then
      [(typeKey PSBT_IN_WITNESS_UTXO, serializeTxOut inp.witnessUtxo)]
    else []
  let eNonFinal : List KVEntry :=
    if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      let s0 := match inp.sighashType with
        | some sh => [(typeKey PSBT_IN_SIGHASH, le32bytes (Int32.ofInt sh).toUInt32)]
        | none => []
      let s1 := if !inp.redeemScript.isEmpty then [(typeKey PSBT_IN_REDEEMSCRIPT, inp.redeemScript)] else []
      let s2 := if !inp.witnessScript.isEmpty then [(typeKey PSBT_IN_WITNESSSCRIPT, inp.witnessScript)] else []
      let s3 := inp.ripemd160Preimages.map (fun (h, p) => (typeKey PSBT_IN_RIPEMD160 ++ h, p))
      let s4 := inp.sha256Preimages.map (fun (h, p) => (typeKey PSBT_IN_SHA256 ++ h, p))
      let s5 := inp.hash160Preimages.map (fun (h, p) => (typeKey PSBT_IN_HASH160 ++ h, p))
      let s6 := inp.hash256Preimages.map (fun (h, p) => (typeKey PSBT_IN_HASH256 ++ h, p))
      let s7 := if !inp.tapKeySig.isEmpty then [(typeKey PSBT_IN_TAP_KEY_SIG, inp.tapKeySig)] else []
      let s8 := if !isAllZeros inp.tapInternalKey then [(typeKey PSBT_IN_TAP_INTERNAL_KEY, inp.tapInternalKey)] else []
      let s9 := if !isAllZeros inp.tapMerkleRoot then [(typeKey PSBT_IN_TAP_MERKLE_ROOT, inp.tapMerkleRoot)] else []
      s0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 ++ s8 ++ s9
    else []
  let eFinalSig : List KVEntry :=
    if !inp.finalScriptSig.isEmpty then [(typeKey PSBT_IN_SCRIPTSIG, inp.finalScriptSig)] else []
  let eFinalWit : List KVEntry :=
    if !inp.finalScriptWitness.isEmpty then
      [(typeKey PSBT_IN_SCRIPTWITNESS, serializeWitness inp.finalScriptWitness)]
    else []
  let eV2 : List KVEntry :=
    if inp.psbtVersion ≥ 2 then
      let v0 := [(typeKey PSBT_IN_PREVIOUS_TXID, inp.prevTxid),
                 (typeKey PSBT_IN_OUTPUT_INDEX, le32bytes inp.prevOut)]
      let v1 := match inp.sequence with
        | some sq => [(typeKey PSBT_IN_SEQUENCE, le32bytes sq)]
        | none => []
      let v2 := match inp.timeLocktime with
        | some tl => [(typeKey PSBT_IN_REQUIRED_TIME_LOCKTIME, le32bytes tl)]
        | none => []
      let v3 := match inp.heightLocktime with
        | some hl => [(typeKey PSBT_IN_REQUIRED_HEIGHT_LOCKTIME, le32bytes hl)]
        | none => []
      v0 ++ v1 ++ v2 ++ v3
    else []
  e0 ++ e1 ++ eNonFinal ++ eFinalSig ++ eFinalWit ++ eV2 ++ inp.proprietary ++ inp.unknown

def PSBTInput.serialize (inp : PSBTInput) : List UInt8 :=
  serializeKVList inp.toKVList ++ [PSBT_SEPARATOR]

def PSBTOutput.toKVList (out : PSBTOutput) : List KVEntry :=
  let e0 := if !out.redeemScript.isEmpty then [(typeKey PSBT_OUT_REDEEMSCRIPT, out.redeemScript)] else []
  let e1 := if !out.witnessScript.isEmpty then [(typeKey PSBT_OUT_WITNESSSCRIPT, out.witnessScript)] else []
  let eV2 :=
    if out.psbtVersion ≥ 2 then
      [(typeKey PSBT_OUT_AMOUNT, le64bytes (Int64.ofInt out.amount).toUInt64),
       (typeKey PSBT_OUT_SCRIPT, out.script)]
    else []
  let eProp := out.proprietary
  let eTap := if !isAllZeros out.tapInternalKey then [(typeKey PSBT_OUT_TAP_INTERNAL_KEY, out.tapInternalKey)] else []
  e0 ++ e1 ++ eV2 ++ eProp ++ eTap ++ out.unknown

def PSBTOutput.serialize (out : PSBTOutput) : List UInt8 :=
  serializeKVList out.toKVList ++ [PSBT_SEPARATOR]

def PartiallySignedTransaction.globalToKVList (psbt : PartiallySignedTransaction) : List KVEntry :=
  let eV0 :=
    if psbt.getVersion < 2 then
      match psbt.getUnsignedTx with
      | some utx => [(typeKey PSBT_GLOBAL_UNSIGNED_TX, serializeTransaction utx false)]
      | none => []
    else []
  let eV2 :=
    if psbt.getVersion ≥ 2 then
      let v0 := [(typeKey PSBT_GLOBAL_TX_VERSION, le32bytes psbt.txVersion)]
      let v1 := match psbt.fallbackLocktime with
        | some fl => [(typeKey PSBT_GLOBAL_FALLBACK_LOCKTIME, le32bytes fl)]
        | none => []
      let v2 := [(typeKey PSBT_GLOBAL_INPUT_COUNT, encode psbt.inputs.length),
                 (typeKey PSBT_GLOBAL_OUTPUT_COUNT, encode psbt.outputs.length)]
      let v3 := match psbt.txModifiable with
        | some tm => [(typeKey PSBT_GLOBAL_TX_MODIFIABLE, [tm])]
        | none => []
      v0 ++ v1 ++ v2 ++ v3
    else []
  let eVer :=
    if psbt.getVersion > 0 then [(typeKey PSBT_GLOBAL_VERSION, le32bytes psbt.version)] else []
  eV0 ++ eV2 ++ eVer ++ psbt.proprietary ++ psbt.unknown

def PartiallySignedTransaction.serialize (psbt : PartiallySignedTransaction) : List UInt8 :=
  PSBT_MAGIC_BYTES ++
  serializeKVList psbt.globalToKVList ++ [PSBT_SEPARATOR] ++
  serializeList PSBTInput.serialize psbt.inputs ++
  serializeList PSBTOutput.serialize psbt.outputs

/-! ### Deserialization -/

private structure InputParseAcc where
  inp : PSBTInput
  foundPrevTxid : Bool := false
  foundPrevOut : Bool := false

def parseInputEntry (acc : InputParseAcc) (kv : KVEntry) : Option InputParseAcc :=
  let (key, val) := kv
  match readCS key true with
  | none => none
  | some (kt, keyRest) =>
    let inp := acc.inp
    if kt == PSBT_IN_NON_WITNESS_UTXO then
      if key.length != 1 then none
      else match parseExact (fun s => unserializeTransaction s true) val with
        | none => none
        | some tx => some { acc with inp := { inp with nonWitnessUtxo := some tx } }
    else if kt == PSBT_IN_WITNESS_UTXO then
      if key.length != 1 then none
      else match parseExact unserializeTxOut val with
        | none => none
        | some o => some { acc with inp := { inp with witnessUtxo := o } }
    else if kt == PSBT_IN_PARTIAL_SIG || kt == PSBT_IN_BIP32_DERIVATION ||
            kt == PSBT_IN_TAP_SCRIPT_SIG || kt == PSBT_IN_TAP_LEAF_SCRIPT ||
            kt == PSBT_IN_TAP_BIP32_DERIVATION || kt == 0x1a || kt == 0x1b || kt == 0x1c then
      none
    else if kt == PSBT_IN_SIGHASH then
      if key.length != 1 then none
      else match parseInt32Exact val with
        | none => none
        | some sh => some { acc with inp := { inp with sighashType := some sh } }
    else if kt == PSBT_IN_REDEEMSCRIPT then
      if key.length != 1 then none
      else some { acc with inp := { inp with redeemScript := val } }
    else if kt == PSBT_IN_WITNESSSCRIPT then
      if key.length != 1 then none
      else some { acc with inp := { inp with witnessScript := val } }
    else if kt == PSBT_IN_SCRIPTSIG then
      if key.length != 1 then none
      else some { acc with inp := { inp with finalScriptSig := val } }
    else if kt == PSBT_IN_SCRIPTWITNESS then
      if key.length != 1 then none
      else match parseExact unserializeWitness val with
        | none => none
        | some w => some { acc with inp := { inp with finalScriptWitness := w } }
    else if kt == PSBT_IN_RIPEMD160 then
      if key.length != 21 then none
      else some { acc with inp := { inp with ripemd160Preimages := kvInsert inp.ripemd160Preimages (key.drop 1) val } }
    else if kt == PSBT_IN_SHA256 then
      if key.length != 33 then none
      else some { acc with inp := { inp with sha256Preimages := kvInsert inp.sha256Preimages (key.drop 1) val } }
    else if kt == PSBT_IN_HASH160 then
      if key.length != 21 then none
      else some { acc with inp := { inp with hash160Preimages := kvInsert inp.hash160Preimages (key.drop 1) val } }
    else if kt == PSBT_IN_HASH256 then
      if key.length != 33 then none
      else some { acc with inp := { inp with hash256Preimages := kvInsert inp.hash256Preimages (key.drop 1) val } }
    else if kt == PSBT_IN_PREVIOUS_TXID then
      if key.length != 1 || inp.psbtVersion < 2 then none
      else match parseHash32Exact val with
        | none => none
        | some h => some { acc with inp := { inp with prevTxid := h }, foundPrevTxid := true }
    else if kt == PSBT_IN_OUTPUT_INDEX then
      if key.length != 1 || inp.psbtVersion < 2 then none
      else match parseUInt32Exact val with
        | none => none
        | some o => some { acc with inp := { inp with prevOut := o }, foundPrevOut := true }
    else if kt == PSBT_IN_SEQUENCE then
      if key.length != 1 || inp.psbtVersion < 2 then none
      else match parseUInt32Exact val with
        | none => none
        | some sq => some { acc with inp := { inp with sequence := some sq } }
    else if kt == PSBT_IN_REQUIRED_TIME_LOCKTIME then
      if key.length != 1 || inp.psbtVersion < 2 then none
      else match parseUInt32Exact val with
        | none => none
        | some tl =>
          if tl < LOCKTIME_THRESHOLD then none
          else some { acc with inp := { inp with timeLocktime := some tl } }
    else if kt == PSBT_IN_REQUIRED_HEIGHT_LOCKTIME then
      if key.length != 1 || inp.psbtVersion < 2 then none
      else match parseUInt32Exact val with
        | none => none
        | some hl =>
          if hl ≥ LOCKTIME_THRESHOLD || hl == 0 then none
          else some { acc with inp := { inp with heightLocktime := some hl } }
    else if kt == PSBT_IN_TAP_KEY_SIG then
      if key.length != 1 || val.length < 64 || val.length > 65 then none
      else some { acc with inp := { inp with tapKeySig := val } }
    else if kt == PSBT_IN_TAP_INTERNAL_KEY then
      if key.length != 1 then none
      else match parseHash32Exact val with
        | none => none
        | some h => some { acc with inp := { inp with tapInternalKey := h } }
    else if kt == PSBT_IN_TAP_MERKLE_ROOT then
      if key.length != 1 then none
      else match parseHash32Exact val with
        | none => none
        | some h => some { acc with inp := { inp with tapMerkleRoot := h } }
    else if kt == PSBT_IN_PROPRIETARY then
      if !validateProprietaryKey keyRest then none
      else some { acc with inp := { inp with proprietary := kvInsert inp.proprietary key val } }
    else
      some { acc with inp := { inp with unknown := kvInsert inp.unknown key val } }

def parseInputEntries (init : PSBTInput) (kvs : List KVEntry) : Option PSBTInput := do
  let acc ← kvs.foldlM parseInputEntry { inp := init }
  if acc.inp.psbtVersion ≥ 2 && (!acc.foundPrevTxid || !acc.foundPrevOut) then
    none
  else
    some acc.inp

def PSBTInput.unserialize (init : PSBTInput) (bs : List UInt8) : Option (PSBTInput × List UInt8) := do
  let (kvs, rest) ← readKVMap bs
  let inp ← parseInputEntries init kvs
  some (inp, rest)

private structure OutputParseAcc where
  out : PSBTOutput
  foundAmount : Bool := false
  foundScript : Bool := false

def parseOutputEntry (acc : OutputParseAcc) (kv : KVEntry) : Option OutputParseAcc :=
  let (key, val) := kv
  match readCS key true with
  | none => none
  | some (kt, keyRest) =>
    let out := acc.out
    if kt == PSBT_OUT_REDEEMSCRIPT then
      if key.length != 1 then none
      else some { acc with out := { out with redeemScript := val } }
    else if kt == PSBT_OUT_WITNESSSCRIPT then
      if key.length != 1 then none
      else some { acc with out := { out with witnessScript := val } }
    else if kt == PSBT_OUT_BIP32_DERIVATION || kt == PSBT_OUT_TAP_TREE ||
            kt == PSBT_OUT_TAP_BIP32_DERIVATION || kt == 0x08 then
      none
    else if kt == PSBT_OUT_AMOUNT then
      if key.length != 1 || out.psbtVersion < 2 then none
      else match parseInt64Exact val with
        | none => none
        | some amt => some { acc with out := { out with amount := amt }, foundAmount := true }
    else if kt == PSBT_OUT_SCRIPT then
      if key.length != 1 || out.psbtVersion < 2 then none
      else some { acc with out := { out with script := val }, foundScript := true }
    else if kt == PSBT_OUT_TAP_INTERNAL_KEY then
      if key.length != 1 then none
      else match parseHash32Exact val with
        | none => none
        | some h => some { acc with out := { out with tapInternalKey := h } }
    else if kt == PSBT_OUT_PROPRIETARY then
      if !validateProprietaryKey keyRest then none
      else some { acc with out := { out with proprietary := kvInsert out.proprietary key val } }
    else
      some { acc with out := { out with unknown := kvInsert out.unknown key val } }

def parseOutputEntries (init : PSBTOutput) (kvs : List KVEntry) : Option PSBTOutput := do
  let acc ← kvs.foldlM parseOutputEntry { out := init }
  if acc.out.psbtVersion ≥ 2 && (!acc.foundAmount || !acc.foundScript) then
    none
  else
    some acc.out

def PSBTOutput.unserialize (init : PSBTOutput) (bs : List UInt8) : Option (PSBTOutput × List UInt8) := do
  let (kvs, rest) ← readKVMap bs
  let out ← parseOutputEntries init kvs
  some (out, rest)

private structure GlobalParseAcc where
  version : Option UInt32 := none
  tx : Option Transaction := none
  txVersion : UInt32 := 0
  fallbackLocktime : Option UInt32 := none
  txModifiable : Option UInt8 := none
  inputCount : UInt64 := 0
  outputCount : UInt64 := 0
  foundInputCount : Bool := false
  foundOutputCount : Bool := false
  foundTxVersion : Bool := false
  foundFallbackLocktime : Bool := false
  proprietary : KVMap := []
  unknown : KVMap := []

def parseGlobalEntry (acc : GlobalParseAcc) (kv : KVEntry) : Option GlobalParseAcc :=
  let (key, val) := kv
  match readCS key true with
  | none => none
  | some (kt, keyRest) =>
    if kt == PSBT_GLOBAL_UNSIGNED_TX then
      if key.length != 1 then none
      else match parseExact (fun s => unserializeTransaction s false) val with
        | none => none
        | some tx =>
          if tx.vin.any (fun inp => !inp.scriptSig.isEmpty || !inp.witness.isEmpty) then none
          else some { acc with
            tx := some tx
            txVersion := tx.version
            fallbackLocktime := some tx.lockTime
            inputCount := tx.vin.length.toUInt64
            outputCount := tx.vout.length.toUInt64 }
    else if kt == PSBT_GLOBAL_XPUB then
      none
    else if kt == PSBT_GLOBAL_TX_VERSION then
      if key.length != 1 then none
      else match parseUInt32Exact val with
        | none => none
        | some v => some { acc with txVersion := v, foundTxVersion := true }
    else if kt == PSBT_GLOBAL_FALLBACK_LOCKTIME then
      if key.length != 1 then none
      else match parseUInt32Exact val with
        | none => none
        | some fl => some { acc with fallbackLocktime := some fl, foundFallbackLocktime := true }
    else if kt == PSBT_GLOBAL_INPUT_COUNT then
      if key.length != 1 then none
      else match parseCompactSizeExact val with
        | none => none
        | some cnt => some { acc with inputCount := cnt, foundInputCount := true }
    else if kt == PSBT_GLOBAL_OUTPUT_COUNT then
      if key.length != 1 then none
      else match parseCompactSizeExact val with
        | none => none
        | some cnt => some { acc with outputCount := cnt, foundOutputCount := true }
    else if kt == PSBT_GLOBAL_TX_MODIFIABLE then
      if key.length != 1 then none
      else match parseUInt8Exact val with
        | none => none
        | some tm => some { acc with txModifiable := some tm }
    else if kt == PSBT_GLOBAL_VERSION then
      if key.length != 1 then none
      else match parseUInt32Exact val with
        | none => none
        | some v =>
          if v > PSBT_HIGHEST_VERSION then none
          else some { acc with version := some v }
    else if kt == PSBT_GLOBAL_PROPRIETARY then
      if !validateProprietaryKey keyRest then none
      else some { acc with proprietary := kvInsert acc.proprietary key val }
    else
      some { acc with unknown := kvInsert acc.unknown key val }

def checkInputNonWitnessUtxo (inp : PSBTInput) : Bool :=
  match inp.nonWitnessUtxo with
  | none => true
  | some tx => txidOf tx == inp.prevTxid && inp.prevOut.toNat < tx.vout.length

def readV0Inputs (psbtVer : UInt32) : List TxIn → List UInt8 → Option (List PSBTInput × List UInt8)
  | [], bs => some ([], bs)
  | txin :: restIn, bs => do
    let init : PSBTInput :=
      { psbtVersion := psbtVer
        prevTxid := txin.prevout.hash
        prevOut := txin.prevout.n
        sequence := some txin.nSequence }
    let (inp, bs1) ← PSBTInput.unserialize init bs
    if !checkInputNonWitnessUtxo inp then none
    else
      let (inps, bs2) ← readV0Inputs psbtVer restIn bs1
      some (inp :: inps, bs2)

def readV2Inputs (psbtVer : UInt32) : Nat → List UInt8 → Option (List PSBTInput × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let init : PSBTInput := { psbtVersion := psbtVer }
    let (inp, bs1) ← PSBTInput.unserialize init bs
    if !checkInputNonWitnessUtxo inp then none
    else
      let (inps, bs2) ← readV2Inputs psbtVer n bs1
      some (inp :: inps, bs2)

def readV0Outputs (psbtVer : UInt32) : List TxOut → List UInt8 → Option (List PSBTOutput × List UInt8)
  | [], bs => some ([], bs)
  | txout :: restOut, bs => do
    let init : PSBTOutput :=
      { psbtVersion := psbtVer
        amount := txout.nValue
        script := txout.scriptPubKey }
    let (out, bs1) ← PSBTOutput.unserialize init bs
    let (outs, bs2) ← readV0Outputs psbtVer restOut bs1
    some (out :: outs, bs2)

def readV2Outputs (psbtVer : UInt32) : Nat → List UInt8 → Option (List PSBTOutput × List UInt8)
  | 0, bs => some ([], bs)
  | n + 1, bs => do
    let init : PSBTOutput := { psbtVersion := psbtVer }
    let (out, bs1) ← PSBTOutput.unserialize init bs
    let (outs, bs2) ← readV2Outputs psbtVer n bs1
    some (out :: outs, bs2)

def PartiallySignedTransaction.unserialize (bs : List UInt8) :
    Option (PartiallySignedTransaction × List UInt8) := do
  let (magic, bs1) ← readBytes bs 5
  if magic != PSBT_MAGIC_BYTES then none
  else
    let (gkvs, bs2) ← readKVMap bs1
    let g ← gkvs.foldlM parseGlobalEntry {}
    let psbtVer := g.version.getD 0
    if psbtVer == 0 then
      match g.tx with
      | none => none
      | some tx =>
        if g.foundTxVersion || g.foundFallbackLocktime || g.foundInputCount ||
           g.foundOutputCount || g.txModifiable.isSome then none
        else
          let (inps, bs3) ← readV0Inputs psbtVer tx.vin bs2
          let (outs, bs4) ← readV0Outputs psbtVer tx.vout bs3
          some ({
            version := 0
            txVersion := g.txVersion
            fallbackLocktime := g.fallbackLocktime
            txModifiable := none
            inputs := inps
            outputs := outs
            proprietary := g.proprietary
            unknown := g.unknown
          }, bs4)
    else if psbtVer == 2 then
      if !g.foundTxVersion || !g.foundInputCount || !g.foundOutputCount || g.tx.isSome then none
      else
        let (inps, bs3) ← readV2Inputs psbtVer g.inputCount.toNat bs2
        let (outs, bs4) ← readV2Outputs psbtVer g.outputCount.toNat bs3
        some ({
          version := 2
          txVersion := g.txVersion
          fallbackLocktime := g.fallbackLocktime
          txModifiable := g.txModifiable
          inputs := inps
          outputs := outs
          proprietary := g.proprietary
          unknown := g.unknown
        }, bs4)
    else
      none

def decodeRawPSBT (bs : List UInt8) : Option PartiallySignedTransaction :=
  match PartiallySignedTransaction.unserialize bs with
  | some (psbt, []) => some psbt
  | _ => none

/-! ### Codec Well-Formedness & Theorems -/

private theorem serBytes_append_nonempty (a b : List UInt8) :
    (serBytes a ++ b).isEmpty = false := by
  unfold serBytes Bytes.compactSize
  by_cases h1 : a.length < 253
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a.length ≤ 0xffff
    · simp [h2]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : a.length ≤ 0xffffffff <;> simp [h3]

theorem readKVMapAux_serializeKVList (kvs : List KVEntry) (rest : List UInt8)
    (seen : List (List UInt8)) (acc : List KVEntry)
    (hdisj : ∀ kv ∈ kvs, ¬ seen.contains kv.1 = true)
    (hnodup : (kvs.map Prod.fst).Nodup)
    (hbounds : ∀ kv ∈ kvs, kv.1.length > 0 ∧ kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE) :
    readKVMapAux (serializeKVList kvs ++ [PSBT_SEPARATOR] ++ rest) seen acc =
      some (acc.reverse ++ kvs, rest) := by
  induction kvs generalizing seen acc with
  | nil =>
    simp only [serializeKVList, List.nil_append, List.singleton_append, PSBT_SEPARATOR]
    unfold readKVMapAux
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have h0 : readVarBytes (0 :: rest) = some ([], rest) := by
      have hser : serBytes ([] : List UInt8) = [0] := rfl
      simpa [hser] using ConsensusSer.readVarBytes_serBytes [] rest (by simp [ConsensusSer.MAX_SIZE])
    split
    · next heq => rw [h0] at heq; cases heq
    · next k bs1 heq =>
      rw [h0] at heq
      injection heq with hp; injection hp with hk hbs1
      subst hk; subst hbs1
      simp
  | cons kv tail ih =>
    rcases kv with ⟨k, v⟩
    have hkv := hbounds (k, v) (List.mem_cons_self ..)
    have htail_bounds : ∀ x ∈ tail, x.1.length > 0 ∧ x.1.length ≤ ConsensusSer.MAX_SIZE ∧ x.2.length ≤ ConsensusSer.MAX_SIZE :=
      fun x hx => hbounds x (List.mem_cons_of_mem _ hx)
    have hnot_seen : seen.contains k = false := by
      cases hc : seen.contains k with
      | false => rfl
      | true => exact absurd hc (hdisj (k, v) (List.mem_cons_self ..))
    have hk_ne : k.isEmpty = false := by
      cases k with
      | nil => simp at hkv
      | cons _ _ => rfl
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hk_not_in, htail_nodup⟩
    simp only [serializeKVList, List.append_assoc, List.singleton_append]
    have hser_nonempty := serBytes_append_nonempty k (serBytes v ++ (serializeKVList tail ++ (PSBT_SEPARATOR :: rest)))
    unfold readKVMapAux
    rw [hser_nonempty]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hrk : readVarBytes (serBytes k ++ (serBytes v ++ (serializeKVList tail ++ (PSBT_SEPARATOR :: rest)))) =
        some (k, serBytes v ++ (serializeKVList tail ++ (PSBT_SEPARATOR :: rest))) :=
      ConsensusSer.readVarBytes_serBytes k _ hkv.2.1
    have hrv : readVarBytes (serBytes v ++ (serializeKVList tail ++ (PSBT_SEPARATOR :: rest))) =
        some (v, serializeKVList tail ++ (PSBT_SEPARATOR :: rest)) :=
      ConsensusSer.readVarBytes_serBytes v _ hkv.2.2
    split
    · next heq => rw [hrk] at heq; cases heq
    · next k' bs1 heq =>
      rw [hrk] at heq
      injection heq with hp; injection hp with hk' hbs1
      subst hk'; subst hbs1
      simp only [hk_ne, hnot_seen, Bool.false_eq_true, ↓reduceIte]
      split
      · next heq2 => rw [hrv] at heq2; cases heq2
      · next v' bs2 heq2 =>
        rw [hrv] at heq2
        injection heq2 with hp2; injection hp2 with hv' hbs2
        subst hv'; subst hbs2
        have hdisj' : ∀ x ∈ tail, ¬ (k :: seen).contains x.1 = true := by
          intro x hx hc
          simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at hc
          rcases hc with rfl | hmem
          · exact hk_not_in (List.mem_map.mpr ⟨x, hx, rfl⟩)
          · exact hdisj x (List.mem_cons_of_mem _ hx) hmem
        have hrec := ih (k :: seen) ((k, v) :: acc) hdisj' htail_nodup htail_bounds
        simp only [List.append_assoc, List.singleton_append] at hrec
        rw [hrec]
        simp [List.reverse_cons, List.append_assoc]

theorem readKVMap_serializeKVList (kvs : List KVEntry) (rest : List UInt8)
    (hnodup : (kvs.map Prod.fst).Nodup)
    (hbounds : ∀ kv ∈ kvs, kv.1.length > 0 ∧ kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE) :
    readKVMap (serializeKVList kvs ++ [PSBT_SEPARATOR] ++ rest) = some (kvs, rest) := by
  unfold readKVMap
  have h := readKVMapAux_serializeKVList kvs rest [] [] (fun _ _ h => by simp at h) hnodup hbounds
  simpa using h

theorem readKVMap_rejects_dup_key (k v1 v2 : List UInt8) (rest : List UInt8)
    (hk_pos : k.length > 0) (hk_le : k.length ≤ ConsensusSer.MAX_SIZE)
    (hv1 : v1.length ≤ ConsensusSer.MAX_SIZE) :
    readKVMap (serBytes k ++ serBytes v1 ++ serBytes k ++ serBytes v2 ++ rest) = none := by
  unfold readKVMap
  simp only [List.append_assoc]
  have hne := serBytes_append_nonempty k (serBytes v1 ++ (serBytes k ++ (serBytes v2 ++ rest)))
  have hk_ne : k.isEmpty = false := by
    cases k with
    | nil => simp at hk_pos
    | cons _ _ => rfl
  unfold readKVMapAux
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hrk1 : readVarBytes (serBytes k ++ (serBytes v1 ++ (serBytes k ++ (serBytes v2 ++ rest)))) =
      some (k, serBytes v1 ++ (serBytes k ++ (serBytes v2 ++ rest))) :=
    ConsensusSer.readVarBytes_serBytes k _ hk_le
  have hrv1 : readVarBytes (serBytes v1 ++ (serBytes k ++ (serBytes v2 ++ rest))) =
      some (v1, serBytes k ++ (serBytes v2 ++ rest)) :=
    ConsensusSer.readVarBytes_serBytes v1 _ hv1
  split
  · rfl
  · next k' bs1 heq =>
    rw [hrk1] at heq
    injection heq with hp; injection hp with hk' hbs1
    subst hk'; subst hbs1
    simp only [hk_ne, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    · next v1' bs2 heq2 =>
      rw [hrv1] at heq2
      injection heq2 with hp2; injection hp2 with hv1' hbs2
      subst hv1'; subst hbs2
      have hne2 := serBytes_append_nonempty k (serBytes v2 ++ rest)
      unfold readKVMapAux
      rw [hne2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrk2 : readVarBytes (serBytes k ++ (serBytes v2 ++ rest)) = some (k, serBytes v2 ++ rest) :=
        ConsensusSer.readVarBytes_serBytes k _ hk_le
      split
      · rfl
      · next k'' bs3 heq3 =>
        rw [hrk2] at heq3
        injection heq3 with hp3; injection hp3 with hk'' _
        subst hk''
        simp [hk_ne]

theorem unserialize_bad_magic (bs : List UInt8) (h : bs.take 5 ≠ PSBT_MAGIC_BYTES) :
    PartiallySignedTransaction.unserialize bs = none := by
  unfold PartiallySignedTransaction.unserialize
  cases hb : readBytes bs 5 with
  | none => simp
  | some p =>
    rcases p with ⟨m, rest⟩
    have hb' := hb
    unfold readBytes at hb'
    split at hb'
    · injection hb' with hp
      injection hp with hm _
      subst hm
      have hne : (bs.take 5 != PSBT_MAGIC_BYTES) = true := bne_iff_ne.mpr h
      simp only [Option.bind_eq_bind, Option.bind_some, hne, ↓reduceIte]
    · cases hb'

theorem decodeRawPSBT_bad_magic (bs : List UInt8) (h : bs.take 5 ≠ PSBT_MAGIC_BYTES) :
    decodeRawPSBT bs = none := by
  unfold decodeRawPSBT
  rw [unserialize_bad_magic bs h]

theorem unserialize_dup_global_key (k v1 v2 rest : List UInt8)
    (hk_pos : k.length > 0) (hk_le : k.length ≤ ConsensusSer.MAX_SIZE)
    (hv1 : v1.length ≤ ConsensusSer.MAX_SIZE) :
    PartiallySignedTransaction.unserialize
      (PSBT_MAGIC_BYTES ++ serBytes k ++ serBytes v1 ++ serBytes k ++ serBytes v2 ++ rest) = none := by
  unfold PartiallySignedTransaction.unserialize
  have h5 : PSBT_MAGIC_BYTES.length = 5 := rfl
  simp only [List.append_assoc]
  rw [← h5, ConsensusSer.readBytes_append]
  simp only [Option.bind_eq_bind, Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hdup := readKVMap_rejects_dup_key k v1 v2 rest hk_pos hk_le hv1
  simp only [List.append_assoc] at hdup
  rw [hdup]
  rfl

theorem unserialize_dup_input_key (init : PSBTInput) (k v1 v2 rest : List UInt8)
    (hk_pos : k.length > 0) (hk_le : k.length ≤ ConsensusSer.MAX_SIZE)
    (hv1 : v1.length ≤ ConsensusSer.MAX_SIZE) :
    PSBTInput.unserialize init (serBytes k ++ serBytes v1 ++ serBytes k ++ serBytes v2 ++ rest) = none := by
  unfold PSBTInput.unserialize
  rw [readKVMap_rejects_dup_key k v1 v2 rest hk_pos hk_le hv1]
  rfl

theorem unserialize_dup_output_key (init : PSBTOutput) (k v1 v2 rest : List UInt8)
    (hk_pos : k.length > 0) (hk_le : k.length ≤ ConsensusSer.MAX_SIZE)
    (hv1 : v1.length ≤ ConsensusSer.MAX_SIZE) :
    PSBTOutput.unserialize init (serBytes k ++ serBytes v1 ++ serBytes k ++ serBytes v2 ++ rest) = none := by
  unfold PSBTOutput.unserialize
  rw [readKVMap_rejects_dup_key k v1 v2 rest hk_pos hk_le hv1]
  rfl

theorem unserialize_reject_v1 :
    PartiallySignedTransaction.unserialize
      (PSBT_MAGIC_BYTES ++ serBytes [0xFB] ++ serBytes (le32bytes 1) ++ [PSBT_SEPARATOR]) = none := by
  unfold PartiallySignedTransaction.unserialize
  have h5 : PSBT_MAGIC_BYTES.length = 5 := rfl
  simp only [List.append_assoc]
  rw [← h5, ConsensusSer.readBytes_append]
  simp only [Option.bind_eq_bind, Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hkv : readKVMap (serBytes [0xFB] ++ (serBytes (le32bytes 1) ++ [PSBT_SEPARATOR])) =
      some ([([0xFB], le32bytes 1)], []) := by
    have h := readKVMap_serializeKVList [([0xFB], le32bytes 1)] [] (by decide) (by
      intro kv hmem; simp at hmem; subst hmem; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩)
    simpa [serializeKVList, List.append_assoc] using h
  rw [hkv]
  simp only [Option.bind_some, List.foldlM_cons, List.foldlM_nil]
  have h1 : parseGlobalEntry {} ([0xFB], le32bytes 1) = some { version := some 1 } := by
    unfold parseGlobalEntry
    have hcs : readCS [0xFB] true = some (0xFB, []) := by decide
    have hpe : parseUInt32Exact (le32bytes 1) = some 1 := by
      unfold parseUInt32Exact parseExact
      have h := ConsensusSer.readUInt32LE_le32bytes 1 []
      rw [List.append_nil] at h; rw [h]
    simp [hcs, hpe, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB, PSBT_GLOBAL_TX_VERSION,
      PSBT_GLOBAL_FALLBACK_LOCKTIME, PSBT_GLOBAL_INPUT_COUNT, PSBT_GLOBAL_OUTPUT_COUNT,
      PSBT_GLOBAL_TX_MODIFIABLE, PSBT_GLOBAL_VERSION, PSBT_HIGHEST_VERSION]
  rw [h1]
  simp

theorem unserialize_reject_unsupported_version (v : UInt32) (hv : v > PSBT_HIGHEST_VERSION) :
    parseGlobalEntry {} ([0xFB], le32bytes v) = none := by
  unfold parseGlobalEntry
  have hcs : readCS [0xFB] true = some (0xFB, []) := by decide
  have hpe : parseUInt32Exact (le32bytes v) = some v := by
    unfold parseUInt32Exact parseExact
    have h := ConsensusSer.readUInt32LE_le32bytes v []
    rw [List.append_nil] at h; rw [h]
  simp [hcs, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB, PSBT_GLOBAL_TX_VERSION,
    PSBT_GLOBAL_FALLBACK_LOCKTIME, PSBT_GLOBAL_INPUT_COUNT, PSBT_GLOBAL_OUTPUT_COUNT,
    PSBT_GLOBAL_TX_MODIFIABLE, PSBT_GLOBAL_VERSION, hpe, hv]

theorem unserialize_v0_requires_unsigned_tx :
    PartiallySignedTransaction.unserialize (PSBT_MAGIC_BYTES ++ [PSBT_SEPARATOR]) = none := by
  unfold PartiallySignedTransaction.unserialize
  have h5 : PSBT_MAGIC_BYTES.length = 5 := rfl
  rw [← h5, ConsensusSer.readBytes_append]
  simp only [Option.bind_eq_bind, Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hkv : readKVMap [PSBT_SEPARATOR] = some ([], []) := by
    have h := readKVMap_serializeKVList [] [] (by decide) (fun _ h => by cases h)
    simpa [serializeKVList] using h
  rw [hkv]
  simp

theorem parseGlobalEntry_rejects_signed_unsigned_tx (tx : Transaction)
    (hwf : tx.WellFormed) (hnowit : tx.hasWitness = false)
    (hsigned : tx.vin.any (fun inp => !inp.scriptSig.isEmpty || !inp.witness.isEmpty) = true) :
    parseGlobalEntry {} ([0x00], serializeTransaction tx false) = none := by
  unfold parseGlobalEntry
  have hcs : readCS [0x00] true = some (0, []) := by decide
  have hrt := ConsensusSer.tx_roundtrip_noWitness tx [] hwf hnowit
  have hpe : parseExact (fun s => unserializeTransaction s false) (serializeTransaction tx false) = some tx := by
    unfold parseExact
    dsimp only
    rw [List.append_nil] at hrt
    rw [hrt]
  simp [hcs, PSBT_GLOBAL_UNSIGNED_TX, hpe, hsigned]

/-! ### Round-trip soundness for well-formed PSBTs (v0 and v2) -/

def isUnknownGlobalKey (k : List UInt8) : Prop :=
  ∃ t r, readCS k true = some (t, r) ∧
    t ≠ PSBT_GLOBAL_UNSIGNED_TX ∧ t ≠ PSBT_GLOBAL_XPUB ∧ t ≠ PSBT_GLOBAL_TX_VERSION ∧
    t ≠ PSBT_GLOBAL_FALLBACK_LOCKTIME ∧ t ≠ PSBT_GLOBAL_INPUT_COUNT ∧ t ≠ PSBT_GLOBAL_OUTPUT_COUNT ∧
    t ≠ PSBT_GLOBAL_TX_MODIFIABLE ∧ t ≠ PSBT_GLOBAL_VERSION ∧ t ≠ PSBT_GLOBAL_PROPRIETARY

def isUnknownInputKey (k : List UInt8) : Prop :=
  ∃ t r, readCS k true = some (t, r) ∧
    t ≠ PSBT_IN_NON_WITNESS_UTXO ∧ t ≠ PSBT_IN_WITNESS_UTXO ∧ t ≠ PSBT_IN_PARTIAL_SIG ∧
    t ≠ PSBT_IN_SIGHASH ∧ t ≠ PSBT_IN_REDEEMSCRIPT ∧ t ≠ PSBT_IN_WITNESSSCRIPT ∧
    t ≠ PSBT_IN_BIP32_DERIVATION ∧ t ≠ PSBT_IN_SCRIPTSIG ∧ t ≠ PSBT_IN_SCRIPTWITNESS ∧
    t ≠ PSBT_IN_RIPEMD160 ∧ t ≠ PSBT_IN_SHA256 ∧ t ≠ PSBT_IN_HASH160 ∧ t ≠ PSBT_IN_HASH256 ∧
    t ≠ PSBT_IN_PREVIOUS_TXID ∧ t ≠ PSBT_IN_OUTPUT_INDEX ∧ t ≠ PSBT_IN_SEQUENCE ∧
    t ≠ PSBT_IN_REQUIRED_TIME_LOCKTIME ∧ t ≠ PSBT_IN_REQUIRED_HEIGHT_LOCKTIME ∧
    t ≠ PSBT_IN_TAP_KEY_SIG ∧ t ≠ PSBT_IN_TAP_SCRIPT_SIG ∧ t ≠ PSBT_IN_TAP_LEAF_SCRIPT ∧
    t ≠ PSBT_IN_TAP_BIP32_DERIVATION ∧ t ≠ PSBT_IN_TAP_INTERNAL_KEY ∧ t ≠ PSBT_IN_TAP_MERKLE_ROOT ∧
    t ≠ 0x1a ∧ t ≠ 0x1b ∧ t ≠ 0x1c ∧ t ≠ PSBT_IN_PROPRIETARY

def isUnknownOutputKey (k : List UInt8) : Prop :=
  ∃ t r, readCS k true = some (t, r) ∧
    t ≠ PSBT_OUT_REDEEMSCRIPT ∧ t ≠ PSBT_OUT_WITNESSSCRIPT ∧ t ≠ PSBT_OUT_BIP32_DERIVATION ∧
    t ≠ PSBT_OUT_AMOUNT ∧ t ≠ PSBT_OUT_SCRIPT ∧ t ≠ PSBT_OUT_TAP_INTERNAL_KEY ∧
    t ≠ PSBT_OUT_TAP_TREE ∧ t ≠ PSBT_OUT_TAP_BIP32_DERIVATION ∧ t ≠ 0x08 ∧ t ≠ PSBT_OUT_PROPRIETARY

def PSBTInput.CodecWellFormed (inp : PSBTInput) : Prop :=
  (inp.psbtVersion = 0 ∨ inp.psbtVersion = 2) ∧
  inp.prevTxid.length = 32 ∧
  (inp.psbtVersion = 0 → inp.sequence.isSome = true ∧ inp.timeLocktime = none ∧ inp.heightLocktime = none) ∧
  (∀ tl, inp.timeLocktime = some tl → tl ≥ LOCKTIME_THRESHOLD) ∧
  (∀ hl, inp.heightLocktime = some hl → hl > 0 ∧ hl < LOCKTIME_THRESHOLD) ∧
  (∀ tx, inp.nonWitnessUtxo = some tx →
    tx.WellFormed ∧ tx.hasWitness = false ∧
    (serializeTransaction tx false).length ≤ ConsensusSer.MAX_SIZE ∧
    txidOf tx = inp.prevTxid ∧ inp.prevOut.toNat < tx.vout.length) ∧
  (txOutIsNull inp.witnessUtxo = false →
    inp.witnessUtxo.WellFormed ∧ (serializeTxOut inp.witnessUtxo).length ≤ ConsensusSer.MAX_SIZE) ∧
  (txOutIsNull inp.witnessUtxo = true → inp.witnessUtxo = txOutNull) ∧
  inp.redeemScript.length ≤ ConsensusSer.MAX_SIZE ∧
  inp.witnessScript.length ≤ ConsensusSer.MAX_SIZE ∧
  inp.finalScriptSig.length ≤ ConsensusSer.MAX_SIZE ∧
  inp.finalScriptWitness.length ≤ ConsensusSer.MAX_SIZE ∧
  (∀ w ∈ inp.finalScriptWitness, w.length ≤ ConsensusSer.MAX_SIZE) ∧
  (serializeWitness inp.finalScriptWitness).length ≤ ConsensusSer.MAX_SIZE ∧
  (∀ sh, inp.sighashType = some sh → -(2 ^ 31 : Int) ≤ sh ∧ sh < (2 ^ 31 : Int)) ∧
  inp.ripemd160Preimages = [] ∧ inp.sha256Preimages = [] ∧
  inp.hash160Preimages = [] ∧ inp.hash256Preimages = [] ∧
  inp.tapKeySig = [] ∧ inp.tapInternalKey = zeroHash32 ∧ inp.tapMerkleRoot = zeroHash32 ∧
  inp.proprietary = [] ∧
  kvSorted inp.unknown ∧
  (∀ kv ∈ inp.unknown, isUnknownInputKey kv.1 ∧ kv.1.length > 0 ∧
    kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE) ∧
  ((!inp.finalScriptSig.isEmpty || !inp.finalScriptWitness.isEmpty) = true →
    inp.sighashType = none ∧ inp.redeemScript = [] ∧ inp.witnessScript = [])

def PSBTOutput.CodecWellFormed (out : PSBTOutput) : Prop :=
  (out.psbtVersion = 0 ∨ out.psbtVersion = 2) ∧
  -(2 ^ 63 : Int) ≤ out.amount ∧ out.amount < (2 ^ 63 : Int) ∧
  out.script.length ≤ ConsensusSer.MAX_SIZE ∧
  out.redeemScript.length ≤ ConsensusSer.MAX_SIZE ∧
  out.witnessScript.length ≤ ConsensusSer.MAX_SIZE ∧
  out.tapInternalKey = zeroHash32 ∧
  out.proprietary = [] ∧
  kvSorted out.unknown ∧
  (∀ kv ∈ out.unknown, isUnknownOutputKey kv.1 ∧ kv.1.length > 0 ∧
    kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE)

def PartiallySignedTransaction.CodecWellFormed (psbt : PartiallySignedTransaction) : Prop :=
  (psbt.version = 0 ∨ psbt.version = 2) ∧
  (psbt.version = 0 → psbt.inputs.length > 0 ∧ psbt.fallbackLocktime.isSome = true ∧ psbt.txModifiable = none ∧
    ∀ utx, psbt.getUnsignedTx = some utx → (serializeTransaction utx false).length ≤ ConsensusSer.MAX_SIZE) ∧
  psbt.inputs.length ≤ ConsensusSer.MAX_INPUTS_PER_BLOCK ∧
  psbt.outputs.length ≤ ConsensusSer.MAX_OUTPUTS_PER_BLOCK ∧
  (∀ inp ∈ psbt.inputs, inp.psbtVersion = psbt.version ∧ inp.CodecWellFormed) ∧
  (∀ out ∈ psbt.outputs, out.psbtVersion = psbt.version ∧ out.CodecWellFormed) ∧
  psbt.proprietary = [] ∧
  kvSorted psbt.unknown ∧
  (∀ kv ∈ psbt.unknown, isUnknownGlobalKey kv.1 ∧ kv.1.length > 0 ∧
    kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE)

private theorem kvSorted_map_nodup {m : KVMap} (hs : kvSorted m) : (m.map Prod.fst).Nodup := by
  induction m with
  | nil => simp
  | cons e rest ih =>
    rcases e with ⟨k, v⟩
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (kvSorted_tail hs)⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨e', he', hk⟩
    have hlt := kvSorted_head_lt hs e' he'
    rw [hk, lexLt_irrefl] at hlt
    cases hlt

private theorem int32_roundtrip (n : Int) (hlo : -(2 ^ 31 : Int) ≤ n) (hhi : n < (2 ^ 31 : Int)) :
    (Int32.ofUInt32 (Int32.ofInt n).toUInt32).toInt = n := by
  have h1 : Int32.ofUInt32 (Int32.ofInt n).toUInt32 = Int32.ofInt n := by
    cases Int32.ofInt n; rfl
  rw [h1, Int32.toInt_ofInt]
  change n.bmod (2 ^ 32 : Nat) = n
  simp only [Int.bmod]
  split <;> omega

private theorem foldlM_unknown_input (acc : InputParseAcc) (unk : KVMap)
    (hunk : ∀ kv ∈ unk, isUnknownInputKey kv.1) :
    unk.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with unknown := kvMerge acc.inp.unknown unk } } := by
  induction unk generalizing acc with
  | nil => simp [kvMerge]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rcases hunk (k, v) (List.mem_cons_self ..) with ⟨t, r, hcs, ht1, ht2, ht3, ht4, ht5, ht6,
      ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, ht16, ht17, ht18, ht19, ht20, ht21,
      ht22, ht23, ht24, ht25, ht26, ht27, ht28⟩
    have hstep : parseInputEntry acc (k, v) =
        some { acc with inp := { acc.inp with unknown := kvInsert acc.inp.unknown k v } } := by
      unfold parseInputEntry
      simp [hcs, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12,
        ht13, ht14, ht15, ht16, ht17, ht18, ht19, ht20, ht21, ht22, ht23, ht24, ht25, ht26, ht27,
        ht28]
    simp only [List.foldlM_cons, hstep, bind, Option.bind_some]
    exact ih { acc with inp := { acc.inp with unknown := kvInsert acc.inp.unknown k v } }
      (fun x hx => hunk x (List.mem_cons_of_mem _ hx))

private theorem foldlM_unknown_output (acc : OutputParseAcc) (unk : KVMap)
    (hunk : ∀ kv ∈ unk, isUnknownOutputKey kv.1) :
    unk.foldlM parseOutputEntry acc =
      some { acc with out := { acc.out with unknown := kvMerge acc.out.unknown unk } } := by
  induction unk generalizing acc with
  | nil => simp [kvMerge]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rcases hunk (k, v) (List.mem_cons_self ..) with ⟨t, r, hcs, ht1, ht2, ht3, ht4, ht5, ht6,
      ht7, ht8, ht9, ht10⟩
    have hstep : parseOutputEntry acc (k, v) =
        some { acc with out := { acc.out with unknown := kvInsert acc.out.unknown k v } } := by
      unfold parseOutputEntry
      simp [hcs, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10]
    simp only [List.foldlM_cons, hstep, bind, Option.bind_some]
    exact ih { acc with out := { acc.out with unknown := kvInsert acc.out.unknown k v } }
      (fun x hx => hunk x (List.mem_cons_of_mem _ hx))

private theorem foldlM_unknown_global (acc : GlobalParseAcc) (unk : KVMap)
    (hunk : ∀ kv ∈ unk, isUnknownGlobalKey kv.1) :
    unk.foldlM parseGlobalEntry acc =
      some { acc with unknown := kvMerge acc.unknown unk } := by
  induction unk generalizing acc with
  | nil => simp [kvMerge]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    rcases hunk (k, v) (List.mem_cons_self ..) with ⟨t, r, hcs, ht1, ht2, ht3, ht4, ht5, ht6,
      ht7, ht8, ht9⟩
    have hstep : parseGlobalEntry acc (k, v) =
        some { acc with unknown := kvInsert acc.unknown k v } := by
      unfold parseGlobalEntry
      simp only [hcs, beq_iff_eq, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ↓reduceIte]
    simp only [List.foldlM_cons, hstep, bind, Option.bind_some]
    exact ih { acc with unknown := kvInsert acc.unknown k v }
      (fun x hx => hunk x (List.mem_cons_of_mem _ hx))

private theorem kvMerge_nil_left {m : KVMap} (hs : kvSorted m) : kvMerge [] m = m := by
  apply kvSorted_ext (kvMerge_sorted (a := []) trivial m) hs
  intro k
  rw [kvMerge_lookup (a := []) trivial k]
  rfl

private theorem foldlM_append_opt {α β : Type} (f : α → β → Option α) (xs ys : List β) (init : α) :
    (xs ++ ys).foldlM f init = (xs.foldlM f init).bind (fun a => ys.foldlM f a) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.foldlM_cons]
    cases f init x with
    | none => rfl
    | some a => exact ih a

private theorem nodup_append_of_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
    simp only [List.nodup_cons] at hx
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or]
    exact ⟨⟨hx.1, hd a (List.mem_cons_self ..)⟩,
      ih hx.2 (fun b hb => hd b (List.mem_cons_of_mem _ hb))⟩

theorem psbtOutput_roundtrip (out : PSBTOutput) (rest : List UInt8) (hwf : out.CodecWellFormed) :
    let init : PSBTOutput :=
      if out.psbtVersion < 2 then
        { psbtVersion := out.psbtVersion, amount := out.amount, script := out.script }
      else
        { psbtVersion := out.psbtVersion }
    PSBTOutput.unserialize init (out.serialize ++ rest) = some (out, rest) := by
  rcases hwf with ⟨hver, hamt_lo, hamt_hi, hscr, hrs, hws, htik, hprop, hunk_sorted, hunk⟩
  intro init
  unfold PSBTOutput.unserialize PSBTOutput.serialize
  rw [List.append_assoc]
  have htik_zero : isAllZeros out.tapInternalKey = true := by rw [htik]; decide
  let o0 : List KVEntry := if !out.redeemScript.isEmpty then [([0x00], out.redeemScript)] else []
  let o1 : List KVEntry := if !out.witnessScript.isEmpty then [([0x01], out.witnessScript)] else []
  let oV2 : List KVEntry := if out.psbtVersion ≥ 2 then [([0x03], le64bytes (Int64.ofInt out.amount).toUInt64), ([0x04], out.script)] else []
  let oPre : List KVEntry := o0 ++ o1 ++ oV2
  have hkvs_eq : out.toKVList = oPre ++ out.unknown := by
    unfold PSBTOutput.toKVList
    simp only [oPre, o0, o1, oV2, typeKey, encode, Bytes.compactSize, PSBT_OUT_REDEEMSCRIPT,
      PSBT_OUT_WITNESSSCRIPT, PSBT_OUT_AMOUNT, PSBT_OUT_SCRIPT, hprop, htik_zero, Bool.not_true,
      List.append_nil, List.append_assoc]
    rfl
  have hsubO : List.Sublist (oPre.map Prod.fst) ([[0x00], [0x01], [0x03], [0x04]] : List (List UInt8)) := by
    have s0 : List.Sublist (o0.map Prod.fst) [[0x00]] := by simp only [o0]; split <;> simp
    have s1 : List.Sublist (o1.map Prod.fst) [[0x01]] := by simp only [o1]; split <;> simp
    have s2 : List.Sublist (oV2.map Prod.fst) [[0x03], [0x04]] := by simp only [oV2]; split <;> simp
    simp only [oPre, List.map_append]
    exact (s0.append s1).append s2
  have hnodup : (out.toKVList.map Prod.fst).Nodup := by
    rw [hkvs_eq, List.map_append]
    apply nodup_append_of_disj (List.Nodup.sublist hsubO (by decide)) (kvSorted_map_nodup hunk_sorted)
    intro k hk hmem
    have hkin := hsubO.subset hk
    rcases List.mem_map.mp hmem with ⟨kv, hkv, rfl⟩
    rcases (hunk kv hkv).1 with ⟨t, r, hcs, ht0, ht1, _, ht3, ht4, _, _, _, _, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
    rcases hkin with heq | heq | heq | heq <;> rw [heq] at hcs
    · have : readCS [0x00] true = some (0, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht0 (Prod.mk.inj hp).1.symm
    · have : readCS [0x01] true = some (1, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht1 (Prod.mk.inj hp).1.symm
    · have : readCS [0x03] true = some (3, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht3 (Prod.mk.inj hp).1.symm
    · have : readCS [0x04] true = some (4, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht4 (Prod.mk.inj hp).1.symm
  have hbounds : ∀ kv ∈ out.toKVList, kv.1.length > 0 ∧ kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE := by
    rw [hkvs_eq]
    intro kv hkv
    simp only [oPre, List.mem_append] at hkv
    rcases hkv with ((h | h) | h) | h
    · simp only [o0] at h; split at h <;> simp at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hrs⟩
    · simp only [o1] at h; split at h <;> simp at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hws⟩
    · simp only [oV2] at h; split at h <;> simp at h
      rcases h with rfl | rfl
      · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le64bytes, ConsensusSer.MAX_SIZE]⟩
      · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hscr⟩
    · exact (hunk kv h).2
  have hrmap := readKVMap_serializeKVList out.toKVList rest hnodup hbounds
  simp only [List.append_assoc] at hrmap
  rw [hrmap]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold parseOutputEntries
  rw [hkvs_eq]
  simp only [oPre, foldlM_append_opt]
  have hf_rs : ∀ acc : OutputParseAcc,
      o0.foldlM parseOutputEntry acc =
      some { acc with out := { acc.out with redeemScript := if !out.redeemScript.isEmpty then out.redeemScript else acc.out.redeemScript } } := by
    intro acc; simp only [o0]
    by_cases h : (!out.redeemScript.isEmpty) = true
    · simp only [h, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      unfold parseOutputEntry
      have h0 : readCS [0x00] true = some (0, []) := by decide
      simp [h0, PSBT_OUT_REDEEMSCRIPT]
    · simp [h]
  have hf_ws : ∀ acc : OutputParseAcc,
      o1.foldlM parseOutputEntry acc =
      some { acc with out := { acc.out with witnessScript := if !out.witnessScript.isEmpty then out.witnessScript else acc.out.witnessScript } } := by
    intro acc; simp only [o1]
    by_cases h : (!out.witnessScript.isEmpty) = true
    · simp only [h, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      unfold parseOutputEntry
      have h1 : readCS [0x01] true = some (1, []) := by decide
      simp [h1, PSBT_OUT_REDEEMSCRIPT, PSBT_OUT_WITNESSSCRIPT]
    · simp [h]
  have hpe_amt : parseInt64Exact (le64bytes (Int64.ofInt out.amount).toUInt64) = some out.amount := by
    unfold parseInt64Exact parseExact
    have h64 := ConsensusSer.readUInt64LE_le64bytes (Int64.ofInt out.amount).toUInt64 []
    rw [List.append_nil] at h64
    rw [h64]
    exact congrArg some (Bytes.int64_roundtrip out.amount hamt_lo hamt_hi)
  rw [hf_rs, Option.bind_some, hf_ws, Option.bind_some]
  have hrs_eq : (if !out.redeemScript.isEmpty then out.redeemScript else []) = out.redeemScript := by
    cases out.redeemScript <;> simp
  have hws_eq : (if !out.witnessScript.isEmpty then out.witnessScript else []) = out.witnessScript := by
    cases out.witnessScript <;> simp
  rcases hver with hv0 | hv2
  · have hlt2 : out.psbtVersion < 2 := by rw [hv0]; decide
    have hnotge : ¬ (out.psbtVersion ≥ 2) := by rw [hv0]; decide
    simp only [init, oV2, hlt2, hnotge, ↓reduceIte, List.foldlM_nil, pure, Option.bind_some]
    rw [foldlM_unknown_output _ _ (fun x hx => (hunk x hx).1)]
    simp only [hv0, kvMerge_nil_left hunk_sorted, hrs_eq, hws_eq]
    cases out
    simp_all
  · have hnotlt : ¬ (out.psbtVersion < 2) := by rw [hv2]; decide
    have hge2 : out.psbtVersion ≥ 2 := by rw [hv2]; decide
    simp only [init, oV2, hnotlt, hge2, ↓reduceIte]
    have h3 : readCS [0x03] true = some (3, []) := by decide
    have h4 : readCS [0x04] true = some (4, []) := by decide
    have hstep34 : ([([0x03], le64bytes (Int64.ofInt out.amount).toUInt64), ([0x04], out.script)]).foldlM
        parseOutputEntry { out := { psbtVersion := out.psbtVersion, redeemScript := if !out.redeemScript.isEmpty then out.redeemScript else [], witnessScript := if !out.witnessScript.isEmpty then out.witnessScript else [] } } =
        some { out := { psbtVersion := out.psbtVersion, redeemScript := out.redeemScript, witnessScript := out.witnessScript, amount := out.amount, script := out.script }, foundAmount := true, foundScript := true } := by
      simp only [List.foldlM_cons, List.foldlM_nil]
      unfold parseOutputEntry
      simp [h3, h4, hnotlt, hpe_amt, PSBT_OUT_REDEEMSCRIPT, PSBT_OUT_WITNESSSCRIPT,
        PSBT_OUT_BIP32_DERIVATION, PSBT_OUT_TAP_TREE, PSBT_OUT_TAP_BIP32_DERIVATION,
        PSBT_OUT_AMOUNT, PSBT_OUT_SCRIPT]
    rw [hstep34, Option.bind_some]
    rw [foldlM_unknown_output _ _ (fun x hx => (hunk x hx).1)]
    simp only [kvMerge_nil_left hunk_sorted]
    cases out
    simp_all

theorem psbtInput_roundtrip (inp : PSBTInput) (rest : List UInt8) (hwf : inp.CodecWellFormed) :
    let init : PSBTInput :=
      if inp.psbtVersion < 2 then
        { psbtVersion := inp.psbtVersion, prevTxid := inp.prevTxid, prevOut := inp.prevOut, sequence := inp.sequence }
      else
        { psbtVersion := inp.psbtVersion }
    PSBTInput.unserialize init (inp.serialize ++ rest) = some (inp, rest) := by
  rcases hwf with ⟨hver, hptx_len, hv0_fields, htl_ok, hhl_ok, hnwu_ok, hwu_ok, hwu_null,
    hrs_le, hws_le, hfs_le, hfw_le, hfw_elems, hfw_ser, hsh_ok,
    hr160, hs256, hh160, hh256, htks, htik, htmr, hprop, hunk_sorted, hunk, hfinal_clean⟩
  intro init
  unfold PSBTInput.unserialize PSBTInput.serialize
  rw [List.append_assoc]
  have htik_z : isAllZeros inp.tapInternalKey = true := by rw [htik]; decide
  have htmr_z : isAllZeros inp.tapMerkleRoot = true := by rw [htmr]; decide
  let e0 : List KVEntry := match inp.nonWitnessUtxo with | some tx => [([0x00], serializeTransaction tx false)] | none => []
  let e1 : List KVEntry := if !txOutIsNull inp.witnessUtxo then [([0x01], serializeTxOut inp.witnessUtxo)] else []
  let eSh : List KVEntry := if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      match inp.sighashType with | some sh => [([0x03], le32bytes (Int32.ofInt sh).toUInt32)] | none => []
    else []
  let eRs : List KVEntry := if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      if !inp.redeemScript.isEmpty then [([0x04], inp.redeemScript)] else []
    else []
  let eWs : List KVEntry := if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      if !inp.witnessScript.isEmpty then [([0x05], inp.witnessScript)] else []
    else []
  let eFs : List KVEntry := if !inp.finalScriptSig.isEmpty then [([0x07], inp.finalScriptSig)] else []
  let eFw : List KVEntry := if !inp.finalScriptWitness.isEmpty then [([0x08], serializeWitness inp.finalScriptWitness)] else []
  let eV2Base : List KVEntry := if inp.psbtVersion ≥ 2 then [([0x0E], inp.prevTxid), ([0x0F], le32bytes inp.prevOut)] else []
  let eSeq : List KVEntry := if inp.psbtVersion ≥ 2 then match inp.sequence with | some sq => [([0x10], le32bytes sq)] | none => [] else []
  let eTl : List KVEntry := if inp.psbtVersion ≥ 2 then match inp.timeLocktime with | some tl => [([0x11], le32bytes tl)] | none => [] else []
  let eHl : List KVEntry := if inp.psbtVersion ≥ 2 then match inp.heightLocktime with | some hl => [([0x12], le32bytes hl)] | none => [] else []
  let preKvs : List KVEntry := e0 ++ e1 ++ eSh ++ eRs ++ eWs ++ eFs ++ eFw ++ eV2Base ++ eSeq ++ eTl ++ eHl
  have hkvs_eq : inp.toKVList = preKvs ++ inp.unknown := by
    unfold PSBTInput.toKVList
    simp only [preKvs, e0, e1, eSh, eRs, eWs, eFs, eFw, eV2Base, eSeq, eTl, eHl,
      typeKey, encode, Bytes.compactSize,
      PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
      PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG, PSBT_IN_SCRIPTWITNESS, PSBT_IN_PREVIOUS_TXID,
      PSBT_IN_OUTPUT_INDEX, PSBT_IN_SEQUENCE, PSBT_IN_REQUIRED_TIME_LOCKTIME,
      PSBT_IN_REQUIRED_HEIGHT_LOCKTIME, hr160, hs256, hh160, hh256, htks, htik_z, htmr_z, hprop,
      List.map_nil, List.isEmpty_nil, Bool.not_true, List.append_nil]
    by_cases hf : (inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty) = true <;>
    by_cases hv : (inp.psbtVersion ≥ 2) <;>
    simp [hf, hv, List.append_assoc]
  have hsub_all : List.Sublist (preKvs.map Prod.fst)
      ([[0x00], [0x01], [0x03], [0x04], [0x05], [0x07], [0x08], [0x0E], [0x0F], [0x10], [0x11], [0x12]] : List (List UInt8)) := by
    have s0 : List.Sublist (e0.map Prod.fst) [[0x00]] := by simp only [e0]; cases inp.nonWitnessUtxo <;> simp
    have s1 : List.Sublist (e1.map Prod.fst) [[0x01]] := by simp only [e1]; split <;> simp
    have s2 : List.Sublist (eSh.map Prod.fst) [[0x03]] := by
      simp only [eSh]; split; · cases inp.sighashType <;> simp
      · simp
    have s3 : List.Sublist (eRs.map Prod.fst) [[0x04]] := by
      simp only [eRs]; split; · split <;> simp
      · simp
    have s4 : List.Sublist (eWs.map Prod.fst) [[0x05]] := by
      simp only [eWs]; split; · split <;> simp
      · simp
    have s5 : List.Sublist (eFs.map Prod.fst) [[0x07]] := by simp only [eFs]; split <;> simp
    have s6 : List.Sublist (eFw.map Prod.fst) [[0x08]] := by simp only [eFw]; split <;> simp
    have s7 : List.Sublist (eV2Base.map Prod.fst) [[0x0E], [0x0F]] := by simp only [eV2Base]; split <;> simp
    have s8 : List.Sublist (eSeq.map Prod.fst) [[0x10]] := by
      simp only [eSeq]; split; · cases inp.sequence <;> simp
      · simp
    have s9 : List.Sublist (eTl.map Prod.fst) [[0x11]] := by
      simp only [eTl]; split; · cases inp.timeLocktime <;> simp
      · simp
    have s10 : List.Sublist (eHl.map Prod.fst) [[0x12]] := by
      simp only [eHl]; split; · cases inp.heightLocktime <;> simp
      · simp
    simp only [preKvs, List.map_append]
    exact (((((((((s0.append s1).append s2).append s3).append s4).append s5).append s6).append s7).append s8).append s9).append s10
  have hnodup : (inp.toKVList.map Prod.fst).Nodup := by
    rw [hkvs_eq, List.map_append]
    apply nodup_append_of_disj (List.Nodup.sublist hsub_all (by decide)) (kvSorted_map_nodup hunk_sorted)
    intro k hk hmem
    have hkin := hsub_all.subset hk
    rcases List.mem_map.mp hmem with ⟨kv, hkv, rfl⟩
    rcases (hunk kv hkv).1 with ⟨t, r, hcs, ht0, ht1, _, ht3, ht4, ht5, _, ht7, ht8, _, _, _, _,
      htE, htF, ht10, ht11, ht12, _, _, _, _, _, _, _, _, _, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
    rcases hkin with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at hcs
    · have : readCS [0x00] true = some (0, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht0 (Prod.mk.inj hp).1.symm
    · have : readCS [0x01] true = some (1, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht1 (Prod.mk.inj hp).1.symm
    · have : readCS [0x03] true = some (3, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht3 (Prod.mk.inj hp).1.symm
    · have : readCS [0x04] true = some (4, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht4 (Prod.mk.inj hp).1.symm
    · have : readCS [0x05] true = some (5, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht5 (Prod.mk.inj hp).1.symm
    · have : readCS [0x07] true = some (7, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht7 (Prod.mk.inj hp).1.symm
    · have : readCS [0x08] true = some (8, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht8 (Prod.mk.inj hp).1.symm
    · have : readCS [0x0E] true = some (0x0E, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact htE (Prod.mk.inj hp).1.symm
    · have : readCS [0x0F] true = some (0x0F, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact htF (Prod.mk.inj hp).1.symm
    · have : readCS [0x10] true = some (0x10, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht10 (Prod.mk.inj hp).1.symm
    · have : readCS [0x11] true = some (0x11, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht11 (Prod.mk.inj hp).1.symm
    · have : readCS [0x12] true = some (0x12, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht12 (Prod.mk.inj hp).1.symm
  have hbounds : ∀ kv ∈ inp.toKVList, kv.1.length > 0 ∧ kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE := by
    rw [hkvs_eq]
    intro kv hkv
    simp only [preKvs, List.mem_append] at hkv
    rcases hkv with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · simp only [e0] at h
      cases htx : inp.nonWitnessUtxo with
      | none => simp [htx] at h
      | some tx =>
        simp [htx] at h; subst h
        exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], (hnwu_ok tx htx).2.2.1⟩
    · simp only [e1] at h
      cases hnull : txOutIsNull inp.witnessUtxo with
      | true => simp [hnull] at h
      | false =>
        simp [hnull] at h; subst h
        exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], (hwu_ok hnull).2⟩
    · simp only [eSh] at h
      split at h
      · cases hsh : inp.sighashType with
        | none => simp [hsh] at h
        | some sh => simp [hsh] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · simp at h
    · simp only [eRs] at h
      split at h
      · split at h <;> simp at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hrs_le⟩
      · simp at h
    · simp only [eWs] at h
      split at h
      · split at h <;> simp at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hws_le⟩
      · simp at h
    · simp only [eFs] at h; split at h <;> simp at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hfs_le⟩
    · simp only [eFw] at h; split at h <;> simp at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hfw_ser⟩
    · simp only [eV2Base] at h; split at h <;> simp at h
      rcases h with rfl | rfl
      · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by rw [hptx_len]; simp [ConsensusSer.MAX_SIZE]⟩
      · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
    · simp only [eSeq] at h
      split at h
      · cases hsq : inp.sequence with
        | none => simp [hsq] at h
        | some sq => simp [hsq] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · simp at h
    · simp only [eTl] at h
      split at h
      · cases htl : inp.timeLocktime with
        | none => simp [htl] at h
        | some tl => simp [htl] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · simp at h
    · simp only [eHl] at h
      split at h
      · cases hhl : inp.heightLocktime with
        | none => simp [hhl] at h
        | some hl => simp [hhl] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · simp at h
    · exact (hunk kv h).2
  have hrmap := readKVMap_serializeKVList inp.toKVList rest hnodup hbounds
  simp only [List.append_assoc] at hrmap
  rw [hrmap]
  simp only [Option.bind_eq_bind, Option.bind_some]
  unfold parseInputEntries
  rw [hkvs_eq]
  simp only [preKvs, foldlM_append_opt]
  have hf_e0 : ∀ acc : InputParseAcc,
      e0.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with nonWitnessUtxo := match inp.nonWitnessUtxo with | some tx => some tx | none => acc.inp.nonWitnessUtxo } } := by
    intro acc
    simp only [e0]
    cases htx : inp.nonWitnessUtxo with
    | none => simp
    | some tx =>
      simp only [List.foldlM_cons, List.foldlM_nil]
      unfold parseInputEntry
      have h0 : readCS [0x00] true = some (0, []) := by decide
      have hrt := ConsensusSer.tx_roundtrip_withWitness tx [] (hnwu_ok tx htx).1
      rw [List.append_nil] at hrt
      have hser_eq : serializeTransaction tx false = serializeTransaction tx true := by
        unfold serializeTransaction
        simp [(hnwu_ok tx htx).2.1]
      have hpe : parseExact (fun s => unserializeTransaction s true) (serializeTransaction tx false) = some tx := by
        unfold parseExact; dsimp only; rw [hser_eq, hrt]
      simp [h0, PSBT_IN_NON_WITNESS_UTXO, hpe]
  have hf_e1 : ∀ acc : InputParseAcc,
      e1.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with witnessUtxo := if !txOutIsNull inp.witnessUtxo then inp.witnessUtxo else acc.inp.witnessUtxo } } := by
    intro acc
    simp only [e1]
    cases hnull : txOutIsNull inp.witnessUtxo with
    | true => simp
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      unfold parseInputEntry
      have h1 : readCS [0x01] true = some (1, []) := by decide
      have hrt := ConsensusSer.unserializeTxOut_roundtrip inp.witnessUtxo [] (hwu_ok hnull).1
      rw [List.append_nil] at hrt
      have hpe : parseExact unserializeTxOut (serializeTxOut inp.witnessUtxo) = some inp.witnessUtxo := by
        unfold parseExact; rw [hrt]
      simp [h1, PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, hpe]
  have hf_eSh : ∀ acc : InputParseAcc,
      eSh.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with sighashType :=
        if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
          match inp.sighashType with | some sh => some sh | none => acc.inp.sighashType
        else acc.inp.sighashType } } := by
    intro acc
    simp only [eSh]
    split
    · cases hsh : inp.sighashType with
      | none => simp
      | some sh =>
        simp only [List.foldlM_cons, List.foldlM_nil]
        unfold parseInputEntry
        have h3 : readCS [0x03] true = some (3, []) := by decide
        have hpe : parseInt32Exact (le32bytes (Int32.ofInt sh).toUInt32) = some sh := by
          unfold parseInt32Exact parseUInt32Exact parseExact
          have h32 := ConsensusSer.readUInt32LE_le32bytes (Int32.ofInt sh).toUInt32 []
          rw [List.append_nil] at h32
          rcases hsh_ok sh hsh with ⟨hlo, hhi⟩
          simp [h32, int32_roundtrip sh hlo hhi]
        simp [h3, PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
          PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
          PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, hpe]
    · simp
  have hf_eRs : ∀ acc : InputParseAcc,
      eRs.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with redeemScript :=
        if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
          if !inp.redeemScript.isEmpty then inp.redeemScript else acc.inp.redeemScript
        else acc.inp.redeemScript } } := by
    intro acc; simp only [eRs]
    split
    · by_cases h : (!inp.redeemScript.isEmpty) = true
      · simp only [h, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
        unfold parseInputEntry
        have h4 : readCS [0x04] true = some (4, []) := by decide
        simp [h4, PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
          PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
          PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT]
      · simp [h]
    · simp
  have hf_eWs : ∀ acc : InputParseAcc,
      eWs.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with witnessScript :=
        if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
          if !inp.witnessScript.isEmpty then inp.witnessScript else acc.inp.witnessScript
        else acc.inp.witnessScript } } := by
    intro acc; simp only [eWs]
    split
    · by_cases h : (!inp.witnessScript.isEmpty) = true
      · simp only [h, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
        unfold parseInputEntry
        have h5 : readCS [0x05] true = some (5, []) := by decide
        simp [h5, PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
          PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
          PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT, PSBT_IN_WITNESSSCRIPT]
      · simp [h]
    · simp
  have hf_eFs : ∀ acc : InputParseAcc,
      eFs.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with finalScriptSig :=
        if !inp.finalScriptSig.isEmpty then inp.finalScriptSig else acc.inp.finalScriptSig } } := by
    intro acc; simp only [eFs]
    by_cases h : (!inp.finalScriptSig.isEmpty) = true
    · simp only [h, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      unfold parseInputEntry
      have h7 : readCS [0x07] true = some (7, []) := by decide
      simp [h7, PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
        PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
        PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
        PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG]
    · simp [h]
  have hf_eFw : ∀ acc : InputParseAcc,
      eFw.foldlM parseInputEntry acc =
      some { acc with inp := { acc.inp with finalScriptWitness :=
        if !inp.finalScriptWitness.isEmpty then inp.finalScriptWitness else acc.inp.finalScriptWitness } } := by
    intro acc; simp only [eFw]
    by_cases h : (!inp.finalScriptWitness.isEmpty) = true
    · simp only [h, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      unfold parseInputEntry
      have h8 : readCS [0x08] true = some (8, []) := by decide
      have hrt := ConsensusSer.unserializeWitness_roundtrip inp.finalScriptWitness [] hfw_le hfw_elems
      rw [List.append_nil] at hrt
      have hpe : parseExact unserializeWitness (serializeWitness inp.finalScriptWitness) = some inp.finalScriptWitness := by
        unfold parseExact; rw [hrt]
      simp [h8, PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
        PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
        PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
        PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG, PSBT_IN_SCRIPTWITNESS, hpe]
    · simp [h]
  have hpe_u32 : ∀ u : UInt32, parseUInt32Exact (le32bytes u) = some u := fun u => by
    unfold parseUInt32Exact parseExact
    have h := ConsensusSer.readUInt32LE_le32bytes u []
    rw [List.append_nil] at h; rw [h]
  rw [hf_e0, Option.bind_some, hf_e1, Option.bind_some, hf_eSh, Option.bind_some,
      hf_eRs, Option.bind_some, hf_eWs, Option.bind_some, hf_eFs, Option.bind_some,
      hf_eFw, Option.bind_some]
  have hwu_eq : (if !txOutIsNull inp.witnessUtxo then inp.witnessUtxo else txOutNull) = inp.witnessUtxo := by
    cases hn : txOutIsNull inp.witnessUtxo with
    | true => simp [hwu_null hn]
    | false => simp
  have hsh_eq : (if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      match inp.sighashType with | some sh => some sh | none => none else none) = inp.sighashType := by
    by_cases hf : (inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty) = true
    · simp only [hf, ↓reduceIte]; cases inp.sighashType <;> rfl
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hne : (!inp.finalScriptSig.isEmpty || !inp.finalScriptWitness.isEmpty) = true := by
        cases h1 : inp.finalScriptSig.isEmpty <;> cases h2 : inp.finalScriptWitness.isEmpty <;> simp_all
      exact (hfinal_clean hne).1.symm
  have hrs_eq : (if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      if !inp.redeemScript.isEmpty then inp.redeemScript else [] else []) = inp.redeemScript := by
    by_cases hf : (inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty) = true
    · simp only [hf, ↓reduceIte]; cases inp.redeemScript <;> simp
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hne : (!inp.finalScriptSig.isEmpty || !inp.finalScriptWitness.isEmpty) = true := by
        cases h1 : inp.finalScriptSig.isEmpty <;> cases h2 : inp.finalScriptWitness.isEmpty <;> simp_all
      exact (hfinal_clean hne).2.1.symm
  have hws_eq : (if inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty then
      if !inp.witnessScript.isEmpty then inp.witnessScript else [] else []) = inp.witnessScript := by
    by_cases hf : (inp.finalScriptSig.isEmpty && inp.finalScriptWitness.isEmpty) = true
    · simp only [hf, ↓reduceIte]; cases inp.witnessScript <;> simp
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hne : (!inp.finalScriptSig.isEmpty || !inp.finalScriptWitness.isEmpty) = true := by
        cases h1 : inp.finalScriptSig.isEmpty <;> cases h2 : inp.finalScriptWitness.isEmpty <;> simp_all
      exact (hfinal_clean hne).2.2.symm
  have hfs_eq : (if !inp.finalScriptSig.isEmpty then inp.finalScriptSig else []) = inp.finalScriptSig := by
    cases inp.finalScriptSig <;> simp
  have hfw_eq : (if !inp.finalScriptWitness.isEmpty then inp.finalScriptWitness else []) = inp.finalScriptWitness := by
    cases inp.finalScriptWitness <;> simp
  have hnwu_eq : (match inp.nonWitnessUtxo with | some tx => some tx | none => none) = inp.nonWitnessUtxo := by
    cases inp.nonWitnessUtxo <;> rfl
  rcases hver with hv0 | hv2
  · have hlt2 : inp.psbtVersion < 2 := by rw [hv0]; decide
    have hnotge : ¬ (inp.psbtVersion ≥ 2) := by rw [hv0]; decide
    rcases hv0_fields hv0 with ⟨_, htl_n, hhl_n⟩
    simp only [init, eV2Base, eSeq, eTl, eHl, hlt2, hnotge, ↓reduceIte,
      List.foldlM_nil, pure, Option.bind_some, hwu_eq, hsh_eq, hrs_eq, hws_eq, hfs_eq, hfw_eq, hnwu_eq]
    rw [foldlM_unknown_input _ _ (fun x hx => (hunk x hx).1)]
    simp only [hv0, kvMerge_nil_left hunk_sorted]
    cases inp
    simp_all
  · have hnotlt : ¬ (inp.psbtVersion < 2) := by rw [hv2]; decide
    have hge2 : inp.psbtVersion ≥ 2 := by rw [hv2]; decide
    simp only [init, hnotlt, ↓reduceIte, hwu_eq, hsh_eq, hrs_eq, hws_eq, hfs_eq, hfw_eq, hnwu_eq]
    have hstep_v2base : ∀ acc : InputParseAcc, acc.inp.psbtVersion = 2 →
        eV2Base.foldlM parseInputEntry acc =
        some { acc with
          inp := { acc.inp with prevTxid := inp.prevTxid, prevOut := inp.prevOut }
          foundPrevTxid := true
          foundPrevOut := true } := by
      intro acc haccv
      simp only [eV2Base, hge2, ↓reduceIte, List.foldlM_cons, List.foldlM_nil]
      unfold parseInputEntry
      have hE : readCS [0x0E] true = some (0x0E, []) := by decide
      have hF : readCS [0x0F] true = some (0x0F, []) := by decide
      have h32 : parseHash32Exact inp.prevTxid = some inp.prevTxid := by
        unfold parseHash32Exact; simp [hptx_len]
      have hnotlt2 : ¬ ((2 : UInt32) < 2) := by decide
      simp [hE, hF, haccv, hnotlt2, h32, hpe_u32,
        PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
        PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
        PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
        PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG, PSBT_IN_SCRIPTWITNESS,
        PSBT_IN_RIPEMD160, PSBT_IN_SHA256, PSBT_IN_HASH160, PSBT_IN_HASH256,
        PSBT_IN_PREVIOUS_TXID, PSBT_IN_OUTPUT_INDEX]
    have hstep_seq : ∀ acc : InputParseAcc, acc.inp.psbtVersion = 2 →
        eSeq.foldlM parseInputEntry acc =
        some { acc with inp := { acc.inp with sequence := match inp.sequence with | some sq => some sq | none => acc.inp.sequence } } := by
      intro acc haccv
      simp only [eSeq, hge2, ↓reduceIte]
      cases hsq : inp.sequence with
      | none => simp
      | some sq =>
        simp only [List.foldlM_cons, List.foldlM_nil]
        unfold parseInputEntry
        have h10 : readCS [0x10] true = some (0x10, []) := by decide
        have hnotlt2 : ¬ ((2 : UInt32) < 2) := by decide
        simp [h10, haccv, hnotlt2, hpe_u32,
          PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
          PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
          PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
          PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG, PSBT_IN_SCRIPTWITNESS,
          PSBT_IN_RIPEMD160, PSBT_IN_SHA256, PSBT_IN_HASH160, PSBT_IN_HASH256,
          PSBT_IN_PREVIOUS_TXID, PSBT_IN_OUTPUT_INDEX, PSBT_IN_SEQUENCE]
    have hstep_tl : ∀ acc : InputParseAcc, acc.inp.psbtVersion = 2 →
        eTl.foldlM parseInputEntry acc =
        some { acc with inp := { acc.inp with timeLocktime := match inp.timeLocktime with | some tl => some tl | none => acc.inp.timeLocktime } } := by
      intro acc haccv
      simp only [eTl, hge2, ↓reduceIte]
      cases htl : inp.timeLocktime with
      | none => simp
      | some tl =>
        simp only [List.foldlM_cons, List.foldlM_nil]
        unfold parseInputEntry
        have h11 : readCS [0x11] true = some (0x11, []) := by decide
        have hnotlt2 : ¬ ((2 : UInt32) < 2) := by decide
        have hge_thr := htl_ok tl htl
        have hnotlt_thr : ¬ (tl < LOCKTIME_THRESHOLD) := by
          intro hlt
          have h1 := UInt32.lt_iff_toNat_lt.mp hlt
          have h2 := UInt32.le_iff_toNat_le.mp hge_thr
          omega
        simp [h11, haccv, hnotlt2, hpe_u32, hnotlt_thr,
          PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
          PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
          PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
          PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG, PSBT_IN_SCRIPTWITNESS,
          PSBT_IN_RIPEMD160, PSBT_IN_SHA256, PSBT_IN_HASH160, PSBT_IN_HASH256,
          PSBT_IN_PREVIOUS_TXID, PSBT_IN_OUTPUT_INDEX, PSBT_IN_SEQUENCE,
          PSBT_IN_REQUIRED_TIME_LOCKTIME]
    have hstep_hl : ∀ acc : InputParseAcc, acc.inp.psbtVersion = 2 →
        eHl.foldlM parseInputEntry acc =
        some { acc with inp := { acc.inp with heightLocktime := match inp.heightLocktime with | some hl => some hl | none => acc.inp.heightLocktime } } := by
      intro acc haccv
      simp only [eHl, hge2, ↓reduceIte]
      cases hhl : inp.heightLocktime with
      | none => simp
      | some hl =>
        simp only [List.foldlM_cons, List.foldlM_nil]
        unfold parseInputEntry
        have h12 : readCS [0x12] true = some (0x12, []) := by decide
        have hnotlt2 : ¬ ((2 : UInt32) < 2) := by decide
        rcases hhl_ok hl hhl with ⟨hpos, hlt_thr⟩
        have hnotge_thr : ¬ (hl ≥ LOCKTIME_THRESHOLD) := by
          intro hge
          have h1 := UInt32.lt_iff_toNat_lt.mp hlt_thr
          have h2 := UInt32.le_iff_toNat_le.mp hge
          omega
        have hne0 : (hl == 0) = false := by
          apply beq_false_of_ne
          intro heq; subst heq; exact absurd hpos (by decide)
        simp [h12, haccv, hnotlt2, hpe_u32, hnotge_thr, hne0,
          PSBT_IN_NON_WITNESS_UTXO, PSBT_IN_WITNESS_UTXO, PSBT_IN_PARTIAL_SIG,
          PSBT_IN_BIP32_DERIVATION, PSBT_IN_TAP_SCRIPT_SIG, PSBT_IN_TAP_LEAF_SCRIPT,
          PSBT_IN_TAP_BIP32_DERIVATION, PSBT_IN_SIGHASH, PSBT_IN_REDEEMSCRIPT,
          PSBT_IN_WITNESSSCRIPT, PSBT_IN_SCRIPTSIG, PSBT_IN_SCRIPTWITNESS,
          PSBT_IN_RIPEMD160, PSBT_IN_SHA256, PSBT_IN_HASH160, PSBT_IN_HASH256,
          PSBT_IN_PREVIOUS_TXID, PSBT_IN_OUTPUT_INDEX, PSBT_IN_SEQUENCE,
          PSBT_IN_REQUIRED_TIME_LOCKTIME, PSBT_IN_REQUIRED_HEIGHT_LOCKTIME]
    rw [hstep_v2base _ hv2, Option.bind_some, hstep_seq _ hv2, Option.bind_some,
        hstep_tl _ hv2, Option.bind_some, hstep_hl _ hv2, Option.bind_some]
    rw [foldlM_unknown_input _ _ (fun x hx => (hunk x hx).1)]
    have hsq_eq : (match inp.sequence with | some sq => some sq | none => none) = inp.sequence := by
      cases inp.sequence <;> rfl
    have htl_eq : (match inp.timeLocktime with | some tl => some tl | none => none) = inp.timeLocktime := by
      cases inp.timeLocktime <;> rfl
    have hhl_eq : (match inp.heightLocktime with | some hl => some hl | none => none) = inp.heightLocktime := by
      cases inp.heightLocktime <;> rfl
    simp only [hsq_eq, htl_eq, hhl_eq, kvMerge_nil_left hunk_sorted]
    cases inp
    simp_all

private theorem readV0Inputs_roundtrip (inps : List PSBTInput) (rest : List UInt8)
    (hwf : ∀ inp ∈ inps, inp.psbtVersion = 0 ∧ inp.CodecWellFormed) :
    readV0Inputs 0 (inps.map fun inp =>
      { prevout := { hash := inp.prevTxid, n := inp.prevOut }
        scriptSig := []
        nSequence := inp.sequence.getD SEQUENCE_FINAL
        witness := [] })
      (serializeList PSBTInput.serialize inps ++ rest) = some (inps, rest) := by
  induction inps with
  | nil => simp [serializeList, readV0Inputs]
  | cons inp tail ih =>
    rcases hwf inp (List.mem_cons_self ..) with ⟨hv0, hwf_i⟩
    have hseq_some : inp.sequence.isSome = true := (hwf_i.2.2.1 hv0).1
    have hseq_eq : some (inp.sequence.getD SEQUENCE_FINAL) = inp.sequence := by
      cases hs : inp.sequence with
      | none => simp [hs] at hseq_some
      | some s => rfl
    have hrt := psbtInput_roundtrip inp (serializeList PSBTInput.serialize tail ++ rest) hwf_i
    dsimp only at hrt
    simp only [hv0, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hrt
    simp only [List.map_cons, serializeList, List.append_assoc, readV0Inputs, hseq_eq]
    rw [hrt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hnwu : checkInputNonWitnessUtxo inp = true := by
      unfold checkInputNonWitnessUtxo
      cases htx : inp.nonWitnessUtxo with
      | none => rfl
      | some tx =>
        have hc := hwf_i.2.2.2.2.2.1 tx htx
        simp [hc.2.2.2.1, hc.2.2.2.2]
    simp only [hnwu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))]
    simp

private theorem readV2Inputs_roundtrip (inps : List PSBTInput) (rest : List UInt8)
    (hwf : ∀ inp ∈ inps, inp.psbtVersion = 2 ∧ inp.CodecWellFormed) :
    readV2Inputs 2 inps.length (serializeList PSBTInput.serialize inps ++ rest) = some (inps, rest) := by
  induction inps with
  | nil => simp [serializeList, readV2Inputs]
  | cons inp tail ih =>
    rcases hwf inp (List.mem_cons_self ..) with ⟨hv2, hwf_i⟩
    have hrt := psbtInput_roundtrip inp (serializeList PSBTInput.serialize tail ++ rest) hwf_i
    dsimp only at hrt
    simp only [hv2, show ¬ ((2 : UInt32) < 2) by decide, ↓reduceIte] at hrt
    simp only [List.length_cons, serializeList, List.append_assoc, readV2Inputs]
    rw [hrt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    have hnwu : checkInputNonWitnessUtxo inp = true := by
      unfold checkInputNonWitnessUtxo
      cases htx : inp.nonWitnessUtxo with
      | none => rfl
      | some tx =>
        have hc := hwf_i.2.2.2.2.2.1 tx htx
        simp [hc.2.2.2.1, hc.2.2.2.2]
    simp only [hnwu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))]
    simp

private theorem readV0Outputs_roundtrip (outs : List PSBTOutput) (rest : List UInt8)
    (hwf : ∀ out ∈ outs, out.psbtVersion = 0 ∧ out.CodecWellFormed) :
    readV0Outputs 0 (outs.map fun out => { nValue := out.amount, scriptPubKey := out.script })
      (serializeList PSBTOutput.serialize outs ++ rest) = some (outs, rest) := by
  induction outs with
  | nil => simp [serializeList, readV0Outputs]
  | cons out tail ih =>
    rcases hwf out (List.mem_cons_self ..) with ⟨hv0, hwf_o⟩
    have hrt := psbtOutput_roundtrip out (serializeList PSBTOutput.serialize tail ++ rest) hwf_o
    dsimp only at hrt
    simp only [hv0, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hrt
    simp only [List.map_cons, serializeList, List.append_assoc, readV0Outputs]
    rw [hrt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))]
    simp

private theorem readV2Outputs_roundtrip (outs : List PSBTOutput) (rest : List UInt8)
    (hwf : ∀ out ∈ outs, out.psbtVersion = 2 ∧ out.CodecWellFormed) :
    readV2Outputs 2 outs.length (serializeList PSBTOutput.serialize outs ++ rest) = some (outs, rest) := by
  induction outs with
  | nil => simp [serializeList, readV2Outputs]
  | cons out tail ih =>
    rcases hwf out (List.mem_cons_self ..) with ⟨hv2, hwf_o⟩
    have hrt := psbtOutput_roundtrip out (serializeList PSBTOutput.serialize tail ++ rest) hwf_o
    dsimp only at hrt
    simp only [hv2, show ¬ ((2 : UInt32) < 2) by decide, ↓reduceIte] at hrt
    simp only [List.length_cons, serializeList, List.append_assoc, readV2Outputs]
    rw [hrt]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ih (fun x hx => hwf x (List.mem_cons_of_mem _ hx))]
    simp

theorem psbt_unserialize_roundtrip (psbt : PartiallySignedTransaction) (rest : List UInt8)
    (hwf : psbt.CodecWellFormed) :
    PartiallySignedTransaction.unserialize (psbt.serialize ++ rest) = some (psbt, rest) := by
  rcases hwf with ⟨hver, hv0_req, hins_le, houts_le, hins_wf, houts_wf, hprop, hunk_sorted, hunk⟩
  unfold PartiallySignedTransaction.unserialize PartiallySignedTransaction.serialize
  have h5 : PSBT_MAGIC_BYTES.length = 5 := rfl
  simp only [List.append_assoc]
  rw [← h5, ConsensusSer.readBytes_append]
  simp only [Option.bind_eq_bind, Option.bind_some, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hpe_u32 : ∀ u : UInt32, parseUInt32Exact (le32bytes u) = some u := fun u => by
    unfold parseUInt32Exact parseExact
    have h := ConsensusSer.readUInt32LE_le32bytes u []
    rw [List.append_nil] at h; rw [h]
  rcases hver with hv0 | hv2
  · rcases hv0_req hv0 with ⟨hins_pos, hfl_some, htm_none, hutx_ser_le⟩
    have hgv : psbt.getVersion = 0 := hv0
    have hutx_eq : psbt.getUnsignedTx = some {
        version := psbt.txVersion
        vin := psbt.inputs.map fun inp =>
          { prevout := { hash := inp.prevTxid, n := inp.prevOut }
            scriptSig := []
            nSequence := inp.sequence.getD SEQUENCE_FINAL
            witness := [] }
        vout := psbt.outputs.map fun out => { nValue := out.amount, scriptPubKey := out.script }
        lockTime := psbt.fallbackLocktime.getD 0 } := by
      unfold PartiallySignedTransaction.getUnsignedTx
      rw [computeTimeLock_v0 psbt (by rw [hgv]; decide)]
      rfl
    let utx : Transaction := {
      version := psbt.txVersion
      vin := psbt.inputs.map fun inp =>
        { prevout := { hash := inp.prevTxid, n := inp.prevOut }
          scriptSig := []
          nSequence := inp.sequence.getD SEQUENCE_FINAL
          witness := [] }
      vout := psbt.outputs.map fun out => { nValue := out.amount, scriptPubKey := out.script }
      lockTime := psbt.fallbackLocktime.getD 0 }
    have hgkvs : psbt.globalToKVList = [([0x00], serializeTransaction utx false)] ++ psbt.unknown := by
      unfold PartiallySignedTransaction.globalToKVList
      simp only [hgv, hutx_eq, hprop, typeKey, encode, Bytes.compactSize, PSBT_GLOBAL_UNSIGNED_TX,
        show (0 : UInt32) < 2 by decide, show ¬ ((0 : UInt32) ≥ 2) by decide,
        show ¬ ((0 : UInt32) > 0) by decide, ↓reduceIte, List.append_nil]
      rfl
    have hnodup : (psbt.globalToKVList.map Prod.fst).Nodup := by
      rw [hgkvs, List.map_append]
      apply nodup_append_of_disj (by simp) (kvSorted_map_nodup hunk_sorted)
      intro k hk hmem
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases List.mem_map.mp hmem with ⟨kv, hkv, rfl⟩
      rcases (hunk kv hkv).1 with ⟨t, r, hcs, ht0, _, _, _, _, _, _, _, _⟩
      rw [hk] at hcs
      have : readCS [0x00] true = some (0, []) := by decide
      rw [this] at hcs; injection hcs with hp; exact ht0 (Prod.mk.inj hp).1.symm
    have hbounds : ∀ kv ∈ psbt.globalToKVList, kv.1.length > 0 ∧ kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE := by
      rw [hgkvs]
      intro kv hkv
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hkv
      rcases hkv with rfl | hmem
      · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hutx_ser_le utx hutx_eq⟩
      · exact (hunk kv hmem).2
    have hrmap := readKVMap_serializeKVList psbt.globalToKVList
      (serializeList PSBTInput.serialize psbt.inputs ++ (serializeList PSBTOutput.serialize psbt.outputs ++ rest))
      hnodup hbounds
    simp only [List.append_assoc] at hrmap
    rw [hrmap]
    simp only [Option.bind_some]
    have hutx_wf : utx.WellFormed := by
      refine ⟨by simp [utx, hins_pos], by simp [utx, hins_le], by simp [utx, houts_le], ?_, ?_⟩
      · intro txin hmem
        simp only [utx, List.mem_map] at hmem
        rcases hmem with ⟨inp, hinp, rfl⟩
        exact ⟨(hins_wf inp hinp).2.2.1, by simp [ConsensusSer.MAX_SIZE], by simp [ConsensusSer.MAX_SIZE], fun _ h => by cases h⟩
      · intro txout hmem
        simp only [utx, List.mem_map] at hmem
        rcases hmem with ⟨out, hout, rfl⟩
        have ho := (houts_wf out hout).2
        exact ⟨ho.2.1, ho.2.2.1, ho.2.2.2.1⟩
    have hutx_nowit : utx.hasWitness = false := by
      unfold Transaction.hasWitness
      simp only [utx, List.any_map, List.any_eq_false]
      intro inp _; simp
    have hutx_rt : parseExact (fun s => unserializeTransaction s false) (serializeTransaction utx false) = some utx := by
      unfold parseExact
      dsimp only
      have h := ConsensusSer.tx_roundtrip_noWitness utx [] hutx_wf hutx_nowit
      rw [List.append_nil] at h
      rw [h]
    have hutx_empty : utx.vin.any (fun inp => !inp.scriptSig.isEmpty || !inp.witness.isEmpty) = false := by
      simp only [utx, List.any_map, List.any_eq_false]
      intro inp _; simp
    rw [hgkvs, foldlM_append_opt]
    have hstep0 : ([([0x00], serializeTransaction utx false)]).foldlM parseGlobalEntry {} =
        some { tx := some utx, txVersion := utx.version, fallbackLocktime := some utx.lockTime,
               inputCount := utx.vin.length.toUInt64, outputCount := utx.vout.length.toUInt64 } := by
      simp only [List.foldlM_cons, List.foldlM_nil]
      unfold parseGlobalEntry
      have h0 : readCS [0x00] true = some (0, []) := by decide
      simp [h0, PSBT_GLOBAL_UNSIGNED_TX, hutx_rt, hutx_empty]
    rw [hstep0, Option.bind_some]
    rw [foldlM_unknown_global _ _ (fun x hx => (hunk x hx).1)]
    simp only [Option.bind_some, kvMerge_nil_left hunk_sorted, Option.getD_none, beq_self_eq_true,
      ↓reduceIte, Bool.or_self, Option.isSome_none, Bool.false_eq_true]
    have hrin := readV0Inputs_roundtrip psbt.inputs (serializeList PSBTOutput.serialize psbt.outputs ++ rest)
      (fun x hx => by have := hins_wf x hx; rw [hv0] at this; exact this)
    have hrout := readV0Outputs_roundtrip psbt.outputs rest
      (fun x hx => by have := houts_wf x hx; rw [hv0] at this; exact this)
    simp only [utx] at hrin hrout ⊢
    rw [hrin, Option.bind_some, hrout, Option.bind_some]
    have hfl_eq : some (psbt.fallbackLocktime.getD 0) = psbt.fallbackLocktime := by
      cases hfl : psbt.fallbackLocktime with
      | none => simp [hfl] at hfl_some
      | some fl => rfl
    cases psbt
    simp only [Option.some.injEq, Prod.mk.injEq, PartiallySignedTransaction.mk.injEq]
    simp_all
  · have hgv : psbt.getVersion = 2 := hv2
    let g0 : List KVEntry := [([0x02], le32bytes psbt.txVersion)]
    let g1 : List KVEntry := match psbt.fallbackLocktime with | some fl => [([0x03], le32bytes fl)] | none => []
    let g2 : List KVEntry := [([0x04], encode psbt.inputs.length), ([0x05], encode psbt.outputs.length)]
    let g3 : List KVEntry := match psbt.txModifiable with | some tm => [([0x06], [tm])] | none => []
    let g4 : List KVEntry := [([0xFB], le32bytes psbt.version)]
    let preG : List KVEntry := g0 ++ g1 ++ g2 ++ g3 ++ g4
    have hgkvs : psbt.globalToKVList = preG ++ psbt.unknown := by
      unfold PartiallySignedTransaction.globalToKVList
      simp only [preG, g0, g1, g2, g3, g4, hgv, hprop, typeKey, encode, Bytes.compactSize,
        PSBT_GLOBAL_TX_VERSION, PSBT_GLOBAL_FALLBACK_LOCKTIME, PSBT_GLOBAL_INPUT_COUNT,
        PSBT_GLOBAL_OUTPUT_COUNT, PSBT_GLOBAL_TX_MODIFIABLE, PSBT_GLOBAL_VERSION,
        show ¬ ((2 : UInt32) < 2) by decide, show (2 : UInt32) ≥ 2 by decide,
        show (2 : UInt32) > 0 by decide, ↓reduceIte, List.nil_append, List.append_nil,
        List.append_assoc]
      rfl
    have hsubG : List.Sublist (preG.map Prod.fst) ([[0x02], [0x03], [0x04], [0x05], [0x06], [0xFB]] : List (List UInt8)) := by
      have s0 : List.Sublist (g0.map Prod.fst) [[0x02]] := by simp [g0]
      have s1 : List.Sublist (g1.map Prod.fst) [[0x03]] := by simp only [g1]; cases psbt.fallbackLocktime <;> simp
      have s2 : List.Sublist (g2.map Prod.fst) [[0x04], [0x05]] := by simp [g2]
      have s3 : List.Sublist (g3.map Prod.fst) [[0x06]] := by simp only [g3]; cases psbt.txModifiable <;> simp
      have s4 : List.Sublist (g4.map Prod.fst) [[0xFB]] := by simp [g4]
      simp only [preG, List.map_append]
      exact (((s0.append s1).append s2).append s3).append s4
    have hnodup : (psbt.globalToKVList.map Prod.fst).Nodup := by
      rw [hgkvs, List.map_append]
      apply nodup_append_of_disj (List.Nodup.sublist hsubG (by decide)) (kvSorted_map_nodup hunk_sorted)
      intro k hk hmem
      have hkin := hsubG.subset hk
      rcases List.mem_map.mp hmem with ⟨kv, hkv, rfl⟩
      rcases (hunk kv hkv).1 with ⟨t, r, hcs, _, _, ht2, ht3, ht4, ht5, ht6, htFB, _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkin
      rcases hkin with h | h | h | h | h | h <;> rw [h] at hcs
      · have : readCS [0x02] true = some (2, []) := by decide
        rw [this] at hcs; injection hcs with hp; exact ht2 (Prod.mk.inj hp).1.symm
      · have : readCS [0x03] true = some (3, []) := by decide
        rw [this] at hcs; injection hcs with hp; exact ht3 (Prod.mk.inj hp).1.symm
      · have : readCS [0x04] true = some (4, []) := by decide
        rw [this] at hcs; injection hcs with hp; exact ht4 (Prod.mk.inj hp).1.symm
      · have : readCS [0x05] true = some (5, []) := by decide
        rw [this] at hcs; injection hcs with hp; exact ht5 (Prod.mk.inj hp).1.symm
      · have : readCS [0x06] true = some (6, []) := by decide
        rw [this] at hcs; injection hcs with hp; exact ht6 (Prod.mk.inj hp).1.symm
      · have : readCS [0xFB] true = some (0xFB, []) := by decide
        rw [this] at hcs; injection hcs with hp; exact htFB (Prod.mk.inj hp).1.symm
    have hcs_in_le : (encode psbt.inputs.length).length ≤ ConsensusSer.MAX_SIZE := by
      have h5 := Common.CompactSize.encode_length_le_5 psbt.inputs.length (by
        unfold ConsensusSer.MAX_INPUTS_PER_BLOCK ConsensusSer.MAX_BLOCK_WEIGHT ConsensusSer.MIN_WEIGHT_PER_TXIN ConsensusSer.WITNESS_SCALE_FACTOR at hins_le
        omega)
      unfold ConsensusSer.MAX_SIZE; omega
    have hcs_out_le : (encode psbt.outputs.length).length ≤ ConsensusSer.MAX_SIZE := by
      have h5 := Common.CompactSize.encode_length_le_5 psbt.outputs.length (by
        unfold ConsensusSer.MAX_OUTPUTS_PER_BLOCK ConsensusSer.MAX_BLOCK_WEIGHT ConsensusSer.MIN_WEIGHT_PER_TXOUT ConsensusSer.WITNESS_SCALE_FACTOR at houts_le
        omega)
      unfold ConsensusSer.MAX_SIZE; omega
    have hbounds : ∀ kv ∈ psbt.globalToKVList, kv.1.length > 0 ∧ kv.1.length ≤ ConsensusSer.MAX_SIZE ∧ kv.2.length ≤ ConsensusSer.MAX_SIZE := by
      rw [hgkvs]
      intro kv hkv
      simp only [preG, List.mem_append] at hkv
      rcases hkv with ((((h | h) | h) | h) | h) | h
      · simp [g0] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · simp only [g1] at h
        cases hfl : psbt.fallbackLocktime with
        | none => simp [hfl] at h
        | some fl => simp [hfl] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · simp [g2] at h; rcases h with rfl | rfl
        · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hcs_in_le⟩
        · exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], hcs_out_le⟩
      · simp only [g3] at h
        cases htm : psbt.txModifiable with
        | none => simp [htm] at h
        | some tm => simp [htm] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [ConsensusSer.MAX_SIZE]⟩
      · simp [g4] at h; subst h; exact ⟨by simp, by simp [ConsensusSer.MAX_SIZE], by simp [le32bytes, ConsensusSer.MAX_SIZE]⟩
      · exact (hunk kv h).2
    have hrmap := readKVMap_serializeKVList psbt.globalToKVList
      (serializeList PSBTInput.serialize psbt.inputs ++ (serializeList PSBTOutput.serialize psbt.outputs ++ rest))
      hnodup hbounds
    simp only [List.append_assoc] at hrmap
    rw [hrmap]
    simp only [Option.bind_some]
    rw [hgkvs]
    simp only [preG, foldlM_append_opt]
    have hstep_g0 : g0.foldlM parseGlobalEntry {} =
        some { txVersion := psbt.txVersion, foundTxVersion := true } := by
      simp only [g0, List.foldlM_cons, List.foldlM_nil]
      unfold parseGlobalEntry
      have h2 : readCS [0x02] true = some (2, []) := by decide
      simp [h2, hpe_u32, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB, PSBT_GLOBAL_TX_VERSION]
    have hstep_g1 : ∀ acc : GlobalParseAcc,
        g1.foldlM parseGlobalEntry acc =
        some { acc with
          fallbackLocktime := match psbt.fallbackLocktime with | some fl => some fl | none => acc.fallbackLocktime
          foundFallbackLocktime := if psbt.fallbackLocktime.isSome then true else acc.foundFallbackLocktime } := by
      intro acc; simp only [g1]
      cases psbt.fallbackLocktime with
      | none => simp
      | some fl =>
        simp only [List.foldlM_cons, List.foldlM_nil]
        unfold parseGlobalEntry
        have h3 : readCS [0x03] true = some (3, []) := by decide
        simp [h3, hpe_u32, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB, PSBT_GLOBAL_TX_VERSION,
          PSBT_GLOBAL_FALLBACK_LOCKTIME]
    have hpe_in : parseCompactSizeExact (encode psbt.inputs.length) = some (UInt64.ofNat psbt.inputs.length) := by
      unfold parseCompactSizeExact parseExact readCS
      have h := readCompactSize_encode psbt.inputs.length [] (by
        unfold ConsensusSer.MAX_INPUTS_PER_BLOCK ConsensusSer.MAX_BLOCK_WEIGHT ConsensusSer.MIN_WEIGHT_PER_TXIN ConsensusSer.WITNESS_SCALE_FACTOR at hins_le
        omega)
      rw [List.append_nil] at h; simp [h]
    have hpe_out : parseCompactSizeExact (encode psbt.outputs.length) = some (UInt64.ofNat psbt.outputs.length) := by
      unfold parseCompactSizeExact parseExact readCS
      have h := readCompactSize_encode psbt.outputs.length [] (by
        unfold ConsensusSer.MAX_OUTPUTS_PER_BLOCK ConsensusSer.MAX_BLOCK_WEIGHT ConsensusSer.MIN_WEIGHT_PER_TXOUT ConsensusSer.WITNESS_SCALE_FACTOR at houts_le
        omega)
      rw [List.append_nil] at h; simp [h]
    have hstep_g2 : ∀ acc : GlobalParseAcc,
        g2.foldlM parseGlobalEntry acc =
        some { acc with
          inputCount := UInt64.ofNat psbt.inputs.length
          outputCount := UInt64.ofNat psbt.outputs.length
          foundInputCount := true
          foundOutputCount := true } := by
      intro acc
      simp only [g2, List.foldlM_cons, List.foldlM_nil]
      unfold parseGlobalEntry
      have h4 : readCS [0x04] true = some (4, []) := by decide
      have h5 : readCS [0x05] true = some (5, []) := by decide
      simp [h4, h5, hpe_in, hpe_out, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB,
        PSBT_GLOBAL_TX_VERSION, PSBT_GLOBAL_FALLBACK_LOCKTIME, PSBT_GLOBAL_INPUT_COUNT,
        PSBT_GLOBAL_OUTPUT_COUNT]
    have hstep_g3 : ∀ acc : GlobalParseAcc,
        g3.foldlM parseGlobalEntry acc =
        some { acc with txModifiable := match psbt.txModifiable with | some tm => some tm | none => acc.txModifiable } := by
      intro acc; simp only [g3]
      cases psbt.txModifiable with
      | none => simp
      | some tm =>
        simp only [List.foldlM_cons, List.foldlM_nil]
        unfold parseGlobalEntry parseUInt8Exact
        have h6 : readCS [0x06] true = some (6, []) := by decide
        simp [h6, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB, PSBT_GLOBAL_TX_VERSION,
          PSBT_GLOBAL_FALLBACK_LOCKTIME, PSBT_GLOBAL_INPUT_COUNT, PSBT_GLOBAL_OUTPUT_COUNT,
          PSBT_GLOBAL_TX_MODIFIABLE]
    have hstep_g4 : ∀ acc : GlobalParseAcc,
        g4.foldlM parseGlobalEntry acc =
        some { acc with version := some 2 } := by
      intro acc
      simp only [g4, hv2, List.foldlM_cons, List.foldlM_nil]
      unfold parseGlobalEntry
      have hFB : readCS [0xFB] true = some (0xFB, []) := by decide
      simp [hFB, hpe_u32, PSBT_GLOBAL_UNSIGNED_TX, PSBT_GLOBAL_XPUB, PSBT_GLOBAL_TX_VERSION,
        PSBT_GLOBAL_FALLBACK_LOCKTIME, PSBT_GLOBAL_INPUT_COUNT, PSBT_GLOBAL_OUTPUT_COUNT,
        PSBT_GLOBAL_TX_MODIFIABLE, PSBT_GLOBAL_VERSION, PSBT_HIGHEST_VERSION]
    rw [hstep_g0, Option.bind_some, hstep_g1, Option.bind_some, hstep_g2, Option.bind_some,
        hstep_g3, Option.bind_some, hstep_g4, Option.bind_some]
    rw [foldlM_unknown_global _ _ (fun x hx => (hunk x hx).1)]
    have hin_nat : (UInt64.ofNat psbt.inputs.length).toNat = psbt.inputs.length := by
      rw [UInt64.toNat_ofNat']
      apply Nat.mod_eq_of_lt
      unfold ConsensusSer.MAX_INPUTS_PER_BLOCK ConsensusSer.MAX_BLOCK_WEIGHT ConsensusSer.MIN_WEIGHT_PER_TXIN ConsensusSer.WITNESS_SCALE_FACTOR at hins_le
      omega
    have hout_nat : (UInt64.ofNat psbt.outputs.length).toNat = psbt.outputs.length := by
      rw [UInt64.toNat_ofNat']
      apply Nat.mod_eq_of_lt
      unfold ConsensusSer.MAX_OUTPUTS_PER_BLOCK ConsensusSer.MAX_BLOCK_WEIGHT ConsensusSer.MIN_WEIGHT_PER_TXOUT ConsensusSer.WITNESS_SCALE_FACTOR at houts_le
      omega
    simp only [Option.bind_some, kvMerge_nil_left hunk_sorted, Option.getD_some, hin_nat, hout_nat,
      show ((2 : UInt32) == 0) = false by decide, beq_self_eq_true, Bool.not_true, Bool.or_self,
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hrin := readV2Inputs_roundtrip psbt.inputs (serializeList PSBTOutput.serialize psbt.outputs ++ rest)
      (fun x hx => by have := hins_wf x hx; rw [hv2] at this; exact this)
    have hrout := readV2Outputs_roundtrip psbt.outputs rest
      (fun x hx => by have := houts_wf x hx; rw [hv2] at this; exact this)
    rw [hrin, Option.bind_some, hrout, Option.bind_some]
    have hfl_eq : (match psbt.fallbackLocktime with | some fl => some fl | none => none) = psbt.fallbackLocktime := by
      cases psbt.fallbackLocktime <;> rfl
    have htm_eq : (match psbt.txModifiable with | some tm => some tm | none => none) = psbt.txModifiable := by
      cases psbt.txModifiable <;> rfl
    cases psbt
    simp only [Option.some.injEq, Prod.mk.injEq, PartiallySignedTransaction.mk.injEq]
    simp_all

theorem psbt_roundtrip (psbt : PartiallySignedTransaction) (hwf : psbt.CodecWellFormed) :
    decodeRawPSBT psbt.serialize = some psbt := by
  unfold decodeRawPSBT
  have h := psbt_unserialize_roundtrip psbt [] hwf
  rw [List.append_nil] at h
  rw [h]

theorem decodeRawPSBT_trailing_bytes (psbt : PartiallySignedTransaction) (extra : List UInt8)
    (hwf : psbt.CodecWellFormed) (hne : extra ≠ []) :
    decodeRawPSBT (psbt.serialize ++ extra) = none := by
  unfold decodeRawPSBT
  rw [psbt_unserialize_roundtrip psbt extra hwf]
  cases extra with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem serialize_injective_on_wf {p1 p2 : PartiallySignedTransaction}
    (h1 : p1.CodecWellFormed) (h2 : p2.CodecWellFormed)
    (heq : p1.serialize = p2.serialize) : p1 = p2 := by
  have hr1 := psbt_roundtrip p1 h1
  have hr2 := psbt_roundtrip p2 h2
  rw [heq] at hr1
  rw [hr1] at hr2
  exact Option.some.inj hr2

end Psbt
