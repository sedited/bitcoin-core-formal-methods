import Common.Bytes
import Common.Sha256
import Secp256k1
import Bip352.Types

namespace Bip352

def tagInputs : String := "BIP0352/Inputs"
def tagSharedSecret : String := "BIP0352/SharedSecret"
def tagLabel : String := "BIP0352/Label"

def taggedHashInputs (outpoint36 pubkeySum33 : List UInt8) : List UInt8 :=
  Sha256.taggedHash tagInputs (outpoint36 ++ pubkeySum33)

def taggedHashSharedSecret (sharedSecret33 : List UInt8) (k : UInt32) : List UInt8 :=
  Sha256.taggedHash tagSharedSecret (sharedSecret33 ++ Bytes.be32bytes k)

def taggedHashLabel (scanKey32 : List UInt8) (m : UInt32) : List UInt8 :=
  Sha256.taggedHash tagLabel (scanKey32 ++ Bytes.be32bytes m)

def parseCompressedPubKey (pk : List UInt8) : Option Secp256k1.Point :=
  if pk.length == COMPRESSED_PUBKEY_SIZE then Secp256k1.parsePubKey pk else none

def isValidCompressedPubKey (pk : List UInt8) : Bool :=
  (parseCompressedPubKey pk).isSome

def isValidXOnlyPubKey (pk : List UInt8) : Bool :=
  (Secp256k1.liftX pk).isSome

def serializeCompressedPoint : Secp256k1.Point → Option (List UInt8)
  | .inf => none
  | .affine x y =>
    let x' := x % Secp256k1.p
    let y' := y % Secp256k1.p
    let prefixByte : UInt8 := if y' % 2 == 1 then 0x03 else 0x02
    some (prefixByte :: Secp256k1.natToBe32 x')

def serializeXOnlyPoint : Secp256k1.Point → Option (List UInt8)
  | .inf => none
  | .affine x _ => some (Secp256k1.natToBe32 (x % Secp256k1.p))

def pointNeg : Secp256k1.Point → Secp256k1.Point
  | .inf => .inf
  | .affine x y =>
    let x' := x % Secp256k1.p
    let y' := y % Secp256k1.p
    .affine x' (if y' == 0 then 0 else Secp256k1.p - y')

def seckeyToScalar (sk : List UInt8) : Option Nat :=
  if sk.length != 32 then none
  else
    let s := Secp256k1.beNat sk
    if 0 < s && s < Secp256k1.n then some s else none

def hashToValidScalar (h : List UInt8) : Option Nat :=
  if h.length != 32 then none
  else
    let s := Secp256k1.beNat h
    if 0 < s && s < Secp256k1.n then some s else none

def seckeyToPubKey (sk : List UInt8) : Option (List UInt8) := do
  let s ← seckeyToScalar sk
  serializeCompressedPoint (Secp256k1.scalarMul s Secp256k1.G)

def SilentPaymentsDestination.from
    (scanPubKey spendPubKey : List UInt8)
    (version : UInt8 := 0)
    (extensionData : List UInt8 := []) : Option SilentPaymentsDestination :=
  if version ≥ 31 then none
  else if version == 0 && !extensionData.isEmpty then none
  else if !isValidCompressedPubKey scanPubKey then none
  else if !isValidCompressedPubKey spendPubKey then none
  else some ⟨version, scanPubKey, spendPubKey, extensionData⟩

def SilentPaymentsLabel.fromBytes (vch : List UInt8) : Option SilentPaymentsLabel :=
  if isValidCompressedPubKey vch then some ⟨vch⟩ else none

def SilentPaymentsLabel.unserialize (vch : List UInt8) : Option SilentPaymentsLabel :=
  SilentPaymentsLabel.fromBytes vch

def createSharedSecret (pubPt : Secp256k1.Point) (secretScalar : Nat) : Option (List UInt8) :=
  let s := secretScalar % Secp256k1.n
  if s == 0 then none
  else serializeCompressedPoint (Secp256k1.scalarMul s pubPt)

def createOutputTweak (sharedSecret33 : List UInt8) (k : UInt32) : Option Nat :=
  hashToValidScalar (taggedHashSharedSecret sharedSecret33 k)

def createOutputPubKey (sharedSecret33 spendPubKey33 : List UInt8) (k : UInt32) : Option (List UInt8) := do
  let tk ← createOutputTweak sharedSecret33 k
  let spendPt ← parseCompressedPubKey spendPubKey33
  let outPt := Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)
  serializeXOnlyPoint outPt

def createLabel (scanKey32 : List UInt8) (m : UInt32) : Option (SilentPaymentsLabel × List UInt8) := do
  let _ ← seckeyToScalar scanKey32
  let tweakBytes := taggedHashLabel scanKey32 m
  let tweakScalar ← hashToValidScalar tweakBytes
  let labelBytes ← serializeCompressedPoint (Secp256k1.scalarMul tweakScalar Secp256k1.G)
  some (⟨labelBytes⟩, tweakBytes)

def createLabeledSpendPubKey (spendPubKey33 : List UInt8) (label : SilentPaymentsLabel) : Option (List UInt8) := do
  let spendPt ← parseCompressedPubKey spendPubKey33
  let labelPt ← parseCompressedPubKey label.vch
  serializeCompressedPoint (Secp256k1.pointAdd spendPt labelPt)

def sumPointsJ (acc : Secp256k1.JPoint) : List Secp256k1.Point → Secp256k1.JPoint
  | [] => acc
  | pt :: rest => sumPointsJ (Secp256k1.jAdd acc (Secp256k1.pointToJ pt)) rest

def createInputPubkeysTweak
    (plainPubkeys : List (List UInt8))
    (taprootPubkeys : List (List UInt8))
    (smallestOp : OutPoint) : Option PrevoutsSummary := do
  let plainPts ← plainPubkeys.mapM parseCompressedPubKey
  let taprootPts ← taprootPubkeys.mapM Secp256k1.liftX
  let sumJ := sumPointsJ (sumPointsJ Secp256k1.jInf plainPts) taprootPts
  let sumPt := Secp256k1.jToAffine sumJ
  match sumPt with
  | .inf => none
  | .affine _ _ =>
    let sum33 ← serializeCompressedPoint sumPt
    let ihBytes := taggedHashInputs smallestOp.serialize sum33
    let ihScalar ← hashToValidScalar ihBytes
    some ⟨sumPt, sum33, ihScalar, ihBytes⟩

def sumPlainSeckeys (acc : Nat) : List (List UInt8) → Option Nat
  | [] => some acc
  | sk :: rest => do
    let s ← seckeyToScalar sk
    sumPlainSeckeys ((acc + s) % Secp256k1.n) rest

def sumTaprootSeckeys (acc : Nat) : List (List UInt8) → Option Nat
  | [] => some acc
  | sk :: rest => do
    let s ← seckeyToScalar sk
    match Secp256k1.scalarMul s Secp256k1.G with
    | .inf => none
    | .affine _ y =>
      let s' := if y % 2 == 1 then (Secp256k1.n - s) % Secp256k1.n else s
      sumTaprootSeckeys ((acc + s') % Secp256k1.n) rest

def recipientCmp (a b : Nat × SilentPaymentsDestination) : Bool :=
  if a.2.scanPubKey != b.2.scanPubKey then
    Bytes.lexLt a.2.scanPubKey b.2.scanPubKey
  else
    a.1 < b.1

def insertSortedBy {α : Type} (lt : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if lt x y then x :: y :: ys else y :: insertSortedBy lt x ys

def sortBy {α : Type} (lt : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSortedBy lt x (sortBy lt xs)

def createOutputsLoop
    (combinedScalar : Nat)
    (prevScan : Option (List UInt8))
    (curShared : List UInt8)
    (k : Nat)
    (acc : List (Nat × List UInt8)) :
    List (Nat × SilentPaymentsDestination) → Option (List (Nat × List UInt8))
  | [] => some acc
  | (idx, dest) :: rest => do
    let (shared, k') ←
      match prevScan with
      | some ps =>
        if ps == dest.scanPubKey then some (curShared, k)
        else do
          let scanPt ← parseCompressedPubKey dest.scanPubKey
          let ss ← createSharedSecret scanPt combinedScalar
          some (ss, 0)
      | none => do
        let scanPt ← parseCompressedPubKey dest.scanPubKey
        let ss ← createSharedSecret scanPt combinedScalar
        some (ss, 0)
    if k' ≥ RECIPIENT_GROUP_LIMIT then none
    else do
      let out32 ← createOutputPubKey shared dest.spendPubKey k'.toUInt32
      createOutputsLoop combinedScalar (some dest.scanPubKey) shared (k' + 1) ((idx, out32) :: acc) rest

def createOutputs
    (recipients : List SilentPaymentsDestination)
    (plainKeys : List (List UInt8))
    (taprootKeys : List (List UInt8))
    (smallestOp : OutPoint) : Option (List (List UInt8)) := do
  if recipients.isEmpty then none
  else if plainKeys.isEmpty && taprootKeys.isEmpty then none
  else do
    let sum1 ← sumPlainSeckeys 0 plainKeys
    let seckeySum ← sumTaprootSeckeys sum1 taprootKeys
    if seckeySum == 0 then none
    else do
      let pubkeySumPt := Secp256k1.scalarMul seckeySum Secp256k1.G
      let pubkeySum33 ← serializeCompressedPoint pubkeySumPt
      let ihScalar ← hashToValidScalar (taggedHashInputs smallestOp.serialize pubkeySum33)
      let combinedScalar := (seckeySum * ihScalar) % Secp256k1.n
      let indexed := recipients.zipIdx.map fun (d, i) => (i, d)
      let sorted := sortBy recipientCmp indexed
      let generated ← createOutputsLoop combinedScalar none [] 0 [] sorted
      let restored := sortBy (fun a b => a.1 < b.1) generated
      some (restored.map Prod.snd)

def generateSilentPaymentsTaprootDestinations
    (spDests : List (Nat × SilentPaymentsDestination))
    (plainKeys : List (List UInt8))
    (taprootKeys : List (List UInt8))
    (smallestOp : OutPoint) : Option (List (Nat × List UInt8)) :=
  if spDests.isEmpty then some []
  else do
    let sortedDests := sortBy (fun a b => a.1 < b.1) spDests
    let recipients := sortedDests.map Prod.snd
    let outputs ← createOutputs recipients plainKeys taprootKeys smallestOp
    some ((sortedDests.map Prod.fst).zip outputs)

def labelMapInsert
    (m : List (SilentPaymentsLabel × List UInt8))
    (lbl : SilentPaymentsLabel)
    (tweak : List UInt8) : List (SilentPaymentsLabel × List UInt8) :=
  match m with
  | [] => [(lbl, tweak)]
  | (k, v) :: rest =>
    if lbl == k then (k, v) :: rest
    else if SilentPaymentsLabel.lt lbl k then (lbl, tweak) :: (k, v) :: rest
    else (k, v) :: labelMapInsert rest lbl tweak

def labelMapLookup
    (m : List (SilentPaymentsLabel × List UInt8))
    (keyBytes : List UInt8) : Option (SilentPaymentsLabel × List UInt8) :=
  match m with
  | [] => none
  | (k, v) :: rest =>
    if k.vch == keyBytes then some (k, v)
    else labelMapLookup rest keyBytes

structure SilentPaymentsReceiver where
  scanKey : List UInt8
  spendPubKey : List UInt8
  labels : List (SilentPaymentsLabel × List UInt8)
  changeLabel : SilentPaymentsLabel
  deriving DecidableEq, Repr

def SilentPaymentsReceiver.init
    (scanKey spendPubKey : List UInt8)
    (initLabels : List (SilentPaymentsLabel × List UInt8) := []) : Option SilentPaymentsReceiver := do
  let _ ← parseCompressedPubKey spendPubKey
  let (chgLbl, chgTweak) ← createLabel scanKey 0
  let normalized := initLabels.foldl (fun acc (l, t) => labelMapInsert acc l t) []
  let labels := labelMapInsert normalized chgLbl chgTweak
  some ⟨scanKey, spendPubKey, labels, chgLbl⟩

def SilentPaymentsReceiver.getLabels (r : SilentPaymentsReceiver) : List (SilentPaymentsLabel × List UInt8) :=
  r.labels

def SilentPaymentsReceiver.buildLabeledDestination
    (r : SilentPaymentsReceiver)
    (label : SilentPaymentsLabel) : Option SilentPaymentsDestination := do
  let scanPk ← seckeyToPubKey r.scanKey
  let labeledSpend ← createLabeledSpendPubKey r.spendPubKey label
  SilentPaymentsDestination.from scanPk labeledSpend 0 []

def SilentPaymentsReceiver.generateLabeledAddress
    (r : SilentPaymentsReceiver)
    (m : UInt32) : Option (SilentPaymentsReceiver × SilentPaymentsDestination) := do
  if m == 0 then none
  else do
    let (lbl, tweak) ← createLabel r.scanKey m
    let r' := { r with labels := labelMapInsert r.labels lbl tweak }
    let dest ← r'.buildLabeledDestination lbl
    some (r', dest)

def SilentPaymentsReceiver.getChangeDestination (r : SilentPaymentsReceiver) : Option SilentPaymentsDestination :=
  r.buildLabeledDestination r.changeLabel

def scanOutputsForK
    (labels : List (SilentPaymentsLabel × List UInt8))
    (unlabeledXOnly : List UInt8)
    (unlabeledNeg : Secp256k1.Point)
    (tk : Nat) :
    List (List UInt8 × Secp256k1.Point) → Option (Option SilentPaymentsOutput)
  | [] => some none
  | (outXOnly, outPt) :: rest =>
    if outXOnly == unlabeledXOnly then
      some (some ⟨outXOnly, Secp256k1.natToBe32 tk, none⟩)
    else
      let cand1 := Secp256k1.pointAdd outPt unlabeledNeg
      match serializeCompressedPoint cand1 with
      | none => scanOutputsForK labels unlabeledXOnly unlabeledNeg tk rest
      | some cand1Bytes =>
        match labelMapLookup labels cand1Bytes with
        | some (lbl, lblTweakBytes) =>
          let lblTweak := Secp256k1.beNat lblTweakBytes
          if lblTweak ≥ Secp256k1.n then none
          else
            let finalTweak := (tk + lblTweak) % Secp256k1.n
            some (some ⟨outXOnly, Secp256k1.natToBe32 finalTweak, some lbl⟩)
        | none =>
          let cand2 := Secp256k1.pointAdd (pointNeg outPt) unlabeledNeg
          match serializeCompressedPoint cand2 with
          | none => scanOutputsForK labels unlabeledXOnly unlabeledNeg tk rest
          | some cand2Bytes =>
            match labelMapLookup labels cand2Bytes with
            | some (lbl, lblTweakBytes) =>
              let lblTweak := Secp256k1.beNat lblTweakBytes
              if lblTweak ≥ Secp256k1.n then none
              else
                let finalTweak := (tk + lblTweak) % Secp256k1.n
                some (some ⟨outXOnly, Secp256k1.natToBe32 finalTweak, some lbl⟩)
            | none => scanOutputsForK labels unlabeledXOnly unlabeledNeg tk rest

def scanLoop
    (labels : List (SilentPaymentsLabel × List UInt8))
    (spendPt : Secp256k1.Point)
    (sharedSecret33 : List UInt8)
    (validOutputs : List (List UInt8 × Secp256k1.Point))
    (k : Nat)
    (rem : Nat)
    (acc : List SilentPaymentsOutput) : Option (List SilentPaymentsOutput) :=
  match rem with
  | 0 => some acc.reverse
  | rem' + 1 => do
    let tk ← createOutputTweak sharedSecret33 k.toUInt32
    let unlabeledPt := Secp256k1.pointAdd spendPt (Secp256k1.scalarMul tk Secp256k1.G)
    match unlabeledPt with
    | .inf => none
    | .affine _ _ =>
      let unlabeledXOnly ← serializeXOnlyPoint unlabeledPt
      let unlabeledNeg := pointNeg unlabeledPt
      let found ← scanOutputsForK labels unlabeledXOnly unlabeledNeg tk validOutputs
      match found with
      | none => some acc.reverse
      | some out => scanLoop labels spendPt sharedSecret33 validOutputs (k + 1) rem' (out :: acc)

def filterValidXOnlyOutputs : List (List UInt8) → List (List UInt8 × Secp256k1.Point)
  | [] => []
  | out :: rest =>
    match Secp256k1.liftX out with
    | none => filterValidXOnlyOutputs rest
    | some pt => (out, pt) :: filterValidXOnlyOutputs rest

def SilentPaymentsReceiver.scan
    (r : SilentPaymentsReceiver)
    (summary : PrevoutsSummary)
    (txOutputs : List (List UInt8)) : Option (List SilentPaymentsOutput) := do
  let validOutputs := filterValidXOnlyOutputs txOutputs
  if validOutputs.isEmpty then some []
  else do
    let scanScalar ← seckeyToScalar r.scanKey
    let spendPt ← parseCompressedPubKey r.spendPubKey
    let combinedScalar := (scanScalar * summary.inputHash) % Secp256k1.n
    let sharedSecret33 ← createSharedSecret summary.pubkeySum combinedScalar
    let kMax := min validOutputs.length RECIPIENT_GROUP_LIMIT
    scanLoop r.labels spendPt sharedSecret33 validOutputs 0 kMax []

end Bip352
