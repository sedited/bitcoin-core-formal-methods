import Common.Bytes
import ScriptNum
import Timelock
import SigHash
import Secp256k1
import Verify
import Cost
import ScriptCost.Core

namespace ScriptCost

open Bytes Sha256 ScriptNum Timelock SigHash Secp256k1 Verify Cost

def suiteConsensusFlagsU64 : UInt64 := 0x20e15

def suiteConsensusFlags : VerifyFlags := VerifyFlags.ofUInt64 suiteConsensusFlagsU64

def suitePrevHash : List UInt8 := 0x01 :: List.replicate 31 0x00

def suiteTx : Tx :=
  { version := 2
    vin := [{ prevout := ⟨suitePrevHash, 0⟩, scriptSig := [], nSequence := 10, scriptWitness := [] }]
    vout := [{ nValue := 49000, scriptPubKey := [0x51] }]
    nLockTime := 500000 }

def suiteSpent : List TxOut :=
  [{ nValue := 50000, scriptPubKey := [0x51] }]

def suitePre : PrecomputedTxData :=
  PrecomputedTxData.init suiteTx suiteSpent true

def suiteCompPk : List UInt8 := 0x02 :: Secp256k1.natToBe32 Secp256k1.Gx

def suiteXOnlyPk : List UInt8 := Secp256k1.natToBe32 Secp256k1.Gx

def derEncodeNat (x : Nat) : List UInt8 :=
  let raw := (Secp256k1.natToBe32 x).dropWhile (· == 0)
  let body :=
    match raw with
    | [] => [0x00]
    | b :: _ => if (b &&& 0x80) != 0 then 0x00 :: raw else raw
  [0x02, UInt8.ofNat body.length] ++ body

def signEcdsaDet (sighash : List UInt8) : List UInt8 :=
  let z := Secp256k1.beNat sighash % Secp256k1.n
  let r := Secp256k1.Gx % Secp256k1.n
  let s0 := (z + r) % Secp256k1.n
  let s := if s0 > Secp256k1.halfN then Secp256k1.n - s0 else s0
  let rDer := derEncodeNat r
  let sDer := derEncodeNat s
  [0x30, UInt8.ofNat (rDer.length + sDer.length)] ++ rDer ++ sDer ++ [0x01]

def signSchnorrDet (msg32 : List UInt8) : List UInt8 :=
  let rBytes := Secp256k1.natToBe32 Secp256k1.Gx
  let e := Secp256k1.beNat (taggedHash "BIP0340/challenge" (rBytes ++ suiteXOnlyPk ++ msg32)) % Secp256k1.n
  let s := (1 + e) % Secp256k1.n
  rBytes ++ Secp256k1.natToBe32 s

def suiteExecData (sv : SigVersion) (script : List UInt8) : ExecData :=
  if sv == .tapscript then
    { tapleafHashInit := true
      tapleafHash := SigHash.computeTapleafHash 0xc0 script
      codeseparatorPosInit := true
      codeseparatorPos := 0xffffffff
      annexInit := true
      annexPresent := false
      validationWeightLeftInit := true
      validationWeightLeft := 100000 }
  else
    {}

def sigVersionToU64 : SigVersion → UInt64
  | .base => 0
  | .witnessV0 => 1
  | .taproot => 2
  | .tapscript => 3

def sigVersionTag : SigVersion → String
  | .base => "base"
  | .witnessV0 => "w0"
  | .taproot => "tr"
  | .tapscript => "tap"

structure OpCase where
  caseId : String
  opByte : UInt8
  group : String
  variant : String
  reps : Nat
  sigVersion : SigVersion
  flagsU64 : UInt64
  initStack : List (List UInt8)
  script : List UInt8
  deriving DecidableEq, Repr

structure OpCaseEval where
  item : OpCase
  result : Except ScriptError Unit
  cost : Cost
  deriving Repr

structure CompletenessReport where
  ok : Bool
  totalBytes : Nat
  coveredBytes : Nat
  rejectedBytes : Nat
  failedCaseCount : Nat
  missingBytes : List UInt8
  failedCaseIds : List String
  deriving DecidableEq, Repr

def repeatList {α : Type} (n : Nat) (xs : List α) : List α := Id.run do
  let mut acc : Array α := #[]
  for _ in [0:n] do
    for x in xs do
      acc := acc.push x
  return acc.toList

def hexByte (b : UInt8) : String :=
  let digits : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let hi := digits.getD (b.toNat / 16) '0'
  let lo := digits.getD (b.toNat % 16) '0'
  String.ofList [hi, lo]

def mkCase (op : UInt8) (group variant : String) (reps : Nat) (sv : SigVersion)
    (initStack : List (List UInt8)) (script : List UInt8) : OpCase :=
  { caseId := "op_" ++ hexByte op ++ "_" ++ sigVersionTag sv ++ "_" ++ variant
    opByte := op
    group := group
    variant := variant
    reps := reps
    sigVersion := sv
    flagsU64 := suiteConsensusFlagsU64
    initStack := initStack
    script := script }

def blob520Ones : List UInt8 := List.replicate 520 0x01
def blob520Zeros : List UInt8 := List.replicate 520 0x00
def blob520NzEnd : List UInt8 := List.replicate 519 0x00 ++ [0x01]
def blob520NegZero : List UInt8 := List.replicate 519 0x00 ++ [0x80]
def blob520Diff0 : List UInt8 := 0x01 :: List.replicate 519 0x00

def pushData1 (bs : List UInt8) : List UInt8 :=
  [0x4c, UInt8.ofNat bs.length] ++ bs

def pushData2 (bs : List UInt8) : List UInt8 :=
  0x4d :: le16bytes (UInt16.ofNat bs.length) ++ bs

def pushData4 (bs : List UInt8) : List UInt8 :=
  0x4e :: le32bytes (UInt32.ofNat bs.length) ++ bs

def buildOpSuite : List OpCase := Id.run do
  let mut cs : Array OpCase := #[]

  cs := cs.push (mkCase 0x00 "push" "base" 300 .tapscript [] (repeatList 300 [0x00, 0x75]))

  for k in [1:76] do
    let op := UInt8.ofNat k
    let payload := List.replicate k 0x01
    cs := cs.push (mkCase op "push" "base" 200 .tapscript [] (repeatList 200 (op :: payload ++ [0x75])))

  cs := cs.push (mkCase 0x4c "push" "size_1b" 100 .tapscript [] (repeatList 100 (pushData1 [0x01] ++ [0x75])))
  cs := cs.push (mkCase 0x4c "push" "size_255b_ones" 100 .tapscript [] (repeatList 100 (pushData1 (List.replicate 255 0x01) ++ [0x75])))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros),
                 ("size_520b_nz_end", blob520NzEnd), ("size_520b_negzero", blob520NegZero)] do
    cs := cs.push (mkCase 0x4d "push" v 100 .tapscript [] (repeatList 100 (pushData2 b ++ [0x75])))
    cs := cs.push (mkCase 0x4e "push" v 100 .tapscript [] (repeatList 100 (pushData4 b ++ [0x75])))

  cs := cs.push (mkCase 0x4f "push" "base" 300 .tapscript [] (repeatList 300 [0x4f, 0x75]))
  for n in [0x51:0x61] do
    let op := UInt8.ofNat n
    cs := cs.push (mkCase op "push" "base" 300 .tapscript [] (repeatList 300 [op, 0x75]))

  cs := cs.push (mkCase 0x61 "nop" "base" 400 .tapscript [] (List.replicate 400 0x61))
  for n in [0xb0, 0xb3, 0xb4, 0xb5, 0xb6, 0xb7, 0xb8, 0xb9] do
    let op := UInt8.ofNat n
    cs := cs.push (mkCase op "nop" "base" 400 .tapscript [] (List.replicate 400 op))

  for op in ([0x63, 0x64] : List UInt8) do
    cs := cs.push (mkCase op "flow" "size_1b" 200 .tapscript (List.replicate 200 [0x01]) (repeatList 200 [op, 0x67, 0x68]))
    cs := cs.push (mkCase op "flow" "size_0b_false" 200 .tapscript (List.replicate 200 []) (repeatList 200 [op, 0x67, 0x68]))
    for sv in ([.witnessV0, .base] : List SigVersion) do
      for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_nz_end", blob520NzEnd),
                     ("size_520b_zeros", blob520Zeros), ("size_520b_negzero", blob520NegZero)] do
        cs := cs.push (mkCase op "flow" v 60 sv (List.replicate 60 b) (repeatList 60 [op, 0x67, 0x68]))

  cs := cs.push (mkCase 0x67 "flow" "base" 200 .tapscript (List.replicate 200 [0x01]) (repeatList 200 [0x63, 0x67, 0x68]))
  cs := cs.push (mkCase 0x68 "flow" "base" 200 .tapscript (List.replicate 200 [0x01]) (repeatList 200 [0x63, 0x68]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_nz_end", blob520NzEnd)] do
    cs := cs.push (mkCase 0x69 "flow" v 400 .tapscript (List.replicate 400 b) (List.replicate 400 0x69))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros),
                 ("size_520b_nz_end", blob520NzEnd), ("size_520b_negzero", blob520NegZero)] do
    cs := cs.push (mkCase 0x6b "altstack" v 400 .tapscript [b] (repeatList 400 [0x6b, 0x6c]))
    cs := cs.push (mkCase 0x6c "altstack" v 400 .tapscript [b] (repeatList 400 [0x6b, 0x6c]))
  cs := cs.push (mkCase 0x6b "altstack" "depth_10" 200 .tapscript (List.replicate 10 [0x01]) (repeatList 200 [0x6b, 0x6c]))
  cs := cs.push (mkCase 0x6b "altstack" "depth_1000" 200 .tapscript (List.replicate 1000 [0x01]) (repeatList 200 [0x6b, 0x6c]))
  cs := cs.push (mkCase 0x6c "altstack" "depth_10" 200 .tapscript (List.replicate 10 [0x01]) (repeatList 200 [0x6b, 0x6c]))
  cs := cs.push (mkCase 0x6c "altstack" "depth_1000" 200 .tapscript (List.replicate 1000 [0x01]) (repeatList 200 [0x6b, 0x6c]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x6d "stack" v 400 .tapscript (List.replicate 800 b) (List.replicate 400 0x6d))
  cs := cs.push (mkCase 0x6d "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x51, 0x51, 0x6d]))
  cs := cs.push (mkCase 0x6d "stack" "depth_1000" 300 .tapscript (List.replicate 998 [0x01]) (repeatList 300 [0x51, 0x51, 0x6d]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros),
                 ("size_520b_nz_end", blob520NzEnd), ("size_520b_negzero", blob520NegZero)] do
    cs := cs.push (mkCase 0x6e "stack" v 200 .tapscript (List.replicate 2 b) (List.replicate 200 0x6e))
    cs := cs.push (mkCase 0x6f "stack" v 200 .tapscript (List.replicate 3 b) (List.replicate 200 0x6f))
    cs := cs.push (mkCase 0x70 "stack" v 200 .tapscript (List.replicate 4 b) (List.replicate 200 0x70))
    cs := cs.push (mkCase 0x71 "stack" v 400 .tapscript (List.replicate 6 b) (List.replicate 400 0x71))
  cs := cs.push (mkCase 0x6e "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x6e, 0x6d]))
  cs := cs.push (mkCase 0x6e "stack" "depth_1000" 300 .tapscript (List.replicate 998 [0x01]) (repeatList 300 [0x6e, 0x6d]))
  cs := cs.push (mkCase 0x6f "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x6f, 0x6d, 0x75]))
  cs := cs.push (mkCase 0x6f "stack" "depth_1000" 300 .tapscript (List.replicate 997 [0x01]) (repeatList 300 [0x6f, 0x6d, 0x75]))
  cs := cs.push (mkCase 0x70 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x70, 0x6d]))
  cs := cs.push (mkCase 0x70 "stack" "depth_1000" 300 .tapscript (List.replicate 998 [0x01]) (repeatList 300 [0x70, 0x6d]))
  cs := cs.push (mkCase 0x71 "stack" "depth_10" 400 .tapscript (List.replicate 10 [0x01]) (List.replicate 400 0x71))
  cs := cs.push (mkCase 0x71 "stack" "depth_1000" 400 .tapscript (List.replicate 1000 [0x01]) (List.replicate 400 0x71))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x72 "stack" v 400 .tapscript (List.replicate 4 b) (List.replicate 400 0x72))
  cs := cs.push (mkCase 0x72 "stack" "depth_10" 400 .tapscript (List.replicate 10 [0x01]) (List.replicate 400 0x72))
  cs := cs.push (mkCase 0x72 "stack" "depth_1000" 400 .tapscript (List.replicate 1000 [0x01]) (List.replicate 400 0x72))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_nz_end", blob520NzEnd),
                 ("size_0b_false", []), ("size_520b_false_zeros", blob520Zeros), ("size_520b_false_negzero", blob520NegZero)] do
    cs := cs.push (mkCase 0x73 "stack" v 400 .tapscript [b] (List.replicate 400 0x73))
  cs := cs.push (mkCase 0x73 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x73, 0x75]))
  cs := cs.push (mkCase 0x73 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x73, 0x75]))

  cs := cs.push (mkCase 0x74 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x74, 0x75]))
  cs := cs.push (mkCase 0x74 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x74, 0x75]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x75 "stack" v 400 .tapscript (List.replicate 400 b) (List.replicate 400 0x75))
  cs := cs.push (mkCase 0x75 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x51, 0x75]))
  cs := cs.push (mkCase 0x75 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x51, 0x75]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros),
                 ("size_520b_nz_end", blob520NzEnd), ("size_520b_negzero", blob520NegZero)] do
    cs := cs.push (mkCase 0x76 "stack" v 400 .tapscript [b] (List.replicate 400 0x76))
  cs := cs.push (mkCase 0x76 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x76, 0x75]))
  cs := cs.push (mkCase 0x76 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x76, 0x75]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x77 "stack" v 400 .tapscript (List.replicate 401 b) (List.replicate 400 0x77))
  cs := cs.push (mkCase 0x77 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x51, 0x77]))
  cs := cs.push (mkCase 0x77 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x51, 0x77]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x78 "stack" v 400 .tapscript (List.replicate 2 b) (List.replicate 400 0x78))
  cs := cs.push (mkCase 0x78 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x78, 0x75]))
  cs := cs.push (mkCase 0x78 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x78, 0x75]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x79 "stack" v 300 .tapscript (List.replicate 10 b) (repeatList 300 [0x59, 0x79]))
    cs := cs.push (mkCase 0x7a "stack" v 300 .tapscript (List.replicate 10 b) (repeatList 300 [0x59, 0x7a]))
  cs := cs.push (mkCase 0x79 "stack" "depth_10" 200 .tapscript (List.replicate 10 [0x01]) (repeatList 200 [0x02, 0x09, 0x00, 0x79, 0x75]))
  cs := cs.push (mkCase 0x79 "stack" "depth_1000" 200 .tapscript (List.replicate 998 [0x01]) (repeatList 200 [0x02, 0xe5, 0x03, 0x79, 0x75]))
  cs := cs.push (mkCase 0x79 "stack" "depth_10_520b" 200 .tapscript (List.replicate 10 blob520Ones) (repeatList 200 [0x02, 0x09, 0x00, 0x79, 0x75]))
  cs := cs.push (mkCase 0x79 "stack" "depth_1000_520b" 200 .tapscript (List.replicate 998 blob520Ones) (repeatList 200 [0x02, 0xe5, 0x03, 0x79, 0x75]))
  cs := cs.push (mkCase 0x7a "stack" "depth_10" 200 .tapscript (List.replicate 10 [0x01]) (repeatList 200 [0x02, 0x09, 0x00, 0x7a]))
  cs := cs.push (mkCase 0x7a "stack" "depth_1000" 200 .tapscript (List.replicate 998 [0x01]) (repeatList 200 [0x02, 0xe5, 0x03, 0x7a]))
  cs := cs.push (mkCase 0x7a "stack" "depth_10_520b" 200 .tapscript (List.replicate 10 blob520Ones) (repeatList 200 [0x02, 0x09, 0x00, 0x7a]))
  cs := cs.push (mkCase 0x7a "stack" "depth_1000_520b" 200 .tapscript (List.replicate 998 blob520Ones) (repeatList 200 [0x02, 0xe5, 0x03, 0x7a]))

  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros)] do
    cs := cs.push (mkCase 0x7b "stack" v 400 .tapscript (List.replicate 3 b) (List.replicate 400 0x7b))
    cs := cs.push (mkCase 0x7c "stack" v 400 .tapscript (List.replicate 2 b) (List.replicate 400 0x7c))
    cs := cs.push (mkCase 0x7d "stack" v 400 .tapscript (List.replicate 2 b) (List.replicate 400 0x7d))
    cs := cs.push (mkCase 0x82 "stack" v 300 .tapscript [b] (repeatList 300 [0x82, 0x75]))
  cs := cs.push (mkCase 0x7b "stack" "depth_10" 400 .tapscript (List.replicate 10 [0x01]) (List.replicate 400 0x7b))
  cs := cs.push (mkCase 0x7b "stack" "depth_1000" 400 .tapscript (List.replicate 1000 [0x01]) (List.replicate 400 0x7b))
  cs := cs.push (mkCase 0x7c "stack" "depth_10" 400 .tapscript (List.replicate 10 [0x01]) (List.replicate 400 0x7c))
  cs := cs.push (mkCase 0x7c "stack" "depth_1000" 400 .tapscript (List.replicate 1000 [0x01]) (List.replicate 400 0x7c))
  cs := cs.push (mkCase 0x7d "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x7d, 0x75]))
  cs := cs.push (mkCase 0x7d "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x7d, 0x75]))
  cs := cs.push (mkCase 0x82 "stack" "depth_10" 300 .tapscript (List.replicate 10 [0x01]) (repeatList 300 [0x82, 0x75]))
  cs := cs.push (mkCase 0x82 "stack" "depth_1000" 300 .tapscript (List.replicate 999 [0x01]) (repeatList 300 [0x82, 0x75]))

  for (v, a, b) in [("size_1b", [0x01], [0x01]),
                    ("size_520b_ones", blob520Ones, blob520Ones),
                    ("size_520b_zeros", blob520Zeros, blob520Zeros),
                    ("size_520b_nz_end", blob520NzEnd, blob520NzEnd),
                    ("size_520b_negzero", blob520NegZero, blob520NegZero),
                    ("size_520b_diff0", blob520Zeros, blob520Diff0),
                    ("size_520b_diff_end", blob520Zeros, blob520NzEnd)] do
    cs := cs.push (mkCase 0x87 "equal" v 200 .tapscript (repeatList 200 [a, b]) (repeatList 200 [0x87, 0x75]))
  for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros),
                 ("size_520b_nz_end", blob520NzEnd), ("size_520b_negzero", blob520NegZero)] do
    cs := cs.push (mkCase 0x88 "equal" v 200 .tapscript (List.replicate 400 b) (List.replicate 200 0x88))

  let num1b : List UInt8 := [0x01]
  let num4b : List UInt8 := [0x01, 0x02, 0x03, 0x30]
  for op in ([0x8b, 0x8c, 0x8f, 0x90, 0x91, 0x92] : List UInt8) do
    cs := cs.push (mkCase op "arith" "size_1b" 300 .tapscript (List.replicate 300 num1b) (repeatList 300 [op, 0x75]))
    cs := cs.push (mkCase op "arith" "size_4b" 300 .tapscript (List.replicate 300 num4b) (repeatList 300 [op, 0x75]))

  for op in ([0x93, 0x94, 0x9a, 0x9b, 0x9c, 0x9e, 0x9f, 0xa0, 0xa1, 0xa2, 0xa3, 0xa4] : List UInt8) do
    cs := cs.push (mkCase op "arith" "size_1b" 200 .tapscript (List.replicate 400 num1b) (repeatList 200 [op, 0x75]))
    cs := cs.push (mkCase op "arith" "size_4b" 200 .tapscript (List.replicate 400 num4b) (repeatList 200 [op, 0x75]))
  cs := cs.push (mkCase 0x9d "arith" "size_1b" 200 .tapscript (List.replicate 400 num1b) (List.replicate 200 0x9d))
  cs := cs.push (mkCase 0x9d "arith" "size_4b" 200 .tapscript (List.replicate 400 num4b) (List.replicate 200 0x9d))

  cs := cs.push (mkCase 0xa5 "arith" "size_1b" 200 .tapscript (repeatList 200 [[0x02], [0x01], [0x03]]) (repeatList 200 [0xa5, 0x75]))
  cs := cs.push (mkCase 0xa5 "arith" "size_4b" 200 .tapscript (repeatList 200 [[0x02, 0x02, 0x03, 0x30], [0x01, 0x02, 0x03, 0x30], [0x03, 0x02, 0x03, 0x30]]) (repeatList 200 [0xa5, 0x75]))

  for op in ([0xa6, 0xa7, 0xa8, 0xa9, 0xaa] : List UInt8) do
    for (v, b) in [("size_1b", [0x01]), ("size_520b_ones", blob520Ones), ("size_520b_zeros", blob520Zeros),
                   ("size_520b_nz_end", blob520NzEnd), ("size_520b_negzero", blob520NegZero)] do
      cs := cs.push (mkCase op "hash" v 200 .tapscript (List.replicate 200 b) (repeatList 200 [op, 0x75]))

  cs := cs.push (mkCase 0xb1 "timelock" "size_1b" 400 .tapscript [[0x01]] (List.replicate 400 0xb1))
  cs := cs.push (mkCase 0xb1 "timelock" "size_5b" 400 .tapscript [[0x01, 0x00, 0x00, 0x00, 0x00]] (List.replicate 400 0xb1))
  cs := cs.push (mkCase 0xb2 "timelock" "size_1b" 400 .tapscript [[0x01]] (List.replicate 400 0xb2))
  cs := cs.push (mkCase 0xb2 "timelock" "size_5b" 400 .tapscript [[0x01, 0x00, 0x00, 0x00, 0x00]] (List.replicate 400 0xb2))
  cs := cs.push (mkCase 0xb2 "timelock" "disable_flag_5b" 400 .tapscript [[0x00, 0x00, 0x00, 0x80, 0x00]] (List.replicate 400 0xb2))

  cs := cs.push (mkCase 0xab "sig" "base" 400 .tapscript [] (List.replicate 400 0xab))

  let csepScript : List UInt8 := repeatList 9 [0xab, 0xad] ++ [0xab, 0xac]
  let mut csepStack : Array (List UInt8) := #[]
  for idxRev in [0:10] do
    let i := 9 - idxRev
    let tail := csepScript.drop (2 * i + 1)
    let sh := SigHash.signatureHashUncached tail suiteTx 0 1 50000 .base (some suitePre)
    let sig := signEcdsaDet sh
    csepStack := csepStack.push sig
    csepStack := csepStack.push suiteCompPk
  cs := cs.push (mkCase 0xab "sig" "legacy_codesep_checksig" 10 .base csepStack.toList csepScript)

  let csTapScript := repeatList 10 [0xac, 0x75]
  let csTapMsg := match SigHash.signatureHashSchnorr (suiteExecData .tapscript csTapScript) suiteTx 0 0 .tapscript suitePre with
    | some (h, _) => h
    | none => []
  let csTapSig := signSchnorrDet csTapMsg
  cs := cs.push (mkCase 0xac "sig" "valid_sig" 10 .tapscript (repeatList 10 [csTapSig, suiteXOnlyPk]) csTapScript)
  cs := cs.push (mkCase 0xac "sig" "empty_sig" 100 .tapscript (repeatList 100 [[], suiteXOnlyPk]) (repeatList 100 [0xac, 0x75]))

  let csW0Sig := signEcdsaDet (SigHash.signatureHashUncached csTapScript suiteTx 0 1 50000 .witnessV0 (some suitePre))
  cs := cs.push (mkCase 0xac "sig" "valid_sig" 10 .witnessV0 (repeatList 10 [csW0Sig, suiteCompPk]) csTapScript)

  let csBaseSig := signEcdsaDet (SigHash.signatureHashUncached csTapScript suiteTx 0 1 50000 .base (some suitePre))
  cs := cs.push (mkCase 0xac "sig" "valid_sig" 10 .base (repeatList 10 [csBaseSig, suiteCompPk]) csTapScript)

  let csvTapScript := List.replicate 10 0xad
  let csvTapMsg := match SigHash.signatureHashSchnorr (suiteExecData .tapscript csvTapScript) suiteTx 0 0 .tapscript suitePre with
    | some (h, _) => h
    | none => []
  let csvTapSig := signSchnorrDet csvTapMsg
  cs := cs.push (mkCase 0xad "sig" "valid_sig" 10 .tapscript (repeatList 10 [csvTapSig, suiteXOnlyPk]) csvTapScript)

  let csvW0Sig := signEcdsaDet (SigHash.signatureHashUncached csvTapScript suiteTx 0 1 50000 .witnessV0 (some suitePre))
  cs := cs.push (mkCase 0xad "sig" "valid_sig" 10 .witnessV0 (repeatList 10 [csvW0Sig, suiteCompPk]) csvTapScript)

  let csvBaseSig := signEcdsaDet (SigHash.signatureHashUncached csvTapScript suiteTx 0 1 50000 .base (some suitePre))
  cs := cs.push (mkCase 0xad "sig" "valid_sig" 10 .base (repeatList 10 [csvBaseSig, suiteCompPk]) csvTapScript)

  let msScript := repeatList 5 [0xae, 0x75]
  let msW0Sig := signEcdsaDet (SigHash.signatureHashUncached msScript suiteTx 0 1 50000 .witnessV0 (some suitePre))
  let msBaseSig := signEcdsaDet (SigHash.signatureHashUncached msScript suiteTx 0 1 50000 .base (some suitePre))
  cs := cs.push (mkCase 0xae "sig" "valid_1of1" 5 .witnessV0 (repeatList 5 [[], msW0Sig, [0x01], suiteCompPk, [0x01]]) msScript)
  cs := cs.push (mkCase 0xae "sig" "valid_1of1" 5 .base (repeatList 5 [[], msBaseSig, [0x01], suiteCompPk, [0x01]]) msScript)

  let msvScript := List.replicate 5 0xaf
  let msvW0Sig := signEcdsaDet (SigHash.signatureHashUncached msvScript suiteTx 0 1 50000 .witnessV0 (some suitePre))
  let msvBaseSig := signEcdsaDet (SigHash.signatureHashUncached msvScript suiteTx 0 1 50000 .base (some suitePre))
  cs := cs.push (mkCase 0xaf "sig" "valid_1of1" 5 .witnessV0 (repeatList 5 [[], msvW0Sig, [0x01], suiteCompPk, [0x01]]) msvScript)
  cs := cs.push (mkCase 0xaf "sig" "valid_1of1" 5 .base (repeatList 5 [[], msvBaseSig, [0x01], suiteCompPk, [0x01]]) msvScript)

  let csaScript := repeatList 10 (Bytes.scriptPush suiteXOnlyPk ++ [0xba])
  let csaMsg := match SigHash.signatureHashSchnorr (suiteExecData .tapscript csaScript) suiteTx 0 0 .tapscript suitePre with
    | some (h, _) => h
    | none => []
  let csaSig := signSchnorrDet csaMsg
  cs := cs.push (mkCase 0xba "sig" "valid_sig" 10 .tapscript (List.replicate 10 csaSig ++ [[]]) csaScript)
  let csaEmptyScript := repeatList 100 (Bytes.scriptPush suiteXOnlyPk ++ [0xba])
  cs := cs.push (mkCase 0xba "sig" "empty_sig" 100 .tapscript (List.replicate 100 [] ++ [[]]) csaEmptyScript)

  return cs.toList

def scriptContainsOp (s : List UInt8) (target : UInt8) : Bool :=
  if s.isEmpty then false
  else
    match h : getScriptOp s with
    | .err _ => false
    | .ok op _ rest =>
      if op == target then true
      else
        have _ := getScriptOp_rest_lt h
        scriptContainsOp rest target
termination_by s.length

def evalOpCase (c : OpCase) : OpCaseEval :=
  let flags := VerifyFlags.ofUInt64 c.flagsU64
  let ed := suiteExecData c.sigVersion c.script
  let cc := realCostChecker suiteTx 0 50000 (some suitePre)
  let (r, cost) := evalScriptCost c.initStack.reverse c.script flags cc c.sigVersion ed SigHashCache.empty Cost.zero
  let res : Except ScriptError Unit := match r with
    | .ok _ => .ok ()
    | .error e => .error e
  { item := c, result := res, cost := cost }

def isRejectedInSv (b : UInt8) (sv : SigVersion) : Bool :=
  if isDisabledOpcode b then true
  else if sv == .tapscript && isOpSuccess b then true
  else if b == 0x6a then true
  else if b ≤ 0x4e then false
  else
    let st0 : EvalState :=
      { stack := [], altstack := [], vfExec := ⟨0, none⟩, pbegincodehash := [],
        nOpCount := 0, opcodePos := 0, execdata := {} }
    let ch := realTransactionChecker suiteTx 0 50000 (some suitePre)
    match evalOneOpBody st0 b [] [] suiteConsensusFlags ch sv with
    | .error .badOpcode => true
    | .error .tapscriptCheckMultisig => true
    | _ => false

def evalOpSuite (_ : Unit) : List OpCaseEval :=
  buildOpSuite.map evalOpCase

def checkOpSuiteCompleteness (evals : List OpCaseEval) : CompletenessReport := Id.run do
  let mut failedIds : Array String := #[]
  let mut coveredMask : Array Bool := Array.replicate 256 false
  for ev in evals do
    let c := ev.item
    let flags := VerifyFlags.ofUInt64 c.flagsU64
    let ed := suiteExecData c.sigVersion c.script
    let ch := realTransactionChecker suiteTx 0 50000 (some suitePre)
    let evalOk :=
      match Verify.evalScript c.initStack.reverse c.script flags ch c.sigVersion ed with
      | .ok _ => true
      | .error _ => false
    let costOk :=
      match ev.result with
      | .ok () => true
      | .error _ => false
    if !evalOk || !costOk then
      failedIds := failedIds.push c.caseId
    else if !isRejectedInSv c.opByte c.sigVersion && scriptContainsOp c.script c.opByte then
      coveredMask := coveredMask.set! c.opByte.toNat true
  let mut coveredCount : Nat := 0
  let mut rejectedCount : Nat := 0
  let mut missing : Array UInt8 := #[]
  for i in [0:256] do
    let b := UInt8.ofNat i
    let enabledAny :=
      !isRejectedInSv b .base || !isRejectedInSv b .witnessV0 || !isRejectedInSv b .tapscript
    if !enabledAny then
      rejectedCount := rejectedCount + 1
    else if coveredMask.getD i false then
      coveredCount := coveredCount + 1
    else
      missing := missing.push b
  let ok := failedIds.isEmpty && missing.isEmpty && (coveredCount + rejectedCount == 256)
  return {
    ok := ok
    totalBytes := 256
    coveredBytes := coveredCount
    rejectedBytes := rejectedCount
    failedCaseCount := failedIds.size
    missingBytes := missing.toList
    failedCaseIds := failedIds.toList
  }

end ScriptCost
