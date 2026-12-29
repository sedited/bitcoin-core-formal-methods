namespace BytesUtil

abbrev Bytes := List UInt8

def ascii (s : String) : Bytes :=
  s.toList.map (fun c => UInt8.ofNat c.toNat)

def bytesLt : Bytes → Bytes → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if a < b then true
    else if b < a then false
    else bytesLt as bs

def isDigitByte (b : UInt8) : Bool :=
  0x30 ≤ b && b ≤ 0x39

def isConfigTrimByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0d || b == 0x0a

def isAsciiSpaceByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x0c || b == 0x0a || b == 0x0d || b == 0x09 || b == 0x0b

def isJsonSpaceByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0a || b == 0x0d

def trimLeftBy (p : UInt8 → Bool) : Bytes → Bytes
  | [] => []
  | b :: rest => if p b then trimLeftBy p rest else b :: rest

def trimBy (p : UInt8 → Bool) (xs : Bytes) : Bytes :=
  (trimLeftBy p (trimLeftBy p xs).reverse).reverse

def trimConfig (xs : Bytes) : Bytes :=
  trimBy isConfigTrimByte xs

def trimAsciiSpace (xs : Bytes) : Bytes :=
  trimBy isAsciiSpaceByte xs

def findFirstByteAux (target : UInt8) (idx : Nat) : Bytes → Option Nat
  | [] => none
  | b :: rest => if b == target then some idx else findFirstByteAux target (idx + 1) rest

def findFirstByte (target : UInt8) (xs : Bytes) : Option Nat :=
  findFirstByteAux target 0 xs

def findLastByteAux (target : UInt8) (idx : Nat) (best : Option Nat) : Bytes → Option Nat
  | [] => best
  | b :: rest =>
    let best' := if b == target then some idx else best
    findLastByteAux target (idx + 1) best' rest

def findLastByte (target : UInt8) (xs : Bytes) : Option Nat :=
  findLastByteAux target 0 none xs

def hasPrefix (pfx xs : Bytes) : Bool :=
  xs.take pfx.length == pfx

def containsSublist (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | x :: xs => hasPrefix needle (x :: xs) || containsSublist needle xs

def splitGetlineAux (cur : Bytes) : Bytes → List Bytes
  | [] => if cur.isEmpty then [] else [cur.reverse]
  | b :: rest =>
    if b == 0x0a then cur.reverse :: splitGetlineAux [] rest
    else splitGetlineAux (b :: cur) rest

def splitGetline (xs : Bytes) : List Bytes :=
  splitGetlineAux [] xs

def takeDigits : Bytes → Bytes
  | [] => []
  | b :: rest => if isDigitByte b then b :: takeDigits rest else []

def digitsToNat (ds : Bytes) : Nat :=
  ds.foldl (fun acc b => acc * 10 + (b.toNat - 0x30)) 0

def localeIndependentAtoiSigned (minVal maxVal : Int) (xs : Bytes) : Int :=
  let s0 := trimAsciiSpace xs
  let s1 :=
    match s0 with
    | 0x2b :: 0x2d :: _ => []
    | 0x2b :: rest => rest
    | other => other
  let (neg, rest) :=
    match s1 with
    | 0x2d :: tail => (true, tail)
    | other => (false, other)
  let ds := takeDigits rest
  if ds.isEmpty then 0
  else
    let mag := digitsToNat ds
    if neg then
      let v := -(Int.ofNat mag)
      if v < minVal then minVal else v
    else
      let v := Int.ofNat mag
      if v > maxVal then maxVal else v

def int32Min : Int := -2147483648
def int32Max : Int := 2147483647
def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def localeIndependentAtoiInt32 (xs : Bytes) : Int :=
  localeIndependentAtoiSigned int32Min int32Max xs

def localeIndependentAtoiInt64 (xs : Bytes) : Int :=
  localeIndependentAtoiSigned int64Min int64Max xs

def parseStrictSignedInt (minVal maxVal : Int) (xs : Bytes) : Option Int :=
  let (neg, rest) :=
    match xs with
    | 0x2d :: tail => (true, tail)
    | other => (false, other)
  if rest.isEmpty || !rest.all isDigitByte then none
  else
    let mag := digitsToNat rest
    let v := if neg then -(Int.ofNat mag) else Int.ofNat mag
    if minVal ≤ v && v ≤ maxVal then some v else none

def parseStrictInt64 (xs : Bytes) : Option Int :=
  parseStrictSignedInt int64Min int64Max xs

def assocFind {α : Type} (key : Bytes) : List (Bytes × α) → Option α
  | [] => none
  | (k, v) :: rest => if k == key then some v else assocFind key rest

def assocSet {α : Type} (key : Bytes) (val : α) : List (Bytes × α) → List (Bytes × α)
  | [] => [(key, val)]
  | (k, v) :: rest =>
    if key == k then (key, val) :: rest
    else if bytesLt key k then (key, val) :: (k, v) :: rest
    else (k, v) :: assocSet key val rest

def assocErase {α : Type} (key : Bytes) : List (Bytes × α) → List (Bytes × α)
  | [] => []
  | (k, v) :: rest =>
    if key == k then assocErase key rest
    else (k, v) :: assocErase key rest

def assocModify {α : Type} (key : Bytes) (default : α) (f : α → α) : List (Bytes × α) → List (Bytes × α)
  | [] => [(key, f default)]
  | (k, v) :: rest =>
    if key == k then (key, f v) :: rest
    else if bytesLt key k then (key, f default) :: (k, v) :: rest
    else (k, v) :: assocModify key default f rest

def assocPush {α : Type} (key : Bytes) (item : α) (m : List (Bytes × List α)) : List (Bytes × List α) :=
  assocModify key [] (fun xs => xs ++ [item]) m

end BytesUtil
