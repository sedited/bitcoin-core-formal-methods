namespace Bech32

def checksumSize : Nat := 6
def separator : UInt8 := 49

inductive Encoding where
  | invalid
  | bech32
  | bech32m
  deriving Repr, DecidableEq, BEq

inductive CharLimit where
  | bech32
  | silentPayments
  deriving Repr, DecidableEq, BEq

def CharLimit.toNat : CharLimit → Nat
  | .bech32 => 90
  | .silentPayments => 1023

structure DecodeResult where
  encoding : Encoding
  hrp : List UInt8
  data : List UInt8
  deriving Repr, DecidableEq, BEq

def DecodeResult.invalid : DecodeResult :=
  { encoding := .invalid, hrp := [], data := [] }

def charset : Array UInt8 :=
  #[113, 112, 122, 114, 121, 57, 120, 56,
    103, 102, 50, 116, 118, 100, 119, 48,
    115, 51, 106, 110, 53, 52, 107, 104,
    99, 101, 54, 109, 117, 97, 55, 108]

def charsetByte (v : UInt8) : UInt8 :=
  charset.getD v.toNat 0

def lowerCase (c : UInt8) : UInt8 :=
  if 65 ≤ c && c ≤ 90 then c - 65 + 97 else c

def charsetRevLower (c : UInt8) : Option UInt8 :=
  match c with
  | 113 => some 0
  | 112 => some 1
  | 122 => some 2
  | 114 => some 3
  | 121 => some 4
  | 57  => some 5
  | 120 => some 6
  | 56  => some 7
  | 103 => some 8
  | 102 => some 9
  | 50  => some 10
  | 116 => some 11
  | 118 => some 12
  | 100 => some 13
  | 119 => some 14
  | 48  => some 15
  | 115 => some 16
  | 51  => some 17
  | 106 => some 18
  | 110 => some 19
  | 53  => some 20
  | 52  => some 21
  | 107 => some 22
  | 104 => some 23
  | 99  => some 24
  | 101 => some 25
  | 54  => some 26
  | 109 => some 27
  | 117 => some 28
  | 97  => some 29
  | 55  => some 30
  | 108 => some 31
  | _   => none

def charsetRev (c : UInt8) : Option UInt8 :=
  charsetRevLower (lowerCase c)

def encodingConstant : Encoding → UInt32
  | .bech32  => 1
  | .bech32m => 0x2bc830a3
  | .invalid => 0

def polyModGen (c0 : UInt32) : UInt32 :=
  (if (c0 &&& 1) != 0 then 0x3b6a57b2 else 0) ^^^
  (if (c0 &&& 2) != 0 then 0x26508e6d else 0) ^^^
  (if (c0 &&& 4) != 0 then 0x1ea119fa else 0) ^^^
  (if (c0 &&& 8) != 0 then 0x3d4233dd else 0) ^^^
  (if (c0 &&& 16) != 0 then 0x2a1462b3 else 0)

def polyModStep (c : UInt32) (v : UInt8) : UInt32 :=
  (((c &&& 0x1ffffff) <<< 5) ^^^ v.toUInt32) ^^^ polyModGen (c >>> 25)

def polyModFrom (c : UInt32) (vs : List UInt8) : UInt32 :=
  vs.foldl polyModStep c

def polyMod (vs : List UInt8) : UInt32 :=
  polyModFrom 1 vs

def expandHRP (hrp : List UInt8) : List UInt8 :=
  hrp.map (fun (c : UInt8) => c >>> 5) ++ [0] ++ hrp.map (fun (c : UInt8) => c &&& 0x1f)

def preparePolynomialCoefficients (hrp : List UInt8) (values : List UInt8) : List UInt8 :=
  expandHRP hrp ++ values

def verifyChecksum (hrp : List UInt8) (values : List UInt8) : Encoding :=
  let check := polyMod (preparePolynomialCoefficients hrp values)
  if check == encodingConstant .bech32 then .bech32
  else if check == encodingConstant .bech32m then .bech32m
  else .invalid

def unpack30 (m : UInt32) : List UInt8 :=
  [ ((m >>> 25) &&& 31).toUInt8,
    ((m >>> 20) &&& 31).toUInt8,
    ((m >>> 15) &&& 31).toUInt8,
    ((m >>> 10) &&& 31).toUInt8,
    ((m >>> 5) &&& 31).toUInt8,
    (m &&& 31).toUInt8 ]

def createChecksum (encoding : Encoding) (hrp : List UInt8) (values : List UInt8) : List UInt8 :=
  let enc := preparePolynomialCoefficients hrp values ++ [0, 0, 0, 0, 0, 0]
  let mod := polyMod enc ^^^ encodingConstant encoding
  unpack30 mod

def checkCharactersAux : List UInt8 → Nat → Bool → Bool → List Nat → List Nat
  | [], _, _, _, errs => errs.reverse
  | c :: cs, idx, lower, upper, errs =>
    if 97 ≤ c && c ≤ 122 then
      if upper then checkCharactersAux cs (idx + 1) lower upper (idx :: errs)
      else checkCharactersAux cs (idx + 1) true upper errs
    else if 65 ≤ c && c ≤ 90 then
      if lower then checkCharactersAux cs (idx + 1) lower upper (idx :: errs)
      else checkCharactersAux cs (idx + 1) lower true errs
    else if c < 33 || c > 126 then
      checkCharactersAux cs (idx + 1) lower upper (idx :: errs)
    else
      checkCharactersAux cs (idx + 1) lower upper errs

def checkCharacters (str : List UInt8) : Bool × List Nat :=
  let errs := checkCharactersAux str 0 false false []
  (errs.isEmpty, errs)

def lastIndexOfAux (target : UInt8) : List UInt8 → Nat → Option Nat → Option Nat
  | [], _, acc => acc
  | c :: cs, idx, acc =>
    lastIndexOfAux target cs (idx + 1) (if c == target then some idx else acc)

def lastIndexOf (target : UInt8) (xs : List UInt8) : Option Nat :=
  lastIndexOfAux target xs 0 none

def decodeDataAux : List UInt8 → Nat → List UInt8 → Except Nat (List UInt8)
  | [], _, acc => .ok acc.reverse
  | c :: cs, idx, acc =>
    match charsetRev c with
    | some v => decodeDataAux cs (idx + 1) (v :: acc)
    | none => .error idx

def encode (encoding : Encoding) (hrp : List UInt8) (values : List UInt8) : List UInt8 :=
  hrp ++ [separator] ++ values.map charsetByte ++ (createChecksum encoding hrp values).map charsetByte

def decode (str : List UInt8) (limit : CharLimit := .bech32) : DecodeResult :=
  if !(checkCharacters str).1 then DecodeResult.invalid
  else if str.length > limit.toNat then DecodeResult.invalid
  else
    match lastIndexOf separator str with
    | none => DecodeResult.invalid
    | some pos =>
      if pos == 0 || pos + checksumSize ≥ str.length then DecodeResult.invalid
      else
        match decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
        | .error _ => DecodeResult.invalid
        | .ok values =>
          let hrp := (str.take pos).map lowerCase
          let result := verifyChecksum hrp values
          if result == .invalid then DecodeResult.invalid
          else { encoding := result, hrp := hrp, data := values.take (values.length - checksumSize) }

def gf32Loop : Nat → Nat → Nat → Array Nat → Array Int → Array Nat × Array Int
  | 0, _, _, exp, log => (exp, log)
  | rem + 1, i, v, exp, log =>
    let v1 := v <<< 1
    let v2 := if (v1 &&& 32) != 0 then v1 ^^^ 41 else v1
    gf32Loop rem (i + 1) v2 (exp.setIfInBounds i v2) (log.setIfInBounds v2 (Int.ofNat i))

def gf1024Loop (gf32Exp : Array Nat) (gf32Log : Array Int) :
    Nat → Nat → Nat → Array Nat → Array Int → Array Nat × Array Int
  | 0, _, _, exp, log => (exp, log)
  | rem + 1, i, v, exp, log =>
    let v0 := v &&& 31
    let v1 := v >>> 5
    let v0n :=
      if v1 != 0 then
        let l1 := (gf32Log.getD v1 0).toNat
        let l23 := (gf32Log.getD 23 0).toNat
        gf32Exp.getD ((l1 + l23) % 31) 0
      else 0
    let v1n :=
      (if v1 != 0 then
        let l1 := (gf32Log.getD v1 0).toNat
        let l9 := (gf32Log.getD 9 0).toNat
        gf32Exp.getD ((l1 + l9) % 31) 0
      else 0) ^^^ v0
    let vn := (v1n <<< 5) ||| v0n
    gf1024Loop gf32Exp gf32Log rem (i + 1) vn (exp.setIfInBounds i vn) (log.setIfInBounds vn (Int.ofNat i))

def generateGFTables : Array Nat × Array Int :=
  let gf32Exp0 := (Array.replicate 31 0).setIfInBounds 0 1
  let gf32Log0 := ((Array.replicate 32 0).setIfInBounds 0 (-1)).setIfInBounds 1 0
  let (gf32Exp, gf32Log) := gf32Loop 30 1 1 gf32Exp0 gf32Log0
  let gf1024Exp0 := (Array.replicate 1023 0).setIfInBounds 0 1
  let gf1024Log0 := ((Array.replicate 1024 0).setIfInBounds 0 (-1)).setIfInBounds 1 0
  gf1024Loop gf32Exp gf32Log 1022 1 1 gf1024Exp0 gf1024Log0

def gfTables : Array Nat × Array Int := generateGFTables
def gf1024Exp : Array Nat := gfTables.1
def gf1024Log : Array Int := gfTables.2

def syndromeConstAt (idx : Nat) : UInt32 :=
  let k := idx / 5 + 1
  let shift := idx % 5
  let b := (gf1024Log.getD (1 <<< shift) 0).toNat
  let c0 := gf1024Exp.getD ((997 * k + b) % 1023) 0
  let c1 := gf1024Exp.getD ((998 * k + b) % 1023) 0
  let c2 := gf1024Exp.getD ((999 * k + b) % 1023) 0
  ((c2 <<< 20) ||| (c1 <<< 10) ||| c0).toUInt32

def generateSyndromeConstants : Array UInt32 :=
  Array.ofFn (fun (i : Fin 25) => syndromeConstAt i.val)

def syndromeConsts : Array UInt32 := generateSyndromeConstants

def syndromeAux (residue : UInt32) : Nat → UInt32 → UInt32
  | 0, acc => acc
  | n + 1, acc =>
    let acc' := syndromeAux residue n acc
    if ((residue >>> (5 + n).toUInt32) &&& 1) != 0 then
      acc' ^^^ syndromeConsts.getD n 0
    else acc'

def syndrome (residue : UInt32) : UInt32 :=
  let low := residue &&& 0x1f
  let init := low ^^^ (low <<< 10) ^^^ (low <<< 20)
  syndromeAux residue 25 init

def searchTwoErrors (s0 s1 s2 : Nat) (l_s0 l_s1 : Int) (length strLen : Nat) : Nat → List Nat
  | 0 => []
  | rem + 1 =>
    let p1 := length - (rem + 1)
    let term1 := if s1 == 0 then 0 else gf1024Exp.getD ((l_s1.toNat + p1) % 1023) 0
    let s2_s1p1 := s2 ^^^ term1
    let found : Option (List Nat) :=
      if s2_s1p1 == 0 then none
      else
        let l_s2_s1p1 := gf1024Log.getD s2_s1p1 (-1)
        let term0 := if s0 == 0 then 0 else gf1024Exp.getD ((l_s0.toNat + p1) % 1023) 0
        let s1_s0p1 := s1 ^^^ term0
        if s1_s0p1 == 0 then none
        else
          let l_s1_s0p1 := gf1024Log.getD s1_s0p1 (-1)
          let p2 := ((l_s2_s1p1 - l_s1_s0p1 + 1023) % 1023).toNat
          if p2 ≥ length || p1 == p2 then none
          else
            let term0p2 := if s0 == 0 then 0 else gf1024Exp.getD ((l_s0.toNat + p2) % 1023) 0
            let s1_s0p2 := s1 ^^^ term0p2
            if s1_s0p2 == 0 then none
            else
              let l_s1_s0p2 := gf1024Log.getD s1_s0p2 (-1)
              let diffExp := (gf1024Exp.getD p1 0) ^^^ (gf1024Exp.getD p2 0)
              let inv_p1_p2 := 1023 - gf1024Log.getD diffExp (-1)
              let l_e2 := l_s1_s0p1 + inv_p1_p2 + 26 * Int.ofNat p2
              if l_e2 % 33 != 0 then none
              else
                let l_e1 := l_s1_s0p2 + inv_p1_p2 + 26 * Int.ofNat p1
                if l_e1 % 33 != 0 then none
                else if p1 > p2 then some [strLen - p1 - 1, strLen - p2 - 1]
                else some [strLen - p2 - 1, strLen - p1 - 1]
    match found with
    | some locs => locs
    | none => searchTwoErrors s0 s1 s2 l_s0 l_s1 length strLen rem

def locateForResidue (residue : UInt32) (length strLen : Nat) : List Nat :=
  let syn := syndrome residue
  let s0 := (syn &&& 0x3FF).toNat
  let s1 := ((syn >>> 10) &&& 0x3FF).toNat
  let s2 := (syn >>> 20).toNat
  let l_s0 := gf1024Log.getD s0 (-1)
  let l_s1 := gf1024Log.getD s1 (-1)
  let l_s2 := gf1024Log.getD s2 (-1)
  if l_s0 != -1 && l_s1 != -1 && l_s2 != -1 && (2 * l_s1 - l_s2 - l_s0 + 2046) % 1023 == 0 then
    let p1 := ((l_s1 - l_s0 + 1023) % 1023).toNat
    let l_e1 := l_s0 + 26 * Int.ofNat p1
    if p1 < length && l_e1 % 33 == 0 then [strLen - p1 - 1]
    else []
  else
    searchTwoErrors s0 s1 s2 l_s0 l_s1 length strLen length

def locateErrorsCombine (errs1 errs2 : List Nat) : String × List Nat :=
  let (locs, errEnc) : List Nat × Option Encoding :=
    if errs1.isEmpty then
      if errs2.isEmpty then ([], none)
      else (errs2, some .bech32m)
    else if !errs2.isEmpty && errs2.length < errs1.length then
      (errs2, some .bech32m)
    else
      (errs1, some .bech32)
  let msg :=
    match errEnc with
    | some .bech32m => "Invalid Bech32m checksum"
    | some .bech32  => "Invalid Bech32 checksum"
    | _             => "Invalid checksum"
  (msg, locs)

def locateErrorsData (pm : UInt32) (length strLen : Nat) : String × List Nat :=
  let res1 := pm ^^^ encodingConstant .bech32
  if res1 == 0 then ("", [])
  else
    let res2 := pm ^^^ encodingConstant .bech32m
    if res2 == 0 then ("", [])
    else
      locateErrorsCombine (locateForResidue res1 length strLen) (locateForResidue res2 length strLen)

def locateErrors (str : List UInt8) (limit : CharLimit := .bech32) : String × List Nat :=
  if str.length > limit.toNat then
    ("Bech32 string too long", [limit.toNat])
  else
    let (okChars, charErrs) := checkCharacters str
    if !okChars then
      ("Invalid character or mixed case", charErrs)
    else
      match lastIndexOf separator str with
      | none => ("Missing separator", [])
      | some pos =>
        if pos == 0 || pos + checksumSize ≥ str.length then
          ("Invalid separator position", [pos])
        else
          let hrp := (str.take pos).map lowerCase
          let length := str.length - 1 - pos
          match decodeDataAux (str.drop (pos + 1)) (pos + 1) [] with
          | .error idx => ("Invalid Base 32 character", [idx])
          | .ok values =>
            let enc := preparePolynomialCoefficients hrp values
            locateErrorsData (polyMod enc) length str.length

end Bech32
