import BytesUtil

open BytesUtil

namespace SettingsModel

inductive SettingsValue where
  | vnull
  | vbool (b : Bool)
  | vstr (s : Bytes)
  | vnum (s : Bytes)
  | varr (elems : List SettingsValue)
  | vobj (kvs : List (Bytes × SettingsValue))
  deriving Repr, Inhabited

def settingsValueEq : SettingsValue → SettingsValue → Bool
  | .vnull, .vnull => true
  | .vbool a, .vbool b => a == b
  | .vstr a, .vstr b => a == b
  | .vnum a, .vnum b => a == b
  | .varr xs, .varr ys => settingsValueListEq xs ys
  | .vobj xs, .vobj ys => settingsValueKvsEq xs ys
  | _, _ => false
where
  settingsValueListEq : List SettingsValue → List SettingsValue → Bool
    | [], [] => true
    | x :: xs, y :: ys => settingsValueEq x y && settingsValueListEq xs ys
    | _, _ => false
  settingsValueKvsEq : List (Bytes × SettingsValue) → List (Bytes × SettingsValue) → Bool
    | [], [] => true
    | (k1, v1) :: xs, (k2, v2) :: ys => k1 == k2 && settingsValueEq v1 v2 && settingsValueKvsEq xs ys
    | _, _ => false

instance : BEq SettingsValue where
  beq := settingsValueEq

def SettingsValue.isNull : SettingsValue → Bool
  | .vnull => true
  | _ => false

def SettingsValue.isFalse : SettingsValue → Bool
  | .vbool false => true
  | _ => false

def SettingsValue.isObject : SettingsValue → Bool
  | .vobj _ => true
  | _ => false

namespace SettingsSpan

def lastNegated (xs : List SettingsValue) : Bool :=
  match xs.getLast? with
  | some (.vbool false) => true
  | _ => false

def empty (xs : List SettingsValue) : Bool :=
  xs.isEmpty || lastNegated xs

def negatedAux (idx : Nat) (best : Nat) : List SettingsValue → Nat
  | [] => best
  | v :: rest =>
    let best' := if v.isFalse then idx + 1 else best
    negatedAux (idx + 1) best' rest

def negated (xs : List SettingsValue) : Nat :=
  negatedAux 0 0 xs

def active (xs : List SettingsValue) : List SettingsValue :=
  xs.drop (negated xs)

end SettingsSpan

inductive Source where
  | forced
  | commandLine
  | rwSettings
  | configFileNetworkSection
  | configFileDefaultSection
  deriving DecidableEq, BEq, Repr

structure Settings where
  forcedSettings : List (Bytes × SettingsValue) := []
  commandLineOptions : List (Bytes × List SettingsValue) := []
  rwSettings : List (Bytes × SettingsValue) := []
  roConfig : List (Bytes × List (Bytes × List SettingsValue)) := []
  deriving Repr

def mergeSettings {α : Type} (settings : Settings) (sectionName name : Bytes) (init : α)
    (fn : α → List SettingsValue → Source → α) : α :=
  let s1 :=
    match assocFind name settings.forcedSettings with
    | some v => fn init [v] .forced
    | none => init
  let s2 :=
    match assocFind name settings.commandLineOptions with
    | some vs => fn s1 vs .commandLine
    | none => s1
  let s3 :=
    match assocFind name settings.rwSettings with
    | some v => fn s2 [v] .rwSettings
    | none => s2
  let s4 :=
    if !sectionName.isEmpty then
      match assocFind sectionName settings.roConfig with
      | some secMap =>
        match assocFind name secMap with
        | some vs => fn s3 vs .configFileNetworkSection
        | none => s3
      | none => s3
    else s3
  match assocFind [] settings.roConfig with
  | some defMap =>
    match assocFind name defMap with
    | some vs => fn s4 vs .configFileDefaultSection
    | none => s4
  | none => s4

def getSetting (settings : Settings) (sectionName name : Bytes)
    (ignoreDefaultSectionConfig ignoreNonpersistent getChainType : Bool) : SettingsValue :=
  let (result, _) :=
    mergeSettings settings sectionName name (SettingsValue.vnull, false) fun (res, done) span source =>
      let neverIgnoreNegated := SettingsSpan.lastNegated span
      let reversePrecedence :=
        (source == .configFileNetworkSection || source == .configFileDefaultSection) && !getChainType
      let skipNegatedCommandLine := getChainType
      if done then (res, true)
      else if ignoreDefaultSectionConfig && source == .configFileDefaultSection && !neverIgnoreNegated then
        (res, false)
      else if ignoreNonpersistent && (source == .commandLine || source == .forced) then
        (res, false)
      else if skipNegatedCommandLine && SettingsSpan.lastNegated span then
        (res, false)
      else if !(SettingsSpan.empty span) then
        let act := SettingsSpan.active span
        let chosen :=
          if reversePrecedence then act.headD .vnull
          else act.getLastD .vnull
        (chosen, true)
      else if SettingsSpan.lastNegated span then
        (.vbool false, true)
      else
        (res, false)
  result

def getSettingsList (settings : Settings) (sectionName name : Bytes)
    (ignoreDefaultSectionConfig : Bool) : List SettingsValue :=
  let (result, _, _) :=
    mergeSettings settings sectionName name ([], false, false) fun (res, done, prevNegEmpty) span source =>
      let addZombieConfigValues :=
        (source == .configFileNetworkSection || source == .configFileDefaultSection) && !prevNegEmpty
      if ignoreDefaultSectionConfig && source == .configFileDefaultSection then
        (res, done, prevNegEmpty)
      else
        let res' :=
          if !done || addZombieConfigValues then
            res ++ (SettingsSpan.active span).flatMap fun v =>
              match v with
              | .varr elems => elems
              | other => [other]
          else res
        let done' := done || (SettingsSpan.negated span > 0) || (source == .forced)
        let prevNegEmpty' := prevNegEmpty || (SettingsSpan.lastNegated span && res'.isEmpty)
        (res', done', prevNegEmpty')
  result

def onlyHasDefaultSectionSetting (settings : Settings) (sectionName name : Bytes) : Bool :=
  let (hasDefault, hasOther) :=
    mergeSettings settings sectionName name (false, false) fun (hd, ho) span source =>
      if SettingsSpan.empty span then (hd, ho)
      else if source == .configFileDefaultSection then (true, ho)
      else (hd, true)
  hasDefault && !hasOther

def settingsWarnMsgKey : Bytes := ascii "_warning_"

def settingsWarnMsgValue : Bytes :=
  ascii "This file is automatically generated and updated by Bitcoin Core. Please do not edit this file while the node is running, as any changes might be ignored or overwritten."

def hexDigitLower (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (0x30 + n)
  else UInt8.ofNat (0x61 + n - 10)

def hexVal (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b && b ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else if 0x41 ≤ b && b ≤ 0x46 then some (b.toNat - 0x41 + 10)
  else none

def encodeUtf8Codepoint (cp : Nat) : Bytes :=
  if cp < 0x80 then
    [UInt8.ofNat cp]
  else if cp < 0x800 then
    [UInt8.ofNat (0xc0 + cp / 64), UInt8.ofNat (0x80 + cp % 64)]
  else if cp < 0x10000 then
    [UInt8.ofNat (0xe0 + cp / 4096), UInt8.ofNat (0x80 + (cp / 64) % 64), UInt8.ofNat (0x80 + cp % 64)]
  else
    [UInt8.ofNat (0xf0 + cp / 262144), UInt8.ofNat (0x80 + (cp / 4096) % 64),
     UInt8.ofNat (0x80 + (cp / 64) % 64), UInt8.ofNat (0x80 + cp % 64)]

def jsonEscapeByte (b : UInt8) : Bytes :=
  if b == 0x22 then [0x5c, 0x22]
  else if b == 0x5c then [0x5c, 0x5c]
  else if b == 0x08 then [0x5c, 0x62]
  else if b == 0x0c then [0x5c, 0x66]
  else if b == 0x0a then [0x5c, 0x6e]
  else if b == 0x0d then [0x5c, 0x72]
  else if b == 0x09 then [0x5c, 0x74]
  else if b < 0x20 || b == 0x7f then
    [0x5c, 0x75, 0x30, 0x30, hexDigitLower (b.toNat / 16), hexDigitLower (b.toNat % 16)]
  else [b]

def jsonEscape (xs : Bytes) : Bytes :=
  xs.flatMap jsonEscapeByte

def indentBytes (prettyIndent indentLevel : Nat) : Bytes :=
  List.replicate (prettyIndent * indentLevel) 0x20

def writeJsonAux (prettyIndent indentLevel : Nat) : SettingsValue → Bytes
  | .vnull => ascii "null"
  | .vbool true => ascii "true"
  | .vbool false => ascii "false"
  | .vnum s => s
  | .vstr s => [0x22] ++ jsonEscape s ++ [0x22]
  | .varr elems =>
    let modIndent := if indentLevel == 0 then 1 else indentLevel
    let openB := if prettyIndent > 0 then [0x5b, 0x0a] else [0x5b]
    let closeB := (if prettyIndent > 0 then indentBytes prettyIndent (modIndent - 1) else []) ++ [0x5d]
    openB ++ writeJsonArrayElems prettyIndent modIndent elems ++ closeB
  | .vobj kvs =>
    let modIndent := if indentLevel == 0 then 1 else indentLevel
    let openB := if prettyIndent > 0 then [0x7b, 0x0a] else [0x7b]
    let closeB := (if prettyIndent > 0 then indentBytes prettyIndent (modIndent - 1) else []) ++ [0x7d]
    openB ++ writeJsonObjElems prettyIndent modIndent kvs ++ closeB
where
  writeJsonArrayElems (prettyIndent modIndent : Nat) : List SettingsValue → Bytes
    | [] => []
    | [v] =>
      let ind := if prettyIndent > 0 then indentBytes prettyIndent modIndent else []
      let nl := if prettyIndent > 0 then [0x0a] else []
      ind ++ writeJsonAux prettyIndent (modIndent + 1) v ++ nl
    | v :: rest =>
      let ind := if prettyIndent > 0 then indentBytes prettyIndent modIndent else []
      let nl := if prettyIndent > 0 then [0x0a] else []
      ind ++ writeJsonAux prettyIndent (modIndent + 1) v ++ [0x2c] ++ nl ++
        writeJsonArrayElems prettyIndent modIndent rest
  writeJsonObjElems (prettyIndent modIndent : Nat) : List (Bytes × SettingsValue) → Bytes
    | [] => []
    | [(k, v)] =>
      let ind := if prettyIndent > 0 then indentBytes prettyIndent modIndent else []
      let sep := if prettyIndent > 0 then [0x3a, 0x20] else [0x3a]
      let nl := if prettyIndent > 0 then [0x0a] else []
      ind ++ [0x22] ++ jsonEscape k ++ [0x22] ++ sep ++ writeJsonAux prettyIndent (modIndent + 1) v ++ nl
    | (k, v) :: rest =>
      let ind := if prettyIndent > 0 then indentBytes prettyIndent modIndent else []
      let sep := if prettyIndent > 0 then [0x3a, 0x20] else [0x3a]
      let nl := if prettyIndent > 0 then [0x0a] else []
      ind ++ [0x22] ++ jsonEscape k ++ [0x22] ++ sep ++ writeJsonAux prettyIndent (modIndent + 1) v ++ [0x2c] ++ nl ++
        writeJsonObjElems prettyIndent modIndent rest

inductive JsonTok where
  | objOpen
  | objClose
  | arrOpen
  | arrClose
  | colon
  | comma
  | kwNull
  | kwTrue
  | kwFalse
  | num (s : Bytes)
  | str (s : Bytes)
  deriving DecidableEq, BEq, Repr

def takeDigitsTail (acc : Bytes) : Bytes → Bytes × Bytes
  | [] => (acc.reverse, [])
  | b :: rest =>
    if isDigitByte b then takeDigitsTail (b :: acc) rest
    else (acc.reverse, b :: rest)

def lexJsonNumber (xs : Bytes) : Option (Bytes × Bytes) :=
  let (signB, r0) : Bytes × Bytes :=
    match xs with
    | 0x2d :: rest => ([0x2d], rest)
    | other => ([], other)
  match r0 with
  | [] => none
  | d0 :: r1 =>
    if !isDigitByte d0 then none
    else if d0 == 0x30 && match r1 with | d1 :: _ => isDigitByte d1 | [] => false then none
    else
      let (moreInt, r2) := takeDigitsTail [] r1
      let intPart := signB ++ (d0 :: moreInt)
      let fracRes : Option (Bytes × Bytes) :=
        match r2 with
        | 0x2e :: d :: r3 =>
          if isDigitByte d then
            let (fd, r4) := takeDigitsTail [] r3
            some ([0x2e, d] ++ fd, r4)
          else none
        | 0x2e :: [] => none
        | other => some ([], other)
      match fracRes with
      | none => none
      | some (fracPart, r5) =>
        let expRes : Option (Bytes × Bytes) :=
          match r5 with
          | e :: r6 =>
            if e == 0x65 || e == 0x45 then
              let (es, r7) :=
                match r6 with
                | s :: r8 => if s == 0x2b || s == 0x2d then ([s], r8) else ([], s :: r8)
                | [] => ([], [])
              match r7 with
              | d :: r9 =>
                if isDigitByte d then
                  let (ed, r10) := takeDigitsTail [] r9
                  some ([e] ++ es ++ (d :: ed), r10)
                else none
              | [] => none
            else some ([], e :: r6)
          | [] => some ([], [])
        match expRes with
        | none => none
        | some (expPart, r11) => some (intPart ++ fracPart ++ expPart, r11)

def lexJsonStringAux (acc : Bytes) (surrogate : Option Nat) : Bytes → Option (Bytes × Bytes)
  | [] => none
  | 0x22 :: rest =>
    match surrogate with
    | some _ => none
    | none => some (acc.reverse, rest)
  | 0x5c :: rest =>
    match rest with
    | [] => none
    | 0x22 :: r => if surrogate.isSome then none else lexJsonStringAux (0x22 :: acc) none r
    | 0x5c :: r => if surrogate.isSome then none else lexJsonStringAux (0x5c :: acc) none r
    | 0x2f :: r => if surrogate.isSome then none else lexJsonStringAux (0x2f :: acc) none r
    | 0x62 :: r => if surrogate.isSome then none else lexJsonStringAux (0x08 :: acc) none r
    | 0x66 :: r => if surrogate.isSome then none else lexJsonStringAux (0x0c :: acc) none r
    | 0x6e :: r => if surrogate.isSome then none else lexJsonStringAux (0x0a :: acc) none r
    | 0x72 :: r => if surrogate.isSome then none else lexJsonStringAux (0x0d :: acc) none r
    | 0x74 :: r => if surrogate.isSome then none else lexJsonStringAux (0x09 :: acc) none r
    | 0x75 :: h1 :: h2 :: h3 :: h4 :: r =>
      match hexVal h1, hexVal h2, hexVal h3, hexVal h4 with
      | some a, some b, some c, some d =>
        let cp := a * 4096 + b * 256 + c * 16 + d
        if 0xd800 ≤ cp && cp ≤ 0xdbff then
          if surrogate.isSome then none
          else lexJsonStringAux acc (some cp) r
        else if 0xdc00 ≤ cp && cp ≤ 0xdfff then
          match surrogate with
          | some hi =>
            let full := 0x10000 + ((hi - 0xd800) * 1024) + (cp - 0xdc00)
            lexJsonStringAux ((encodeUtf8Codepoint full).reverse ++ acc) none r
          | none => none
        else
          if surrogate.isSome then none
          else lexJsonStringAux ((encodeUtf8Codepoint cp).reverse ++ acc) none r
      | _, _, _, _ => none
    | _ => none
  | b :: rest =>
    if b < 0x20 || surrogate.isSome then none
    else lexJsonStringAux (b :: acc) none rest

def lexJsonAux (fuel : Nat) (acc : List JsonTok) (xs : Bytes) : Option (List JsonTok) :=
  match fuel with
  | 0 => if (trimLeftBy isJsonSpaceByte xs).isEmpty then some acc.reverse else none
  | fuel' + 1 =>
    match trimLeftBy isJsonSpaceByte xs with
    | [] => some acc.reverse
    | 0x7b :: rest => lexJsonAux fuel' (.objOpen :: acc) rest
    | 0x7d :: rest => lexJsonAux fuel' (.objClose :: acc) rest
    | 0x5b :: rest => lexJsonAux fuel' (.arrOpen :: acc) rest
    | 0x5d :: rest => lexJsonAux fuel' (.arrClose :: acc) rest
    | 0x3a :: rest => lexJsonAux fuel' (.colon :: acc) rest
    | 0x2c :: rest => lexJsonAux fuel' (.comma :: acc) rest
    | 0x6e :: 0x75 :: 0x6c :: 0x6c :: rest => lexJsonAux fuel' (.kwNull :: acc) rest
    | 0x74 :: 0x72 :: 0x75 :: 0x65 :: rest => lexJsonAux fuel' (.kwTrue :: acc) rest
    | 0x66 :: 0x61 :: 0x6c :: 0x73 :: 0x65 :: rest => lexJsonAux fuel' (.kwFalse :: acc) rest
    | 0x22 :: rest =>
      match lexJsonStringAux [] none rest with
      | some (s, r) => lexJsonAux fuel' (.str s :: acc) r
      | none => none
    | b :: rest =>
      if b == 0x2d || isDigitByte b then
        match lexJsonNumber (b :: rest) with
        | some (ns, r) => lexJsonAux fuel' (.num ns :: acc) r
        | none => none
      else none

def lexJson (xs : Bytes) : Option (List JsonTok) :=
  lexJsonAux (xs.length + 1) [] xs

def maxJsonDepth : Nat := 512

inductive JsonParseState where
  | val
  | arr (acc : List SettingsValue)
  | obj (acc : List (Bytes × SettingsValue))

def parseJsonStep (fuel depth : Nat) (st : JsonParseState) (toks : List JsonTok) :
    Option (SettingsValue × List JsonTok) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match st with
    | .val =>
      match toks with
      | .kwNull :: rest => some (.vnull, rest)
      | .kwTrue :: rest => some (.vbool true, rest)
      | .kwFalse :: rest => some (.vbool false, rest)
      | .num s :: rest => some (.vnum s, rest)
      | .str s :: rest => some (.vstr s, rest)
      | .arrOpen :: rest =>
        if depth + 1 > maxJsonDepth then none
        else
          match rest with
          | .arrClose :: r => some (.varr [], r)
          | _ => parseJsonStep fuel' (depth + 1) (.arr []) rest
      | .objOpen :: rest =>
        if depth + 1 > maxJsonDepth then none
        else
          match rest with
          | .objClose :: r => some (.vobj [], r)
          | _ => parseJsonStep fuel' (depth + 1) (.obj []) rest
      | _ => none
    | .arr acc =>
      match parseJsonStep fuel' depth .val toks with
      | none => none
      | some (v, rest) =>
        match rest with
        | .arrClose :: r => some (.varr (acc ++ [v]), r)
        | .comma :: r => parseJsonStep fuel' depth (.arr (acc ++ [v])) r
        | _ => none
    | .obj acc =>
      match toks with
      | .str k :: .colon :: rest =>
        match parseJsonStep fuel' depth .val rest with
        | none => none
        | some (v, r1) =>
          match r1 with
          | .objClose :: r2 => some (.vobj (acc ++ [(k, v)]), r2)
          | .comma :: r2 => parseJsonStep fuel' depth (.obj (acc ++ [(k, v)])) r2
          | _ => none
      | _ => none

def parseJson (xs : Bytes) : Option SettingsValue :=
  match lexJson xs with
  | none => none
  | some toks =>
    match parseJsonStep (toks.length + 1) 0 .val toks with
    | some (v, []) => some v
    | _ => none

def insertUniqueSettings (acc : List (Bytes × SettingsValue)) :
    List (Bytes × SettingsValue) → Option (List (Bytes × SettingsValue))
  | [] => some acc
  | (k, v) :: rest =>
    match assocFind k acc with
    | some _ => none
    | none => insertUniqueSettings (assocSet k v acc) rest

def readSettings (jsonBytes : Bytes) : Option (List (Bytes × SettingsValue)) :=
  match parseJson jsonBytes with
  | some (.vobj kvs) =>
    match insertUniqueSettings [] kvs with
    | some m => some (assocErase settingsWarnMsgKey m)
    | none => none
  | _ => none

def writeSettings (values : List (Bytes × SettingsValue)) : Bytes :=
  let obj := SettingsValue.vobj ((settingsWarnMsgKey, .vstr settingsWarnMsgValue) :: values)
  writeJsonAux 4 1 obj ++ [0x0a]

end SettingsModel
