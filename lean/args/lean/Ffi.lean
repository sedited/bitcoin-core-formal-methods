import BytesUtil
import Settings
import Config
import Args
import Common.Wire

open Wire
open BytesUtil
open SettingsModel
open ConfigModel
open ArgsModel

namespace Ffi

def readBytes (r : Rd) : Bytes × Rd := r.lenList

def writeBytes (w : Wr) (xs : Bytes) : Wr := w.lenList xs

def readBytesList (r : Rd) : List Bytes × Rd := r.list Rd.lenList

def writeBytesList (w : Wr) (xs : List Bytes) : Wr := w.list Wr.lenList xs

def readSettingsValAux (fuel : Nat) (r : Rd) : SettingsValue × Rd :=
  match fuel with
  | 0 => (.vnull, r)
  | fuel' + 1 =>
    let (tag, r1) := r.u8
    match tag with
    | 0 => (.vnull, r1)
    | 1 => (.vbool false, r1)
    | 2 => (.vbool true, r1)
    | 3 =>
      let (s, r2) := readBytes r1
      (.vstr s, r2)
    | 4 =>
      let (s, r2) := readBytes r1
      (.vnum s, r2)
    | 5 =>
      let (cnt, r2) := r1.u32
      let rec loop (k : Nat) (curR : Rd) (acc : List SettingsValue) : List SettingsValue × Rd :=
        match k with
        | 0 => (acc.reverse, curR)
        | k' + 1 =>
          let (v, nextR) := readSettingsValAux fuel' curR
          loop k' nextR (v :: acc)
      let (elems, r3) := loop cnt.toNat r2 []
      (.varr elems, r3)
    | 6 =>
      let (cnt, r2) := r1.u32
      let rec loopObj (k : Nat) (curR : Rd) (acc : List (Bytes × SettingsValue)) :
          List (Bytes × SettingsValue) × Rd :=
        match k with
        | 0 => (acc.reverse, curR)
        | k' + 1 =>
          let (key, rKey) := readBytes curR
          let (v, nextR) := readSettingsValAux fuel' rKey
          loopObj k' nextR ((key, v) :: acc)
      let (kvs, r3) := loopObj cnt.toNat r2 []
      (.vobj kvs, r3)
    | _ => (.vnull, r1)

def readSettingsVal (r : Rd) : SettingsValue × Rd :=
  readSettingsValAux 8 r

def writeSettingsVal (w : Wr) : SettingsValue → Wr
  | .vnull => w.u8 0
  | .vbool false => w.u8 1
  | .vbool true => w.u8 2
  | .vstr s => writeBytes (w.u8 3) s
  | .vnum s => writeBytes (w.u8 4) s
  | .varr elems =>
    let w1 := (w.u8 5).u32 (UInt32.ofNat elems.length)
    writeSettingsValList w1 elems
  | .vobj kvs =>
    let w1 := (w.u8 6).u32 (UInt32.ofNat kvs.length)
    writeSettingsKvList w1 kvs
where
  writeSettingsValList (w : Wr) : List SettingsValue → Wr
    | [] => w
    | v :: rest => writeSettingsValList (writeSettingsVal w v) rest
  writeSettingsKvList (w : Wr) : List (Bytes × SettingsValue) → Wr
    | [] => w
    | (k, v) :: rest => writeSettingsKvList (writeSettingsVal (writeBytes w k) v) rest

def readSettingsValList (r : Rd) : List SettingsValue × Rd := Id.run do
  let (cnt, r1) := r.u32
  let mut rCur := r1
  let mut acc : List SettingsValue := []
  for _ in [0:cnt.toNat] do
    let (v, rNext) := readSettingsVal rCur
    acc := acc ++ [v]
    rCur := rNext
  return (acc, rCur)

def readKvValMap (r : Rd) : List (Bytes × SettingsValue) × Rd := Id.run do
  let (cnt, r1) := r.u32
  let mut rCur := r1
  let mut m : List (Bytes × SettingsValue) := []
  for _ in [0:cnt.toNat] do
    let (k, r2) := readBytes rCur
    let (v, r3) := readSettingsVal r2
    m := assocSet k v m
    rCur := r3
  return (m, rCur)

def readKvListMap (r : Rd) : List (Bytes × List SettingsValue) × Rd := Id.run do
  let (cnt, r1) := r.u32
  let mut rCur := r1
  let mut m : List (Bytes × List SettingsValue) := []
  for _ in [0:cnt.toNat] do
    let (k, r2) := readBytes rCur
    let (vs, r3) := readSettingsValList r2
    m := assocSet k vs m
    rCur := r3
  return (m, rCur)

def readRoConfig (r : Rd) : List (Bytes × List (Bytes × List SettingsValue)) × Rd := Id.run do
  let (cnt, r1) := r.u32
  let mut rCur := r1
  let mut m : List (Bytes × List (Bytes × List SettingsValue)) := []
  for _ in [0:cnt.toNat] do
    let (sec, r2) := readBytes rCur
    let (sub, r3) := readKvListMap r2
    m := assocSet sec sub m
    rCur := r3
  return (m, rCur)

def readSettingsStruct (r : Rd) : Settings × Rd :=
  let (forced, r1) := readKvValMap r
  let (cli, r2) := readKvListMap r1
  let (rw, r3) := readKvValMap r2
  let (ro, r4) := readRoConfig r3
  ({ forcedSettings := forced, commandLineOptions := cli, rwSettings := rw, roConfig := ro }, r4)

def readAvailableArgs (r : Rd) : ArgsManager × Rd := Id.run do
  let (hasDef, r1) := r.bool
  let (defFlags, r2) := r1.u32
  let (cnt, r3) := r2.u32
  let mut mgr : ArgsManager := { defaultFlags := if hasDef then some defFlags else none }
  let mut rCur := r3
  for _ in [0:cnt.toNat] do
    let (name, rN) := readBytes rCur
    let (flags, rF) := rN.u32
    mgr := mgr.addArg name flags
    rCur := rF
  return (mgr, rCur)

def writeSectionInfos (w : Wr) (secs : List SectionInfo) : Wr :=
  let w1 := w.u32 (UInt32.ofNat secs.length)
  secs.foldl (fun acc si => (writeBytes (writeBytes acc si.name) si.file).u32 (UInt32.ofNat si.line)) w1

def writeOptBytes (w : Wr) : Option Bytes → Wr
  | none => w.u8 0
  | some bs => writeBytes (w.u8 1) bs

def writeOptBool (w : Wr) : Option Bool → Wr
  | none => w.u8 0
  | some false => w.u8 1
  | some true => w.u8 2

def writeOptInt64 (w : Wr) : Option Int → Wr
  | none => w.u8 0
  | some x => (w.u8 1).i64 x

def isStringOrBoolVal : SettingsValue → Bool
  | .vbool _ => true
  | .vstr _ => true
  | _ => false

def isChainNetFlagValid (mgr : ArgsManager) (arg : Bytes) : Bool :=
  let v := SettingsModel.getSetting mgr.settings [] (settingName arg) false false true
  match v with
  | .vnull => true
  | .vbool _ => true
  | .vstr _ => true
  | _ => false

def isChainArgValid (mgr : ArgsManager) : Bool :=
  let v := mgr.getSetting (ascii "-chain")
  let chainOk := match v with
    | .vnull => true
    | .vbool _ => true
    | .vstr _ => true
    | .vnum _ => true
    | _ => false
  chainOk &&
  isChainNetFlagValid mgr (ascii "-regtest") &&
  isChainNetFlagValid mgr (ascii "-signet") &&
  isChainNetFlagValid mgr (ascii "-testnet") &&
  isChainNetFlagValid mgr (ascii "-testnet4")

def writeQueries (w : Wr) (mgr : ArgsManager) (queries : List Bytes) : Wr := Id.run do
  let mut out := w
  for q in queries do
    out := writeSettingsVal out (mgr.getSetting q)
    out := writeOptBytes out (mgr.getArg q)
    out := writeOptBool out (mgr.getBoolArg q)
    out := writeOptInt64 out (mgr.getIntArg q)
    let slist := mgr.getSettingsList q
    if slist.all isStringOrBoolVal then
      out := writeBytesList (out.u8 1) (mgr.getArgs q)
    else
      out := out.u8 0
    out := out.bool (mgr.isArgSet q)
    out := out.bool (mgr.isArgNegated q)
    out := writeSettingsVal out (mgr.getPersistentSetting (settingName q))
  if isChainArgValid mgr then
    out := writeOptBytes out mgr.getChainTypeString
    out := match mgr.getChainType with
      | none => out.u8 0
      | some .main => out.u8 1
      | some .testnet => out.u8 2
      | some .signet => out.u8 3
      | some .regtest => out.u8 4
      | some .testnet4 => out.u8 5
  else
    out := (out.u8 0).u8 0
  out := writeSectionInfos out mgr.getUnrecognizedSections
  let unsuit := mgr.getUnsuitableSectionOnlyArgs
  out := writeBytesList out unsuit
  return out

def doConfigParse (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (cal, r) := r.u8
  let (mgr0, r) := readAvailableArgs r
  let (confText, r) := readBytes r
  let (filepath, r) := readBytes r
  let (ignoreInvalid, r) := r.bool
  let (network, r) := readBytes r
  let (queries, _) := readBytesList r
  let mgr1 := if cal == 1 then mgr0 else mgr0.selectConfigNetwork network
  let (ok, mgr2) := mgr1.readConfigStream confText filepath ignoreInvalid
  let mut w := Wr.mk ByteArray.empty
  w := w.bool ok
  w := writeSectionInfos w mgr2.configSections
  w := writeQueries w mgr2 queries
  return w

def doSettingsMerge (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (cal, r) := r.u8
  let (settings, r) := readSettingsStruct r
  let (sec, r) := readBytes r
  let (name, r) := readBytes r
  let (ignDef, r) := r.bool
  let (ignNonp, r) := r.bool
  let (getChain, r) := r.bool
  let (jsonIn, r) := readBytes r
  let (writeMap, _) := readKvValMap r
  let effChain := if cal == 2 then !getChain else getChain
  let v := SettingsModel.getSetting settings sec name ignDef ignNonp effChain
  let lst := SettingsModel.getSettingsList settings sec name ignDef
  let onlyDef := SettingsModel.onlyHasDefaultSectionSetting settings sec name
  let readRes := SettingsModel.readSettings jsonIn
  let written := SettingsModel.writeSettings writeMap
  let mut w := Wr.mk ByteArray.empty
  w := writeSettingsVal w v
  w := w.u32 (UInt32.ofNat lst.length)
  for item in lst do
    w := writeSettingsVal w item
  w := w.bool onlyDef
  match readRes with
  | none => w := w.u8 0
  | some kvs =>
    w := (w.u8 1).u32 (UInt32.ofNat kvs.length)
    for (k, val) in kvs do
      w := writeSettingsVal (writeBytes w k) val
  w := writeBytes w written
  return w

def doCliParse (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (cal, r) := r.u8
  let (mgr0, r) := readAvailableArgs r
  let (argv, r) := readBytesList r
  let (network, r) := readBytes r
  let (softKey, r) := readBytes r
  let (softVal, r) := readBytes r
  let (forceKey, r) := readBytes r
  let (forceVal, r) := readBytes r
  let (queries, _) := readBytesList r
  let mgr1 := mgr0.selectConfigNetwork network
  let (ok, mgr2) := mgr1.parseParameters argv
  let (softOk, mgr3) :=
    if ok && !softKey.isEmpty then
      if cal == 3 then (true, mgr2.forceSetArg softKey softVal)
      else mgr2.softSetArg softKey softVal
    else (false, mgr2)
  let mgr4 := if ok && !forceKey.isEmpty then mgr3.forceSetArg forceKey forceVal else mgr3
  let mut w := Wr.mk ByteArray.empty
  w := w.bool ok
  w := w.bool softOk
  w := writeQueries w mgr4 queries
  return w

def doPrecedence (rec : ByteArray) : Wr := Id.run do
  let r := Rd.mk rec 0
  let (cal, r) := r.u8
  let (mgr0, r) := readAvailableArgs r
  let (confText, r) := readBytes r
  let (rwJson, r) := readBytes r
  let (argv, r) := readBytesList r
  let (forcedMap, r) := readKvValMap r
  let (network, r) := readBytes r
  let (queries, _) := readBytesList r
  let mgr1 := mgr0.selectConfigNetwork network
  let (confOk, mgr2) := mgr1.readConfigStream confText (ascii "bitcoin.conf") false
  let rwOpt := SettingsModel.readSettings rwJson
  let mgr3 :=
    if cal == 4 then mgr2
    else
      match rwOpt with
      | some rwMap => { mgr2 with settings := { mgr2.settings with rwSettings := rwMap } }
      | none => mgr2
  let (cliOk, mgr4) := mgr3.parseParameters argv
  let mgr5 := { mgr4 with settings := { mgr4.settings with forcedSettings := forcedMap } }
  let mut w := Wr.mk ByteArray.empty
  w := w.bool confOk
  w := w.bool rwOpt.isSome
  w := w.bool cliOk
  w := writeQueries w mgr5 queries
  return w

@[export lean_args_config_parse]
def leanArgsConfigParse (rec : ByteArray) : ByteArray :=
  (doConfigParse rec).b

@[export lean_args_settings_merge]
def leanArgsSettingsMerge (rec : ByteArray) : ByteArray :=
  (doSettingsMerge rec).b

@[export lean_args_cli_parse]
def leanArgsCliParse (rec : ByteArray) : ByteArray :=
  (doCliParse rec).b

@[export lean_args_precedence]
def leanArgsPrecedence (rec : ByteArray) : ByteArray :=
  (doPrecedence rec).b

end Ffi
