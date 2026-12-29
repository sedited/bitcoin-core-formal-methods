import BytesUtil
import Settings
import Config

open BytesUtil
open SettingsModel
open ConfigModel

namespace ArgsModel

namespace Flags
def allowAny : UInt32 := 0x01
def disallowNegation : UInt32 := 0x20
def disallowElision : UInt32 := 0x40
def networkOnly : UInt32 := 0x200
def command : UInt32 := 0x800
end Flags

inductive ChainType where
  | main
  | testnet
  | signet
  | regtest
  | testnet4
  deriving DecidableEq, BEq, Repr

def chainTypeToBytes : ChainType → Bytes
  | .main => ascii "main"
  | .testnet => ascii "test"
  | .signet => ascii "signet"
  | .regtest => ascii "regtest"
  | .testnet4 => ascii "testnet4"

def chainTypeFromBytes (s : Bytes) : Option ChainType :=
  if s == ascii "main" then some .main
  else if s == ascii "test" then some .testnet
  else if s == ascii "testnet4" then some .testnet4
  else if s == ascii "signet" then some .signet
  else if s == ascii "regtest" then some .regtest
  else none

inductive ChainResult where
  | known (c : ChainType)
  | unknown (name : Bytes)
  | conflict
  deriving DecidableEq, BEq, Repr

structure KeyInfo where
  name : Bytes
  sectionName : Bytes
  negated : Bool
  deriving DecidableEq, BEq, Repr

def interpretBool (strValue : Bytes) : Bool :=
  if strValue.isEmpty then true
  else localeIndependentAtoiInt32 strValue != 0

def settingName (arg : Bytes) : Bytes :=
  match arg with
  | 0x2d :: rest => rest
  | other => other

def interpretKey (key : Bytes) : KeyInfo :=
  let (sec, rest) :=
    match findFirstByte 0x2e key with
    | some idx => (key.take idx, key.drop (idx + 1))
    | none => ([], key)
  match rest with
  | 0x6e :: 0x6f :: tail => { name := tail, sectionName := sec, negated := true }
  | other => { name := other, sectionName := sec, negated := false }

def interpretValue (key : KeyInfo) (value : Option Bytes) (flags : UInt32) : Option SettingsValue :=
  if key.negated then
    if (flags &&& Flags.disallowNegation) != 0 then none
    else
      match value with
      | some v => if !interpretBool v then some (.vbool true) else some (.vbool false)
      | none => some (.vbool false)
  else
    match value with
    | none =>
      if (flags &&& Flags.disallowElision) != 0 then none
      else some (.vstr [])
    | some v => some (.vstr v)

def settingToString (value : SettingsValue) : Option Bytes :=
  match value with
  | .vnull => none
  | .vbool false => some [0x30]
  | .vbool true => some [0x31]
  | .vnum s => some s
  | .vstr s => some s
  | _ => none

def settingToBool (value : SettingsValue) : Option Bool :=
  match value with
  | .vnull => none
  | .vbool b => some b
  | .vstr s => some (interpretBool s)
  | _ => none

def settingTo (value : SettingsValue) : Option Int :=
  match value with
  | .vnull => none
  | .vbool false => some 0
  | .vbool true => some 1
  | .vnum s => parseStrictInt64 s
  | .vstr s => some (localeIndependentAtoiInt64 s)
  | _ => none

structure ArgsManager where
  settings : Settings := {}
  command : List Bytes := []
  network : Bytes := []
  networkOnlyArgs : List Bytes := []
  availableArgs : List (Bytes × UInt32) := []
  defaultFlags : Option UInt32 := none
  acceptAnyCommand : Bool := true
  configSections : List SectionInfo := []
  deriving Repr

namespace ArgsManager

def getArgFlags (mgr : ArgsManager) (name : Bytes) : Option UInt32 :=
  match assocFind name mgr.availableArgs with
  | some f => some f
  | none => mgr.defaultFlags

def setDefaultFlags (mgr : ArgsManager) (flags : Option UInt32) : ArgsManager :=
  { mgr with defaultFlags := flags }

def insertSortedBytes (x : Bytes) : List Bytes → List Bytes
  | [] => [x]
  | y :: rest =>
    if x == y then y :: rest
    else if bytesLt x y then x :: y :: rest
    else y :: insertSortedBytes x rest

def addArg (mgr : ArgsManager) (name : Bytes) (flags : UInt32) : ArgsManager :=
  let argName :=
    match findFirstByte 0x3d name with
    | some idx => name.take idx
    | none => name
  let avail' := assocSet argName flags mgr.availableArgs
  let netOnly' :=
    if (flags &&& Flags.networkOnly) != 0 then
      insertSortedBytes argName mgr.networkOnlyArgs
    else mgr.networkOnlyArgs
  { mgr with availableArgs := avail', networkOnlyArgs := netOnly' }

def selectConfigNetwork (mgr : ArgsManager) (network : Bytes) : ArgsManager :=
  { mgr with network := network }

def useDefaultSection (mgr : ArgsManager) (arg : Bytes) : Bool :=
  mgr.network == chainTypeToBytes .main || !mgr.networkOnlyArgs.contains arg

def getSetting (mgr : ArgsManager) (arg : Bytes) : SettingsValue :=
  SettingsModel.getSetting mgr.settings mgr.network (settingName arg)
    (!mgr.useDefaultSection arg) false false

def getPersistentSetting (mgr : ArgsManager) (name : Bytes) : SettingsValue :=
  SettingsModel.getSetting mgr.settings mgr.network name
    (!mgr.useDefaultSection (0x2d :: name)) true false

def getSettingsList (mgr : ArgsManager) (arg : Bytes) : List SettingsValue :=
  SettingsModel.getSettingsList mgr.settings mgr.network (settingName arg)
    (!mgr.useDefaultSection arg)

def getArg (mgr : ArgsManager) (arg : Bytes) : Option Bytes :=
  settingToString (mgr.getSetting arg)

def getArgDefault (mgr : ArgsManager) (arg default : Bytes) : Bytes :=
  (mgr.getArg arg).getD default

def getIntArg (mgr : ArgsManager) (arg : Bytes) : Option Int :=
  settingTo (mgr.getSetting arg)

def getIntArgDefault (mgr : ArgsManager) (arg : Bytes) (default : Int) : Int :=
  (mgr.getIntArg arg).getD default

def getBoolArg (mgr : ArgsManager) (arg : Bytes) : Option Bool :=
  settingToBool (mgr.getSetting arg)

def getBoolArgDefault (mgr : ArgsManager) (arg : Bytes) (default : Bool) : Bool :=
  (mgr.getBoolArg arg).getD default

def getArgs (mgr : ArgsManager) (arg : Bytes) : List Bytes :=
  (mgr.getSettingsList arg).map fun v =>
    match v with
    | .vbool false => [0x30]
    | .vbool true => [0x31]
    | .vstr s => s
    | .vnum s => s
    | _ => []

def isArgSet (mgr : ArgsManager) (arg : Bytes) : Bool :=
  !(mgr.getSetting arg).isNull

def isArgNegated (mgr : ArgsManager) (arg : Bytes) : Bool :=
  (mgr.getSetting arg).isFalse

def forceSetArg (mgr : ArgsManager) (arg val : Bytes) : ArgsManager :=
  let s := mgr.settings
  { mgr with settings := { s with forcedSettings := assocSet (settingName arg) (.vstr val) s.forcedSettings } }

def softSetArg (mgr : ArgsManager) (arg val : Bytes) : Bool × ArgsManager :=
  if !(mgr.getSetting arg).isNull then (false, mgr)
  else (true, mgr.forceSetArg arg val)

def softSetBoolArg (mgr : ArgsManager) (arg : Bytes) (val : Bool) : Bool × ArgsManager :=
  mgr.softSetArg arg (if val then [0x31] else [0x30])

def includeconfBytes : Bytes := ascii "includeconf"

def parseParamsLoop (mgr : ArgsManager) : List Bytes → Bool × ArgsManager
  | [] => (true, mgr)
  | arg :: rest =>
    if arg == [0x2d] then
      (true, mgr)
    else
      let (key, val) :=
        match findFirstByte 0x3d arg with
        | some idx => (arg.take idx, some (arg.drop (idx + 1)))
        | none => (arg, none)
      match key with
      | 0x2d :: afterDash =>
        let stripped :=
          match afterDash with
          | 0x2d :: tail => tail
          | other => other
        let keyinfo := interpretKey stripped
        match mgr.getArgFlags (0x2d :: keyinfo.name) with
        | none => (false, mgr)
        | some flags =>
          if !keyinfo.sectionName.isEmpty then
            (false, mgr)
          else
            match interpretValue keyinfo val flags with
            | none => (false, mgr)
            | some v =>
              let s := mgr.settings
              let cli' := assocPush keyinfo.name v s.commandLineOptions
              parseParamsLoop { mgr with settings := { s with commandLineOptions := cli' } } rest
      | _ =>
        if !mgr.acceptAnyCommand && mgr.command.isEmpty then
          match mgr.getArgFlags key with
          | some flags =>
            if (flags &&& Flags.command) == 0 then (false, mgr)
            else (true, { mgr with command := mgr.command ++ [key] ++ rest })
          | none => (false, mgr)
        else
          (true, { mgr with command := mgr.command ++ [key] ++ rest })

def parseParameters (mgr : ArgsManager) (args : List Bytes) : Bool × ArgsManager :=
  let s0 := { mgr.settings with commandLineOptions := [] }
  let mgr0 := { mgr with settings := s0 }
  let (ok, mgr1) := parseParamsLoop mgr0 args
  if !ok then (false, mgr1)
  else
    match assocFind includeconfBytes mgr1.settings.commandLineOptions with
    | some includes =>
      if !(SettingsSpan.empty includes) then (false, mgr1)
      else (true, mgr1)
    | none => (true, mgr1)

def applyConfigOptions (mgr : ArgsManager) (ignoreInvalidKeys : Bool) :
    List (Bytes × Bytes) → Bool × ArgsManager
  | [] => (true, mgr)
  | (optKey, optVal) :: rest =>
    let key := interpretKey optKey
    let flagsOpt := mgr.getArgFlags (0x2d :: key.name)
    if !isConfSupported key.name then
      (false, mgr)
    else
      match flagsOpt with
      | some flags =>
        match interpretValue key (some optVal) flags with
        | none => (false, mgr)
        | some v =>
          let s := mgr.settings
          let ro' := assocModify key.sectionName [] (fun secMap => assocPush key.name v secMap) s.roConfig
          applyConfigOptions { mgr with settings := { s with roConfig := ro' } } ignoreInvalidKeys rest
      | none =>
        if ignoreInvalidKeys then
          applyConfigOptions mgr ignoreInvalidKeys rest
        else
          (false, mgr)

def readConfigStream (mgr : ArgsManager) (input filepath : Bytes) (ignoreInvalidKeys : Bool := false) :
    Bool × ArgsManager :=
  let parsed := getConfigOptions input filepath mgr.configSections
  let mgr1 := { mgr with configSections := parsed.sections }
  if !parsed.ok then (false, mgr1)
  else applyConfigOptions mgr1 ignoreInvalidKeys parsed.options

def readConfigString (mgr : ArgsManager) (input : Bytes) : Bool × ArgsManager :=
  let s0 := { mgr.settings with roConfig := [] }
  let mgr0 := { mgr with settings := s0, configSections := [] }
  readConfigStream mgr0 input [] false

def getNetFlag (mgr : ArgsManager) (arg : Bytes) : Bool :=
  let v := SettingsModel.getSetting mgr.settings [] (settingName arg) false false true
  match v with
  | .vnull => false
  | .vbool b => b
  | .vstr s => interpretBool s
  | _ => false

def getChainArg (mgr : ArgsManager) : ChainResult :=
  let fRegTest := mgr.getNetFlag (ascii "-regtest")
  let fSigNet := mgr.getNetFlag (ascii "-signet")
  let fTestNet := mgr.getNetFlag (ascii "-testnet")
  let fTestNet4 := mgr.getNetFlag (ascii "-testnet4")
  let chainArg := mgr.getArg (ascii "-chain")
  let count :=
    (if chainArg.isSome then 1 else 0) +
    (if fRegTest then 1 else 0) +
    (if fSigNet then 1 else 0) +
    (if fTestNet then 1 else 0) +
    (if fTestNet4 then 1 else 0)
  if count > 1 then .conflict
  else
    match chainArg with
    | some name =>
      match chainTypeFromBytes name with
      | some c => .known c
      | none => .unknown name
    | none =>
      if fRegTest then .known .regtest
      else if fSigNet then .known .signet
      else if fTestNet then .known .testnet
      else if fTestNet4 then .known .testnet4
      else .known .main

def getChainType (mgr : ArgsManager) : Option ChainType :=
  match mgr.getChainArg with
  | .known c => some c
  | _ => none

def getChainTypeString (mgr : ArgsManager) : Option Bytes :=
  match mgr.getChainArg with
  | .known c => some (chainTypeToBytes c)
  | .unknown s => some s
  | .conflict => none

def recognizedSections : List Bytes :=
  [chainTypeToBytes .regtest, chainTypeToBytes .signet, chainTypeToBytes .testnet,
   chainTypeToBytes .testnet4, chainTypeToBytes .main]

def getUnrecognizedSections (mgr : ArgsManager) : List SectionInfo :=
  mgr.configSections.filter fun si => !recognizedSections.contains si.name

def getUnsuitableSectionOnlyArgs (mgr : ArgsManager) : List Bytes :=
  if mgr.network.isEmpty || mgr.network == chainTypeToBytes .main then []
  else
    mgr.networkOnlyArgs.filter fun arg =>
      onlyHasDefaultSectionSetting mgr.settings mgr.network (settingName arg)

end ArgsManager

end ArgsModel
