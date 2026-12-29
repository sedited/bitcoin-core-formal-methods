import BytesUtil
import Settings

open BytesUtil
open SettingsModel

namespace ConfigModel

structure SectionInfo where
  name : Bytes
  file : Bytes
  line : Nat
  deriving DecidableEq, BEq, Repr

structure ConfigParseResult where
  ok : Bool
  options : List (Bytes × Bytes)
  sections : List SectionInfo
  deriving DecidableEq, BEq, Repr

def rpcPasswordBytes : Bytes := ascii "rpcpassword"
def confBytes : Bytes := ascii "conf"

def parseConfigLine (filepath : Bytes) (linenr : Nat) (prefixStr : Bytes) (rawLine : Bytes) :
    Option (Bytes × Option (Bytes × Bytes) × Option SectionInfo) :=
  let (usedHash, lineNoHash) :=
    match findFirstByte 0x23 rawLine with
    | some pos => (true, rawLine.take pos)
    | none => (false, rawLine)
  let str := trimConfig lineNoHash
  if str.isEmpty then
    some (prefixStr, none, none)
  else if str.head? == some 0x5b && str.getLast? == some 0x5d then
    let sec := (str.drop 1).dropLast
    let info := SectionInfo.mk sec filepath linenr
    some (sec ++ [0x2e], none, some info)
  else if str.head? == some 0x2d then
    none
  else
    match findFirstByte 0x3d str with
    | some eqPos =>
      let name := prefixStr ++ trimConfig (str.take eqPos)
      let val := trimConfig (str.drop (eqPos + 1))
      if usedHash && containsSublist rpcPasswordBytes name then
        none
      else
        let secOpt :=
          match findLastByte 0x2e name with
          | some dotPos =>
            if prefixStr.length ≤ dotPos then
              some (SectionInfo.mk (name.take dotPos) filepath linenr)
            else none
          | none => none
        some (prefixStr, some (name, val), secOpt)
    | none => none

def getConfigOptionsLoop (filepath : Bytes) (linenr : Nat) (prefixStr : Bytes)
    (opts : List (Bytes × Bytes)) (secs : List SectionInfo) : List Bytes → ConfigParseResult
  | [] => { ok := true, options := opts, sections := secs }
  | line :: rest =>
    match parseConfigLine filepath linenr prefixStr line with
    | none => { ok := false, options := opts, sections := secs }
    | some (prefix', optOpt, secOpt) =>
      let opts' := match optOpt with | some kv => opts ++ [kv] | none => opts
      let secs' := match secOpt with | some si => secs ++ [si] | none => secs
      getConfigOptionsLoop filepath (linenr + 1) prefix' opts' secs' rest

def getConfigOptions (input filepath : Bytes) (initSections : List SectionInfo := []) : ConfigParseResult :=
  getConfigOptionsLoop filepath 1 [] [] initSections (splitGetline input)

def isConfSupported (keyName : Bytes) : Bool :=
  keyName != confBytes

end ConfigModel
