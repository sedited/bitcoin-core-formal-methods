import Common.Bytes
import Common.Sha256

namespace BlockCheck

abbrev Hash256 := List UInt8

abbrev zeroHash : Hash256 := Bytes.zero32

def sha256d (msg : List UInt8) : Hash256 :=
  Sha256.sha256 (Sha256.sha256 msg)

def COIN : Nat := 100000000
def MAX_MONEY : Nat := 21000000 * COIN
def MAX_BLOCK_WEIGHT : Nat := 4000000
def MAX_FUTURE_BLOCK_TIME : Int := 2 * 60 * 60
def MINIMUM_WITNESS_COMMITMENT : Nat := 38
def NO_WITNESS_COMMITMENT : Int := -1
def WITNESS_COMMITMENT_PREFIX : List UInt8 := [0x6a, 0x24, 0xaa, 0x21, 0xa9, 0xed]

structure HeaderCtx where
  height : Nat
  prevBits : UInt32
  expectedBits : UInt32
  prevMtp : Int
  adjustedTime : Int
  bip34Active : Bool
  bip66Active : Bool
  bip65Active : Bool
  enforceBip94 : Bool
  periodFirstTime : Int
  isRetargetBoundary : Bool
  deriving DecidableEq, Repr

structure BlockHeaderInfo where
  version : Int
  time : Int
  bits : UInt32
  powValid : Bool
  deriving DecidableEq, Repr

structure CoinbaseInfo where
  scriptSig : List UInt8
  voutScripts : List (List UInt8)
  hasWitness : Bool
  witnessStack : List (List UInt8)
  deriving DecidableEq, Repr

structure ContextualBlockCtx where
  height : Nat
  prevMtp : Int
  blockTime : Int
  bip34Active : Bool
  bip113Active : Bool
  segwitActive : Bool
  allTxsFinal : Bool
  anyTxHasWitness : Bool
  blockWeight : Nat
  witnessMerkleRoot : Hash256
  coinbase : CoinbaseInfo
  deriving DecidableEq, Repr

end BlockCheck
