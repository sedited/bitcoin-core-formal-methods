import Common.Bytes
import Secp256k1

namespace Bip352

def RECIPIENT_GROUP_LIMIT : Nat := 2323
def SILENT_PAYMENTS_V0_DATA_SIZE : Nat := 66
def COMPRESSED_PUBKEY_SIZE : Nat := 33
def XONLY_PUBKEY_SIZE : Nat := 32
def MAX_SILENT_PAYMENTS_VERSION : UInt8 := 30
def ANNEX_TAG : UInt8 := 0x50
def TAPROOT_CONTROL_BASE_SIZE : Nat := 33
def TAPROOT_CONTROL_NODE_SIZE : Nat := 32
def TAPROOT_CONTROL_MAX_SIZE : Nat := 4129

def NUMS_H : List UInt8 :=
  [0x50, 0x92, 0x9b, 0x74, 0xc1, 0xa0, 0x49, 0x54,
   0xb7, 0x8b, 0x4b, 0x60, 0x35, 0xe9, 0x7a, 0x5e,
   0x07, 0x8a, 0x5a, 0x0f, 0x28, 0xec, 0x96, 0xd5,
   0x47, 0xbf, 0xee, 0x9a, 0xce, 0x80, 0x3a, 0xc0]

structure OutPoint where
  hash : List UInt8
  n : UInt32
  deriving DecidableEq, Repr

def OutPoint.serialize (op : OutPoint) : List UInt8 :=
  op.hash ++ Bytes.le32bytes op.n

def OutPoint.isNull (op : OutPoint) : Bool :=
  op.hash == List.replicate 32 0 && op.n == 0xffffffff

def bswap32 (x : UInt32) : UInt32 :=
  let b0 := x.toUInt8.toUInt32
  let b1 := (x >>> 8).toUInt8.toUInt32
  let b2 := (x >>> 16).toUInt8.toUInt32
  let b3 := (x >>> 24).toUInt8.toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def bip352Comparator (a b : OutPoint) : Bool :=
  if a.hash != b.hash then Bytes.lexLt a.hash b.hash
  else bswap32 a.n < bswap32 b.n

def smallestOutpoint : List OutPoint → Option OutPoint
  | [] => none
  | first :: rest =>
    some (rest.foldl (fun best cur => if bip352Comparator cur best then cur else best) first)

inductive PubKey where
  | compressed (bs : List UInt8)
  | xonly (bs : List UInt8)
  deriving DecidableEq, Repr

structure SilentPaymentsDestination where
  version : UInt8
  scanPubKey : List UInt8
  spendPubKey : List UInt8
  extensionData : List UInt8 := []
  deriving DecidableEq, Repr

def SilentPaymentsDestination.getVersion (d : SilentPaymentsDestination) : UInt8 := d.version
def SilentPaymentsDestination.getScanPubKey (d : SilentPaymentsDestination) : List UInt8 := d.scanPubKey
def SilentPaymentsDestination.getSpendPubKey (d : SilentPaymentsDestination) : List UInt8 := d.spendPubKey
def SilentPaymentsDestination.getExtensionData (d : SilentPaymentsDestination) : List UInt8 := d.extensionData

structure SilentPaymentsLabel where
  vch : List UInt8
  deriving DecidableEq, Repr

def SilentPaymentsLabel.lt (a b : SilentPaymentsLabel) : Bool :=
  Bytes.lexLt a.vch b.vch

def SilentPaymentsLabel.serialize (l : SilentPaymentsLabel) : List UInt8 :=
  l.vch

structure SilentPaymentsOutput where
  output : List UInt8
  tweak : List UInt8
  label : Option SilentPaymentsLabel
  deriving DecidableEq, Repr

structure PrevoutsSummary where
  pubkeySum : Secp256k1.Point
  pubkeySumCompressed : List UInt8
  inputHash : Nat
  inputHashBytes : List UInt8
  deriving DecidableEq, Repr

inductive PrevoutsSummaryError where
  | missingCoin
  | notEligible
  deriving DecidableEq, Repr

structure TxIn where
  prevout : OutPoint
  scriptSig : List UInt8
  scriptWitness : List (List UInt8)
  deriving DecidableEq, Repr

structure Coin where
  scriptPubKey : List UInt8
  deriving DecidableEq, Repr

end Bip352
