import Common.Bytes

namespace ConsensusSer

def WITNESS_SCALE_FACTOR : Nat := 4
def MAX_BLOCK_WEIGHT : Nat := 4000000
def MIN_WEIGHT_PER_TXIN : Nat := WITNESS_SCALE_FACTOR * (36 + 1 + 4)
def MIN_WEIGHT_PER_TXOUT : Nat := WITNESS_SCALE_FACTOR * (8 + 1)
def MAX_INPUTS_PER_BLOCK : Nat := MAX_BLOCK_WEIGHT / MIN_WEIGHT_PER_TXIN
def MAX_OUTPUTS_PER_BLOCK : Nat := MAX_BLOCK_WEIGHT / MIN_WEIGHT_PER_TXOUT
def MAX_SIZE : Nat := 0x02000000
def SERIALIZE_TRANSACTION_NO_WITNESS : UInt8 := 0
def SERIALIZE_TRANSACTION_WITH_WITNESS : UInt8 := 1

structure OutPoint where
  hash : List UInt8
  n : UInt32
  deriving DecidableEq, Repr

structure TxIn where
  prevout : OutPoint
  scriptSig : List UInt8
  nSequence : UInt32
  witness : List (List UInt8)
  deriving DecidableEq, Repr

structure TxOut where
  nValue : Int
  scriptPubKey : List UInt8
  deriving DecidableEq, Repr

structure Transaction where
  version : UInt32
  vin : List TxIn
  vout : List TxOut
  lockTime : UInt32
  deriving DecidableEq, Repr

def Transaction.hasWitness (tx : Transaction) : Bool :=
  tx.vin.any (fun inp => !inp.witness.isEmpty)

structure BlockHeader where
  version : Int32
  prevBlock : List UInt8
  merkleRoot : List UInt8
  time : UInt32
  bits : UInt32
  nonce : UInt32
  deriving DecidableEq, Repr

structure Block where
  header : BlockHeader
  vtx : List Transaction
  deriving DecidableEq, Repr

end ConsensusSer
