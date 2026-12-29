import NetSer.Types
import Common.Bytes
import Common.CompactSize
import ConsensusSer.CompactSize
import ConsensusSer.TxSer

namespace NetSer

open Bytes
open Common.CompactSize (readBytes)
open ConsensusSer (writeCompactSize readCompactSize readUInt32LE serializeList readList)

/-! ### `CMessageHeader` (24-byte V1 P2P message header, `src/protocol.h` & `.cpp`) -/

def MessageHeader.WellFormed (h : MessageHeader) : Prop :=
  h.magic.length = MESSAGE_START_SIZE ∧
  h.msgType.length = MESSAGE_TYPE_SIZE ∧
  h.checksum.length = CHECKSUM_SIZE

/-- Serialize a 24-byte `CMessageHeader`:
    4-byte `magic` ++ 12-byte `msgType` ++ 4-byte LE `msgSize` ++ 4-byte `checksum`. -/
def MessageHeader.serialize (h : MessageHeader) : List UInt8 :=
  h.magic ++ h.msgType ++ le32bytes h.msgSize ++ h.checksum

/-- Unserialize a 24-byte `CMessageHeader`. -/
def MessageHeader.unserialize (bs : List UInt8) : Option (MessageHeader × List UInt8) := do
  let (magic, bs) ← readBytes bs MESSAGE_START_SIZE
  let (msgType, bs) ← readBytes bs MESSAGE_TYPE_SIZE
  let (msgSize, bs) ← readUInt32LE bs
  let (checksum, bs) ← readBytes bs CHECKSUM_SIZE
  some ({ magic, msgType, msgSize, checksum }, bs)

private def checkCommandBytes : List UInt8 → Bool → Bool
  | [], _ => true
  | b :: rest, seenZero =>
    if seenZero then
      b == 0 && checkCommandBytes rest true
    else if b == 0 then
      checkCommandBytes rest true
    else
      (0x20 ≤ b && b ≤ 0x7E) && checkCommandBytes rest false

/-- Validate the 12-byte command/message-type field (`CMessageHeader::IsMessageTypeValid`
    in `src/protocol.cpp`):
    printable ASCII (`0x20 .. 0x7E`) up to the first NUL byte, and strictly all NUL
    bytes thereafter. -/
def MessageHeader.isCommandValid (h : MessageHeader) : Bool :=
  h.msgType.length == MESSAGE_TYPE_SIZE && checkCommandBytes h.msgType false

/-- Check whether the header declares a payload exceeding `MAX_SIZE` (`0x02000000`). -/
def MessageHeader.isOversized (h : MessageHeader) : Bool :=
  h.msgSize.toNat > MAX_SIZE

/-- Check whether the header declares a payload exceeding `V1Transport::readHeader`'s
    bound (`MAX_SIZE` or `MAX_PROTOCOL_MESSAGE_LENGTH`, `src/net.cpp`). -/
def MessageHeader.isProtocolOversized (h : MessageHeader) : Bool :=
  h.msgSize.toNat > MAX_SIZE || h.msgSize.toNat > MAX_PROTOCOL_MESSAGE_LENGTH

/-! ### `CInv` (36-byte inventory item, `src/protocol.h`) -/

def Inv.WellFormed (inv : Inv) : Prop :=
  inv.hash.length = HASH_SIZE

/-- Serialize a 36-byte `CInv` (4-byte LE `invType` ++ 32-byte raw `hash`). -/
def Inv.serialize (inv : Inv) : List UInt8 :=
  le32bytes inv.invType ++ inv.hash

/-- Unserialize a 36-byte `CInv`. -/
def Inv.unserialize (bs : List UInt8) : Option (Inv × List UInt8) := do
  let (invType, bs) ← readUInt32LE bs
  let (hash, bs) ← readBytes bs HASH_SIZE
  some ({ invType, hash }, bs)

/-- Whether this inventory item carries `MSG_WITNESS_FLAG`. -/
def Inv.isWitness (inv : Inv) : Bool :=
  (inv.invType &&& MSG_WITNESS_FLAG) != 0

/-! ### `CBlockLocator` (`src/primitives/block.h`) -/

def BlockLocator.WellFormed (loc : BlockLocator) : Prop :=
  loc.vHave.length ≤ MAX_SIZE ∧
  ∀ h ∈ loc.vHave, h.length = HASH_SIZE

/-- Whether the locator respects P2P's `MAX_LOCATOR_SZ` (101) limit (`src/net_processing.cpp`). -/
def BlockLocator.isWithinLimit (loc : BlockLocator) : Bool :=
  loc.vHave.length ≤ MAX_LOCATOR_SZ

/-- Serialize a `CBlockLocator`:
    4-byte LE `DUMMY_VERSION` (`70016`) ++ `CompactSize(vHave.length)` ++ concatenated 32-byte hashes. -/
def BlockLocator.serialize (loc : BlockLocator) : List UInt8 :=
  le32bytes BLOCK_LOCATOR_DUMMY_VERSION.toUInt32 ++
    writeCompactSize (UInt64.ofNat loc.vHave.length) ++
    serializeList id loc.vHave

/-- Unserialize a `CBlockLocator`:
    reads and discards the 4-byte LE `nVersion`, then reads `CompactSize` count (with range check)
    and that many 32-byte hashes. -/
def BlockLocator.unserialize (bs : List UInt8) : Option (BlockLocator × List UInt8) := do
  let (_nVersion, bs) ← readUInt32LE bs
  let (count, bs) ← readCompactSize bs true
  let (vHave, bs) ← readList count.toNat (fun s => readBytes s HASH_SIZE) bs
  some ({ vHave }, bs)

end NetSer
