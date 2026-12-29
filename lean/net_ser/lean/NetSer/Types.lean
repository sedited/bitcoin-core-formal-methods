import Common.Bytes
import ConsensusSer.Types

namespace NetSer

/-! ### BIP155 Network IDs (`CNetAddr::BIP155Network` in `src/netaddress.h`) -/

def BIP155_IPV4 : UInt8 := 1
def BIP155_IPV6 : UInt8 := 2
def BIP155_TORV2 : UInt8 := 3
def BIP155_TORV3 : UInt8 := 4
def BIP155_I2P : UInt8 := 5
def BIP155_CJDNS : UInt8 := 6

/-! ### Address sizes and prefixes (`src/netaddress.h`) -/

def ADDR_IPV4_SIZE : Nat := 4
def ADDR_IPV6_SIZE : Nat := 16
def ADDR_TORV3_SIZE : Nat := 32
def ADDR_I2P_SIZE : Nat := 32
def ADDR_CJDNS_SIZE : Nat := 16
def ADDR_INTERNAL_SIZE : Nat := 10
def V1_SERIALIZATION_SIZE : Nat := ADDR_IPV6_SIZE
def MAX_ADDRV2_SIZE : Nat := 512

def CJDNS_PREFIX : UInt8 := 0xFC

def IPV4_IN_IPV6_PREFIX : List UInt8 :=
  [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0xFF, 0xFF]

def TORV2_IN_IPV6_PREFIX : List UInt8 :=
  [0xFD, 0x87, 0xD8, 0x7E, 0xEB, 0x43]

def INTERNAL_IN_IPV6_PREFIX : List UInt8 :=
  [0xFD, 0x6B, 0x88, 0xC0, 0x87, 0x24]

/-! ### P2P message header and protocol constants (`src/protocol.h`, `src/net.h`, `src/net_processing.cpp`, `src/primitives/block.h`) -/

def MESSAGE_START_SIZE : Nat := 4
def MESSAGE_TYPE_SIZE : Nat := 12
def MESSAGE_SIZE_SIZE : Nat := 4
def CHECKSUM_SIZE : Nat := 4
def HEADER_SIZE : Nat := 24

def MAX_SIZE : Nat := ConsensusSer.MAX_SIZE
def MAX_PROTOCOL_MESSAGE_LENGTH : Nat := 4000000
def MAX_LOCATOR_SZ : Nat := 101
def BLOCK_LOCATOR_DUMMY_VERSION : Int32 := 70016
def HASH_SIZE : Nat := 32
def INV_SIZE : Nat := 36

def MSG_WITNESS_FLAG : UInt32 := 0x40000000
def MSG_UNDEFINED : UInt32 := 0
def MSG_TX : UInt32 := 1
def MSG_BLOCK : UInt32 := 2
def MSG_WTX : UInt32 := 5
def MSG_WITNESS_TX : UInt32 := MSG_TX ||| MSG_WITNESS_FLAG
def MSG_WITNESS_BLOCK : UInt32 := MSG_BLOCK ||| MSG_WITNESS_FLAG

def MAX_ADDR_TO_SEND : Nat := 1000
def ADDRESS_TIME_INIT : UInt32 := 100000000

/-! ### Core P2P wire data structures -/

/-- Network classification (`enum Network` in `src/netaddress.h`). -/
inductive Network where
  | unroutable
  | ipv4
  | ipv6
  | onion
  | i2p
  | cjdns
  | internal
  deriving DecidableEq, Repr

/-- Network address (`CNetAddr` in `src/netaddress.h`). -/
structure NetAddr where
  net : Network
  addr : List UInt8
  deriving DecidableEq, Repr

/-- Network address with TCP port (`CService` in `src/netaddress.h`). -/
structure Service where
  addr : NetAddr
  port : UInt16
  deriving DecidableEq, Repr

/-- Peer address with service flags and timestamp (`CAddress` in `src/protocol.h`). -/
structure Address where
  service : Service
  services : UInt64
  time : UInt32
  deriving DecidableEq, Repr

/-- 24-byte P2P V1 message header (`CMessageHeader` in `src/protocol.h`). -/
structure MessageHeader where
  magic : List UInt8
  msgType : List UInt8
  msgSize : UInt32
  checksum : List UInt8
  deriving DecidableEq, Repr

/-- 36-byte P2P inventory item (`CInv` in `src/protocol.h`). -/
structure Inv where
  invType : UInt32
  hash : List UInt8
  deriving DecidableEq, Repr

/-- Chain locator (`CBlockLocator` in `src/primitives/block.h`). -/
structure BlockLocator where
  vHave : List (List UInt8)
  deriving DecidableEq, Repr

end NetSer
