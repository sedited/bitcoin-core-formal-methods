import NetSer.Types
import Common.Bytes
import Common.CompactSize
import ConsensusSer.CompactSize
import ConsensusSer.TxSer

namespace NetSer

open Bytes
open Common.CompactSize (readBytes)
open ConsensusSer (writeCompactSize readCompactSize readUInt32LE readUInt64LE)

/-! ### Byte-level helpers -/

/-- Check whether `xs` begins with `pref` (`util::HasPrefix` in `src/util/strencodings.h`). -/
def hasPrefix (xs pref : List UInt8) : Bool :=
  pref.length ≤ xs.length && xs.take pref.length == pref

/-- Encode a 16-bit unsigned integer in big-endian byte order
    (`BigEndianFormatter<2>` in `src/serialize.h`). -/
def be16bytes (x : UInt16) : List UInt8 :=
  [(x >>> 8).toUInt8, x.toUInt8]

/-- Decode a 16-bit big-endian unsigned integer from a byte stream. -/
def readUInt16BE (bs : List UInt8) : Option (UInt16 × List UInt8) :=
  match bs with
  | b0 :: b1 :: rest =>
    some ((b0.toUInt16 <<< 8) ||| b1.toUInt16, rest)
  | _ => none

/-! ### `CNetAddr` predicates and invariants -/

/-- Default-constructed `CNetAddr` (`::/128`), which is `!IsValid()`.
    Used by Core whenever an unsupported/unknown BIP155 network or disallowed
    embedded IPv4/TORv2-in-IPv6 prefix is encountered during unserialization. -/
def NetAddr.invalid : NetAddr :=
  { net := .ipv6, addr := List.replicate ADDR_IPV6_SIZE 0 }

/-- Expected raw payload length for each stored `Network` variant. -/
def NetAddr.expectedSize : Network → Option Nat
  | .ipv4 => some ADDR_IPV4_SIZE
  | .ipv6 => some ADDR_IPV6_SIZE
  | .onion => some ADDR_TORV3_SIZE
  | .i2p => some ADDR_I2P_SIZE
  | .cjdns => some ADDR_CJDNS_SIZE
  | .internal => some ADDR_INTERNAL_SIZE
  | .unroutable => none

/-- Representation invariant maintained by `CNetAddr` in Bitcoin Core:
    `m_net` is never `NET_UNROUTABLE`, `m_addr.size()` matches the network's fixed
    byte size, and `NET_IPV6` never stores an embedded IPv4, TORv2, or internal prefix. -/
def NetAddr.WellFormed (a : NetAddr) : Prop :=
  match a.net with
  | .ipv4 => a.addr.length = ADDR_IPV4_SIZE
  | .ipv6 =>
    a.addr.length = ADDR_IPV6_SIZE ∧
    hasPrefix a.addr IPV4_IN_IPV6_PREFIX = false ∧
    hasPrefix a.addr TORV2_IN_IPV6_PREFIX = false ∧
    hasPrefix a.addr INTERNAL_IN_IPV6_PREFIX = false
  | .onion => a.addr.length = ADDR_TORV3_SIZE
  | .i2p => a.addr.length = ADDR_I2P_SIZE
  | .cjdns => a.addr.length = ADDR_CJDNS_SIZE
  | .internal => a.addr.length = ADDR_INTERNAL_SIZE
  | .unroutable => False

/-- Whether this address can be serialized in pre-BIP155 ADDRv1 format
    (`CNetAddr::IsAddrV1Compatible` in `src/netaddress.cpp`). -/
def NetAddr.isCompatibleV1 (a : NetAddr) : Bool :=
  match a.net with
  | .ipv4 | .ipv6 | .internal => true
  | .onion | .i2p | .cjdns | .unroutable => false

/-- `CNetAddr::HasCJDNSPrefix` in `src/netaddress.h`. -/
def NetAddr.hasCJDNSPrefix (a : NetAddr) : Bool :=
  match a.addr with
  | b0 :: _ => b0 == CJDNS_PREFIX
  | [] => false

/-- `CNetAddr::IsRFC3849` (IPv6 documentation prefix `2001:0DB8::/32`). -/
def NetAddr.isRFC3849 (a : NetAddr) : Bool :=
  a.net == .ipv6 && hasPrefix a.addr [0x20, 0x01, 0x0D, 0xB8]

/-- `CNetAddr::IsRFC9637` (IPv6 documentation prefix `3FFF::/20`). -/
def NetAddr.isRFC9637 (a : NetAddr) : Bool :=
  match a.addr with
  | b0 :: b1 :: b2 :: _ =>
    a.net == .ipv6 && b0 == 0x3F && b1 == 0xFF && (b2 &&& 0xF0) == 0x00
  | _ => false

/-- Whether this network address is valid (`CNetAddr::IsValid` in `src/netaddress.cpp`). -/
def NetAddr.isValid (a : NetAddr) : Bool :=
  match a.net with
  | .unroutable => false
  | .internal => false
  | .ipv4 =>
    a.addr.length == ADDR_IPV4_SIZE &&
    a.addr != [0x00, 0x00, 0x00, 0x00] &&
    a.addr != [0xFF, 0xFF, 0xFF, 0xFF]
  | .ipv6 =>
    a.addr.length == ADDR_IPV6_SIZE &&
    a.addr != List.replicate ADDR_IPV6_SIZE 0 &&
    !a.isRFC3849 &&
    !a.isRFC9637
  | .cjdns =>
    a.addr.length == ADDR_CJDNS_SIZE &&
    a.hasCJDNSPrefix
  | .onion =>
    a.addr.length == ADDR_TORV3_SIZE
  | .i2p =>
    a.addr.length == ADDR_I2P_SIZE

/-! ### `CNetAddr` ADDRv1 serialization (`SerializeV1Array` / `UnserializeV1Array`) -/

/-- Serialize a `NetAddr` in pre-BIP155 16-byte ADDRv1 format
    (`CNetAddr::SerializeV1Array` / `SerializeV1Stream` in `src/netaddress.h`). -/
def NetAddr.serializeV1 (a : NetAddr) : List UInt8 :=
  match a.net with
  | .ipv6 => a.addr
  | .ipv4 => IPV4_IN_IPV6_PREFIX ++ a.addr
  | .internal => INTERNAL_IN_IPV6_PREFIX ++ a.addr
  | .onion | .i2p | .cjdns | .unroutable => List.replicate V1_SERIALIZATION_SIZE 0

/-- Unserialize a 16-byte ADDRv1 network address
    (`CNetAddr::UnserializeV1Stream` / `SetLegacyIPv6` in `src/netaddress.h` & `.cpp`). -/
def NetAddr.unserializeV1 (bs : List UInt8) : Option (NetAddr × List UInt8) := do
  let (raw, rest) ← readBytes bs V1_SERIALIZATION_SIZE
  if hasPrefix raw IPV4_IN_IPV6_PREFIX then
    some ({ net := .ipv4, addr := raw.drop IPV4_IN_IPV6_PREFIX.length }, rest)
  else if hasPrefix raw TORV2_IN_IPV6_PREFIX then
    -- TORv2-in-IPv6 is no longer supported; Core returns default-constructed invalid IPv6.
    some (NetAddr.invalid, rest)
  else if hasPrefix raw INTERNAL_IN_IPV6_PREFIX then
    some ({ net := .internal, addr := raw.drop INTERNAL_IN_IPV6_PREFIX.length }, rest)
  else
    some ({ net := .ipv6, addr := raw }, rest)

/-! ### `CNetAddr` ADDRv2 / BIP155 serialization (`SerializeV2Stream` / `UnserializeV2Stream`) -/

/-- Map a `Network` to its BIP155 wire network ID (`CNetAddr::GetBIP155Network`). -/
def NetAddr.bip155NetworkId : Network → UInt8
  | .ipv4 => BIP155_IPV4
  | .ipv6 => BIP155_IPV6
  | .onion => BIP155_TORV3
  | .i2p => BIP155_I2P
  | .cjdns => BIP155_CJDNS
  | .internal => BIP155_IPV6
  | .unroutable => BIP155_IPV6

/-- Serialize a `NetAddr` in BIP155 ADDRv2 format
    (`CNetAddr::SerializeV2Stream` in `src/netaddress.h`). -/
def NetAddr.serializeV2 (a : NetAddr) : List UInt8 :=
  match a.net with
  | .internal =>
    BIP155_IPV6 :: writeCompactSize (UInt64.ofNat ADDR_IPV6_SIZE) ++ a.serializeV1
  | .ipv4 =>
    BIP155_IPV4 :: writeCompactSize (UInt64.ofNat a.addr.length) ++ a.addr
  | .ipv6 =>
    BIP155_IPV6 :: writeCompactSize (UInt64.ofNat a.addr.length) ++ a.addr
  | .onion =>
    BIP155_TORV3 :: writeCompactSize (UInt64.ofNat a.addr.length) ++ a.addr
  | .i2p =>
    BIP155_I2P :: writeCompactSize (UInt64.ofNat a.addr.length) ++ a.addr
  | .cjdns =>
    BIP155_CJDNS :: writeCompactSize (UInt64.ofNat a.addr.length) ++ a.addr
  | .unroutable =>
    BIP155_IPV6 :: writeCompactSize (UInt64.ofNat ADDR_IPV6_SIZE) ++
      List.replicate ADDR_IPV6_SIZE 0

/-- Validate a BIP155 network ID and payload size against Bitcoin Core's founding networks
    (`CNetAddr::SetNetFromBIP155Network` in `src/netaddress.cpp`):
    - `some (some net)`: recognized founding network with exact expected size
    - `none`: recognized founding network (`1, 2, 4, 5, 6`) with wrong size (throws in Core)
    - `some none`: unrecognized network ID (including deprecated `BIP155_TORV2 = 3`);
      payload is skipped and unserialized as `NetAddr.invalid` (`!isValid`) -/
private def decodeBIP155Net (netId : UInt8) (addrSize : Nat) : Option (Option Network) :=
  if netId == BIP155_IPV4 then
    if addrSize == ADDR_IPV4_SIZE then some (some .ipv4) else none
  else if netId == BIP155_IPV6 then
    if addrSize == ADDR_IPV6_SIZE then some (some .ipv6) else none
  else if netId == BIP155_TORV3 then
    if addrSize == ADDR_TORV3_SIZE then some (some .onion) else none
  else if netId == BIP155_I2P then
    if addrSize == ADDR_I2P_SIZE then some (some .i2p) else none
  else if netId == BIP155_CJDNS then
    if addrSize == ADDR_CJDNS_SIZE then some (some .cjdns) else none
  else
    -- Unknown BIP155 network IDs and deprecated TORv2 (3) are silently ignored in Core.
    some none

/-- Unserialize a BIP155 ADDRv2 network address
    (`CNetAddr::UnserializeV2Stream` in `src/netaddress.h`). -/
def NetAddr.unserializeV2 (bs : List UInt8) : Option (NetAddr × List UInt8) := do
  let (netBytes, bs) ← readBytes bs 1
  let netId := netBytes.headD 0
  let (addrSizeU64, bs) ← readCompactSize bs true
  let addrSize := addrSizeU64.toNat
  if addrSize > MAX_ADDRV2_SIZE then
    none
  else
    match decodeBIP155Net netId addrSize with
    | none => none
    | some none =>
      -- Ignore `addrSize` payload bytes (`s.ignore(address_size)`) and return invalid default.
      let (_, rest) ← readBytes bs addrSize
      some (NetAddr.invalid, rest)
    | some (some net) =>
      let (payload, rest) ← readBytes bs addrSize
      if net != .ipv6 then
        some ({ net, addr := payload }, rest)
      else if hasPrefix payload INTERNAL_IN_IPV6_PREFIX then
        some ({ net := .internal, addr := payload.drop INTERNAL_IN_IPV6_PREFIX.length }, rest)
      else if hasPrefix payload IPV4_IN_IPV6_PREFIX || hasPrefix payload TORV2_IN_IPV6_PREFIX then
        -- IPv4-in-IPv6 and TORv2-in-IPv6 are disallowed in V2; return invalid default.
        some (NetAddr.invalid, rest)
      else
        some ({ net := .ipv6, addr := payload }, rest)

/-! ### `CService` serialization (`CService::SERIALIZE_METHODS` in `src/netaddress.h`) -/

def Service.WellFormed (s : Service) : Prop :=
  s.addr.WellFormed

/-- Serialize a `Service` (`CNetAddr` in V1/V2 followed by 2-byte big-endian `port`). -/
def Service.serialize (s : Service) (v2 : Bool) : List UInt8 :=
  (if v2 then s.addr.serializeV2 else s.addr.serializeV1) ++ be16bytes s.port

/-- Unserialize a `Service` (`CNetAddr` in V1/V2 followed by 2-byte big-endian `port`). -/
def Service.unserialize (bs : List UInt8) (v2 : Bool) : Option (Service × List UInt8) := do
  let (addr, bs) ← if v2 then NetAddr.unserializeV2 bs else NetAddr.unserializeV1 bs
  let (port, bs) ← readUInt16BE bs
  some ({ addr, port }, bs)

/-! ### `CAddress` serialization (`CAddress::SERIALIZE_METHODS` in `src/protocol.h`) -/

def Address.WellFormed (a : Address) : Prop :=
  a.service.WellFormed

/-- Serialize a `CAddress` in network format:
    - optional 4-byte LE `time` (when `withTime = true`, as in `addr`/`addrv2`;
      omitted when `withTime = false`, as in pre-31402 / `version` messages)
    - `services`: 8-byte LE `UInt64` in V1, or `CompactSize` without range check in V2
    - `service`: `Service.serialize a.service v2` -/
def Address.serialize (a : Address) (v2 : Bool) (withTime : Bool) : List UInt8 :=
  let timeBytes := if withTime then le32bytes a.time else []
  let servicesBytes := if v2 then writeCompactSize a.services else le64bytes a.services
  timeBytes ++ servicesBytes ++ a.service.serialize v2

/-- Unserialize a `CAddress` in network format (V1 or V2, with or without `time`). -/
def Address.unserialize (bs : List UInt8) (v2 : Bool) (withTime : Bool) :
    Option (Address × List UInt8) := do
  let (time, bs) ← if withTime then readUInt32LE bs else some (0, bs)
  let (services, bs) ←
    if v2 then readCompactSize bs false
    else readUInt64LE bs
  let (service, bs) ← Service.unserialize bs v2
  some ({ service, services, time }, bs)

end NetSer
