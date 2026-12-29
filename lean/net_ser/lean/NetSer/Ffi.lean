import NetSer.Types
import NetSer.NetAddr
import NetSer.Envelope
import Common.Wire

open Wire
open NetSer

namespace NetSer.Ffi

private def u8ToNet : UInt8 → Network
  | 1 => .ipv4
  | 2 => .ipv6
  | 3 => .onion
  | 4 => .i2p
  | 5 => .cjdns
  | 6 => .internal
  | _ => .unroutable

private def netToU8 : Network → UInt8
  | .unroutable => 0
  | .ipv4 => 1
  | .ipv6 => 2
  | .onion => 3
  | .i2p => 4
  | .cjdns => 5
  | .internal => 6

private def readNetAddr (r : Rd) : NetAddr × Rd :=
  let (netU8, r) := r.u8
  let (addr, r) := r.lenList
  ({ net := u8ToNet netU8, addr }, r)

private def writeNetAddrFull (w : Wr) (a : NetAddr) : Wr :=
  let w := w.u8 (netToU8 a.net)
  let w := w.lenList a.addr
  let w := w.bool a.isValid
  let w := w.bool a.isCompatibleV1
  let w := w.bool a.isRFC3849
  let w := w.bool a.isRFC9637
  let w := w.u8 (NetAddr.bip155NetworkId a.net)
  let w := w.lenList a.serializeV1
  w.lenList a.serializeV2

private def doNetAddrV2 (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (a, _) := readNetAddr r
    w := writeNetAddrFull w a
  else if op == 1 then
    let (wire, _) := r.lenList
    match NetAddr.unserializeV1 wire with
    | none =>
      w := w.u8 0
    | some (a, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := writeNetAddrFull w a
  else
    let (wire, _) := r.lenList
    match NetAddr.unserializeV2 wire with
    | none =>
      w := w.u8 0
    | some (a, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := writeNetAddrFull w a
  return w

private def doServiceAddr (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (addr, r) := readNetAddr r
    let (port, _) := r.u16
    let svc : Service := { addr, port }
    w := w.lenList (svc.serialize false)
    w := w.lenList (svc.serialize true)
  else if op == 1 then
    let (v2, r) := r.bool
    let (wire, _) := r.lenList
    match Service.unserialize wire v2 with
    | none =>
      w := w.u8 0
    | some (svc, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u8 (netToU8 svc.addr.net)
      w := w.lenList svc.addr.addr
      w := w.u16 svc.port
      w := w.lenList (svc.serialize false)
      w := w.lenList (svc.serialize true)
  else if op == 2 then
    let (addr, r) := readNetAddr r
    let (port, r) := r.u16
    let (services, r) := r.u64
    let (time, r) := r.u32
    let (v2, r) := r.bool
    let (withTime, _) := r.bool
    let a : Address := { service := { addr, port }, services, time }
    w := w.lenList (a.serialize v2 withTime)
  else
    let (v2, r) := r.bool
    let (withTime, r) := r.bool
    let (wire, _) := r.lenList
    match Address.unserialize wire v2 withTime with
    | none =>
      w := w.u8 0
    | some (a, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u8 (netToU8 a.service.addr.net)
      w := w.lenList a.service.addr.addr
      w := w.u16 a.service.port
      w := w.u64 a.services
      w := w.u32 a.time
      w := w.lenList (a.serialize v2 withTime)
  return w

private def doMsgHeaderInv (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (magic, r) := r.rawList MESSAGE_START_SIZE
    let (msgType, r) := r.rawList MESSAGE_TYPE_SIZE
    let (msgSize, r) := r.u32
    let (checksum, _) := r.rawList CHECKSUM_SIZE
    let hdr : MessageHeader := { magic, msgType, msgSize, checksum }
    w := w.lenList hdr.serialize
    w := w.bool hdr.isCommandValid
    w := w.bool hdr.isOversized
    w := w.bool hdr.isProtocolOversized
  else if op == 1 then
    let (wire, _) := r.lenList
    match MessageHeader.unserialize wire with
    | none =>
      w := w.u8 0
    | some (hdr, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.lenList hdr.serialize
      w := w.bool hdr.isCommandValid
      w := w.bool hdr.isOversized
      w := w.bool hdr.isProtocolOversized
  else if op == 2 then
    let (invType, r) := r.u32
    let (hash, _) := r.rawList HASH_SIZE
    let inv : Inv := { invType, hash }
    w := w.lenList inv.serialize
    w := w.bool inv.isWitness
  else
    let (wire, _) := r.lenList
    match Inv.unserialize wire with
    | none =>
      w := w.u8 0
    | some (inv, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u32 inv.invType
      w := w.rawList inv.hash
      w := w.lenList inv.serialize
      w := w.bool inv.isWitness
  return w

private def doBlockLocator (rec : ByteArray) : Wr := Id.run do
  let r0 : Rd := ⟨rec, 0⟩
  let (op, r) := r0.u8
  let mut w := Wr.mk ByteArray.empty
  if op == 0 then
    let (hashes, _) := r.list (fun rCur => rCur.rawList HASH_SIZE)
    let loc : BlockLocator := { vHave := hashes }
    w := w.lenList loc.serialize
    w := w.bool loc.isWithinLimit
  else
    let (wire, _) := r.lenList
    match BlockLocator.unserialize wire with
    | none =>
      w := w.u8 0
    | some (loc, rest) =>
      w := w.u8 1
      w := w.u32 rest.length.toUInt32
      w := w.u32 loc.vHave.length.toUInt32
      w := w.bool loc.isWithinLimit
      w := w.lenList loc.serialize
  return w

@[export lean_net_ser_netaddr_v2]
def leanNetSerNetAddrV2 (rec : ByteArray) : ByteArray :=
  (doNetAddrV2 rec).b

@[export lean_net_ser_service_addr]
def leanNetSerServiceAddr (rec : ByteArray) : ByteArray :=
  (doServiceAddr rec).b

@[export lean_net_ser_msg_header_inv]
def leanNetSerMsgHeaderInv (rec : ByteArray) : ByteArray :=
  (doMsgHeaderInv rec).b

@[export lean_net_ser_block_locator]
def leanNetSerBlockLocator (rec : ByteArray) : ByteArray :=
  (doBlockLocator rec).b

end NetSer.Ffi
