import Common.Bytes
import Eviction
import Proofs
import Common.Wire

open Wire
open Bytes
open Eviction

namespace Ffi

def decodeNetwork (x : UInt8) : Network :=
  match x.toNat with
  | 0 => .unroutable
  | 1 => .ipv4
  | 2 => .ipv6
  | 3 => .onion
  | 4 => .i2p
  | 5 => .cjdns
  | 6 => .internal
  | _ => .netMax

def decodeConnType (x : UInt8) : ConnectionType :=
  match x.toNat with
  | 0 => .inbound
  | 1 => .outboundFullRelay
  | 2 => .manual
  | 3 => .feeler
  | 4 => .blockRelay
  | 5 => .addrFetch
  | _ => .privateBroadcast

def _root_.Wire.Rd.candidate (r : Rd) : NodeEvictionCandidate × Rd :=
  let (id, r) := r.i64
  let (connected, r) := r.i64
  let (minPing, r) := r.i64
  let (lastBlk, r) := r.i64
  let (lastTx, r) := r.i64
  let (ng, r) := r.u64
  let (relSvc, r) := r.bool
  let (relayTx, r) := r.bool
  let (bloom, r) := r.bool
  let (prefEvict, r) := r.bool
  let (isLocal, r) := r.bool
  let (netU, r) := r.u8
  let (noban, r) := r.bool
  let (connU, r) := r.u8
  ({ id := id
     m_connected := connected
     m_min_ping_time := minPing
     m_last_block_time := lastBlk
     m_last_tx_time := lastTx
     fRelevantServices := relSvc
     m_relay_txs := relayTx
     fBloomFilter := bloom
     nKeyedNetGroup := ng.toNat
     prefer_evict := prefEvict
     m_is_local := isLocal
     m_network := decodeNetwork netU
     m_noban := noban
     m_conn_type := decodeConnType connU }, r)

def _root_.Wire.Rd.candidateList (r : Rd) : List NodeEvictionCandidate × Rd :=
  r.list Wire.Rd.candidate

def _root_.Wire.Wr.idList (w : Wr) (cs : List NodeEvictionCandidate) : Wr :=
  w.list (fun acc c => acc.i64 c.id) cs

def doSelect (rec : ByteArray) : Wr :=
  let (cs, _) := (Rd.mk rec 0).candidateList
  let res := selectWith stdSorter cs
  let tieSensitive := res != selectWith msorter cs
  let w := (Wr.mk ByteArray.empty).bool tieSensitive
  match res with
  | none => (w.bool false).i64 0
  | some id => (w.bool true).i64 id

def doProtectRatio (rec : ByteArray) : Wr :=
  let (cs, _) := (Rd.mk rec 0).candidateList
  let out := protectRatioWith stdSorter cs
  let tieSensitive := !out.isPerm (protectRatioWith msorter cs)
  ((Wr.mk ByteArray.empty).bool tieSensitive).idList out

def doProtectNoBan (rec : ByteArray) : Wr :=
  let (cs, _) := (Rd.mk rec 0).candidateList
  let out := protectNoBanConnections cs
  (Wr.mk ByteArray.empty).idList out

def doProtectOutbound (rec : ByteArray) : Wr :=
  let (cs, _) := (Rd.mk rec 0).candidateList
  let out := protectOutboundConnections cs
  (Wr.mk ByteArray.empty).idList out

@[export lean_eviction_select]
def leanEvictionSelect (rec : ByteArray) : ByteArray :=
  (doSelect rec).b

@[export lean_eviction_protect_ratio]
def leanEvictionProtectRatio (rec : ByteArray) : ByteArray :=
  (doProtectRatio rec).b

@[export lean_eviction_protect_noban]
def leanEvictionProtectNoBan (rec : ByteArray) : ByteArray :=
  (doProtectNoBan rec).b

@[export lean_eviction_protect_outbound]
def leanEvictionProtectOutbound (rec : ByteArray) : ByteArray :=
  (doProtectOutbound rec).b

end Ffi
