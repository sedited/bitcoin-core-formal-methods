import NetSer
import NetSer.Ffi
import Common.BoundEmit

open NetSer
open BoundEmit

abbrev CNetAddr := NetAddr
abbrev CService := Service
abbrev CAddress := Address
abbrev CMessageHeader := MessageHeader
abbrev CInv := NetSer.Inv
abbrev CBlockLocator := BlockLocator

abbrev CNetAddr.serializeV1Array (a : CNetAddr) : List UInt8 := a.serializeV1
abbrev CNetAddr.serializeV1Stream (a : CNetAddr) : List UInt8 := a.serializeV1
abbrev CNetAddr.unserializeV1Array (bs : List UInt8) : Option (CNetAddr × List UInt8) :=
  NetAddr.unserializeV1 bs
abbrev CNetAddr.unserializeV1Stream (bs : List UInt8) : Option (CNetAddr × List UInt8) :=
  NetAddr.unserializeV1 bs
abbrev CNetAddr.serializeV2Stream (a : CNetAddr) : List UInt8 := a.serializeV2
abbrev CNetAddr.unserializeV2Stream (bs : List UInt8) : Option (CNetAddr × List UInt8) :=
  NetAddr.unserializeV2 bs
abbrev CNetAddr.getBIP155Network (a : CNetAddr) : UInt8 := NetAddr.bip155NetworkId a.net
abbrev CNetAddr.setNetFromBIP155Network (bs : List UInt8) : Option (CNetAddr × List UInt8) :=
  NetAddr.unserializeV2 bs
abbrev CNetAddr.setLegacyIPv6 (bs : List UInt8) : Option (CNetAddr × List UInt8) :=
  NetAddr.unserializeV1 bs
abbrev CNetAddr.isAddrV1Compatible (a : CNetAddr) : Bool := a.isCompatibleV1
abbrev CMessageHeader.isMessageTypeValid (h : CMessageHeader) : Bool := h.isCommandValid

theorem cNetAddr_v1_roundtrip (a : CNetAddr) (rest : List UInt8)
    (hwf : a.WellFormed) (hcompat : a.isAddrV1Compatible = true) :
    CNetAddr.unserializeV1Array (a.serializeV1Array ++ rest) = some (a, rest) ∧
    CNetAddr.unserializeV1Stream (a.serializeV1Stream ++ rest) = some (a, rest) ∧
    CNetAddr.setLegacyIPv6 (a.serializeV1Stream ++ rest) = some (a, rest) :=
  ⟨netAddr_v1_roundtrip_of_compatible a rest hwf hcompat,
   netAddr_v1_roundtrip_of_compatible a rest hwf hcompat,
   netAddr_v1_roundtrip_of_compatible a rest hwf hcompat⟩

theorem cNetAddr_v2_roundtrip (a : CNetAddr) (rest : List UInt8) (hwf : a.WellFormed) :
    CNetAddr.unserializeV2Stream (a.serializeV2Stream ++ rest) = some (a, rest) ∧
    CNetAddr.setNetFromBIP155Network (a.serializeV2Stream ++ rest) = some (a, rest) ∧
    a.serializeV2Stream.head? = some a.getBIP155Network :=
  ⟨netAddr_v2_roundtrip a rest hwf,
   netAddr_v2_roundtrip a rest hwf,
   netAddr_bip155NetworkId_head a hwf⟩

theorem cService_v2_roundtrip (s : CService) (rest : List UInt8) (hwf : s.WellFormed) :
    Service.unserialize (s.serialize true ++ rest) true = some (s, rest) :=
  service_v2_roundtrip s rest hwf

theorem cAddress_v2_roundtrip (a : CAddress) (rest : List UInt8) (hwf : a.WellFormed) :
    Address.unserialize (a.serialize true true ++ rest) true true = some (a, rest) :=
  address_v2_roundtrip_withTime a rest hwf

theorem cMessageHeader_roundtrip (h : CMessageHeader) (rest : List UInt8) (hwf : h.WellFormed) :
    MessageHeader.unserialize (h.serialize ++ rest) = some (h, rest) ∧
    (h.isMessageTypeValid = true ↔ h.isCommandValid = true) :=
  ⟨messageHeader_roundtrip h rest hwf, Iff.rfl⟩

theorem cInv_roundtrip (inv : CInv) (rest : List UInt8) (hwf : inv.WellFormed) :
    Inv.unserialize (inv.serialize ++ rest) = some (inv, rest) :=
  inv_roundtrip inv rest hwf

theorem cBlockLocator_roundtrip (loc : CBlockLocator) (rest : List UInt8) (hwf : loc.WellFormed) :
    BlockLocator.unserialize (loc.serialize ++ rest) = some (loc, rest) :=
  blockLocator_roundtrip loc rest hwf

private def exportedTheorems : List Lean.Name := [
  ``readUInt16BE_be16bytes,
  ``readUInt16BE_some,
  ``netAddr_invalid_not_valid,
  ``netAddr_invalid_wellFormed,
  ``netAddr_wellFormed_expectedSize,
  ``netAddr_rfc3849_not_valid,
  ``netAddr_rfc9637_not_valid,
  ``netAddr_bip155NetworkId_head,
  ``netAddr_v2_roundtrip,
  ``netAddr_v2_unserialize_wellFormed,
  ``netAddr_v2_canonical_of_ne_invalid,
  ``netAddr_v2_canonical_of_valid,
  ``netAddr_v1_length,
  ``netAddr_v1_roundtrip_of_compatible,
  ``netAddr_v1_ipv4_in_ipv6_normalizes,
  ``netAddr_v1_torv2_in_ipv6_invalid,
  ``netAddr_v1_unserialize_wellFormed,
  ``netAddr_v1_canonical_of_ne_invalid,
  ``netAddr_v2_rejects_gt_512,
  ``netAddr_v2_rejects_wrong_len_founding,
  ``netAddr_v2_unknown_or_torv2_skips_invalid,
  ``netAddr_v2_torv2_skips_invalid,
  ``netAddr_v2_ipv4_in_ipv6_invalid,
  ``service_v2_roundtrip,
  ``service_v1_roundtrip,
  ``address_v2_roundtrip,
  ``address_v2_roundtrip_withTime,
  ``address_v2_roundtrip_noTime,
  ``address_v1_roundtrip,
  ``address_v1_roundtrip_withTime,
  ``address_v1_roundtrip_noTime,
  ``header_size_eq,
  ``messageHeader_serialize_length,
  ``messageHeader_roundtrip,
  ``messageHeader_canonical,
  ``messageHeader_unserialize_short_none,
  ``messageHeader_isCommandValid_iff,
  ``messageHeader_isCommandValid_no_embedded_nul,
  ``messageHeader_isOversized_iff,
  ``messageHeader_isProtocolOversized_iff,
  ``inv_serialize_length,
  ``inv_roundtrip,
  ``inv_canonical,
  ``inv_unserialize_short_none,
  ``inv_isWitness_iff,
  ``inv_isWitness_undefined,
  ``blockLocator_serialize_length,
  ``blockLocator_roundtrip,
  ``blockLocator_canonical,
  ``blockLocator_unserialize_length_le_maxSize,
  ``blockLocator_withinLimit_wire_bound,
  ``netAddr_v1_exact_16,
  ``netAddr_v2_wire_le_34,
  ``netAddr_v2_unserialize_consumed_le_516,
  ``address_v1_exact_30,
  ``address_v2_known_le_49,
  ``address_v2_any_consumed_le_531,
  ``addrv2_1000_known_msg_le,
  ``addrv2_1000_raw_consumed_le,
  ``addrv2_1000_msg_le,
  ``messageHeader_exact_24,
  ``inv_exact_36,
  ``inv_50000_msg_exact,
  ``inv_msg_le_1800003,
  ``blockLocator_101_le_3237,
  ``netAddr_v2_unserialize_consumed_bound,
  ``address_v2_any_consumed_bound,
  ``addrv2_1000_known_msg_bound,
  ``addrv2_1000_raw_consumed_bound,
  ``blockLocator_101_bound,
  ``inv_msg_bound
]

private def exportedBounds : List BoundSpec := [
  boundCondEq1Upper "net_addr_v1_bytes" netAddr_v1_exact_16,
  boundCondLe1 "net_addr_v2_known_max_bytes" netAddr_v2_wire_le_34,
  boundCondLe3 "net_addr_v2_unknown_max_bytes" netAddr_v2_unserialize_consumed_bound,
  boundCondEq1Upper "addr_v1_bytes" address_v1_exact_30,
  boundCondLe1 "addr_v2_known_max_bytes" address_v2_known_le_49,
  boundCondLe3 "addr_v2_max_consumed_bytes" address_v2_any_consumed_bound,
  boundCondLe1 "addrv2_1000_known_max_bytes" addrv2_1000_known_msg_bound,
  boundCondLe3 "addrv2_1000_max_bytes" addrv2_1000_raw_consumed_bound,
  boundCondEq1Upper "msg_header_bytes" messageHeader_exact_24,
  boundCondEq1Upper "inv_entry_bytes" inv_exact_36,
  boundCondLe1 "locator_max_bytes" blockLocator_101_bound,
  boundCondLe1 "inv_50000_msg_bytes" inv_msg_bound
]

#guard validateSpecs exportedBounds exportedTheorems

def main (args : List String) : IO UInt32 :=
  runCostBoundsMain "netserlink" {
    pkg := "lean/net_ser"
    soundnessViolations := some 0
    theorems := exportedTheorems
    constants := [
      ("max_addrv2_size", MAX_ADDRV2_SIZE),
      ("max_addr_to_send", MAX_ADDR_TO_SEND),
      ("max_locator_sz", MAX_LOCATOR_SZ),
      ("max_inv_sz", MAX_INV_SZ),
      ("max_protocol_message_length", MAX_PROTOCOL_MESSAGE_LENGTH),
      ("max_size", MAX_SIZE),
      ("header_size", HEADER_SIZE),
      ("inv_size", INV_SIZE),
      ("address_time_init", ADDRESS_TIME_INIT.toNat)
    ]
    bounds := exportedBounds
    coreConstChecks := [
      .eq "lean_net_ser_header:msg_header_bytes" "bytes" "bytes" "bounds.msg_header_bytes" "core.msg_header_bytes"
        "Lean net_ser msg_header_bytes == Live Core HEADER_SIZE",
      .eq "lean_net_ser_inv:inv_entry_bytes" "bytes" "bytes" "bounds.inv_entry_bytes" "core.cinv_serialized_bytes"
        "Lean net_ser inv_entry_bytes == Live Core CInv serialized bytes",
      .prod "lean_net_ser_inv:inv_50000_msg_bytes" "bytes" "bytes" "bounds.inv_50000_msg_bytes" ["core.max_inv_sz", "core.cinv_serialized_bytes"]
        "Live Core 3+MAX_INV_SZ*CINV_SERIALIZED_BYTES == Lean net_ser inv_50000_msg_bytes" (add := some "lit.3"),
      .le "lean_net_ser_inv:inv_50000_msg_le_proto" "bytes" "bytes" "bounds.inv_50000_msg_bytes" "core.max_protocol_message_length"
        "Lean net_ser inv_50000_msg_bytes <= Live Core MAX_PROTOCOL_MESSAGE_LENGTH",
      .prod "lean_net_ser_addrv2:addrv2_1000_max_bytes" "bytes" "bytes" "bounds.addrv2_1000_max_bytes" ["core.max_addr_to_send", "bounds.addr_v2_max_consumed_bytes"]
        "Live Core 3+MAX_ADDR_TO_SEND*addr_v2_max_consumed_bytes == Lean net_ser addrv2_1000_max_bytes" (add := some "lit.3"),
      .le "lean_net_ser_addrv2:addrv2_1000_le_proto" "bytes" "bytes" "bounds.addrv2_1000_max_bytes" "core.max_protocol_message_length"
        "Lean net_ser addrv2_1000_max_bytes <= Live Core MAX_PROTOCOL_MESSAGE_LENGTH",
      .prod "lean_net_ser_locator:locator_max_bytes" "bytes" "bytes" "bounds.locator_max_bytes" ["core.max_locator_sz", "core.uint256_bytes"]
        "Live Core 5+MAX_LOCATOR_SZ*sizeof(uint256) == Lean net_ser locator_max_bytes" (add := some "lit.5"),
      .le "lean_net_ser_locator:locator_le_proto" "bytes" "bytes" "bounds.locator_max_bytes" "core.max_protocol_message_length"
        "Lean net_ser locator_max_bytes <= Live Core MAX_PROTOCOL_MESSAGE_LENGTH"
    ]
  } args ["bounds", "--cost-bounds", "--summary"]
