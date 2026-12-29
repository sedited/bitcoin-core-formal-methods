import Bech32
import ConvertBits
import Bip352.Types
import Bip352.Crypto

namespace Bip352

def encodeSilentPaymentsAddress (hrp : List UInt8) (dest : SilentPaymentsDestination) : Option (List UInt8) :=
  if dest.version ≥ 31 then none
  else if dest.version == 0 && !dest.extensionData.isEmpty then none
  else if !isValidCompressedPubKey dest.scanPubKey then none
  else if !isValidCompressedPubKey dest.spendPubKey then none
  else
    let raw := dest.scanPubKey ++ dest.spendPubKey ++ dest.extensionData
    match StrEncodings.convertBits 8 5 true (raw.map UInt8.toNat) with
    | none => none
    | some words5 =>
      let data5 := dest.version :: words5.map Nat.toUInt8
      let encoded := Bech32.encode .bech32m hrp data5
      if encoded.length > Bech32.CharLimit.silentPayments.toNat then none
      else some encoded

def decodeSilentPaymentsAddress (str : List UInt8) (expectedHrp : List UInt8) : Option SilentPaymentsDestination :=
  let dec := Bech32.decode str .silentPayments
  if dec.encoding != .bech32m then none
  else if dec.hrp != expectedHrp then none
  else
    match dec.data with
    | [] => none
    | ver :: payload5 =>
      match StrEncodings.convertBits 5 8 false (payload5.map UInt8.toNat) with
      | none => none
      | some dataNats =>
        let data := dataNats.map Nat.toUInt8
        if data.length < SILENT_PAYMENTS_V0_DATA_SIZE then none
        else if ver ≥ 31 then none
        else if ver == 0 && data.length != SILENT_PAYMENTS_V0_DATA_SIZE then none
        else
          let scanPk := data.take COMPRESSED_PUBKEY_SIZE
          let spendPk := (data.drop COMPRESSED_PUBKEY_SIZE).take COMPRESSED_PUBKEY_SIZE
          let extData := data.drop SILENT_PAYMENTS_V0_DATA_SIZE
          SilentPaymentsDestination.from scanPk spendPk ver extData

end Bip352
