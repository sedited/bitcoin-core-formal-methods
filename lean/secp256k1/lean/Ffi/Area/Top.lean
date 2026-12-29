import Ffi.Common
import Top.Impl
import Ecmult.Impl

namespace SecpArea.T_all

open Top

def h0 : Libsecp.Sha := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, List.replicate 64 0, 0⟩

def head : ByteArray := ByteArray.empty.push 1

def outIntData : Int × List UInt8 → ByteArray
  | (r, d) => putBytes (putInt head r) d

def outBool (r : Bool) : ByteArray := putInt head (if r then 1 else 0)

def outNorm : Int × Option (List UInt8) → ByteArray
  | (r, some d) => putBytes ((putInt head r).push 1) d
  | (r, none) => putBytes ((putInt head r).push 0) zeros64

def cInt (b : ByteArray) (o : Nat) : Int := (getU64 b o).toUInt32.toInt32.toInt

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => outIntData <$> ec_pubkey_parse chk (slice b 1 (b.get! 0).toNat)
  | 1 => outIntData <$> xonly_pubkey_parse chk (slice b 0 32)
  | 2 => outIntData <$> signature_parse_compact chk (slice b 0 64)
  | 3 => outNorm <$> signature_normalize chk (b.get! 0 != 0) (slice b 1 64)
  | 4 => outBool <$> ecdsa_verify chk Ecmult.ecmult (slice b 0 64) (slice b 64 32) (slice b 96 64)
  | 5 =>
    let len := (b.get! 128).toNat + 256 * (b.get! 129).toNat
    outBool <$> schnorrsig_verify chk Ecmult.ecmult h0 (slice b 0 64) (slice b 130 len) (slice b 64 64)
  | _ =>
    outBool <$> xonly_pubkey_tweak_add_check chk Ecmult.ecmult (slice b 0 32) (cInt b 32) (slice b 40 64) (slice b 104 32)

@[export lean_secp_area_top]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.T_all
