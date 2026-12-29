import Ffi.Common
import Ser.Impl
import Ecmult.Impl

namespace SecpArea.R_all

open Ser

def okHdr (b : ByteArray) : ByteArray := putFill (b.push 1) 7 0

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  let out := ByteArray.empty
  match sub with
  | 0 => do
    let (r, len, d) ← ecdsa_signature_serialize_der chk (slice b 0 64) (b.get! 64).toNat
    pure (putFill (putBytes (putU64 (putInt out r) (UInt64.ofNat len)) d) (72 - d.length) 0)
  | 1 => do
    let d ← ecdsa_signature_serialize_compact chk (slice b 0 64)
    pure (putBytes out d)
  | 2 => do
    let (d, rc) ← recoverable_signature_serialize_compact chk (slice b 0 65)
    pure (putInt (putBytes out d) rc)
  | 3 => do
    let (r, len, d) ← ec_pubkey_serialize chk (b.get! 65).toNat (slice b 0 64) (b.get! 64 != 0)
    pure (putFill (putBytes (putU64 (putInt (okHdr out) r) (UInt64.ofNat len)) d) (72 - d.length) 0)
  | 4 => do
    let c ← ec_pubkey_cmp chk (slice b 0 64) (slice b 64 64)
    pure (putInt (okHdr out) c)
  | 5 => do
    let (r, d, par) ← xonly_pubkey_from_pubkey chk (slice b 0 64)
    pure (putInt (putBytes (putInt (okHdr out) r) d) par)
  | 6 => do
    let (r, d, par) ← keypair_xonly_pub chk (slice b 0 96)
    pure (putInt (putBytes (putInt (okHdr out) r) d) par)
  | 7 => do
    let (r, d) ← xonly_pubkey_serialize chk (slice b 0 64)
    pure (putBytes (putInt (okHdr out) r) d)
  | 8 => do
    let (r, d) ← ec_seckey_negate chk (slice b 0 32)
    pure (putBytes (putInt out r) d)
  | 9 => do
    let (r, d) ← ec_seckey_tweak_add chk (slice b 0 32) (slice b 32 32)
    pure (putBytes (putInt out r) d)
  | 10 => do
    let (r, d) ← ec_pubkey_tweak_add chk Ecmult.ecmult (slice b 0 64) (slice b 64 32)
    pure (putBytes (putInt (okHdr out) r) d)
  | 11 => do
    let (r, d) ← keypair_xonly_tweak_add chk Ecmult.ecmult (slice b 0 96) (slice b 96 32)
    pure (putBytes (putInt (okHdr out) r) d)
  | _ => none

@[export lean_secp_area_ser]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.R_all
