import Ffi.Area.MaggenGen
import MagGen.MusigImpl

namespace SecpArea.MG_musig

open Field Group Scalar Ecmult MagGen SecpArea.Maggen

def opt (b : ByteArray) (f : Nat) (o n : Nat) : Option (List UInt8) := if getU64 b f != 0 then some (slice b o n) else none

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 => do
    let (r, secnonce, pubnonce, secrand) ← musig_nonce_gen chk prec (getCtx b 0) (List.replicate 132 0x55)
      (slice b 216 32) (opt b 608 248 32) (slice b 280 64) (opt b 616 344 32) (opt b 624 408 197) (opt b 632 376 32)
    pure (putBytes (putBytes (putBytes (putInt ByteArray.empty r) secnonce) pubnonce) secrand)
  | _ => do
    let n := (getU64 b 0).toNat
    let pks := (List.range n).map (fun i => slice b (24 + 64 * i) 64)
    let (r, agg, cache) ← musig_pubkey_agg chk (getU64 b 8 != 0) (getU64 b 16 != 0) pks
    pure (putBytes (putBytes (putInt ByteArray.empty r) (agg.getD Top.zeros64)) (cache.getD (List.replicate 197 0)))

@[export lean_secp_area_maggen_musig]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.MG_musig
