import Ffi.Common
import Sign.Impl

namespace SecpArea.S_ecdsa

open Sign

def nBE : List UInt8 := [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
  0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41]

def be4 (x : UInt32) : List UInt8 := [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

def crafted (chk : Bool) (mode arg : Nat) : NonceFp := fun msg32 key32 algo data counter =>
  match mode with
  | 2 =>
    if counter.toNat < arg then
      some (1, if counter.toNat % 4 == 3 then nBE
        else List.replicate 32 (if counter.toNat % 2 == 1 then 0xFF else 0))
    else nonce_function_rfc6979 chk msg32 key32 algo data (counter - UInt32.ofNat arg)
  | 3 => if counter.toNat ≥ arg then some (0, zeros32) else some (1, zeros32)
  | _ => some (1, List.replicate 28 0 ++ be4 (counter + UInt32.ofNat arg))

def fuel : Nat := 64

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let out := ByteArray.empty
  match sub with
  | 0 =>
    let fl := (b.get! 64).toNat
    let cnt : UInt32 := (b.get! 113).toUInt32 ||| (b.get! 114).toUInt32 <<< 8 |||
      (b.get! 115).toUInt32 <<< 16 ||| (b.get! 116).toUInt32 <<< 24
    let (r, n) ← nonce_function_rfc6979 chk (slice b 0 32) (slice b 32 32)
      (if fl % 2 == 1 then some (slice b 65 16) else none)
      (if fl / 2 % 2 == 1 then some (slice b 81 32) else none) cnt
    pure (putBytes (putInt out r) n)
  | 1 =>
    let (ok, r, s, recid) ← ecdsa_sig_sign chk (getCtx b 0) (getSc b 216) (getSc b 248) (getSc b 280)
    pure (putInt (putSc (putSc (putInt out (if ok then 1 else 0)) r) s) recid)
  | 2 | 3 =>
    let p := 216
    let nm := (b.get! (p + 64)).toNat
    let na := (b.get! (p + 65)).toNat
    let nf : Option (NonceFn NonceFp) := if nm == 0 then none else if nm == 1 then some .lib
      else some (.user (crafted chk nm na))
    let data := if b.get! (p + 66) != 0 then some (slice b (p + 67) 32) else none
    let f := if sub == 2 then ecdsa_sign else ecdsa_sign_recoverable
    let (r, d) ← f chk (getCtx b 0) fuel (slice b p 32) (slice b (p + 32) 32) nf data
    pure (putInt (putFill (putBytes (putInt out r) d) (72 - d.length) 0) (if nonce_builtin nf then 1 else 0))
  | _ =>
    let r ← ec_seckey_verify chk (slice b 0 32)
    pure (putInt out r)

@[export lean_secp_area_sign_ecdsa]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.S_ecdsa
