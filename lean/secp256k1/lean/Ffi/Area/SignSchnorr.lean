import Ffi.Common
import Sign.Impl

namespace SecpArea.S_schnorr

open Sign

def nBE : List UInt8 := [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFE,
  0xBA, 0xAE, 0xDC, 0xE6, 0xAF, 0x48, 0xA0, 0x3B, 0xBF, 0xD2, 0x5E, 0x8C, 0xD0, 0x36, 0x41, 0x41]

def addSmallBE (l : List UInt8) (d : Nat) : List UInt8 :=
  let v := l.foldl (fun a x => 256 * a + x.toNat) 0 + d
  (List.range 32).map fun i => (v / 256 ^ (31 - i) % 256).toUInt8

def hard (mode arg : Nat) : NonceFpH := fun _ _ _ _ _ =>
  match mode with
  | 2 => some (1, zeros32)
  | 3 => some (0, [])
  | 4 => some (1, nBE)
  | _ => some (1, addSmallBE nBE arg)

def one32 : List UInt8 := List.replicate 31 0 ++ [1]

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let out := ByteArray.empty
  if sub == 0 then
    let q := 102
    let len := (b.get! 0).toNat
    let am := (b.get! (q + 64)).toNat
    let algo := if am == 0 then none else if am == 1 then some bip340_algo
      else some (slice b (q + 66) (b.get! (q + 65)).toNat)
    let data := if b.get! (q + 86) != 0 then some (slice b (q + 87) 32) else none
    let (r, n) ← nonce_function_bip340 chk (slice b 2 len) (slice b q 32) (slice b (q + 32) 32) algo data
    pure (putFill (putBytes (putInt out r) n) (32 - n.length) 0)
  else
    let ctx := getCtx b 0
    let p := 216
    let q := p + 102
    let len := (b.get! p).toNat
    let key := slice b q 32
    let mode := (b.get! (q + 32)).toNat
    let arg := (b.get! (q + 33)).toNat
    let aux := if b.get! (q + 35) != 0 then some (slice b (q + 36) 32) else none
    let kp ← match ← keypair_create chk ctx key with
      | (1, d) => pure d
      | (_, d) =>
        if b.get! (q + 34) != 0 then pure d
        else do
          let (_, d1) ← keypair_create chk ctx one32
          pure (key ++ d1.drop 32)
    let nf : Option (NonceFn NonceFpH) := if mode == 9 then some (.user (nonce_function_bip340_fp chk))
      else if mode == 7 then some .lib else if mode ≥ 6 then none else some (.user (hard mode arg))
    let ep : Option SchnorrsigExtraparams := if mode == 1 then none else some ⟨slice b (q + 68) 4, nf, aux⟩
    let (r, d) ←
      if mode == 0 then schnorrsig_sign32 chk ctx (slice b (p + 2) 32) kp aux
      else schnorrsig_sign_custom chk ctx (slice b (p + 2) len) kp ep
    let used := if mode == 0 then schnorrsig_sign32_noncefp else (schnorrsig_custom_params ep).1
    pure (putInt (putBytes (putInt out r) d) (if nonce_builtin used then 1 else 0))

@[export lean_secp_area_sign_schnorr]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.S_schnorr
