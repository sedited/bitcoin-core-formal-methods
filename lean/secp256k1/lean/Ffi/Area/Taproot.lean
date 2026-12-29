import Ffi.Common
import Taproot.Impl
import Ecmult.Impl

namespace SecpArea.P_all

open Taproot CoreVerify

def u256 (l : List UInt8) : U256 :=
  if h : l.length = 32 then ⟨l, h⟩ else ⟨List.replicate 32 0, by simp⟩

def buf64 : List UInt8 := List.replicate 64 0

def check (chk : Bool) (q key mr : U256) (parity : Bool) : Option Bool :=
  XOnlyPubKey.CheckTapTweak chk Ecmult.ecmult CoreSha.generic buf64 buf64 q key mr parity

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray := do
  if sub == 0 then
    let (r, d) ← xonly_pubkey_tweak_add chk Ecmult.ecmult (slice b 0 64) (slice b 64 32)
    pure (putBytes (putInt ByteArray.empty r) d)
  else if sub == 1 then
    let key := u256 (slice b 0 32)
    let mr := u256 (slice b 33 32)
    let present := b.get! 32 != 0
    let t ← XOnlyPubKey.CreateTapTweak chk Ecmult.ecmult CoreSha.generic buf64 buf64 key
      (if present then some mr else none)
    match t with
    | none => pure (putU64 (putFill (putU64 ByteArray.empty 0) 40 0) 2)
    | some (q, parity) =>
      let c : UInt64 ← if present then (fun ok => if ok then 1 else 0) <$> check chk (u256 q) key mr parity
        else pure 2
      pure (putU64 (putU64 (putBytes (putU64 ByteArray.empty 1) q) (if parity then 1 else 0)) c)
  else
    let ok ← check chk (u256 (slice b 0 32)) (u256 (slice b 32 32)) (u256 (slice b 64 32)) (b.get! 96 != 0)
    pure (putU64 ByteArray.empty (if ok then 1 else 0))

@[export lean_secp_area_taproot]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.P_all
