import Ffi.Common
import Ell.Impl

namespace SecpArea.W_core

open MagGen Ell

def fuel : Nat := 1024

def ctx0 : GenCtx := ⟨0, ⟨0, 0, 0, 0⟩, ⟨⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩, 0⟩, ⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩⟩

def ctxOf (chk : Bool) : GenCtx := (ecmult_gen_context_build chk Sign.prec ctx0).getD ctx0

def ctxPlain : GenCtx := ctxOf false

def ctxVerify : GenCtx := ctxOf true

def key (chk : Bool) (k : List UInt8) : Option CoreSign.CKey := CoreSign.CKey.Set chk CoreSign.CKey.default k true

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  let cctx := if chk then ctxVerify else ctxPlain
  match sub with
  | 0 => do
    let e ← EllSwiftCreate chk cctx fuel (← key chk (slice b 0 32)) (slice b 32 32)
    pure (putBytes ByteArray.empty e)
  | 1 => do
    let s ← ComputeBIP324ECDHSecret chk (← key chk (slice b 0 32)) (slice b 32 64) (slice b 96 64) (b.get! 160 != 0)
    pure (putBytes ByteArray.empty s)
  | 2 => do
    let s ← ComputeBIP324ECDHSecret chk (← key chk (slice b 0 32)) (slice b 32 64) (slice b 96 64) (b.get! 160 != 0)
    pure ((putBytes ByteArray.empty s).push 1)
  | _ => do
    let ka ← key chk (slice b 0 32)
    let kb ← key chk (slice b 32 32)
    let ea ← EllSwiftCreate chk cctx fuel ka (slice b 64 32)
    let eb ← EllSwiftCreate chk cctx fuel kb (slice b 96 32)
    let si ← ComputeBIP324ECDHSecret chk ka eb ea true
    let sr ← ComputeBIP324ECDHSecret chk kb ea eb false
    pure (putBytes ByteArray.empty (ea ++ eb ++ si ++ sr))

@[export lean_secp_area_ell_core]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.W_core
