import Ffi.Common
import Sha256.Libsecp
import Sha256.Spec

namespace SecpArea.L_sha256_secp

def maxCh : Nat := 1500

def zeros : List UInt8 := List.replicate 64 0

def chunks (m : List UInt8) : List Nat → List (List UInt8)
  | [] => []
  | c :: cs => m.take c :: chunks (m.drop c) cs

def hash (chk : Bool) (pre : List UInt8) (ws : List (List UInt8)) : Option (List UInt8) := do
  let h0 : Libsecp.Sha := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, zeros, 0⟩
  let h ← if pre.isEmpty then pure (Libsecp.sha256_initialize h0) else do
    let p ← Libsecp.sha256_write chk Libsecp.sha256_transform (Libsecp.sha256_initialize h0) pre
    Libsecp.sha256_initialize_midstate chk h0 (UInt64.ofNat pre.length) p.s
  let h ← ws.foldlM (fun h d => Libsecp.sha256_write chk Libsecp.sha256_transform h d) h
  let (out, _) ← Libsecp.sha256_finalize chk Libsecp.sha256_transform h
  pure out

def step (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let len := (getU64 b 0).toNat
  let k := (getU64 b 8).toNat
  let n := (getU64 b 16).toNat
  let cs := (List.range n).map fun i => (b.get! (24 + 2 * i)).toNat + 256 * (b.get! (25 + 2 * i)).toNat
  let m := slice b (24 + 2 * maxCh) len
  let d ← hash chk (m.take (64 * k)) (chunks (m.drop (64 * k)) cs)
  pure (putBytes (putBytes ByteArray.empty d) (Sha256.sha256 m))

@[export lean_secp_area_sha256_secp]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.chk q.body)

end SecpArea.L_sha256_secp
