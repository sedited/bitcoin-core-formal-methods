import Ffi.Common
import Sha256.Core

namespace SecpArea.L_sha256_core

def maxCh : Nat := 1500

def zeros : List UInt8 := List.replicate 64 0

def chunks (m : List UInt8) : List Nat → List (List UInt8)
  | [] => []
  | c :: cs => m.take c :: chunks (m.drop c) cs

def hash (pre : List UInt8) (ws : List (List UInt8)) : Option (List UInt8) := do
  let h := CoreSha.create zeros
  let h ← if pre.isEmpty then pure h else CoreSha.Write CoreSha.generic h pre
  let h ← ws.foldlM (fun h d => CoreSha.Write CoreSha.generic h d) h
  let (out, _) ← CoreSha.Finalize CoreSha.generic h
  pure out

def write (b : ByteArray) : Option ByteArray := do
  let len := (getU64 b 0).toNat
  let k := (getU64 b 8).toNat
  let n := (getU64 b 16).toNat
  let cs := (List.range n).map fun i => (b.get! (24 + 2 * i)).toNat + 256 * (b.get! (25 + 2 * i)).toNat
  let m := slice b (24 + 2 * maxCh) len
  let d ← hash (m.take (64 * k)) (chunks (m.drop (64 * k)) cs)
  pure (putBytes (putBytes ByteArray.empty d) (Sha256.sha256 m))

def tweak (b : ByteArray) : Option ByteArray := do
  let key := slice b 0 32
  let root := if b.get! 32 == 0 then none else some (slice b 33 32)
  let hasher ← CoreSha.TaggedHash CoreSha.generic zeros zeros CoreSha.tapTweakTag
  let d ← CoreSha.ComputeTapTweakHash CoreSha.generic hasher key root
  pure (putBytes (putBytes ByteArray.empty d) (CoreSha.taggedHashSpec CoreSha.tapTweakTag (key ++ root.getD [])))

@[export lean_secp_area_sha256_core]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (if q.sub < 4 then write q.body else tweak q.body)

end SecpArea.L_sha256_core
