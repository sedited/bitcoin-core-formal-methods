import Ffi.Common
import Sha256.CoreD64
import Sha256.CoreHash256

namespace SecpArea.D_all

open CoreSha

def maxBlocks : Nat := 126

def hCh : Nat := 16

def hMsg : Nat := hCh + 8 * 64 + 1

def zeros : List UInt8 := List.replicate 64 0

def spec64 : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | n + 1, m => Sha256.sha256 (Sha256.sha256 (m.take 64)) ++ spec64 n (m.drop 64)

def way (n : Nat) : TransformD64Type := fun inp => SHA256D64 standardSel inp n

def wrap : TransformD64Type := TransformD64Wrapper generic

def sel : Nat → D64Sel
  | 1 => ⟨wrap, none, some (way 4), none⟩
  | 2 => ⟨wrap, none, some (way 4), some (way 8)⟩
  | 3 => ⟨wrap, some (way 2), none, none⟩
  | _ => standardSel

def d64 (s : Nat) (b : ByteArray) : Option ByteArray := do
  let n := (getU64 b 0).toNat
  let m := slice b 10 (64 * n)
  let r ← SHA256D64 (sel s) m n
  pure (putFill (putBytes (putBytes ByteArray.empty r) (spec64 n m)) (64 * (maxBlocks - n)) 0)

def chunks (m : List UInt8) : List Nat → List (List UInt8)
  | [] => []
  | c :: cs => m.take c :: chunks (m.drop c) cs

def chash (ws : List (List UInt8)) : Option (List UInt8) := do
  let h ← ws.foldlM (fun h d => h.Write generic d) (CHash256.create zeros)
  let (out, _) ← h.Finalize generic
  pure out

def hashRec (b : ByteArray) : Option ByteArray := do
  let len := (getU64 b 0).toNat
  let n := (getU64 b 8).toNat
  let cs := (List.range n).map fun i => (getU64 b (hCh + 8 * i)).toNat
  let m := slice b hMsg len
  let k := cs.headD 0
  let c ← chash (chunks m cs)
  let h1 ← Hash1 generic zeros m
  let h2 ← Hash2 generic zeros (m.take k) (m.drop k)
  let s := Sha256.sha256 (Sha256.sha256 m)
  pure (putBytes ByteArray.empty (c ++ h1 ++ h2 ++ s ++ s ++ s))

def step (sub : Nat) (b : ByteArray) : Option ByteArray :=
  if sub < 4 then d64 sub b else hashRec b

@[export lean_secp_area_sha256d64]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.body)

end SecpArea.D_all
