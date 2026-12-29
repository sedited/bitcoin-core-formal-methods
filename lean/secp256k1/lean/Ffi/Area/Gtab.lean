import Ffi.Common
import GTable.Data

namespace SecpArea.L_gtab

def tab : Array (Nat × Nat) := (GTable.table1 ++ GTable.table2).toArray

def putN (b : ByteArray) (x : Nat) : ByteArray :=
  (List.range 4).foldl (fun b k => putU64 b (UInt64.ofNat (x >>> (64 * k)))) b

def step (b : ByteArray) : Option ByteArray :=
  let n := tab.size / 64
  let c := (getU64 b 0).toNat % n
  some ((List.range 64).foldl (fun o k => let (x, y) := tab[c * 64 + k]!; putN (putN o x) y) ByteArray.empty)

@[export lean_secp_area_gtab]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.body)

end SecpArea.L_gtab
