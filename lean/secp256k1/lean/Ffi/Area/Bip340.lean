import Ffi.Common
import Bip340.LibsecpImpl
import MagGen.RngImpl

namespace SecpArea.L_bip340

open Bip340

def getU32 (b : ByteArray) (o : Nat) : UInt32 := (getU64 b o).toUInt32

def challenge (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let len := (getU64 b 0).toNat
  let e ← schnorrsig_challenge chk (libsecpImpl chk MagGen.freshSha) (slice b 8 32) (slice b 72 len) (slice b 40 32)
  let d ← Scalar.get_b32 chk e
  pure (putBytes ByteArray.empty d)

def midstate (chk : Bool) (b : ByteArray) : Option ByteArray := do
  let I := libsecpImpl chk MagGen.freshSha
  let st : Sha256.St := ⟨getU32 b 80, getU32 b 84, getU32 b 88, getU32 b 92, getU32 b 96, getU32 b 100,
    getU32 b 104, getU32 b 108⟩
  let sha := I.initialize_midstate (getU64 b 72) st
  let sha := I.write sha (slice b 8 32)
  let sha := I.write sha (slice b 40 32)
  let sha := I.write sha (slice b 112 (getU64 b 0).toNat)
  let buf ← I.finalize sha
  let (e, _) ← Scalar.set_b32 chk (fun i => buf.getD i 0)
  let d ← Scalar.get_b32 chk e
  pure (putBytes ByteArray.empty d)

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  if sub == 1 then midstate chk b else challenge chk b

@[export lean_secp_area_bip340]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.L_bip340
