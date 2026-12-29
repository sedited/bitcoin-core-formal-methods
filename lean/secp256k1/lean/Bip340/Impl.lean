import Sha256.Spec
import Scalar.Arith
import Field.Bytes

namespace Bip340

open Sha256 Scalar

structure Sha256Impl where
  State : Type
  initialize_midstate : UInt64 → St → State
  write : State → List UInt8 → State
  finalize : State → Option (List UInt8)

def H3 (I : Sha256Impl) : Prop :=
  ∀ (p : List UInt8) (ws : List (List UInt8)), p.length % 64 = 0 → (p ++ ws.flatten).length < 2 ^ 61 →
    I.finalize (ws.foldl I.write (I.initialize_midstate (UInt64.ofNat p.length) (hashBlocks IV p))) =
      some (sha256 (p ++ ws.flatten))

def schnorrsig_midstate : St :=
  ⟨0x9cecba11, 0x23925381, 0x11679112, 0xd1627e0f, 0x97c87550, 0x003cc765, 0x90f61164, 0x33e9b66a⟩

def schnorrsig_sha256_tagged (I : Sha256Impl) : I.State :=
  I.initialize_midstate 64 schnorrsig_midstate

def schnorrsig_challenge (chk : Bool) (I : Sha256Impl) (r32 msg pubkey32 : List UInt8) : Option Sc := do
  let sha := schnorrsig_sha256_tagged I
  let sha := I.write sha r32
  let sha := I.write sha pubkey32
  let sha := I.write sha msg
  let buf ← I.finalize sha
  let (e, _) ← set_b32 chk (fun i => buf.getD i 0)
  pure e

def specImpl : Sha256Impl where
  State := St × Nat × List UInt8
  initialize_midstate bytes s := (s, bytes.toNat, [])
  write st data := (st.1, st.2.1, st.2.2 ++ data)
  finalize st := some (digest (hashBlocks st.1 (st.2.2 ++ padTail (st.2.1 + st.2.2.length))))

def tagged_hash (tag x : List UInt8) : List UInt8 := sha256 (sha256 tag ++ sha256 tag ++ x)

def int (b : List UInt8) : Nat := Field.bval b

end Bip340
