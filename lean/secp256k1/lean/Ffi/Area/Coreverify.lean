import Ffi.Common
import CoreVerify.Impl
import Ecmult.Impl

namespace SecpArea.V_all

open CoreVerify

def u256 (l : List UInt8) : U256 :=
  if h : l.length = 32 then ⟨l, h⟩ else ⟨List.replicate 32 0, by simp⟩

def zeroKey : CPubKey := ⟨List.replicate 65 0, by simp⟩

def hs0 : Libsecp.Sha := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0⟩, List.replicate 64 0, 0⟩

def buf0 : List UInt8 := List.replicate 64 0

def bit (r : Bool) : ByteArray := ByteArray.empty.push (if r then 1 else 0)

def schnorr (chk : Bool) (b : ByteArray) (o n : Nat) : Option Bool :=
  XOnlyPubKey.VerifySchnorr chk Ecmult.ecmult hs0 (u256 (slice b 0 32)) (u256 (slice b 32 32)) (slice b o n)

def step (sub : Nat) (chk : Bool) (b : ByteArray) : Option ByteArray :=
  match sub with
  | 0 =>
    let k := zeroKey.Set (slice b 1 (b.get! 0).toNat)
    bit <$> k.Verify chk Ecmult.ecmult (u256 (slice b 71 32)) (slice b 104 (b.get! 103).toNat)
  | 1 => bit <$> schnorr chk b 64 64
  | 2 => bit <$> schnorr chk b 65 (b.get! 64).toNat
  | 7 => (fun r => (bit r).push 1) <$> schnorr chk b 64 64
  | _ =>
    bit <$> XOnlyPubKey.CheckTapTweak chk Ecmult.ecmult CoreSha.generic buf0 buf0 (u256 (slice b 0 32))
      (u256 (slice b 32 32)) (u256 (slice b 64 32)) ((b.get! 96) &&& 1 == 1)

@[export lean_secp_area_coreverify]
def run (b : ByteArray) : ByteArray :=
  let q := decode b
  reply (step q.sub q.chk q.body)

end SecpArea.V_all
