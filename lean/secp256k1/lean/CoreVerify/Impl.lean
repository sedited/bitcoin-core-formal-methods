import Top.Impl
import Core.DerStrict
import Sha256.Core

namespace CoreVerify

open Top Field Group

def getLen (chHeader : UInt8) : Nat :=
  if chHeader = 2 ∨ chHeader = 3 then 33
  else if chHeader = 4 ∨ chHeader = 6 ∨ chHeader = 7 then 65
  else 0

theorem getLen_le (h : UInt8) : getLen h ≤ 65 := by
  unfold getLen
  split
  · omega
  · split <;> omega

structure U256 where
  data : List UInt8
  hlen : data.length = 32

structure CPubKey where
  vch : List UInt8
  hlen : vch.length = 65

namespace CPubKey

def size (k : CPubKey) : Nat := getLen (k.vch.getD 0 0)

def IsValid (k : CPubKey) : Bool := decide (k.size > 0)

def Invalidate (k : CPubKey) : CPubKey := ⟨0xFF :: k.vch.drop 1, by simp [k.hlen]⟩

def setLen (b : List UInt8) : Nat := if b = [] then 0 else getLen (b.getD 0 0)

theorem setLen_le (b : List UInt8) : setLen b ≤ 65 := by
  unfold setLen
  split
  · omega
  · exact getLen_le _

def Set (k : CPubKey) (b : List UInt8) : CPubKey :=
  if h : setLen b ≠ 0 ∧ setLen b = b.length then
    ⟨b ++ k.vch.drop (setLen b), by
      have := setLen_le b
      simp [k.hlen]
      omega⟩
  else k.Invalidate

def Verify (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej) (k : CPubKey) (hash : U256)
    (vchSig : List UInt8) : Option Bool := do
  if !k.IsValid then return false
  let (ok, pubkey) ← ec_pubkey_parse chk (k.vch.take k.size)
  if ok == 0 then return false
  let (ret, r, s) ← Core.parse_der_lax chk (Core.sigInput vchSig)
  if ret == 0 then return false
  let (_, out) ← signature_normalize chk true (signature_save r s)
  let some sig := out | none
  ecdsa_verify chk ecm sig hash.data pubkey

def CheckLowS (chk : Bool) (vchSig : List UInt8) : Option Bool := do
  let (ret, r, s) ← Core.parse_der_lax chk (Core.sigInput vchSig)
  if ret == 0 then return false
  let (h, _) ← signature_normalize chk false (signature_save r s)
  pure (h == 0)

end CPubKey

namespace XOnlyPubKey

def VerifySchnorr (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej) (hs0 : Libsecp.Sha)
    (keydata : U256) (msg : U256) (sigbytes : List UInt8) : Option Bool :=
  if sigbytes.length ≠ 64 then none
  else do
    let (ok, pubkey) ← xonly_pubkey_parse chk keydata.data
    if ok == 0 then return false
    schnorrsig_verify chk ecm hs0 sigbytes msg.data pubkey

def HASHER_TAPTWEAK (wbuf hbuf : List UInt8) : Option CoreSha.CSHA256 :=
  CoreSha.TaggedHash CoreSha.generic wbuf hbuf CoreSha.tapTweakTag

def ComputeTapTweakHash (tr : CoreSha.TransformType) (hasher : CoreSha.CSHA256) (keydata : U256)
    (merkle_root : Option U256) : Option (List UInt8) :=
  CoreSha.ComputeTapTweakHash tr hasher keydata.data (merkle_root.map U256.data)

def CheckTapTweak (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej) (tr : CoreSha.TransformType)
    (wbuf hbuf : List UInt8) (keydata internal merkle_root : U256) (parity : Bool) : Option Bool := do
  let hasher ← HASHER_TAPTWEAK wbuf hbuf
  let (ok, internal_key) ← xonly_pubkey_parse chk internal.data
  if ok == 0 then return false
  let tweak ← ComputeTapTweakHash tr hasher internal (some merkle_root)
  xonly_pubkey_tweak_add_check chk ecm keydata.data (if parity then 1 else 0) internal_key tweak

end XOnlyPubKey

end CoreVerify
