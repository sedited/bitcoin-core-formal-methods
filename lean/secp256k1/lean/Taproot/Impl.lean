import Ser.Impl
import CoreVerify.Impl

namespace Taproot

open Top Ser CoreVerify

def xonly_pubkey_tweak_add (chk : Bool) (ecm : Ecm) (internal_pubkey tweak32 : List UInt8) :
    Option (Int × List UInt8) := do
  let pk ← xonly_pubkey_load chk internal_pubkey
  let (ret, pk) ← pubkey_tweak_add_helper chk ecm pk tweak32
  if ret then do
    let d ← pubkey_save chk pk
    pure (1, d)
  else pure (0, zeros64)

namespace XOnlyPubKey

def CreateTapTweak (chk : Bool) (ecm : Ecm) (tr : CoreSha.TransformType) (wbuf hbuf : List UInt8) (keydata : U256)
    (merkle_root : Option U256) : Option (Option (List UInt8 × Bool)) := do
  let hasher ← CoreVerify.XOnlyPubKey.HASHER_TAPTWEAK wbuf hbuf
  let (ok, base_point) ← xonly_pubkey_parse chk keydata.data
  if ok == 0 then return none
  let tweak ← CoreVerify.XOnlyPubKey.ComputeTapTweakHash tr hasher keydata merkle_root
  let (r, out) ← xonly_pubkey_tweak_add chk ecm base_point tweak
  if r == 0 then return none
  let (r2, out_xonly, parity) ← xonly_pubkey_from_pubkey chk out
  if r2 == 0 then return none
  let (_, first) ← xonly_pubkey_serialize chk out_xonly
  if !(parity == 0 || parity == 1) then none
  pure (some (first, parity != 0))

end XOnlyPubKey

end Taproot
