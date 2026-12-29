import Ser.Impl
import MagConst.Impl
import CoreVerify.Impl

namespace CoreSign

open Field Group Scalar MagGen Top Sign Ser CoreVerify

structure CKey where
  data : Option (List UInt8)
  compressed : Bool

def CKey.default : CKey := ⟨none, false⟩

def CKey.IsValid (key : CKey) : Bool := key.data.isSome

def CKey.Check (chk : Bool) (vch : List UInt8) : Option Bool := do
  let ret ← ec_seckey_verify chk vch
  pure (ret != 0)

def CKey.Set (chk : Bool) (key : CKey) (vch : List UInt8) (fCompressedIn : Bool) : Option CKey := do
  if vch.length ≠ 32 then return { key with data := none }
  let ok ← CKey.Check chk vch
  if ok then pure ⟨some vch, fCompressedIn⟩ else pure { key with data := none }

def zeros28 : List UInt8 := List.replicate 28 0

def writeLE32 (x : UInt32) : List UInt8 := [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8]

def SigHasLowR (chk : Bool) (sig : List UInt8) : Option Bool := do
  let compact_sig ← ecdsa_signature_serialize_compact chk sig
  pure (compact_sig.getD 0 0 < 0x80)

def grind_loop (chk : Bool) (ctx : GenCtx) (fuel : Nat) (hash kd : List UInt8) (grind : Bool) :
    Nat → UInt32 → Int × List UInt8 → Option (Int × List UInt8)
  | 0, _, _ => none
  | g + 1, counter, (ret, sig) => do
    if ret == 0 then return (ret, sig)
    let low ← SigHasLowR chk sig
    if low || !grind then return (ret, sig)
    let counter := counter + 1
    let (ret, sig) ← ecdsa_sign chk ctx fuel hash kd none (some (writeLE32 counter ++ zeros28))
    grind_loop chk ctx fuel hash kd grind g counter (ret, sig)

def sign_check (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (hash kd sig : List UInt8) : Option (List UInt8) := do
  let (_, len, der) ← ecdsa_signature_serialize_der chk sig 72
  let (r2, pk) ← ec_pubkey_create chk ctx kd
  if r2 == 0 then none
  let ok ← ecdsa_verify chk ecm sig hash pk
  if !ok then none
  pure (der.take len)

def CKey.Sign (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (fuel gfuel : Nat) (key : CKey) (hash : List UInt8) (grind : Bool)
    (test_case : UInt32) : Option (Bool × List UInt8) :=
  match key.data with
  | none => pure (false, [])
  | some kd => do
    let extra := writeLE32 test_case ++ zeros28
    let (ret, sig) ← ecdsa_sign chk ctx fuel hash kd none (if !grind && test_case != 0 then some extra else none)
    let (ret, sig) ← grind_loop chk ctx fuel hash kd grind gfuel 0 (ret, sig)
    if ret == 0 then none
    let vchSig ← sign_check chk ctx ecm hash kd sig
    pure (true, vchSig)

def CKey.GetPubKey (chk : Bool) (ctx : GenCtx) (key : CKey) (init : CPubKey) : Option CPubKey :=
  match key.data with
  | none => none
  | some kd => do
    let (ret, pubkey) ← ec_pubkey_create chk ctx kd
    if ret == 0 then none
    let (_, clen, out) ← ec_pubkey_serialize chk 65 pubkey key.compressed
    let vch := out ++ init.vch.drop out.length
    if h : vch.length = 65 then
      let result : CPubKey := ⟨vch, h⟩
      if result.size ≠ clen then none
      if !result.IsValid then none
      pure result
    else none

def compact_check (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (hash kd rsig : List UInt8) : Option Unit := do
  let (r2, epk) ← ec_pubkey_create chk ctx kd
  if r2 == 0 then none
  let (r3, rpk) ← MagConst.ecdsa_recover chk ecm rsig hash
  if r3 == 0 then none
  let c ← ec_pubkey_cmp chk epk rpk
  if c ≠ 0 then none
  pure ()

def CKey.SignCompact (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (fuel : Nat) (key : CKey) (hash : List UInt8) :
    Option (Bool × List UInt8) :=
  match key.data with
  | none => pure (false, [])
  | some kd => do
    let (ret, rsig) ← ecdsa_sign_recoverable chk ctx fuel hash kd none none
    if ret == 0 then none
    let (c64, rec) ← recoverable_signature_serialize_compact chk rsig
    let header : UInt8 := (27 + rec + (if key.compressed then 4 else 0)).toNat.toUInt8
    compact_check chk ctx ecm hash kd rsig
    pure (true, header :: c64)

def CPubKey.RecoverCompact (chk : Bool) (ecm : Ecm) (pk : CPubKey) (hash vchSig : List UInt8) :
    Option (Bool × CPubKey) := do
  if vchSig.length ≠ 65 then return (false, pk)
  let recid := ((vchSig.getD 0 0 - 27) &&& 3).toNat
  let fComp := (vchSig.getD 0 0 - 27) &&& 4 != 0
  let (r1, sig) ← MagConst.recoverable_signature_parse_compact chk (vchSig.drop 1) (recid : Int)
  if r1 == 0 then return (false, pk)
  let (r2, pubkey) ← MagConst.ecdsa_recover chk ecm sig hash
  if r2 == 0 then return (false, pk)
  let (_, publen, pub) ← ec_pubkey_serialize chk 65 pubkey fComp
  pure (true, pk.Set (pub.take publen))

def isCompressed (k : CPubKey) : Bool := k.size == 33

def isNull (l : List UInt8) : Bool := l.all (· == 0)

def tweak_keypair (chk : Bool) (ecm : Ecm) (wbuf hbuf : List UInt8) (kp mr : List UInt8) : Option (Option (List UInt8)) := do
  let (r1, xpk, _) ← keypair_xonly_pub chk kp
  if r1 == 0 then none
  let (r2, pkb) ← xonly_pubkey_serialize chk xpk
  if r2 == 0 then none
  let hasher ← CoreSha.TaggedHash CoreSha.generic wbuf hbuf CoreSha.tapTweakTag
  let tweak ← CoreSha.ComputeTapTweakHash CoreSha.generic hasher pkb (if isNull mr then none else some mr)
  let (ok, kp) ← keypair_xonly_tweak_add chk ecm kp tweak
  pure (if ok != 0 then some kp else none)

def KeyPair.ctor (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (wbuf hbuf : List UInt8) (key : List UInt8)
    (merkle_root : Option (List UInt8)) : Option (Option (List UInt8)) := do
  let (ok, kp) ← keypair_create chk ctx key
  if ok == 0 then return none
  match merkle_root with
  | none => pure (some kp)
  | some mr => tweak_keypair chk ecm wbuf hbuf kp mr

def KeyPair.default : Option (List UInt8) := none

def KeyPair.assign (self other : Option (List UInt8)) : Option (List UInt8) :=
  match self, other with
  | some _, some o => some o
  | none, some o => some o
  | _, none => none

def KeyPair.copy (other : Option (List UInt8)) : Option (List UInt8) := KeyPair.assign KeyPair.default other

def KeyPair.move (other : Option (List UInt8)) : Option (List UInt8) × Option (List UInt8) := (other, none)

def KeyPair.moveAssign (self other : Option (List UInt8)) : Option (List UInt8) × Option (List UInt8) :=
  match self, other with
  | some _, o => (o, none)
  | none, o => (o, none)

def CKey.ComputeKeyPair (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (wbuf hbuf : List UInt8) (key : CKey)
    (merkle_root : Option (List UInt8)) : Option (Option (List UInt8)) := do
  let some kd := key.data | none
  KeyPair.ctor chk ctx ecm wbuf hbuf kd merkle_root

def KeyPair.SignSchnorr (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (kp : Option (List UInt8)) (hash aux : List UInt8) :
    Option (Bool × Option (List UInt8)) :=
  match kp with
  | none => pure (false, none)
  | some kp => do
    let (ret, sig) ← schnorrsig_sign32 chk ctx hash kp (some aux)
    let ok ← if ret != 0 then do
        let (r1, xpk, _) ← keypair_xonly_pub chk kp
        let v ← schnorrsig_verify chk ecm freshSha sig hash xpk
        pure (r1 != 0 && v)
      else pure false
    pure (ok, some (if ok then sig else List.replicate 64 0))

def CKey.SignSchnorr (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (wbuf hbuf : List UInt8) (key : CKey) (hash : List UInt8)
    (merkle_root : Option (List UInt8)) (aux : List UInt8) : Option (Bool × Option (List UInt8)) := do
  let kp ← CKey.ComputeKeyPair chk ctx ecm wbuf hbuf key merkle_root
  KeyPair.SignSchnorr chk ctx ecm kp hash aux

def CKey.VerifyPubKey (chk : Bool) (ctx : GenCtx) (ecm : Ecm) (fuel gfuel : Nat) (key : CKey) (pubkey : CPubKey)
    (hash : U256) : Option Bool :=
  if isCompressed pubkey ≠ key.compressed then pure false
  else do
    let (_, vchSig) ← CKey.Sign chk ctx ecm fuel gfuel key hash.data true 0
    pubkey.Verify chk ecm hash vchSig

end CoreSign
