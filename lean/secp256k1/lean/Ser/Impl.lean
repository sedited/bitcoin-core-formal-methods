import Sign.Impl

namespace Ser

open Field Group Scalar MagGen Top Sign

abbrev Ecm := Bool → Gej → Sc → Sc → Option Gej

def der_strip : List UInt8 → List UInt8
  | a :: b :: t => if a == 0 && b < 0x80 then der_strip (b :: t) else a :: b :: t
  | l => l

def sig_serialize (chk : Bool) (size : Nat) (ar as_ : Sc) : Option (Int × Nat × List UInt8) := do
  let r ← get_b32 chk ar
  let s ← get_b32 chk as_
  let rp := der_strip (0 :: r)
  let sp := der_strip (0 :: s)
  let lenR := rp.length
  let lenS := sp.length
  if size < 6 + lenS + lenR then return (0, 6 + lenS + lenR, [])
  pure (1, 6 + lenS + lenR, [0x30, (4 + lenS + lenR).toUInt8, 0x02, lenR.toUInt8] ++ rp ++
    [0x02, lenS.toUInt8] ++ sp)

def ecdsa_signature_serialize_der (chk : Bool) (sig : List UInt8) (outputlen : Nat) :
    Option (Int × Nat × List UInt8) := do
  let (r, s) := signature_load sig
  sig_serialize chk outputlen r s

def ecdsa_signature_serialize_compact (chk : Bool) (sig : List UInt8) : Option (List UInt8) := do
  let (r, s) := signature_load sig
  let a ← get_b32 chk r
  let b ← get_b32 chk s
  pure (a ++ b)

def recoverable_signature_serialize_compact (chk : Bool) (sig : List UInt8) : Option (List UInt8 × Int) := do
  let (r, s) := signature_load sig
  let recid : Int := (sig.getD 64 0).toNat
  let a ← get_b32 chk r
  let b ← get_b32 chk s
  pure (a ++ b, recid)

def ge_serialize33 (chk : Bool) (elem : Ge) : Option (List UInt8) := do
  ge_verify chk elem
  Modinv.vcheck chk (elem.infinity == 0)
  let x ← fe_normalize_var chk elem.x
  let y ← fe_normalize_var chk elem.y
  let o ← fe_is_odd chk y
  let b ← fe_get_b32 chk x
  ge_verify chk ⟨x, y, elem.infinity⟩
  pure ((if o != 0 then 0x03 else 0x02) :: b)

def ge_serialize65 (chk : Bool) (elem : Ge) : Option (List UInt8) := do
  ge_verify chk elem
  Modinv.vcheck chk (elem.infinity == 0)
  let x ← fe_normalize_var chk elem.x
  let y ← fe_normalize_var chk elem.y
  let bx ← fe_get_b32 chk x
  let by_ ← fe_get_b32 chk y
  ge_verify chk ⟨x, y, elem.infinity⟩
  pure (0x04 :: (bx ++ by_))

def ec_pubkey_serialize (chk : Bool) (outputlen : Nat) (pubkey : List UInt8) (compressed : Bool) :
    Option (Int × Nat × List UInt8) := do
  if outputlen < (if compressed then 33 else 65) then none
  let q ← pubkey_load chk pubkey
  if compressed then do
    let o ← ge_serialize33 chk q
    pure (1, 33, o)
  else do
    let o ← ge_serialize65 chk q
    pure (1, 65, o)

def ec_pubkey_cmp (chk : Bool) (pk0 pk1 : List UInt8) : Option Int := do
  let (_, _, a) ← ec_pubkey_serialize chk 33 pk0 true
  let (_, _, b) ← ec_pubkey_serialize chk 33 pk1 true
  pure (memcmp_var a b)

def extrakeys_ge_even_y (chk : Bool) (r : Ge) : Option (Ge × Int) := do
  let inf ← ge_is_infinity chk r
  Modinv.vcheck chk (inf == 0)
  let o ← fe_is_odd chk r.y
  if o != 0 then do
    let y ← fe_negate_unchecked chk r.y 1
    pure ({ r with y := y }, 1)
  else pure (r, 0)

def xonly_pubkey_from_pubkey (chk : Bool) (pubkey : List UInt8) : Option (Int × List UInt8 × Int) := do
  let pk ← pubkey_load chk pubkey
  let (pk, parity) ← extrakeys_ge_even_y chk pk
  let d ← xonly_pubkey_save chk pk
  pure (1, d, parity)

def keypair_xonly_pub (chk : Bool) (keypair : List UInt8) : Option (Int × List UInt8 × Int) := do
  let pk ← pubkey_load chk (keypair.drop 32)
  let (pk, parity) ← extrakeys_ge_even_y chk pk
  let d ← xonly_pubkey_save chk pk
  pure (1, d, parity)

def xonly_pubkey_serialize (chk : Bool) (pubkey : List UInt8) : Option (Int × List UInt8) := do
  let pk ← xonly_pubkey_load chk pubkey
  let b ← fe_get_b32 chk pk.x
  pure (1, b)

def ec_seckey_negate (chk : Bool) (seckey : List UInt8) : Option (Int × List UInt8) := do
  let (sec, ret) ← set_b32_seckey chk (at32 seckey 0)
  let sec ← scalar_cmov chk sec MagGen.scalar_zero (if ret then 0 else 1)
  let sec ← negate chk sec
  let b ← get_b32 chk sec
  pure (if ret then 1 else 0, b)

def eckey_seckey_tweak_add (chk : Bool) (key tweak : Sc) : Option (Bool × Sc) := do
  let (key, _) ← add chk key tweak
  let z ← is_zero chk key
  pure (!z, key)

def ec_seckey_tweak_add_helper (chk : Bool) (sec : Sc) (tweak32 : List UInt8) : Option (Bool × Sc) := do
  let (term, overflow) ← set_b32 chk (at32 tweak32 0)
  let (r, sec) ← eckey_seckey_tweak_add chk sec term
  pure ((overflow == 0) && r, sec)

def ec_seckey_tweak_add (chk : Bool) (seckey tweak32 : List UInt8) : Option (Int × List UInt8) := do
  let (sec, ret) ← set_b32_seckey chk (at32 seckey 0)
  let (r2, sec) ← ec_seckey_tweak_add_helper chk sec tweak32
  let ret := ret && r2
  let sec ← scalar_cmov chk sec MagGen.scalar_zero (if ret then 0 else 1)
  let b ← get_b32 chk sec
  pure (if ret then 1 else 0, b)

def pubkey_tweak_add_helper (chk : Bool) (ecm : Ecm) (p : Ge) (tweak32 : List UInt8) : Option (Bool × Ge) := do
  let (term, overflow) ← set_b32 chk (at32 tweak32 0)
  if overflow != 0 then return (false, p)
  let q ← eckey_pubkey_tweak_add chk ecm p term
  match q with
  | some q => pure (true, q)
  | none => pure (false, p)

def ec_pubkey_tweak_add (chk : Bool) (ecm : Ecm) (pubkey tweak32 : List UInt8) : Option (Int × List UInt8) := do
  let p ← pubkey_load chk pubkey
  let (ret, p) ← pubkey_tweak_add_helper chk ecm p tweak32
  if ret then do
    let d ← pubkey_save chk p
    pure (1, d)
  else pure (0, zeros64)

def keypair_xonly_tweak_add (chk : Bool) (ecm : Ecm) (keypair tweak32 : List UInt8) : Option (Int × List UInt8) := do
  let (sk, pk) ← keypair_load chk keypair
  let (pk, y_parity) ← extrakeys_ge_even_y chk pk
  let sk ← neg_if chk sk (y_parity == 1)
  let (r1, sk) ← ec_seckey_tweak_add_helper chk sk tweak32
  let (r2, pk) ← pubkey_tweak_add_helper chk ecm pk tweak32
  let ret := r1 && r2
  if ret then do
    let kp ← keypair_save chk sk pk
    pure (1, kp)
  else pure (0, zeros96)

end Ser
