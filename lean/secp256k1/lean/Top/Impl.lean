import Group.Impl
import Scalar.MulImpl
import Bip340.LibsecpImpl

namespace Top

open Field Modinv Group

def fuel : Nat := 64

def le64 (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
    (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8]

def rd64 (l : List UInt8) (o : Nat) : UInt64 :=
  (l.getD o 0).toUInt64 ||| (l.getD (o + 1) 0).toUInt64 <<< 8 ||| (l.getD (o + 2) 0).toUInt64 <<< 16 |||
    (l.getD (o + 3) 0).toUInt64 <<< 24 ||| (l.getD (o + 4) 0).toUInt64 <<< 32 |||
    (l.getD (o + 5) 0).toUInt64 <<< 40 ||| (l.getD (o + 6) 0).toUInt64 <<< 48 |||
    (l.getD (o + 7) 0).toUInt64 <<< 56

def stBytes (s : St) : List UInt8 := le64 s.s0 ++ le64 s.s1 ++ le64 s.s2 ++ le64 s.s3

def stOf (l : List UInt8) (o : Nat) : St := ⟨rd64 l o, rd64 l (o + 8), rd64 l (o + 16), rd64 l (o + 24)⟩

def scBytes (a : Scalar.Sc) : List UInt8 := le64 a.d0 ++ le64 a.d1 ++ le64 a.d2 ++ le64 a.d3

def scOf (l : List UInt8) (o : Nat) : Scalar.Sc := ⟨rd64 l o, rd64 l (o + 8), rd64 l (o + 16), rd64 l (o + 24)⟩

def zeros64 : List UInt8 := List.replicate 64 0

def at32 (l : List UInt8) (o : Nat) : Nat → UInt8 := fun i => l.getD (o + i) 0

def feU : Fe := ⟨⟨0, 0, 0, 0, 0⟩, 0, 0⟩

def ge_to_bytes (chk : Bool) (a : Ge) : Option (List UInt8) := do
  ge_verify chk a
  vcheck chk (a.infinity == 0)
  let s ← ge_to_storage chk a
  pure (stBytes s.x ++ stBytes s.y)

def ge_from_bytes (chk : Bool) (buf : List UInt8) : Option Ge := do
  let r ← ge_from_storage chk ⟨stOf buf 0, stOf buf 32⟩
  ge_verify chk r
  pure r

def ge_is_in_correct_subgroup (chk : Bool) (ge : Ge) : Option Int := do
  ge_verify chk ge
  pure 1

def pubkey_load (chk : Bool) (data : List UInt8) : Option Ge := do
  let ge ← ge_from_bytes chk data
  let z ← fe_is_zero chk ge.x
  if z then none else pure ge

def pubkey_save (chk : Bool) (ge : Ge) : Option (List UInt8) := ge_to_bytes chk ge

def ge_parse33 (chk : Bool) (pub : List UInt8) : Option (Option Ge) := do
  let t := pub.getD 0 0
  if t == 0x02 || t == 0x03 then do
    let (x, ok) ← fe_set_b32_limit chk feU (at32 pub 1)
    if !ok then return none
    let (g, r) ← ge_set_xo_var chk x (if t == 0x03 then 1 else 0)
    if r == 0 then return none
    ge_verify chk g
    pure (some g)
  else pure none

def ge_parse_with_hybrid65 (chk : Bool) (pub : List UInt8) : Option (Option Ge) := do
  let t := pub.getD 0 0
  if t == 0x04 || t == 0x06 || t == 0x07 then do
    let (x, okx) ← fe_set_b32_limit chk feU (at32 pub 1)
    if !okx then return none
    let (y, oky) ← fe_set_b32_limit chk feU (at32 pub 33)
    if !oky then return none
    let g ← ge_set_xy chk x y
    if t == 0x06 || t == 0x07 then do
      let o ← fe_is_odd chk y
      if (o.toNat : Int) != (if t == 0x07 then 1 else 0) then return none
    let v ← ge_is_valid_var chk g
    if !v then return none
    ge_verify chk g
    pure (some g)
  else pure none

def ec_pubkey_parse (chk : Bool) (input : List UInt8) : Option (Int × List UInt8) := do
  let q ← match input.length with
    | 33 => ge_parse33 chk input
    | 65 => ge_parse_with_hybrid65 chk input
    | _ => pure none
  match q with
  | none => pure (0, zeros64)
  | some Q => do
    let sub ← ge_is_in_correct_subgroup chk Q
    if sub == 0 then return (0, zeros64)
    let d ← pubkey_save chk Q
    pure (1, d)

def xonly_pubkey_load (chk : Bool) (data : List UInt8) : Option Ge := pubkey_load chk data

def xonly_pubkey_save (chk : Bool) (ge : Ge) : Option (List UInt8) := do
  if chk then do
    let y ← fe_normalize_var chk ge.y
    let o ← fe_is_odd chk y
    vcheck chk (o == 0)
  pubkey_save chk ge

def xonly_pubkey_parse (chk : Bool) (input32 : List UInt8) : Option (Int × List UInt8) := do
  let (x, ok) ← fe_set_b32_limit chk feU (at32 input32 0)
  if !ok then return (0, zeros64)
  let (pk, r) ← ge_set_xo_var chk x 0
  if r == 0 then return (0, zeros64)
  let sub ← ge_is_in_correct_subgroup chk pk
  if sub == 0 then return (0, zeros64)
  let d ← xonly_pubkey_save chk pk
  pure (1, d)

def signature_load (sig : List UInt8) : Scalar.Sc × Scalar.Sc := (scOf sig 0, scOf sig 32)

def signature_save (r s : Scalar.Sc) : List UInt8 := scBytes r ++ scBytes s

def signature_parse_compact (chk : Bool) (input64 : List UInt8) : Option (Int × List UInt8) := do
  let (r, o1) ← Scalar.set_b32 chk (at32 input64 0)
  let (s, o2) ← Scalar.set_b32 chk (at32 input64 32)
  if o1 == 0 && o2 == 0 then pure (1, signature_save r s) else pure (0, zeros64)

def signature_normalize (chk : Bool) (out : Bool) (sigin : List UInt8) : Option (Int × Option (List UInt8)) := do
  let (r, s) := signature_load sigin
  let h ← Scalar.is_high chk s
  let ret : Int := h.toInt
  if out then do
    let s ← if ret != 0 then Scalar.negate chk s else pure s
    pure (ret, some (signature_save r s))
  else pure (ret, none)

def const_order_as_fe : Fe := feConst 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

def const_p_minus_order : Fe := feConst 0x14551231950B75FC4402DA1722FC9BAEE

def ecdsa_sig_verify (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej)
    (sigr sigs : Scalar.Sc) (pubkey : Ge) (message : Scalar.Sc) : Option Bool := do
  let zr ← Scalar.is_zero chk sigr
  if zr then return false
  let zs ← Scalar.is_zero chk sigs
  if zs then return false
  let sn ← Scalar.inverse_var chk fuel sigs
  let u1 ← Scalar.mul chk sn message
  let u2 ← Scalar.mul chk sn sigr
  let pubkeyj ← gej_set_ge chk pubkey
  let pr ← ecm chk pubkeyj u2 u1
  let inf ← gej_is_infinity chk pr
  if inf != 0 then return false
  let c ← Scalar.get_b32 chk sigr
  let (xr, range) ← fe_set_b32_limit chk feU (at32 c 0)
  vcheck chk range
  let e1 ← gej_eq_x_var chk xr pr
  if e1 then return true
  let cmp ← fe_cmp_var chk xr const_p_minus_order
  if cmp ≥ 0 then return false
  let xr ← fe_add chk xr const_order_as_fe
  gej_eq_x_var chk xr pr

def ecdsa_verify (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej)
    (sig msghash32 pubkey : List UInt8) : Option Bool := do
  let (m, _) ← Scalar.set_b32 chk (at32 msghash32 0)
  let (r, s) := signature_load sig
  let h ← Scalar.is_high chk s
  if h != 0 then return false
  let q ← pubkey_load chk pubkey
  ecdsa_sig_verify chk ecm r s q m

def schnorrsig_verify (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej) (h0 : Libsecp.Sha)
    (sig64 msg pubkey : List UInt8) : Option Bool := do
  let (rx, ok) ← fe_set_b32_limit chk feU (at32 sig64 0)
  if !ok then return false
  let (s, overflow) ← Scalar.set_b32 chk (at32 sig64 32)
  if overflow != 0 then return false
  let pk ← xonly_pubkey_load chk pubkey
  let buf ← fe_get_b32 chk pk.x
  let e ← Bip340.schnorrsig_challenge chk (Bip340.libsecpImpl chk h0) (sig64.take 32) msg buf
  let e ← Scalar.negate chk e
  let pkj ← gej_set_ge chk pk
  let rj ← ecm chk pkj e s
  let (r, _) ← ge_set_gej_var chk fuel rj
  let inf ← ge_is_infinity chk r
  if inf != 0 then return false
  let ry ← fe_normalize_var chk r.y
  let o ← fe_is_odd chk ry
  if o != 0 then return false
  fe_equal chk rx r.x

def scalar_one : Scalar.Sc := ⟨1, 0, 0, 0⟩

def eckey_pubkey_tweak_add (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej) (key : Ge)
    (tweak : Scalar.Sc) : Option (Option Ge) := do
  let pt ← gej_set_ge chk key
  let pt ← ecm chk pt scalar_one tweak
  let inf ← gej_is_infinity chk pt
  if inf != 0 then return none
  let (key, _) ← ge_set_gej chk pt
  pure (some key)

def ec_pubkey_tweak_add_helper (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej) (p : Ge)
    (tweak32 : List UInt8) : Option (Option Ge) := do
  let (term, overflow) ← Scalar.set_b32 chk (at32 tweak32 0)
  if overflow != 0 then return none
  eckey_pubkey_tweak_add chk ecm p term

def xonly_pubkey_tweak_add_check (chk : Bool) (ecm : Bool → Gej → Scalar.Sc → Scalar.Sc → Option Gej)
    (tweaked_pubkey32 : List UInt8) (tweaked_pk_parity : Int) (internal_pubkey tweak32 : List UInt8) :
    Option Bool := do
  let pk ← xonly_pubkey_load chk internal_pubkey
  let q ← ec_pubkey_tweak_add_helper chk ecm pk tweak32
  match q with
  | none => pure false
  | some pk => do
    let x ← fe_normalize_var chk pk.x
    let y ← fe_normalize_var chk pk.y
    let expected ← fe_get_b32 chk x
    if expected != tweaked_pubkey32.take 32 then return false
    let o ← fe_is_odd chk y
    pure ((o.toNat : Int) == tweaked_pk_parity)

end Top
