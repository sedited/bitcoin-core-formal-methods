import MagConst.Ell
import MagConst.Sq
import MagConst.Recover

namespace MagConst

open Field Spec Modinv Group Scalar Top

theorem ellswift_decode_final (h0 : H0) (chk : Bool) (ell64 : List UInt8) (hl : ell64.length = 64) :
    ∃ P : Pt 7, xOf P = some (swiftX (beNat (ell64.take 32) : F) (beNat (ell64.drop 32) : F)) ∧
      (yOf P).map (fun y => y.val % 2) = some ((beNat (ell64.drop 32) : F).val % 2) ∧
      ellswift_decode chk ell64 = some (1, ptBytes P) :=
  ellswift_decode_spec sqOK h0 chk ell64 hl

theorem ellswift_xdh_final (h0 : H0c) (chk : Bool) (ell_a64 ell_b64 seckey32 : List UInt8)
    (ha : ell_a64.length = 64) (hb : ell_b64.length = 64) (hk : seckey32.length = 32) (party : Int) :
    ∃ (sx : List UInt8) (P : Pt 7) (X : F),
      ellswift_xdh_x chk ell_a64 ell_b64 seckey32 party =
        some (sx, decide (beNat seckey32 < n ∧ beNat seckey32 ≠ 0)) ∧
      xOf P = some (swiftX (beNat ((if party != 0 then ell_a64 else ell_b64).take 32) : F)
        (beNat ((if party != 0 then ell_a64 else ell_b64).drop 32) : F)) ∧
      xOf ((if beNat seckey32 < n ∧ beNat seckey32 ≠ 0 then beNat seckey32 else 1) • P) = some X ∧
      sx.length = 32 ∧ bval sx = X.val :=
  ellswift_xdh_x_spec sqOK h0 chk ell_a64 ell_b64 seckey32 ha hb hk party

theorem xswiftec_frac_var_final (chk : Bool) (u t : Fe) (hu : Valid u) (mu : u.magnitude ≤ 1) (ht : Valid t)
    (mt : t.magnitude ≤ 1) :
    ∃ xn xd, xswiftec_frac_var chk u t = some (xn, xd) ∧ Valid xn ∧ xn.magnitude ≤ 3 ∧ Valid xd ∧
      xd.magnitude ≤ 6 ∧ toF xd ≠ 0 ∧ IsSquare ((toF xn / toF xd) ^ 3 + 7) ∧
      toF xn / toF xd = swiftX (toF u) (toF t) :=
  xswiftec_frac_var_spec sqOK chk u t hu mu ht mt

theorem ecdsa_recover_final (chk : Bool) (h0 : H0) (h0n : H0n) (input64 : List UInt8) (hl : input64.length = 64)
    (recid : ℕ) (hrec : recid < 4) (msg : List UInt8) (hm : msg.length = 32) :
    ∃ ret sig, recoverable_signature_parse_compact chk input64 (recid : Int) = some (ret, sig) ∧
      (ret = 1 → ecdsa_recover chk Ecmult.ecmult sig msg =
        some (recoverOut (beNat (input64.take 32)) (beNat (input64.drop 32)) (beNat msg % n) recid)) := by
  obtain ⟨ret, sig, e, h⟩ := recoverable_parse_spec chk input64 hl recid hrec
  refine ⟨ret, sig, e, fun h1 => ?_⟩
  rcases h with ⟨-, r, s, hr, hs, hrl, hsl, rfl⟩ | ⟨h0', -⟩
  · rw [ecdsa_recover_spec chk h0 h0n r s hrl hsl recid hrec msg hm, hr, hs]
  · omega

end MagConst
