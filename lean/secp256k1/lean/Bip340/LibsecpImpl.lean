import Bip340.Challenge
import Sha256.LibsecpFinal

namespace Bip340

open Sha256 Scalar

def libsecpImpl (chk : Bool) (h0 : Libsecp.Sha) : Sha256Impl where
  State := Option Libsecp.Sha
  initialize_midstate bytes s := Libsecp.sha256_initialize_midstate chk h0 bytes s
  write st data := st.bind fun h => Libsecp.sha256_write chk Libsecp.sha256_transform h data
  finalize st := (st.bind (Libsecp.sha256_finalize chk Libsecp.sha256_transform)).map Prod.fst

theorem libsecpImpl_H3 (chk : Bool) (h0 : Libsecp.Sha) (hb : h0.buf.length = 64) : H3 (libsecpImpl chk h0) := by
  intro p ws hp hl
  have hn : (UInt64.ofNat p.length).toNat = p.length := by
    rw [UInt64.toNat_ofNat']; simp only [List.length_append] at hl; omega
  have hv : Libsecp.vcheck chk ((UInt64.ofNat p.length &&& 0x3F) == 0) = some () := by
    have : (UInt64.ofNat p.length &&& 0x3F).toNat = 0 := by
      rw [UInt64.toNat_and, hn]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 6).trans hp
    have e : (UInt64.ofNat p.length &&& 0x3F) = 0 := UInt64.toNat_inj.mp this
    simp [Libsecp.vcheck, e]
  have hi : (libsecpImpl chk h0).initialize_midstate (UInt64.ofNat p.length) (hashBlocks IV p) =
      some { h0 with s := hashBlocks IV p, bytes := UInt64.ofNat p.length } := by
    simp only [libsecpImpl, Libsecp.sha256_initialize_midstate, hv, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some]
  have hr : BufRel (hashBlocks IV p) h0.buf (UInt64.ofNat p.length).toNat p := by
    refine ⟨hn, hb, by rw [full_of_mod _ hp], ?_⟩
    rw [hn, hp, rest_of_mod _ hp, List.take_zero]
  obtain ⟨h1, e1, hr1⟩ := Libsecp.fold_spec chk _ Libsecp.transform_ok ws
    { h0 with s := hashBlocks IV p, bytes := UInt64.ofNat p.length } p hr (by omega)
  obtain ⟨h2, e2⟩ := Libsecp.finalize_spec chk _ Libsecp.transform_ok h1 _ hr1 hl
  rw [hi]
  show ((List.foldl (fun st d => st.bind fun h => Libsecp.sha256_write chk Libsecp.sha256_transform h d)
    (some { h0 with s := hashBlocks IV p, bytes := UInt64.ofNat p.length }) ws).bind
      (Libsecp.sha256_finalize chk Libsecp.sha256_transform)).map Prod.fst = _
  rw [e1, Option.bind_some, e2]
  rfl

theorem schnorrsig_challenge_spec' (chk : Bool) (h0 : Libsecp.Sha) (hb : h0.buf.length = 64)
    (r32 pk32 msg : List UInt8) (hr : r32.length = 32) (hp : pk32.length = 32) (hm : msg.length < 2 ^ 61 - 128) :
    ∃ e, schnorrsig_challenge chk (libsecpImpl chk h0) r32 msg pk32 = some e ∧
      sval e = int (tagged_hash challengeTag (r32 ++ pk32 ++ msg)) % N :=
  schnorrsig_challenge_spec chk _ (libsecpImpl_H3 chk h0 hb) r32 pk32 msg hr hp hm

end Bip340
