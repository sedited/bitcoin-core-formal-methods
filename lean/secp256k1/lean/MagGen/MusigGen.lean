import MagGen.MusigKeyagg
import Top.Xonly

namespace MagGen

open Field Spec Modinv Group Scalar Ecmult

theorem zero_array_foldl (l : List UInt8) :
    ∀ acc : UInt8, l.foldl (· ||| ·) acc = 0 ↔ acc = 0 ∧ ∀ x ∈ l, x = 0 := by
  induction l with
  | nil => intro acc; simp
  | cons a l ih =>
    intro acc
    rw [List.foldl_cons, ih, UInt8.or_eq_zero_iff]
    simp [and_assoc]

theorem is_zero_array_iff (l : List UInt8) : is_zero_array l = true ↔ ∀ x ∈ l, x = 0 := by
  rw [is_zero_array, beq_iff_eq, zero_array_foldl]
  simp

theorem musig_nonce_gen_zero (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (pubnonce : List UInt8)
    (seckey : Option (List UInt8)) (pubkey : List UInt8) (msg32 keyagg_cache extra_input32 : Option (List UInt8)) :
    musig_nonce_gen chk prec ctx pubnonce (List.replicate 32 0) seckey pubkey msg32 keyagg_cache extra_input32 =
      some (0, List.replicate 132 0, pubnonce, List.replicate 32 0) := by
  have h : is_zero_array ((List.replicate 32 (0 : UInt8)).take 32) = true := by decide
  simp only [musig_nonce_gen, h, Bool.not_true]
  rfl

theorem musig_nonce_gen_unbuilt (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (hb : ctx.built = 0)
    (pubnonce sr : List UInt8) (hsr : ∃ x ∈ sr.take 32, x ≠ 0) (seckey : Option (List UInt8)) (pubkey : List UInt8)
    (msg32 keyagg_cache extra_input32 : Option (List UInt8)) :
    musig_nonce_gen chk prec ctx pubnonce sr seckey pubkey msg32 keyagg_cache extra_input32 = none := by
  have h : is_zero_array (sr.take 32) = false := by
    rcases hz : is_zero_array (sr.take 32)
    · rfl
    · obtain ⟨x, hx, h0⟩ := hsr
      exact absurd ((is_zero_array_iff _).mp hz x hx) h0
  simp only [musig_nonce_gen, h, Bool.not_false]
  unfold musig_nonce_gen_internal
  rw [hb]
  rfl

def seckeyOK : Option (List UInt8) → Bool
  | some s => decide (beNat s < n ∧ beNat s ≠ 0)
  | none => true

theorem seckey_step (chk : Bool) (sk : Option (List UInt8)) (hsk : ∀ s, sk = some s → s.length = 32) :
    musig_seckey_ret chk sk = some (seckeyOK sk) := by
  cases sk with
  | none => rfl
  | some s =>
    have hl := hsk s rfl
    obtain ⟨r, er, -⟩ := set_b32_seckey_spec chk (Top.at32 s 0)
    simp only [musig_seckey_ret]
    rw [er, obind]
    have hb : b32 (Top.at32 s 0) = beNat s := by
      rw [Top.at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), Top.beNat_eq]
    simp [seckeyOK, hb, show n = N by decide]

theorem nonce_gen_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (pubnonce sr : List UInt8) (hsr : sr.length = 32) (hsr0 : ∃ x ∈ sr, x ≠ 0) (sk : Option (List UInt8))
    (hsk : ∀ s, sk = some s → s.length = 32) (P : Pt 7) (hP : P ≠ 0) (msg extra : Option (List UInt8))
    (hmsg : ∀ m, msg = some m → m.length = 32) (hextra : ∀ e, extra = some e → e.length = 32)
    (hk0 : bip327NonceK sr sk (Ser.ser33 P) none msg extra 0 ≠ 0)
    (hk1 : bip327NonceK sr sk (Ser.ser33 P) none msg extra 1 ≠ 0) :
    musig_nonce_gen chk prec_gen ctx pubnonce sr sk (Top.ptBytes P) msg none extra = some
      (if seckeyOK sk then 1 else 0,
        Sign.memczero (musig_secnonce_magic ++ be32 (bip327NonceK sr sk (Ser.ser33 P) none msg extra 0) ++
          be32 (bip327NonceK sr sk (Ser.ser33 P) none msg extra 1) ++ Top.ptBytes P) !(seckeyOK sk),
        musig_pubnonce_magic ++ Top.ptBytes (bip327NonceK sr sk (Ser.ser33 P) none msg extra 0 • G) ++
          Top.ptBytes (bip327NonceK sr sk (Ser.ser33 P) none msg extra 1 • G),
        Sign.memczero sr (seckeyOK sk)) := by
  have hz : is_zero_array (sr.take 32) = false := by
    rcases hz : is_zero_array (sr.take 32)
    · rfl
    · obtain ⟨x, hx, h0⟩ := hsr0
      rw [List.take_of_length_le (le_of_eq hsr)] at hz
      exact absurd ((is_zero_array_iff _).mp hz x hx) h0
  have hbz : (ctx.built == 0) = false := by simpa using hb
  obtain ⟨g, eg, hg, gi, gon, gp, -, -⟩ := Top.pubkey_load_spec chk P hP
  have hser := Ser.ge_serialize33_spec chk g hg gon P hP gp
  obtain ⟨k0, k1, ek, sk0, sk1⟩ := nonce_function_musig_spec chk sr hsr msg sk (Ser.ser33 P) (ser33_len P hP) none
    extra hsk (fun a h => by simp at h) hmsg hextra
  have hl0 : sval k0 < N := by rw [sk0, show N = n by decide]; exact Nat.mod_lt _ (by decide)
  have hl1 : sval k1 < N := by rw [sk1, show N = n by decide]; exact Nat.mod_lt _ (by decide)
  have nz0 : sval k0 ≠ 0 := by rw [sk0]; exact hk0
  have nz1 : sval k1 ≠ 0 := by rw [sk1]; exact hk1
  obtain ⟨b0, eb0, lb0, vb0⟩ := get_b32_spec chk k0 hl0
  obtain ⟨b1, eb1, lb1, vb1⟩ := get_b32_spec chk k1 hl1
  have hsn : musig_secnonce_save chk k0 k1 g = some (musig_secnonce_magic ++ be32 (sval k0) ++ be32 (sval k1) ++
      Top.ptBytes P) := by
    unfold musig_secnonce_save
    rw [eb0, obind, eb1, obind, ge_to_bytes_pt chk g hg gi gon, obind, gp, ← vb0, ← vb1, Top.be32_bval _ lb0,
      Top.be32_bval _ lb1]
    rfl
  obtain ⟨p0, e0, hp0, hon0, hpt0⟩ := ecmult_gen_gej_spec chk ctx hc k0 hl0
  obtain ⟨p1, e1, hp1, hon1, hpt1⟩ := ecmult_gen_gej_spec chk ctx hc k1 hl1
  have i0 := inf0_of_ne hp0 hpt0 (smul_G_ne k0 hl0 nz0)
  have i1 := inf0_of_ne hp1 hpt1 (smul_G_ne k1 hl1 nz1)
  obtain ⟨r, er, hrl, hr⟩ := ge_set_all_gej_spec chk h0 7 [p0, p1]
    (fun t ht => by match t, ht with | 0, _ => exact hp0 | 1, _ => exact hp1)
    (fun t ht => by match t, ht with | 0, _ => exact i0 | 1, _ => exact i1)
    (fun t ht => by match t, ht with | 0, _ => exact hon0 | 1, _ => exact hon1)
  obtain ⟨a0, o0, f0, q0⟩ := hr 0 (by simp)
  obtain ⟨a1, o1, f1, q1⟩ := hr 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at f0 q0 f1 q1
  have hr2 : r.length = 2 := by simpa using hrl
  have g0 : r[0]? = some (r.getD 0 default) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have g1 : r[1]? = some (r.getD 1 default) := by
    rw [List.getElem?_eq_getElem (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    rfl
  have hpn : musig_pubnonce_save chk (r.getD 0 default) (r.getD 1 default) = some (musig_pubnonce_magic ++
      Top.ptBytes (sval k0 • G) ++ Top.ptBytes (sval k1 • G)) := by
    unfold musig_pubnonce_save
    rw [ge_to_bytes_pt chk _ a0 (by rw [f0, i0]) o0, obind, ge_to_bytes_pt chk _ a1 (by rw [f1, i1]) o1, obind,
      q0, q1, hpt0, hpt1]
    rfl
  unfold musig_nonce_gen musig_nonce_gen_internal
  simp only [hz, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, hbz]
  rw [seckey_step chk sk hsk, obind]
  simp only [pure_bind]
  rw [eg, obind, hser, obind, ek, obind]
  dsimp only
  rw [is_zero_ok chk k0 hl0, obind, vbind _ (by simp [nz0]), is_zero_ok chk k1 hl1, obind, vbind _ (by simp [nz1]),
    hsn, obind, e0, obind, e1, obind, er, obind, g0, obind, g1, obind, hpn, obind, ← sk0, ← sk1]
  cases seckeyOK sk <;> rfl

end MagGen
