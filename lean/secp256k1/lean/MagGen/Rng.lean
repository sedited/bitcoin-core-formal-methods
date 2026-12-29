import Sha256.LibsecpFinal
import Sha256.LibsecpWrite
import MagGen.RngImpl

namespace MagGen

open Libsecp

theorem rbind {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

theorem init_rel (h : Sha) (hb : h.buf.length = 64) :
    Sha256.BufRel (sha256_initialize h).s (sha256_initialize h).buf (sha256_initialize h).bytes.toNat [] :=
  ⟨rfl, hb, rfl, by simp [Sha256.rest, sha256_initialize]⟩

theorem write_ok (chk : Bool) (h : Sha) (M d : List UInt8) (hr : Sha256.BufRel h.s h.buf h.bytes.toNat M)
    (hl : M.length + d.length < 2 ^ 61) :
    ∃ h', sha256_write chk sha256_transform h d = some h' ∧ Sha256.BufRel h'.s h'.buf h'.bytes.toNat (M ++ d) :=
  write_spec chk _ transform_ok h M d hr (by omega)

theorem fin_ok (chk : Bool) (h : Sha) (M : List UInt8) (hr : Sha256.BufRel h.s h.buf h.bytes.toNat M)
    (hl : M.length < 2 ^ 61) : ∃ h', sha256_finalize chk sha256_transform h = some (Sha256.sha256 M, h') :=
  finalize_spec chk _ transform_ok h M hr hl

theorem xor_len (k : List UInt8) (c : UInt8) : (xorKey k c).length = k.length := by simp [xorKey]

theorem hmac_init_ok (chk : Bool) (key : List UInt8) (hk : key.length = 32) :
    ∃ h, hmac_initialize chk key = some h ∧
      (∃ M, Sha256.BufRel h.inner.s h.inner.buf h.inner.bytes.toNat M ∧ M.length = 64) ∧
      (∃ M, Sha256.BufRel h.outer.s h.outer.buf h.outer.bytes.toNat M ∧ M.length = 64) := by
  unfold hmac_initialize
  rw [ite_eq_left (by omega)]
  have hl : (key ++ List.replicate (64 - key.length) 0).length = 64 := by simp; omega
  obtain ⟨o, eo, ro⟩ := write_ok chk (sha256_initialize freshSha) [] (xorKey (key ++ List.replicate (64 - key.length) 0) 0x5c)
    (init_rel freshSha rfl) (by rw [xor_len, hl]; simp)
  obtain ⟨i, ei, ri⟩ := write_ok chk (sha256_initialize freshSha) []
    (xorKey (xorKey (key ++ List.replicate (64 - key.length) 0) 0x5c) (0x5c ^^^ 0x36))
    (init_rel freshSha rfl) (by rw [xor_len, xor_len, hl]; simp)
  simp only [pure_bind]
  rw [eo, rbind, ei, rbind]
  exact ⟨⟨i, o⟩, rfl, ⟨_, ri, by simp [xor_len, hl]⟩, ⟨_, ro, by simp [xor_len, hl]⟩⟩

theorem foldw_ok (chk : Bool) : ∀ (ws : List (List UInt8)) (h : Hmac) (M : List UInt8),
    Sha256.BufRel h.inner.s h.inner.buf h.inner.bytes.toNat M → M.length + ws.flatten.length < 2 ^ 61 →
    ∃ h', ws.foldlM (fun h d => hmac_write chk h d) h = some h' ∧ h'.outer = h.outer ∧
      Sha256.BufRel h'.inner.s h'.inner.buf h'.inner.bytes.toNat (M ++ ws.flatten)
  | [], h, M, hr, _ => ⟨h, rfl, rfl, by simpa using hr⟩
  | d :: ws, h, M, hr, hl => by
    simp only [List.flatten_cons, List.length_append] at hl
    obtain ⟨i, ei, ri⟩ := write_ok chk h.inner M d hr (by omega)
    have e1 : hmac_write chk h d = some { h with inner := i } := by
      unfold hmac_write; rw [ei, rbind]; rfl
    obtain ⟨h', e, ho, r⟩ := foldw_ok chk ws { h with inner := i } (M ++ d) ri (by rw [List.length_append]; omega)
    refine ⟨h', ?_, ho, by simpa [List.append_assoc] using r⟩
    rw [List.foldlM_cons, e1, rbind, e]

theorem hmac_kv_ok (chk : Bool) (k v : List UInt8) (extra : List (List UInt8)) (hk : k.length = 32)
    (hv : v.length = 32) (he : extra.flatten.length ≤ 100) :
    ∃ out, hmac_kv chk k v extra = some out ∧ out.length = 32 := by
  obtain ⟨h, eh, ⟨Mi, ri, li⟩, ⟨Mo, ro, lo⟩⟩ := hmac_init_ok chk k hk
  have hv1 : [v].flatten = v := by simp
  obtain ⟨h1, e1, o1, r1⟩ := foldw_ok chk [v] h Mi ri (by rw [hv1]; omega)
  obtain ⟨h2, e2, o2, r2⟩ := foldw_ok chk extra h1 (Mi ++ [v].flatten) r1 (by rw [hv1, List.length_append]; omega)
  have hw : hmac_write chk h v = some h1 := by simpa using e1
  obtain ⟨t, et⟩ := fin_ok chk h2.inner _ r2 (by rw [hv1, List.length_append, List.length_append]; omega)
  obtain ⟨o', eo', ro'⟩ := write_ok chk h2.outer Mo (Sha256.sha256 (Mi ++ [v].flatten ++ extra.flatten))
    (by rw [o2, o1]; exact ro) (by rw [Sha256.sha256_len]; omega)
  obtain ⟨t2, et2⟩ := fin_ok chk o' _ ro' (by rw [List.length_append, Sha256.sha256_len]; omega)
  refine ⟨Sha256.sha256 (Mo ++ Sha256.sha256 (Mi ++ [v].flatten ++ extra.flatten)), ?_, Sha256.sha256_len _⟩
  unfold hmac_kv hmac_finalize
  rw [eh, rbind, hw, rbind, e2, rbind, et, rbind]
  simp only
  rw [eo', rbind, et2, rbind]
  rfl

theorem gen_loop_ok (chk : Bool) (k : List UInt8) (hk : k.length = 32) :
    ∀ fuel (v : List UInt8) outlen (out : List UInt8), v.length = 32 → outlen ≤ 32 * fuel →
      ∃ v' out', gen_loop chk k fuel v outlen out = some (v', out') ∧ v'.length = 32 ∧ out'.length = out.length + outlen := by
  intro fuel
  induction fuel with
  | zero =>
    intro v outlen out hv ho
    obtain rfl : outlen = 0 := by omega
    exact ⟨v, out, rfl, hv, by simp⟩
  | succ fuel ih =>
    intro v outlen out hv ho
    by_cases hp : outlen > 0
    · obtain ⟨v1, ev1, lv1⟩ := hmac_kv_ok chk k v [] hk hv (by simp)
      simp only [gen_loop, hp, ite_true]
      rw [ev1, rbind]
      obtain ⟨v', out', e, lv, lo⟩ := ih v1 (outlen - (if outlen > 32 then 32 else outlen))
        (out ++ v1.take (if outlen > 32 then 32 else outlen)) lv1 (by split <;> omega)
      refine ⟨v', out', e, lv, ?_⟩
      rw [lo, List.length_append, List.length_take, lv1]
      split <;> omega
    · simp only [gen_loop, hp, ite_false]
      exact ⟨v, out, rfl, hv, by omega⟩

theorem generate_ok (chk : Bool) (rng : Rfc) (hk : rng.k.length = 32) (hv : rng.v.length = 32) :
    ∃ out rng', rfc6979_generate chk rng 32 = some (out, rng') ∧ out.length = 32 ∧ rng'.k.length = 32 ∧
      rng'.v.length = 32 := by
  unfold rfc6979_generate
  cases hrt : rng.retry
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    obtain ⟨v', out', eg, lv', lo⟩ := gen_loop_ok chk rng.k hk 32 rng.v 32 [] hv (by omega)
    rw [eg, rbind]
    exact ⟨out', ⟨v', rng.k, true⟩, rfl, by simpa using lo, hk, lv'⟩
  · simp only [ite_true]
    obtain ⟨k, ek, lk⟩ := hmac_kv_ok chk rng.k rng.v [[0x00]] hk hv (by simp)
    obtain ⟨v, ev, lv⟩ := hmac_kv_ok chk k rng.v [] lk hv (by simp)
    rw [ek, rbind, ev, rbind]
    simp only [pure_bind]
    obtain ⟨v', out', eg, lv', lo⟩ := gen_loop_ok chk k lk 32 v 32 [] lv (by omega)
    rw [eg, rbind]
    exact ⟨out', ⟨v', k, true⟩, rfl, by simpa using lo, lk, lv'⟩

theorem rng_nonces_ok (chk : Bool) (keydata : List UInt8) (hl : keydata.length = 64) :
    ∃ n1 n2, rng_nonces chk keydata = some (n1, n2) := by
  have hz : (List.replicate 32 (0 : UInt8)).length = 32 := by simp
  have ho : (List.replicate 32 (0x01 : UInt8)).length = 32 := by simp
  obtain ⟨k1, e1, l1⟩ := hmac_kv_ok chk _ _ [[0x00], keydata] hz ho (by simp [hl])
  obtain ⟨v1, e2, l2⟩ := hmac_kv_ok chk k1 _ [] l1 ho (by simp)
  obtain ⟨k2, e3, l3⟩ := hmac_kv_ok chk k1 v1 [[0x01], keydata] l1 l2 (by simp [hl])
  obtain ⟨v2, e4, l4⟩ := hmac_kv_ok chk k2 v1 [] l3 l2 (by simp)
  have hi : rfc6979_initialize chk keydata = some ⟨v2, k2, false⟩ := by
    unfold rfc6979_initialize
    simp only
    rw [e1, rbind, e2, rbind, e3, rbind, e4, rbind]
    rfl
  obtain ⟨n1, r1, g1, -, lk1, lv1⟩ := generate_ok chk ⟨v2, k2, false⟩ l3 l4
  obtain ⟨n2, r2, g2, -, -, -⟩ := generate_ok chk r1 lk1 lv1
  refine ⟨n1, n2, ?_⟩
  unfold rng_nonces
  rw [hi, rbind, g1, rbind]
  simp only
  rw [g2, rbind]
  rfl

end MagGen
