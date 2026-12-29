import MagGen.Rng
import Sign.Spec
import Top.ShaEq
import Sign.Impl

namespace Sign

open MagGen Libsecp Spec

theorem xor_xor (r : List UInt8) : xorKey (xorKey r 0x5c) (0x5c ^^^ 0x36) = r.map (· ^^^ 0x36) := by
  simp only [xorKey, List.map_map]
  apply List.map_congr_left
  intro b _
  show b ^^^ 0x5c ^^^ (0x5c ^^^ 0x36) = b ^^^ 0x36
  rw [UInt8.xor_assoc, show (0x5c : UInt8) ^^^ (0x5c ^^^ 0x36) = 0x36 by decide]

def kpad (key : List UInt8) : List UInt8 := key ++ List.replicate 32 0

theorem kpad_len (key : List UInt8) (hk : key.length = 32) : (kpad key).length = 64 := by
  simp [kpad, hk]

theorem hmac_init_spec (chk : Bool) (key : List UInt8) (hk : key.length = 32) :
    ∃ h, hmac_initialize chk key = some h ∧
      Sha256.BufRel h.inner.s h.inner.buf h.inner.bytes.toNat ((kpad key).map (· ^^^ 0x36)) ∧
      Sha256.BufRel h.outer.s h.outer.buf h.outer.bytes.toNat ((kpad key).map (· ^^^ 0x5c)) := by
  unfold hmac_initialize
  rw [ite_eq_left (by omega)]
  have e : key ++ List.replicate (64 - key.length) 0 = kpad key := by rw [hk]; rfl
  rw [e]
  obtain ⟨o, eo, ro⟩ := write_ok chk (sha256_initialize freshSha) [] (xorKey (kpad key) 0x5c)
    (init_rel freshSha rfl) (by rw [xor_len, kpad_len key hk]; simp)
  obtain ⟨i, ei, ri⟩ := write_ok chk (sha256_initialize freshSha) [] (xorKey (xorKey (kpad key) 0x5c) (0x5c ^^^ 0x36))
    (init_rel freshSha rfl) (by rw [xor_len, xor_len, kpad_len key hk]; simp)
  simp only [pure_bind]
  rw [eo, rbind, ei, rbind]
  rw [List.nil_append, xor_xor] at ri
  rw [List.nil_append] at ro
  exact ⟨⟨i, o⟩, rfl, ri, ro⟩

theorem foldw_spec (chk : Bool) : ∀ (ws : List (List UInt8)) (h : Hmac) (M : List UInt8),
    Sha256.BufRel h.inner.s h.inner.buf h.inner.bytes.toNat M → M.length + ws.flatten.length < 2 ^ 61 →
    ∃ h', ws.foldlM (fun h d => hmac_write chk h d) h = some h' ∧ h'.outer = h.outer ∧
      Sha256.BufRel h'.inner.s h'.inner.buf h'.inner.bytes.toNat (M ++ ws.flatten) :=
  foldw_ok chk

theorem hmac_eq (k msg : List UInt8) (hk : k.length = 32) :
    hmacSha256 k msg = Sha256.sha256 ((kpad k).map (· ^^^ 0x5c) ++ Sha256.sha256 ((kpad k).map (· ^^^ 0x36) ++ msg)) := by
  unfold hmacSha256
  rw [ite_eq_left (by omega), Top.sha256_eq, Top.sha256_eq, hk]
  rfl

theorem hmac_kv_spec (chk : Bool) (k v : List UInt8) (extra : List (List UInt8)) (hk : k.length = 32)
    (hv : v.length = 32) (he : extra.flatten.length < 2 ^ 60) :
    hmac_kv chk k v extra = some (hmacSha256 k (v ++ extra.flatten)) := by
  obtain ⟨h, eh, ri, ro⟩ := hmac_init_spec chk k hk
  have li : ((kpad k).map (· ^^^ 0x36)).length = 64 := by rw [List.length_map, kpad_len k hk]
  have lo : ((kpad k).map (· ^^^ 0x5c)).length = 64 := by rw [List.length_map, kpad_len k hk]
  have hv1 : [v].flatten = v := by simp
  obtain ⟨h1, e1, o1, r1⟩ := foldw_spec chk [v] h _ ri (by rw [hv1, li, hv]; omega)
  obtain ⟨h2, e2, o2, r2⟩ := foldw_spec chk extra h1 _ r1 (by rw [hv1, List.length_append, li, hv]; omega)
  have hw : hmac_write chk h v = some h1 := by simpa using e1
  obtain ⟨t, et⟩ := fin_ok chk h2.inner _ r2 (by rw [hv1, List.length_append, List.length_append, li, hv]; omega)
  obtain ⟨o', eo', ro'⟩ := write_ok chk h2.outer _ (Sha256.sha256 ((kpad k).map (· ^^^ 0x36) ++ [v].flatten ++
    extra.flatten)) (by rw [o2, o1]; exact ro) (by rw [Sha256.sha256_len, lo]; omega)
  obtain ⟨t2, et2⟩ := fin_ok chk o' _ ro' (by rw [List.length_append, Sha256.sha256_len, lo]; omega)
  unfold hmac_kv hmac_finalize
  rw [eh, rbind, hw, rbind, e2, rbind, et, rbind]
  simp only
  rw [eo', rbind, et2, rbind, hmac_eq k _ hk, hv1, List.append_assoc]
  rfl

def rfcOf (s : Drbg) (retry : Bool) : Rfc := ⟨s.V, s.K, retry⟩

def DOk (s : Drbg) : Prop := s.K.length = 32 ∧ s.V.length = 32

theorem hmac_len (k m : List UInt8) : (hmacSha256 k m).length = 32 := by
  unfold hmacSha256
  rw [Top.sha256_eq]
  exact Sha256.sha256_len _

theorem next_ok (s : Drbg) : DOk s → DOk (drbgNext s) := fun h => ⟨h.1, hmac_len _ _⟩

theorem retry_ok (s : Drbg) : DOk (drbgRetry s) := ⟨hmac_len _ _, hmac_len _ _⟩

theorem init_ok (seed : List UInt8) : DOk (drbgInit seed) := ⟨hmac_len _ _, hmac_len _ _⟩

theorem rfc_init_spec (chk : Bool) (seed : List UInt8) (hs : seed.length < 2 ^ 59) :
    rfc6979_initialize chk seed = some (rfcOf (drbgInit seed) false) := by
  have l1 : (List.replicate 32 (0x01 : UInt8)).length = 32 := by simp
  have l0 : (List.replicate 32 (0x00 : UInt8)).length = 32 := by simp
  have f0 : ([[0x00], seed] : List (List UInt8)).flatten = [0x00] ++ seed := by simp
  have f1 : ([[0x01], seed] : List (List UInt8)).flatten = [0x01] ++ seed := by simp
  have b0 : ([[0x00], seed] : List (List UInt8)).flatten.length < 2 ^ 60 := by
    rw [f0, List.length_append]; show 1 + seed.length < 2 ^ 60
    omega
  have b1 : ([[0x01], seed] : List (List UInt8)).flatten.length < 2 ^ 60 := by
    rw [f1, List.length_append]; show 1 + seed.length < 2 ^ 60
    omega
  have bn : ([] : List (List UInt8)).flatten.length < 2 ^ 60 := Nat.two_pow_pos 60
  unfold rfc6979_initialize
  simp only
  rw [hmac_kv_spec chk _ _ _ l0 l1 b0, rbind, hmac_kv_spec chk _ _ _ (hmac_len _ _) l1 bn, rbind,
    hmac_kv_spec chk _ _ _ (hmac_len _ _) (hmac_len _ _) b1, rbind,
    hmac_kv_spec chk _ _ _ (hmac_len _ _) (hmac_len _ _) bn, rbind, f0, f1]
  simp only [List.flatten_nil, List.append_nil, rfcOf, drbgInit, List.append_assoc]
  rfl

theorem gen_loop_zero (chk : Bool) (k : List UInt8) (f : ℕ) (v out : List UInt8) :
    gen_loop chk k f v 0 out = some (v, out) := by
  cases f <;> simp [gen_loop]

theorem gen_loop_one (chk : Bool) (k v : List UInt8) (hk : k.length = 32) (hv : v.length = 32) :
    gen_loop chk k 32 v 32 [] = some (hmacSha256 k v, hmacSha256 k v) := by
  have bn : ([] : List (List UInt8)).flatten.length < 2 ^ 60 := Nat.two_pow_pos 60
  show gen_loop chk k (31 + 1) v 32 [] = _
  rw [gen_loop, ite_eq_left (by decide : (32 : ℕ) > 0), hmac_kv_spec chk k v [] hk hv bn, rbind]
  simp only [List.flatten_nil, List.append_nil]
  rw [ite_eq_right (by decide : ¬ (32 : ℕ) > 32), Nat.sub_self, List.nil_append,
    List.take_of_length_le (le_of_eq (hmac_len _ _)), gen_loop_zero]

theorem generate_fresh (chk : Bool) (s : Drbg) (hs : DOk s) :
    rfc6979_generate chk (rfcOf s false) 32 = some ((drbgNext s).V, rfcOf (drbgNext s) true) := by
  unfold rfc6979_generate
  simp only [rfcOf, Bool.false_eq_true, ite_false, pure_bind]
  rw [gen_loop_one chk s.K s.V hs.1 hs.2, rbind]
  rfl

theorem generate_retry (chk : Bool) (s : Drbg) (hs : DOk s) :
    rfc6979_generate chk (rfcOf s true) 32 =
      some ((drbgNext (drbgRetry s)).V, rfcOf (drbgNext (drbgRetry s)) true) := by
  have b0 : ([[0x00]] : List (List UInt8)).flatten.length < 2 ^ 60 := Nat.one_lt_two_pow (by decide)
  have bn : ([] : List (List UInt8)).flatten.length < 2 ^ 60 := Nat.two_pow_pos 60
  unfold rfc6979_generate
  simp only [rfcOf, ite_true]
  rw [hmac_kv_spec chk _ _ _ hs.1 hs.2 b0, rbind, hmac_kv_spec chk _ _ _ (hmac_len _ _) hs.2 bn, rbind]
  simp only [pure_bind]
  rw [gen_loop_one chk _ _ (hmac_len _ _) (hmac_len _ _), rbind]
  simp only [List.flatten_nil, List.append_nil, List.flatten_cons, drbgNext, drbgRetry]
  rfl

theorem gen_n_retry (chk : Bool) : ∀ (c : ℕ) (t : Drbg), DOk t →
    ∃ st, Sign.gen_n chk c (rfcOf t true) = some (drbgT (drbgRetry t) c, st)
  | 0, t, ht => ⟨_, generate_retry chk t ht⟩
  | c + 1, t, ht => by
    obtain ⟨st, e⟩ := gen_n_retry chk c (drbgNext (drbgRetry t)) (next_ok _ (retry_ok t))
    refine ⟨st, ?_⟩
    simp only [Sign.gen_n]
    rw [generate_retry chk t ht, rbind]
    simp only
    rw [e]
    rfl

theorem gen_n_spec (chk : Bool) (c : ℕ) (s : Drbg) (hs : DOk s) :
    ∃ st, Sign.gen_n chk c (rfcOf s false) = some (drbgT s c, st) := by
  cases c with
  | zero => exact ⟨_, generate_fresh chk s hs⟩
  | succ c =>
    obtain ⟨st, e⟩ := gen_n_retry chk c (drbgNext s) (next_ok s hs)
    refine ⟨st, ?_⟩
    simp only [Sign.gen_n]
    rw [generate_fresh chk s hs, rbind]
    simp only
    rw [e]
    rfl

end Sign
