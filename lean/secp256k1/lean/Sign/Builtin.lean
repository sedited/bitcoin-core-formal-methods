import Sign.Impl

namespace Sign

open Field Group Scalar MagGen Top

theorem nonce_builtin_iff {F : Type} (p : Option (NonceFn F)) :
    nonce_builtin p = true ↔ p = none ∨ p = some .lib := by
  rcases p with _ | _ | f <;> simp [nonce_builtin, NonceFn.isLib]

theorem nonce_builtin_none {F : Type} : nonce_builtin (none : Option (NonceFn F)) = true := rfl

theorem nonce_builtin_lib {F : Type} : nonce_builtin (some (NonceFn.lib : NonceFn F)) = true := rfl

theorem nonce_builtin_user {F : Type} (f : F) : nonce_builtin (some (NonceFn.user f)) = false := rfl

theorem ecdsa_nonce_none (chk : Bool) (msg32 seckey : List UInt8) (noncedata : Option (List UInt8)) (count : UInt32) :
    ecdsa_nonce chk none msg32 seckey noncedata count = nonce_function_rfc6979 chk msg32 seckey none noncedata count :=
  rfl

theorem ecdsa_nonce_builtin (chk : Bool) (p : Option (NonceFn NonceFp)) (hp : nonce_builtin p = true)
    (msg32 seckey : List UInt8) (noncedata : Option (List UInt8)) (count : UInt32) :
    ecdsa_nonce chk p msg32 seckey noncedata count = ecdsa_nonce chk none msg32 seckey noncedata count := by
  unfold ecdsa_nonce
  rw [hp, nonce_builtin_none]
  rfl

theorem ecdsa_nonce_user_rfc6979 (chk : Bool) (msg32 seckey : List UInt8) (noncedata : Option (List UInt8))
    (count : UInt32) :
    ecdsa_nonce chk (some (.user (nonce_function_rfc6979 chk))) msg32 seckey noncedata count =
      ecdsa_nonce chk none msg32 seckey noncedata count := rfl

theorem sign_loop_congr (chk : Bool) (ctx : GenCtx) (p q : Option (NonceFn NonceFp)) (msg32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (sec msg : Sc)
    (h : ∀ count, ecdsa_nonce chk p msg32 seckey noncedata count = ecdsa_nonce chk q msg32 seckey noncedata count) :
    ∀ (fuel : Nat) (count : UInt32) (st : Sc × Sc × Int),
      sign_loop chk ctx p msg32 seckey noncedata sec msg fuel count st =
        sign_loop chk ctx q msg32 seckey noncedata sec msg fuel count st := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro count st
    obtain ⟨r, s, recid⟩ := st
    simp only [sign_loop, h count, ih]

theorem ecdsa_sign_inner_congr (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msg32 seckey : List UInt8)
    (p q : Option (NonceFn NonceFp)) (noncedata : Option (List UInt8))
    (h : ∀ count, ecdsa_nonce chk p msg32 seckey noncedata count = ecdsa_nonce chk q msg32 seckey noncedata count) :
    ecdsa_sign_inner chk ctx fuel msg32 seckey p noncedata =
      ecdsa_sign_inner chk ctx fuel msg32 seckey q noncedata := by
  simp only [ecdsa_sign_inner, sign_loop_congr chk ctx p q msg32 seckey noncedata _ _ h]

theorem ecdsa_sign_inner_builtin (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msg32 seckey : List UInt8)
    (p : Option (NonceFn NonceFp)) (hp : nonce_builtin p = true) (noncedata : Option (List UInt8)) :
    ecdsa_sign_inner chk ctx fuel msg32 seckey p noncedata =
      ecdsa_sign_inner chk ctx fuel msg32 seckey none noncedata :=
  ecdsa_sign_inner_congr chk ctx fuel msg32 seckey p none noncedata
    (ecdsa_nonce_builtin chk p hp msg32 seckey noncedata)

theorem ecdsa_sign_builtin (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (p : Option (NonceFn NonceFp)) (hp : nonce_builtin p = true) (noncedata : Option (List UInt8)) :
    ecdsa_sign chk ctx fuel msghash32 seckey p noncedata = ecdsa_sign chk ctx fuel msghash32 seckey none noncedata := by
  simp only [ecdsa_sign, ecdsa_sign_inner_builtin chk ctx fuel msghash32 seckey p hp noncedata]

theorem ecdsa_sign_recoverable_builtin (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (p : Option (NonceFn NonceFp)) (hp : nonce_builtin p = true) (noncedata : Option (List UInt8)) :
    ecdsa_sign_recoverable chk ctx fuel msghash32 seckey p noncedata =
      ecdsa_sign_recoverable chk ctx fuel msghash32 seckey none noncedata := by
  simp only [ecdsa_sign_recoverable, ecdsa_sign_inner_builtin chk ctx fuel msghash32 seckey p hp noncedata]

theorem ecdsa_sign_lib (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) :
    ecdsa_sign chk ctx fuel msghash32 seckey (some .lib) noncedata =
      ecdsa_sign chk ctx fuel msghash32 seckey none noncedata :=
  ecdsa_sign_builtin chk ctx fuel msghash32 seckey _ nonce_builtin_lib noncedata

theorem ecdsa_sign_recoverable_lib (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) :
    ecdsa_sign_recoverable chk ctx fuel msghash32 seckey (some .lib) noncedata =
      ecdsa_sign_recoverable chk ctx fuel msghash32 seckey none noncedata :=
  ecdsa_sign_recoverable_builtin chk ctx fuel msghash32 seckey _ nonce_builtin_lib noncedata

theorem ecdsa_sign_user_rfc6979 (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) :
    ecdsa_sign chk ctx fuel msghash32 seckey (some (.user (nonce_function_rfc6979 chk))) noncedata =
      ecdsa_sign chk ctx fuel msghash32 seckey none noncedata := by
  simp only [ecdsa_sign, ecdsa_sign_inner_congr chk ctx fuel msghash32 seckey _ none noncedata
    (ecdsa_nonce_user_rfc6979 chk msghash32 seckey noncedata)]

theorem ecdsa_sign_recoverable_user_rfc6979 (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) :
    ecdsa_sign_recoverable chk ctx fuel msghash32 seckey (some (.user (nonce_function_rfc6979 chk))) noncedata =
      ecdsa_sign_recoverable chk ctx fuel msghash32 seckey none noncedata := by
  simp only [ecdsa_sign_recoverable, ecdsa_sign_inner_congr chk ctx fuel msghash32 seckey _ none noncedata
    (ecdsa_nonce_user_rfc6979 chk msghash32 seckey noncedata)]

theorem schnorrsig_nonce_none (chk : Bool) (msg seckey pk_buf : List UInt8) (ndata : Option (List UInt8)) :
    schnorrsig_nonce chk none msg seckey pk_buf ndata =
      nonce_function_bip340 chk msg seckey pk_buf (some bip340_algo) ndata := rfl

theorem schnorrsig_nonce_builtin (chk : Bool) (p : Option (NonceFn NonceFpH)) (hp : nonce_builtin p = true)
    (msg seckey pk_buf : List UInt8) (ndata : Option (List UInt8)) :
    schnorrsig_nonce chk p msg seckey pk_buf ndata = schnorrsig_nonce chk none msg seckey pk_buf ndata := by
  unfold schnorrsig_nonce
  rw [hp, nonce_builtin_none]
  rfl

theorem schnorrsig_nonce_user_bip340 (chk : Bool) (msg seckey pk_buf : List UInt8) (ndata : Option (List UInt8)) :
    schnorrsig_nonce chk (some (.user (nonce_function_bip340_fp chk))) msg seckey pk_buf ndata =
      schnorrsig_nonce chk none msg seckey pk_buf ndata := rfl

theorem schnorrsig_sign_internal_congr (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (p q : Option (NonceFn NonceFpH)) (ndata : Option (List UInt8))
    (h : ∀ seckey pk_buf,
      schnorrsig_nonce chk p msg seckey pk_buf ndata = schnorrsig_nonce chk q msg seckey pk_buf ndata) :
    schnorrsig_sign_internal chk ctx msg keypair p ndata = schnorrsig_sign_internal chk ctx msg keypair q ndata := by
  simp only [schnorrsig_sign_internal, h]

theorem schnorrsig_sign_internal_builtin (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (p : Option (NonceFn NonceFpH)) (hp : nonce_builtin p = true) (ndata : Option (List UInt8)) :
    schnorrsig_sign_internal chk ctx msg keypair p ndata = schnorrsig_sign_internal chk ctx msg keypair none ndata :=
  schnorrsig_sign_internal_congr chk ctx msg keypair p none ndata
    (fun seckey pk_buf => schnorrsig_nonce_builtin chk p hp msg seckey pk_buf ndata)

theorem schnorrsig_sign_internal_lib (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (ndata : Option (List UInt8)) :
    schnorrsig_sign_internal chk ctx msg keypair (some .lib) ndata =
      schnorrsig_sign_internal chk ctx msg keypair none ndata :=
  schnorrsig_sign_internal_builtin chk ctx msg keypair _ nonce_builtin_lib ndata

theorem schnorrsig_sign_internal_user_bip340 (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (ndata : Option (List UInt8)) :
    schnorrsig_sign_internal chk ctx msg keypair (some (.user (nonce_function_bip340_fp chk))) ndata =
      schnorrsig_sign_internal chk ctx msg keypair none ndata :=
  schnorrsig_sign_internal_congr chk ctx msg keypair _ none ndata
    (fun seckey pk_buf => schnorrsig_nonce_user_bip340 chk msg seckey pk_buf ndata)

theorem schnorrsig_sign32_eq (chk : Bool) (ctx : GenCtx) (msg32 keypair : List UInt8)
    (aux_rand32 : Option (List UInt8)) :
    schnorrsig_sign32 chk ctx msg32 keypair aux_rand32 =
      schnorrsig_sign_internal chk ctx (msg32.take 32) keypair none aux_rand32 :=
  schnorrsig_sign_internal_lib chk ctx _ keypair aux_rand32

theorem memcmp_var_eq_zero : ∀ (a b : List UInt8), a.length = b.length → (memcmp_var a b = 0 ↔ a = b)
  | [], [], _ => by simp [memcmp_var]
  | x :: xs, y :: ys, h => by
    have ih := memcmp_var_eq_zero xs ys (by simpa using h)
    unfold memcmp_var
    by_cases hxy : x = y
    · subst hxy
      simp [ih]
    · have hn : (x.toNat : Int) - y.toNat ≠ 0 := by
        intro e
        exact hxy (UInt8.toNat_inj.mp (by omega))
      simp [hn, hxy]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem schnorrsig_sign_custom_none (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8) :
    schnorrsig_sign_custom chk ctx msg keypair none = schnorrsig_sign_internal chk ctx msg keypair none none := rfl

theorem schnorrsig_sign_custom_magic (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8) (ep : SchnorrsigExtraparams)
    (hm : ep.magic.take 4 = schnorrsig_extraparams_magic) :
    schnorrsig_sign_custom chk ctx msg keypair (some ep) =
      schnorrsig_sign_internal chk ctx msg keypair ep.noncefp ep.ndata := by
  have h0 : memcmp_var (ep.magic.take 4) schnorrsig_extraparams_magic = 0 := by
    rw [hm]; exact (memcmp_var_eq_zero _ _ rfl).mpr rfl
  simp only [schnorrsig_sign_custom, h0, bne_self_eq_false, Bool.false_eq_true, ite_false]
  rfl

theorem schnorrsig_sign_custom_bad_magic (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (ep : SchnorrsigExtraparams) (hl : ep.magic.length = 4) (hm : ep.magic ≠ schnorrsig_extraparams_magic) :
    schnorrsig_sign_custom chk ctx msg keypair (some ep) = none := by
  have ht : ep.magic.take 4 = ep.magic := List.take_of_length_le (by omega)
  have h0 : memcmp_var (ep.magic.take 4) schnorrsig_extraparams_magic ≠ 0 := by
    rw [ht]; exact fun e => hm ((memcmp_var_eq_zero _ _ (by rw [hl]; rfl)).mp e)
  simp only [schnorrsig_sign_custom, bne_iff_ne, ne_eq, h0, not_false_eq_true, ite_true]
  rfl

theorem schnorrsig_sign_custom_init (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8) :
    schnorrsig_sign_custom chk ctx msg keypair (some schnorrsig_extraparams_init) =
      schnorrsig_sign_custom chk ctx msg keypair none :=
  schnorrsig_sign_custom_magic chk ctx msg keypair _ rfl

theorem schnorrsig_sign_custom_builtin (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (p : Option (NonceFn NonceFpH)) (hp : nonce_builtin p = true) (ndata : Option (List UInt8)) :
    schnorrsig_sign_custom chk ctx msg keypair (some ⟨schnorrsig_extraparams_magic, p, ndata⟩) =
      schnorrsig_sign_internal chk ctx msg keypair none ndata := by
  rw [schnorrsig_sign_custom_magic chk ctx msg keypair _ rfl]
  exact schnorrsig_sign_internal_builtin chk ctx msg keypair p hp ndata

theorem schnorrsig_sign_custom_lib (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8)
    (ndata : Option (List UInt8)) :
    schnorrsig_sign_custom chk ctx msg keypair (some ⟨schnorrsig_extraparams_magic, some .lib, ndata⟩) =
      schnorrsig_sign_custom chk ctx msg keypair (some ⟨schnorrsig_extraparams_magic, none, ndata⟩) := by
  rw [schnorrsig_sign_custom_builtin chk ctx msg keypair _ nonce_builtin_lib ndata,
    schnorrsig_sign_custom_builtin chk ctx msg keypair _ nonce_builtin_none ndata]

end Sign
