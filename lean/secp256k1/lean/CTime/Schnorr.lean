import CTime.Ecdsa
import Sign.BipNonce

namespace CTime

open Field Group Scalar MagGen Top Sign Libsecp

def pubkey_load_L (chk : Bool) (data : List UInt8) : TM Ge := do
  let ge ← lift (ge_from_bytes chk data)
  let z ← lift (fe_is_zero chk ge.x)
  emit (.br z)
  if z then lift none else pure ge

def keypair_seckey_load_L (chk : Bool) (keypair : List UInt8) : TM Sc := do
  let sv ← lift (set_b32_seckey chk (at32 keypair 0))
  emit (.decl [if sv.2 then 1 else 0])
  emit (.br !sv.2)
  if !sv.2 then lift none else pure sv.1

def keypair_load_L (chk : Bool) (keypair : List UInt8) : TM (Sc × Ge) := do
  emit (.decl ((keypair.drop 32).map UInt8.toNat))
  let pk ← pubkey_load_L chk (keypair.drop 32)
  emit (.br true)
  emit (.br true)
  let sk ← keypair_seckey_load_L chk keypair
  emit (.br false)
  pure (sk, pk)

def kpTrace (keypair : List UInt8) : List Ev :=
  [.decl ((keypair.drop 32).map UInt8.toNat)] ++ ([] ++ ([] ++ ([.br false] ++ []))) ++
    ([.br true] ++ ([.br true] ++ ([] ++ ([.decl [1]] ++ ([.br false] ++ [])) ++ ([.br false] ++ []))))

theorem res_keypair_load (chk : Bool) (keypair : List UInt8) :
    res (keypair_load_L chk keypair) = keypair_load chk keypair := by
  unfold keypair_load_L keypair_load pubkey_load_L pubkey_load keypair_seckey_load_L keypair_seckey_load
  simp only [res_bind, res_emit, res_lift, Option.bind_some]
  rcases ge_from_bytes chk (keypair.drop 32) with _ | g
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_is_zero chk g.x with _ | z
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  cases z
  · simp only [Bool.false_eq_true, ite_false, Option.bind_some, res_pure]
    rcases set_b32_seckey chk (at32 keypair 0) with _ | ⟨sk, v⟩
    · rfl
    cases v
    · simp [res_lift]
    · simp [res_pure]
  · simp [res_lift]

theorem tr_keypair_load (chk : Bool) (keypair : List UInt8) : Tr (keypair_load_L chk keypair) (kpTrace keypair) := by
  unfold keypair_load_L kpTrace
  intro a t h
  obtain ⟨u, t1, t2, h1, h2, ht⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨pk, t3, t4, h3, h4, ht2⟩ := bind_some_cases _ _ _ _ h2
  have e3 : t3 = [] ++ ([] ++ ([.br false] ++ [])) := by
    unfold pubkey_load_L at h3
    obtain ⟨g, s1, s2, g1, g2, gt⟩ := bind_some_cases _ _ _ _ h3
    obtain ⟨z, s3, s4, g3, g4, gt2⟩ := bind_some_cases _ _ _ _ g2
    obtain ⟨u2, s5, s6, g5, g6, gt3⟩ := bind_some_cases _ _ _ _ g4
    cases z
    · simp only [Bool.false_eq_true, ite_false] at g6
      rw [gt, gt2, gt3, tr_lift _ g s1 g1, tr_lift _ false s3 g3, tr_emit _ u2 s5 g5, tr_pure _ pk s6 g6]
    · simp only [ite_true] at g6
      unfold lift at g6
      cases g6
  obtain ⟨u3, t5, t6, h5, h6, ht3⟩ := bind_some_cases _ _ _ _ h4
  obtain ⟨u4, t7, t8, h7, h8, ht4⟩ := bind_some_cases _ _ _ _ h6
  obtain ⟨sk, t9, t10, h9, h10, ht5⟩ := bind_some_cases _ _ _ _ h8
  have e9 : t9 = [] ++ ([.decl [1]] ++ ([.br false] ++ [])) := by
    unfold keypair_seckey_load_L at h9
    obtain ⟨sv, s1, s2, g1, g2, gt⟩ := bind_some_cases _ _ _ _ h9
    obtain ⟨u5, s3, s4, g3, g4, gt2⟩ := bind_some_cases _ _ _ _ g2
    obtain ⟨u6, s5, s6, g5, g6, gt3⟩ := bind_some_cases _ _ _ _ g4
    obtain ⟨sk', v⟩ := sv
    cases v
    · simp only [Bool.not_false, ite_true] at g6
      unfold lift at g6
      cases g6
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false] at g6
      rw [gt, gt2, gt3, tr_lift _ _ s1 g1, tr_emit _ u5 s3 g3, tr_emit _ u6 s5 g5, tr_pure _ sk s6 g6]
      rfl
  obtain ⟨u5, t11, t12, h11, h12, ht6⟩ := bind_some_cases _ _ _ _ h10
  rw [ht, ht2, ht3, ht4, ht5, ht6, tr_emit _ u t1 h1, e3, tr_emit _ u3 t5 h5, tr_emit _ u4 t7 h7, e9,
    tr_emit _ u5 t11 h11, tr_pure _ a t12 h12]
  simp

def aux_L (chk : Bool) (key32 : List UInt8) : Option (List UInt8) → TM (List UInt8)
  | some d => do
    let sha ← lift (sha256_initialize_midstate chk freshSha 64 aux_midstate)
    let sha ← sha256_write_L chk sha256_transform sha (d.take 32)
    let (m, _) ← sha256_finalize_L chk sha256_transform sha
    pure (xor32 m key32)
  | none => pure (xor32 key32 ZERO_MASK)

def auxTrace : Option (List UInt8) → List Ev
  | some d => [] ++ (writeTrace 64 (d.take 32).length ++ (finTrace (64 + UInt64.ofNat (d.take 32).length) ++ []))
  | none => []

theorem midstate_bytes (chk : Bool) (s : Sha256.St) (h : Sha) (e : sha256_initialize_midstate chk freshSha 64 s = some h) :
    h.bytes = 64 := by
  unfold sha256_initialize_midstate at e
  obtain ⟨u, -, e2⟩ := Option.bind_eq_some_iff.mp e
  cases e2
  rfl

theorem xor32_len (a b : List UInt8) : (xor32 a b).length = 32 := by simp [xor32]

theorem tr_aux (chk : Bool) (key32 : List UInt8) (data : Option (List UInt8)) :
    TrQ (aux_L chk key32 data) (auxTrace data) (fun m => m.length = 32) := by
  cases data with
  | none => exact trq_pure _ _ _ rfl (xor32_len _ _)
  | some d =>
    unfold aux_L auxTrace
    refine trq_bind' _ _ _ _ _ (fun h => h.bytes = 64) _ (trq_lift _ _ (midstate_bytes chk _)) (fun h hb => ?_) rfl
    refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h _) (fun h2 e2 => ?_) (by rw [hb])
    refine trq_bind' _ _ _ _ _ _ _ (trq_finalize chk sha256_transform h2) (fun p _ => ?_) (by rw [e2, hb])
    exact trq_pure _ _ _ rfl (xor32_len _ _)

def nonce_bip340_L (chk : Bool) (msg key32 xonly_pk32 : List UInt8) (data : Option (List UInt8)) :
    TM (Int × List UInt8) := do
  emit (.br false)
  emit (.br data.isSome)
  let masked_key ← aux_L chk key32 data
  emit (.br true)
  let sha ← lift (sha256_initialize_midstate chk freshSha 64 nonce_midstate)
  let sha ← sha256_write_L chk sha256_transform sha masked_key
  let sha ← sha256_write_L chk sha256_transform sha (xonly_pk32.take 32)
  let sha ← sha256_write_L chk sha256_transform sha msg
  let (nonce32, _) ← sha256_finalize_L chk sha256_transform sha
  pure (1, nonce32)

def bipNonceTrace (data : Option (List UInt8)) (pkl ml : Nat) : List Ev :=
  [.br false] ++ ([.br data.isSome] ++ (auxTrace data ++ ([.br true] ++ ([] ++ (writeTrace 64 32 ++
    (writeTrace (64 + UInt64.ofNat 32) pkl ++ (writeTrace (64 + UInt64.ofNat 32 + UInt64.ofNat pkl) ml ++
      (finTrace (64 + UInt64.ofNat 32 + UInt64.ofNat pkl + UInt64.ofNat ml) ++ []))))))))

theorem res_nonce_bip340 (chk : Bool) (msg key32 xonly_pk32 : List UInt8) (data : Option (List UInt8)) :
    res (nonce_bip340_L chk msg key32 xonly_pk32 data) =
      nonce_function_bip340 chk msg key32 xonly_pk32 (some bip340_algo) data := by
  unfold nonce_bip340_L nonce_function_bip340
  cases data with
  | none =>
    simp [aux_L, res_bind, res_emit, res_lift, res_write, res_finalize, res_pure]
  | some d =>
    simp [aux_L, res_bind, res_emit, res_lift, res_write, res_finalize, res_pure, Option.bind_assoc]

theorem trq_nonce_bip340 (chk : Bool) (msg key32 xonly_pk32 : List UInt8) (data : Option (List UInt8)) :
    TrQ (nonce_bip340_L chk msg key32 xonly_pk32 data) (bipNonceTrace data (xonly_pk32.take 32).length msg.length)
      (fun p => p.1 = 1 ∧ p.2.length = 32) := by
  unfold nonce_bip340_L bipNonceTrace
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl
  refine trq_bind' _ _ _ _ _ _ _ (tr_aux chk key32 data) (fun mk hm => ?_) rfl
  refine trq_bind' _ _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_) rfl
  refine trq_bind' _ _ _ _ _ (fun h => h.bytes = 64) _ (trq_lift _ _ (midstate_bytes chk _)) (fun h hb => ?_) rfl
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h mk) (fun h1 e1 => ?_) (by rw [hb, hm])
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h1 _) (fun h2 e2 => ?_) (by rw [e1, hb, hm])
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h2 msg) (fun h3 e3 => ?_) (by rw [e2, e1, hb, hm])
  exact trq_bind' _ _ _ _ _ _ _ (trq_finalize chk sha256_transform h3) (fun p hp => trq_pure _ _ _ rfl ⟨rfl, hp⟩)
    (by rw [e3, e2, e1, hb, hm])

def challenge_L (chk : Bool) (r32 msg pubkey32 : List UInt8) : TM Sc := do
  let sha ← lift (sha256_initialize_midstate chk freshSha 64 Bip340.schnorrsig_midstate)
  let sha ← sha256_write_L chk sha256_transform sha r32
  let sha ← sha256_write_L chk sha256_transform sha pubkey32
  let sha ← sha256_write_L chk sha256_transform sha msg
  let (buf, _) ← sha256_finalize_L chk sha256_transform sha
  lift (do
    let (e, _) ← set_b32 chk (fun i => buf.getD i 0)
    pure e)

def chalTrace (rl pl ml : Nat) : List Ev :=
  [] ++ (writeTrace 64 rl ++ (writeTrace (64 + UInt64.ofNat rl) pl ++
    (writeTrace (64 + UInt64.ofNat rl + UInt64.ofNat pl) ml ++
      (finTrace (64 + UInt64.ofNat rl + UInt64.ofNat pl + UInt64.ofNat ml) ++ []))))

theorem tr_challenge (chk : Bool) (r32 msg pubkey32 : List UInt8) :
    Tr (challenge_L chk r32 msg pubkey32) (chalTrace r32.length pubkey32.length msg.length) := by
  unfold challenge_L chalTrace
  refine tr_of_trq _ _ (fun _ => True) ?_
  refine trq_bind' _ _ _ _ _ (fun h => h.bytes = 64) _ (trq_lift _ _ (midstate_bytes chk _)) (fun h hb => ?_) rfl
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h r32) (fun h1 e1 => ?_) (by rw [hb])
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h1 _) (fun h2 e2 => ?_) (by rw [e1, hb])
  refine trq_bind' _ _ _ _ _ _ _ (trq_write chk sha256_transform h2 msg) (fun h3 e3 => ?_) (by rw [e2, e1, hb])
  exact trq_bind' _ _ _ _ _ _ _ (trq_finalize chk sha256_transform h3) (fun _ _ => trq_of_tr _ _ (tr_lift _))
    (by rw [e3, e2, e1, hb])

theorem res_challenge (chk : Bool) (r32 msg pubkey32 : List UInt8)
    (hl : r32.length + pubkey32.length + msg.length < 2 ^ 60) :
    res (challenge_L chk r32 msg pubkey32) =
      Bip340.schnorrsig_challenge chk (Bip340.libsecpImpl chk freshSha) r32 msg pubkey32 := by
  obtain ⟨h0, e0, r0⟩ := midstate_rel chk Bip340.challengePrefix Bip340.challengePrefix_length _
    Bip340.midstate_spec.1
  have l0 := Bip340.challengePrefix_length
  obtain ⟨h1, e1, r1⟩ := write_ok chk h0 _ r32 r0 (by omega)
  obtain ⟨h2, e2, r2⟩ := write_ok chk h1 _ pubkey32 r1 (by simp; omega)
  obtain ⟨h3, e3, r3⟩ := write_ok chk h2 _ msg r2 (by simp; omega)
  obtain ⟨h4, e4⟩ := fin_ok chk h3 _ r3 (by simp; omega)
  unfold challenge_L Bip340.schnorrsig_challenge Bip340.schnorrsig_sha256_tagged Bip340.libsecpImpl
  simp only [res_bind, res_lift, res_write, res_finalize, e0, e1, e2, e3, e4, Option.bind_some, Option.map_some,
    opt_some_bind]

def schnorrsig_sign_internal_L (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8) (ndata : Option (List UInt8)) :
    TM (Int × List UInt8) := do
  emit (.br (ctx.built == 0))
  if ctx.built == 0 then lift none else do
    let skpk ← keypair_load_L chk keypair
    let odd ← lift (fe_is_odd chk skpk.2.y)
    emit (.br (odd != 0))
    let sk ← lift (neg_if chk skpk.1 (odd != 0))
    let seckey ← lift (get_b32 chk sk)
    let pk_buf ← lift (fe_get_b32 chk skpk.2.x)
    emit (.br true)
    let rn ← nonce_bip340_L chk msg seckey pk_buf ndata
    let kk ← lift (do
      let nonce32 := if rn.2.length = 32 then rn.2 else zeros32
      let ret := rn.1 != 0
      let (k, _) ← set_b32 chk (Sign.bget nonce32)
      let kz ← is_zero chk k
      let ret := ret && !kz
      let k ← scalar_cmov chk k MagGen.scalar_one (if ret then 0 else 1)
      pure (k, ret))
    let r ← ecmult_gen_ge_L chk prec ctx kk.1
    emit (.decl (geCode r))
    emit (.leak (feCode r.y))
    let ry ← lift (fe_normalize_var chk r.y)
    let oddr ← lift (fe_is_odd chk ry)
    emit (.br (oddr != 0))
    let k ← lift (neg_if chk kk.1 (oddr != 0))
    emit (.leak (feCode r.x))
    let rx ← lift (fe_normalize_var chk r.x)
    let sig0 ← lift (fe_get_b32 chk rx)
    let e ← challenge_L chk sig0 msg pk_buf
    lift (do
      let e ← mul chk e sk
      let (e, _) ← add chk e k
      let sig1 ← get_b32 chk e
      pure (if kk.2 then 1 else 0, memczero (sig0 ++ sig1) !kk.2))

theorem fe_get_b32_len (chk : Bool) (a : Fe) (b : List UInt8) (h : fe_get_b32 chk a = some b) : b.length = 32 := by
  unfold fe_get_b32 at h
  obtain ⟨u, -, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u2, -, h3⟩ := Option.bind_eq_some_iff.mp h2
  cases h3
  simp [impl_get_b32, write_be64]

theorem res_sign_internal (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8) (ndata : Option (List UInt8))
    (hm : msg.length < 2 ^ 59) :
    res (schnorrsig_sign_internal_L chk ctx msg keypair ndata) = schnorrsig_sign_internal chk ctx msg keypair none ndata := by
  unfold schnorrsig_sign_internal_L schnorrsig_sign_internal
  rw [res_bind, res_emit, Option.bind_some]
  by_cases hb : (ctx.built == 0) = true
  · rw [ite_eq_left hb, ite_eq_left hb, res_lift]
    rfl
  rw [ite_eq_right hb, ite_eq_right hb, res_bind, res_keypair_load]
  rcases keypair_load chk keypair with _ | ⟨sk, pk⟩
  · rfl
  rw [Option.bind_some, opt_some_bind]
  dsimp only
  rw [res_bind, res_lift]
  rcases fe_is_odd chk pk.y with _ | odd
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
  rcases neg_if chk sk (odd != 0) with _ | sk'
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases get_b32 chk sk' with _ | seckey
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases hpb : fe_get_b32 chk pk.x with _ | pk_buf
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_nonce_bip340,
    schnorrsig_nonce_none]
  rcases nonce_function_bip340 chk msg seckey pk_buf (some bip340_algo) ndata with _ | ⟨r1, nonce⟩
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  dsimp only
  rcases set_b32 chk (Sign.bget (if nonce.length = 32 then nonce else zeros32)) with _ | ⟨k, c⟩
  · rfl
  simp only [opt_some_bind]
  rcases is_zero chk k with _ | kz
  · rfl
  simp only [opt_some_bind]
  rcases scalar_cmov chk k MagGen.scalar_one (if (r1 != 0 && !kz) = true then 0 else 1) with _ | k'
  · rfl
  simp only [opt_some_bind, Option.pure_def, Option.bind_some]
  rw [res_bind, res_ecmult_gen_ge]
  rcases ecmult_gen_ge chk prec ctx k' with _ | r
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_emit, Option.bind_some,
    res_bind, res_lift]
  rcases fe_normalize_var chk r.y with _ | ry
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases fe_is_odd chk ry with _ | oddr
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
  rcases neg_if chk k' (oddr != 0) with _ | k2
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
  rcases fe_normalize_var chk r.x with _ | rx
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases hs0 : fe_get_b32 chk rx with _ | sig0
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind,
    res_challenge chk sig0 msg pk_buf (by rw [fe_get_b32_len chk _ _ hs0, fe_get_b32_len chk _ _ hpb]; omega)]
  rcases Bip340.schnorrsig_challenge chk (Bip340.libsecpImpl chk freshSha) sig0 msg pk_buf with _ | e
  · rfl
  rw [Option.bind_some, opt_some_bind, res_lift]

def pkOddOf (chk : Bool) (keypair : List UInt8) : Bool :=
  match ge_from_bytes chk (keypair.drop 32) with
  | some g => match fe_is_odd chk g.y with
    | some o => o != 0
    | none => false
  | none => false

def rOddOf (chk : Bool) (r : Ge) : Bool :=
  match fe_normalize_var chk r.y with
  | some ry => match fe_is_odd chk ry with
    | some o => o != 0
    | none => false
  | none => false

def schnorrTrace (chk : Bool) (keypair : List UInt8) (ndata : Option (List UInt8)) (ml : Nat) (r : Ge) : List Ev :=
  Ev.br false :: (kpTrace keypair ++ ([] ++ ([Ev.br (pkOddOf chk keypair)] ++ ([] ++ ([] ++ ([] ++ ([Ev.br true] ++
    (bipNonceTrace ndata 32 ml ++ ([] ++ (genTrace ++ invTrace ++ ([Ev.decl (geCode r)] ++ ([Ev.leak (feCode r.y)] ++
      ([] ++ ([] ++ ([Ev.br (rOddOf chk r)] ++ ([] ++ ([Ev.leak (feCode r.x)] ++ ([] ++ ([] ++
        (chalTrace 32 32 ml ++ []))))))))))))))))))))

theorem schnorr_trace (chk : Bool) (ctx : GenCtx) (msg keypair : List UInt8) (ndata : Option (List UInt8))
    (out : Int × List UInt8) (t : List Ev) (h : schnorrsig_sign_internal_L chk ctx msg keypair ndata = some (out, t)) :
    ∃ r, t = schnorrTrace chk keypair ndata msg.length r := by
  unfold schnorrsig_sign_internal_L at h
  obtain ⟨t', h', ht⟩ := tr_wrap (ctx.built == 0) _ out t h
  obtain ⟨skpk, t1, t2, h1, h2, e12⟩ := bind_some_cases _ _ _ _ h'
  have tr1 := tr_keypair_load chk keypair skpk t1 h1
  have kl := res_of_some h1
  rw [res_keypair_load] at kl
  obtain ⟨sk, pk⟩ := skpk
  obtain ⟨pk', epk, kl2⟩ := Option.bind_eq_some_iff.mp kl
  obtain ⟨sk', -, kl3⟩ := Option.bind_eq_some_iff.mp kl2
  cases kl3
  unfold pubkey_load at epk
  obtain ⟨g, eg, epk2⟩ := Option.bind_eq_some_iff.mp epk
  obtain ⟨z, -, epk3⟩ := Option.bind_eq_some_iff.mp epk2
  have hg : g = pk := by
    cases z
    · simp only [Bool.false_eq_true, ite_false] at epk3
      exact Option.some.inj epk3
    · simp only [ite_true] at epk3
      cases epk3
  subst hg
  obtain ⟨odd, t3, t4, h3, h4, e34⟩ := bind_some_cases _ _ _ _ h2
  obtain ⟨eodd, tr3⟩ := lift_some h3
  obtain ⟨u1, t5, t6, h5, h6, e56⟩ := bind_some_cases _ _ _ _ h4
  have tr5 := tr_emit _ u1 t5 h5
  obtain ⟨sk2, t7, t8, h7, h8, e78⟩ := bind_some_cases _ _ _ _ h6
  have tr7 := (lift_some h7).2
  obtain ⟨seckey, t9, t10, h9, h10, e910⟩ := bind_some_cases _ _ _ _ h8
  have tr9 := (lift_some h9).2
  obtain ⟨pk_buf, t11, t12, h11, h12, e1112⟩ := bind_some_cases _ _ _ _ h10
  obtain ⟨epb, tr11⟩ := lift_some h11
  have lpb := fe_get_b32_len chk _ _ epb
  obtain ⟨u2, t13, t14, h13, h14, e1314⟩ := bind_some_cases _ _ _ _ h12
  have tr13 := tr_emit _ u2 t13 h13
  obtain ⟨rn, t15, t16, h15, h16, e1516⟩ := bind_some_cases _ _ _ _ h14
  have tr15 := (trq_nonce_bip340 chk msg seckey pk_buf ndata rn t15 h15).1
  obtain ⟨kk, t17, t18, h17, h18, e1718⟩ := bind_some_cases _ _ _ _ h16
  have tr17 := (lift_some h17).2
  obtain ⟨r, t19, t20, h19, h20, e1920⟩ := bind_some_cases _ _ _ _ h18
  have tr19 := tr_ecmult_gen_ge chk prec ctx kk.1 r t19 h19
  obtain ⟨u3, t21, t22, h21, h22, e2122⟩ := bind_some_cases _ _ _ _ h20
  have tr21 := tr_emit _ u3 t21 h21
  obtain ⟨u4, t23, t24, h23, h24, e2324⟩ := bind_some_cases _ _ _ _ h22
  have tr23 := tr_emit _ u4 t23 h23
  obtain ⟨ry, t25, t26, h25, h26, e2526⟩ := bind_some_cases _ _ _ _ h24
  obtain ⟨ery, tr25⟩ := lift_some h25
  obtain ⟨oddr, t27, t28, h27, h28, e2728⟩ := bind_some_cases _ _ _ _ h26
  obtain ⟨eoddr, tr27⟩ := lift_some h27
  obtain ⟨u5, t29, t30, h29, h30, e2930⟩ := bind_some_cases _ _ _ _ h28
  have tr29 := tr_emit _ u5 t29 h29
  obtain ⟨k, t31, t32, h31, h32, e3132⟩ := bind_some_cases _ _ _ _ h30
  have tr31 := (lift_some h31).2
  obtain ⟨u6, t33, t34, h33, h34, e3334⟩ := bind_some_cases _ _ _ _ h32
  have tr33 := tr_emit _ u6 t33 h33
  obtain ⟨rx, t35, t36, h35, h36, e3536⟩ := bind_some_cases _ _ _ _ h34
  have tr35 := (lift_some h35).2
  obtain ⟨sig0, t37, t38, h37, h38, e3738⟩ := bind_some_cases _ _ _ _ h36
  obtain ⟨es0, tr37⟩ := lift_some h37
  have ls0 := fe_get_b32_len chk _ _ es0
  obtain ⟨e, t39, t40, h39, h40, e3940⟩ := bind_some_cases _ _ _ _ h38
  have tr39 := tr_challenge chk sig0 msg pk_buf e t39 h39
  have tr40 := (lift_some h40).2
  have hpo : pkOddOf chk keypair = (odd != 0) := by
    unfold pkOddOf
    rw [eg]
    simp only at eodd
    dsimp only
    rw [eodd]
  have hro : rOddOf chk r = (oddr != 0) := by
    unfold rOddOf
    rw [ery]
    dsimp only
    rw [eoddr]
  refine ⟨r, ?_⟩
  rw [ht, e12, e34, e56, e78, e910, e1112, e1314, e1516, e1718, e1920, e2122, e2324, e2526, e2728, e2930, e3132,
    e3334, e3536, e3738, e3940, tr1, tr3, tr5, tr7, tr9, tr11, tr13, tr15, tr17, tr19, tr21, tr23, tr25, tr27,
    tr29, tr31, tr33, tr35, tr37, tr39, tr40, schnorrTrace, hpo, hro, ls0, List.length_take, lpb, Nat.min_self]

theorem nd_aux (d : Option (List UInt8)) : (auxTrace d).filter isDecl = [] := by
  cases d <;> simp [auxTrace, List.filter_append, nd_write, nd_fin]

theorem nd_bipNonce (d : Option (List UInt8)) (pkl ml : Nat) : (bipNonceTrace d pkl ml).filter isDecl = [] := by
  simp [bipNonceTrace, List.filter_append, nd_write, nd_fin, nd_aux, isDecl]

theorem nd_chal (rl pl ml : Nat) : (chalTrace rl pl ml).filter isDecl = [] := by
  simp [chalTrace, List.filter_append, nd_write, nd_fin]

theorem decl_kp (keypair : List UInt8) :
    (kpTrace keypair).filter isDecl = [.decl ((keypair.drop 32).map UInt8.toNat), .decl [1]] := by
  simp only [kpTrace, List.cons_append, List.nil_append, List.append_nil, List.filter_cons,
    isDecl, List.filter_nil, ite_true, ite_false, Bool.false_eq_true]

theorem decl_schnorr (chk : Bool) (keypair : List UInt8) (ndata : Option (List UInt8)) (ml : Nat) (r : Ge) :
    declOf (schnorrTrace chk keypair ndata ml r) =
      [.decl ((keypair.drop 32).map UInt8.toNat), .decl [1], .decl (geCode r)] := by
  unfold declOf schnorrTrace
  simp only [List.filter_cons, List.filter_append, isDecl, decl_kp, nd_bipNonce, nd_chal, nd_gen, nd_inv]
  simp only [Bool.false_eq_true, ite_false, ite_true, List.filter_nil]
  simp only [List.nil_append, List.append_nil, List.cons_append]

theorem intCode_inj {a b : Int} (h : intCode a = intCode b) : a = b := by
  simp only [intCode, List.cons.injEq, and_true] at h
  have ha := Int.toNat_sub_toNat_neg a
  have hb := Int.toNat_sub_toNat_neg b
  omega

theorem feCode_inj {a b : Fe} (h : feCode a = feCode b) : a = b := by
  obtain ⟨⟨a0, a1, a2, a3, a4⟩, am, an⟩ := a
  obtain ⟨⟨b0, b1, b2, b3, b4⟩, bm, bn⟩ := b
  simp only [feCode, intCode, List.cons_append, List.nil_append, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hm : am = bm := intCode_inj (by simp only [intCode, h5, h6])
  have hn : an = bn := intCode_inj (by simp only [intCode, h7, h8])
  rw [UInt64.toNat_inj.mp h0, UInt64.toNat_inj.mp h1, UInt64.toNat_inj.mp h2, UInt64.toNat_inj.mp h3,
    UInt64.toNat_inj.mp h4, hm, hn]

theorem geCode_inj {a b : Ge} (h : geCode a = geCode b) : a = b := by
  obtain ⟨ax, ay, ai⟩ := a
  obtain ⟨bx, by_, bi⟩ := b
  simp only [geCode] at h
  have lx : (feCode ax).length = (feCode bx).length := by simp [feCode, intCode]
  have ly : (feCode ay).length = (feCode by_).length := by simp [feCode, intCode]
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨hx, h'⟩ := List.append_inj h lx
  obtain ⟨hy, hi⟩ := List.append_inj h' ly
  rw [feCode_inj hx, feCode_inj hy, intCode_inj hi]

theorem bipNonceTrace_shape (d1 d2 : Option (List UInt8)) (pkl ml : Nat)
    (h : d1.map (fun d => (d.take 32).length) = d2.map (fun d => (d.take 32).length)) :
    bipNonceTrace d1 pkl ml = bipNonceTrace d2 pkl ml := by
  cases d1 <;> cases d2 <;> simp_all [bipNonceTrace, auxTrace]

theorem schnorr_ni (chk : Bool) (ctx1 ctx2 : GenCtx) (msg1 msg2 kp1 kp2 : List UInt8) (nd1 nd2 : Option (List UInt8))
    (o1 o2 : Int × List UInt8) (t1 t2 : List Ev)
    (h1 : schnorrsig_sign_internal_L chk ctx1 msg1 kp1 nd1 = some (o1, t1))
    (h2 : schnorrsig_sign_internal_L chk ctx2 msg2 kp2 nd2 = some (o2, t2))
    (hm : msg1.length = msg2.length)
    (hnd : nd1.map (fun d => (d.take 32).length) = nd2.map (fun d => (d.take 32).length))
    (hdecl : declOf t1 = declOf t2) : t1 = t2 := by
  obtain ⟨r1, e1⟩ := schnorr_trace chk ctx1 msg1 kp1 nd1 o1 t1 h1
  obtain ⟨r2, e2⟩ := schnorr_trace chk ctx2 msg2 kp2 nd2 o2 t2 h2
  rw [e1, e2, decl_schnorr, decl_schnorr] at hdecl
  simp only [List.cons.injEq, Ev.decl.injEq, and_true, true_and] at hdecl
  obtain ⟨hk, hr⟩ := hdecl
  have hk' : kp1.drop 32 = kp2.drop 32 := List.map_injective_iff.mpr (fun a b h => UInt8.toNat_inj.mp h) hk
  have hr' := geCode_inj hr
  subst hr'
  rw [e1, e2]
  unfold schnorrTrace kpTrace pkOddOf
  rw [hk', hm, bipNonceTrace_shape nd1 nd2 32 msg2.length hnd]

end CTime
