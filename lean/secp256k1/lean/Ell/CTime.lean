import CTime.Schnorr
import Ell.Create2

namespace CTime

open Field Group Scalar MagGen Top Sign Libsecp Ell

def stCode (s : Sha256.St) : List Nat :=
  [s.a.toNat, s.b.toNat, s.c.toNat, s.d.toNat, s.e.toNat, s.f.toNat, s.g.toNat, s.h.toNat]

def shaCode (h : Sha) : List Nat := stCode h.s ++ h.buf.map UInt8.toNat ++ [h.bytes.toNat]

def helper_L (chk : Bool) (ctx : GenCtx) (seckey : List UInt8) : TM (Bool × Sc × Ge) := do
  let sv ← lift (set_b32_seckey chk (at32 seckey 0))
  let sk ← lift (scalar_cmov chk sv.1 MagGen.scalar_one (if sv.2 then 0 else 1))
  let p ← ecmult_gen_ge_L chk prec ctx sk
  pure (sv.2, sk, p)

def write_aux_L (chk : Bool) (hash : Sha) : Option (List UInt8) → TM Sha
  | some a => sha256_write_L chk sha256_transform hash (a.take 32)
  | none => pure hash

def tail_L (chk : Bool) (fuel : Nat) (ret : Bool) (p : Ge) (hash : Sha) : TM (Int × List UInt8) := do
  emit (.leak (geCode p ++ shaCode hash))
  let ut ← lift (elligatorswift_var chk fuel p hash)
  lift (do
    let tb ← fe_get_b32 chk ut.2
    pure (if ret then 1 else 0, memczero (ut.1 ++ tb) !ret))

def body_L (chk : Bool) (fuel : Nat) (seckey32 : List UInt8) (auxrnd32 : Option (List UInt8)) (hp : Bool × Sc × Ge) :
    TM (Int × List UInt8) := do
  emit (.decl (geCode hp.2.2))
  emit (.leak (feCode hp.2.2.x))
  let px ← lift (fe_normalize_var chk hp.2.2.x)
  emit (.leak (feCode hp.2.2.y))
  let py ← lift (fe_normalize_var chk hp.2.2.y)
  let hash ← lift (sha256_initialize_midstate chk freshSha 64 create_midstate)
  let hash ← sha256_write_L chk sha256_transform hash (seckey32.take 32)
  let hash ← sha256_write_L chk sha256_transform hash zeros32
  emit (.decl (stCode hash.s))
  let hash ← write_aux_L chk hash auxrnd32
  tail_L chk fuel hp.1 { hp.2.2 with x := px, y := py } hash

def ellswift_create_L (chk : Bool) (ctx : GenCtx) (fuel : Nat) (seckey32 : List UInt8)
    (auxrnd32 : Option (List UInt8)) : TM (Int × List UInt8) := do
  emit (.br (ctx.built == 0))
  if ctx.built == 0 then lift none
  else do
    let hp ← helper_L chk ctx seckey32
    body_L chk fuel seckey32 auxrnd32 hp

theorem res_helper (chk : Bool) (ctx : GenCtx) (seckey : List UInt8) :
    res (helper_L chk ctx seckey) = pubkey_create_helper chk ctx seckey := by
  unfold helper_L pubkey_create_helper
  rw [res_bind, res_lift]
  rcases set_b32_seckey chk (at32 seckey 0) with _ | ⟨sk, ret⟩
  · rfl
  rw [Option.bind_some, opt_some_bind]
  dsimp only
  rw [res_bind, res_lift]
  rcases scalar_cmov chk sk MagGen.scalar_one (if ret then 0 else 1) with _ | sk2
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_ecmult_gen_ge]
  rcases ecmult_gen_ge chk prec ctx sk2 with _ | p <;> rfl

theorem res_write_aux (chk : Bool) (hash : Sha) (aux : Option (List UInt8)) :
    res (write_aux_L chk hash aux) = write_aux chk hash aux := by
  cases aux with
  | none => rfl
  | some a => exact res_write chk _ hash _

theorem res_create (chk : Bool) (ctx : GenCtx) (fuel : Nat) (seckey32 : List UInt8)
    (auxrnd32 : Option (List UInt8)) :
    res (ellswift_create_L chk ctx fuel seckey32 auxrnd32) = ellswift_create chk ctx fuel seckey32 auxrnd32 := by
  unfold ellswift_create_L ellswift_create
  rw [res_bind, res_emit, Option.bind_some]
  by_cases hb : ctx.built == 0
  · rw [ite_eq_left hb, ite_eq_left hb, res_lift]; rfl
  rw [ite_eq_right hb, ite_eq_right hb, res_bind, res_helper]
  rcases pubkey_create_helper chk ctx seckey32 with _ | ⟨ret, sk, p⟩
  · rfl
  rw [Option.bind_some, opt_some_bind]
  unfold body_L tail_L
  simp only [res_bind, res_emit, res_lift, Option.bind_some, res_write, res_write_aux]
  rcases fe_normalize_var chk p.x with _ | px
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_normalize_var chk p.y with _ | py
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases sha256_initialize_midstate chk freshSha 64 create_midstate with _ | h1
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases sha256_write chk sha256_transform h1 (seckey32.take 32) with _ | h2
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases sha256_write chk sha256_transform h2 zeros32 with _ | h3
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases write_aux chk h3 auxrnd32 with _ | h4
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases elligatorswift_var chk fuel { p with x := px, y := py } h4 with _ | ⟨u32, t⟩
  · rfl
  rfl

theorem stCode_inj {a b : Sha256.St} (h : stCode a = stCode b) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := b
  simp only [stCode, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  rw [UInt32.toNat_inj.mp h1, UInt32.toNat_inj.mp h2, UInt32.toNat_inj.mp h3, UInt32.toNat_inj.mp h4,
    UInt32.toNat_inj.mp h5, UInt32.toNat_inj.mp h6, UInt32.toNat_inj.mp h7, UInt32.toNat_inj.mp h8]

theorem wr_low (chk : Bool) (h : Sha) (hb : h.bytes = 64 ∨ h.bytes = 128) (hl : h.buf.length = 64) (d : List UInt8)
    (hd : d.length = 32) : sha256_write chk sha256_transform h d = some ⟨h.s, d ++ h.buf.drop 32, h.bytes + 32⟩ := by
  have hlen : UInt64.ofNat d.length = 32 := by rw [hd]; rfl
  have hbs : h.bytes &&& 0x3F = 0 := by rcases hb with hb | hb <;> rw [hb] <;> rfl
  have hge : h.bytes + 32 ≥ 32 := by rcases hb with hb | hb <;> rw [hb] <;> decide
  unfold sha256_write
  simp only [hlen, hbs, hge, vcheck, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    ne_eq, not_true_eq_false, false_and, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  simp only [show ¬ ((32 : UInt64) ≥ 64) by decide, ite_false, show (32 : UInt64) ≠ 0 by decide,
    Option.bind_some, memcpy, hl, hd]
  simp only [show (0 : UInt64).toNat = 0 from rfl, show (32 : UInt64).toNat = 32 from rfl, Nat.zero_add,
    show 32 ≤ 64 from by decide, le_refl, and_self, ite_true, List.take_zero, List.nil_append,
    List.take_of_length_le (le_of_eq hd), Option.bind_some]
  rfl

theorem wr_mid (chk : Bool) (h : Sha) (hb : h.bytes = 96) (hl : h.buf.length = 64) (d : List UInt8)
    (hd : d.length = 32) : ∃ s', sha256_write chk sha256_transform h d = some ⟨s', h.buf.take 32 ++ d, 128⟩ := by
  have hlen : UInt64.ofNat d.length = 32 := by rw [hd]; rfl
  have hbs : h.bytes &&& 0x3F = 32 := by rw [hb]; rfl
  have hge : h.bytes + 32 ≥ 32 := by rw [hb]; decide
  refine ⟨transform_impl h.s (h.buf.take 32 ++ d), ?_⟩
  have hdrop : h.buf.drop (32 + 32) = [] := List.drop_eq_nil_of_le (by rw [hl])
  have hdd : d.drop 32 = [] := List.drop_eq_nil_of_le (by rw [hd])
  unfold sha256_write
  simp [vcheck, memcpy, hl, hd, sha256_transform, transform_loop, hdrop, hdd, hb]
  rw [List.take_of_length_le (le_of_eq hd)]

theorem midstate_eq (chk : Bool) (st : Sha256.St) (h : Sha) (e : sha256_initialize_midstate chk freshSha 64 st = some h) :
    h = { freshSha with s := st, bytes := 64 } := by
  unfold sha256_initialize_midstate at e
  obtain ⟨u, -, e2⟩ := Option.bind_eq_some_iff.mp e
  cases e2
  rfl

theorem tr_helper (chk : Bool) (ctx : GenCtx) (seckey : List UInt8) : Tr (helper_L chk ctx seckey) (genTrace ++ invTrace) := by
  unfold helper_L
  exact tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _)
    (fun _ => tr_bind' _ _ _ _ _ (tr_ecmult_gen_ge _ _ _ _) (fun _ => tr_pure _) (List.append_nil _)) rfl) rfl

def createTrace (p : Ge) (px py : Fe) (s : Sha256.St) (a : List UInt8) : List Ev :=
  [.br false] ++ genTrace ++ invTrace ++ [.decl (geCode p), .leak (feCode p.x), .leak (feCode p.y)] ++
    writeTrace 64 32 ++ writeTrace 96 32 ++ [.decl (stCode s)] ++ writeTrace 128 32 ++
    [.leak (geCode { p with x := px, y := py } ++ shaCode ⟨s, a ++ zeros32, 160⟩)]

theorem write_val (chk : Bool) (h : Sha) (d : List UInt8) (h' : Sha) (t : List Ev)
    (e : sha256_write_L chk sha256_transform h d = some (h', t)) :
    sha256_write chk sha256_transform h d = some h' ∧ t = writeTrace h.bytes d.length := by
  refine ⟨by rw [← res_write]; exact res_of_some e, ((trq_write chk sha256_transform h d) h' t e).1⟩

theorem create_trace (chk : Bool) (ctx : GenCtx) (fuel : Nat) (k a : List UInt8) (hk : k.length = 32)
    (ha : a.length = 32) (o : Int × List UInt8) (t : List Ev) (h : ellswift_create_L chk ctx fuel k (some a) = some (o, t)) :
    ∃ p px py s, fe_normalize_var chk p.x = some px ∧ fe_normalize_var chk p.y = some py ∧
      t = createTrace p px py s a := by
  unfold ellswift_create_L at h
  obtain ⟨u0, t0, t1, e0, h, ht⟩ := bind_some_cases _ _ _ _ h
  have ht0 := tr_emit _ u0 t0 e0
  by_cases hb : ctx.built == 0
  · rw [ite_eq_left hb] at h; cases h
  rw [ite_eq_right hb] at h
  obtain ⟨⟨ret, sk, p⟩, t2, t3, e2, h, ht1⟩ := bind_some_cases _ _ _ _ h
  have ht2 := tr_helper chk ctx k _ t2 e2
  unfold body_L at h
  obtain ⟨u4, t4, t5, e4, h, ht3⟩ := bind_some_cases _ _ _ _ h
  have ht4 := tr_emit _ u4 t4 e4
  obtain ⟨u6, t6, t7, e6, h, ht5⟩ := bind_some_cases _ _ _ _ h
  have ht6 := tr_emit _ u6 t6 e6
  obtain ⟨px, t8, t9, e8, h, ht7⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨epx, ht8⟩ := lift_some e8
  obtain ⟨u10, t10, t11, e10, h, ht9⟩ := bind_some_cases _ _ _ _ h
  have ht10 := tr_emit _ u10 t10 e10
  obtain ⟨py, t12, t13, e12, h, ht11⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨epy, ht12⟩ := lift_some e12
  obtain ⟨h1, t14, t15, e14, h, ht13⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨eh1, ht14⟩ := lift_some e14
  have hh1 := midstate_eq chk _ _ eh1
  obtain ⟨h2, t16, t17, e16, h, ht15⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨eh2, ht16⟩ := write_val chk _ _ _ _ e16
  obtain ⟨h3, t18, t19, e18, h, ht17⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨eh3, ht18⟩ := write_val chk _ _ _ _ e18
  obtain ⟨u20, t20, t21, e20, h, ht19⟩ := bind_some_cases _ _ _ _ h
  have ht20 := tr_emit _ u20 t20 e20
  obtain ⟨h4, t22, t23, e22, h, ht21⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨eh4, ht22⟩ := write_val chk _ _ _ _ e22
  unfold tail_L at h
  obtain ⟨u24, t24, t25, e24, h, ht23⟩ := bind_some_cases _ _ _ _ h
  have ht24 := tr_emit _ u24 t24 e24
  obtain ⟨ut, t26, t27, e26, h, ht25⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨-, ht26⟩ := lift_some e26
  obtain ⟨-, ht27⟩ := lift_some h
  have hk' : k.take 32 = k := List.take_of_length_le (le_of_eq hk)
  have ha' : a.take 32 = a := List.take_of_length_le (le_of_eq ha)
  have hb1 : h1.bytes = 64 := by rw [hh1]
  have hl1 : h1.buf.length = 64 := by rw [hh1]; rfl
  rw [hk', wr_low chk h1 (Or.inl hb1) hl1 k hk] at eh2
  have e2 := (Option.some.inj eh2).symm
  have hb2 : h2.bytes = 96 := by rw [e2, hb1]; rfl
  have hl2 : h2.buf.length = 64 := by rw [e2]; simp [hl1, hk]
  obtain ⟨s3, e3⟩ := wr_mid chk h2 hb2 hl2 zeros32 (by simp [zeros32])
  rw [e3] at eh3
  have e3' := (Option.some.inj eh3).symm
  have hb3 : h3.bytes = 128 := by rw [e3']
  have hl3 : h3.buf.length = 64 := by rw [e3']; simp [hl2, zeros32]
  have hd3 : h3.buf.drop 32 = zeros32 := by rw [e3']; simp [hl2]
  have hs3 : h3.s = s3 := by rw [e3']
  rw [ha', wr_low chk h3 (Or.inr hb3) hl3 a ha] at eh4
  have e4 := (Option.some.inj eh4).symm
  have hsh : h4 = ⟨s3, a ++ zeros32, 160⟩ := by rw [e4, hd3, hb3, hs3]; rfl
  refine ⟨p, px, py, s3, epx, epy, ?_⟩
  have hbf : (ctx.built == 0) = false := by simpa using hb
  rw [ht, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, ht16, ht17, ht18,
    ht19, ht20, ht21, ht22, ht23, ht24, ht25, ht26, ht27, hb1, hb2, hb3, hsh, hs3, hbf, hk', hk, ha', ha]
  unfold createTrace
  simp only [List.append_assoc, List.nil_append, List.append_nil, List.cons_append]
  rfl

theorem decl_create (p : Ge) (px py : Fe) (s : Sha256.St) (a : List UInt8) :
    declOf (createTrace p px py s a) = [.decl (geCode p), .decl (stCode s)] := by
  unfold declOf createTrace
  simp only [List.filter_append, List.filter_cons, isDecl, nd_gen, nd_inv, nd_write, Bool.false_eq_true, ite_false,
    ite_true, List.filter_nil, List.nil_append, List.append_nil, List.cons_append]

theorem ellswift_create_ni (chk : Bool) (ctx1 ctx2 : GenCtx) (fuel : Nat) (k1 k2 a : List UInt8)
    (hk1 : k1.length = 32) (hk2 : k2.length = 32) (ha : a.length = 32) (o1 o2 : Int × List UInt8)
    (t1 t2 : List Ev) (h1 : ellswift_create_L chk ctx1 fuel k1 (some a) = some (o1, t1))
    (h2 : ellswift_create_L chk ctx2 fuel k2 (some a) = some (o2, t2)) (hdecl : declOf t1 = declOf t2) :
    t1 = t2 := by
  obtain ⟨p1, px1, py1, s1, ex1, ey1, rfl⟩ := create_trace chk ctx1 fuel k1 a hk1 ha o1 t1 h1
  obtain ⟨p2, px2, py2, s2, ex2, ey2, rfl⟩ := create_trace chk ctx2 fuel k2 a hk2 ha o2 t2 h2
  rw [decl_create, decl_create] at hdecl
  simp only [List.cons.injEq, Ev.decl.injEq, and_true] at hdecl
  obtain ⟨hp, hs⟩ := hdecl
  have ep := geCode_inj hp
  have es := stCode_inj hs
  subst ep es
  rw [ex1, Option.some.injEq] at ex2
  rw [ey1, Option.some.injEq] at ey2
  subst ex2 ey2
  rfl

end CTime
