import CTime.NoDecl
import Sign.Builtin

namespace CTime

open Field Group Scalar MagGen Top Sign

def ecdsa_sig_sign_L (chk : Bool) (ctx : GenCtx) (seckey message nonce : Sc) (hasRecid : Bool) :
    TM (Bool × Sc × Sc × Int) := do
  let r ← ecmult_gen_ge_L chk prec ctx nonce
  let rx ← lift (fe_normalize chk r.x)
  let ry ← lift (fe_normalize chk r.y)
  let b ← lift (fe_get_b32 chk rx)
  let so ← lift (set_b32 chk (Sign.bget b))
  emit (.br hasRecid)
  let odd ← lift (fe_is_odd chk ry)
  let n ← lift (mul chk so.1 seckey)
  let n2 ← lift (add chk n message)
  let sigs ← scalar_inverse_L chk nonce
  lift (do
    let sigs ← mul chk sigs n2.1
    let high ← is_high chk sigs
    let (sigs, _) ← cond_negate chk sigs high.toInt
    let recid : Int := ((so.2.toNat * 2 + odd.toNat) ^^^ high.toInt.toNat : Nat)
    let zr ← is_zero chk so.1
    let zs ← is_zero chk sigs
    pure (!zr && !zs, so.1, sigs, recid))
  >>= fun res => do
    emit (.br hasRecid)
    pure res

def sigSignTrace (hasRecid : Bool) : List Ev :=
  (genTrace ++ invTrace) ++ ([] ++ ([] ++ ([] ++ ([] ++ ([.br hasRecid] ++ ([] ++ ([] ++ ([] ++
    (invTrace ++ ([] ++ ([.br hasRecid] ++ [])))))))))))

theorem res_sig_sign (chk : Bool) (ctx : GenCtx) (seckey message nonce : Sc) (hasRecid : Bool) :
    res (ecdsa_sig_sign_L chk ctx seckey message nonce hasRecid) = ecdsa_sig_sign chk ctx seckey message nonce := by
  unfold ecdsa_sig_sign_L ecdsa_sig_sign
  simp only [res_bind, res_lift, res_emit, res_pure, res_ecmult_gen_ge, res_scalar_inverse, Option.bind_some]
  rcases ecmult_gen_ge chk prec ctx nonce with _ | r
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_normalize chk r.x with _ | rx
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_normalize chk r.y with _ | ry
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_get_b32 chk rx with _ | b
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases set_b32 chk (Sign.bget b) with _ | ⟨sigr, ov⟩
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_is_odd chk ry with _ | odd
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases mul chk sigr seckey with _ | n
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases add chk n message with _ | ⟨n2, c⟩
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases Scalar.inverse chk nonce with _ | si
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases mul chk si n2 with _ | s2
  · rfl
  simp only [opt_some_bind]
  rcases is_high chk s2 with _ | hi
  · rfl
  simp only [opt_some_bind]
  rcases cond_negate chk s2 hi.toInt with _ | ⟨s3, c3⟩
  · rfl
  simp only [opt_some_bind]
  rcases is_zero chk sigr with _ | zr
  · rfl
  simp only [opt_some_bind]
  rcases is_zero chk s3 with _ | zs <;> rfl

theorem tr_sig_sign (chk : Bool) (ctx : GenCtx) (seckey message nonce : Sc) (hasRecid : Bool) :
    Tr (ecdsa_sig_sign_L chk ctx seckey message nonce hasRecid) (sigSignTrace hasRecid) := by
  unfold ecdsa_sig_sign_L sigSignTrace
  refine tr_bind' _ _ _ _ _ (tr_ecmult_gen_ge _ _ _ _) (fun _ => ?_) rfl
  refine tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ =>
    tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ =>
      tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ =>
        tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => ?_) rfl) rfl) rfl) rfl)
      rfl) rfl) rfl) rfl
  exact tr_bind' _ _ _ _ _ (tr_scalar_inverse _ _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ =>
    tr_bind' _ _ _ _ _ (tr_emit _) (fun _ => tr_pure _) rfl) rfl) rfl

def sign_loop_L (chk : Bool) (ctx : GenCtx) (msg32 seckey : List UInt8) (noncedata : Option (List UInt8))
    (sec msg : Sc) (hasRecid : Bool) : Nat → UInt32 → Sc × Sc × Int → TM (Bool × Sc × Sc × Int)
  | 0, _, _ => lift none
  | fuel + 1, count, (r, s, recid) => do
    let rn ← nonce_function_rfc6979_L chk msg32 seckey none noncedata count
    emit (.br (rn.1 == 0))
    if rn.1 == 0 then pure (false, r, s, recid) else do
      let nv ← lift (set_b32_seckey chk (Sign.bget rn.2))
      emit (.decl [if nv.2 then 1 else 0])
      emit (.br nv.2)
      if nv.2 then do
        let o ← ecdsa_sig_sign_L chk ctx sec msg nv.1 hasRecid
        emit (.decl [if o.1 then 1 else 0])
        emit (.br o.1)
        if o.1 then pure (true, o.2.1, o.2.2.1, o.2.2.2)
        else sign_loop_L chk ctx msg32 seckey noncedata sec msg hasRecid fuel (count + 1) o.2
      else sign_loop_L chk ctx msg32 seckey noncedata sec msg hasRecid fuel (count + 1) (r, s, recid)

def attemptTrace (seckey : List UInt8) (noncedata : Option (List UInt8)) (hasRecid : Bool) (count : UInt32) :
    Option Bool → List Ev
  | none => nonceTrace seckey none noncedata count ++ ([.br false] ++ ([] ++ ([.decl [0]] ++ ([.br false] ++ []))))
  | some ok => nonceTrace seckey none noncedata count ++ ([.br false] ++ ([] ++ ([.decl [1]] ++ ([.br true] ++
      (sigSignTrace hasRecid ++ ([.decl [if ok then 1 else 0]] ++ ([.br ok] ++ [])))))))

def loopTraceOf (seckey : List UInt8) (noncedata : Option (List UInt8)) (hasRecid : Bool) :
    UInt32 → List (Option Bool) → List Ev
  | _, [] => []
  | count, o :: os => attemptTrace seckey noncedata hasRecid count o ++
      (if o = some true then [] else loopTraceOf seckey noncedata hasRecid (count + 1) os)

def declsOf : List (Option Bool) → List Ev
  | [] => []
  | none :: os => .decl [0] :: declsOf os
  | some ok :: os => .decl [1] :: .decl [if ok then 1 else 0] :: (if ok then [] else declsOf os)

theorem res_sign_loop (chk : Bool) (ctx : GenCtx) (msg32 seckey : List UInt8) (noncedata : Option (List UInt8))
    (sec msg : Sc) (hasRecid : Bool) : ∀ fuel count st,
    res (sign_loop_L chk ctx msg32 seckey noncedata sec msg hasRecid fuel count st) =
      sign_loop chk ctx none msg32 seckey noncedata sec msg fuel count st
  | 0, _, _ => rfl
  | fuel + 1, count, (r, s, recid) => by
    rw [sign_loop_L, sign_loop, ecdsa_nonce_none]
    simp only [res_bind, res_nonce, res_emit, Option.bind_some]
    rcases nonce_function_rfc6979 chk msg32 seckey none noncedata count with _ | ⟨ret, n32⟩
    · rfl
    simp only [Option.bind_some, opt_some_bind]
    by_cases h0 : (ret == 0) = true
    · simp [h0, res_pure]
    · simp only [h0, Bool.false_eq_true, ite_false, res_bind, res_lift, res_emit, Option.bind_some]
      rcases set_b32_seckey chk (Sign.bget n32) with _ | ⟨non, valid⟩
      · rfl
      simp only [Option.bind_some, opt_some_bind]
      cases valid
      · simp only [Bool.false_eq_true, ite_false]
        exact res_sign_loop chk ctx msg32 seckey noncedata sec msg hasRecid fuel (count + 1) (r, s, recid)
      · simp only [ite_true, res_bind, res_sig_sign, res_emit, Option.bind_some]
        rcases ecdsa_sig_sign chk ctx sec msg non with _ | ⟨ok, r', s', recid'⟩
        · rfl
        simp only [Option.bind_some, opt_some_bind]
        cases ok
        · simp only [Bool.false_eq_true, ite_false]
          exact res_sign_loop chk ctx msg32 seckey noncedata sec msg hasRecid fuel (count + 1) (r', s', recid')
        · simp [res_pure]

theorem nd_sigSign (hasRecid : Bool) : (sigSignTrace hasRecid).filter isDecl = [] := by
  simp [sigSignTrace, List.filter_append, nd_gen, nd_inv, isDecl]

theorem tr_sign_loop (chk : Bool) (ctx : GenCtx) (msg32 seckey : List UInt8) (noncedata : Option (List UInt8))
    (sec msg : Sc) (hasRecid : Bool) : ∀ fuel count st r t,
    sign_loop_L chk ctx msg32 seckey noncedata sec msg hasRecid fuel count st = some (r, t) →
      ∃ os, t = loopTraceOf seckey noncedata hasRecid count os ∧ declOf t = declsOf os
  | 0, _, _, _, _, h => by cases h
  | fuel + 1, count, (r0, s0, recid0), r, t, h => by
    rw [sign_loop_L] at h
    obtain ⟨rn, t1, t2, h1, h2, ht⟩ := bind_some_cases _ _ _ _ h
    obtain ⟨e1, q1⟩ := trq_nonce chk msg32 seckey none noncedata count rn t1 h1
    obtain ⟨u, t3, t4, h3, h4, ht2⟩ := bind_some_cases _ _ _ _ h2
    have e3 := tr_emit _ u t3 h3
    rw [q1] at h4 e3
    simp only [show ((1 : Int) == 0) = false from rfl, Bool.false_eq_true, ite_false] at h4
    obtain ⟨nv, t5, t6, h5, h6, ht3⟩ := bind_some_cases _ _ _ _ h4
    have e5 := tr_lift _ nv t5 h5
    obtain ⟨u2, t7, t8, h7, h8, ht4⟩ := bind_some_cases _ _ _ _ h6
    have e7 := tr_emit _ u2 t7 h7
    obtain ⟨u3, t9, t10, h9, h10, ht5⟩ := bind_some_cases _ _ _ _ h8
    have e9 := tr_emit _ u3 t9 h9
    obtain ⟨non, valid⟩ := nv
    simp only at e7 e9 h10
    cases valid
    · simp only [Bool.false_eq_true, ite_false] at h10
      obtain ⟨os, eo, ed⟩ := tr_sign_loop chk ctx msg32 seckey noncedata sec msg hasRecid fuel (count + 1)
        (r0, s0, recid0) r t10 h10
      refine ⟨none :: os, ?_, ?_⟩
      · rw [ht, ht2, ht3, ht4, ht5, e1, e3, e5, e7, e9, eo, loopTraceOf]
        simp [attemptTrace]
      · rw [ht, ht2, ht3, ht4, ht5, e1, e3, e5, e7, e9, declsOf, ← ed]
        simp only [declOf, List.filter_append, List.filter_cons, isDecl, nd_nonce, List.filter_nil]
        simp
    · simp only [ite_true] at h10
      obtain ⟨o, t11, t12, h11, h12, ht6⟩ := bind_some_cases _ _ _ _ h10
      have e11 := tr_sig_sign chk ctx sec msg non hasRecid o t11 h11
      obtain ⟨u4, t13, t14, h13, h14, ht7⟩ := bind_some_cases _ _ _ _ h12
      have e13 := tr_emit _ u4 t13 h13
      obtain ⟨u5, t15, t16, h15, h16, ht8⟩ := bind_some_cases _ _ _ _ h14
      have e15 := tr_emit _ u5 t15 h15
      obtain ⟨ok, r', s', recid'⟩ := o
      simp only at e13 e15 h16
      cases ok
      · simp only [Bool.false_eq_true, ite_false] at h16
        obtain ⟨os, eo, ed⟩ := tr_sign_loop chk ctx msg32 seckey noncedata sec msg hasRecid fuel (count + 1)
          (r', s', recid') r t16 h16
        refine ⟨some false :: os, ?_, ?_⟩
        · rw [ht, ht2, ht3, ht4, ht5, ht6, ht7, ht8, e1, e3, e5, e7, e9, e11, e13, e15, eo, loopTraceOf]
          simp [attemptTrace]
        · rw [ht, ht2, ht3, ht4, ht5, ht6, ht7, ht8, e1, e3, e5, e7, e9, e11, e13, e15, declsOf, ← ed]
          simp only [declOf, List.filter_append, List.filter_cons, isDecl, nd_nonce, nd_sigSign, List.filter_nil]
          simp
      · simp only [ite_true] at h16
        have e16 := (Prod.mk.inj (tm_inj h16)).2
        refine ⟨[some true], ?_, ?_⟩
        · rw [ht, ht2, ht3, ht4, ht5, ht6, ht7, ht8, e1, e3, e5, e7, e9, e11, e13, e15, ← e16, loopTraceOf]
          simp [attemptTrace]
        · rw [ht, ht2, ht3, ht4, ht5, ht6, ht7, ht8, e1, e3, e5, e7, e9, e11, e13, e15, ← e16, declsOf]
          simp only [declOf, List.filter_append, List.filter_cons, isDecl, nd_nonce, nd_sigSign, List.filter_nil]
          simp

def ecdsa_sign_inner_L (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msg32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (hasRecid : Bool) : TM (Bool × Sc × Sc × Int) := do
  let sv ← lift (set_b32_seckey chk (at32 seckey 0))
  let sec ← lift (scalar_cmov chk sv.1 MagGen.scalar_one (if sv.2 then 0 else 1))
  let m ← lift (set_b32 chk (at32 msg32 0))
  let o ← sign_loop_L chk ctx msg32 seckey noncedata sec m.1 hasRecid fuel 0
    (MagGen.scalar_zero, MagGen.scalar_zero, 0)
  lift (do
    let ret := o.1 && sv.2
    let r ← scalar_cmov chk o.2.1 MagGen.scalar_zero (if ret then 0 else 1)
    let s ← scalar_cmov chk o.2.2.1 MagGen.scalar_zero (if ret then 0 else 1)
    let recid ← int_cmov chk o.2.2.2 0 (if ret then 0 else 1)
    pure (ret, r, s, recid))

theorem res_inner (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msg32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (hasRecid : Bool) :
    res (ecdsa_sign_inner_L chk ctx fuel msg32 seckey noncedata hasRecid) =
      ecdsa_sign_inner chk ctx fuel msg32 seckey none noncedata := by
  unfold ecdsa_sign_inner_L ecdsa_sign_inner
  simp only [res_bind, res_lift, res_sign_loop]
  rcases set_b32_seckey chk (at32 seckey 0) with _ | ⟨sec, v⟩
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases scalar_cmov chk sec MagGen.scalar_one (if v = true then 0 else 1) with _ | sec'
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases set_b32 chk (at32 msg32 0) with _ | ⟨m, c⟩
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases sign_loop chk ctx none msg32 seckey noncedata sec' m fuel 0 (MagGen.scalar_zero, MagGen.scalar_zero, 0) with
    _ | ⟨ret, r, s, recid⟩
  · rfl
  rfl

theorem tr_inner (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msg32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (hasRecid : Bool) (r : Bool × Sc × Sc × Int) (t : List Ev)
    (h : ecdsa_sign_inner_L chk ctx fuel msg32 seckey noncedata hasRecid = some (r, t)) :
    ∃ os, t = loopTraceOf seckey noncedata hasRecid 0 os ∧ declOf t = declsOf os := by
  unfold ecdsa_sign_inner_L at h
  obtain ⟨sv, t1, t2, h1, h2, ht⟩ := bind_some_cases _ _ _ _ h
  obtain ⟨sec, t3, t4, h3, h4, ht2⟩ := bind_some_cases _ _ _ _ h2
  obtain ⟨m, t5, t6, h5, h6, ht3⟩ := bind_some_cases _ _ _ _ h4
  obtain ⟨o, t7, t8, h7, h8, ht4⟩ := bind_some_cases _ _ _ _ h6
  obtain ⟨os, e7, d7⟩ := tr_sign_loop chk ctx msg32 seckey noncedata sec m.1 hasRecid fuel 0 _ o t7 h7
  have e1 := tr_lift _ sv t1 h1
  have e3 := tr_lift _ sec t3 h3
  have e5 := tr_lift _ m t5 h5
  have e8 := tr_lift _ r t8 h8
  refine ⟨os, ?_, ?_⟩
  · rw [ht, ht2, ht3, ht4, e1, e3, e5, e8, e7]
    simp
  · rw [ht, ht2, ht3, ht4, e1, e3, e5, e8, List.nil_append, List.nil_append, List.nil_append, List.append_nil, d7]

def ecdsa_sign_L (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) : TM (Int × List UInt8) := do
  emit (.br (ctx.built == 0))
  if ctx.built == 0 then lift none else do
    let o ← ecdsa_sign_inner_L chk ctx fuel msghash32 seckey noncedata false
    pure (if o.1 then 1 else 0, signature_save o.2.1 o.2.2.1)

theorem res_ecdsa_sign (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) :
    res (ecdsa_sign_L chk ctx fuel msghash32 seckey noncedata) = ecdsa_sign chk ctx fuel msghash32 seckey none noncedata := by
  unfold ecdsa_sign_L ecdsa_sign
  rw [res_bind, res_emit, Option.bind_some]
  by_cases hb : (ctx.built == 0) = true
  · simp [hb, res_lift]
  · simp only [hb, Bool.false_eq_true, ite_false, res_bind, res_inner]
    rcases ecdsa_sign_inner chk ctx fuel msghash32 seckey none noncedata with _ | ⟨ret, r, s, recid⟩
    · rfl
    rfl

def ecdsa_sign_recoverable_L (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) : TM (Int × List UInt8) := do
  emit (.br (ctx.built == 0))
  if ctx.built == 0 then lift none else do
    let o ← ecdsa_sign_inner_L chk ctx fuel msghash32 seckey noncedata true
    pure (if o.1 then 1 else 0, recoverable_signature_save o.2.1 o.2.2.1 o.2.2.2)

theorem res_ecdsa_sign_recoverable (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) :
    res (ecdsa_sign_recoverable_L chk ctx fuel msghash32 seckey noncedata) =
      ecdsa_sign_recoverable chk ctx fuel msghash32 seckey none noncedata := by
  unfold ecdsa_sign_recoverable_L ecdsa_sign_recoverable
  rw [res_bind, res_emit, Option.bind_some]
  by_cases hb : (ctx.built == 0) = true
  · simp [hb, res_lift]
  · simp only [hb, Bool.false_eq_true, ite_false, res_bind, res_inner]
    rcases ecdsa_sign_inner chk ctx fuel msghash32 seckey none noncedata with _ | ⟨ret, r, s, recid⟩
    · rfl
    rfl

theorem tr_wrap {α : Type} (b : Bool) (x : TM α) (o : α) (t : List Ev)
    (h : ((do emit (.br b); if b then lift none else x : TM α)) = some (o, t)) :
    ∃ t', x = some (o, t') ∧ t = .br false :: t' := by
  obtain ⟨u, t1, t2, h1, h2, ht⟩ := bind_some_cases _ _ _ _ h
  have e1 := tr_emit _ u t1 h1
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h2
    exact ⟨t2, h2, by rw [ht, e1]; rfl⟩
  · simp only [ite_true] at h2
    cases h2

theorem ecdsa_sign_trace (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (out : Int × List UInt8) (t : List Ev)
    (h : ecdsa_sign_L chk ctx fuel msghash32 seckey noncedata = some (out, t)) :
    ∃ os, t = .br false :: loopTraceOf seckey noncedata false 0 os ∧ declOf t = declsOf os := by
  unfold ecdsa_sign_L at h
  obtain ⟨t', h', ht⟩ := tr_wrap (ctx.built == 0) (do
    let o ← ecdsa_sign_inner_L chk ctx fuel msghash32 seckey noncedata false
    pure (if o.1 then 1 else 0, signature_save o.2.1 o.2.2.1)) out t h
  obtain ⟨o, t1, t2, h1, h2, ht1⟩ := bind_some_cases _ _ _ _ h'
  obtain ⟨os, e1, d1⟩ := tr_inner chk ctx fuel msghash32 seckey noncedata false o t1 h1
  have e2 := tr_pure _ out t2 h2
  refine ⟨os, by rw [ht, ht1, e1, e2, List.append_nil], ?_⟩
  rw [ht, ht1, e2, List.append_nil, ← d1]
  rfl

theorem ecdsa_sign_recoverable_trace (chk : Bool) (ctx : GenCtx) (fuel : Nat) (msghash32 seckey : List UInt8)
    (noncedata : Option (List UInt8)) (out : Int × List UInt8) (t : List Ev)
    (h : ecdsa_sign_recoverable_L chk ctx fuel msghash32 seckey noncedata = some (out, t)) :
    ∃ os, t = .br false :: loopTraceOf seckey noncedata true 0 os ∧ declOf t = declsOf os := by
  unfold ecdsa_sign_recoverable_L at h
  obtain ⟨t', h', ht⟩ := tr_wrap (ctx.built == 0) (do
    let o ← ecdsa_sign_inner_L chk ctx fuel msghash32 seckey noncedata true
    pure (if o.1 then 1 else 0, recoverable_signature_save o.2.1 o.2.2.1 o.2.2.2)) out t h
  obtain ⟨o, t1, t2, h1, h2, ht1⟩ := bind_some_cases _ _ _ _ h'
  obtain ⟨os, e1, d1⟩ := tr_inner chk ctx fuel msghash32 seckey noncedata true o t1 h1
  have e2 := tr_pure _ out t2 h2
  refine ⟨os, by rw [ht, ht1, e1, e2, List.append_nil], ?_⟩
  rw [ht, ht1, e2, List.append_nil, ← d1]
  rfl

theorem loopTraceOf_decls (k1 k2 : List UInt8) (d1 d2 : Option (List UInt8)) (hasRecid : Bool)
    (hk : keyLen k1 none d1 = keyLen k2 none d2) (hd : d1.isSome = d2.isSome) :
    ∀ os1 os2 count, declsOf os1 = declsOf os2 →
      loopTraceOf k1 d1 hasRecid count os1 = loopTraceOf k2 d2 hasRecid count os2
  | [], [], _, _ => rfl
  | [], none :: _, _, h => by cases h
  | [], some _ :: _, _, h => by cases h
  | none :: _, [], _, h => by cases h
  | some _ :: _, [], _, h => by cases h
  | none :: os1, none :: os2, count, h => by
    simp only [declsOf, List.cons.injEq, true_and] at h
    simp only [loopTraceOf, attemptTrace, nonceTrace, hk, hd, reduceCtorEq, ite_false]
    rw [loopTraceOf_decls k1 k2 d1 d2 hasRecid hk hd os1 os2 (count + 1) h]
  | none :: _, some _ :: _, _, h => by
    simp only [declsOf, List.cons.injEq, Ev.decl.injEq] at h
    exact absurd h.1 (by decide)
  | some _ :: _, none :: _, _, h => by
    simp only [declsOf, List.cons.injEq, Ev.decl.injEq] at h
    exact absurd h.1 (by decide)
  | some a :: os1, some b :: os2, count, h => by
    simp only [declsOf, List.cons.injEq, Ev.decl.injEq, true_and] at h
    obtain ⟨hab, hrest⟩ := h
    have hab' : a = b := by cases a <;> cases b <;> simp_all
    subst hab'
    cases a
    · simp only [Bool.false_eq_true, ite_false] at hrest
      simp only [loopTraceOf, attemptTrace, nonceTrace, hk, hd, Option.some.injEq, Bool.false_eq_true, ite_false]
      rw [loopTraceOf_decls k1 k2 d1 d2 hasRecid hk hd os1 os2 (count + 1) hrest]
    · simp only [loopTraceOf, attemptTrace, nonceTrace, hk, hd, ite_true]

theorem ecdsa_sign_ni (chk : Bool) (ctx1 ctx2 : GenCtx) (fuel1 fuel2 : Nat) (m1 m2 k1 k2 : List UInt8)
    (d1 d2 : Option (List UInt8)) (o1 o2 : Int × List UInt8) (t1 t2 : List Ev)
    (h1 : ecdsa_sign_L chk ctx1 fuel1 m1 k1 d1 = some (o1, t1))
    (h2 : ecdsa_sign_L chk ctx2 fuel2 m2 k2 d2 = some (o2, t2))
    (hk : keyLen k1 none d1 = keyLen k2 none d2) (hd : d1.isSome = d2.isSome) (hdecl : declOf t1 = declOf t2) :
    t1 = t2 := by
  obtain ⟨os1, e1, f1⟩ := ecdsa_sign_trace chk ctx1 fuel1 m1 k1 d1 o1 t1 h1
  obtain ⟨os2, e2, f2⟩ := ecdsa_sign_trace chk ctx2 fuel2 m2 k2 d2 o2 t2 h2
  rw [e1, e2, loopTraceOf_decls k1 k2 d1 d2 false hk hd os1 os2 0 (by rw [← f1, ← f2, hdecl])]

end CTime
