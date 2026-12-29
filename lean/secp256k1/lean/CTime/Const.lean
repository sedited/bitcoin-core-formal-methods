import CTime.Modinv
import MagConst.Impl

namespace CTime

open Field Modinv Group Scalar Ecmult MagConst

def intCode (x : Int) : List Nat := [x.toNat, (-x).toNat]

def feCode (a : Fe) : List Nat :=
  [a.n.n0.toNat, a.n.n1.toNat, a.n.n2.toNat, a.n.n3.toNat, a.n.n4.toNat] ++ intCode a.magnitude ++ intCode a.normalized

def geCode (r : Ge) : List Nat := feCode r.x ++ feCode r.y ++ intCode r.infinity

def get_bits_var_L (chk : Bool) (a : Sc) (offset count : UInt32) : TM UInt32 := do
  lift (scalar_verify chk a)
  lift (vcheck chk (count > 0 && count ≤ 32))
  lift (vcheck chk (offset ≤ 256 - count))
  emit (.br ((offset + count - 1) >>> 6 == offset >>> 6))
  if (offset + count - 1) >>> 6 == offset >>> 6 then do
    emit (.idx (offset >>> 6).toNat)
    lift (do
      let x ← getd a (offset >>> 6)
      let m ← lowmask count
      pure ((x >>> (offset &&& 0x3F).toUInt64) &&& m).toUInt32)
  else do
    emit (.idx (offset >>> 6).toNat)
    emit (.idx ((offset >>> 6) + 1).toNat)
    lift (do
      vcheck chk ((offset >>> 6) + 1 < 4)
      vcheck chk ((offset &&& 0x3F) > 0)
      let x ← getd a (offset >>> 6)
      let y ← getd a ((offset >>> 6) + 1)
      let sh := 64 - (offset &&& 0x3F)
      if sh ≥ 64 then none
      let m ← lowmask count
      pure (((x >>> (offset &&& 0x3F).toUInt64) ||| (y <<< sh.toUInt64)) &&& m).toUInt32)

def bitsTrace (offset count : UInt32) : List Ev :=
  if (offset + count - 1) >>> 6 == offset >>> 6 then [.br true, .idx (offset >>> 6).toNat]
  else [.br false, .idx (offset >>> 6).toNat, .idx ((offset >>> 6) + 1).toNat]

theorem res_get_bits_var (chk : Bool) (a : Sc) (offset count : UInt32) :
    res (get_bits_var_L chk a offset count) = get_bits_var chk a offset count := by
  unfold get_bits_var_L get_bits_var
  rw [res_bind, res_lift]
  rcases scalar_verify chk a with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases vcheck chk (count > 0 && count ≤ 32) with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases vcheck chk (offset ≤ 256 - count) with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some]
  by_cases h : ((offset + count - 1) >>> 6 == offset >>> 6) = true
  · rw [ite_eq_left h, ite_eq_left h, res_bind, res_emit, Option.bind_some, res_lift]
  · rw [ite_eq_right h, ite_eq_right h, res_bind, res_emit, Option.bind_some, res_bind, res_emit, Option.bind_some,
      res_lift]

theorem tr_get_bits_var (chk : Bool) (a : Sc) (offset count : UInt32) :
    Tr (get_bits_var_L chk a offset count) (bitsTrace offset count) := by
  unfold get_bits_var_L bitsTrace
  by_cases h : ((offset + count - 1) >>> 6 == offset >>> 6) = true
  · rw [ite_eq_left h, ite_eq_left h, show [Ev.br true, Ev.idx (offset >>> 6).toNat] =
      [] ++ ([] ++ ([] ++ ([Ev.br ((offset + count - 1) >>> 6 == offset >>> 6)] ++
        ([Ev.idx (offset >>> 6).toNat] ++ [])))) by simp [h]]
    exact tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _)
      (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_lift _)))))
  · rw [ite_eq_right h, ite_eq_right h, show [Ev.br false, Ev.idx (offset >>> 6).toNat,
      Ev.idx ((offset >>> 6) + 1).toNat] = [] ++ ([] ++ ([] ++ ([Ev.br ((offset + count - 1) >>> 6 == offset >>> 6)] ++
        ([Ev.idx (offset >>> 6).toNat] ++ ([Ev.idx ((offset >>> 6) + 1).toNat] ++ []))))) by simp [h]]
    exact tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _)
      (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ =>
        tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_lift _))))))

def ccmov_loop_L (chk : Bool) (pre : List Ge) (index : UInt32) : Nat → Nat → Ge → TM Ge
  | 0, _, r => pure r
  | fuel + 1, m, r => do
    emit (.br (decide (m < CTABLE)))
    if m < CTABLE then do
      emit (.idx m)
      let p ← lift (lget pre m)
      let flag : Int := if UInt32.ofNat m == index then 1 else 0
      let x ← lift (fe_cmov chk r.x p.x flag)
      let y ← lift (fe_cmov chk r.y p.y flag)
      ccmov_loop_L chk pre index fuel (m + 1) { r with x := x, y := y }
    else pure r

def ccmovTrace : Nat → Nat → List Ev
  | 0, _ => []
  | fuel + 1, m => if m < CTABLE then .br true :: .idx m :: ccmovTrace fuel (m + 1) else [.br false]

theorem res_ccmov (chk : Bool) (pre : List Ge) (index : UInt32) : ∀ fuel m r,
    res (ccmov_loop_L chk pre index fuel m r) = MagConst.cmov_loop chk pre index fuel m r
  | 0, _, _ => rfl
  | fuel + 1, m, r => by
    rw [ccmov_loop_L, MagConst.cmov_loop, res_bind, res_emit, Option.bind_some]
    by_cases h : m < CTABLE
    · rw [ite_eq_left h, ite_eq_left h, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
      rcases lget pre m with _ | p
      · rfl
      rw [Option.bind_some, opt_some_bind]
      dsimp only
      rw [res_bind, res_lift]
      rcases fe_cmov chk r.x p.x (if UInt32.ofNat m == index then 1 else 0) with _ | x
      · rfl
      rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
      rcases fe_cmov chk r.y p.y (if UInt32.ofNat m == index then 1 else 0) with _ | y
      · rfl
      rw [Option.bind_some, opt_some_bind]
      exact res_ccmov chk pre index fuel (m + 1) _
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem tr_ccmov (chk : Bool) (pre : List Ge) (index : UInt32) : ∀ fuel m r,
    Tr (ccmov_loop_L chk pre index fuel m r) (ccmovTrace fuel m)
  | 0, _, _ => tr_pure _
  | fuel + 1, m, r => by
    rw [ccmov_loop_L, ccmovTrace]
    by_cases h : m < CTABLE
    · rw [ite_eq_left h, ite_eq_left h, show Ev.br true :: Ev.idx m :: ccmovTrace fuel (m + 1) =
        [Ev.br (decide (m < CTABLE))] ++ ([Ev.idx m] ++ ([] ++ ([] ++ ([] ++ ccmovTrace fuel (m + 1))))) by simp [h]]
      exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ =>
        tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ =>
          tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_ccmov chk pre index fuel (m + 1) _)))))
    · rw [ite_eq_right h, ite_eq_right h, show [Ev.br false] = [Ev.br (decide (m < CTABLE))] ++ [] by simp [h]]
      exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)

def table_get_L (chk : Bool) (pre : List Ge) (n : UInt32) : TM Ge := do
  let negative : UInt32 := (n >>> 4) ^^^ 1
  let index : UInt32 := ((0 - negative) ^^^ n) &&& 15
  lift (vcheck chk (n < 32))
  lift (vcheck chk (index < 16))
  emit (.idx 0)
  let p0 ← lift (lget pre 0)
  let r ← lift (ge_set_xy chk p0.x p0.y)
  let r ← ccmov_loop_L chk pre index (CTABLE - 1) 1 r
  lift (do
    let neg_y ← fe_negate_unchecked chk r.y 1
    let y ← fe_cmov chk r.y neg_y negative.toNat
    pure { r with y := y })

def tableTrace : List Ev := .idx 0 :: ccmovTrace (CTABLE - 1) 1

theorem res_table_get (chk : Bool) (pre : List Ge) (n : UInt32) :
    res (table_get_L chk pre n) = table_get_ge_const chk pre n := by
  unfold table_get_L table_get_ge_const
  dsimp only
  rw [res_bind, res_lift]
  rcases vcheck chk (n < 32) with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases vcheck chk (decide ((((0 : UInt32) - ((n >>> 4) ^^^ 1)) ^^^ n) &&& 15 < 16)) with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
  rcases lget pre 0 with _ | p0
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases ge_set_xy chk p0.x p0.y with _ | r
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_ccmov]
  rcases MagConst.cmov_loop chk pre _ (CTABLE - 1) 1 r with _ | r'
  · rfl
  rw [Option.bind_some, opt_some_bind, res_lift]

theorem tr_table_get (chk : Bool) (pre : List Ge) (n : UInt32) : Tr (table_get_L chk pre n) tableTrace := by
  unfold table_get_L tableTrace
  rw [show Ev.idx 0 :: ccmovTrace (CTABLE - 1) 1 =
    [] ++ ([] ++ ([Ev.idx 0] ++ ([] ++ ([] ++ (ccmovTrace (CTABLE - 1) 1 ++ []))))) by simp]
  exact tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ =>
    tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ =>
      tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_ccmov _ _ _ _ _ _) (fun _ => tr_lift _))))))

def dbl_n_L (chk : Bool) : Nat → Gej → TM Gej
  | 0, r => do
    emit (.br false)
    pure r
  | k + 1, r => do
    emit (.br true)
    let r ← lift (gej_double chk r)
    dbl_n_L chk k r

def dblTrace : Nat → List Ev
  | 0 => [.br false]
  | k + 1 => .br true :: dblTrace k

theorem res_dbl_n (chk : Bool) : ∀ k r, res (dbl_n_L chk k r) = dbl_n chk k r
  | 0, _ => rfl
  | k + 1, r => by
    rw [dbl_n_L, dbl_n, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
    rcases gej_double chk r with _ | r'
    · rfl
    rw [Option.bind_some, opt_some_bind]
    exact res_dbl_n chk k r'

theorem tr_dbl_n (chk : Bool) : ∀ k r, Tr (dbl_n_L chk k r) (dblTrace k)
  | 0, _ => by
    rw [dbl_n_L, dblTrace, show [Ev.br false] = [Ev.br false] ++ [] by simp]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)
  | k + 1, r => by
    rw [dbl_n_L, dblTrace, show Ev.br true :: dblTrace k = [Ev.br true] ++ ([] ++ dblTrace k) by simp]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun r' => tr_dbl_n chk k r'))

def step_mid_L (chk : Bool) (group : Nat) (t : Ge) (r : Gej) : TM Gej :=
  if group == CGROUPS - 1 then lift (gej_set_ge chk t) else do
    let r ← dbl_n_L chk GROUP_SIZE r
    lift (gej_add_ge chk r t)

def const_step_L (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) (group : Nat) (r : Gej) : TM Gej := do
  let bits1 ← get_bits_var_L chk v1 (UInt32.ofNat (group * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE)
  let bits2 ← get_bits_var_L chk v2 (UInt32.ofNat (group * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE)
  let t ← table_get_L chk pre_a bits1
  emit (.br (group == CGROUPS - 1))
  let r ← step_mid_L chk group t r
  let t ← table_get_L chk pre_l bits2
  lift (gej_add_ge chk r t)

def stepTrace (group : Nat) : List Ev :=
  bitsTrace (UInt32.ofNat (group * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE) ++
  bitsTrace (UInt32.ofNat (group * GROUP_SIZE)) (UInt32.ofNat GROUP_SIZE) ++ tableTrace ++
  [.br (group == CGROUPS - 1)] ++ (if group == CGROUPS - 1 then [] else dblTrace GROUP_SIZE) ++ tableTrace

theorem res_const_step (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) (group : Nat) (r : Gej) :
    res (const_step_L chk pre_a pre_l v1 v2 group r) = const_step chk pre_a pre_l v1 v2 group r := by
  unfold const_step_L const_step
  rw [res_bind, res_get_bits_var]
  rcases get_bits_var chk v1 _ _ with _ | b1
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_get_bits_var]
  rcases get_bits_var chk v2 _ _ with _ | b2
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_table_get]
  rcases table_get_ge_const chk pre_a b1 with _ | t
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some, res_bind]
  unfold step_mid_L
  by_cases h : (group == CGROUPS - 1) = true
  · simp only [h, ite_true, res_lift]
    rcases gej_set_ge chk t with _ | r'
    · rfl
    rw [Option.bind_some, opt_some_bind, res_bind, res_table_get]
    rcases table_get_ge_const chk pre_l b2 with _ | t'
    · rfl
    rw [Option.bind_some, opt_some_bind, res_lift]
  · simp only [h, Bool.false_eq_true, ite_false, res_bind, res_dbl_n, res_lift]
    rcases dbl_n chk GROUP_SIZE r with _ | r1
    · rfl
    rw [Option.bind_some, opt_some_bind]
    rcases gej_add_ge chk r1 t with _ | r'
    · rfl
    rw [Option.bind_some, opt_some_bind, res_table_get]
    rcases table_get_ge_const chk pre_l b2 with _ | t'
    · rfl
    rw [Option.bind_some, opt_some_bind]

theorem tr_step_mid (chk : Bool) (group : Nat) (t : Ge) (r : Gej) :
    Tr (step_mid_L chk group t r) (if group == CGROUPS - 1 then [] else dblTrace GROUP_SIZE) := by
  unfold step_mid_L
  by_cases h : (group == CGROUPS - 1) = true
  · rw [ite_eq_left h, ite_eq_left h]; exact tr_lift _
  · rw [ite_eq_right h, ite_eq_right h, show dblTrace GROUP_SIZE = dblTrace GROUP_SIZE ++ [] by simp]
    exact tr_bind _ _ _ _ (tr_dbl_n _ _ _) (fun _ => tr_lift _)

theorem tr_const_step (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) (group : Nat) (r : Gej) :
    Tr (const_step_L chk pre_a pre_l v1 v2 group r) (stepTrace group) := by
  unfold const_step_L stepTrace
  rw [show ∀ a b c d e f : List Ev, a ++ b ++ c ++ d ++ e ++ f = a ++ (b ++ (c ++ (d ++ (e ++ (f ++ []))))) by
    intros; simp]
  exact tr_bind _ _ _ _ (tr_get_bits_var _ _ _ _) (fun _ => tr_bind _ _ _ _ (tr_get_bits_var _ _ _ _) (fun _ =>
    tr_bind _ _ _ _ (tr_table_get _ _ _) (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ =>
      tr_bind _ _ _ _ (tr_step_mid _ _ _ _) (fun _ => tr_bind _ _ _ _ (tr_table_get _ _ _) (fun _ => tr_lift _))))))

def const_loop_L (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) : Nat → Gej → TM Gej
  | 0, r => do
    emit (.br false)
    pure r
  | k + 1, r => do
    emit (.br true)
    let r ← const_step_L chk pre_a pre_l v1 v2 k r
    const_loop_L chk pre_a pre_l v1 v2 k r

def loopTrace : Nat → List Ev
  | 0 => [.br false]
  | k + 1 => .br true :: (stepTrace k ++ loopTrace k)

theorem res_const_loop (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) : ∀ k r,
    res (const_loop_L chk pre_a pre_l v1 v2 k r) = const_loop chk pre_a pre_l v1 v2 k r
  | 0, _ => rfl
  | k + 1, r => by
    rw [const_loop_L, const_loop, res_bind, res_emit, Option.bind_some, res_bind, res_const_step]
    rcases const_step chk pre_a pre_l v1 v2 k r with _ | r'
    · rfl
    rw [Option.bind_some, opt_some_bind]
    exact res_const_loop chk pre_a pre_l v1 v2 k r'

theorem tr_const_loop (chk : Bool) (pre_a pre_l : List Ge) (v1 v2 : Sc) : ∀ k r,
    Tr (const_loop_L chk pre_a pre_l v1 v2 k r) (loopTrace k)
  | 0, _ => by
    rw [const_loop_L, loopTrace, show [Ev.br false] = [Ev.br false] ++ [] by simp]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)
  | k + 1, r => by
    rw [const_loop_L, loopTrace, show Ev.br true :: (stepTrace k ++ loopTrace k) =
      [Ev.br true] ++ (stepTrace k ++ loopTrace k) by simp]
    exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_const_step _ _ _ _ _ _ _) (fun r' =>
      tr_const_loop chk pre_a pre_l v1 v2 k r'))

def ecmult_const_gej_L (chk : Bool) (a : Ge) (q : Sc) : TM Gej := do
  let inf ← lift (ge_is_infinity chk a)
  emit (.br (inf != 0))
  if inf != 0 then lift (gej_set_infinity chk)
  else do
    let (v1, v2) ← lift (do
      let (s, _) ← Scalar.add chk q const_K
      let s ← scalar_half chk s
      let (v1, v2) ← split_lambda chk s
      let (v1, _) ← Scalar.add chk v1 S_OFFSET
      let (v2, _) ← Scalar.add chk v2 S_OFFSET
      pure (v1, v2))
    lift (if chk then do
      range_check chk v1 127 129
      range_check chk v2 127 129
    else pure ())
    let r ← lift (gej_set_ge chk a)
    emit (.leak (geCode a))
    let (pre_a, global_z) ← lift (odd_multiples_table_globalz chk r)
    let pre_l ← lift (pre_a.mapM (ge_mul_lambda chk))
    let r ← const_loop_L chk pre_a pre_l v1 v2 CGROUPS r
    lift (do
      let z ← fe_mul chk r.z global_z
      pure { r with z := z })

def constTrace (a : Ge) : List Ev :=
  .br (a.infinity != 0) :: (if a.infinity != 0 then [] else .leak (geCode a) :: loopTrace CGROUPS)

theorem tr_ecmult_const_gej (chk : Bool) (a : Ge) (q : Sc) :
    Tr (ecmult_const_gej_L chk a q) (constTrace a) := by
  unfold ecmult_const_gej_L constTrace
  intro b t h
  obtain ⟨inf, t1, t2, h1, h2, ht⟩ := bind_some_cases _ _ _ _ h
  have e1 := tr_lift _ inf t1 h1
  have hinf : inf = a.infinity := by
    unfold lift ge_is_infinity at h1
    rcases hv : ge_verify chk a with _ | u
    · rw [hv] at h1; cases h1
    · rw [hv] at h1
      have := Prod.mk.inj (tm_inj h1)
      exact this.1.symm
  subst hinf
  rw [ht, e1, List.nil_append]
  refine tr_bind _ _ [Ev.br (a.infinity != 0)] _ (tr_emit _) (fun _ => ?_) b t2 h2
  cases hb : (a.infinity != 0)
  · simp only [Bool.false_eq_true, ite_false, dite_false]
    exact tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ =>
      tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_emit _) (fun _ =>
        tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_lift _) (fun _ =>
          tr_bind' _ _ _ _ _ (tr_const_loop _ _ _ _ _ _ _) (fun _ => tr_lift _) rfl) rfl) rfl) rfl) rfl) rfl) (by simp)
  · simp only [ite_true, dite_true]
    exact tr_lift _

theorem res_ecmult_const_gej (chk : Bool) (a : Ge) (q : Sc) :
    res (ecmult_const_gej_L chk a q) = ecmult_const_gej chk a q := by
  unfold ecmult_const_gej_L ecmult_const_gej
  rw [res_bind, res_lift]
  rcases ge_is_infinity chk a with _ | inf
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some]
  cases hb : (inf != 0)
  · simp only [Bool.false_eq_true, ite_false, res_bind, res_lift, res_emit, Option.bind_some, res_const_loop]
    rcases add chk q const_K with _ | ⟨s0, c0⟩
    · rfl
    simp only [opt_some_bind]
    rcases scalar_half chk s0 with _ | s1
    · rfl
    simp only [opt_some_bind]
    rcases split_lambda chk s1 with _ | ⟨w1, w2⟩
    · rfl
    simp only [opt_some_bind]
    rcases add chk w1 S_OFFSET with _ | ⟨v1, c1⟩
    · rfl
    simp only [opt_some_bind]
    rcases add chk w2 S_OFFSET with _ | ⟨v2, c2⟩
    · rfl
    simp only [opt_some_bind, Option.bind_some, Option.pure_def]
    cases chk
    · simp only [Bool.false_eq_true, ite_false, Option.bind_some]
      rfl
    · simp only [ite_true]
      rcases range_check true v1 127 129 with _ | u
      · rfl
      simp only [opt_some_bind]
      rcases range_check true v2 127 129 with _ | u
      · rfl
      rfl
  · simp only [ite_true, res_lift]

end CTime
