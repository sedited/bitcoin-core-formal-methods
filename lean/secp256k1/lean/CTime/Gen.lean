import CTime.Modinv
import MagGen.Impl

namespace CTime

open Field Group Scalar MagGen Ecmult

def recode_loop_L (chk : Bool) (d : Sc) : Nat → Nat → List UInt32 → TM (List UInt32)
  | 0, _, rec => pure rec
  | k + 1, i, rec => do
    emit (.br (decide (i < 8 ∧ i < (COMB_BITS + 31) / 32)))
    if i < 8 ∧ i < (COMB_BITS + 31) / 32 then do
      let v ← lift (get_bits_limb32 chk d (UInt32.ofNat (32 * i)) 32)
      emit (.idx i)
      let rec ← lift (lset rec i v)
      recode_loop_L chk d k (i + 1) rec
    else pure rec

def recodeTrace : Nat → Nat → List Ev
  | 0, _ => []
  | k + 1, i =>
    if i < 8 ∧ i < (COMB_BITS + 31) / 32 then .br true :: .idx i :: recodeTrace k (i + 1) else [.br false]

theorem res_recode (chk : Bool) (d : Sc) : ∀ k i rec, res (recode_loop_L chk d k i rec) = recode_loop chk d k i rec
  | 0, _, _ => rfl
  | k + 1, i, rec => by
    rw [recode_loop_L, recode_loop, res_bind, res_emit, Option.bind_some]
    by_cases h : i < 8 ∧ i < (COMB_BITS + 31) / 32
    · rw [ite_eq_left h, ite_eq_left h, res_bind, res_lift]
      cases get_bits_limb32 chk d (UInt32.ofNat (32 * i)) 32 with
      | none => rfl
      | some v =>
        rw [Option.bind_some, res_bind, res_emit, Option.bind_some, res_bind, res_lift, opt_some_bind]
        cases lset rec i v with
        | none => rfl
        | some r => rw [Option.bind_some, opt_some_bind]; exact res_recode chk d k (i + 1) r
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem tr_recode (chk : Bool) (d : Sc) : ∀ k i rec, Tr (recode_loop_L chk d k i rec) (recodeTrace k i)
  | 0, _, _ => tr_pure _
  | k + 1, i, rec => by
    rw [recode_loop_L, recodeTrace]
    by_cases h : i < 8 ∧ i < (COMB_BITS + 31) / 32
    · rw [ite_eq_left h, ite_eq_left h, show Ev.br true :: Ev.idx i :: recodeTrace k (i + 1) =
        [Ev.br (decide (i < 8 ∧ i < (COMB_BITS + 31) / 32))] ++ ([] ++ ([Ev.idx i] ++ ([] ++ recodeTrace k (i + 1))))
        by simp [h]]
      exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun _ =>
        tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun r => tr_recode chk d k (i + 1) r))))
    · rw [ite_eq_right h, ite_eq_right h, show [Ev.br false] =
        [Ev.br (decide (i < 8 ∧ i < (COMB_BITS + 31) / 32))] ++ [] by simp [h]]
      exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)

def tooth_loop_L (recoded : List UInt32) : Nat → UInt32 → UInt32 → UInt32 → TM (UInt32 × UInt32)
  | 0, _, bits, bit_pos => pure (bits, bit_pos)
  | k + 1, tooth, bits, bit_pos => do
    emit (.br (decide (tooth < COMB_TEETH.toUInt32)))
    if tooth < COMB_TEETH.toUInt32 then do
      emit (.idx (bit_pos >>> 5).toNat)
      let w ← lift (lget recoded ((bit_pos >>> 5).toNat : Int))
      let bitdata := rotr32 w (bit_pos &&& 0x1f)
      if tooth.toNat < 31 then do
        let vmask : UInt32 := ~~~((1 : UInt32) <<< tooth)
        let bits := bits &&& vmask
        let bits := bits ^^^ (bitdata <<< tooth)
        tooth_loop_L recoded k (tooth + 1) bits (bit_pos + COMB_SPACING.toUInt32)
      else lift none
    else pure (bits, bit_pos)

def toothTrace : Nat → UInt32 → UInt32 → List Ev
  | 0, _, _ => []
  | k + 1, tooth, bit_pos =>
    if tooth < COMB_TEETH.toUInt32 then
      .br true :: .idx (bit_pos >>> 5).toNat :: toothTrace k (tooth + 1) (bit_pos + COMB_SPACING.toUInt32)
    else [.br false]

def toothPos : Nat → UInt32 → UInt32 → UInt32
  | 0, _, bit_pos => bit_pos
  | k + 1, tooth, bit_pos =>
    if tooth < COMB_TEETH.toUInt32 then toothPos k (tooth + 1) (bit_pos + COMB_SPACING.toUInt32) else bit_pos

theorem res_tooth (recoded : List UInt32) : ∀ k tooth bits bit_pos,
    res (tooth_loop_L recoded k tooth bits bit_pos) = tooth_loop recoded k tooth bits bit_pos
  | 0, _, _, _ => rfl
  | k + 1, tooth, bits, bit_pos => by
    rw [tooth_loop_L, tooth_loop, res_bind, res_emit, Option.bind_some]
    by_cases h : tooth < COMB_TEETH.toUInt32
    · rw [ite_eq_left h, ite_eq_left h, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
      cases lget recoded ((bit_pos >>> 5).toNat : Int) with
      | none => rfl
      | some w =>
        rw [Option.bind_some, opt_some_bind]
        dsimp only
        by_cases h2 : tooth.toNat < 31
        · rw [ite_eq_left h2, ite_eq_left h2]
          exact res_tooth recoded k _ _ _
        · rw [ite_eq_right h2, ite_eq_right h2, res_lift]
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem trq_tooth (recoded : List UInt32) : ∀ k tooth bits bit_pos,
    TrQ (tooth_loop_L recoded k tooth bits bit_pos) (toothTrace k tooth bit_pos)
      (fun p => p.2 = toothPos k tooth bit_pos)
  | 0, _, _, _ => by
    intro a t h
    exact ⟨(Prod.mk.inj (tm_inj h)).2.symm, by rw [← (Prod.mk.inj (tm_inj h)).1]; rfl⟩
  | k + 1, tooth, bits, bit_pos => by
    rw [tooth_loop_L, toothTrace, toothPos]
    by_cases h : tooth < COMB_TEETH.toUInt32
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, show Ev.br true :: Ev.idx (bit_pos >>> 5).toNat ::
        toothTrace k (tooth + 1) (bit_pos + COMB_SPACING.toUInt32) =
        [Ev.br (decide (tooth < COMB_TEETH.toUInt32))] ++ ([Ev.idx (bit_pos >>> 5).toNat] ++ ([] ++
          toothTrace k (tooth + 1) (bit_pos + COMB_SPACING.toUInt32))) by simp [h]]
      refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_)
      refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_)
      refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun w _ => ?_)
      by_cases h2 : tooth.toNat < 31
      · rw [ite_eq_left h2]
        exact trq_tooth recoded k _ _ _
      · rw [ite_eq_right h2]
        intro a t e
        cases e
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, show [Ev.br false] =
        [Ev.br (decide (tooth < COMB_TEETH.toUInt32))] ++ [] by simp [h]]
      refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_)
      intro a t e
      exact ⟨(Prod.mk.inj (tm_inj e)).2.symm, by rw [← (Prod.mk.inj (tm_inj e)).1]⟩

def cmov_loop_L (chk : Bool) (tab : List GeSt) (abs : UInt32) (block : Nat) : Nat → Nat → GeSt → TM GeSt
  | 0, _, adds => pure adds
  | k + 1, index, adds => do
    emit (.br (decide (index < COMB_POINTS)))
    if index < COMB_POINTS then do
      emit (.idx (COMB_POINTS * block + index))
      let e ← lift (lget tab (index : Int))
      let adds ← lift (ge_storage_cmov chk adds e (if index.toUInt32 == abs then 1 else 0))
      cmov_loop_L chk tab abs block k (index + 1) adds
    else pure adds

def cmovTrace (block : Nat) : Nat → Nat → List Ev
  | 0, _ => []
  | k + 1, index =>
    if index < COMB_POINTS then .br true :: .idx (COMB_POINTS * block + index) :: cmovTrace block k (index + 1)
    else [.br false]

theorem res_cmov (chk : Bool) (tab : List GeSt) (abs : UInt32) (block : Nat) : ∀ k index adds,
    res (cmov_loop_L chk tab abs block k index adds) = MagGen.cmov_loop chk tab abs k index adds
  | 0, _, _ => rfl
  | k + 1, index, adds => by
    rw [cmov_loop_L, MagGen.cmov_loop, res_bind, res_emit, Option.bind_some]
    by_cases h : index < COMB_POINTS
    · rw [ite_eq_left h, ite_eq_left h, res_bind, res_emit, Option.bind_some, res_bind, res_lift]
      cases lget tab (index : Int) with
      | none => rfl
      | some e =>
        rw [Option.bind_some, opt_some_bind, res_bind, res_lift]
        cases ge_storage_cmov chk adds e (if index.toUInt32 == abs then 1 else 0) with
        | none => rfl
        | some a => rw [Option.bind_some, opt_some_bind]; exact res_cmov chk tab abs block k (index + 1) a
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem tr_cmov (chk : Bool) (tab : List GeSt) (abs : UInt32) (block : Nat) : ∀ k index adds,
    Tr (cmov_loop_L chk tab abs block k index adds) (cmovTrace block k index)
  | 0, _, _ => tr_pure _
  | k + 1, index, adds => by
    rw [cmov_loop_L, cmovTrace]
    by_cases h : index < COMB_POINTS
    · rw [ite_eq_left h, ite_eq_left h, show Ev.br true :: Ev.idx (COMB_POINTS * block + index) ::
        cmovTrace block k (index + 1) = [Ev.br (decide (index < COMB_POINTS))] ++
        ([Ev.idx (COMB_POINTS * block + index)] ++ ([] ++ ([] ++ cmovTrace block k (index + 1)))) by simp [h]]
      exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_bind _ _ _ _ (tr_emit _) (fun _ =>
        tr_bind _ _ _ _ (tr_lift _) (fun _ => tr_bind _ _ _ _ (tr_lift _) (fun a => tr_cmov chk tab abs block k
          (index + 1) a))))
    · rw [ite_eq_right h, ite_eq_right h, show [Ev.br false] = [Ev.br (decide (index < COMB_POINTS))] ++ [] by
        simp [h]]
      exact tr_bind _ _ _ _ (tr_emit _) (fun _ => tr_pure _)

def comb_block_L (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) (block : Nat)
    (st : CombSt) (bit_pos : UInt32) : TM (CombSt × UInt32) := do
  let (bits, bit_pos) ← tooth_loop_L recoded COMB_TEETH 0 0 bit_pos
  let sign := (bits >>> (COMB_TEETH - 1).toUInt32) &&& 1
  let abs := (bits ^^^ (0 - sign)) &&& (COMB_POINTS - 1).toUInt32
  lift (Modinv.vcheck chk (sign == 0 || sign == 1))
  lift (Modinv.vcheck chk (decide (abs.toNat < COMB_POINTS)))
  let tab ← lift prec[block]?
  let adds ← cmov_loop_L chk tab abs block COMB_POINTS 0 st.adds
  let add ← lift (ge_from_storage chk adds)
  let neg ← lift (fe_negate_unchecked chk add.y 1)
  let y ← lift (fe_cmov chk add.y neg (sign.toNat : Int))
  let add := { add with y := y }
  emit (.br st.first)
  if st.first then do
    let r ← lift (gej_set_ge chk add)
    let r ← lift (gej_rescale chk r ctx.proj_blind)
    pure (⟨false, r, adds⟩, bit_pos)
  else do
    let r ← lift (gej_add_ge chk st.r add)
    pure (⟨false, r, adds⟩, bit_pos)

def combBlockTrace (block : Nat) (bit_pos : UInt32) (first : Bool) : List Ev :=
  toothTrace COMB_TEETH 0 bit_pos ++ cmovTrace block COMB_POINTS 0 ++ [.br first]

theorem res_comb_block (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) (block : Nat)
    (st : CombSt) (bit_pos : UInt32) :
    res (comb_block_L chk prec ctx recoded block st bit_pos) = comb_block chk prec ctx recoded block st bit_pos := by
  rw [comb_block_L, comb_block, res_bind, res_tooth]
  rcases tooth_loop recoded COMB_TEETH 0 0 bit_pos with _ | ⟨bits, bp⟩
  · rfl
  simp only [Option.bind_some, opt_some_bind, res_bind, res_lift]
  rcases Modinv.vcheck chk _ with _ | u1
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases Modinv.vcheck chk _ with _ | u2
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases prec[block]? with _ | tab
  · rfl
  simp only [Option.bind_some, opt_some_bind, res_cmov]
  rcases MagGen.cmov_loop chk tab _ COMB_POINTS 0 st.adds with _ | adds
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases ge_from_storage chk adds with _ | add
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_negate_unchecked chk add.y 1 with _ | neg
  · rfl
  simp only [Option.bind_some, opt_some_bind]
  rcases fe_cmov chk add.y neg _ with _ | y
  · rfl
  simp only [Option.bind_some, opt_some_bind, res_emit]
  cases st.first
  · simp only [Bool.false_eq_true, ite_false, res_bind, res_lift]
    rcases gej_add_ge chk st.r _ with _ | r <;> rfl
  · simp only [ite_true, res_bind, res_lift]
    rcases gej_set_ge chk _ with _ | r
    · rfl
    simp only [Option.bind_some, opt_some_bind]
    rcases gej_rescale chk r ctx.proj_blind with _ | r' <;> rfl

theorem trq_comb_block (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) (block : Nat)
    (st : CombSt) (bit_pos : UInt32) :
    TrQ (comb_block_L chk prec ctx recoded block st bit_pos) (combBlockTrace block bit_pos st.first)
      (fun p => p.1.first = false ∧ p.2 = toothPos COMB_TEETH 0 bit_pos) := by
  rw [comb_block_L, combBlockTrace, show toothTrace COMB_TEETH 0 bit_pos ++ cmovTrace block COMB_POINTS 0 ++
    [Ev.br st.first] = toothTrace COMB_TEETH 0 bit_pos ++ ([] ++ ([] ++ ([] ++ (cmovTrace block COMB_POINTS 0 ++
      ([] ++ ([] ++ ([] ++ ([Ev.br st.first] ++ [])))))))) by simp]
  refine trq_bind _ _ _ _ _ _ (trq_tooth recoded COMB_TEETH 0 0 bit_pos) (fun p hp => ?_)
  obtain ⟨bits, bp⟩ := p
  simp only at hp
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun tab _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_cmov _ _ _ _ _ _ _)) (fun adds _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_lift _)) (fun _ _ => ?_)
  refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_)
  intro a t h
  cases hf : st.first
  · rw [hf] at h
    simp only [Bool.false_eq_true, ite_false] at h
    obtain ⟨r, t1, t2, _, h2, ht⟩ := bind_some_cases _ _ _ _ h
    have e := tm_inj h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have := tr_lift _ r t1 (by assumption)
    exact ⟨by rw [ht, this]; rfl, rfl, hp⟩
  · rw [hf] at h
    simp only [ite_true] at h
    obtain ⟨r, t1, t2, h1, h2, ht⟩ := bind_some_cases _ _ _ _ h
    obtain ⟨r', t3, t4, h3, h4, ht2⟩ := bind_some_cases _ _ _ _ h2
    have e := tm_inj h4
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [tr_lift _ r t1 h1, tr_lift _ r' t3 h3] at *
    exact ⟨by rw [ht, ht2]; rfl, rfl, hp⟩

def block_loop_L (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    Nat → Nat → CombSt → UInt32 → TM CombSt
  | 0, _, st, _ => pure st
  | k + 1, block, st, bit_pos => do
    emit (.br (decide (block < COMB_BLOCKS)))
    if block < COMB_BLOCKS then do
      let (st, bit_pos) ← comb_block_L chk prec ctx recoded block st bit_pos
      block_loop_L chk prec ctx recoded k (block + 1) st bit_pos
    else pure st

def blockTrace : Nat → Nat → Bool → UInt32 → List Ev
  | 0, _, _, _ => []
  | k + 1, block, first, bit_pos =>
    if block < COMB_BLOCKS then
      .br true :: (combBlockTrace block bit_pos first ++ blockTrace k (block + 1) false (toothPos COMB_TEETH 0 bit_pos))
    else [.br false]

def blockFirst : Nat → Nat → Bool → Bool
  | 0, _, first => first
  | _ + 1, block, first => if block < COMB_BLOCKS then false else first

theorem res_block_loop (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    ∀ k block st bit_pos, res (block_loop_L chk prec ctx recoded k block st bit_pos) =
      block_loop chk prec ctx recoded k block st bit_pos
  | 0, _, _, _ => rfl
  | k + 1, block, st, bit_pos => by
    rw [block_loop_L, block_loop, res_bind, res_emit, Option.bind_some]
    by_cases h : block < COMB_BLOCKS
    · rw [ite_eq_left h, ite_eq_left h, res_bind, res_comb_block]
      rcases comb_block chk prec ctx recoded block st bit_pos with _ | ⟨st', bp⟩
      · rfl
      · rw [Option.bind_some, opt_some_bind]
        exact res_block_loop chk prec ctx recoded k (block + 1) st' bp
    · rw [ite_eq_right h, ite_eq_right h]
      rfl

theorem trq_block_loop (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    ∀ k block st bit_pos, TrQ (block_loop_L chk prec ctx recoded k block st bit_pos)
      (blockTrace k block st.first bit_pos) (fun st' => st'.first = blockFirst k block st.first)
  | 0, _, st, _ => by
    intro a t h
    have e := Prod.mk.inj (tm_inj h)
    exact ⟨e.2.symm, by rw [← e.1]; rfl⟩
  | k + 1, block, st, bit_pos => by
    rw [block_loop_L, blockTrace, blockFirst]
    by_cases h : block < COMB_BLOCKS
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, show Ev.br true :: (combBlockTrace block bit_pos st.first ++
        blockTrace k (block + 1) false (toothPos COMB_TEETH 0 bit_pos)) = [Ev.br (decide (block < COMB_BLOCKS))] ++
        (combBlockTrace block bit_pos st.first ++ blockTrace k (block + 1) false (toothPos COMB_TEETH 0 bit_pos))
        by simp [h]]
      refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_)
      refine trq_bind _ _ _ _ _ _ (trq_comb_block chk prec ctx recoded block st bit_pos) (fun p hp => ?_)
      obtain ⟨st', bp⟩ := p
      obtain ⟨h1, h2⟩ := hp
      simp only at h1 h2
      subst h2
      have := trq_block_loop chk prec ctx recoded k (block + 1) st' (toothPos COMB_TEETH 0 bit_pos)
      rw [h1] at this
      intro a t e
      obtain ⟨e1, e2⟩ := this a t e
      refine ⟨e1, ?_⟩
      show a.first = false
      rw [e2]
      cases k with
      | zero => rfl
      | succ k => show (if block + 1 < COMB_BLOCKS then false else false) = false; split <;> rfl
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, show [Ev.br false] =
        [Ev.br (decide (block < COMB_BLOCKS))] ++ [] by simp [h]]
      refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => ?_)
      intro a t e
      have e' := Prod.mk.inj (tm_inj e)
      exact ⟨e'.2.symm, by rw [← e'.1]⟩

def comb_loop_L (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    Nat → UInt32 → CombSt → TM CombSt
  | 0, _, st => pure st
  | k + 1, comb_off, st => do
    let st ← block_loop_L chk prec ctx recoded COMB_BLOCKS 0 st comb_off
    emit (.br (comb_off == 0))
    if comb_off == 0 then pure st
    else do
      let r ← lift (gej_double chk st.r)
      comb_loop_L chk prec ctx recoded k (comb_off - 1) { st with r := r }

def combTrace : Nat → UInt32 → Bool → List Ev
  | 0, _, _ => []
  | k + 1, comb_off, first =>
    blockTrace COMB_BLOCKS 0 first comb_off ++ (.br (comb_off == 0) ::
      (if comb_off == 0 then [] else combTrace k (comb_off - 1) (blockFirst COMB_BLOCKS 0 first)))

theorem res_comb_loop (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    ∀ k comb_off st, res (comb_loop_L chk prec ctx recoded k comb_off st) = comb_loop chk prec ctx recoded k comb_off st
  | 0, _, _ => rfl
  | k + 1, comb_off, st => by
    rw [comb_loop_L, comb_loop, res_bind, res_block_loop]
    rcases block_loop chk prec ctx recoded COMB_BLOCKS 0 st comb_off with _ | st'
    · rfl
    · rw [Option.bind_some, opt_some_bind, res_bind, res_emit, Option.bind_some]
      by_cases h : comb_off == 0
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h, res_bind, res_lift]
        rcases gej_double chk st'.r with _ | r
        · rfl
        · rw [Option.bind_some, opt_some_bind]
          exact res_comb_loop chk prec ctx recoded k (comb_off - 1) _

theorem tr_comb_loop (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (recoded : List UInt32) :
    ∀ k comb_off st, Tr (comb_loop_L chk prec ctx recoded k comb_off st) (combTrace k comb_off st.first)
  | 0, _, _ => tr_pure _
  | k + 1, comb_off, st => by
    rw [comb_loop_L, combTrace]
    refine tr_of_trq _ _ (fun _ => True) (trq_bind _ _ _ _ _ _
      (trq_block_loop chk prec ctx recoded COMB_BLOCKS 0 st comb_off) (fun st' hf => ?_))
    rw [show Ev.br (comb_off == 0) :: (if comb_off == 0 then [] else combTrace k (comb_off - 1)
      (blockFirst COMB_BLOCKS 0 st.first)) = [Ev.br (comb_off == 0)] ++ (if comb_off == 0 then [] else
      [] ++ combTrace k (comb_off - 1) (blockFirst COMB_BLOCKS 0 st.first)) by simp]
    refine trq_bind _ _ _ _ (fun _ => True) _ (trq_of_tr _ _ (tr_emit _)) (fun _ _ => trq_of_tr _ _ ?_)
    by_cases h : comb_off == 0
    · rw [ite_eq_left h, ite_eq_left h]; exact tr_pure _
    · rw [ite_eq_right h, ite_eq_right h]
      refine tr_bind _ _ _ _ (tr_lift _) (fun r => ?_)
      rw [← hf]
      exact tr_comb_loop chk prec ctx recoded k (comb_off - 1) { st' with r := r }

def ecmult_gen_gej_L (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (gn : Sc) : TM Gej := do
  let (d, _) ← lift (add chk ctx.scalar_offset gn)
  let recoded ← recode_loop_L chk d 8 0 (List.replicate ((COMB_BITS + 31) / 32) 0)
  let st ← comb_loop_L chk prec ctx recoded COMB_SPACING (COMB_SPACING - 1).toUInt32
    ⟨true, gejDefault, ⟨zero_st, zero_st⟩⟩
  lift (gej_add_ge chk st.r ctx.ge_offset)

def genTrace : List Ev := recodeTrace 8 0 ++ combTrace COMB_SPACING (COMB_SPACING - 1).toUInt32 true

theorem res_ecmult_gen_gej (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (gn : Sc) :
    res (ecmult_gen_gej_L chk prec ctx gn) = ecmult_gen_gej chk prec ctx gn := by
  rw [ecmult_gen_gej_L, ecmult_gen_gej, res_bind, res_lift]
  rcases add chk ctx.scalar_offset gn with _ | ⟨d, c⟩
  · rfl
  · rw [Option.bind_some, opt_some_bind]
    dsimp only
    rw [res_bind, res_recode]
    rcases recode_loop chk d 8 0 (List.replicate ((COMB_BITS + 31) / 32) 0) with _ | rc
    · rfl
    · rw [Option.bind_some, opt_some_bind, res_bind, res_comb_loop]
      rcases comb_loop chk prec ctx rc COMB_SPACING (COMB_SPACING - 1).toUInt32 _ with _ | st
      · rfl
      · rw [Option.bind_some, opt_some_bind, res_lift]

theorem tr_ecmult_gen_gej (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (gn : Sc) :
    Tr (ecmult_gen_gej_L chk prec ctx gn) genTrace := by
  rw [genTrace, show recodeTrace 8 0 ++ combTrace COMB_SPACING (COMB_SPACING - 1).toUInt32 true =
    [] ++ (recodeTrace 8 0 ++ (combTrace COMB_SPACING (COMB_SPACING - 1).toUInt32 true ++ [])) by simp]
  exact tr_bind _ _ _ _ (tr_lift _) (fun p => tr_bind _ _ _ _ (tr_recode _ _ _ _ _) (fun rc =>
    tr_bind _ _ _ _ (tr_comb_loop _ _ _ _ _ _ _) (fun _ => tr_lift _)))

def ge_set_gej_L (chk : Bool) (a : Gej) : TM (Ge × Gej) := do
  lift (gej_verify chk a)
  let rinf := a.infinity
  let az ← fe_inv_L chk a.z
  lift (do
    let z2 ← fe_sqr chk az
    let z3 ← fe_mul chk az z2
    let ax ← fe_mul chk a.x z2
    let ay ← fe_mul chk a.y z3
    let az ← fe_set_int chk 1
    let a : Gej := ⟨ax, ay, az, a.infinity⟩
    let r : Ge := ⟨ax, ay, rinf⟩
    gej_verify chk a
    ge_verify chk r
    pure (r, a))

theorem res_ge_set_gej (chk : Bool) (a : Gej) : res (ge_set_gej_L chk a) = ge_set_gej chk a := by
  unfold ge_set_gej_L ge_set_gej
  rw [res_bind, res_lift]
  rcases gej_verify chk a with _ | u
  · rfl
  rw [Option.bind_some, opt_some_bind, res_bind, res_fe_inv]
  rcases Field.fe_inv chk a.z with _ | az
  · rfl
  rw [Option.bind_some, opt_some_bind, res_lift]

theorem tr_ge_set_gej (chk : Bool) (a : Gej) : Tr (ge_set_gej_L chk a) invTrace := by
  unfold ge_set_gej_L
  exact tr_bind' _ _ _ _ _ (tr_lift _) (fun _ => tr_bind' _ _ _ _ _ (tr_fe_inv _ _) (fun _ => tr_lift _) rfl)
    (by simp)

def ecmult_gen_ge_L (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (a : Sc) : TM Ge := do
  let rj ← ecmult_gen_gej_L chk prec ctx a
  let (r, _) ← ge_set_gej_L chk rj
  pure r

theorem res_ecmult_gen_ge (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (a : Sc) :
    res (ecmult_gen_ge_L chk prec ctx a) = ecmult_gen_ge chk prec ctx a := by
  rw [ecmult_gen_ge_L, ecmult_gen_ge, res_bind, res_ecmult_gen_gej]
  rcases ecmult_gen_gej chk prec ctx a with _ | rj
  · rfl
  · rw [Option.bind_some, opt_some_bind, res_bind, res_ge_set_gej]
    rcases ge_set_gej chk rj with _ | ⟨r, _⟩ <;> rfl

theorem tr_ecmult_gen_ge (chk : Bool) (prec : List (List GeSt)) (ctx : GenCtx) (a : Sc) :
    Tr (ecmult_gen_ge_L chk prec ctx a) (genTrace ++ invTrace) := by
  rw [ecmult_gen_ge_L]
  exact tr_bind' _ _ _ _ _ (tr_ecmult_gen_gej _ _ _ _) (fun _ => tr_bind' _ _ _ _ _ (tr_ge_set_gej _ _)
    (fun _ => tr_pure _) (List.append_nil _)) rfl

end CTime
