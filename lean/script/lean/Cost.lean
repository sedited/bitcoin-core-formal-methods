namespace Cost

structure Cost where
  steps : Nat := 0
  sha256Bytes : Nat := 0
  sha256Calls : Nat := 0
  ripemd160Bytes : Nat := 0
  ripemd160Calls : Nat := 0
  sha1Bytes : Nat := 0
  sha1Calls : Nat := 0
  ecdsaChecks : Nat := 0
  schnorrChecks : Nat := 0
  tapTweaks : Nat := 0
  pubkeyParses : Nat := 0
  findAndDeleteBytes : Nat := 0
  stackCopyBytes : Nat := 0
  curAllocBytes : Nat := 0
  peakAllocBytes : Nat := 0
  deriving DecidableEq, Repr

def Cost.zero : Cost := {}

def Cost.add (a b : Cost) : Cost :=
  { steps := a.steps + b.steps
    sha256Bytes := a.sha256Bytes + b.sha256Bytes
    sha256Calls := a.sha256Calls + b.sha256Calls
    ripemd160Bytes := a.ripemd160Bytes + b.ripemd160Bytes
    ripemd160Calls := a.ripemd160Calls + b.ripemd160Calls
    sha1Bytes := a.sha1Bytes + b.sha1Bytes
    sha1Calls := a.sha1Calls + b.sha1Calls
    ecdsaChecks := a.ecdsaChecks + b.ecdsaChecks
    schnorrChecks := a.schnorrChecks + b.schnorrChecks
    tapTweaks := a.tapTweaks + b.tapTweaks
    pubkeyParses := a.pubkeyParses + b.pubkeyParses
    findAndDeleteBytes := a.findAndDeleteBytes + b.findAndDeleteBytes
    stackCopyBytes := a.stackCopyBytes + b.stackCopyBytes
    curAllocBytes := a.curAllocBytes + b.curAllocBytes
    peakAllocBytes := max a.peakAllocBytes (a.curAllocBytes + b.peakAllocBytes) }

def Cost.le (a b : Cost) : Prop :=
  a.steps ≤ b.steps ∧
  a.sha256Bytes ≤ b.sha256Bytes ∧
  a.sha256Calls ≤ b.sha256Calls ∧
  a.ripemd160Bytes ≤ b.ripemd160Bytes ∧
  a.ripemd160Calls ≤ b.ripemd160Calls ∧
  a.sha1Bytes ≤ b.sha1Bytes ∧
  a.sha1Calls ≤ b.sha1Calls ∧
  a.ecdsaChecks ≤ b.ecdsaChecks ∧
  a.schnorrChecks ≤ b.schnorrChecks ∧
  a.tapTweaks ≤ b.tapTweaks ∧
  a.pubkeyParses ≤ b.pubkeyParses ∧
  a.findAndDeleteBytes ≤ b.findAndDeleteBytes ∧
  a.stackCopyBytes ≤ b.stackCopyBytes ∧
  a.curAllocBytes ≤ b.curAllocBytes ∧
  a.peakAllocBytes ≤ b.peakAllocBytes

def Cost.WellFormed (c : Cost) : Prop :=
  c.curAllocBytes ≤ c.peakAllocBytes

structure CostWeights where
  wSteps : Nat := 0
  wSha256 : Nat := 0
  wSha256Calls : Nat := 0
  wRipemd160 : Nat := 0
  wRipemd160Calls : Nat := 0
  wSha1 : Nat := 0
  wSha1Calls : Nat := 0
  wEcdsa : Nat := 0
  wSchnorr : Nat := 0
  wTapTweak : Nat := 0
  wPubkeyParse : Nat := 0
  wFindAndDelete : Nat := 0
  wStackCopy : Nat := 0
  wCurAlloc : Nat := 0
  wPeakAlloc : Nat := 0
  deriving DecidableEq, Repr

def Cost.evalAdditivePhi (w : CostWeights) (c : Cost) : Nat :=
  w.wSteps * c.steps +
  w.wSha256 * c.sha256Bytes +
  w.wSha256Calls * c.sha256Calls +
  w.wRipemd160 * c.ripemd160Bytes +
  w.wRipemd160Calls * c.ripemd160Calls +
  w.wSha1 * c.sha1Bytes +
  w.wSha1Calls * c.sha1Calls +
  w.wEcdsa * c.ecdsaChecks +
  w.wSchnorr * c.schnorrChecks +
  w.wTapTweak * c.tapTweaks +
  w.wPubkeyParse * c.pubkeyParses +
  w.wFindAndDelete * c.findAndDeleteBytes +
  w.wStackCopy * c.stackCopyBytes

def Cost.evalPhi (w : CostWeights) (c : Cost) : Nat :=
  Cost.evalAdditivePhi w c +
  w.wCurAlloc * c.curAllocBytes +
  w.wPeakAlloc * c.peakAllocBytes

abbrev CostM (α : Type) : Type := Cost → α × Cost

def CostM.run (m : CostM α) (c : Cost := Cost.zero) : α × Cost :=
  m c

def CostM.val (m : CostM α) (c : Cost := Cost.zero) : α :=
  (m c).1

def CostM.cost (m : CostM α) (c : Cost := Cost.zero) : Cost :=
  (m c).2

instance : Monad CostM where
  pure x := fun c => (x, c)
  bind m f := fun c =>
    let r := m c
    f r.1 r.2

instance : LawfulMonad CostM :=
  LawfulMonad.mk'
    (id_map := fun _ => rfl)
    (pure_bind := fun _ _ => rfl)
    (bind_assoc := fun _ _ _ => rfl)

def tick (n : Nat := 1) : CostM Unit :=
  fun c => ((), { c with steps := c.steps + n })

def tickSha256 (n : Nat) (calls : Nat := 0) : CostM Unit :=
  fun c => ((), { c with sha256Bytes := c.sha256Bytes + n, sha256Calls := c.sha256Calls + calls })

def tickRipemd160 (n : Nat) (calls : Nat := 0) : CostM Unit :=
  fun c => ((), { c with ripemd160Bytes := c.ripemd160Bytes + n, ripemd160Calls := c.ripemd160Calls + calls })

def tickSha1 (n : Nat) (calls : Nat := 0) : CostM Unit :=
  fun c => ((), { c with sha1Bytes := c.sha1Bytes + n, sha1Calls := c.sha1Calls + calls })

def tickEcdsa (n : Nat := 1) : CostM Unit :=
  fun c => ((), { c with ecdsaChecks := c.ecdsaChecks + n, pubkeyParses := c.pubkeyParses + n })

def tickSchnorr (n : Nat := 1) : CostM Unit :=
  fun c => ((), { c with schnorrChecks := c.schnorrChecks + n, pubkeyParses := c.pubkeyParses + n })

def tickTapTweak (n : Nat := 1) : CostM Unit :=
  fun c => ((), { c with tapTweaks := c.tapTweaks + n, pubkeyParses := c.pubkeyParses + 2 * n, steps := c.steps + n })

def tickFindAndDelete (n : Nat) : CostM Unit :=
  fun c => ((), { c with findAndDeleteBytes := c.findAndDeleteBytes + n })

def tickStackCopy (n : Nat) : CostM Unit :=
  fun c => ((), { c with stackCopyBytes := c.stackCopyBytes + n })

def alloc (n : Nat) : CostM Unit :=
  fun c =>
    let cur := c.curAllocBytes + n
    ((), { c with curAllocBytes := cur, peakAllocBytes := max c.peakAllocBytes cur })

def free (n : Nat) : CostM Unit :=
  fun c =>
    ((), { c with curAllocBytes := c.curAllocBytes - n })

def adjustAlloc (prevBytes nextBytes : Nat) : CostM Unit :=
  if nextBytes ≥ prevBytes then alloc (nextBytes - prevBytes)
  else free (prevBytes - nextBytes)

def withTempAlloc (n : Nat) (m : CostM α) : CostM α := do
  alloc n
  let r ← m
  free n
  pure r

theorem zero_wellFormed : Cost.zero.WellFormed :=
  Nat.le_refl 0

theorem cost_add_zero_left (c : Cost) :
    Cost.add Cost.zero c = c := by
  cases c
  simp [Cost.add, Cost.zero]

theorem cost_add_zero_right (c : Cost) (hwf : c.WellFormed) :
    Cost.add c Cost.zero = c := by
  cases c
  unfold Cost.WellFormed at hwf
  simp only [Cost.add, Cost.zero, Nat.add_zero]
  congr 1
  exact Nat.max_eq_left hwf

theorem cost_add_assoc (a b c : Cost) :
    Cost.add (Cost.add a b) c = Cost.add a (Cost.add b c) := by
  cases a; cases b; cases c
  simp only [Cost.add, Cost.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem cost_le_refl (c : Cost) : Cost.le c c :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
   Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem cost_le_trans {a b c : Cost} (hab : Cost.le a b) (hbc : Cost.le b c) : Cost.le a c :=
  ⟨Nat.le_trans hab.1 hbc.1,
   Nat.le_trans hab.2.1 hbc.2.1,
   Nat.le_trans hab.2.2.1 hbc.2.2.1,
   Nat.le_trans hab.2.2.2.1 hbc.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.1 hbc.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.1 hbc.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   Nat.le_trans hab.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hbc.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

theorem cost_add_mono {a1 a2 b1 b2 : Cost} (ha : Cost.le a1 a2) (hb : Cost.le b1 b2) :
    Cost.le (Cost.add a1 b1) (Cost.add a2 b2) := by
  rcases ha with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩
  rcases hb with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩
  unfold Cost.le Cost.add
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem cost_add_wellFormed {a b : Cost} (hb : b.WellFormed) :
    (Cost.add a b).WellFormed := by
  unfold Cost.WellFormed Cost.add at *
  dsimp only
  omega

theorem cost_evalPhi_zero (w : CostWeights) :
    Cost.evalPhi w Cost.zero = 0 := by
  simp [Cost.evalPhi, Cost.evalAdditivePhi, Cost.zero]

theorem cost_evalAdditivePhi_add (w : CostWeights) (a b : Cost) :
    Cost.evalAdditivePhi w (Cost.add a b) =
      Cost.evalAdditivePhi w a + Cost.evalAdditivePhi w b := by
  unfold Cost.evalAdditivePhi Cost.add
  dsimp only
  simp only [Nat.mul_add]
  omega

theorem cost_evalAdditivePhi_mono (w : CostWeights) {a b : Cost} (hle : Cost.le a b) :
    Cost.evalAdditivePhi w a ≤ Cost.evalAdditivePhi w b := by
  rcases hle with ⟨h1, h2, h2c, h3, h3c, h4, h4c, h5, h6, h7, h8, h9, h9s, _, _⟩
  unfold Cost.evalAdditivePhi
  have m1 := Nat.mul_le_mul_left w.wSteps h1
  have m2 := Nat.mul_le_mul_left w.wSha256 h2
  have m2c := Nat.mul_le_mul_left w.wSha256Calls h2c
  have m3 := Nat.mul_le_mul_left w.wRipemd160 h3
  have m3c := Nat.mul_le_mul_left w.wRipemd160Calls h3c
  have m4 := Nat.mul_le_mul_left w.wSha1 h4
  have m4c := Nat.mul_le_mul_left w.wSha1Calls h4c
  have m5 := Nat.mul_le_mul_left w.wEcdsa h5
  have m6 := Nat.mul_le_mul_left w.wSchnorr h6
  have m7 := Nat.mul_le_mul_left w.wTapTweak h7
  have m8 := Nat.mul_le_mul_left w.wPubkeyParse h8
  have m9 := Nat.mul_le_mul_left w.wFindAndDelete h9
  have m9s := Nat.mul_le_mul_left w.wStackCopy h9s
  omega

theorem cost_evalPhi_mono (w : CostWeights) {a b : Cost} (hle : Cost.le a b) :
    Cost.evalPhi w a ≤ Cost.evalPhi w b := by
  have hadd := cost_evalAdditivePhi_mono w hle
  rcases hle with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h10, h11⟩
  unfold Cost.evalPhi
  have m10 := Nat.mul_le_mul_left w.wCurAlloc h10
  have m11 := Nat.mul_le_mul_left w.wPeakAlloc h11
  omega

theorem cost_evalPhi_add_le (w : CostWeights) (a b : Cost) :
    Cost.evalPhi w (Cost.add a b) ≤
      Cost.evalPhi w a + Cost.evalPhi w b + w.wPeakAlloc * a.curAllocBytes := by
  unfold Cost.evalPhi Cost.evalAdditivePhi Cost.add
  dsimp only
  have hpk : max a.peakAllocBytes (a.curAllocBytes + b.peakAllocBytes) ≤
      a.peakAllocBytes + b.peakAllocBytes + a.curAllocBytes := by omega
  have hmul : w.wPeakAlloc * max a.peakAllocBytes (a.curAllocBytes + b.peakAllocBytes) ≤
      w.wPeakAlloc * (a.peakAllocBytes + b.peakAllocBytes + a.curAllocBytes) :=
    Nat.mul_le_mul_left w.wPeakAlloc hpk
  simp only [Nat.mul_add] at hmul ⊢
  omega

theorem peak_ge_cur_alloc (n : Nat) (c : Cost) :
    (CostM.cost (alloc n) c).WellFormed := by
  unfold Cost.WellFormed CostM.cost alloc
  exact Nat.le_max_right _ _

theorem peak_ge_cur_free (n : Nat) (c : Cost) (hwf : c.WellFormed) :
    (CostM.cost (free n) c).WellFormed := by
  unfold Cost.WellFormed CostM.cost free at *
  dsimp only
  omega

theorem withTempAlloc_cur_eq (n : Nat) (m : CostM α) (c : Cost)
    (hcur : ∀ s, (m s).2.curAllocBytes = s.curAllocBytes) :
    (CostM.cost (withTempAlloc n m) c).curAllocBytes = c.curAllocBytes := by
  unfold CostM.cost withTempAlloc
  simp only [Bind.bind, Pure.pure, alloc, free]
  have h := hcur { c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) }
  dsimp only at h ⊢
  rw [h]
  omega

theorem withTempAlloc_peak_ge (n : Nat) (m : CostM α) (c : Cost)
    (hmono : ∀ s, s.peakAllocBytes ≤ (m s).2.peakAllocBytes) :
    c.curAllocBytes + n ≤ (CostM.cost (withTempAlloc n m) c).peakAllocBytes := by
  unfold CostM.cost withTempAlloc
  simp only [Bind.bind, Pure.pure, alloc, free]
  have hm := hmono { c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) }
  dsimp only at hm ⊢
  omega

theorem withTempAlloc_wellFormed (n : Nat) (m : CostM α) (c : Cost)
    (hwf : ∀ s, s.WellFormed → (m s).2.WellFormed) :
    (CostM.cost (withTempAlloc n m) c).WellFormed := by
  unfold CostM.cost withTempAlloc
  simp only [Bind.bind, Pure.pure, alloc, free]
  have h1 : ({ c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) } : Cost).WellFormed := by
    unfold Cost.WellFormed
    exact Nat.le_max_right _ _
  have h2 := hwf _ h1
  unfold Cost.WellFormed at h2 ⊢
  dsimp only at h2 ⊢
  omega

theorem withTempAlloc_val (n : Nat) (m : CostM α) (c : Cost) :
    (withTempAlloc n m c).1 =
      (m { c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) }).1 := rfl

theorem adjustAlloc_cur (prev next base : Nat) (c : Cost)
    (hcur : c.curAllocBytes = base + prev) :
    (adjustAlloc prev next c).2.curAllocBytes = base + next := by
  unfold adjustAlloc alloc free
  split <;> dsimp only <;> omega

theorem adjustAlloc_peak_le (prev next base : Nat) (c : Cost)
    (hcur : c.curAllocBytes = base + prev) :
    (adjustAlloc prev next c).2.peakAllocBytes ≤ max c.peakAllocBytes (base + next) := by
  unfold adjustAlloc alloc free
  split <;> dsimp only <;> omega

theorem adjustAlloc_nonalloc_eq (prev next : Nat) (c : Cost) :
    (adjustAlloc prev next c).2.steps = c.steps ∧
    (adjustAlloc prev next c).2.sha256Bytes = c.sha256Bytes ∧
    (adjustAlloc prev next c).2.ripemd160Bytes = c.ripemd160Bytes ∧
    (adjustAlloc prev next c).2.sha1Bytes = c.sha1Bytes ∧
    (adjustAlloc prev next c).2.ecdsaChecks = c.ecdsaChecks ∧
    (adjustAlloc prev next c).2.schnorrChecks = c.schnorrChecks ∧
    (adjustAlloc prev next c).2.findAndDeleteBytes = c.findAndDeleteBytes ∧
    (adjustAlloc prev next c).2.stackCopyBytes = c.stackCopyBytes ∧
    (adjustAlloc prev next c).2.tapTweaks = c.tapTweaks ∧
    (adjustAlloc prev next c).2.pubkeyParses = c.pubkeyParses := by
  unfold adjustAlloc alloc free
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem adjustAlloc_nonalloc_calls_eq (prev next : Nat) (c : Cost) :
    (adjustAlloc prev next c).2.sha256Calls = c.sha256Calls ∧
    (adjustAlloc prev next c).2.ripemd160Calls = c.ripemd160Calls ∧
    (adjustAlloc prev next c).2.sha1Calls = c.sha1Calls := by
  unfold adjustAlloc alloc free
  split <;> exact ⟨rfl, rfl, rfl⟩

def CostDeltaLe (delta c c' : Cost) : Prop :=
  c'.curAllocBytes = c.curAllocBytes ∧ Cost.le c' (Cost.add c delta)

theorem costDeltaLe_zero (c : Cost) : CostDeltaLe Cost.zero c c := by
  refine ⟨rfl, ?_⟩
  unfold Cost.le Cost.add Cost.zero
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem costDeltaLe_mono {d1 d2 c c' : Cost} (hd : Cost.le d1 d2) (h : CostDeltaLe d1 c c') :
    CostDeltaLe d2 c c' :=
  ⟨h.1, cost_le_trans h.2 (cost_add_mono (cost_le_refl c) hd)⟩

theorem costDeltaLe_trans {d1 d2 c0 c1 c2 : Cost}
    (h1 : CostDeltaLe d1 c0 c1) (h2 : CostDeltaLe d2 c1 c2) (hd1 : d1.curAllocBytes = 0) :
    CostDeltaLe (Cost.add d1 d2) c0 c2 := by
  have hcur : c2.curAllocBytes = c0.curAllocBytes := h2.1.trans h1.1
  have hle : Cost.le c2 (Cost.add c0 (Cost.add d1 d2)) := by
    have hstep := cost_le_trans h2.2 (cost_add_mono h1.2 (cost_le_refl d2))
    rw [cost_add_assoc] at hstep
    rcases hstep with ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15⟩
    unfold Cost.le Cost.add at *
    dsimp only at *
    refine ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, ?_, ?_⟩
    · omega
    · rw [hd1] at s15 ⊢
      omega
  exact ⟨hcur, hle⟩

theorem costDeltaLe_withTempAlloc {α : Type} {n : Nat} {d : Cost} {m : CostM α} {c : Cost}
    (hdcur : d.curAllocBytes = 0)
    (hm : ∀ s, CostDeltaLe d s (m s).2) :
    CostDeltaLe { d with peakAllocBytes := n + d.peakAllocBytes } c (withTempAlloc n m c).2 := by
  unfold withTempAlloc
  simp only [Bind.bind, Pure.pure, alloc, free]
  let s0 : Cost := { c with curAllocBytes := c.curAllocBytes + n, peakAllocBytes := max c.peakAllocBytes (c.curAllocBytes + n) }
  have h := hm s0
  rcases h with ⟨hcur, hle⟩
  rcases hle with ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15⟩
  dsimp only [Cost.add, s0] at hcur l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 ⊢
  refine ⟨by dsimp only; rw [hcur]; omega, ?_⟩
  unfold Cost.le Cost.add
  dsimp only
  refine ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, by rw [hcur, hdcur]; omega, by omega⟩

theorem costDeltaLe_foldl {α : Type} (step : α → Cost → Cost) (bound : α → Cost)
    (xs : List α) (c : Cost)
    (hcur : ∀ x ∈ xs, (bound x).curAllocBytes = 0)
    (hstep : ∀ x ∈ xs, ∀ s, CostDeltaLe (bound x) s (step x s)) :
    CostDeltaLe (xs.foldl (fun acc x => Cost.add acc (bound x)) Cost.zero) c
      (xs.foldl (fun acc x => step x acc) c) := by
  have hgen : ∀ (l : List α) (initB initC : Cost),
      (∀ x ∈ l, (bound x).curAllocBytes = 0) →
      (∀ x ∈ l, ∀ s, CostDeltaLe (bound x) s (step x s)) →
      initB.curAllocBytes = 0 →
      CostDeltaLe initB c initC →
      CostDeltaLe (l.foldl (fun acc x => Cost.add acc (bound x)) initB) c
        (l.foldl (fun acc x => step x acc) initC) := by
    intro l
    induction l with
    | nil => intro initB initC _ _ _ h; exact h
    | cons x rest ih =>
      intro initB initC hcurL hstepL hinitB hAcc
      simp only [List.foldl_cons]
      have hxCur : (bound x).curAllocBytes = 0 := hcurL x (List.mem_cons_self ..)
      have hxStep : CostDeltaLe (bound x) initC (step x initC) := hstepL x (List.mem_cons_self ..) initC
      have hNext := costDeltaLe_trans hAcc hxStep hinitB
      have hNextCur : (Cost.add initB (bound x)).curAllocBytes = 0 := by
        unfold Cost.add; dsimp only; omega
      exact ih (Cost.add initB (bound x)) (step x initC)
        (fun y hy => hcurL y (List.mem_cons_of_mem x hy))
        (fun y hy => hstepL y (List.mem_cons_of_mem x hy))
        hNextCur hNext
  exact hgen xs Cost.zero c hcur hstep rfl (costDeltaLe_zero c)

end Cost
