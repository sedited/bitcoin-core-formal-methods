import Converge.Renew

namespace Converge

def tchk (r : Nat) (a b : Int) (Es Et : List Edge) (j : Nat) (c : Int) : Bool :=
  walk 0 (2 ^ (2 * j + r - j)) (-(2 ^ j)) (1 + 2 * c) (b ^ (2 * j + r)) (2 ^ (2 * j + r) * a ^ (2 * j + r)) true Et
    (Es ++ Es ++ Es)

def ichk (Es Et : List Edge) : Bool := walk 1 0 0 1 1 1 true Et (Es ++ Es ++ Es)

theorem ichk_sound {Es Et : List Edge} (h : ichk Es Et = true) : Incl Es Et 1 0 0 1 1 1 := incl_of_walk h

namespace Fam

variable {F : Fam}

theorem holds_conv {Et : List Edge} {j : Nat} {c X Y s : Int}
    (h : Holds Et (F.b ^ (2 * j + F.r) * (0 * X + 2 ^ (2 * j + F.r - j) * Y))
      (F.b ^ (2 * j + F.r) * (-(2 ^ j) * X + (1 + 2 * c) * Y)) (s * (2 ^ (2 * j + F.r) * F.a ^ (2 * j + F.r)))) :
    Holds Et (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)) (F.b ^ F.L j * ((1 + 2 * c) * Y - 2 ^ j * X))
      (s * (2 ^ F.L j * F.a ^ F.L j)) := by
  intro t ht
  have := h t ht
  simp only [L]
  linarith

theorem trans_of_tchk {p j : Nat} {c : Int} {Es Et : List Edge} (hp : F.E p = Es)
    (hq : F.E ((p + F.L j) % F.per) = Et) (h : tchk F.r F.a F.b Es Et j c = true) : F.TransOK p j c := by
  intro X Y s hs hS
  rw [hq]
  rw [hp] at hS
  exact holds_conv (incl_of_walk h X Y s hs.le hS)

theorem trans_coarse (ha : 0 < F.a) {p j : Nat} {c : Int} {Es Et O I : List Edge} (hp : F.E p = Es)
    (hq : F.E ((p + F.L j) % F.per) = Et) (hU : Incl Es O 1 0 0 1 1 1) (hI : Incl I Et 1 0 0 1 1 1)
    (h : tchk F.r F.a F.b O I j c = true) : F.TransOK p j c := by
  intro X Y s hs hS
  rw [hp] at hS
  rw [hq]
  have hO := incl_id hU hs.le hS
  have hK : (0 : Int) ≤ s * (2 ^ (2 * j + F.r) * F.a ^ (2 * j + F.r)) :=
    Int.mul_nonneg hs.le (Int.mul_nonneg (Int.pow_nonneg (by decide)) (Int.pow_nonneg ha.le))
  exact holds_conv (incl_id hI hK (incl_of_walk h X Y s hs.le hO))

theorem trans_affine {p j : Nat} {C : Int} (h0 : F.TransOK p j 0) (hC : F.TransOK p j C) {c : Int}
    (hc0 : 0 ≤ c) (hc1 : c ≤ C) : F.TransOK p j c := by
  intro X Y s hs hS t ht
  have a0 := h0 X Y s hs hS t ht
  have aC := hC X Y s hs hS t ht
  set D := 2 * t.2.1 * F.b ^ F.L j * Y
  have e0 : t.1 * (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)) + t.2.1 * (F.b ^ F.L j * ((1 + 2 * c) * Y - 2 ^ j * X)) =
      t.1 * (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)) + t.2.1 * (F.b ^ F.L j * ((1 + 2 * 0) * Y - 2 ^ j * X)) + c * D := by
    simp only [D]; ring
  have eC : t.1 * (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)) + t.2.1 * (F.b ^ F.L j * ((1 + 2 * C) * Y - 2 ^ j * X)) =
      t.1 * (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)) + t.2.1 * (F.b ^ F.L j * ((1 + 2 * 0) * Y - 2 ^ j * X)) + C * D := by
    simp only [D]; ring
  rw [e0]
  rw [eC] at aC
  rcases le_or_gt 0 D with hD | hD
  · have : c * D ≤ C * D := Int.mul_le_mul_of_nonneg_right hc1 hD
    linarith
  · have : c * D ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hc0 hD.le
    linarith

end Fam

def boxE (BX BY : Int) : List Edge := [(1, 0, BX), (0, 1, BY), (-1, 0, BX), (0, -1, BY)]

theorem holds_box {BX BY X Y s : Int} (h : Holds (boxE BX BY) X Y s) :
    X ≤ s * BX ∧ -X ≤ s * BX ∧ Y ≤ s * BY ∧ -Y ≤ s * BY := by
  have h1 := h _ (by simp [boxE] : ((1 : Int), (0 : Int), BX) ∈ boxE BX BY)
  have h2 := h _ (by simp [boxE] : ((0 : Int), (1 : Int), BY) ∈ boxE BX BY)
  have h3 := h _ (by simp [boxE] : ((-1 : Int), (0 : Int), BX) ∈ boxE BX BY)
  have h4 := h _ (by simp [boxE] : ((0 : Int), (-1 : Int), BY) ∈ boxE BX BY)
  simp only at h1 h2 h3 h4
  omega

def iabs (z : Int) : Int := if nn z then z else Int.neg z

theorem iabs_eq (z : Int) : iabs z = |z| := by
  unfold iabs
  split
  · rename_i h; rw [nn_iff] at h; exact (abs_of_nonneg h).symm
  · rename_i h
    rw [nn_iff] at h
    rw [abs_of_neg (by omega)]
    rfl

def innerOK (bx by_ : Int) (E : List Edge) : Bool :=
  E.all fun t => nn (Int.sub t.2.2 (Int.add (Int.mul (iabs t.1) bx) (Int.mul (iabs t.2.1) by_)))

theorem inner_sound {bx by_ : Int} {E : List Edge} (h : innerOK bx by_ E = true) {X Y s : Int}
    (hX : |X| ≤ s * bx) (hY : |Y| ≤ s * by_) (hs : 0 ≤ s) : Holds E X Y s := by
  intro t ht
  simp only [innerOK, List.all_eq_true] at h
  have h1 := h t ht
  rw [nn_iff] at h1
  change 0 ≤ t.2.2 - (iabs t.1 * bx + iabs t.2.1 * by_) at h1
  rw [iabs_eq, iabs_eq] at h1
  have a1 : t.1 * X ≤ |t.1| * (s * bx) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact Int.mul_le_mul_of_nonneg_left hX (abs_nonneg _))
  have a2 : t.2.1 * Y ≤ |t.2.1| * (s * by_) :=
    le_trans (le_abs_self _) (by rw [abs_mul]; exact Int.mul_le_mul_of_nonneg_left hY (abs_nonneg _))
  have a3 : s * (|t.1| * bx + |t.2.1| * by_) ≤ s * t.2.2 := Int.mul_le_mul_of_nonneg_left (by omega) hs
  linarith

def startOK (b M : Int) (E : List Edge) : Bool :=
  E.all fun t => nn (Int.sub (Int.mul M t.2.2) (Int.add (Int.mul t.1 (Int.mul b M)) (Int.mul t.2.1 (Int.mul b 0)))) &&
    nn (Int.sub (Int.mul M t.2.2) (Int.add (Int.mul t.1 (Int.mul b M)) (Int.mul t.2.1 (Int.mul b (Int.sub M 1)))))

theorem start_sound {b M : Int} {E : List Edge} (h : startOK b M E = true) (hb : 0 ≤ b) {x : Int} (hx0 : 0 ≤ x)
    (hx1 : x ≤ M - 1) : Holds E (b * M) (b * x) M := by
  intro t ht
  simp only [startOK, List.all_eq_true, Bool.and_eq_true, nn_iff] at h
  obtain ⟨h1, h2⟩ := h t ht
  change 0 ≤ M * t.2.2 - (t.1 * (b * M) + t.2.1 * (b * 0)) at h1
  change 0 ≤ M * t.2.2 - (t.1 * (b * M) + t.2.1 * (b * (M - 1))) at h2
  rcases le_or_gt 0 t.2.1 with ht2 | ht2
  · have : t.2.1 * (b * x) ≤ t.2.1 * (b * (M - 1)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hx1 hb) ht2
    linarith
  · have : t.2.1 * (b * x) ≤ t.2.1 * (b * 0) :=
      Int.mul_le_mul_of_nonpos_left ht2.le (Int.mul_le_mul_of_nonneg_left hx0 hb)
    linarith

def finN (B r per M a b : Nat) (Y : Nat → Nat) (k : Nat) : Bool :=
  decide (M * a ^ k * Y (k % per) < b ^ (k + 1) * 2 ^ Fam.tB r (B - k))

def finAll (B r per M a b : Nat) (Y : Nat → Nat) : Nat → Bool
  | 0 => finN B r per M a b Y 0
  | k + 1 => finN B r per M a b Y (k + 1) && finAll B r per M a b Y k

theorem fin_sound {B r per M a b : Nat} {Y : Nat → Nat} :
    ∀ n, finAll B r per M a b Y n = true → ∀ k ≤ n,
      (M : Int) * (a : Int) ^ k * (Y (k % per) : Int) < (b : Int) ^ (k + 1) * 2 ^ Fam.tB r (B - k) := by
  intro n
  induction n with
  | zero =>
    intro h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [finAll, finN, decide_eq_true_eq] at h
    exact_mod_cast h
  | succ n ih =>
    intro h k hk
    simp only [finAll, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge k (n + 1) with hk' | hk'
    · exact ih h.2 k (by omega)
    · have hk0 : k = n + 1 := by omega
      subst hk0
      have := h.1
      simp only [finN, decide_eq_true_eq] at this
      exact_mod_cast this

def marker : List Edge := [(0, 0, -1)]

theorem marker_false {x y s : Int} (hs : 0 < s) (h : Holds marker x y s) : False := by
  have := h _ (by simp [marker] : ((0 : Int), (0 : Int), (-1 : Int)) ∈ marker)
  simp only at this
  omega

namespace Fam

variable {F : Fam}

structure TailHyp (F : Fam) (J : Nat) (BX BY bx by_ : Int) : Prop where
  a : 0 < F.a
  b : 0 < F.b
  r : 1 ≤ F.r
  bx0 : 0 ≤ BX
  by0 : 0 ≤ BY
  c1 : F.b ^ F.L J * BY ≤ 2 ^ J * F.a ^ F.L J * bx
  c2 : F.b ^ F.L J * (2 ^ (F.m J + 1) * BY + 2 ^ J * BX) ≤ 2 ^ F.L J * F.a ^ F.L J * by_
  ab : F.b ^ 2 ≤ 2 * F.a ^ 2

theorem tail_conds {J : Nat} {BX BY bx by_ : Int} (T : TailHyp F J BX BY bx by_) :
    ∀ n, F.b ^ F.L (J + n) * BY ≤ 2 ^ (J + n) * F.a ^ F.L (J + n) * bx ∧
      F.b ^ F.L (J + n) * (2 ^ (F.m (J + n) + 1) * BY + 2 ^ (J + n) * BX) ≤
        2 ^ F.L (J + n) * F.a ^ F.L (J + n) * by_ := by
  intro n
  induction n with
  | zero => exact ⟨T.c1, T.c2⟩
  | succ n ih =>
    have hL : F.L (J + (n + 1)) = F.L (J + n) + 2 := by simp only [L]; omega
    have hm : F.m (J + (n + 1)) = F.m (J + n) + 1 := by simp only [m]; have := T.r; omega
    rw [hL, hm, show J + (n + 1) = J + n + 1 by omega]
    obtain ⟨i1, i2⟩ := ih
    have hb2 : (0 : Int) ≤ F.b ^ 2 := by positivity
    have ha : (0 : Int) ≤ F.a ^ F.L (J + n) := Int.pow_nonneg T.a.le
    have h2 : (0 : Int) ≤ 2 ^ (J + n) := by positivity
    have h2L : (0 : Int) ≤ 2 ^ F.L (J + n) := by positivity
    constructor
    · have s1 : F.b ^ 2 * (F.b ^ F.L (J + n) * BY) ≤ F.b ^ 2 * (2 ^ (J + n) * F.a ^ F.L (J + n) * bx) :=
        Int.mul_le_mul_of_nonneg_left i1 hb2
      have hbx : 0 ≤ 2 ^ (J + n) * F.a ^ F.L (J + n) * bx :=
        le_trans (Int.mul_nonneg (Int.pow_nonneg T.b.le) T.by0) i1
      have s2 : F.b ^ 2 * (2 ^ (J + n) * F.a ^ F.L (J + n) * bx) ≤
          2 * F.a ^ 2 * (2 ^ (J + n) * F.a ^ F.L (J + n) * bx) := Int.mul_le_mul_of_nonneg_right T.ab hbx
      calc F.b ^ (F.L (J + n) + 2) * BY = F.b ^ 2 * (F.b ^ F.L (J + n) * BY) := by ring
        _ ≤ 2 * F.a ^ 2 * (2 ^ (J + n) * F.a ^ F.L (J + n) * bx) := le_trans s1 s2
        _ = 2 ^ (J + n + 1) * F.a ^ (F.L (J + n) + 2) * bx := by ring
    · have s1 := Int.mul_le_mul_of_nonneg_left i2 (show (0 : Int) ≤ 2 * F.b ^ 2 by positivity)
      have hby : 0 ≤ 2 ^ F.L (J + n) * F.a ^ F.L (J + n) * by_ := le_trans (Int.mul_nonneg
        (Int.pow_nonneg T.b.le) (Int.add_nonneg (Int.mul_nonneg (by positivity) T.by0)
          (Int.mul_nonneg (by positivity) T.bx0))) i2
      have s2 : 2 * F.b ^ 2 * (2 ^ F.L (J + n) * F.a ^ F.L (J + n) * by_) ≤
          2 * (2 * F.a ^ 2) * (2 ^ F.L (J + n) * F.a ^ F.L (J + n) * by_) :=
        Int.mul_le_mul_of_nonneg_right (by linarith [T.ab]) hby
      calc F.b ^ (F.L (J + n) + 2) * (2 ^ (F.m (J + n) + 1 + 1) * BY + 2 ^ (J + n + 1) * BX)
          = 2 * F.b ^ 2 * (F.b ^ F.L (J + n) * (2 ^ (F.m (J + n) + 1) * BY + 2 ^ (J + n) * BX)) := by ring
        _ ≤ 2 * (2 * F.a ^ 2) * (2 ^ F.L (J + n) * F.a ^ F.L (J + n) * by_) := le_trans s1 s2
        _ = 2 ^ (F.L (J + n) + 2) * F.a ^ (F.L (J + n) + 2) * by_ := by ring

theorem trans_tail {J : Nat} {BX BY bx by_ : Int} (T : TailHyp F J BX BY bx by_) {p j : Nat} {c : Int}
    (hj : J ≤ j) (hout : Incl (F.E p) (boxE BX BY) 1 0 0 1 1 1)
    (hin : innerOK bx by_ (F.E ((p + F.L j) % F.per)) = true) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ F.m j) :
    F.TransOK p j c := by
  obtain ⟨c1, c2⟩ := tail_conds T (j - J)
  rw [show J + (j - J) = j by omega] at c1 c2
  intro X Y s hs hS
  obtain ⟨x1, x2, y1, y2⟩ := holds_box (incl_id hout hs.le hS)
  have hbL : (0 : Int) < F.b ^ F.L j := Int.pow_pos T.b
  have haL : (0 : Int) < F.a ^ F.L j := Int.pow_pos T.a
  have hLj : F.L j = (F.L j - j) + j := by simp only [L]; omega
  have hp2 : (2 : Int) ^ F.L j = 2 ^ (F.L j - j) * 2 ^ j := by rw [← pow_add, ← hLj]
  have hm1 : (2 : Int) ^ (F.m j + 1) = 2 * 2 ^ F.m j := by rw [pow_succ]; ring
  have hc2 : 1 + 2 * c ≤ 2 ^ (F.m j + 1) := by rw [hm1]; omega
  have hpj : (0 : Int) < 2 ^ (F.L j - j) := by positivity
  have hpj' : (0 : Int) < 2 ^ j := by positivity
  apply inner_sound hin _ _ (by positivity)
  · rw [abs_le]
    have hYa : |Y| ≤ s * BY := abs_le.mpr ⟨by linarith, by linarith⟩
    have k1 : F.b ^ F.L j * (2 ^ (F.L j - j) * |Y|) ≤ F.b ^ F.L j * (2 ^ (F.L j - j) * (s * BY)) :=
      Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left hYa hpj.le) hbL.le
    have k2 : s * 2 ^ (F.L j - j) * (F.b ^ F.L j * BY) ≤ s * 2 ^ (F.L j - j) * (2 ^ j * F.a ^ F.L j * bx) :=
      Int.mul_le_mul_of_nonneg_left c1 (by positivity)
    have k3 : F.b ^ F.L j * (2 ^ (F.L j - j) * |Y|) ≤ s * (2 ^ F.L j * F.a ^ F.L j) * bx := by
      rw [hp2]; nlinarith
    have k4 : |F.b ^ F.L j * (2 ^ (F.L j - j) * Y)| = F.b ^ F.L j * (2 ^ (F.L j - j) * |Y|) := by
      rw [abs_mul, abs_mul, abs_of_pos hbL, abs_of_pos hpj]
    constructor
    · have := neg_abs_le (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)); rw [k4] at this; linarith
    · have := le_abs_self (F.b ^ F.L j * (2 ^ (F.L j - j) * Y)); rw [k4] at this; linarith
  · have hYa : |Y| ≤ s * BY := abs_le.mpr ⟨by linarith, by linarith⟩
    have hXa : |X| ≤ s * BX := abs_le.mpr ⟨by linarith, by linarith⟩
    have hq : |(1 + 2 * c) * Y - 2 ^ j * X| ≤ 2 ^ (F.m j + 1) * (s * BY) + 2 ^ j * (s * BX) := by
      calc |(1 + 2 * c) * Y - 2 ^ j * X| ≤ |(1 + 2 * c) * Y| + |2 ^ j * X| := abs_sub _ _
        _ = (1 + 2 * c) * |Y| + 2 ^ j * |X| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by omega : (0 : Int) ≤ 1 + 2 * c), abs_of_pos hpj']
        _ ≤ 2 ^ (F.m j + 1) * (s * BY) + 2 ^ j * (s * BX) := by
          have e1 : (1 + 2 * c) * |Y| ≤ 2 ^ (F.m j + 1) * (s * BY) :=
            Int.mul_le_mul hc2 hYa (abs_nonneg _) (by positivity)
          have e2 : 2 ^ j * |X| ≤ 2 ^ j * (s * BX) := Int.mul_le_mul_of_nonneg_left hXa hpj'.le
          linarith
    have k1 : F.b ^ F.L j * |(1 + 2 * c) * Y - 2 ^ j * X| ≤
        s * (F.b ^ F.L j * (2 ^ (F.m j + 1) * BY + 2 ^ j * BX)) := by
      have := Int.mul_le_mul_of_nonneg_left hq hbL.le
      linarith [this]
    have k2 : s * (F.b ^ F.L j * (2 ^ (F.m j + 1) * BY + 2 ^ j * BX)) ≤
        s * (2 ^ F.L j * F.a ^ F.L j * by_) := Int.mul_le_mul_of_nonneg_left c2 hs.le
    rw [abs_mul, abs_of_pos hbL]
    linarith

end Fam

end Converge
