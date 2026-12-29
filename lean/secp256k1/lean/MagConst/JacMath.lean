import Modinv.VarAbs
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace MagConst

open Divsteps Modinv

def pstep (s : Sp) : Sp :=
  if 0 < s.d ∧ s.g % 2 = 1 then
    ⟨2 - s.d, s.g, (s.g + s.f) / 2, 2 * s.q, 2 * s.r, s.q + s.u, s.r + s.v⟩
  else if s.g % 2 = 1 then
    ⟨2 + s.d, s.f, (s.g + s.f) / 2, 2 * s.u, 2 * s.v, s.q + s.u, s.r + s.v⟩
  else
    ⟨2 + s.d, s.f, s.g / 2, 2 * s.u, 2 * s.v, s.q, s.r⟩

def b8 (x : Int) : Bool := decide (x % 8 = 3 ∨ x % 8 = 5)

def b4 (x y : Int) : Bool := decide (x % 4 = 3 ∧ y % 4 = 3)

structure PS where
  s : Sp
  j : Bool

def pjs (t : PS) : PS :=
  if 0 < t.s.d ∧ t.s.g % 2 = 1 then ⟨pstep t.s, xor (xor t.j (b4 t.s.f t.s.g)) (b8 t.s.g)⟩
  else ⟨pstep t.s, xor t.j (b8 t.s.f)⟩

def pstate (eta F G : Int) (j : Bool) (n : Nat) : PS := iter pjs n ⟨vinit eta F G, j⟩

def swapP (S : Sp) : Sp := ⟨-S.d, S.g, S.f, S.q, S.r, S.u, S.v⟩

theorem plazy : ∀ (z k : Nat) (S : Sp) (w : Int) (j : Bool), 0 ≤ w → w < 2 ^ k → k ≤ z → S.f % 2 = 1 →
    (k = 0 ∨ S.d + 2 * k ≤ 2) → (2 : Int) ^ z ∣ S.g + w * S.f →
    iter pjs z ⟨S, j⟩ = ⟨⟨S.d + 2 * z, S.f, (S.g + w * S.f) / 2 ^ z, 2 ^ z * S.u, 2 ^ z * S.v,
      S.q + w * S.u, S.r + w * S.v⟩, xor j (decide (z % 2 = 1) && b8 S.f)⟩ := by
  intro z
  induction z with
  | zero =>
    intro k S w j hw0 hw hk _ _ _
    have : k = 0 := by omega
    subst this
    have : w = 0 := by simp at hw; omega
    subst this
    rcases S with ⟨d, f, g, u, v, q, r⟩
    simp [iter]
  | succ z ih =>
    intro k S w j hw0 hw hk hf hkd hdv
    rw [iter_succ']
    have hP : (0 : Int) < 2 ^ z := Int.pow_pos (by decide)
    have hP2 : (2 : Int) ^ (z + 1) = 2 * 2 ^ z := by rw [Int.pow_succ]; omega
    rw [hP2] at hdv
    obtain ⟨c, hc⟩ := hdv
    rw [Int.mul_assoc] at hc
    rcases S with ⟨d, f, g, u, v, q, r⟩
    simp only at hf hkd hc ⊢
    have hjx : ∀ b : Bool, xor (xor j b) (decide (z % 2 = 1) && b) = xor j (decide ((z + 1) % 2 = 1) && b) := by
      intro b
      cases b <;> cases j <;> by_cases hz : z % 2 = 1 <;> simp [hz] <;> omega
    by_cases hg : g % 2 = 1
    · have hwo : w % 2 = 1 := by
        have : (g + w * f) % 2 = 0 := by rw [hc]; exact Int.mul_emod_right _ _
        rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h | h
        · have : (w * f) % 2 = 0 := by rw [Int.mul_emod, h]; simp
          omega
        · exact h
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hw; omega
        · exact h
      have hd : d ≤ 0 := by omega
      have e1 : pjs ⟨⟨d, f, g, u, v, q, r⟩, j⟩ = ⟨⟨2 + d, f, (g + f) / 2, 2 * u, 2 * v, q + u, r + v⟩, xor j (b8 f)⟩ := by
        unfold pjs pstep
        simp only [hg, and_true, show ¬ (0 < d) by omega, ite_false, ite_true]
      rw [e1]
      have hk2 : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
        rw [← Int.pow_succ', show k - 1 + 1 = k by omega]
      have hw' : (w - 1) / 2 < 2 ^ (k - 1) := by omega
      have hgf : (g + f) / 2 + (w - 1) / 2 * f = 2 ^ z * c := by
        have e : w = 2 * ((w - 1) / 2) + 1 := by omega
        have e2 : g + f = 2 * ((g + f) / 2) := by omega
        generalize (w - 1) / 2 = w' at *
        generalize (g + f) / 2 = h at *
        subst e
        grind
      have := ih (k - 1) ⟨2 + d, f, (g + f) / 2, 2 * u, 2 * v, q + u, r + v⟩ ((w - 1) / 2) (xor j (b8 f)) (by omega) hw'
        (by omega) hf (Or.inr (by simp only; omega)) ⟨c, hgf⟩
      rw [this]
      simp only [PS.mk.injEq, Sp.mk.injEq, true_and]
      refine ⟨?_, hjx _⟩
      have e : w = 2 * ((w - 1) / 2) + 1 := by omega
      generalize (w - 1) / 2 = w' at *
      subst e
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgf, Int.mul_ediv_cancel_left _ (by omega), hc, hP2, ← Int.mul_assoc,
          Int.mul_ediv_cancel_left _ (by omega)]
      · rw [hP2]; grind
      · rw [hP2]; grind
      · grind
      · grind
    · have hwe : w % 2 = 0 := by
        have : (g + w * f) % 2 = 0 := by rw [hc]; exact Int.mul_emod_right _ _
        rcases (by omega : w % 2 = 0 ∨ w % 2 = 1) with h | h
        · exact h
        · have : (w * f) % 2 = 1 := by rw [Int.mul_emod, h, hf]; decide
          omega
      have e1 : pjs ⟨⟨d, f, g, u, v, q, r⟩, j⟩ = ⟨⟨2 + d, f, g / 2, 2 * u, 2 * v, q, r⟩, xor j (b8 f)⟩ := by
        unfold pjs pstep
        simp only [hg, and_false, ite_false]
      rw [e1]
      have hgf : g / 2 + w / 2 * f = 2 ^ z * c := by
        have e : w = 2 * (w / 2) := by omega
        have e2 : g = 2 * (g / 2) := by omega
        generalize w / 2 = w' at *
        generalize g / 2 = h at *
        subst e e2
        grind
      have hk' : w / 2 < 2 ^ (k - 1) ∧ (k - 1 = 0 ∨ 2 + d + 2 * ((k - 1 : Nat) : Int) ≤ 2) := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hw; refine ⟨by simp; omega, Or.inl rfl⟩
        · have hk2 : (2 : Int) ^ k = 2 * 2 ^ (k - 1) := by
            rw [← Int.pow_succ', show k - 1 + 1 = k by omega]
          refine ⟨by omega, Or.inr (by omega)⟩
      have := ih (k - 1) ⟨2 + d, f, g / 2, 2 * u, 2 * v, q, r⟩ (w / 2) (xor j (b8 f)) (by omega) hk'.1 (by omega) hf
        hk'.2 ⟨c, hgf⟩
      rw [this]
      simp only [PS.mk.injEq, Sp.mk.injEq, true_and]
      refine ⟨?_, hjx _⟩
      have e : w = 2 * (w / 2) := by omega
      generalize w / 2 = w' at *
      subst e
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hgf, Int.mul_ediv_cancel_left _ (by omega), hc, hP2, ← Int.mul_assoc,
          Int.mul_ediv_cancel_left _ (by omega)]
      · rw [hP2]; grind
      · rw [hP2]; grind
      · grind
      · grind

theorem b4_comm (x y : Int) : b4 x y = b4 y x := by
  unfold b4; simp only [decide_eq_decide]; constructor <;> intro h <;> exact ⟨h.2, h.1⟩

theorem pswap_step (S : Sp) (j : Bool) (hd : 0 < S.d) (hf : S.f % 2 = 1) (hg : S.g % 2 = 1) :
    pjs ⟨swapP S, xor j (b4 S.f S.g)⟩ = pjs ⟨S, j⟩ := by
  rcases S with ⟨d, f, g, u, v, q, r⟩
  simp only [swapP] at *
  have c1 : ¬ (0 < -d ∧ f % 2 = 1) := by omega
  have c2 : (0 < d ∧ g % 2 = 1) := ⟨hd, hg⟩
  unfold pjs pstep
  simp only []
  rw [ite_eq_right c1, ite_eq_right c1, ite_eq_left hf, ite_eq_left c2, ite_eq_left c2]
  simp only [PS.mk.injEq, Sp.mk.injEq]
  refine ⟨⟨by omega, trivial, by omega, trivial, trivial, by omega, by omega⟩, ?_⟩
  trivial

theorem pswap_iter (S : Sp) (j : Bool) (hd : 0 < S.d) (hf : S.f % 2 = 1) (hg : S.g % 2 = 1) (z : Nat) (hz : 1 ≤ z) :
    iter pjs z ⟨swapP S, xor j (b4 S.f S.g)⟩ = iter pjs z ⟨S, j⟩ := by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 1 := ⟨z - 1, by omega⟩
  rw [iter_succ', iter_succ', pswap_step S j hd hf hg]

theorem pd_step (t : PS) : (0 < t.s.d ∧ (pjs t).s.d = 2 - t.s.d) ∨ (pjs t).s.d = 2 + t.s.d := by
  unfold pjs
  by_cases h : 0 < t.s.d ∧ t.s.g % 2 = 1
  · rw [ite_eq_left h]
    left
    refine ⟨h.1, ?_⟩
    unfold pstep
    rw [ite_eq_left h]
  · rw [ite_eq_right h]
    right
    unfold pstep
    rw [ite_eq_right h]
    split <;> rfl

theorem pd_bound (eta F G : Int) (j : Bool) : ∀ n : Nat, (pstate eta F G j n).s.d % 2 = 0 ∧
    -(2 * eta.natAbs + 2 * n : Int) ≤ (pstate eta F G j n).s.d ∧ (pstate eta F G j n).s.d ≤ 2 * eta.natAbs + 2 * n := by
  intro n
  induction n with
  | zero => simp only [pstate, iter, vinit]; omega
  | succ n ih =>
    simp only [pstate, iter] at *
    rcases pd_step (iter pjs n ⟨vinit eta F G, j⟩) with h | h <;> omega

structure PInv (k : Nat) (F G M : Int) (t : PS) : Prop where
  fodd : t.s.f % 2 = 1
  fg : t.s.u * F + t.s.v * G = 2 ^ k * t.s.f
  gg : t.s.q * F + t.s.r * G = 2 ^ k * t.s.g
  det : t.s.u * t.s.r - t.s.v * t.s.q = 2 ^ k ∨ t.s.u * t.s.r - t.s.v * t.s.q = -2 ^ k
  u0 : 0 ≤ t.s.u
  v0 : 0 ≤ t.s.v
  q0 : 0 ≤ t.s.q
  r0 : 0 ≤ t.s.r
  uv : t.s.u + t.s.v ≤ 2 ^ k
  qr : t.s.q + t.s.r ≤ 2 ^ k
  fpos : 0 < t.s.f
  fle : t.s.f ≤ M
  gpos : 0 < t.s.g
  glt : t.s.g < M

theorem pinv_step {k : Nat} {F G M : Int} {t : PS} (h : PInv k F G M t) : PInv (k + 1) F G M (pjs t) := by
  obtain ⟨hf, h1, h2, h3, hu, hv, hq, hr, a1, a2, fp, fl, gp, gl⟩ := h
  rcases t with ⟨⟨d, f, g, u, v, q, r⟩, j⟩
  simp only at *
  have hp : (2 : Int) ^ (k + 1) = 2 * 2 ^ k := by rw [Int.pow_succ]; omega
  have hP : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)
  unfold pjs pstep
  by_cases hc : 0 < d ∧ g % 2 = 1
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hw : g + f = 2 * ((g + f) / 2) := by omega
    generalize (g + f) / 2 = w at *
    constructor <;> dsimp only <;> (try rw [hp])
    · omega
    · linear_combination 2 * h2
    · linear_combination h1 + h2 + 2 ^ k * hw
    · rcases h3 with e | e
      · right; linear_combination (-2) * e
      · left; linear_combination (-2) * e
    all_goals omega
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hc2 : g % 2 = 1
    · rw [ite_eq_left hc2]
      have hw : g + f = 2 * ((g + f) / 2) := by omega
      generalize (g + f) / 2 = w at *
      constructor <;> dsimp only <;> (try rw [hp])
      · omega
      · linear_combination 2 * h1
      · linear_combination h1 + h2 + 2 ^ k * hw
      · rcases h3 with e | e
        · left; linear_combination 2 * e
        · right; linear_combination 2 * e
      all_goals omega
    · rw [ite_eq_right hc2]
      have hw : g = 2 * (g / 2) := by omega
      generalize g / 2 = w at *
      constructor <;> dsimp only <;> (try rw [hp])
      · omega
      · linear_combination 2 * h1
      · linear_combination h2 + 2 ^ k * hw
      · rcases h3 with e | e
        · left; linear_combination 2 * e
        · right; linear_combination 2 * e
      all_goals omega

def sgn (b : Bool) : ℤ := if b then -1 else 1

theorem sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

theorem chi8_eq (f : ℕ) (hf : f % 2 = 1) : ZMod.χ₈ (f : ZMod 8) = sgn (b8 (f : ℤ)) := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight f, ite_eq_right (by omega)]
  unfold sgn b8
  have h8 : f % 8 = 1 ∨ f % 8 = 3 ∨ f % 8 = 5 ∨ f % 8 = 7 := by omega
  rcases h8 with h | h | h | h <;> simp [h] <;> omega

theorem jac_two (f : ℕ) (hf : f % 2 = 1) : jacobiSym 2 f = sgn (b8 (f : ℤ)) := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr hf), chi8_eq f hf]

theorem jac_half (a : ℤ) (f : ℕ) (hf : f % 2 = 1) (ha : a % 2 = 0) :
    jacobiSym a f = sgn (b8 (f : ℤ)) * jacobiSym (a / 2) f := by
  have e : a = 2 * (a / 2) := by omega
  conv_lhs => rw [e]
  rw [jacobiSym.mul_left, jac_two f hf]

theorem jac_add (a : ℤ) (f : ℕ) : jacobiSym (a + f) f = jacobiSym a f := by
  rw [jacobiSym.mod_left, Int.add_emod_right, ← jacobiSym.mod_left]

theorem jac_recip (f g : ℕ) (hf : f % 2 = 1) (hg : g % 2 = 1) :
    jacobiSym (g : ℤ) f = sgn (b4 (f : ℤ) (g : ℤ)) * jacobiSym (f : ℤ) g := by
  rw [jacobiSym.quadratic_reciprocity' (Nat.odd_iff.mpr hg) (Nat.odd_iff.mpr hf),
    qrSign.neg_one_pow (Nat.odd_iff.mpr hf) (Nat.odd_iff.mpr hg)]
  congr 1
  unfold sgn b4
  rcases (by omega : f % 4 = 1 ∨ f % 4 = 3) with h1 | h1 <;> rcases (by omega : g % 4 = 1 ∨ g % 4 = 3) with h2 | h2
  · have : f / 2 % 2 = 0 := by omega
    rw [Even.neg_one_pow (Nat.even_mul.mpr (Or.inl (Nat.even_iff.mpr this)))]
    simp; omega
  · have : f / 2 % 2 = 0 := by omega
    rw [Even.neg_one_pow (Nat.even_mul.mpr (Or.inl (Nat.even_iff.mpr this)))]
    simp; omega
  · have : g / 2 % 2 = 0 := by omega
    rw [Even.neg_one_pow (Nat.even_mul.mpr (Or.inr (Nat.even_iff.mpr this)))]
    simp; omega
  · have h3 : f / 2 % 2 = 1 := by omega
    have h4 : g / 2 % 2 = 1 := by omega
    rw [Odd.neg_one_pow (Nat.odd_mul.mpr ⟨Nat.odd_iff.mpr h3, Nat.odd_iff.mpr h4⟩)]
    simp; omega

def JV (t : PS) : ℤ := jacobiSym t.s.g t.s.f.toNat * sgn t.j

theorem jv_step (t : PS) (hf : t.s.f % 2 = 1) (hfp : 0 < t.s.f) (hgp : 0 < t.s.g) : JV (pjs t) = JV t := by
  rcases t with ⟨⟨d, f, g, u, v, q, r⟩, j⟩
  simp only at hf hfp hgp
  obtain ⟨fn, rfl⟩ : ∃ fn : ℕ, f = fn := ⟨f.toNat, by omega⟩
  obtain ⟨gn, rfl⟩ : ∃ gn : ℕ, g = gn := ⟨g.toNat, by omega⟩
  have hfn : fn % 2 = 1 := by omega
  unfold JV pjs pstep
  split
  · rename_i hc
    simp only at hc
    simp only
    have hgn : gn % 2 = 1 := by omega
    simp only [Int.toNat_natCast, sgn_xor]
    rw [show ((gn : ℤ) + (fn : ℤ)) / 2 = ((fn + gn : ℕ) : ℤ) / 2 by push_cast; ring_nf]
    have e1 := jac_recip fn gn hfn hgn
    have e2 := jac_half (((fn + gn : ℕ) : ℤ)) gn hgn (by push_cast; omega)
    push_cast at e2
    rw [jac_add] at e2
    rw [e1, e2]
    push_cast
    ring
  · rename_i hc
    simp only at hc
    simp only
    split
    · rename_i hc2
      simp only [Int.toNat_natCast, sgn_xor]
      have e2 := jac_half ((gn : ℤ) + (fn : ℤ)) fn hfn (by omega)
      rw [jac_add] at e2
      rw [e2]
      ring
    · rename_i hc2
      simp only [Int.toNat_natCast, sgn_xor]
      have e2 := jac_half (gn : ℤ) fn hfn (by omega)
      rw [e2]
      ring

end MagConst
