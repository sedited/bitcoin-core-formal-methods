import Modinv.VarFg

namespace Modinv

open Divsteps

def BL (len : Int) : Int := 2 ^ (62 * len.toNat)

macro "lcases" : tactic => `(tactic| (rcases (by omega : _ = (1 : Int) ∨ _ = (2 : Int) ∨ _ = (3 : Int) ∨ _ = (4 : Int) ∨ _ = (5 : Int)) with h | h | h | h | h))

theorem len_cases {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) : len = 1 ∨ len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5 := by omega

macro "lsimp" : tactic => `(tactic| simp only [valL, NormL, LimbsC, LC, N62, BL, Int.reduceLT, Int.reduceSub, Int.reduceToNat,
  Nat.reduceMul, ite_true, ite_false, true_implies, false_implies, Int.add_zero, true_and, and_true, Int.zero_add] at *)

theorem valL_v0 {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) : ∃ R, valL len x = x.v0.toInt + 2 ^ 62 * R := by
  refine ⟨(valL len x - x.v0.toInt) / 2 ^ 62, ?_⟩
  rcases len_cases hl with rfl | rfl | rfl | rfl | rfl <;> lsimp <;> omega

theorem toU64_cong {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) :
    (2 : Int) ^ 62 ∣ (x.v0.toUInt64.toNat : Int) - valL len x := by
  obtain ⟨R, hR⟩ := valL_v0 hl x
  rw [toNat_toUInt64, hR]
  exact ⟨-(x.v0.toInt / 2 ^ 64) * 4 - R, by omega⟩

theorem limbsC_of_norm {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) (hn : NormL len x)
    (hb : -BL len ≤ valL len x ∧ valL len x ≤ BL len) : LimbsC len x := by
  rcases len_cases hl with rfl | rfl | rfl | rfl | rfl <;> lsimp <;> omega

theorem limbsC_of_limbs (x : S62) (h : Limbs x) : LimbsC 5 x ∧ valL 5 x = val x := by
  simp only [Limbs, L62] at h
  refine ⟨?_, ?_⟩
  · lsimp; omega
  · simp only [valL, val]; lsimp

theorem zero_iff {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) (hn : NormL len x) :
    valL len x = 0 ↔ (x.v0 = 0 ∧ (1 < len → x.v1 = 0) ∧ (2 < len → x.v2 = 0) ∧ (3 < len → x.v3 = 0) ∧
      (4 < len → x.v4 = 0)) := by
  have z0 : ∀ a : Int64, a = 0 ↔ a.toInt = 0 := fun a => by
    constructor
    · intro h; rw [h]; rfl
    · intro h; exact Int64.toInt_inj.mp (by rw [h]; rfl)
  simp only [z0]
  rcases len_cases hl with rfl | rfl | rfl | rfl | rfl <;> lsimp <;> omega

theorem or_loop_spec {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) :
    ∃ c, or_loop x len 1 0 = some c ∧ (c = 0 ↔ ((1 < len → x.v1 = 0) ∧ (2 < len → x.v2 = 0) ∧ (3 < len → x.v3 = 0) ∧
      (4 < len → x.v4 = 0))) := by
  have stop : ∀ j c, ¬ ((j : Nat) : Int) < len → or_loop x len j c = some c := by
    intro j c h; rw [or_loop]; simp only [h, ite_false]; rfl
  have go : ∀ j c, ((j : Nat) : Int) < len → or_loop x len j c = (getv x j >>= fun gj => or_loop x len (j + 1) (c ||| gj)) := by
    intro j c h; rw [or_loop]; simp only [h, ite_true]
  rcases len_cases hl with rfl | rfl | rfl | rfl | rfl
  · rw [stop 1 _ (by decide)]
    simp
  · rw [go 1 _ (by decide), getvc1, obind_some]; simp only [Nat.reduceAdd]
    rw [stop 2 _ (by decide)]
    simp
  · rw [go 1 _ (by decide), getvc1, obind_some]; simp only [Nat.reduceAdd]
    rw [go 2 _ (by decide), getvc2, obind_some]; simp only [Nat.reduceAdd]
    rw [stop 3 _ (by decide)]
    simp [Int64.or_eq_zero_iff]
  · rw [go 1 _ (by decide), getvc1, obind_some]; simp only [Nat.reduceAdd]
    rw [go 2 _ (by decide), getvc2, obind_some]; simp only [Nat.reduceAdd]
    rw [go 3 _ (by decide), getvc3, obind_some]; simp only [Nat.reduceAdd]
    rw [stop 4 _ (by decide)]
    simp [Int64.or_eq_zero_iff, and_assoc]
  · rw [go 1 _ (by decide), getvc1, obind_some]; simp only [Nat.reduceAdd]
    rw [go 2 _ (by decide), getvc2, obind_some]; simp only [Nat.reduceAdd]
    rw [go 3 _ (by decide), getvc3, obind_some]; simp only [Nat.reduceAdd]
    rw [go 4 _ (by decide), getvc4, obind_some]; simp only [Nat.reduceAdd]
    rw [stop 5 _ (by decide)]
    simp [Int64.or_eq_zero_iff, and_assoc]

theorem done_spec {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) (hn : NormL len x) :
    ∃ b, (if (x.v0 == 0) = true then (do let cond ← or_loop x len 1 0; pure (cond == 0)) else pure false : Option Bool)
      = some b ∧ (b = true ↔ valL len x = 0) := by
  rw [zero_iff hl x hn]
  obtain ⟨c, hc, hc'⟩ := or_loop_spec hl x
  by_cases h0 : x.v0 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [h0])), hc]
    refine ⟨_, rfl, ?_⟩
    simp only [beq_iff_eq, hc', h0, true_and]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h0]))]
    refine ⟨_, rfl, ?_⟩
    simp [h0]

theorem top_spec {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (x : S62) (hn : NormL len x) :
    ∃ a, getv x (len - 1) = some a ∧ (a.toInt < 0 ↔ valL len x < 0) ∧
      (valL len x = 1 ∨ valL len x = -1 → (a.toInt < 0 ↔ valL len x < 0)) := by
  rcases len_cases hl with rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨_, rfl, ?_, fun _ => ?_⟩ <;> lsimp <;> omega

theorem or_top (a fn : Int64) (ha : 0 ≤ a.toInt ∧ a.toInt < 2 ^ 62) (hfn : fn.toInt = 0 ∨ fn.toInt = -1) :
    (a.toUInt64 ||| (fn.toUInt64 <<< 62)).toInt64.toInt = a.toInt + 2 ^ 62 * fn.toInt := by
  have hA : (a.toUInt64.toNat : Int) = a.toInt := by rw [toNat_toUInt64]; omega
  rcases hfn with h | h
  · have e : fn = 0 := Int64.toInt_inj.mp (by rw [h]; rfl)
    subst e
    have e2 : ((0 : Int64).toUInt64 <<< 62) = 0 := by decide
    rw [e2, UInt64.or_zero, toInt_toInt64]
    simp only [Int64.toInt_zero]
    split <;> omega
  · have e : fn = -1 := Int64.toInt_inj.mp (by rw [h]; rfl)
    subst e
    have e2 : ((-1 : Int64).toUInt64 <<< 62).toNat = 3 <<< 62 := by decide
    have e3 : (a.toUInt64 ||| ((-1 : Int64).toUInt64 <<< 62)).toNat = 3 <<< 62 + a.toUInt64.toNat := by
      rw [UInt64.toNat_or, e2, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    rw [toInt_toInt64, e3, h]
    simp only [Nat.shiftLeft_eq]
    split <;> omega

theorem xsar_zero (fn : Int64) : (fn ^^^ (fn >>> 63)) = 0 ↔ (fn.toInt = 0 ∨ fn.toInt = -1) := by
  rw [sar63]
  have hm : (-1 : Int64).toInt = -1 := by decide
  by_cases h : fn < 0
  · simp only [h, ite_true]
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h
    constructor
    · intro e
      have := xor_neg1 fn
      rw [e, Int64.toInt_zero] at this
      omega
    · intro e
      apply Int64.toInt_inj.mp
      rw [xor_neg1, Int64.toInt_zero]
      omega
  · simp only [h, ite_false, Int64.xor_zero]
    rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at h
    constructor
    · intro e; rw [e]; simp
    · intro e
      apply Int64.toInt_inj.mp
      rw [Int64.toInt_zero]
      omega

theorem cond_spec {len : Int} (hl : 1 ≤ len ∧ len ≤ 5) (fn gn : Int64) :
    ((Int64.ofInt (len - 2) >>> 63 ||| (fn ^^^ (fn >>> 63)) ||| (gn ^^^ (gn >>> 63))) == 0) = true ↔
      (2 ≤ len ∧ (fn.toInt = 0 ∨ fn.toInt = -1) ∧ (gn.toInt = 0 ∨ gn.toInt = -1)) := by
  rw [beq_iff_eq, Int64.or_eq_zero_iff, Int64.or_eq_zero_iff, xsar_zero, xsar_zero, sar63]
  have e : (Int64.ofInt (len - 2)).toInt = len - 2 := toInt_ofInt_of (by omega)
  have hlt : (Int64.ofInt (len - 2) < 0) ↔ len - 2 < 0 := by rw [Int64.lt_iff_toInt_lt, e, Int64.toInt_zero]
  have : (if Int64.ofInt (len - 2) < 0 then (-1 : Int64) else 0) = 0 ↔ 2 ≤ len := by
    by_cases h : len - 2 < 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (hlt.mpr h))]; constructor
      · intro hh; exact absurd hh (by decide)
      · intro; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hh => h (hlt.mp hh)))]; constructor
      · intro; omega
      · intro; rfl
  rw [this, and_assoc]

theorem shrink_spec {len : Int} (hl : 2 ≤ len ∧ len ≤ 5) (x : S62) (hn : NormL len x) (fn : Int64)
    (hfn : getv x (len - 1) = some fn) (hv : fn.toInt = 0 ∨ fn.toInt = -1) :
    ∃ a x'', getv x (len - 2) = some a ∧ setv x (len - 2) (a.toUInt64 ||| (fn.toUInt64 <<< 62)).toInt64 = some x'' ∧
      valL (len - 1) x'' = valL len x ∧ LimbsC (len - 1) x'' ∧ NormL (len - 1) x'' ∧
      -BL (len - 1) ≤ valL (len - 1) x'' ∧ valL (len - 1) x'' ≤ BL (len - 1) := by
  rcases (by omega : len = 2 ∨ len = 3 ∨ len = 4 ∨ len = 5) with rfl | rfl | rfl | rfl
  · rw [show (2 : Int) - 1 = 1 from rfl, getv1, Option.some.injEq] at hfn; subst hfn
    refine ⟨_, _, rfl, rfl, ?_⟩; lsimp
    have := or_top x.v0 x.v1 hn hv; omega
  · rw [show (3 : Int) - 1 = 2 from rfl, getv2, Option.some.injEq] at hfn; subst hfn
    refine ⟨_, _, rfl, rfl, ?_⟩; lsimp
    have := or_top x.v1 x.v2 hn.2 hv; omega
  · rw [show (4 : Int) - 1 = 3 from rfl, getv3, Option.some.injEq] at hfn; subst hfn
    refine ⟨_, _, rfl, rfl, ?_⟩; lsimp
    have := or_top x.v2 x.v3 hn.2.2 hv; omega
  · rw [show (5 : Int) - 1 = 4 from rfl, getv4, Option.some.injEq] at hfn; subst hfn
    refine ⟨_, _, rfl, rfl, ?_⟩; lsimp
    have := or_top x.v3 x.v4 hn.2.2.2 hv; omega

end Modinv
