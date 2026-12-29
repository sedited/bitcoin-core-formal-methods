import Core.DerImpl
import Field.Bytes

namespace Core

open Scalar Modinv Field

def slice (I : Input) (p : Nat) : Nat → UInt8 := fun i => I.b (p + i)

theorem u64_lt (x : UInt64) : x.toNat < 2 ^ 64 := x.toNat_lt

theorem add1 (p : UInt64) (len : UInt64) (h : p.toNat < len.toNat) : (p + 1).toNat = p.toNat + 1 := by
  rw [UInt64.toNat_add]; have := u64_lt len; simp; omega

theorem addn (p q : UInt64) (len : UInt64) (h : p.toNat + q.toNat ≤ len.toNat) : (p + q).toNat = p.toNat + q.toNat := by
  rw [UInt64.toNat_add]; have := u64_lt len; omega

theorem sub1 (l : UInt64) (h : 0 < l.toNat) : (l - 1).toNat = l.toNat - 1 := by
  rw [UInt64.toNat_sub_of_le]; · rfl
  rw [UInt64.le_iff_toNat_le]; simp; omega

theorem u64_pos (l : UInt64) : l > 0 ↔ 0 < l.toNat := by simp [gt_iff_lt, UInt64.lt_iff_toNat_lt]

theorem rd_ok (I : Input) (k : UInt64) (h : k.toNat < I.len.toNat) : rd I k = some (I.b k.toNat) := by
  simp [rd, h]

theorem strip_spec (I : Input) : ∀ (fuel : Nat) (l p : UInt64), l.toNat + p.toNat ≤ I.len.toNat → l.toNat < fuel →
    ∃ l' p', strip I fuel l p = some (l', p') ∧ l'.toNat + p'.toNat = l.toNat + p.toNat ∧ l'.toNat ≤ l.toNat ∧
      (0 < l'.toNat → I.b p'.toNat ≠ 0) ∧ (∀ k : Nat, p.toNat ≤ k → k < p'.toNat → I.b k = 0) := by
  intro fuel
  induction fuel with
  | zero => intro l p _ h; omega
  | succ fuel ih =>
    intro l p hb hf
    simp only [strip]
    by_cases hl : l > 0
    · have hl' : 0 < l.toNat := (u64_pos l).mp hl
      simp only [hl, ite_true]
      rw [rd_ok I p (by omega), Option.bind_eq_bind, Option.bind_some]
      by_cases hc : I.b p.toNat = 0
      · simp only [hc, ite_true]
        have e1 := sub1 l hl'
        have e2 := add1 p I.len (by omega)
        obtain ⟨l', p', h, h1, h2, h3, h4⟩ := ih (l - 1) (p + 1) (by omega) (by omega)
        refine ⟨l', p', h, by omega, by omega, h3, ?_⟩
        intro k hk1 hk2
        rcases Nat.eq_or_lt_of_le hk1 with e | e
        · rw [← e]; exact hc
        · exact h4 k (by omega) hk2
      · simp only [hc, ite_false]
        exact ⟨l, p, rfl, rfl, Nat.le_refl _, fun _ => hc, fun k h1 h2 => by omega⟩
    · have hl0 : l.toNat = 0 := by
        rw [u64_pos] at hl; omega
      simp only [hl, ite_false]
      exact ⟨l, p, rfl, rfl, Nat.le_refl _, fun h => by omega, fun k h1 h2 => by omega⟩

theorem skip_eq_strip (I : Input) : ∀ fuel l p, skip_zeros I fuel l p = strip I fuel l p := by
  intro fuel
  induction fuel with
  | zero => intro l p; rfl
  | succ fuel ih => intro l p; simp only [skip_zeros, strip, ih]

theorem bv_cons (a : Nat → UInt8) : ∀ k, bv a (k + 1) = (a 0).toNat * 256 ^ k + bv (fun i => a (i + 1)) k
  | 0 => by simp [bv]
  | k + 1 => by
    rw [bv, bv_cons a k, bv, Nat.pow_succ]
    grind

theorem slice_succ (I : Input) (p : Nat) : (fun i => slice I p (i + 1)) = slice I (p + 1) := by
  funext i; simp only [slice]; congr 1; omega

theorem read_len_spec (I : Input) : ∀ (k : Nat) (lb p acc : UInt64), lb.toNat = k → k < 4 →
    lb.toNat + p.toNat ≤ I.len.toNat → acc.toNat < 2 ^ (8 * (4 - k)) →
    read_len I (k + 1) lb p acc = some (UInt64.ofNat (acc.toNat * 256 ^ k + bv (slice I p.toNat) k), p + lb) := by
  intro k
  induction k with
  | zero =>
    intro lb p acc hk _ _ _
    have : lb = 0 := UInt64.toNat_inj.mp (by simp [hk])
    subst this
    simp only [read_len, show ¬ (0 : UInt64) > 0 by decide, ite_false]
    simp [bv]
  | succ k ih =>
    intro lb p acc hk hk4 hb hacc
    have hl : lb > 0 := (u64_pos lb).mpr (by omega)
    rw [read_len]
    simp only [hl, ite_true]
    rw [rd_ok I p (by omega), Option.bind_eq_bind, Option.bind_some]
    have e1 := sub1 lb (by omega)
    have e2 := add1 p I.len (by omega)
    have hacc' : ((acc <<< 8) + (I.b p.toNat).toUInt64).toNat = acc.toNat * 256 + (I.b p.toNat).toNat := by
      have h8 : acc.toNat * 256 < 2 ^ 64 := by
        have : (2 : Nat) ^ (8 * (4 - (k + 1))) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hs : (acc <<< 8).toNat = acc.toNat * 256 := by
        rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
      have hb8 := (I.b p.toNat).toNat_lt
      rw [UInt64.toNat_add, hs, UInt8.toNat_toUInt64]; omega
    have hgo := ih (lb - 1) (p + 1) ((acc <<< 8) + (I.b p.toNat).toUInt64) (by omega) (by omega) (by omega)
      (by rw [hacc']; have hb8 := (I.b p.toNat).toNat_lt
          have : (2 : Nat) ^ (8 * (4 - k)) = 2 ^ (8 * (4 - (k + 1))) * 256 := by
            rw [show 8 * (4 - k) = 8 * (4 - (k + 1)) + 8 by omega, Nat.pow_add]
          omega)
    rw [hgo]
    have hval : (acc.toNat * 256 + (I.b p.toNat).toNat) * 256 ^ k + bv (slice I (p.toNat + 1)) k
        = acc.toNat * 256 ^ (k + 1) + bv (slice I p.toNat) (k + 1) := by
      rw [bv_cons (slice I p.toNat) k, slice_succ]
      simp only [slice, Nat.add_zero]
      rw [Nat.pow_succ]; grind
    have hpos : p + 1 + (lb - 1) = p + lb := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, e2, e1, UInt64.toNat_add]; have := u64_lt I.len; omega
    rw [hacc', e2, hval, hpos]

theorem copy_spec (I : Input) (dst : Nat → UInt8) (doff : Nat) (src : UInt64) :
    ∀ n : Nat, src.toNat + n ≤ I.len.toNat →
      copy I dst doff src n = some (fun i => if doff ≤ i ∧ i < doff + n then I.b (src.toNat + (i - doff)) else dst i) := by
  intro n
  induction n generalizing dst with
  | zero =>
    intro _
    simp only [copy]
    congr 1; funext i
    rw [ite_eq_right (by omega)]
  | succ n ih =>
    intro h
    simp only [copy]
    have hk : (src + UInt64.ofNat n).toNat = src.toNat + n := by
      rw [UInt64.toNat_add, UInt64.toNat_ofNat']; have := u64_lt I.len; omega
    rw [rd_ok I _ (by omega), Option.bind_eq_bind, Option.bind_some, ih _ (by omega), hk]
    congr 1; funext i
    by_cases h1 : doff ≤ i ∧ i < doff + n
    · simp only [h1, and_self, ite_true, show i ≠ doff + n by omega, ite_false, show doff ≤ i ∧ i < doff + (n + 1) from ⟨h1.1, by omega⟩]
    · by_cases h2 : i = doff + n
      · subst h2; simp
      · simp only [h1, ite_false, h2]
        have : ¬ (doff ≤ i ∧ i < doff + (n + 1)) := by omega
        simp [this]

end Core
