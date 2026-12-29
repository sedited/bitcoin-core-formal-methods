import Ell.Prng
import Ell.Inv2
import Sign.Keys

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen
open Sha256 (BufRel)

def candOf (rng : ℕ → List UInt8) (i : ℕ) : List UInt8 × ℕ :=
  (rng (65 * (i / 64) + 1 + i % 64), poolBranch (rng (65 * (i / 64))) (i % 64))

def ellFindV (chk : Bool) (x : F) : List (List UInt8 × ℕ) → Option (List UInt8 × F)
  | [] => none
  | (u32, c) :: rest =>
    if chk = true ∧ (beNat u32 : F) = 0 then none
    else
      match xswiftecInv x (beNat u32 : F) c with
      | some t => some (u32, t)
      | none => ellFindV chk x rest

def LoopRel (r : Option (List UInt8 × Fe)) (s : Option (List UInt8 × F)) : Prop :=
  match s with
  | none => r = none
  | some (u32, tv) => ∃ t, r = some (u32, t) ∧ toF t = tv ∧ Valid t ∧ t.magnitude = 1

def LState (rng : ℕ → List UInt8) (i : ℕ) (pool : List UInt8) (left : ℕ) (cnt : UInt32) : Prop :=
  if i % 64 = 0 then left = 0 ∧ cnt.toNat = 65 * (i / 64)
  else left = 64 - i % 64 ∧ pool = rng (65 * (i / 64)) ∧ cnt.toNat = 65 * (i / 64) + 1 + i % 64

theorem branch_eq (pool : List UInt8) (j : ℕ) (hj : j < 64) :
    ((pool.getD ((64 - j - 1) >>> 1) 0).toNat >>> (((64 - j - 1) &&& 1) <<< 2)) &&& 7 = poolBranch pool j := by
  unfold poolBranch
  have e1 : (64 - j - 1) >>> 1 = (63 - j) / 2 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have e2 : ((64 - j - 1) &&& 1) <<< 2 = (63 - j) % 2 * 4 := by
    rw [Nat.and_one_is_mod, Nat.shiftLeft_eq]; omega
  rw [e1, e2, Nat.shiftRight_eq_div_pow, show (7 : ℕ) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  rcases Nat.mod_two_eq_zero_or_one (63 - j) with h | h <;> rw [h] <;> rfl

theorem poolBranch_lt (pool : List UInt8) (j : ℕ) : poolBranch pool j < 8 := Nat.mod_lt _ (by decide)

theorem u32_toNat_succ (c : UInt32) (n : ℕ) (hc : c.toNat = n) (hn : n + 1 < 2 ^ 32) : (c + 1).toNat = n + 1 := by
  rw [UInt32.toNat_add, hc, UInt32.toNat_one]; exact Nat.mod_eq_of_lt hn

theorem loop_spec (h0 : H0) (chk : Bool) (x : Fe) (hx : Valid x) (hxc : IsSquare (toF x ^ 3 + 7)) (hasher : Sha)
    (M : List UInt8) (hr : BufRel hasher.s hasher.buf hasher.bytes.toNat M) (hl : M.length < 2 ^ 40)
    (hm : M.length % 64 ≤ 51) :
    ∀ (fuel i : ℕ) (pool : List UInt8) (left : ℕ) (cnt : UInt32), i + fuel ≤ 2 ^ 31 →
      LState (fun c => Sha256.sha256 (M ++ le4 c)) i pool left cnt →
      LoopRel (xell_loop chk x hasher fuel pool left cnt)
        (ellFindV chk (toF x) ((List.range' i fuel).map (candOf (fun c => Sha256.sha256 (M ++ le4 c))))) := by
  intro fuel
  induction fuel with
  | zero => intro i pool left cnt _ _; rfl
  | succ f ih =>
    intro i pool left cnt hf hst
    set rng : ℕ → List UInt8 := fun c => Sha256.sha256 (M ++ le4 c) with hrng
    have hk : 65 * (i / 64) + 65 < 2 ^ 32 := by omega
    have hj : i % 64 < 64 := Nat.mod_lt _ (by decide)
    have hpre : ∃ cnt' : UInt32, cnt'.toNat = 65 * (i / 64) + 1 + i % 64 ∧
        (if left == 0 then (do
          let pool ← prng chk hasher cnt
          pure (pool, 64, cnt + 1)) else pure (pool, left, cnt)) =
          some (rng (65 * (i / 64)), 64 - i % 64, cnt') := by
      unfold LState at hst
      by_cases h0' : i % 64 = 0
      · rw [ite_eq_left h0'] at hst
        obtain ⟨hl0, hc⟩ := hst
        refine ⟨cnt + 1, by rw [u32_toNat_succ cnt _ hc (by omega), h0'], ?_⟩
        rw [hl0, show ((0 : ℕ) == 0) = true from rfl, ite_eq_left rfl, prng_spec chk hasher M hr hl hm cnt, rbind,
          hc, h0']
        rfl
      · rw [ite_eq_right h0'] at hst
        obtain ⟨hl0, hp, hc⟩ := hst
        refine ⟨cnt, hc, ?_⟩
        rw [ite_eq_right (by rw [hl0]; simp only [beq_iff_eq]; omega), hl0, hp]
        rfl
    obtain ⟨cnt', hc', epre⟩ := hpre
    unfold xell_loop
    rw [epre, rbind]
    dsimp only
    rw [branch_eq _ _ hj, prng_spec chk hasher M hr hl hm cnt', rbind, hc']
    have hlen : (rng (65 * (i / 64) + 1 + i % 64)).length = 32 := Sha256.sha256_len _
    obtain ⟨u, eu, vu, -, -, fu⟩ := fe_set_b32_mod_F chk (Sign.bget (rng (65 * (i / 64) + 1 + i % 64)))
    rw [Sign.b32_bget _ hlen, ← Top.beNat_eq] at fu
    rw [eu, rbind]
    have hcnt'' : (cnt' + 1).toNat = 65 * (i / 64) + 1 + i % 64 + 1 := u32_toNat_succ cnt' _ hc' (by omega)
    have hnext : LState rng (i + 1) (rng (65 * (i / 64))) (64 - i % 64 - 1) (cnt' + 1) := by
      unfold LState
      by_cases h63 : i % 64 = 63
      · have e : (i + 1) % 64 = 0 := by omega
        rw [ite_eq_left e]
        refine ⟨by omega, ?_⟩
        rw [hcnt'']; omega
      · have e : ¬ (i + 1) % 64 = 0 := by omega
        rw [ite_eq_right e]
        refine ⟨by omega, by rw [show (i + 1) / 64 = i / 64 by omega], ?_⟩
        rw [hcnt'']; omega
    have hrest := ih (i + 1) (rng (65 * (i / 64))) (64 - i % 64 - 1) (cnt' + 1) (by omega) hnext
    have hcand : (List.range' i (f + 1)).map (candOf rng) =
        (rng (65 * (i / 64) + 1 + i % 64), poolBranch (rng (65 * (i / 64))) (i % 64)) ::
          (List.range' (i + 1) f).map (candOf rng) := by
      rw [List.range'_succ, List.map_cons]
      rfl
    rw [hcand]
    simp only [ellFindV]
    obtain ⟨r, er, hrv, hrt⟩ := xswiftec_inv_var_val h0 chk x u hx vu hxc
      ((poolBranch (rng (65 * (i / 64))) (i % 64) : ℕ) : Int)
      (by have := poolBranch_lt (rng (65 * (i / 64))) (i % 64); omega)
    rw [Int.toNat_natCast, fu] at hrv
    have tail : LoopRel (do
        let r ← xswiftec_inv_var chk x u ((poolBranch (rng (65 * (i / 64))) (i % 64) : ℕ) : Int)
        match r with
        | some t => pure (rng (65 * (i / 64) + 1 + i % 64), t)
        | none => xell_loop chk x hasher f (rng (65 * (i / 64))) (64 - i % 64 - 1) (cnt' + 1))
        (match xswiftecInv (toF x) (beNat (rng (65 * (i / 64) + 1 + i % 64)) : F)
            (poolBranch (rng (65 * (i / 64))) (i % 64)) with
          | some t => some (rng (65 * (i / 64) + 1 + i % 64), t)
          | none => ellFindV chk (toF x) ((List.range' (i + 1) f).map (candOf rng))) := by
      rw [er, rbind]
      cases r with
      | none =>
        simp only [Option.map_none] at hrv
        rw [← hrv]
        exact hrest
      | some t =>
        simp only [Option.map_some] at hrv
        rw [← hrv]
        obtain ⟨vt, mt⟩ := hrt t rfl
        exact ⟨t, rfl, rfl, vt, mt⟩
    cases chk
    · simp only [Bool.false_eq_true, false_and, ite_false]
      exact tail
    · simp only [true_and, ite_true]
      rw [fe_normalizes_to_zero_var_F true u vu, rbind, fu]
      by_cases hz : (beNat (rng (65 * (i / 64) + 1 + i % 64)) : F) = 0
      · rw [ite_eq_left hz]
        simp only [hz, decide_true, Bool.not_true, Libsecp.vcheck]
        rfl
      · rw [ite_eq_right hz]
        rw [show Libsecp.vcheck true (!decide ((beNat (rng (65 * (i / 64) + 1 + i % 64)) : F) = 0)) = some () by
          simp [Libsecp.vcheck, hz], rbind]
        exact tail

end Ell
