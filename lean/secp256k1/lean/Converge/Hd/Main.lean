import Converge.Hd.Ph0
import Converge.Hd.Ph1
import Converge.Hd.Ph2
import Converge.Hd.Ph3
import Converge.Hd.Ph4
import Converge.Hd.Ph5
import Converge.Hd.End
import Rep.Field
import Scalar.Inv

namespace Converge.Hd

open Converge Divsteps Modinv

theorem trans_all : ∀ p j c, p < 54 → 0 ≤ c → c < 2 ^ F.m j → F.TransOK p j c
  | 0, j, c, _, h0, h1 => ph0 j c h0 h1
  | 1, j, c, _, h0, h1 => ph1 j c h0 h1
  | 2, j, c, _, h0, h1 => ph2 j c h0 h1
  | 3, j, c, _, h0, h1 => ph3 j c h0 h1
  | 4, j, c, _, h0, h1 => ph4 j c h0 h1
  | 5, j, c, _, h0, h1 => ph5 j c h0 h1
  | 6, j, c, _, h0, h1 => ph6 j c h0 h1
  | 7, j, c, _, h0, h1 => ph7 j c h0 h1
  | 8, j, c, _, h0, h1 => ph8 j c h0 h1
  | 9, j, c, _, h0, h1 => ph9 j c h0 h1
  | 10, j, c, _, h0, h1 => ph10 j c h0 h1
  | 11, j, c, _, h0, h1 => ph11 j c h0 h1
  | 12, j, c, _, h0, h1 => ph12 j c h0 h1
  | 13, j, c, _, h0, h1 => ph13 j c h0 h1
  | 14, j, c, _, h0, h1 => ph14 j c h0 h1
  | 15, j, c, _, h0, h1 => ph15 j c h0 h1
  | 16, j, c, _, h0, h1 => ph16 j c h0 h1
  | 17, j, c, _, h0, h1 => ph17 j c h0 h1
  | 18, j, c, _, h0, h1 => ph18 j c h0 h1
  | 19, j, c, _, h0, h1 => ph19 j c h0 h1
  | 20, j, c, _, h0, h1 => ph20 j c h0 h1
  | 21, j, c, _, h0, h1 => ph21 j c h0 h1
  | 22, j, c, _, h0, h1 => ph22 j c h0 h1
  | 23, j, c, _, h0, h1 => ph23 j c h0 h1
  | 24, j, c, _, h0, h1 => ph24 j c h0 h1
  | 25, j, c, _, h0, h1 => ph25 j c h0 h1
  | 26, j, c, _, h0, h1 => ph26 j c h0 h1
  | 27, j, c, _, h0, h1 => ph27 j c h0 h1
  | 28, j, c, _, h0, h1 => ph28 j c h0 h1
  | 29, j, c, _, h0, h1 => ph29 j c h0 h1
  | 30, j, c, _, h0, h1 => ph30 j c h0 h1
  | 31, j, c, _, h0, h1 => ph31 j c h0 h1
  | 32, j, c, _, h0, h1 => ph32 j c h0 h1
  | 33, j, c, _, h0, h1 => ph33 j c h0 h1
  | 34, j, c, _, h0, h1 => ph34 j c h0 h1
  | 35, j, c, _, h0, h1 => ph35 j c h0 h1
  | 36, j, c, _, h0, h1 => ph36 j c h0 h1
  | 37, j, c, _, h0, h1 => ph37 j c h0 h1
  | 38, j, c, _, h0, h1 => ph38 j c h0 h1
  | 39, j, c, _, h0, h1 => ph39 j c h0 h1
  | 40, j, c, _, h0, h1 => ph40 j c h0 h1
  | 41, j, c, _, h0, h1 => ph41 j c h0 h1
  | 42, j, c, _, h0, h1 => ph42 j c h0 h1
  | 43, j, c, _, h0, h1 => ph43 j c h0 h1
  | 44, j, c, _, h0, h1 => ph44 j c h0 h1
  | 45, j, c, _, h0, h1 => ph45 j c h0 h1
  | 46, j, c, _, h0, h1 => ph46 j c h0 h1
  | 47, j, c, _, h0, h1 => ph47 j c h0 h1
  | 48, j, c, _, h0, h1 => ph48 j c h0 h1
  | 49, j, c, _, h0, h1 => ph49 j c h0 h1
  | 50, j, c, _, h0, h1 => ph50 j c h0 h1
  | 51, j, c, _, h0, h1 => ph51 j c h0 h1
  | 52, j, c, _, h0, h1 => ph52 j c h0 h1
  | 53, j, c, _, h0, h1 => ph53 j c h0 h1
  | _ + 54, _, _, h, _, _ => absurd h (by omega)

theorem hyp : F.Hyp :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    trans_all⟩

def FM (M : Int) : Fam := ⟨1, 54, E, (aN : Int), 1099511627776, M⟩

theorem hypM (M : Int) (hM : 0 < M) : (FM M).Hyp :=
  ⟨hyp.r1, hyp.r2, hyp.per, hyp.a, hyp.b, hM, hyp.trans⟩

theorem endM (M : Int) (hle : M ≤ MN) : (FM M).EndHyp 590 (fun p => (YN p : Int)) := by
  refine ⟨ybound_all, fun k hk => ?_⟩
  have h := fin_sound 590 fin k hk
  have hY : (0 : Int) ≤ (aN : Int) ^ k * (YN (k % 54) : Int) := by positivity
  show M * (aN : Int) ^ k * (YN (k % 54) : Int) < 1099511627776 ^ (k + 1) * 2 ^ Fam.tB 1 (590 - k)
  have : M * ((aN : Int) ^ k * (YN (k % 54) : Int)) ≤ (MN : Int) * ((aN : Int) ^ k * (YN (k % 54) : Int)) :=
    Int.mul_le_mul_of_nonneg_right hle hY
  have e1 : (MN : Int) * (aN : Int) ^ k * (YN (k % 54) : Int) < 1099511627776 ^ (k + 1) * 2 ^ Fam.tB 1 (590 - k) := h
  linarith

theorem start_le {M : Int} (hM : 0 < M) (hle : M ≤ MN) {x : Int} (hx0 : 0 ≤ x) (hx1 : x < M) :
    Holds U0 (1099511627776 * M) (1099511627776 * x) M := by
  intro t ht
  have hs := start
  simp only [startOK, List.all_eq_true, Bool.and_eq_true, nn_iff] at hs
  obtain ⟨h1, h2⟩ := hs t ht
  change 0 ≤ (MN : Int) * t.2.2 - (t.1 * (1099511627776 * (MN : Int)) + t.2.1 * (1099511627776 * 0)) at h1
  change 0 ≤ (MN : Int) * t.2.2 - (t.1 * (1099511627776 * (MN : Int)) + t.2.1 * (1099511627776 * ((MN : Int) - 1)))
    at h2
  have hMN : (0 : Int) < MN := lt_of_lt_of_le hM hle
  have e0 : t.1 * 1099511627776 ≤ t.2.2 := by
    by_contra hc
    have : (MN : Int) * t.2.2 < (MN : Int) * (t.1 * 1099511627776) := Int.mul_lt_mul_of_pos_left (by omega) hMN
    linarith
  rcases le_or_gt t.2.1 0 with hn | hn
  · have a1 : t.2.1 * (1099511627776 * x) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hn (by omega)
    have a2 : M * (t.1 * 1099511627776) ≤ M * t.2.2 := Int.mul_le_mul_of_nonneg_left e0 hM.le
    linarith
  · have a1 : t.2.1 * (1099511627776 * x) ≤ t.2.1 * (1099511627776 * (M - 1)) :=
      Int.mul_le_mul_of_nonneg_left (by omega) hn.le
    set D := t.2.2 - t.1 * 1099511627776 - t.2.1 * 1099511627776
    have hb : 0 ≤ t.2.1 * 1099511627776 := by omega
    have k2 : 0 ≤ (MN : Int) * D + t.2.1 * 1099511627776 := by simp only [D]; linarith
    have k3 : 0 ≤ M * D + t.2.1 * 1099511627776 := by
      rcases le_or_gt 0 D with hD | hD
      · have : 0 ≤ M * D := Int.mul_nonneg hM.le hD
        omega
      · have : (MN : Int) * D ≤ M * D := Int.mul_le_mul_of_nonpos_right hle hD.le
        omega
    simp only [D] at k3
    linarith

theorem conv (M : Nat) (hpos : 0 < M) (hodd : M % 2 = 1) (hle : M ≤ MN) :
    ∀ x : Nat, x < M → (hstate (M : Int) (x : Int) 590).g = 0 := by
  intro x hx
  have hM : (0 : Int) < (M : Int) := by exact_mod_cast hpos
  have hle' : (M : Int) ≤ (MN : Int) := by exact_mod_cast hle
  have startF : ∀ y : Int, 0 ≤ y → y < (FM (M : Int)).M → (FM (M : Int)).InSet 0 (FM (M : Int)).M y := by
    intro y hy0 hy1
    show Holds (E (0 % 54)) (1099511627776 ^ (0 + 1) * (M : Int)) (1099511627776 ^ (0 + 1) * y)
      ((M : Int) * (aN : Int) ^ 0)
    rw [show 0 % 54 = 0 from rfl, e0, pow_one, pow_zero, Int.mul_one]
    exact start_le hM hle' hy0 hy1
  unfold hstate
  exact Fam.converge (hypM _ hM) (endM _ hle') (by show (M : Int) % 2 = 1; omega) startF (x : Int) (by omega)
    (by show (x : Int) < (M : Int); exact_mod_cast hx) (hinit (M : Int) x) rfl rfl rfl

theorem h0c : Spec.H0c := by
  intro x hx
  have hP : Field.P = MN := by decide +kernel
  rw [hP] at hx ⊢
  exact conv MN (by decide +kernel) (by decide +kernel) le_rfl x hx

theorem h0nc : ∀ x : ℕ, x < Scalar.N → (hstate (Scalar.N : Int) (x : Int) 590).g = 0 :=
  conv Scalar.N (by decide) (by decide +kernel) (by decide +kernel)

end Converge.Hd
