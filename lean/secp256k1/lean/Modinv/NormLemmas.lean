import Modinv.De

namespace Modinv

open Divsteps

theorem shr62_mask (x : Int64) : ((x &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64) >>> 62 == 0) = true := by
  rw [shr62_eq0, and_m62]
  simp only [decide_eq_true_eq]
  omega

theorem norm_tail {chk : Bool} {M : S62} {a0 a1 a2 a3 a4 : Int64} {P : S62 → Prop}
    (h : (0 ≤ a4.toInt ∧ a4.toInt < 2 ^ 62) ∧
      (0 ≤ val ⟨a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64,
        a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a4⟩) ∧
      (val ⟨a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64,
        a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a4⟩ < val M) ∧
      P ⟨a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64,
        a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a4⟩) :
    ∃ y, (do
      vcheck chk ((a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64) >>> 62 == 0)
      vcheck chk ((a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64) >>> 62 == 0)
      vcheck chk ((a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64) >>> 62 == 0)
      vcheck chk ((a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64) >>> 62 == 0)
      vcheck chk (a4 >>> 62 == 0)
      vcheck chk (decide (val ⟨a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64,
        a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a4⟩ ≥ 0))
      vcheck chk (decide (val ⟨a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64,
        a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a4⟩ < val M))
      pure (⟨a0 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a1 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64,
        a2 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a3 &&& ((0xFFFFFFFFFFFFFFFF : UInt64) >>> 2).toInt64, a4⟩ : S62)
      : Option S62) = some y ∧ P y := by
  obtain ⟨h4, h5, h6, hp⟩ := h
  refine ⟨_, ?_, hp⟩
  rw [vcheck_bind _ (shr62_mask a0), vcheck_bind _ (shr62_mask a1), vcheck_bind _ (shr62_mask a2),
    vcheck_bind _ (shr62_mask a3), vcheck_bind _ (by rw [shr62_eq0]; simp only [decide_eq_true_eq]; omega),
    vcheck_bind _ (by simp only [decide_eq_true_eq]; omega), vcheck_bind _ (by simp only [decide_eq_true_eq]; omega)]
  rfl

theorem prop5 (w0 w1 w2 w3 w4 a1 a2 a3 a4 : Int) (h1 : a1 = w1 + w0 / 2 ^ 62) (h2 : a2 = w2 + a1 / 2 ^ 62)
    (h3 : a3 = w3 + a2 / 2 ^ 62) (h4 : a4 = w4 + a3 / 2 ^ 62) :
    w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4 := by
  omega

theorem emod_of (x y M k : Int) (h : x = y + k * M) (h0 : 0 ≤ x) (h1 : x < M) : x = y % M := by
  have : y = x + (-k) * M := by rw [h, Int.neg_mul]; omega
  rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

theorem nfin_ttt (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : r4 < 0)
    (hx0 : x0 = r0 + M0)
    (hx1 : x1 = r1 + M1)
    (hx2 : x2 = r2 + M2)
    (hx3 : x3 = r3 + M3)
    (hx4 : x4 = r4 + M4)
    (hw0 : w0 = -x0 - 1 + 1)
    (hw1 : w1 = -x1 - 1 + 1)
    (hw2 : w2 = -x2 - 1 + 1)
    (hw3 : w3 = -x3 - 1 + 1)
    (hw4 : w4 = -x4 - 1 + 1)
    (hC : a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62 + M0)
    (hy1 : y1 = a1 % 2 ^ 62 + M1)
    (hy2 : y2 = a2 % 2 ^ 62 + M2)
    (hy3 : y3 = a3 % 2 ^ 62 + M3)
    (hy4 : y4 = a4 + M4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = -R + (0) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem low_mod (a b c d : Int) : (0 ≤ a % 2 ^ 62 ∧ a % 2 ^ 62 < 2 ^ 62) ∧ (0 ≤ b % 2 ^ 62 ∧ b % 2 ^ 62 < 2 ^ 62) ∧
    (0 ≤ c % 2 ^ 62 ∧ c % 2 ^ 62 < 2 ^ 62) ∧ 0 ≤ d % 2 ^ 62 ∧ d % 2 ^ 62 < 2 ^ 62 := by
  omega

theorem nfin_ttf (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : r4 < 0)
    (hx0 : x0 = r0 + M0)
    (hx1 : x1 = r1 + M1)
    (hx2 : x2 = r2 + M2)
    (hx3 : x3 = r3 + M3)
    (hx4 : x4 = r4 + M4)
    (hw0 : w0 = -x0 - 1 + 1)
    (hw1 : w1 = -x1 - 1 + 1)
    (hw2 : w2 = -x2 - 1 + 1)
    (hw3 : w3 = -x3 - 1 + 1)
    (hw4 : w4 = -x4 - 1 + 1)
    (hC : ¬ a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62)
    (hy1 : y1 = a1 % 2 ^ 62)
    (hy2 : y2 = a2 % 2 ^ 62)
    (hy3 : y3 = a3 % 2 ^ 62)
    (hy4 : y4 = a4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = -R + (-1) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem nfin_tft (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : r4 < 0)
    (hx0 : x0 = r0 + M0)
    (hx1 : x1 = r1 + M1)
    (hx2 : x2 = r2 + M2)
    (hx3 : x3 = r3 + M3)
    (hx4 : x4 = r4 + M4)
    (hw0 : w0 = x0)
    (hw1 : w1 = x1)
    (hw2 : w2 = x2)
    (hw3 : w3 = x3)
    (hw4 : w4 = x4)
    (hC : a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62 + M0)
    (hy1 : y1 = a1 % 2 ^ 62 + M1)
    (hy2 : y2 = a2 % 2 ^ 62 + M2)
    (hy3 : y3 = a3 % 2 ^ 62 + M3)
    (hy4 : y4 = a4 + M4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = R + (2) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem nfin_tff (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : r4 < 0)
    (hx0 : x0 = r0 + M0)
    (hx1 : x1 = r1 + M1)
    (hx2 : x2 = r2 + M2)
    (hx3 : x3 = r3 + M3)
    (hx4 : x4 = r4 + M4)
    (hw0 : w0 = x0)
    (hw1 : w1 = x1)
    (hw2 : w2 = x2)
    (hw3 : w3 = x3)
    (hw4 : w4 = x4)
    (hC : ¬ a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62)
    (hy1 : y1 = a1 % 2 ^ 62)
    (hy2 : y2 = a2 % 2 ^ 62)
    (hy3 : y3 = a3 % 2 ^ 62)
    (hy4 : y4 = a4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = R + (1) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem nfin_ftt (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : ¬ r4 < 0)
    (hx0 : x0 = r0)
    (hx1 : x1 = r1)
    (hx2 : x2 = r2)
    (hx3 : x3 = r3)
    (hx4 : x4 = r4)
    (hw0 : w0 = -x0 - 1 + 1)
    (hw1 : w1 = -x1 - 1 + 1)
    (hw2 : w2 = -x2 - 1 + 1)
    (hw3 : w3 = -x3 - 1 + 1)
    (hw4 : w4 = -x4 - 1 + 1)
    (hC : a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62 + M0)
    (hy1 : y1 = a1 % 2 ^ 62 + M1)
    (hy2 : y2 = a2 % 2 ^ 62 + M2)
    (hy3 : y3 = a3 % 2 ^ 62 + M3)
    (hy4 : y4 = a4 + M4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = -R + (1) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem nfin_ftf (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : ¬ r4 < 0)
    (hx0 : x0 = r0)
    (hx1 : x1 = r1)
    (hx2 : x2 = r2)
    (hx3 : x3 = r3)
    (hx4 : x4 = r4)
    (hw0 : w0 = -x0 - 1 + 1)
    (hw1 : w1 = -x1 - 1 + 1)
    (hw2 : w2 = -x2 - 1 + 1)
    (hw3 : w3 = -x3 - 1 + 1)
    (hw4 : w4 = -x4 - 1 + 1)
    (hC : ¬ a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62)
    (hy1 : y1 = a1 % 2 ^ 62)
    (hy2 : y2 = a2 % 2 ^ 62)
    (hy3 : y3 = a3 % 2 ^ 62)
    (hy4 : y4 = a4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = -R + (0) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem nfin_fft (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : ¬ r4 < 0)
    (hx0 : x0 = r0)
    (hx1 : x1 = r1)
    (hx2 : x2 = r2)
    (hx3 : x3 = r3)
    (hx4 : x4 = r4)
    (hw0 : w0 = x0)
    (hw1 : w1 = x1)
    (hw2 : w2 = x2)
    (hw3 : w3 = x3)
    (hw4 : w4 = x4)
    (hC : a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62 + M0)
    (hy1 : y1 = a1 % 2 ^ 62 + M1)
    (hy2 : y2 = a2 % 2 ^ 62 + M2)
    (hy3 : y3 = a3 % 2 ^ 62 + M3)
    (hy4 : y4 = a4 + M4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = R + (1) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

theorem nfin_fff (r0 r1 r2 r3 r4 M0 M1 M2 M3 M4 R M x0 x1 x2 x3 x4 w0 w1 w2 w3 w4 a1 a2 a3 a4
    y0 y1 y2 y3 y4 b1 b2 b3 b4 : Int)
    (hR : R = r0 + 2 ^ 62 * r1 + 2 ^ 124 * r2 + 2 ^ 186 * r3 + 2 ^ 248 * r4)
    (hM : M = M0 + 2 ^ 62 * M1 + 2 ^ 124 * M2 + 2 ^ 186 * M3 + 2 ^ 248 * M4)
    (hr0 : 0 ≤ r0 ∧ r0 < 2 ^ 62) (hr1 : 0 ≤ r1 ∧ r1 < 2 ^ 62) (hr2 : 0 ≤ r2 ∧ r2 < 2 ^ 62) (hr3 : 0 ≤ r3 ∧ r3 < 2 ^ 62)
    (h1 : -2 * M < R) (h2 : R < M) (hMp : 3 ≤ M) (hMl : M < 2 ^ 256) (hA : ¬ r4 < 0)
    (hx0 : x0 = r0)
    (hx1 : x1 = r1)
    (hx2 : x2 = r2)
    (hx3 : x3 = r3)
    (hx4 : x4 = r4)
    (hw0 : w0 = x0)
    (hw1 : w1 = x1)
    (hw2 : w2 = x2)
    (hw3 : w3 = x3)
    (hw4 : w4 = x4)
    (hC : ¬ a4 < 0)
    (hy0 : y0 = w0 % 2 ^ 62)
    (hy1 : y1 = a1 % 2 ^ 62)
    (hy2 : y2 = a2 % 2 ^ 62)
    (hy3 : y3 = a3 % 2 ^ 62)
    (hy4 : y4 = a4)
    (V1 : w0 % 2 ^ 62 + 2 ^ 62 * (a1 % 2 ^ 62) + 2 ^ 124 * (a2 % 2 ^ 62) + 2 ^ 186 * (a3 % 2 ^ 62) + 2 ^ 248 * a4 =
      w0 + 2 ^ 62 * w1 + 2 ^ 124 * w2 + 2 ^ 186 * w3 + 2 ^ 248 * w4)
    (V2 : y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 =
      y0 + 2 ^ 62 * y1 + 2 ^ 124 * y2 + 2 ^ 186 * y3 + 2 ^ 248 * y4) :
    (0 ≤ b4 ∧ b4 < 2 ^ 62) ∧ 0 ≤ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 < M ∧ y0 % 2 ^ 62 + 2 ^ 62 * (b1 % 2 ^ 62) + 2 ^ 124 * (b2 % 2 ^ 62) + 2 ^ 186 * (b3 % 2 ^ 62) + 2 ^ 248 * b4 = R + (0) * M := by
  have e0 : 0 ≤ w0 % 2 ^ 62 ∧ w0 % 2 ^ 62 < 2 ^ 62 := by omega
  have e1 : 0 ≤ a1 % 2 ^ 62 ∧ a1 % 2 ^ 62 < 2 ^ 62 := by omega
  have e2 : 0 ≤ a2 % 2 ^ 62 ∧ a2 % 2 ^ 62 < 2 ^ 62 := by omega
  have e3 : 0 ≤ a3 % 2 ^ 62 ∧ a3 % 2 ^ 62 < 2 ^ 62 := by omega
  have f0 : 0 ≤ y0 % 2 ^ 62 ∧ y0 % 2 ^ 62 < 2 ^ 62 := by omega
  have f1 : 0 ≤ b1 % 2 ^ 62 ∧ b1 % 2 ^ 62 < 2 ^ 62 := by omega
  have f2 : 0 ≤ b2 % 2 ^ 62 ∧ b2 % 2 ^ 62 < 2 ^ 62 := by omega
  have f3 : 0 ≤ b3 % 2 ^ 62 ∧ b3 % 2 ^ 62 < 2 ^ 62 := by omega
  generalize w0 % 2 ^ 62 = l0 at *
  generalize a1 % 2 ^ 62 = l1 at *
  generalize a2 % 2 ^ 62 = l2 at *
  generalize a3 % 2 ^ 62 = l3 at *
  generalize y0 % 2 ^ 62 = m0 at *
  generalize b1 % 2 ^ 62 = m1 at *
  generalize b2 % 2 ^ 62 = m2 at *
  generalize b3 % 2 ^ 62 = m3 at *
  subst hx0 hx1 hx2 hx3 hx4 hw0 hw1 hw2 hw3 hw4 hy0 hy1 hy2 hy3 hy4 hR hM
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

end Modinv
