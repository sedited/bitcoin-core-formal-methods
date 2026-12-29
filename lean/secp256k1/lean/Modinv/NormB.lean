import Modinv.NormLemmas

namespace Modinv

open Divsteps

set_option maxHeartbeats 4000000 in
theorem norm_ft (chk : Bool) (r : S62) (sign : Int64) (mi : ModInfo) (hmi : MI mi)
    (hr : Limbs r) (hrl : Low r) (h1 : -2 * val mi.modulus < val r) (h2 : val r < val mi.modulus)
    (hA : ¬ r.v4.toInt < 0) (hB : sign.toInt < 0) :
    ∃ r', normalize_62 chk r sign mi = some r' ∧
      val r' = (if sign.toInt < 0 then -val r else val r) % val mi.modulus ∧ Low r' ∧ N62 r'.v4 := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hr
  obtain ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, hMpos, hMlt, hinv⟩ := hmi
  have hsr : r.v4.toInt < 0 ↔ val r < 0 := by simp only [val, Low, N62] at hrl ⊢; omega
  have hM4 : -1 ≤ mi.modulus.v4.toInt ∧ mi.modulus.v4.toInt ≤ 257 := by
    have hMv : val mi.modulus = mi.modulus.v0.toInt + 2 ^ 62 * mi.modulus.v1.toInt + 2 ^ 124 * mi.modulus.v2.toInt +
      2 ^ 186 * mi.modulus.v3.toInt + 2 ^ 248 * mi.modulus.v4.toInt := rfl
    simp only [L62] at hm0 hm1 hm2 hm3
    omega
  have hr4' : -1024 ≤ r.v4.toInt ∧ r.v4.toInt ≤ 1024 := by
    have hrv : val r = r.v0.toInt + 2 ^ 62 * r.v1.toInt + 2 ^ 124 * r.v2.toInt +
      2 ^ 186 * r.v3.toInt + 2 ^ 248 * r.v4.toInt := rfl
    simp only [Low, N62] at hrl
    omega
  simp only [L62, Low, N62] at *
  simp only [normalize_62]
  simp only [sar63, and_ite, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  repeat nstep
  simp only [hA, hB, ite_true, ite_false]
  iterate 14 nstep
  split
  · rename_i hC
    try simp only [hC, ite_true, ite_false]
    iterate 9 nstep
    rename_i x0 hx0 x1 hx1 x2 hx2 x3 hx3 x4 hx4 w0 hw0 w1 hw1 w2 hw2 w3 hw3 w4 hw4 a1 ha1 a2 ha2 a3 ha3 a4 ha4 y0 hy0 y1 hy1 y2 hy2 y3 hy3 y4 hy4 b1 hb1 b2 hb2 b3 hb3 b4 hb4
    have V1 := prop5 w0.toInt w1.toInt w2.toInt w3.toInt w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt ha1 ha2 ha3 ha4
    have V2 := prop5 y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt b3.toInt b4.toInt hb1 hb2 hb3 hb4
    clear ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
    apply norm_tail
    have hMv : val mi.modulus = mi.modulus.v0.toInt + 2 ^ 62 * mi.modulus.v1.toInt + 2 ^ 124 * mi.modulus.v2.toInt +
      2 ^ 186 * mi.modulus.v3.toInt + 2 ^ 248 * mi.modulus.v4.toInt := rfl
    have hrv : val r = r.v0.toInt + 2 ^ 62 * r.v1.toInt + 2 ^ 124 * r.v2.toInt +
      2 ^ 186 * r.v3.toInt + 2 ^ 248 * r.v4.toInt := rfl
    simp only [val_mk, and_m62]
    obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := nfin_ftt r.v0.toInt r.v1.toInt r.v2.toInt r.v3.toInt r.v4.toInt
      mi.modulus.v0.toInt mi.modulus.v1.toInt mi.modulus.v2.toInt mi.modulus.v3.toInt mi.modulus.v4.toInt
      (val r) (val mi.modulus) x0.toInt x1.toInt x2.toInt x3.toInt x4.toInt w0.toInt w1.toInt w2.toInt w3.toInt
      w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt
      b3.toInt b4.toInt hrv hMv hrl.1 hrl.2.1 hrl.2.2.1 hrl.2.2.2 h1 h2 hMpos hMlt hA hx0 hx1 hx2 hx3 hx4
      hw0 hw1 hw2 hw3 hw4 hC hy0 hy1 hy2 hy3 hy4 V1 V2
    exact ⟨⟨g1, g2⟩, g3, g4, emod_of _ _ _ _ g5 g3 g4, low_mod _ _ _ _, g1, g2⟩
  · rename_i hC
    try simp only [hC, ite_true, ite_false]
    iterate 9 nstep
    rename_i x0 hx0 x1 hx1 x2 hx2 x3 hx3 x4 hx4 w0 hw0 w1 hw1 w2 hw2 w3 hw3 w4 hw4 a1 ha1 a2 ha2 a3 ha3 a4 ha4 y0 hy0 y1 hy1 y2 hy2 y3 hy3 y4 hy4 b1 hb1 b2 hb2 b3 hb3 b4 hb4
    have V1 := prop5 w0.toInt w1.toInt w2.toInt w3.toInt w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt ha1 ha2 ha3 ha4
    have V2 := prop5 y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt b3.toInt b4.toInt hb1 hb2 hb3 hb4
    clear ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
    apply norm_tail
    have hMv : val mi.modulus = mi.modulus.v0.toInt + 2 ^ 62 * mi.modulus.v1.toInt + 2 ^ 124 * mi.modulus.v2.toInt +
      2 ^ 186 * mi.modulus.v3.toInt + 2 ^ 248 * mi.modulus.v4.toInt := rfl
    have hrv : val r = r.v0.toInt + 2 ^ 62 * r.v1.toInt + 2 ^ 124 * r.v2.toInt +
      2 ^ 186 * r.v3.toInt + 2 ^ 248 * r.v4.toInt := rfl
    simp only [val_mk, and_m62]
    obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := nfin_ftf r.v0.toInt r.v1.toInt r.v2.toInt r.v3.toInt r.v4.toInt
      mi.modulus.v0.toInt mi.modulus.v1.toInt mi.modulus.v2.toInt mi.modulus.v3.toInt mi.modulus.v4.toInt
      (val r) (val mi.modulus) x0.toInt x1.toInt x2.toInt x3.toInt x4.toInt w0.toInt w1.toInt w2.toInt w3.toInt
      w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt
      b3.toInt b4.toInt hrv hMv hrl.1 hrl.2.1 hrl.2.2.1 hrl.2.2.2 h1 h2 hMpos hMlt hA hx0 hx1 hx2 hx3 hx4
      hw0 hw1 hw2 hw3 hw4 hC hy0 hy1 hy2 hy3 hy4 V1 V2
    exact ⟨⟨g1, g2⟩, g3, g4, emod_of _ _ _ _ g5 g3 g4, low_mod _ _ _ _, g1, g2⟩

set_option maxHeartbeats 4000000 in
theorem norm_ff (chk : Bool) (r : S62) (sign : Int64) (mi : ModInfo) (hmi : MI mi)
    (hr : Limbs r) (hrl : Low r) (h1 : -2 * val mi.modulus < val r) (h2 : val r < val mi.modulus)
    (hA : ¬ r.v4.toInt < 0) (hB : ¬ sign.toInt < 0) :
    ∃ r', normalize_62 chk r sign mi = some r' ∧
      val r' = (if sign.toInt < 0 then -val r else val r) % val mi.modulus ∧ Low r' ∧ N62 r'.v4 := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hr
  obtain ⟨⟨hm0, hm1, hm2, hm3, hm4⟩, hMpos, hMlt, hinv⟩ := hmi
  have hsr : r.v4.toInt < 0 ↔ val r < 0 := by simp only [val, Low, N62] at hrl ⊢; omega
  have hM4 : -1 ≤ mi.modulus.v4.toInt ∧ mi.modulus.v4.toInt ≤ 257 := by
    have hMv : val mi.modulus = mi.modulus.v0.toInt + 2 ^ 62 * mi.modulus.v1.toInt + 2 ^ 124 * mi.modulus.v2.toInt +
      2 ^ 186 * mi.modulus.v3.toInt + 2 ^ 248 * mi.modulus.v4.toInt := rfl
    simp only [L62] at hm0 hm1 hm2 hm3
    omega
  have hr4' : -1024 ≤ r.v4.toInt ∧ r.v4.toInt ≤ 1024 := by
    have hrv : val r = r.v0.toInt + 2 ^ 62 * r.v1.toInt + 2 ^ 124 * r.v2.toInt +
      2 ^ 186 * r.v3.toInt + 2 ^ 248 * r.v4.toInt := rfl
    simp only [Low, N62] at hrl
    omega
  simp only [L62, Low, N62] at *
  simp only [normalize_62]
  simp only [sar63, and_ite, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  repeat nstep
  simp only [hA, hB, ite_false, xor_zero']
  iterate 14 nstep
  split
  · rename_i hC
    try simp only [hC, ite_true, ite_false]
    iterate 9 nstep
    rename_i x0 hx0 x1 hx1 x2 hx2 x3 hx3 x4 hx4 w0 hw0 w1 hw1 w2 hw2 w3 hw3 w4 hw4 a1 ha1 a2 ha2 a3 ha3 a4 ha4 y0 hy0 y1 hy1 y2 hy2 y3 hy3 y4 hy4 b1 hb1 b2 hb2 b3 hb3 b4 hb4
    have V1 := prop5 w0.toInt w1.toInt w2.toInt w3.toInt w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt ha1 ha2 ha3 ha4
    have V2 := prop5 y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt b3.toInt b4.toInt hb1 hb2 hb3 hb4
    clear ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
    apply norm_tail
    have hMv : val mi.modulus = mi.modulus.v0.toInt + 2 ^ 62 * mi.modulus.v1.toInt + 2 ^ 124 * mi.modulus.v2.toInt +
      2 ^ 186 * mi.modulus.v3.toInt + 2 ^ 248 * mi.modulus.v4.toInt := rfl
    have hrv : val r = r.v0.toInt + 2 ^ 62 * r.v1.toInt + 2 ^ 124 * r.v2.toInt +
      2 ^ 186 * r.v3.toInt + 2 ^ 248 * r.v4.toInt := rfl
    simp only [val_mk, and_m62]
    obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := nfin_fft r.v0.toInt r.v1.toInt r.v2.toInt r.v3.toInt r.v4.toInt
      mi.modulus.v0.toInt mi.modulus.v1.toInt mi.modulus.v2.toInt mi.modulus.v3.toInt mi.modulus.v4.toInt
      (val r) (val mi.modulus) x0.toInt x1.toInt x2.toInt x3.toInt x4.toInt w0.toInt w1.toInt w2.toInt w3.toInt
      w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt
      b3.toInt b4.toInt hrv hMv hrl.1 hrl.2.1 hrl.2.2.1 hrl.2.2.2 h1 h2 hMpos hMlt hA hx0 hx1 hx2 hx3 hx4
      hw0 hw1 hw2 hw3 hw4 hC hy0 hy1 hy2 hy3 hy4 V1 V2
    exact ⟨⟨g1, g2⟩, g3, g4, emod_of _ _ _ _ g5 g3 g4, low_mod _ _ _ _, g1, g2⟩
  · rename_i hC
    try simp only [hC, ite_true, ite_false]
    iterate 9 nstep
    rename_i x0 hx0 x1 hx1 x2 hx2 x3 hx3 x4 hx4 w0 hw0 w1 hw1 w2 hw2 w3 hw3 w4 hw4 a1 ha1 a2 ha2 a3 ha3 a4 ha4 y0 hy0 y1 hy1 y2 hy2 y3 hy3 y4 hy4 b1 hb1 b2 hb2 b3 hb3 b4 hb4
    have V1 := prop5 w0.toInt w1.toInt w2.toInt w3.toInt w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt ha1 ha2 ha3 ha4
    have V2 := prop5 y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt b3.toInt b4.toInt hb1 hb2 hb3 hb4
    clear ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4
    apply norm_tail
    have hMv : val mi.modulus = mi.modulus.v0.toInt + 2 ^ 62 * mi.modulus.v1.toInt + 2 ^ 124 * mi.modulus.v2.toInt +
      2 ^ 186 * mi.modulus.v3.toInt + 2 ^ 248 * mi.modulus.v4.toInt := rfl
    have hrv : val r = r.v0.toInt + 2 ^ 62 * r.v1.toInt + 2 ^ 124 * r.v2.toInt +
      2 ^ 186 * r.v3.toInt + 2 ^ 248 * r.v4.toInt := rfl
    simp only [val_mk, and_m62]
    obtain ⟨⟨g1, g2⟩, g3, g4, g5⟩ := nfin_fff r.v0.toInt r.v1.toInt r.v2.toInt r.v3.toInt r.v4.toInt
      mi.modulus.v0.toInt mi.modulus.v1.toInt mi.modulus.v2.toInt mi.modulus.v3.toInt mi.modulus.v4.toInt
      (val r) (val mi.modulus) x0.toInt x1.toInt x2.toInt x3.toInt x4.toInt w0.toInt w1.toInt w2.toInt w3.toInt
      w4.toInt a1.toInt a2.toInt a3.toInt a4.toInt y0.toInt y1.toInt y2.toInt y3.toInt y4.toInt b1.toInt b2.toInt
      b3.toInt b4.toInt hrv hMv hrl.1 hrl.2.1 hrl.2.2.1 hrl.2.2.2 h1 h2 hMpos hMlt hA hx0 hx1 hx2 hx3 hx4
      hw0 hw1 hw2 hw3 hw4 hC hy0 hy1 hy2 hy3 hy4 V1 V2
    exact ⟨⟨g1, g2⟩, g3, g4, emod_of _ _ _ _ g5 g3 g4, low_mod _ _ _ _, g1, g2⟩

end Modinv
