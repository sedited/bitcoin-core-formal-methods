import Scalar.Shift
import Scalar.Ops2

namespace Scalar

open Modinv Field

def LAM : Nat := 37718080363155996902926221483475020450927657555482586988616620542887997980018
def A1 : Nat := 64502973549206556628585045361533709077
def MB1 : Nat := 303414439467246543595250775667605759171
def A2 : Nat := 367917413016453100223835821029139468248
def B2 : Nat := 64502973549206556628585045361533709077
def G1 : Nat := 21949224512762693861512883645436906316123769664773102907882521278123970637873
def G2 : Nat := 103246583619904461035481197785446227098457807945486720222659797044629401272177
def K1B : Nat := 216210193282829828426210433195336588663
def K2B : Nat := 183958706508226550111917910514569734125

theorem sv_lambda : sval const_lambda = LAM := by decide
theorem sv_mb1 : sval minus_b1 = MB1 := by decide
theorem sv_mb2 : sval minus_b2 = N - B2 := by decide
theorem sv_g1 : sval g1 = G1 := by decide
theorem sv_g2 : sval g2 = G2 := by decide

theorem k1_bound_bytes : bval k1_bound = K1B ∧ k1_bound.length = 32 := by decide
theorem k2_bound_bytes : bval k2_bound = K2B ∧ k2_bound.length = 32 := by decide
theorem beta_cube : (55594575648329892869085402983802832744385952214688224221778511981742606582254 ^ 3) %
    115792089237316195423570985008687907853269984665640564039457584007908834671663 = 1 := by decide

theorem k2_lin (k C1 C2 : Nat) (hk : k < N) (h1 : C1 = (k * G1 + 2 ^ 383) / 2 ^ 384)
    (h2 : C2 = (k * G2 + 2 ^ 383) / 2 ^ 384) :
    -(K2B : Int) < (C1 : Int) * MB1 - (C2 : Int) * B2 ∧ (C1 : Int) * MB1 - (C2 : Int) * B2 < K2B := by
  simp only [N, G1, G2, K2B, MB1, B2] at *
  omega

theorem k1_lin (k C1 C2 : Nat) (hk : k < N) (h1 : C1 = (k * G1 + 2 ^ 383) / 2 ^ 384)
    (h2 : C2 = (k * G2 + 2 ^ 383) / 2 ^ 384) :
    -(K1B : Int) < (k : Int) - (C1 : Int) * A1 - (C2 : Int) * A2 ∧ (k : Int) - (C1 : Int) * A1 - (C2 : Int) * A2 < K1B := by
  simp only [N, G1, G2, K1B, A1, A2] at *
  omega

theorem cong_r2 (C1 C2 R2 : Nat) (hR2 : R2 = (C1 * MB1 % N + C2 * (N - B2) % N) % N) :
    ((R2 : Int) - ((C1 : Int) * MB1 - (C2 : Int) * B2)) % N = 0 := by
  simp only [N, MB1, B2] at *
  omega

theorem cong_r1 (k C1 C2 R2 R1 : Nat) (h2 : ((R2 : Int) - ((C1 : Int) * MB1 - (C2 : Int) * B2)) % N = 0)
    (hR1 : R1 = ((N - R2 * LAM % N) % N + k) % N) :
    ((R1 : Int) - ((k : Int) - (C1 : Int) * A1 - (C2 : Int) * A2)) % N = 0 := by
  simp only [N, MB1, B2, LAM, A1, A2] at *
  omega

theorem sum_r (k R2 R1 : Nat) (hk : k < N) (hR1 : R1 = ((N - R2 * LAM % N) % N + k) % N) :
    (R2 * LAM % N + R1) % N = k := by
  simp only [N, LAM] at *
  omega

theorem mod_rep (R : Nat) (K : Int) (B : Nat) (hR : R < N) (hRK : ((R : Int) - K) % N = 0) (hK1 : -(B : Int) < K)
    (hK2 : K < B) (hB : 2 * B < N) : R < B ∨ (N - R) % N < B := by
  simp only [N] at *
  omega

theorem round384_eq (x : Nat) : x / 2 ^ 384 + x / 2 ^ (384 - 1) % 2 = (x + 2 ^ 383) / 2 ^ 384 := by omega

theorem foldl_acc (l : List UInt8) : ∀ c, l.foldl (fun acc b => acc * 256 + b.toNat) c =
    c * 256 ^ l.length + l.foldl (fun acc b => acc * 256 + b.toNat) 0 := by
  induction l with
  | nil => intro c; simp
  | cons x xs ih =>
    intro c
    simp only [List.foldl, List.length_cons]
    rw [ih, ih (0 * 256 + x.toNat), Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (256 ^ xs.length) 256]
    omega

theorem bval_cons (x : UInt8) (xs : List UInt8) : bval (x :: xs) = x.toNat * 256 ^ xs.length + bval xs := by
  simp only [bval, List.foldl]
  rw [foldl_acc]
  simp

theorem bval_lt : ∀ l : List UInt8, bval l < 256 ^ l.length
  | [] => by simp [bval]
  | x :: xs => by
    rw [bval_cons, List.length_cons, Nat.pow_succ]
    have h1 := bval_lt xs
    have h2 : x.toNat ≤ 255 := by have := x.toNat_lt; omega
    have h3 : x.toNat * 256 ^ xs.length ≤ 255 * 256 ^ xs.length := Nat.mul_le_mul_right _ h2
    omega

theorem memcmp_lt : ∀ l1 l2 : List UInt8, l1.length = l2.length → (memcmp_var l1 l2 < 0 ↔ bval l1 < bval l2)
  | [], [], _ => by simp [memcmp_var, bval]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := memcmp_lt xs ys h
    have hx := bval_lt xs
    have hy := bval_lt ys
    rw [h] at hx
    rw [bval_cons, bval_cons, h]
    generalize 256 ^ ys.length = Q at hx hy
    simp only [memcmp_var]
    by_cases hxy : x.toNat = y.toNat
    · rw [ite_eq_right (by simp [hxy]), ih, hxy]
      omega
    · rw [ite_eq_left (by simp only [bne_iff_ne, ne_eq]; omega)]
      rcases Nat.lt_or_gt_of_ne hxy with c | c
      · have : (x.toNat + 1) * Q ≤ y.toNat * Q := Nat.mul_le_mul_right _ c
        rw [Nat.succ_mul] at this
        constructor <;> intro <;> omega
      · have : (y.toNat + 1) * Q ≤ x.toNat * Q := Nat.mul_le_mul_right _ c
        rw [Nat.succ_mul] at this
        constructor <;> intro <;> omega

theorem bound_check (chk : Bool) (r : Sc) (hr : sval r < N) (bnd : List UInt8) (B : Nat) (hb : bval bnd = B)
    (hl : bnd.length = 32) (hok : sval r < B ∨ (N - sval r) % N < B) :
    ∃ b1 b2, get_b32 chk r = some b1 ∧ (∃ s, negate chk r = some s ∧ get_b32 chk s = some b2) ∧
      (decide (memcmp_var b1 bnd < 0) || decide (memcmp_var b2 bnd < 0)) = true := by
  obtain ⟨s, hs, hsv⟩ := negate_spec chk r hr
  have hsl : sval s < N := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨b1, hb1, l1, v1⟩ := get_b32_spec chk r hr
  obtain ⟨b2, hb2, l2, v2⟩ := get_b32_spec chk s hsl
  refine ⟨b1, b2, hb1, ⟨s, hs, hb2⟩, ?_⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rw [memcmp_lt _ _ (by rw [l1, hl]), memcmp_lt _ _ (by rw [l2, hl]), v1, v2, hsv, hb]
  exact hok

theorem split_lambda_spec (chk : Bool) (k : Sc) (hk : sval k < N) :
    ∃ r1 r2, split_lambda chk k = some (r1, r2) ∧ sval r1 < N ∧ sval r2 < N ∧
      (sval r1 + sval r2 * LAM) % N = sval k ∧
      (sval r1 < K1B ∨ (N - sval r1) % N < K1B) ∧ (sval r2 < K2B ∨ (N - sval r2) % N < K2B) := by
  have hg1 : sval g1 < N := by rw [sv_g1]; decide
  have hg2 : sval g2 < N := by rw [sv_g2]; decide
  have hb1 : sval minus_b1 < N := by rw [sv_mb1]; decide
  have hb2 : sval minus_b2 < N := by rw [sv_mb2]; decide
  have hlam : sval const_lambda < N := by rw [sv_lambda]; decide
  obtain ⟨c1, hc1, ec1⟩ := mul_shift_var_spec chk k g1 384 hk hg1 (by decide) (by decide)
  obtain ⟨c2, hc2, ec2⟩ := mul_shift_var_spec chk k g2 384 hk hg2 (by decide) (by decide)
  rw [sv_g1, show (384 : UInt32).toNat = 384 from rfl, round384_eq] at ec1
  rw [sv_g2, show (384 : UInt32).toNat = 384 from rfl, round384_eq] at ec2
  have hc1l : sval c1 < N := by rw [ec1]; simp only [N, G1] at *; omega
  have hc2l : sval c2 < N := by rw [ec2]; simp only [N, G2] at *; omega
  obtain ⟨c1', hc1', ec1'⟩ := mul_spec chk c1 minus_b1 hc1l hb1
  obtain ⟨c2', hc2', ec2'⟩ := mul_spec chk c2 minus_b2 hc2l hb2
  have hc1'l : sval c1' < N := by rw [ec1']; exact Nat.mod_lt _ (by decide)
  have hc2'l : sval c2' < N := by rw [ec2']; exact Nat.mod_lt _ (by decide)
  obtain ⟨r2, hr2, er2⟩ := add_spec chk c1' c2' hc1'l hc2'l
  have hr2l : sval r2 < N := by rw [er2]; exact Nat.mod_lt _ (by decide)
  obtain ⟨r1a, hr1a, er1a⟩ := mul_spec chk r2 const_lambda hr2l hlam
  have hr1al : sval r1a < N := by rw [er1a]; exact Nat.mod_lt _ (by decide)
  obtain ⟨r1b, hr1b, er1b⟩ := negate_spec chk r1a hr1al
  have hr1bl : sval r1b < N := by rw [er1b]; exact Nat.mod_lt _ (by decide)
  obtain ⟨r1, hr1, er1⟩ := add_spec chk r1b k hr1bl hk
  have hr1l : sval r1 < N := by rw [er1]; exact Nat.mod_lt _ (by decide)
  have eR2 : sval r2 = (sval c1 * MB1 % N + sval c2 * (N - B2) % N) % N := by
    rw [er2, ec1', ec2', sv_mb1, sv_mb2]
  have eR1 : sval r1 = ((N - sval r2 * LAM % N) % N + sval k) % N := by
    rw [er1, er1b, er1a, sv_lambda]
  have q2 := cong_r2 _ _ _ eR2
  have q1 := cong_r1 _ _ _ _ _ q2 eR1
  obtain ⟨b1lo, b1hi⟩ := k1_lin _ _ _ hk ec1 ec2
  obtain ⟨b2lo, b2hi⟩ := k2_lin _ _ _ hk ec1 ec2
  have m1 := mod_rep _ _ K1B hr1l q1 b1lo b1hi (by decide)
  have m2 := mod_rep _ _ K2B hr2l q2 b2lo b2hi (by decide)
  have hsum := sum_r _ _ _ hk eR1
  simp only [split_lambda]
  rw [sv_bind chk k _ hk, hc1, obind, hc2, obind, hc1', obind, hc2', obind, hr2, obind, hr1a, obind, hr1b, obind, hr1,
    obind, sv_bind chk r1 _ hr1l, sv_bind chk r2 _ hr2l]
  refine ⟨r1, r2, ?_, hr1l, hr2l, ?_, m1, m2⟩
  · cases chk
    · rfl
    · simp only [ite_true]
      obtain ⟨s, hs, es⟩ := mul_spec true const_lambda r2 hlam hr2l
      have hsl : sval s < N := by rw [es]; exact Nat.mod_lt _ (by decide)
      obtain ⟨s', hs', es'⟩ := add_spec true s r1 hsl hr1l
      have hs'l : sval s' < N := by rw [es']; exact Nat.mod_lt _ (by decide)
      have heq : sval s' = sval k := by
        rw [es', es, sv_lambda, Nat.mul_comm LAM]
        exact hsum
      obtain ⟨x1, x2, gx1, ⟨t1, ht1, gx2⟩, cx⟩ := bound_check true r1 hr1l k1_bound K1B k1_bound_bytes.1
        k1_bound_bytes.2 m1
      obtain ⟨y1, y2, gy1, ⟨t2, ht2, gy2⟩, cy⟩ := bound_check true r2 hr2l k2_bound K2B k2_bound_bytes.1
        k2_bound_bytes.2 m2
      simp only [split_lambda_verify]
      rw [hs, obind, hs', obind, eq_spec true s' k hs'l hk, obind, vbind _ (by simp [heq]), ht1, obind, gx1, obind,
        gx2, obind, vbind _ cx, ht2, obind, gy1, obind, gy2, obind, vbind _ cy]
      rfl
  · rw [Nat.mul_comm (sval r2) LAM] at hsum ⊢
    simp only [N, LAM] at hsum ⊢
    omega

theorem split_lambda_128 (r : Nat) (B : Nat) (hB : B ≤ 2 ^ 128) (h : r < B ∨ (N - r) % N < B) :
    r < 2 ^ 128 ∨ (N - r) % N < 2 ^ 128 := by omega

theorem split_offset (r : Nat) (hr : r < N) (h : r < 2 ^ 128 ∨ (N - r) % N < 2 ^ 128) :
    (r + 2 ^ 128) % N < 2 ^ 129 := by
  simp only [N] at *; omega

theorem split_high (r : Nat) (hr : r < N) (h : r < 2 ^ 128 ∨ (N - r) % N < 2 ^ 128) :
    (NH < r → N - r < 2 ^ 128) ∧ (¬ NH < r → r < 2 ^ 128) := by
  simp only [N, NH] at *; omega

theorem split_bit255 (r : Nat) (hr : r < N) (h : r < 2 ^ 128 ∨ (N - r) % N < 2 ^ 128) :
    (2 ^ 255 ≤ r → N - r < 2 ^ 128) ∧ (r < 2 ^ 255 → r < 2 ^ 128) := by
  simp only [N] at *; omega

end Scalar
