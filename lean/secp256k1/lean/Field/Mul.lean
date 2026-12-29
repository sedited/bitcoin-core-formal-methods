import Field.Spec

namespace Field

theorem pmul {a b A B : Nat} (ha : a < A) (hb : b < B) : a * b < A * B := Nat.mul_lt_mul'' ha hb

theorem expand_mul (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    (a0 + 2 ^ 52 * a1 + 2 ^ 104 * a2 + 2 ^ 156 * a3 + 2 ^ 208 * a4) *
      (b0 + 2 ^ 52 * b1 + 2 ^ 104 * b2 + 2 ^ 156 * b3 + 2 ^ 208 * b4) =
    a0 * b0 + 2 ^ 52 * (a0 * b1 + a1 * b0) + 2 ^ 104 * (a0 * b2 + a1 * b1 + a2 * b0) +
      2 ^ 156 * (a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) + 2 ^ 208 * (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1 + a4 * b0) +
      2 ^ 260 * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) + 2 ^ 312 * (a2 * b4 + a3 * b3 + a4 * b2) +
      2 ^ 364 * (a3 * b4 + a4 * b3) + 2 ^ 416 * (a4 * b4) := by
  grind

theorem cR : (68719492368 : UInt64).toNat = 68719492368 := rfl

theorem cR12 : ((68719492368 : UInt64) <<< 12).toNat = 281475040739328 := rfl

theorem cR4 : ((68719492368 : UInt64) >>> 4).toNat = 4294968273 := rfl

theorem lo52 (d : Nat) : (u128_to_u64 d &&& 4503599627370495).toNat = d % 2 ^ 52 := by
  msimp; omega

theorem lo64 (d : Nat) : (u128_to_u64 d).toNat = d % 2 ^ 64 := to_u64_toNat d

theorem shr48v (t : UInt64) : (t >>> 48).toNat = t.toNat / 2 ^ 48 := by msimp

theorem and48v (t : UInt64) : (t &&& ((4503599627370495 : UInt64) >>> 4)).toNat = t.toNat % 2 ^ 48 := by msimp

theorem lt49 {x c t : Nat} (h : x = c + t) (hc : c < 2 ^ 48) (ht : t < 2 ^ 48) : x < 2 ^ 49 - 1 := by omega

theorem mul_inner_spec (chk : Bool) (a b : L5) (ha0 : a.n0.toNat < 2 ^ 56) (ha1 : a.n1.toNat < 2 ^ 56)
    (ha2 : a.n2.toNat < 2 ^ 56) (ha3 : a.n3.toNat < 2 ^ 56) (ha4 : a.n4.toNat < 2 ^ 52)
    (hb0 : b.n0.toNat < 2 ^ 56) (hb1 : b.n1.toNat < 2 ^ 56) (hb2 : b.n2.toNat < 2 ^ 56) (hb3 : b.n3.toNat < 2 ^ 56)
    (hb4 : b.n4.toNat < 2 ^ 52) :
    ∃ r, mul_inner chk a b = some r ∧ val r % P = (val a * val b) % P ∧
      r.n0.toNat < 2 ^ 52 ∧ r.n1.toNat < 2 ^ 52 ∧ r.n2.toNat < 2 ^ 52 ∧ r.n3.toNat < 2 ^ 52 ∧
      r.n4.toNat < 2 ^ 49 - 1 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := a
  obtain ⟨b0, b1, b2, b3, b4⟩ := b
  simp only at *
  have p00 := pmul ha0 hb0
  have p01 := pmul ha0 hb1
  have p02 := pmul ha0 hb2
  have p03 := pmul ha0 hb3
  have p04 := pmul ha0 hb4
  have p10 := pmul ha1 hb0
  have p11 := pmul ha1 hb1
  have p12 := pmul ha1 hb2
  have p13 := pmul ha1 hb3
  have p14 := pmul ha1 hb4
  have p20 := pmul ha2 hb0
  have p21 := pmul ha2 hb1
  have p22 := pmul ha2 hb2
  have p23 := pmul ha2 hb3
  have p24 := pmul ha2 hb4
  have p30 := pmul ha3 hb0
  have p31 := pmul ha3 hb1
  have p32 := pmul ha3 hb2
  have p33 := pmul ha3 hb3
  have p34 := pmul ha3 hb4
  have p40 := pmul ha4 hb0
  have p41 := pmul ha4 hb1
  have p42 := pmul ha4 hb2
  have p43 := pmul ha4 hb3
  have p44 := pmul ha4 hb4
  simp only [mul_inner]
  repeat rw [vb_bind _ _ (by decide) (by msimp; omega)]
  simp only [u128_mul_eq]
  rw [accum_eq (r := a0.toNat * b3.toNat) (a := a1) (b := b2) (by omega)]
  rw [accum_eq (r := a0.toNat * b3.toNat + a1.toNat * b2.toNat) (a := a2) (b := b1) (by omega)]
  rw [accum_eq (r := a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat) (a := a3) (b := b0) (by omega)]
  generalize hd1 : a0.toNat * b3.toNat + a1.toNat * b2.toNat + a2.toNat * b1.toNat + a3.toNat * b0.toNat = d1
  have bd1 : d1 < 2 ^ 114 := by omega
  revert hd1
  rw [vb128_bind _ _ (by decide) (by omega), vb128_bind _ _ (by decide) (by omega), rshift_bind _ _ (by decide)]
  have hc1lo := lo64 (a4.toNat * b4.toNat)
  generalize u128_to_u64 (a4.toNat * b4.toNat) = c1lo at hc1lo ⊢
  have bc1lo : c1lo.toNat < 2 ^ 64 := by omega
  revert hc1lo
  rw [accum_eq (r := d1) (a := 68719492368) (b := c1lo) (by rw [cR]; omega), cR]
  generalize hd2 : d1 + 68719492368 * c1lo.toNat = d2
  have bd2 : d2 < 2 ^ 115 := by omega
  revert hd2
  generalize hc2 : a4.toNat * b4.toNat / 2 ^ 64 = c2
  have bc2 : c2 < 2 ^ 40 := by omega
  revert hc2
  rw [vb128_bind _ _ (by decide) (by omega), vb128_bind _ _ (by decide) (by omega), rshift_bind _ _ (by decide)]
  have ht3 := lo52 d2
  generalize u128_to_u64 d2 &&& 4503599627370495 = t3 at ht3 ⊢
  have bt3 : t3.toNat < 2 ^ 52 := by omega
  revert ht3
  rw [vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hd3 : d2 / 2 ^ 52 = d3
  have bd3 : d3 < 2 ^ 63 := by omega
  revert hd3
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [accum_eq (r := d3) (a := a0) (b := b4) (by omega)]
  rw [accum_eq (r := d3 + a0.toNat * b4.toNat) (a := a1) (b := b3) (by omega)]
  rw [accum_eq (r := d3 + a0.toNat * b4.toNat + a1.toNat * b3.toNat) (a := a2) (b := b2) (by omega)]
  rw [accum_eq (r := d3 + a0.toNat * b4.toNat + a1.toNat * b3.toNat + a2.toNat * b2.toNat) (a := a3) (b := b1)
    (by omega)]
  rw [accum_eq (r := d3 + a0.toNat * b4.toNat + a1.toNat * b3.toNat + a2.toNat * b2.toNat + a3.toNat * b1.toNat)
    (a := a4) (b := b0) (by omega)]
  generalize hd4 : d3 + a0.toNat * b4.toNat + a1.toNat * b3.toNat + a2.toNat * b2.toNat + a3.toNat * b1.toNat +
    a4.toNat * b0.toNat = d4
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hc2lo := lo64 c2
  generalize u128_to_u64 c2 = c2lo at hc2lo ⊢
  have bc2lo : c2lo.toNat < 2 ^ 40 := by omega
  revert hc2lo
  rw [accum_eq (r := d4) (a := (68719492368 : UInt64) <<< 12) (b := c2lo) (by rw [cR12]; omega), cR12]
  generalize hd5 : d4 + 281475040739328 * c2lo.toNat = d5
  have bd5 : d5 < 2 ^ 116 := by omega
  revert hd5
  rw [vb128_bind _ _ (by decide) (by omega), rshift_bind _ _ (by decide)]
  have ht4f := lo52 d5
  generalize u128_to_u64 d5 &&& 4503599627370495 = t4f at ht4f ⊢
  have bt4f : t4f.toNat < 2 ^ 52 := by omega
  revert ht4f
  rw [vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hd6 : d5 / 2 ^ 52 = d6
  have bd6 : d6 < 2 ^ 64 := by omega
  revert hd6
  rw [vb128_bind _ _ (by decide) (by omega)]
  have htx := shr48v t4f
  have ht4 := and48v t4f
  generalize t4f >>> 48 = tx at htx ⊢
  have btx : tx.toNat < 2 ^ 4 := by omega
  revert htx
  generalize t4f &&& ((4503599627370495 : UInt64) >>> 4) = t4 at ht4 ⊢
  have bt4 : t4.toNat < 2 ^ 48 := by omega
  revert ht4
  rw [vb_bind _ _ (by decide) (by msimp; omega), vb_bind _ _ (by decide) (by msimp; omega)]
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [accum_eq (r := d6) (a := a1) (b := b4) (by omega)]
  rw [accum_eq (r := d6 + a1.toNat * b4.toNat) (a := a2) (b := b3) (by omega)]
  rw [accum_eq (r := d6 + a1.toNat * b4.toNat + a2.toNat * b3.toNat) (a := a3) (b := b2) (by omega)]
  rw [accum_eq (r := d6 + a1.toNat * b4.toNat + a2.toNat * b3.toNat + a3.toNat * b2.toNat) (a := a4) (b := b1)
    (by omega)]
  generalize hd7 : d6 + a1.toNat * b4.toNat + a2.toNat * b3.toNat + a3.toNat * b2.toNat + a4.toNat * b1.toNat = d7
  have bd7 : d7 < 2 ^ 114 := by omega
  revert hd7
  rw [vb128_bind _ _ (by decide) (by omega), rshift_bind _ _ (by decide)]
  have hu0a := lo52 d7
  generalize u128_to_u64 d7 &&& 4503599627370495 = u0a at hu0a ⊢
  have bu0a : u0a.toNat < 2 ^ 52 := by omega
  revert hu0a
  rw [vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hd8 : d7 / 2 ^ 52 = d8
  have bd8 : d8 < 2 ^ 62 := by omega
  revert hd8
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [shl4_or u0a tx (by omega) (by omega)]
  have hu0 : (u0a * 16 + tx).toNat = u0a.toNat * 16 + tx.toNat := by msimp; omega
  generalize u0a * 16 + tx = u0 at hu0 ⊢
  have bu0 : u0.toNat < 2 ^ 56 := by omega
  revert hu0
  rw [vb_bind _ _ (by decide) (by msimp; omega)]
  rw [accum_eq (r := a0.toNat * b0.toNat) (a := u0) (b := (68719492368 : UInt64) >>> 4) (by rw [cR4]; omega), cR4]
  generalize hc4 : a0.toNat * b0.toNat + u0.toNat * 4294968273 = c4
  have bc4 : c4 < 2 ^ 113 := by omega
  revert hc4
  rw [vb128_bind _ _ (by decide) (by omega), rshift_bind _ _ (by decide)]
  have hr0 := lo52 c4
  generalize u128_to_u64 c4 &&& 4503599627370495 = r0 at hr0 ⊢
  have br0 : r0.toNat < 2 ^ 52 := by omega
  revert hr0
  rw [vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hc5 : c4 / 2 ^ 52 = c5
  have bc5 : c5 < 2 ^ 61 := by omega
  revert hc5
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [accum_eq (r := c5) (a := a0) (b := b1) (by omega)]
  rw [accum_eq (r := c5 + a0.toNat * b1.toNat) (a := a1) (b := b0) (by omega)]
  generalize hc6 : c5 + a0.toNat * b1.toNat + a1.toNat * b0.toNat = c6
  have bc6 : c6 < 2 ^ 114 := by omega
  revert hc6
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [accum_eq (r := d8) (a := a2) (b := b4) (by omega)]
  rw [accum_eq (r := d8 + a2.toNat * b4.toNat) (a := a3) (b := b3) (by omega)]
  rw [accum_eq (r := d8 + a2.toNat * b4.toNat + a3.toNat * b3.toNat) (a := a4) (b := b2) (by omega)]
  generalize hd9 : d8 + a2.toNat * b4.toNat + a3.toNat * b3.toNat + a4.toNat * b2.toNat = d9
  have bd9 : d9 < 2 ^ 114 := by omega
  revert hd9
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hd9lo := lo52 d9
  generalize u128_to_u64 d9 &&& 4503599627370495 = d9lo at hd9lo ⊢
  have bd9lo : d9lo.toNat < 2 ^ 52 := by omega
  revert hd9lo
  rw [accum_eq (r := c6) (a := d9lo) (b := 68719492368) (by rw [cR]; omega), cR]
  generalize hc7 : c6 + d9lo.toNat * 68719492368 = c7
  have bc7 : c7 < 2 ^ 115 := by omega
  revert hc7
  rw [rshift_bind _ _ (by decide), vb128_bind _ _ (by decide) (by omega)]
  generalize hd10 : d9 / 2 ^ 52 = d10
  have bd10 : d10 < 2 ^ 62 := by omega
  revert hd10
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hr1 := lo52 c7
  generalize u128_to_u64 c7 &&& 4503599627370495 = r1 at hr1 ⊢
  have br1 : r1.toNat < 2 ^ 52 := by omega
  revert hr1
  rw [rshift_bind _ _ (by decide), vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hc8 : c7 / 2 ^ 52 = c8
  have bc8 : c8 < 2 ^ 63 := by omega
  revert hc8
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [accum_eq (r := c8) (a := a0) (b := b2) (by omega)]
  rw [accum_eq (r := c8 + a0.toNat * b2.toNat) (a := a1) (b := b1) (by omega)]
  rw [accum_eq (r := c8 + a0.toNat * b2.toNat + a1.toNat * b1.toNat) (a := a2) (b := b0) (by omega)]
  generalize hc9 : c8 + a0.toNat * b2.toNat + a1.toNat * b1.toNat + a2.toNat * b0.toNat = c9
  have bc9 : c9 < 2 ^ 114 := by omega
  revert hc9
  rw [vb128_bind _ _ (by decide) (by omega)]
  rw [accum_eq (r := d10) (a := a3) (b := b4) (by omega)]
  rw [accum_eq (r := d10 + a3.toNat * b4.toNat) (a := a4) (b := b3) (by omega)]
  generalize hd11 : d10 + a3.toNat * b4.toNat + a4.toNat * b3.toNat = d11
  have bd11 : d11 < 2 ^ 114 := by omega
  revert hd11
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hd11lo := lo64 d11
  generalize u128_to_u64 d11 = d11lo at hd11lo ⊢
  have bd11lo : d11lo.toNat < 2 ^ 64 := by omega
  revert hd11lo
  rw [accum_eq (r := c9) (a := 68719492368) (b := d11lo) (by rw [cR]; omega), cR]
  generalize hc10 : c9 + 68719492368 * d11lo.toNat = c10
  have bc10 : c10 < 2 ^ 115 := by omega
  revert hc10
  rw [rshift_bind _ _ (by decide), vb128_bind _ _ (by decide) (by omega)]
  generalize hd12 : d11 / 2 ^ 64 = d12
  have bd12 : d12 < 2 ^ 50 := by omega
  revert hd12
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hr2 := lo52 c10
  generalize u128_to_u64 c10 &&& 4503599627370495 = r2 at hr2 ⊢
  have br2 : r2.toNat < 2 ^ 52 := by omega
  revert hr2
  rw [rshift_bind _ _ (by decide), vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hc11 : c10 / 2 ^ 52 = c11
  have bc11 : c11 < 2 ^ 63 := by omega
  revert hc11
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hd12lo := lo64 d12
  generalize u128_to_u64 d12 = d12lo at hd12lo ⊢
  have bd12lo : d12lo.toNat < 2 ^ 50 := by omega
  revert hd12lo
  rw [accum_eq (r := c11) (a := (68719492368 : UInt64) <<< 12) (b := d12lo) (by rw [cR12]; omega), cR12]
  rw [accum_u64_eq (r := c11 + 281475040739328 * d12lo.toNat) (a := t3) (by omega)]
  generalize hc12 : c11 + 281475040739328 * d12lo.toNat + t3.toNat = c12
  have bc12 : c12 < 2 ^ 100 := by omega
  revert hc12
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hr3 := lo52 c12
  generalize u128_to_u64 c12 &&& 4503599627370495 = r3 at hr3 ⊢
  have br3 : r3.toNat < 2 ^ 52 := by omega
  revert hr3
  rw [rshift_bind _ _ (by decide), vb_bind _ _ (by decide) (by msimp; omega)]
  generalize hc13 : c12 / 2 ^ 52 = c13
  have bc13 : c13 < 2 ^ 48 := by omega
  revert hc13
  rw [vb128_bind _ _ (by decide) (by omega)]
  have hr4 : (u128_to_u64 c13 + t4).toNat = c13 + t4.toNat := by
    rw [UInt64.toNat_add, lo64]; omega
  generalize u128_to_u64 c13 + t4 = r4 at hr4 ⊢
  have br4 : r4.toNat < 2 ^ 49 := by omega
  revert hr4
  rw [vb_bind _ _ (by decide) (by msimp; omega)]
  intro hr4 hc13 hr3 hc12 hd12lo hc11 hr2 hd12 hc10 hd11lo hd11 hc9 hc8 hr1 hd10 hc7 hd9lo hd9 hc6 hc5 hr0 hc4 hu0 hd8 hu0a
    hd7 ht4 htx hd6 ht4f hd5 hc2lo hd3 ht3 hc2 hd2 hc1lo hd1
  refine ⟨_, rfl, ?_, br0, br1, br2, br3, lt49 hr4 bc13 bt4⟩
  clear ha0 ha1 ha2 ha3 ha4 hb0 hb1 hb2 hb3 hb4 p00 p01 p02 p03 p04 p10 p11 p12 p13 p14 p20 p21 p22 p23 p24 p30 p31 p32
    p33 p34 p40 p41 p42 p43 p44 bd1 bc1lo bd2 bt3 bd3 bc2lo bd5 bt4f bd6 btx bt4 bd7 bu0a bd8 bu0 bc4 br0 bc5 bc6 bd9 bd9lo
    bc7 bd10 br1 bc8 bc9 bd11 bd11lo bc10 br2 bc11 bd12lo bc12 br3 bc13 br4
  have key : val ⟨a0, a1, a2, a3, a4⟩ * val ⟨b0, b1, b2, b3, b4⟩ = val ⟨r0, r1, r2, r3, r4⟩ + P * (16 * d6 +
      16 * (a1.toNat * b4.toNat) + 16 * (a2.toNat * b3.toNat) + 16 * (a3.toNat * b2.toNat) +
      16 * (a4.toNat * b1.toNat) + 72057594037927936 * (a2.toNat * b4.toNat) +
      72057594037927936 * (a3.toNat * b3.toNat) + 72057594037927936 * (a4.toNat * b2.toNat) +
      324518553658426726783156020576256 * (a3.toNat * b4.toNat) +
      324518553658426726783156020576256 * (a4.toNat * b3.toNat) +
      1461501637330902918203684832716283019655932542976 * (a4.toNat * b4.toNat) + tx.toNat) := by
    simp only [val, P]
    rw [expand_mul]
    omega
  rw [key, Nat.add_mul_mod_self_left]

end Field
