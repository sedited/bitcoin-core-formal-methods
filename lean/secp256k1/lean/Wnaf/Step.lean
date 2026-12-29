import Wnaf.StepInv
import Scalar.Ops3
import Scalar.BitsVar

namespace Wnaf

open Scalar Modinv

theorem i32_ok (x : Int) (h1 : -2 ^ 31 ≤ x) (h2 : x < 2 ^ 31) : i32 x = some x := by
  unfold i32; rw [ite_eq_left ⟨h1, h2⟩]

theorem u32_of (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : (UInt32.ofInt x).toNat = x.toNat :=
  u32_ofInt x h0 h1

theorem wset_ok (len : Int) (a : Nat → Int) (i v : Int) (h0 : 0 ≤ i) (h1 : i < len) :
    wset len a i v = some (fun j => if j = i.toNat then v else a j) := by
  simp only [wset]; split <;> simp_all

structure Ctx (len w v : Nat) (s : Sc) : Prop where
  sv : sval s = v
  vN : v < N
  len1 : 1 ≤ len
  len256 : len ≤ 256
  w2 : 2 ≤ w
  w30 : w ≤ 30
  fit : v < 2 ^ (len - 1)

theorem bit1 (chk : Bool) (s : Sc) (b : Nat) (hs : sval s < N) (hb : b < 256) :
    ∃ x, get_bits_limb32 chk s (UInt32.ofInt b) 1 = some x ∧ x.toNat = sval s / 2 ^ b % 2 := by
  have hu : (UInt32.ofInt b).toNat = b := by rw [u32_of _ (by omega) (by omega)]; simp
  obtain ⟨x, hx, ex⟩ := get_bits_limb32_spec chk s (UInt32.ofInt b) 1 hs (by decide) (by decide)
    (by rw [hu]; simp; omega) (by rw [hu]; simp)
  refine ⟨x, hx, ?_⟩
  rw [ex, hu]; simp

theorem step_skip (chk : Bool) (len w v : Nat) (s : Sc) (sign : Int) (st : WSt)
    (C : Ctx len w v s) (hI : Inv len w v sign st) (hb : st.bit < len)
    (hbit : ((v / 2 ^ st.bit.toNat % 2 : Nat) : Int) = st.carry) :
    ∃ st', wbody chk len w s sign st = some st' ∧ Inv len w v sign st' ∧ st.bit < st'.bit ∧
      (st'.bit = len → st'.carry = 0) := by
  have hbn : st.bit.toNat < 256 := by have := C.len256; omega
  obtain ⟨x, hx, ex⟩ := bit1 chk s st.bit.toNat (C.sv ▸ C.vN) hbn
  have hof : (st.bit.toNat : Int) = st.bit := by have := hI.bit0; omega
  rw [hof] at hx
  rw [C.sv] at ex
  have hsk : ((x.toNat : Nat) : Int) = st.carry := by rw [ex]; exact hbit
  refine ⟨⟨st.wnaf, st.bit + 1, st.carry, st.last⟩, ?_, ?_, by dsimp only; omega, ?_⟩
  · simp only [wbody, hx, Option.bind_eq_bind, Option.bind_some, hsk, ite_true]
    rw [i32_ok _ (by have := hI.bit0; omega) (by have := C.len256; omega)]
    rfl
  · have hbt : (st.bit + 1).toNat = st.bit.toNat + 1 := by have := hI.bit0; omega
    have hb0 := hI.bit0
    exact {
      sign1 := hI.sign1
      bit0 := by dsimp only; omega
      bitle := by dsimp only; omega
      carry01 := hI.carry01
      recon := by
        dsimp only
        rw [hbt]
        simp only [wsum]
        have hz : st.wnaf st.bit.toNat = 0 := hI.zeros _ (by omega) (by omega)
        rw [hz]
        have := skip_inv v st.bit.toNat (sign * wsum st.wnaf st.bit.toNat) st.carry hbit hI.recon
        grind
      zeros := by
        dsimp only
        intro i h1 h2
        exact hI.zeros i (by omega) h2
      digits := by
        dsimp only
        intro i h1 h2
        rcases Int.lt_or_le (i : Int) st.bit with h | h
        · exact hI.digits i h h2
        · exact absurd (hI.zeros i h (by omega)) h2
      spaced := by
        dsimp only
        intro i j hij hj hi hjn
        rcases Int.lt_or_le (j : Int) st.bit with h | h
        · exact hI.spaced i j hij h hi hjn
        · exact absurd (hI.zeros j h (by omega)) hjn
      gap := by
        dsimp only
        intro i h1 h2
        rcases Int.lt_or_le (i : Int) st.bit with h | h
        · rcases hI.gap i h h2 with g | g
          · left; omega
          · omega
        · exact absurd (hI.zeros i h (by omega)) h2
      lastlt := by have := hI.lastlt; dsimp only; omega
      lastm := hI.lastm
      lastnz := hI.lastnz
      above := hI.above }
  · intro he
    dsimp only at he ⊢
    rcases hI.carry01 with hc | hc
    · exact hc
    · have hl : st.bit.toNat = len - 1 := by omega
      rw [hl] at hbit
      have := end_carry_skip v len (v / 2 ^ (len - 1) % 2) C.fit rfl
      omega

theorem step_digit (chk : Bool) (len w v : Nat) (s : Sc) (sign : Int) (st : WSt)
    (C : Ctx len w v s) (hI : Inv len w v sign st) (hb : st.bit < len)
    (hbit : ((v / 2 ^ st.bit.toNat % 2 : Nat) : Int) ≠ st.carry) :
    ∃ st', wbody chk len w s sign st = some st' ∧ Inv len w v sign st' ∧ st.bit < st'.bit ∧
      (st'.bit = len → st'.carry = 0) := by
  have hb0 := hI.bit0
  have hw2 := C.w2
  have hw30 := C.w30
  have hl256 := C.len256
  have hc01 := hI.carry01
  have hs1 := hI.sign1
  have hbn : st.bit.toNat < 256 := by omega
  obtain ⟨x, hx, ex⟩ := bit1 chk s st.bit.toNat (C.sv ▸ C.vN) hbn
  have hof : (st.bit.toNat : Int) = st.bit := by omega
  rw [hof] at hx
  rw [C.sv] at ex
  obtain ⟨b, hbdef⟩ : ∃ b, b = st.bit.toNat := ⟨_, rfl⟩
  rw [← hbdef] at hbit ex
  obtain ⟨now, hnow⟩ : ∃ now, now = min w (len - b) := ⟨_, rfl⟩
  have hnow1 : 1 ≤ now := by rw [hnow]; omega
  have hnoww : now ≤ w := by rw [hnow]; exact Nat.min_le_left _ _
  have hnowe : now < w → b + now = len := by intro h; rw [hnow] at h ⊢; omega
  have hnowl : b + now ≤ len := by rw [hnow]; omega
  have hnowI : (if (w : Int) > len - st.bit then (len : Int) - st.bit else w) = (now : Int) := by
    rw [hnow]; split <;> omega
  obtain ⟨bits, hbits⟩ : ∃ bits, bits = v / 2 ^ b % 2 ^ now := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = st.carry.toNat := ⟨_, rfl⟩
  have hc1 : c ≤ 1 := by omega
  have hcI : (c : Int) = st.carry := by omega
  have hlow : bits % 2 = v / 2 ^ b % 2 := by rw [hbits]; exact window_low_bit v b now (by omega)
  have hne' : v / 2 ^ b % 2 ≠ c := by intro e; apply hbit; rw [e]; exact hcI
  have hne : bits % 2 ≠ c := by rw [hlow]; exact hne'
  have hbitslt : bits < 2 ^ now := by rw [hbits]; exact window_bits_lt v b now
  obtain ⟨word, hword⟩ : ∃ word, word = bits + c := ⟨_, rfl⟩
  have hwodd : word % 2 = 1 := by rw [hword]; exact word_odd bits c hc1 hne
  have hwle : word ≤ 2 ^ now - 1 := by rw [hword]; exact word_le bits c now (by omega) hc1 hne hbitslt
  have hpn : 2 ^ now ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hnoww
  have hpw : 2 ^ w ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hw30
  have hpw1 : 2 ^ (w - 1) ≤ 2 ^ 29 := Nat.pow_le_pow_right (by decide) (by omega)
  have hpwI : (2 : Int) ^ w ≤ 2 ^ 30 := by exact_mod_cast hpw
  have hpw1I : (2 : Int) ^ (w - 1) ≤ 2 ^ 29 := by exact_mod_cast hpw1
  have hcar := carry_iff word w hw2 (by omega)
  obtain ⟨cout, hcout⟩ : ∃ cout : Nat, cout = if 2 ^ (w - 1) ≤ word then 1 else 0 := ⟨_, rfl⟩
  have hcout01 : cout ≤ 1 := by rw [hcout]; split <;> omega
  have hwt : ((w : Int) - 1).toNat = w - 1 := by omega
  have hcoutI : ((word : Int) / 2 ^ ((w : Int) - 1).toNat % 2) = (cout : Int) := by
    rw [hwt]
    have hcast : ((word : Int) / 2 ^ (w - 1) % 2) = ((word / 2 ^ (w - 1) % 2 : Nat) : Int) := by norm_cast
    rw [hcast, hcout]
    by_cases h : 2 ^ (w - 1) ≤ word
    · rw [ite_eq_left h, hcar.mpr h]
    · rw [ite_eq_right h]
      have h1 : word / 2 ^ (w - 1) % 2 ≠ 1 := fun e => h (hcar.mp e)
      have h2 : word / 2 ^ (w - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
      have h3 : word / 2 ^ (w - 1) % 2 = 0 := by omega
      rw [h3]
  have hcoutz : now < w → cout = 0 := by
    intro h
    have hend := hnowe h
    have := end_carry_digit v len b now w c hc1 hw2 hnow1 hnoww C.fit hend hne'
    rw [hcout, ite_eq_right (by rw [hword, hbits]; omega)]
  obtain ⟨d, hd⟩ : ∃ d : Int, d = (word : Int) - (cout : Int) * 2 ^ w := ⟨_, rfl⟩
  have hdig : Digit w d := by
    have := digit_facts word w hw2 hwodd (by omega)
    rw [hd, hcout]; exact this
  obtain ⟨hdodd, hdlo, hdhi⟩ := hdig
  have hsh : 0 ≤ (cout : Int) * 2 ^ w ∧ (cout : Int) * 2 ^ w ≤ 2 ^ 30 := by
    rcases (by omega : cout = 0 ∨ cout = 1) with h | h <;> rw [h]
    · simp
    · simp only [Int.natCast_one, Int.one_mul]; exact ⟨by exact_mod_cast Nat.zero_le (2 ^ w), hpwI⟩
  have hsd : -2 ^ 31 ≤ sign * d ∧ sign * d < 2 ^ 31 := by
    rcases hs1 with h | h <;> rw [h] <;> omega
  obtain ⟨g, hg, eg⟩ := get_bits_var_spec chk s (UInt32.ofInt st.bit) (UInt32.ofInt now) (C.sv ▸ C.vN)
    (by rw [u32_of _ (by omega) (by omega)]; omega)
    (by rw [u32_of _ (by omega) (by omega)]; omega)
    (by rw [u32_of _ (by omega) (by omega), u32_of _ (by omega) (by omega)]; omega)
  rw [u32_of _ (by omega) (by omega), u32_of _ (by omega) (by omega), C.sv] at eg
  have hgb : g.toNat = bits := by rw [eg, hbits, hbdef]; simp
  have hwI : (g.toNat : Int) + st.carry = (word : Int) := by rw [hgb]; omega
  refine ⟨⟨fun j => if j = st.bit.toNat then sign * d else st.wnaf j, st.bit + now, cout, st.bit⟩, ?_, ?_,
    by dsimp only; omega, ?_⟩
  · have hskip : ¬ ((x.toNat : Int) = st.carry) := by rw [ex]; exact hbit
    simp only [wbody, hx, Option.bind_eq_bind, Option.bind_some, hskip, ite_false, hnowI, hg, hwI]
    rw [i32_ok _ (by omega) (by omega), Option.bind_some, hcoutI, Int.toNat_natCast,
      i32_ok _ (by omega) (by omega), Option.bind_some, ← hd, i32_ok _ (by omega) (by omega), Option.bind_some,
      i32_ok _ hsd.1 hsd.2, Option.bind_some, wset_ok _ _ _ _ hb0 hb, Option.bind_some,
      i32_ok _ (by omega) (by omega), Option.bind_some]
    rfl
  · exact digit_preserves len w v sign st now c cout d hI hb hw2 hnow1 hnoww
      (fun h => by have := hnowe h; omega) (by omega) hcI hcout01 hcoutz
      (by rw [hd, hword, hbits, hbdef]; norm_cast) ⟨hdodd, hdlo, hdhi⟩
  · intro he
    dsimp only at he ⊢
    rcases Nat.lt_or_ge now w with h | h
    · rw [hcoutz h]; rfl
    · have hend : b + now = len := by omega
      have := end_carry_digit v len b now w c hc1 hw2 hnow1 hnoww C.fit hend hne'
      rw [hcout, ite_eq_right (by rw [hword, hbits]; omega)]; rfl

end Wnaf
