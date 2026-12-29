import Wnaf.Inv

namespace Wnaf

theorem sign_sq (sign : Int) (h : sign = 1 ∨ sign = -1) : sign * sign = 1 := by
  rcases h with h | h <;> rw [h] <;> decide

theorem digit_preserves (len w v : Nat) (sign : Int) (st : WSt) (now c cout : Nat) (d : Int)
    (hI : Inv len w v sign st) (hb : st.bit < len) (_hw2 : 2 ≤ w)
    (hnow1 : 1 ≤ now) (hnoww : now ≤ w) (hnowe : now < w → st.bit.toNat + now = len)
    (hnowl : st.bit.toNat + now ≤ len)
    (hcI : (c : Int) = st.carry) (hcout01 : cout ≤ 1) (hcoutz : now < w → cout = 0)
    (hd : d = ((v / 2 ^ st.bit.toNat % 2 ^ now : Nat) : Int) + c - (cout : Int) * 2 ^ w)
    (hdig : Digit w d) :
    Inv len w v sign ⟨fun j => if j = st.bit.toNat then sign * d else st.wnaf j, st.bit + now, cout, st.bit⟩ := by
  have hb0 := hI.bit0
  generalize hbdef' : (st.bit.toNat) = b at *
  have hbdef : b = (st.bit.toNat) := hbdef'.symm
  have hbI : (b : Int) = st.bit := by omega
  have hss := sign_sq sign hI.sign1
  have hdnz : d ≠ 0 := by intro e; rw [e] at hdig; exact absurd hdig.1 (by decide)
  have hsdnz : sign * d ≠ 0 := by
    rcases hI.sign1 with h | h <;> rw [h] <;> omega
  have hold : ∀ j : Nat, j ≠ b → (if j = b then sign * d else st.wnaf j) = st.wnaf j := by
    intro j hj; simp [hj]
  have hnewb : (if b = b then sign * d else st.wnaf b) = sign * d := by simp
  have hbt : (st.bit + now).toNat = b + now := by omega
  exact {
    sign1 := hI.sign1
    bit0 := by dsimp only; omega
    bitle := by dsimp only; omega
    carry01 := by
      dsimp only
      rcases Nat.lt_or_ge cout 1 with h | h
      · left; omega
      · right; omega
    recon := by
      show sign * wsum _ (st.bit + now).toNat + (cout : Int) * 2 ^ (st.bit + now).toNat = _
      rw [hbt]
      have htail : wsum (fun j => if j = b then sign * d else st.wnaf j) (b + 1 + (now - 1))
          = wsum (fun j => if j = b then sign * d else st.wnaf j) (b + 1) := by
        apply wsum_zero_tail
        intro i h1 h2
        rw [hold i (by omega)]
        exact hI.zeros i (by omega) (by omega)
      have hk : b + 1 + (now - 1) = b + now := by omega
      rw [hk] at htail
      rw [htail, wsum_set st.wnaf b (b + 1) (sign * d) (by omega) (hI.zeros b (by omega) (by omega))]
      simp only [wsum]
      rw [hI.zeros b (by omega) (by omega)]
      have hrec := hI.recon
      have hdi := digit_inv v b now w (sign * wsum st.wnaf b) st.carry cout hnoww hcoutz (by rw [← hbdef] at hrec; exact hrec)
      have hd' : ((v / 2 ^ b % 2 ^ now : Nat) : Int) + st.carry - (cout : Int) * 2 ^ w = d := by rw [hd, hcI]
      rw [hd'] at hdi
      grind
    zeros := by
      dsimp only
      intro i h1 h2
      rw [hold i (by omega)]
      exact hI.zeros i (by omega) h2
    digits := by
      dsimp only
      intro i h1 h2
      by_cases hi : i = b
      · subst hi; rw [hnewb]; rw [show sign * (sign * d) = d by grind]; exact hdig
      · rw [hold i hi] at h2 ⊢
        rcases Int.lt_or_le (i : Int) st.bit with h | h
        · exact hI.digits i h h2
        · exact absurd (hI.zeros i h (by omega)) h2
    spaced := by
      dsimp only
      intro i j hij hj hi hjn
      by_cases hjb : j = b
      · subst hjb
        rw [hold i (by omega)] at hi
        rcases hI.gap i (by omega) hi with g | g
        · omega
        · omega
      · rw [hold j hjb] at hjn
        have hjlt : (j : Int) < st.bit := by
          rcases Int.lt_or_le (j : Int) st.bit with h | h
          · exact h
          · exact absurd (hI.zeros j h (by omega)) hjn
        rw [hold i (by omega)] at hi
        exact hI.spaced i j hij hjlt hi hjn
    gap := by
      dsimp only
      intro i h1 h2
      by_cases hib : i = b
      · subst hib
        rcases Nat.lt_or_ge now w with h | h
        · right; have := hnowe h; omega
        · left; omega
      · rw [hold i hib] at h2
        rcases Int.lt_or_le (i : Int) st.bit with h | h
        · rcases hI.gap i h h2 with g | g
          · left; omega
          · omega
        · exact absurd (hI.zeros i h (by omega)) h2
    lastlt := by dsimp only; omega
    lastm := by dsimp only; omega
    lastnz := by
      intro _
      dsimp only
      rw [← hbdef, hnewb]; exact hsdnz
    above := by
      dsimp only
      intro i h1 h2
      rw [hold i (by omega)]
      exact hI.zeros i (by omega) h2 }

end Wnaf
