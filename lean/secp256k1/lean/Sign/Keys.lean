import Sign.Api

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv

theorem ptBytes_len (P : Pt 7) : (ptBytes P).length = 64 := by
  cases P with
  | zero => rfl
  | some x y _ => simp [ptBytes, le32_length]

theorem memczero_true (l : List UInt8) : memczero l true = List.replicate l.length 0 := by
  simp [memczero, List.map_const']

theorem memczero_false (l : List UInt8) : memczero l false = l := rfl

theorem seckey_valid (chk : Bool) (seckey : List UInt8) (hk : seckey.length = 32) :
    ∃ sec, set_b32_seckey chk (at32 seckey 0) = some (sec, decide (1 ≤ beNat seckey ∧ beNat seckey < n)) ∧
      sval sec = beNat seckey % n := by
  obtain ⟨sec, es, vs⟩ := set_b32_seckey_spec chk (at32 seckey 0)
  rw [b32_at seckey hk] at es vs
  refine ⟨sec, ?_, by rw [vs, N_eq]⟩
  have e : decide (beNat seckey < n ∧ beNat seckey ≠ 0) = decide (1 ≤ beNat seckey ∧ beNat seckey < n) :=
    decide_eq_decide.mpr (by omega)
  rw [es, N_eq, e]

theorem ec_seckey_verify_spec (chk : Bool) (seckey : List UInt8) (hk : seckey.length = 32) :
    ec_seckey_verify chk seckey = some (if 1 ≤ beNat seckey ∧ beNat seckey < n then 1 else 0) := by
  obtain ⟨sec, es, -⟩ := seckey_valid chk seckey hk
  unfold ec_seckey_verify
  rw [es, obind]
  by_cases h : 1 ≤ beNat seckey ∧ beNat seckey < n
  · simp [h]
  · simp [h]

def effKey (seckey : List UInt8) : ℕ := if 1 ≤ beNat seckey ∧ beNat seckey < n then beNat seckey else 1

theorem effKey_range (seckey : List UInt8) : 1 ≤ effKey seckey ∧ effKey seckey < n := by
  unfold effKey
  split
  · assumption
  · exact ⟨le_refl 1, by decide⟩

theorem helper_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (seckey : List UInt8)
    (hk : seckey.length = 32) :
    ∃ sk p, pubkey_create_helper chk ctx seckey = some (decide (1 ≤ beNat seckey ∧ beNat seckey < n), sk, p) ∧
      sval sk = effKey seckey ∧ GeOK p ∧ p.infinity = 0 ∧ GeOn 7 p ∧ toPt 7 p = effKey seckey • G := by
  obtain ⟨sec, es, vs⟩ := seckey_valid chk seckey hk
  have hsl : sval sec < N := by rw [vs, ← N_eq]; exact Nat.mod_lt _ (by decide)
  obtain ⟨sk, ec, vk⟩ : ∃ sk, scalar_cmov chk sec MagGen.scalar_one
      (if decide (1 ≤ beNat seckey ∧ beNat seckey < n) = true then 0 else 1) = some sk ∧ sval sk = effKey seckey := by
    unfold effKey
    by_cases h : 1 ≤ beNat seckey ∧ beNat seckey < n
    · simp only [ite_eq_left h, decide_eq_true h, ↓reduceIte]
      exact ⟨sec, cmov0 chk sec _ hsl (by decide), by rw [vs, Nat.mod_eq_of_lt h.2]⟩
    · simp only [ite_eq_right h, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, cmov1 chk sec _ hsl (by decide), rfl⟩
  obtain ⟨hk1, hkn⟩ := effKey_range seckey
  obtain ⟨p, ep, hp, hpon, hpt⟩ := ecmult_gen_ge_spec chk h0 ctx hc sk (by rw [vk, N_eq]; exact hkn)
  rw [vk] at hpt
  obtain ⟨x, y, hxy, hK⟩ := gen_nonzero (effKey seckey) hk1 hkn
  obtain ⟨hpi, -, -⟩ := pt_coords p hpon x y hxy (hpt.trans hK)
  refine ⟨sk, p, ?_, vk, hp, hpi, hpon, hpt⟩
  unfold pubkey_create_helper
  rw [es, obind]
  dsimp only
  rw [ec, obind, prec_eq, ep, obind]
  rfl

theorem ec_pubkey_create_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (seckey : List UInt8) (hk : seckey.length = 32) :
    ec_pubkey_create chk ctx seckey =
      some (if 1 ≤ beNat seckey ∧ beNat seckey < n then (1, ptBytes (beNat seckey • G)) else (0, zeros64)) := by
  obtain ⟨sk, p, eh, -, hp, hpi, hpon, hpt⟩ := helper_spec chk h0 ctx hc seckey hk
  unfold ec_pubkey_create
  rw [show (ctx.built == 0) = false by simpa using hb]
  simp only [Bool.false_eq_true, ite_false]
  rw [eh, obind]
  dsimp only
  rw [pubkey_save_spec chk p hp hpi hpon, obind, hpt]
  unfold effKey
  by_cases h : 1 ≤ beNat seckey ∧ beNat seckey < n
  · simp only [ite_eq_left h, decide_eq_true h, ↓reduceIte, Bool.not_true, memczero_false]
    rfl
  · simp only [ite_eq_right h, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Bool.not_false, memczero_true,
      ptBytes_len]
    rfl

theorem keypair_create_spec (chk : Bool) (h0 : H0c) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (seckey : List UInt8) (hk : seckey.length = 32) :
    keypair_create chk ctx seckey =
      some (if 1 ≤ beNat seckey ∧ beNat seckey < n then (1, seckey ++ ptBytes (beNat seckey • G))
        else (0, zeros96)) := by
  obtain ⟨sk, p, eh, vk, hp, hpi, hpon, hpt⟩ := helper_spec chk h0 ctx hc seckey hk
  obtain ⟨hk1, hkn⟩ := effKey_range seckey
  obtain ⟨l, el, ll, lv⟩ := get_b32_spec chk sk (by rw [vk, N_eq]; exact hkn)
  unfold keypair_create keypair_save
  rw [show (ctx.built == 0) = false by simpa using hb]
  simp only [Bool.false_eq_true, ite_false]
  rw [eh, obind]
  dsimp only
  rw [el, obind, pubkey_save_spec chk p hp hpi hpon, obind, hpt]
  unfold effKey at vk ⊢
  by_cases h : 1 ≤ beNat seckey ∧ beNat seckey < n
  · simp only [ite_eq_left h, decide_eq_true h, ↓reduceIte, Bool.not_true, memczero_false] at vk ⊢
    have hl : l = seckey := by rw [← be32_bval l ll, lv, vk, beNat_eq, be32_bval seckey hk]
    rw [hl]
    rfl
  · simp only [ite_eq_right h, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Bool.not_false, memczero_true,
      pure_bind, List.length_append, ll, ptBytes_len]
    rfl

end Sign
