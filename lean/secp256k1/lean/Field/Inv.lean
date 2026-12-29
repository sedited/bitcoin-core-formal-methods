import Field.Wrap
import Field.Conv
import Prime.Cert

namespace Field

open Modinv Divsteps

theorem P_eq : P = 115792089237316195423570985008687907853269984665640564039457584007908834671663 := by decide

theorem modinfo_fe_ok : MI const_modinfo_fe ∧ Modinv.val const_modinfo_fe.modulus = (P : Int) := by
  refine ⟨⟨by simp only [Limbs, L62]; decide, by decide, by decide, by decide⟩, by decide⟩

theorem modulus_fe_odd : Modinv.val const_modinfo_fe.modulus % 2 = 1 := M_odd modinfo_fe_ok.1

theorem gcd_one_P (y : Nat) (h0 : 0 < y) (h1 : y < P) : Int.gcd (y : Int) (P : Int) = 1 := by
  rw [Int.gcd_natCast_natCast]
  have hp := Prime.prime_p
  rw [← P_eq] at hp
  rcases hp.2 (Nat.gcd y P) (Nat.gcd_dvd_right _ _) with h | h
  · exact h
  · have := Nat.gcd_dvd_left y P
    rw [h] at this
    have := Nat.le_of_dvd h0 this
    omega

theorem zero_limbs (o : L5) (h : val o = 0) : o.n0.toNat = 0 ∧ o.n1.toNat = 0 ∧ o.n2.toNat = 0 ∧ o.n3.toNat = 0 ∧
    o.n4.toNat = 0 := by
  simp only [val] at h
  omega

structure InvOut (x : Fe) (o : L5) : Prop where
  b0 : o.n0.toNat < 2 ^ 52
  b1 : o.n1.toNat < 2 ^ 52
  b2 : o.n2.toNat < 2 ^ 52
  b3 : o.n3.toNat < 2 ^ 52
  lt : val o < P
  inv : (val o * val x.n) % P = if val x.n % P = 0 then 0 else 1
  zero : val x.n % P = 0 → val o = 0

theorem inv_core (chk : Bool) (x : Fe) (t : Fe) (ht : Valid t) (htn : t.normalized = 1) (hval : val t.n = val x.n % P)
    (k : S62 → Option S62)
    (hk0 : Modinv.val (to_signed62 t.n) = 0 → k (to_signed62 t.n) = some ⟨0, 0, 0, 0, 0⟩)
    (hk1 : 0 < Modinv.val (to_signed62 t.n) → ∃ r, k (to_signed62 t.n) = some r ∧
      (Modinv.val r * Modinv.val (to_signed62 t.n)) % Modinv.val const_modinfo_fe.modulus = 1 ∧
      0 ≤ Modinv.val r ∧ Modinv.val r < Modinv.val const_modinfo_fe.modulus ∧ Low r ∧ N62 r.v4) :
    ∃ o, (k (to_signed62 t.n) >>= from_signed62 chk) = some o ∧ InvOut x o := by
  obtain ⟨b0, b1, b2, b3, hv⟩ := ht.norm htn
  have b4 : t.n.n4.toNat < 2 ^ 48 := by simp only [val, P] at hv; omega
  obtain ⟨hl, hsv⟩ := to_signed62_spec t.n b0 b1 b2 b3 b4
  obtain ⟨hmi, hM⟩ := modinfo_fe_ok
  have hP : P < 2 ^ 256 := P_lt
  by_cases hz : val x.n % P = 0
  · have hs0 : Modinv.val (to_signed62 t.n) = 0 := by rw [hsv, hval, hz]; rfl
    rw [hk0 hs0, obind]
    obtain ⟨o, ho, hov, c0, c1, c2, c3, c4⟩ :=
      from_signed62_spec chk ⟨0, 0, 0, 0, 0⟩ low_zero.1 low_zero.2 (by decide) (by decide)
    have hv0 : val o = 0 := by
      have : Modinv.val (⟨0, 0, 0, 0, 0⟩ : S62) = 0 := by decide
      omega
    refine ⟨o, ho, c0, c1, c2, c3, by rw [hv0]; exact P_pos, ?_, fun _ => hv0⟩
    rw [hv0, ite_eq_left hz]; simp
  · have hpos : 0 < Modinv.val (to_signed62 t.n) := by rw [hsv, hval]; omega
    obtain ⟨r, hr, hinv, hr0, hr1, hlow, h4⟩ := hk1 hpos
    rw [hr, obind]
    obtain ⟨o, ho, hov, c0, c1, c2, c3, c4⟩ := from_signed62_spec chk r hlow h4 hr0 (by omega)
    rw [hM] at hr1 hinv
    rw [hsv, hval, ← hov] at hinv
    have hn : (val o * (val x.n % P)) % P = 1 := by exact_mod_cast hinv
    refine ⟨o, ho, c0, c1, c2, c3, by omega, ?_, fun h => absurd h hz⟩
    rw [ite_eq_right hz, ← Nat.mul_mod_mod, hn]

theorem impl_inv_spec (chk : Bool) (x : Fe) (hx : Valid x)
    (hconv : (hstate (P : Int) ((val x.n % P : Nat) : Int) 590).g = 0) :
    ∃ o, impl_inv chk x = some o ∧ InvOut x o := by
  obtain ⟨t, ht, htv, htm, htn, hval⟩ := fe_normalize_spec chk x hx
  obtain ⟨b0, b1, b2, b3, hv⟩ := htv.norm htn
  have b4 : t.n.n4.toNat < 2 ^ 48 := by simp only [val, P] at hv; omega
  obtain ⟨hl, hsv⟩ := to_signed62_spec t.n b0 b1 b2 b3 b4
  obtain ⟨hmi, hM⟩ := modinfo_fe_ok
  simp only [impl_inv]
  rw [ht, obind]
  refine inv_core chk x t htv htn hval (fun s => modinv64 chk s const_modinfo_fe) ?_ ?_
  · intro h0; exact modinv64_zero chk _ _ hmi hl h0
  · intro hpos
    apply modinv64_spec chk _ _ hmi hl (by omega) (by rw [hM, hsv, hval]; have := Nat.mod_lt (val x.n) P_pos; omega)
    · rw [hM, hsv, hval]; exact hconv
    · rw [hM, hsv, hval]
      exact gcd_one_P _ (by rw [hsv, hval] at hpos; omega) (Nat.mod_lt _ P_pos)

theorem impl_inv_var_spec (chk : Bool) (fuel : Nat) (hfuel : 12 ≤ fuel) (x : Fe) (hx : Valid x)
    (hconv : (vstate (-1) (P : Int) ((val x.n % P : Nat) : Int) 724).g = 0) :
    ∃ o, impl_inv_var chk fuel x = some o ∧ InvOut x o := by
  obtain ⟨t, ht, htv, htm, htn, hval⟩ := fe_normalize_var_spec chk x hx
  obtain ⟨b0, b1, b2, b3, hv⟩ := htv.norm htn
  have b4 : t.n.n4.toNat < 2 ^ 48 := by simp only [val, P] at hv; omega
  obtain ⟨hl, hsv⟩ := to_signed62_spec t.n b0 b1 b2 b3 b4
  obtain ⟨hmi, hM⟩ := modinfo_fe_ok
  simp only [impl_inv_var]
  rw [ht, obind]
  refine inv_core chk x t htv htn hval (fun s => modinv64_var chk fuel s const_modinfo_fe) ?_ ?_
  · intro h0; exact modinv64_var_zero chk fuel (by omega) _ _ hmi hl h0
  · intro hpos
    apply modinv64_var_spec chk fuel hfuel _ _ hmi hl (by omega)
      (by rw [hM, hsv, hval]; have := Nat.mod_lt (val x.n) P_pos; omega)
    · rw [hM, hsv, hval]; exact hconv
    · rw [hM, hsv, hval]
      exact gcd_one_P _ (by rw [hsv, hval] at hpos; omega) (Nat.mod_lt _ P_pos)

theorem inv_wrap (chk : Bool) (x : Fe) (hx : Valid x) (o : L5) (ho : InvOut x o) :
    ∃ r, (do
      let z ← fe_normalizes_to_zero chk (⟨o, if x.magnitude > 0 then 1 else 0, 1⟩ : Fe)
      vcheck chk (z == decide (val x.n % P = 0))
      fe_verify chk (⟨o, if x.magnitude > 0 then 1 else 0, 1⟩ : Fe)
      pure (⟨o, if x.magnitude > 0 then 1 else 0, 1⟩ : Fe)) = some r ∧
      Valid r ∧ r.normalized = 1 ∧ r.magnitude = (if x.magnitude > 0 then 1 else 0) ∧ val r.n < P ∧
      (val r.n * val x.n) % P = (if val x.n % P = 0 then 0 else 1) := by
  obtain ⟨c0, c1, c2, c3, hlt, hinv, hzero⟩ := ho
  have hr : Valid ⟨o, if x.magnitude > 0 then 1 else 0, 1⟩ := by
    by_cases hm : x.magnitude > 0
    · simp only [hm, ite_true]
      exact valid_norm o c0 c1 c2 c3 hlt
    · simp only [hm, ite_false]
      obtain ⟨⟨hm0, -⟩, -, -, ⟨l0, l1, l2, l3, l4⟩, -⟩ := hx
      have hx0 : val x.n = 0 := by simp only [val]; omega
      have hv0 := hzero (by rw [hx0]; rfl)
      obtain ⟨z0, z1, z2, z3, z4⟩ := zero_limbs o hv0
      exact ⟨⟨by simp, by simp⟩, Or.inr rfl, fun _ => by simp, by simp only [MagOK]; omega,
        fun _ => ⟨c0, c1, c2, c3, hlt⟩⟩
  rw [fe_normalizes_to_zero_spec chk _ hr, obind]
  rw [vbind _ ?_, fe_verify_ok chk _ hr, obind]
  · exact ⟨_, rfl, hr, rfl, rfl, hlt, hinv⟩
  · simp only [beq_iff_eq, decide_eq_decide]
    by_cases hz : val x.n % P = 0
    · have := hzero hz
      simp only [this, Nat.zero_mod, hz]
    · rw [ite_eq_right hz] at hinv
      constructor
      · intro h
        rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod] at hinv
        exact absurd hinv (by decide)
      · intro h; exact absurd h hz

theorem fe_inv_spec (chk : Bool) (x : Fe) (hx : Valid x)
    (hconv : (hstate (P : Int) ((val x.n % P : Nat) : Int) 590).g = 0) :
    ∃ r, fe_inv chk x = some r ∧ Valid r ∧ r.normalized = 1 ∧ r.magnitude = (if x.magnitude > 0 then 1 else 0) ∧
      val r.n < P ∧ (val r.n * val x.n) % P = (if val x.n % P = 0 then 0 else 1) := by
  obtain ⟨o, ho, hio⟩ := impl_inv_spec chk x hx hconv
  simp only [fe_inv]
  rw [fe_normalizes_to_zero_spec chk x hx, obind, fe_verify_ok chk x hx, obind, ho, obind]
  exact inv_wrap chk x hx o hio

theorem fe_inv_var_spec (chk : Bool) (fuel : Nat) (hfuel : 12 ≤ fuel) (x : Fe) (hx : Valid x)
    (hconv : (vstate (-1) (P : Int) ((val x.n % P : Nat) : Int) 724).g = 0) :
    ∃ r, fe_inv_var chk fuel x = some r ∧ Valid r ∧ r.normalized = 1 ∧
      r.magnitude = (if x.magnitude > 0 then 1 else 0) ∧ val r.n < P ∧
      (val r.n * val x.n) % P = (if val x.n % P = 0 then 0 else 1) := by
  obtain ⟨o, ho, hio⟩ := impl_inv_var_spec chk fuel hfuel x hx hconv
  simp only [fe_inv_var]
  rw [fe_normalizes_to_zero_spec chk x hx, obind, fe_verify_ok chk x hx, obind, ho, obind]
  exact inv_wrap chk x hx o hio

end Field
