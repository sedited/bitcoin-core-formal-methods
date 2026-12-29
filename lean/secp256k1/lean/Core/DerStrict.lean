import Core.DerSafe
import Core.Bytes
import Core.StrictFacts

namespace Core

open Scalar Modinv Field

def sigInput (sig : List UInt8) : Input := ⟨fun i => sig.getD i 0, UInt64.ofNat sig.length⟩

def derR (sig : List UInt8) : Nat := bv (fun i => sig.getD (4 + i) 0) (sig.getD 3 0).toNat
def derS (sig : List UInt8) : Nat :=
  bv (fun i => sig.getD ((sig.getD 3 0).toNat + 6 + i) 0) (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat

theorem sig_len (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) :
    (sigInput sig).len.toNat = sig.length := by
  simp only [sigInput, UInt64.toNat_ofNat']; have := S.len73; omega

theorem sig_b (sig : List UInt8) (i : Nat) : (sigInput sig).b i = sig.getD i 0 := rfl

theorem sig_ne (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) (k : UInt64) (hk : k.toNat < sig.length) :
    ¬ (k = (sigInput sig).len) := by
  intro e; have := congrArg UInt64.toNat e; rw [sig_len sig ht S] at this; omega

theorem sig_rd (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) (k : UInt64) (hk : k.toNat < sig.length) :
    rd (sigInput sig) k = some (sig.getD k.toNat 0) := rd_ok _ k (by rw [sig_len sig ht S]; exact hk)

theorem sig_byte (sig : List UInt8) (ht : UInt8) (_S : Strict sig ht) (i : Nat) (v : UInt8)
    (h : sig[i]? = some v) : sig.getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem seq_hdr_strict (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) :
    seq_hdr (sigInput sig) = some (some 2) := by
  have h8 := S.len9
  have h72 := S.len73
  have hb0 := sig_byte sig ht S 0 _ S.b0
  have hb1 : (sig.getD 1 0).toNat < 128 := by have := S.b1; omega
  simp only [seq_hdr, UInt64.reduceAdd]
  rw [ite_eq_right (sig_ne sig ht S 0 (by simp; omega)), sig_rd sig ht S 0 (by simp; omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, UInt64.toNat_zero, hb0, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [ite_eq_right (sig_ne sig ht S 1 (by simp; omega)), sig_rd sig ht S 1 (by simp; omega)]
  simp only [Option.bind_some, UInt64.toNat_one, (and80_iff _).mpr hb1, not_true_eq_false, ↓reduceIte]
  rfl

theorem u8_u64 (x : UInt8) : x.toUInt64 = UInt64.ofNat x.toNat := by
  apply UInt64.toNat_inj.mp
  rw [UInt8.toNat_toUInt64, UInt64.toNat_ofNat']; have := x.toNat_lt; omega

theorem int_elem_at (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) (p q r : Nat) (hq : q = p + 1)
    (hr : r = p + 2) (hp : r < sig.length)
    (htag : sig.getD p 0 = 0x02) (hlen : (sig.getD q 0).toNat < 128)
    (hfit : r + (sig.getD q 0).toNat ≤ sig.length) :
    int_elem (sigInput sig) (UInt64.ofNat p) =
      some (some (UInt64.ofNat r, UInt64.ofNat (sig.getD q 0).toNat)) := by
  subst hq hr
  have h72 := S.len73
  have hl := sig_len sig ht S
  have e0 : (UInt64.ofNat p).toNat = p := by rw [UInt64.toNat_ofNat']; omega
  have e1 : (UInt64.ofNat p + 1).toNat = p + 1 := by
    rw [UInt64.toNat_add, e0, UInt64.toNat_one]; omega
  have e2 : (UInt64.ofNat p + 1 + 1) = UInt64.ofNat (p + 2) := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, e1, UInt64.toNat_ofNat', UInt64.toNat_one]; (try omega)
  simp only [int_elem, int_len]
  rw [ite_eq_right (sig_ne sig ht S _ (by omega)), sig_rd sig ht S _ (by omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, e0, htag, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [ite_eq_right (sig_ne sig ht S _ (by omega)), sig_rd sig ht S _ (by omega)]
  have h80 : UInt64.ofNat (sig.getD (p + 1) 0).toNat &&& 128 = 0 := by rw [← u8_u64]; exact (and80_iff _).mpr hlen
  simp only [Option.bind_some, e1, h80, not_true_eq_false, ↓reduceIte, e2, Option.pure_def, u8_u64]
  have hgt : ¬ (UInt64.ofNat (sig.getD (p + 1) 0).toNat > (sigInput sig).len - UInt64.ofNat (p + 2)) := by
    rw [gt_iff, sub_ok _ _ (by rw [hl, UInt64.toNat_ofNat']; omega), hl, UInt64.toNat_ofNat',
      UInt64.toNat_ofNat']
    omega
  simp only [hgt, ↓reduceIte]

theorem int_elem_strict_R (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) :
    int_elem (sigInput sig) 2 = some (some (4, UInt64.ofNat (sig.getD 3 0).toNat)) := by
  have h := S.total
  have h72 := S.len73
  have hS := S.lenS1
  exact int_elem_at sig ht S 2 3 4 rfl rfl (by omega) (sig_byte sig ht S 2 _ S.b2) (by omega) (by omega)

theorem int_elem_strict_S (sig : List UInt8) (ht : UInt8) (S : Strict sig ht) :
    int_elem (sigInput sig) (4 + UInt64.ofNat (sig.getD 3 0).toNat) =
      some (some (UInt64.ofNat ((sig.getD 3 0).toNat + 6), UInt64.ofNat (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat)) := by
  have h := S.total
  have h72 := S.len73
  have hS := S.lenS1
  have e : (4 : UInt64) + UInt64.ofNat (sig.getD 3 0).toNat = UInt64.ofNat ((sig.getD 3 0).toNat + 4) := by
    apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat']; simp; omega
  rw [e, int_elem_at sig ht S ((sig.getD 3 0).toNat + 4) ((sig.getD 3 0).toNat + 5) ((sig.getD 3 0).toNat + 6)
    (by omega) (by omega) (by omega) (sig_byte sig ht S _ _ S.sTag) (by omega) (by omega)]

theorem u64_gt32 (l : UInt64) : l > 32 ↔ 32 < l.toNat := by
  rw [gt_iff]; rfl

theorem bv_strip (I : Input) (p l p1 l1 : Nat) (e : l1 + p1 = l + p) (hle : l1 ≤ l)
    (hz : ∀ k : Nat, p ≤ k → k < p1 → I.b k = 0) : bv (slice I p) l = bv (slice I p1) l1 := by
  have hl : l = (p1 - p) + l1 := by omega
  rw [hl, bv_zero_prefix (slice I p) (p1 - p) l1 (fun i hi => hz (p + i) (by omega) (by omega))]
  apply bv_congr
  intro i _
  simp only [slice]
  congr 1
  omega

theorem bv_big (I : Input) (p l : Nat) (hl : 32 < l) (hnz : 0 < l → I.b p ≠ 0) : 2 ^ 256 ≤ bv (slice I p) l := by
  have h := bv_ge (slice I p) l (by omega) (by simp only [slice, Nat.add_zero]; exact hnz (by omega))
  have : (2 : Nat) ^ 256 ≤ 256 ^ (l - 1) := by
    rw [show (2 : Nat) ^ 256 = 256 ^ 32 by decide]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem fill_value (I : Input) (rpos rlen spos slen : UInt64)
    (hr : rpos.toNat + rlen.toNat ≤ I.len.toNat) (hs : spos.toNat + slen.toNat ≤ I.len.toNat) :
    ∃ ov t, fill I rpos rlen spos slen = some (ov, t) ∧
      (ov = false → b32 t = bv (slice I rpos.toNat) rlen.toNat ∧
                    b32 (fun i => t (i + 32)) = bv (slice I spos.toNat) slen.toNat) ∧
      (ov = true → 2 ^ 256 ≤ bv (slice I rpos.toNat) rlen.toNat ∨ 2 ^ 256 ≤ bv (slice I spos.toNat) slen.toNat) := by
  obtain ⟨l1, p1, h1, e1, le1, nz1, z1⟩ := strip_spec I (rlen.toNat + 1) rlen rpos (by omega) (by omega)
  obtain ⟨l2, p2, h2, e2, le2, nz2, z2⟩ := strip_spec I (slen.toNat + 1) slen spos (by omega) (by omega)
  have bR := bv_strip I rpos.toNat rlen.toNat p1.toNat l1.toNat e1 le1 z1
  have bS := bv_strip I spos.toNat slen.toNat p2.toNat l2.toNat e2 le2 z2
  rw [bR, bS]
  simp (disch := omega) only [fill, h1, h2, copy_spec, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  by_cases ha : l1 > 32 <;> by_cases hb : l2 > 32 <;> simp only [ha, hb, ↓reduceIte]
  · exact ⟨_, _, rfl, fun h => absurd h (by decide),
      fun _ => Or.inl (bv_big I _ _ ((u64_gt32 l1).mp ha) nz1)⟩
  · exact ⟨_, _, rfl, fun h => absurd h (by decide),
      fun _ => Or.inl (bv_big I _ _ ((u64_gt32 l1).mp ha) nz1)⟩
  · exact ⟨_, _, rfl, fun h => absurd h (by decide),
      fun _ => Or.inr (bv_big I _ _ ((u64_gt32 l2).mp hb) nz2)⟩
  · have ha' : l1.toNat ≤ 32 := by have := mt (u64_gt32 l1).mpr ha; omega
    have hb' : l2.toNat ≤ 32 := by have := mt (u64_gt32 l2).mpr hb; omega
    refine ⟨_, _, rfl, fun _ => ⟨?_, ?_⟩, fun h => absurd h (by decide)⟩
    · rw [← b32_of_copy (slice I p1.toNat) l1.toNat ha']
      unfold b32
      apply bv_congr
      intro i hi
      rw [ite_eq_right (by omega)]
      rfl
    · rw [← b32_of_copy (slice I p2.toNat) l2.toNat hb']
      unfold b32
      apply bv_congr
      intro i hi
      by_cases hc : 32 - l2.toNat ≤ i
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        simp only [slice]
        congr 2
        omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rfl

theorem parse_zero (chk : Bool) : ∃ r s, parse_compact chk zero = some (1, r, s) ∧ sval r = 0 ∧ sval s = 0 := by
  have hz : b32 zero = 0 := bv_zeros zero 32 (fun _ _ => rfl)
  have hz' : b32 (fun i => zero (i + 32)) = 0 := bv_zeros _ 32 (fun _ _ => rfl)
  obtain ⟨a, ha, ea⟩ := set_b32_spec chk zero
  obtain ⟨b, hb, eb⟩ := set_b32_spec chk (fun i => zero (i + 32))
  have hN : ¬ N ≤ 0 := by decide
  rw [hz] at ha ea
  rw [hz'] at hb eb
  simp only [hN, ↓reduceIte] at ha hb
  refine ⟨a, b, ?_, by rw [ea]; rfl, by rw [eb]; rfl⟩
  simp only [parse_compact, ha, hb, Option.bind_eq_bind, Option.bind_some, and_self, ↓reduceIte]
  rfl

theorem finish_true (chk : Bool) (t : Nat → UInt8) :
    ∃ r s, finish chk true t = some (1, r, s) ∧ sval r = 0 ∧ sval s = 0 := by
  obtain ⟨r, s, h, hr, hs⟩ := parse_zero chk
  refine ⟨r, s, ?_, hr, hs⟩
  simp only [finish, ↓reduceIte, h, Option.bind_eq_bind, Option.bind_some]
  rfl

theorem finish_false (chk : Bool) (t : Nat → UInt8) :
    ∃ r s, finish chk false t = some (1, r, s) ∧
      (if b32 t < N ∧ b32 (fun i => t (i + 32)) < N then sval r = b32 t ∧ sval s = b32 (fun i => t (i + 32))
       else sval r = 0 ∧ sval s = 0) := by
  obtain ⟨a, ha, ea⟩ := set_b32_spec chk t
  obtain ⟨b, hb, eb⟩ := set_b32_spec chk (fun i => t (i + 32))
  obtain ⟨r0, s0, h0, hr0, hs0⟩ := parse_zero chk
  by_cases hc : b32 t < N ∧ b32 (fun i => t (i + 32)) < N
  · have n1 : ¬ N ≤ b32 t := by omega
    have n2 : ¬ N ≤ b32 (fun i => t (i + 32)) := by omega
    simp only [n1, n2, ↓reduceIte] at ha hb
    refine ⟨a, b, ?_, ?_⟩
    · simp only [finish, parse_compact, ha, hb, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind,
        Option.bind_some, and_self]
      rfl
    · rw [ite_eq_left hc, ea, eb, Nat.mod_eq_of_lt hc.1, Nat.mod_eq_of_lt hc.2]
      exact ⟨rfl, rfl⟩
  · refine ⟨r0, s0, ?_, by rw [ite_eq_right hc]; exact ⟨hr0, hs0⟩⟩
    have hpc : parse_compact chk t = some (0, zsc, zsc) := by
      simp only [parse_compact, ha, hb, Option.bind_eq_bind, Option.bind_some]
      rw [ite_eq_right]
      · rfl
      · intro h
        apply hc
        constructor
        · by_cases h1 : N ≤ b32 t
          · rw [ite_eq_left h1] at h; exact absurd h.1 (by decide)
          · omega
        · by_cases h2 : N ≤ b32 (fun i => t (i + 32))
          · rw [ite_eq_left h2] at h; exact absurd h.2 (by decide)
          · omega
    simp only [finish, Bool.false_eq_true, ↓reduceIte, hpc, h0, Option.bind_eq_bind, Option.bind_some]
    rfl

theorem strict_lax (chk : Bool) (sig : List UInt8) (ht : UInt8)
    (hv : is_valid_sig_encoding (sig ++ [ht]) = some true) :
    ∃ r s, parse_der_lax chk (sigInput sig) = some (1, r, s) ∧
      (if derR sig < N ∧ derS sig < N then sval r = derR sig ∧ sval s = derS sig
       else sval r = 0 ∧ sval s = 0) := by
  have S := strict_facts sig ht hv
  have hl := sig_len sig ht S
  have htot := S.total
  have h72 := S.len73
  obtain ⟨⟨a, r0, s0⟩, hz⟩ := parse_compact_ok chk zero
  have eR : (UInt64.ofNat (sig.getD 3 0).toNat).toNat = (sig.getD 3 0).toNat := by
    rw [UInt64.toNat_ofNat']; omega
  have eS : (UInt64.ofNat (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat).toNat =
      (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat := by
    rw [UInt64.toNat_ofNat']; omega
  have e6 : (UInt64.ofNat ((sig.getD 3 0).toNat + 6)).toNat = (sig.getD 3 0).toNat + 6 := by
    rw [UInt64.toNat_ofNat']; omega
  have e4 : (4 : UInt64).toNat = 4 := rfl
  obtain ⟨ov, t, hf, hfalse, htrue⟩ := fill_value (sigInput sig) 4 (UInt64.ofNat (sig.getD 3 0).toNat)
    (UInt64.ofNat ((sig.getD 3 0).toNat + 6)) (UInt64.ofNat (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat)
    (by rw [eR, e4, hl]; omega) (by rw [eS, e6, hl]; omega)
  rw [eR, eS, e4, e6] at hfalse htrue
  have hR : bv (slice (sigInput sig) 4) (sig.getD 3 0).toNat = derR sig := rfl
  have hS : bv (slice (sigInput sig) ((sig.getD 3 0).toNat + 6)) (sig.getD ((sig.getD 3 0).toNat + 5) 0).toNat =
      derS sig := rfl
  rw [hR, hS] at hfalse htrue
  simp only [parse_der_lax, hz, Option.bind_eq_bind, Option.bind_some]
  rw [seq_hdr_strict sig ht S, Option.bind_some]
  simp only
  rw [int_elem_strict_R sig ht S, Option.bind_some]
  simp only
  rw [int_elem_strict_S sig ht S, Option.bind_some]
  simp only
  rw [hf, Option.bind_some]
  cases ov
  · obtain ⟨hb1, hb2⟩ := hfalse rfl
    obtain ⟨r, s, h, hrs⟩ := finish_false chk t
    rw [hb1, hb2] at hrs
    exact ⟨r, s, h, hrs⟩
  · obtain ⟨r, s, h, hr, hs⟩ := finish_true chk t
    refine ⟨r, s, h, ?_⟩
    have hN : N < 2 ^ 256 := by decide
    rw [ite_eq_right (by rcases htrue rfl with h | h <;> omega)]
    exact ⟨hr, hs⟩

end Core
