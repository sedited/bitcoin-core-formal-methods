import Gcs.Reader

namespace GcsGolomb

open Bip158 GcsCore GcsBits GcsWriter GcsReader

theorem read_spec (r : BitStreamReader) (n : Nat) (hn : n ≤ 64) (hr : ROk r) (hl : n ≤ (rbits r).length) :
    ∃ d r', r.Read n = some (d, r') ∧ d.toNat = valBits ((rbits r).take n) ∧ ROk r' ∧ rbits r' = (rbits r).drop n := by
  obtain ⟨d, r', h1, h2, h3, h4⟩ := readLoop_spec n r 0 n [] (Nat.le_refl _) hr hl (by simp; omega) rfl
  exact ⟨d, r', by simp [BitStreamReader.Read, show ¬ (n > 64) by omega, h1], by simpa using h2, h3, h4⟩

theorem unary_spec : ∀ (k fuel : Nat) (r : BitStreamReader) (q0 : UInt64) (rest : List Bool),
    ROk r → rbits r = List.replicate k true ++ false :: rest → k + 1 ≤ fuel →
    ∃ r', unaryLoop fuel r q0 = some (q0 + UInt64.ofNat k, r') ∧ ROk r' ∧ rbits r' = rest
  | k, 0, _, _, _, _, _, hf => by omega
  | 0, fuel + 1, r, q0, rest, hr, hb, _ => by
    obtain ⟨d, r', h1, h2, h3, h4⟩ := read_spec r 1 (by omega) hr (by rw [hb]; simp)
    rw [hb] at h2 h4
    simp [valBits] at h2
    refine ⟨r', ?_, h3, by simpa using h4⟩
    simp only [unaryLoop, h1]
    have : d = 0 := UInt64.toNat_inj.mp (by rw [h2]; rfl)
    simp [this]
  | k + 1, fuel + 1, r, q0, rest, hr, hb, hf => by
    obtain ⟨d, r', h1, h2, h3, h4⟩ := read_spec r 1 (by omega) hr (by rw [hb]; simp; omega)
    rw [hb] at h2 h4
    simp [valBits, List.replicate_succ] at h2 h4
    have hd : d = 1 := UInt64.toNat_inj.mp (by rw [h2]; rfl)
    obtain ⟨r'', e1, e2, e3⟩ := unary_spec k fuel r' (q0 + 1) rest h3 (by rw [h4]) (by omega)
    refine ⟨r'', ?_, e2, e3⟩
    simp only [unaryLoop, h1, Option.bind_eq_bind, Option.bind_some, hd, ↓reduceIte, e1]
    congr 2
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_add, UInt64.toNat_ofNat', show (1 : UInt64).toNat = 1 from rfl]
    omega

theorem decode_spec (r : BitStreamReader) (P : UInt8) (x : UInt64) (rest : List Bool) (hP : P.toNat < 64)
    (hr : ROk r) (hb : rbits r = golombEncode P.toNat x.toNat ++ rest) :
    ∃ r', GolombRiceDecode r P = some (x, r') ∧ ROk r' ∧ rbits r' = rest := by
  unfold golombEncode at hb
  have hlen := rbits_length r hr
  have hb' : rbits r = List.replicate (x.toNat / 2 ^ P.toNat) true ++ false :: (bitsBE x.toNat P.toNat ++ rest) := by
    rw [hb]; simp
  obtain ⟨r1, h1, h2, h3⟩ := unary_spec (x.toNat / 2 ^ P.toNat) (remainingBits r + 1) r 0 _ hr hb'
    (by rw [← hlen, hb']; simp)
  obtain ⟨d, r2, e1, e2, e3, e4⟩ := read_spec r1 P.toNat (by omega) h2 (by rw [h3]; simp [bitsBE_length])
  rw [h3, List.take_left' (bitsBE_length _ _), valBits_bitsBE] at e2
  rw [h3, List.drop_left' (bitsBE_length _ _)] at e4
  refine ⟨r2, ?_, e3, e4⟩
  simp only [GolombRiceDecode, h1, Option.bind_eq_bind, Option.bind_some, e1]
  congr 2
  apply UInt64.toNat_inj.mp
  have hx := x.toNat_lt
  have hq : (0 + UInt64.ofNat (x.toNat / 2 ^ P.toNat)).toNat = x.toNat / 2 ^ P.toNat := by
    simp only [UInt64.zero_add, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx)
  rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, hq, e2, Nat.shiftLeft_eq]
  have hp : P.toUInt64.toNat % 64 = P.toNat := by
    simp only [UInt8.toNat_toUInt64]
    omega
  rw [hp]
  have h1 : x.toNat / 2 ^ P.toNat * 2 ^ P.toNat ≤ x.toNat := Nat.div_mul_le_self _ _
  have hA : x.toNat / 2 ^ P.toNat * 2 ^ P.toNat % 2 ^ 64 = x.toNat / 2 ^ P.toNat * 2 ^ P.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have hS : x.toNat / 2 ^ P.toNat * 2 ^ P.toNat + x.toNat % 2 ^ P.toNat = x.toNat := by
    have := Nat.div_add_mod x.toNat (2 ^ P.toNat)
    rw [Nat.mul_comm] at this
    exact this
  rw [hA, hS, Nat.mod_eq_of_lt hx]

theorem ones_bits (n : Nat) (hn : n ≤ 64) : bitsBE (~~~(0 : UInt64)).toNat n = List.replicate n true :=
  bitsBE_all_ones _ _ (fun j hj => by
    rw [show (~~~(0 : UInt64)).toNat = 2 ^ 64 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp
    omega)

theorem onesLoop_spec : ∀ (fuel : Nat) (w : BitStreamWriter) (q : UInt64), (q.toNat + 63) / 64 ≤ fuel → WOk w →
    ∃ w', onesLoop fuel w q = some w' ∧ WOk w' ∧ wbits w' = wbits w ++ List.replicate q.toNat true
  | 0, w, q, hf, hw => by
    have hq : q.toNat = 0 := by omega
    exact ⟨w, rfl, hw, by rw [hq]; simp⟩
  | fuel + 1, w, q, hf, hw => by
    by_cases hq : q.toNat = 0
    · have : q = 0 := UInt64.toNat_inj.mp (by rw [hq]; rfl)
      subst this
      exact ⟨w, by simp [onesLoop], hw, by simp⟩
    · have hnb : (if q ≤ 64 then q.toNat else 64) = min q.toNat 64 := by
        by_cases h : q ≤ 64
        · rw [ite_eq_left h]
          rw [UInt64.le_iff_toNat_le] at h
          exact (Nat.min_eq_left h).symm
        · rw [ite_eq_right h]
          rw [UInt64.le_iff_toNat_le] at h
          exact (Nat.min_eq_right (by simp at h; omega)).symm
      obtain ⟨w1, h1, h2, h3⟩ := write_spec w (~~~0) (min q.toNat 64) (by omega) hw
      have hq' : (q - UInt64.ofNat (min q.toNat 64)).toNat = q.toNat - min q.toNat 64 := by
        rw [UInt64.toNat_sub_of_le]
        · simp only [UInt64.toNat_ofNat']
          rw [Nat.mod_eq_of_lt (by omega)]
        · rw [UInt64.le_iff_toNat_le]
          simp only [UInt64.toNat_ofNat']
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      obtain ⟨w2, e1, e2, e3⟩ := onesLoop_spec fuel w1 (q - UInt64.ofNat (min q.toNat 64)) (by rw [hq']; omega) h2
      have hpos : q > 0 := by
        rw [GT.gt, UInt64.lt_iff_toNat_lt]
        simp only [show (0 : UInt64).toNat = 0 from rfl]
        omega
      refine ⟨w2, ?_, e2, ?_⟩
      · simp only [onesLoop, hpos, ↓reduceIte, hnb, h1, Option.bind_eq_bind, Option.bind_some, e1]
      · rw [e3, h3, ones_bits _ (by omega), hq', List.append_assoc, List.replicate_append_replicate]
        congr 2
        omega

theorem encode_spec (w : BitStreamWriter) (P : UInt8) (x : UInt64) (hP : P.toNat < 64) (hw : WOk w) :
    ∃ w', GolombRiceEncode w P x = some w' ∧ WOk w' ∧ wbits w' = wbits w ++ golombEncode P.toNat x.toNat := by
  have hq : (x >>> P.toUInt64).toNat = x.toNat / 2 ^ P.toNat := by
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    simp only [UInt8.toNat_toUInt64]
    rw [Nat.mod_eq_of_lt hP]
  obtain ⟨w1, h1, h2, h3⟩ := onesLoop_spec ((x >>> P.toUInt64).toNat / 64 + 1) w (x >>> P.toUInt64) (by omega) hw
  obtain ⟨w2, e1, e2, e3⟩ := write_spec w1 0 1 (by omega) h2
  obtain ⟨w3, f1, f2, f3⟩ := write_spec w2 x P.toNat (by omega) e2
  refine ⟨w3, ?_, f2, ?_⟩
  · simp only [GolombRiceEncode, h1, Option.bind_eq_bind, Option.bind_some, e1, f1]
  · rw [f3, e3, h3, hq, golombEncode]
    simp [bitsBE, List.append_assoc]

def deltasU : UInt64 → List UInt64 → List UInt64
  | _, [] => []
  | last, v :: vs => (v - last) :: deltasU v vs

theorem encodeLoop_spec (P : UInt8) (hP : P.toNat < 64) : ∀ (vals : List UInt64) (w : BitStreamWriter) (last : UInt64),
    WOk w → ∃ w', encodeLoop P vals w last = some w' ∧ WOk w' ∧
      wbits w' = wbits w ++ (deltasU last vals).flatMap (fun d => golombEncode P.toNat d.toNat)
  | [], w, _, hw => ⟨w, rfl, hw, by simp [deltasU]⟩
  | v :: vs, w, last, hw => by
    obtain ⟨w1, h1, h2, h3⟩ := encode_spec w P (v - last) hP hw
    obtain ⟨w2, e1, e2, e3⟩ := encodeLoop_spec P hP vs w1 v h2
    refine ⟨w2, ?_, e2, ?_⟩
    · simp only [encodeLoop, h1, Option.bind_eq_bind, Option.bind_some, e1]
    · rw [e3, h3, deltasU, List.flatMap_cons, List.append_assoc]

def decodeN (P : UInt8) : Nat → BitStreamReader → Option (List UInt64 × BitStreamReader)
  | 0, r => some ([], r)
  | i + 1, r => do
    let (d, r) ← GolombRiceDecode r P
    let (ds, r) ← decodeN P i r
    some (d :: ds, r)

theorem decodeN_spec (P : UInt8) (hP : P.toNat < 64) : ∀ (ds : List UInt64) (r : BitStreamReader) (rest : List Bool),
    ROk r → rbits r = ds.flatMap (fun d => golombEncode P.toNat d.toNat) ++ rest →
    ∃ r', decodeN P ds.length r = some (ds, r') ∧ ROk r' ∧ rbits r' = rest
  | [], r, rest, hr, hb => ⟨r, rfl, hr, by simpa using hb⟩
  | d :: ds, r, rest, hr, hb => by
    rw [List.flatMap_cons, List.append_assoc] at hb
    obtain ⟨r1, h1, h2, h3⟩ := decode_spec r P d _ hP hr hb
    obtain ⟨r2, e1, e2, e3⟩ := decodeN_spec P hP ds r1 rest h2 h3
    exact ⟨r2, by simp [decodeN, h1, e1], e2, e3⟩

theorem checkLoop_decodeN (P : UInt8) : ∀ (n : Nat) (r : BitStreamReader),
    checkLoop P n r = (decodeN P n r).map (·.2)
  | 0, r => rfl
  | n + 1, r => by
    rw [checkLoop, decodeN]
    cases GolombRiceDecode r P with
    | none => rfl
    | some p =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [checkLoop_decodeN P n p.2]
      cases decodeN P n p.2 <;> rfl

end GcsGolomb
