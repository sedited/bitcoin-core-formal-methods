import Sha256.CoreD64
import Sha256.CoreD64T1
import Sha256.CoreD64T2
import Sha256.CoreD64T3
import Sha256.CoreWrite

namespace CoreSha

open Sha256 (St)

theorem digest_length (s : St) : (Sha256.digest s).length = 32 := by
  simp [Sha256.digest, Sha256.out32]

theorem sha256_64 (m : List UInt8) (h : m.length = 64) :
    Sha256.sha256 m = Sha256.digest (Sha256.compress (Sha256.compress Sha256.IV m) (Sha256.padTail 64)) := by
  simp only [Sha256.sha256, Sha256.pad, h]
  rw [Sha256.hb_app _ _ _ (by rw [h]), Sha256.hb_one _ _ h, Sha256.hb_one _ _ (by decide)]

theorem sha256_32 (d : List UInt8) (h : d.length = 32) :
    Sha256.sha256 d = Sha256.digest (Sha256.compress Sha256.IV (d ++ Sha256.padTail 32)) := by
  simp only [Sha256.sha256, Sha256.pad, h]
  rw [Sha256.hb_one _ _ (by simp [h, Sha256.padTail, Sha256.be64])]

theorem TransformD64_spec (inp : List UInt8) (hp : 64 ≤ inp.length) :
    TransformD64 inp = Sha256.sha256 (Sha256.sha256 (inp.take 64)) := by
  rw [TransformD64, td64_t1_eq inp hp, td64_t2_eq, td64_t3_eq, blk3, sha256_64 (inp.take 64) (by simp; omega),
    sha256_32 _ (digest_length _)]

theorem stateBytes_eq (s : St) : stateBytes s = Sha256.digest s := rfl

theorem padding1_eq : padding1.take 64 = Sha256.padTail 64 := by decide

theorem buffer2_eq : buffer2.drop 32 = Sha256.padTail 32 := by decide

theorem TransformD64Wrapper_spec (tr : TransformType) (hc : TrOK tr) (inp : List UInt8) (hp : 64 ≤ inp.length) :
    TransformD64Wrapper tr inp = some (Sha256.sha256 (Sha256.sha256 (inp.take 64))) := by
  have hl : (inp.take 64).length = 64 := by simp; omega
  have e1 : tr Initialize inp 1 = some (Sha256.compress Sha256.IV (inp.take 64)) := by
    rw [hc _ _ 1 (by omega), Sha256.hb_one _ _ hl]; rfl
  have e2 : ∀ s, tr s padding1 1 = some (Sha256.compress s (Sha256.padTail 64)) := by
    intro s
    rw [hc _ _ 1 (by decide), Sha256.hb_one _ _ (by decide), padding1_eq]
  have e3 : ∀ s, tr Initialize (stateBytes s ++ buffer2.drop 32) 1 =
      some (Sha256.compress Sha256.IV (Sha256.digest s ++ Sha256.padTail 32)) := by
    intro s
    have h64 : (Sha256.digest s ++ Sha256.padTail 32).length = 64 := by
      simp [digest_length, Sha256.padTail, Sha256.be64]
    rw [hc _ _ 1 (by rw [stateBytes_eq, buffer2_eq, h64]; decide), stateBytes_eq, buffer2_eq,
      List.take_of_length_le (by rw [h64]; decide), Sha256.hb_one _ _ h64]
    rfl
  simp only [TransformD64Wrapper, e1, e2, e3, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [sha256_64 _ hl, sha256_32 _ (digest_length _), stateBytes_eq]

def d64spec : Nat → List UInt8 → List UInt8
  | 0, _ => []
  | n + 1, inp => Sha256.sha256 (Sha256.sha256 (inp.take 64)) ++ d64spec n (inp.drop 64)

def D64OK (n : Nat) (f : TransformD64Type) : Prop :=
  ∀ inp, 64 * n ≤ inp.length → f inp = some (d64spec n inp)

theorem genericD64_ok : D64OK 1 genericD64 := fun inp h => by
  simp only [genericD64, TransformD64_spec inp (by omega), d64spec, List.append_nil]

theorem TransformD64Wrapper_ok (tr : TransformType) (hc : TrOK tr) : D64OK 1 (TransformD64Wrapper tr) :=
  fun inp h => by
    rw [TransformD64Wrapper_spec tr hc inp (by omega)]
    simp only [d64spec, List.append_nil]

theorem d64spec_add : ∀ (a b : Nat) (inp : List UInt8),
    d64spec (a + b) inp = d64spec a inp ++ d64spec b (inp.drop (64 * a))
  | 0, b, inp => by simp [d64spec]
  | a + 1, b, inp => by
    rw [show a + 1 + b = (a + b) + 1 by omega, d64spec, d64spec, d64spec_add a b, List.append_assoc, List.drop_drop,
      show 64 + 64 * a = 64 * (a + 1) by omega]

theorem d64spec_length : ∀ (n : Nat) (inp : List UInt8), (d64spec n inp).length = 32 * n
  | 0, _ => rfl
  | n + 1, inp => by
    rw [d64spec, List.length_append, Sha256.sha256_len, d64spec_length n]
    omega

theorem d64spec_chunk : ∀ (n : Nat) (inp : List UInt8) (i : Nat), i < n →
    ((d64spec n inp).drop (32 * i)).take 32 = Sha256.sha256 (Sha256.sha256 ((inp.drop (64 * i)).take 64))
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, inp, 0, _ => by
    rw [d64spec, Nat.mul_zero, List.drop_zero, List.drop_zero,
      List.take_append_of_le_length (by simp [Sha256.sha256_len]),
      List.take_of_length_le (by simp [Sha256.sha256_len])]
  | n + 1, inp, i + 1, h => by
    rw [d64spec, show 32 * (i + 1) = 32 + 32 * i by omega, ← List.drop_drop,
      List.drop_left' (Sha256.sha256_len _), d64spec_chunk n (inp.drop 64) i (by omega), List.drop_drop,
      show 64 + 64 * i = 64 * (i + 1) by omega]

theorem wayLoop_spec (tr : TransformD64Type) (n : Nat) (hn : 0 < n) (ok : D64OK n tr) :
    ∀ (blocks : Nat) (out inp : List UInt8), 64 * blocks ≤ inp.length →
      wayLoop tr n out inp blocks =
        some (out ++ d64spec (n * (blocks / n)) inp, inp.drop (64 * (n * (blocks / n))), blocks % n) := by
  intro blocks
  induction blocks using Nat.strongRecOn with
  | _ blocks ih =>
    intro out inp hl
    by_cases hb : n ≤ blocks
    · rw [wayLoop, dite_eq_left_of_eq_true (eq_true ⟨hn, hb⟩), ok inp (by have := Nat.mul_le_mul_left 64 hb; omega), Option.bind_some,
        ih (blocks - n) (by omega) _ _ (by simp; have := Nat.mul_le_mul_left 64 hb; omega)]
      have hd : blocks / n = (blocks - n) / n + 1 := Nat.div_eq_sub_div hn hb
      have hm : blocks % n = (blocks - n) % n := Nat.mod_eq_sub_mod hb
      rw [hd, hm, List.append_assoc, show n * ((blocks - n) / n + 1) = n + n * ((blocks - n) / n) by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm], d64spec_add, List.drop_drop,
        show 64 * n + 64 * (n * ((blocks - n) / n)) = 64 * (n + n * ((blocks - n) / n)) by rw [Nat.mul_add]]
    · rw [wayLoop, dite_eq_right_of_eq_false (eq_false (by omega)), Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [d64spec]

def D64Inv (inp0 : List UInt8) (b0 : Nat) (st : List UInt8 × List UInt8 × Nat) : Prop :=
  ∃ k, k ≤ b0 ∧ st = (d64spec k inp0, inp0.drop (64 * k), b0 - k)

theorem wayLoop_inv (tr : TransformD64Type) (n : Nat) (hn : 0 < n) (ok : D64OK n tr) (inp0 : List UInt8) (b0 : Nat)
    (hl : 64 * b0 ≤ inp0.length) (st : List UInt8 × List UInt8 × Nat) (hs : D64Inv inp0 b0 st) :
    ∃ st', wayLoop tr n st.1 st.2.1 st.2.2 = some st' ∧ D64Inv inp0 b0 st' ∧ st'.2.2 < n := by
  obtain ⟨k, hk, rfl⟩ := hs
  have hq : n * ((b0 - k) / n) ≤ b0 - k := Nat.mul_div_le (b0 - k) n
  refine ⟨_, wayLoop_spec tr n hn ok (b0 - k) _ _ (by simp; omega), ⟨k + n * ((b0 - k) / n), by omega, ?_⟩,
    Nat.mod_lt _ hn⟩
  rw [d64spec_add, List.drop_drop, ← Nat.mul_add, Nat.mod_def]
  congr 2
  omega

theorem optLoop_inv (o : Option TransformD64Type) (n : Nat) (hn : 0 < n) (ok : ∀ f, o = some f → D64OK n f)
    (inp0 : List UInt8) (b0 : Nat) (hl : 64 * b0 ≤ inp0.length) (st : List UInt8 × List UInt8 × Nat)
    (hs : D64Inv inp0 b0 st) : ∃ st', optLoop o n st = some st' ∧ D64Inv inp0 b0 st' := by
  cases o with
  | none => exact ⟨st, rfl, hs⟩
  | some f =>
    obtain ⟨st', e, h, _⟩ := wayLoop_inv f n hn (ok f rfl) inp0 b0 hl st hs
    exact ⟨st', e, h⟩

theorem SHA256D64_spec (sel : D64Sel) (h1 : D64OK 1 sel.d64) (h2 : ∀ f, sel.d64_2way = some f → D64OK 2 f)
    (h4 : ∀ f, sel.d64_4way = some f → D64OK 4 f) (h8 : ∀ f, sel.d64_8way = some f → D64OK 8 f)
    (inp : List UInt8) (blocks : Nat) (hl : 64 * blocks ≤ inp.length) :
    SHA256D64 sel inp blocks = some (d64spec blocks inp) := by
  have i0 : D64Inv inp blocks ([], inp, blocks) := ⟨0, Nat.zero_le _, by simp [d64spec]⟩
  obtain ⟨s8, e8, i8⟩ := optLoop_inv _ 8 (by decide) h8 inp blocks hl _ i0
  obtain ⟨s4, e4, i4⟩ := optLoop_inv _ 4 (by decide) h4 inp blocks hl _ i8
  obtain ⟨s2, e2, i2⟩ := optLoop_inv _ 2 (by decide) h2 inp blocks hl _ i4
  obtain ⟨s1, e1, ⟨k, hk, rfl⟩, hlt⟩ := wayLoop_inv _ 1 (by decide) h1 inp blocks hl _ i2
  have hkb : k = blocks := by simp at hlt; omega
  subst hkb
  simp only [SHA256D64, e8, e4, e2, e1, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

theorem SHA256D64_standard (inp : List UInt8) (blocks : Nat) (hl : 64 * blocks ≤ inp.length) :
    ∃ out, SHA256D64 standardSel inp blocks = some out ∧ out.length = 32 * blocks ∧
      ∀ i, i < blocks → (out.drop (32 * i)).take 32 = Sha256.sha256 (Sha256.sha256 ((inp.drop (64 * i)).take 64)) :=
  ⟨_, SHA256D64_spec standardSel genericD64_ok (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    inp blocks hl, d64spec_length blocks inp, d64spec_chunk blocks inp⟩

theorem SHA256D64_wrapper (tr : TransformType) (hc : TrOK tr) (w2 : Option TransformD64Type)
    (w4 : Option TransformD64Type) (w8 : Option TransformD64Type) (h2 : ∀ f, w2 = some f → D64OK 2 f)
    (h4 : ∀ f, w4 = some f → D64OK 4 f) (h8 : ∀ f, w8 = some f → D64OK 8 f)
    (inp : List UInt8) (blocks : Nat) (hl : 64 * blocks ≤ inp.length) :
    SHA256D64 ⟨TransformD64Wrapper tr, w2, w4, w8⟩ inp blocks = some (d64spec blocks inp) :=
  SHA256D64_spec _ (TransformD64Wrapper_ok tr hc) h2 h4 h8 inp blocks hl

end CoreSha
