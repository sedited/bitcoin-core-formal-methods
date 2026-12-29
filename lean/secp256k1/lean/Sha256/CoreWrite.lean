import Sha256.Core
import Sha256.CoreTransformEq
import Sha256.Blocks

namespace CoreSha

open Sha256 (St BufRel hashBlocks compress)

def TrOK (tr : TransformType) : Prop :=
  ∀ s p (n : Nat), 64 * n ≤ p.length → tr s p n = some (hashBlocks s (p.take (64 * n)))

theorem Transform_spec : ∀ (n : Nat) (s : St) (p : List UInt8), 64 * n ≤ p.length →
    Transform n s p = some (hashBlocks s (p.take (64 * n)))
  | 0, s, p, _ => by simp [Transform, Sha256.hashBlocks, Sha256.blocks]
  | n + 1, s, p, h => by
    rw [Transform, Sha256.ite_t (by omega), transform_block_eq s p (by omega),
      Transform_spec n _ _ (by simp; omega), Sha256.hb_step s p n h]

theorem generic_ok : TrOK generic := fun s p n h => Transform_spec n s p h

abbrev X5 := St × List UInt8 × UInt64 × List UInt8 × UInt64

def ctail (s : St) (buf : List UInt8) (B : UInt64) (data : List UInt8) (bs : UInt64) : Option CSHA256 :=
  if data.length > 0 then (memcpy buf bs.toNat data data.length).bind fun buf => some ⟨s, buf, B + UInt64.ofNat data.length⟩
  else some ⟨s, buf, B⟩

def ccont (tr : TransformType) (x : X5) : Option CSHA256 :=
  (if x.2.2.2.1.length ≥ 64 then
      (tr x.1 x.2.2.2.1 (x.2.2.2.1.length / 64)).bind fun s =>
        some (s, List.drop (64 * (x.2.2.2.1.length / 64)) x.2.2.2.1, x.2.2.1 + UInt64.ofNat (64 * (x.2.2.2.1.length / 64)))
    else some (x.1, x.2.2.2.1, x.2.2.1)).bind fun y => ctail y.1 x.2.1 y.2.2 y.2.1 x.2.2.2.2

theorem ctail_spec (s : St) (buf : List UInt8) (B : UInt64) (data : List UInt8) (bs : UInt64) (L : Nat)
    (M : List UInt8) (hr : BufRel s buf L M) (hbs : bs.toNat = L % 64) (hB : B.toNat = L)
    (hd : L % 64 + data.length < 64) (hl : L + data.length < 2 ^ 64) :
    ∃ h', ctail s buf B data bs = some h' ∧ BufRel h'.s h'.buf h'.bytes.toNat (M ++ data) := by
  unfold ctail
  by_cases h0 : data.length = 0
  · have he : data = [] := List.eq_nil_of_length_eq_zero h0
    subst he
    rw [Sha256.ite_f (by simp)]
    refine ⟨_, rfl, ?_⟩
    simp only [List.append_nil, hB]
    exact hr
  · rw [Sha256.ite_t (by omega)]
    have hb : buf.length = 64 := hr.2.1
    have hm : memcpy buf bs.toNat data data.length =
        some (buf.take (L % 64) ++ data ++ buf.drop (L % 64 + data.length)) := by
      rw [memcpy, Sha256.ite_t (by rw [hbs, hb]; omega), hbs, List.take_length]
    rw [hm]
    refine ⟨_, rfl, ?_⟩
    have := Sha256.rel_tail s buf L M data hr hd
    have e : (B + UInt64.ofNat data.length).toNat = L + data.length := by
      rw [UInt64.toNat_add, hB, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [e]
    exact this

theorem ccont_spec (tr : TransformType) (hc : TrOK tr) (x : X5) (L : Nat) (M : List UInt8)
    (hr : BufRel x.1 x.2.1 L M) (hB : x.2.2.1.toNat = L) (hbs : x.2.2.2.2.toNat = L % 64)
    (hd : L % 64 = 0 ∨ L % 64 + x.2.2.2.1.length < 64) (hl : L + x.2.2.2.1.length < 2 ^ 64) :
    ∃ h', ccont tr x = some h' ∧ BufRel h'.s h'.buf h'.bytes.toNat (M ++ x.2.2.2.1) := by
  obtain ⟨s, buf, B, data, bs⟩ := x
  simp only at hr hB hbs hd hl
  unfold ccont
  simp only
  by_cases hb : 64 ≤ data.length
  · have h0 : L % 64 = 0 := by omega
    rw [Sha256.ite_t (by simpa using hb), hc s data (data.length / 64) (by omega)]
    simp only [Option.bind_some]
    have hr2 := Sha256.rel_blocks s buf L M data (data.length / 64) hr h0 (by omega)
    have e : (B + UInt64.ofNat (64 * (data.length / 64))).toNat = L + 64 * (data.length / 64) := by
      rw [UInt64.toNat_add, hB, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨h', e', hr'⟩ := ctail_spec _ buf _ (data.drop (64 * (data.length / 64))) bs _ _ hr2
      (by rw [hbs]; omega) e (by simp; omega) (by simp; omega)
    refine ⟨h', e', ?_⟩
    rw [List.append_assoc, List.take_append_drop] at hr'
    exact hr'
  · rw [Sha256.ite_f (by simpa using hb)]
    simp only [Option.bind_some]
    exact ctail_spec s buf B data bs L M hr hbs hB (by omega) hl

theorem write_spec (tr : TransformType) (hc : TrOK tr) (h : CSHA256) (M d : List UInt8)
    (hr : BufRel h.s h.buf h.bytes.toNat M) (hl : M.length + d.length < 2 ^ 64) :
    ∃ h', Write tr h d = some h' ∧ BufRel h'.s h'.buf h'.bytes.toNat (M ++ d) := by
  obtain ⟨s, buf, bytes⟩ := h
  have hL : bytes.toNat = M.length := hr.1
  have hn : (UInt64.ofNat d.length).toNat = d.length := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hbs : (bytes % 64).toNat = bytes.toNat % 64 := by rw [UInt64.toNat_mod]; rfl
  have hcl : (64 - bytes % 64).toNat = 64 - bytes.toNat % 64 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hbs]; simp; omega), hbs]; rfl
  have hsum : (bytes % 64 + UInt64.ofNat d.length).toNat = bytes.toNat % 64 + d.length := by
    rw [UInt64.toNat_add, hbs, hn]; exact Nat.mod_eq_of_lt (by omega)
  simp only [Write, Option.pure_def, Option.bind_eq_bind]
  split
  · rename_i hc1
    simp only [ne_eq, ← UInt64.toNat_inj, hbs, UInt64.toNat_zero, ge_iff_le, UInt64.le_iff_toNat_le, hsum] at hc1
    simp only [show (64 : UInt64).toNat = 64 from rfl] at hc1
    have hb : buf.length = 64 := hr.2.1
    have hm : memcpy buf (bytes % 64).toNat d (64 - bytes % 64).toNat =
        some (buf.take (bytes.toNat % 64) ++ d.take (64 - bytes.toNat % 64) ++
          buf.drop (bytes.toNat % 64 + (64 - bytes.toNat % 64))) := by
      rw [memcpy, Sha256.ite_t (by rw [hbs, hcl, hb]; omega), hbs, hcl]
    have hr1 := Sha256.rel_fill s buf bytes.toNat M d hr (by omega)
    have hlen1 : ((buf.take (bytes.toNat % 64) ++ d.take (64 - bytes.toNat % 64) ++
          buf.drop (bytes.toNat % 64 + (64 - bytes.toNat % 64)))).length = 64 := hr1.2.1
    rw [hm, Option.bind_some, hc _ _ 1 (by simp only [hlen1]; decide), Option.bind_some, Option.bind_some]
    simp only [Nat.mul_one, List.take_of_length_le (Nat.le_of_eq hlen1), Sha256.hb_one _ _ hlen1]
    have hB1 : (bytes + (64 - bytes % 64)).toNat = bytes.toNat + (64 - bytes.toNat % 64) := by
      rw [UInt64.toNat_add, hcl]; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨h', e, hr'⟩ := ccont_spec tr hc
      (compress s _, _, bytes + (64 - bytes % 64), d.drop (64 - bytes % 64).toNat, 0)
      (bytes.toNat + (64 - bytes.toNat % 64)) (M ++ d.take (64 - bytes.toNat % 64)) hr1 hB1
      (by simp; omega) (by simp; omega) (by simp only [List.length_drop, hcl]; omega)
    refine ⟨h', e, ?_⟩
    simp only [hcl] at hr'
    rw [List.append_assoc, List.take_append_drop] at hr'
    exact hr'
  · rename_i hc1
    simp only [ne_eq, ← UInt64.toNat_inj, hbs, UInt64.toNat_zero, ge_iff_le, UInt64.le_iff_toNat_le, hsum] at hc1
    simp only [show (64 : UInt64).toNat = 64 from rfl] at hc1
    simp only [Option.bind_some]
    exact ccont_spec tr hc (s, buf, bytes, d, bytes % 64) bytes.toNat M hr rfl hbs (by simp only; omega)
      (by simp only; omega)

end CoreSha
