import Sha256.Libsecp
import Sha256.LibsecpTransformEq
import Sha256.Blocks

namespace Libsecp

open Sha256 (St BufRel hashBlocks compress)

def CompOK (comp : Comp) : Prop :=
  ∀ s p (n : UInt64), 64 * n.toNat ≤ p.length → comp s p n = some (hashBlocks s (p.take (64 * n.toNat)))

theorem transform_loop_spec : ∀ (n : Nat) (s : St) (p : List UInt8), 64 * n ≤ p.length →
    transform_loop n s p = some (hashBlocks s (p.take (64 * n)))
  | 0, s, p, _ => by simp [transform_loop, Sha256.hashBlocks, Sha256.blocks]
  | n + 1, s, p, h => by
    rw [transform_loop, Sha256.ite_t (by omega), transform_impl_eq s p (by omega),
      transform_loop_spec n _ _ (by simp; omega), Sha256.hb_step s p n h]

theorem transform_ok : CompOK sha256_transform := fun s p n h => transform_loop_spec n.toNat s p h

abbrev X5 := St × List UInt8 × List UInt8 × UInt64 × UInt64

def tail (B : UInt64) (s : St) (buf data : List UInt8) (len bs : UInt64) : Option Sha :=
  if len ≠ 0 then (memcpy buf bs.toNat data len.toNat).bind fun buf => some ⟨s, buf, B⟩ else some ⟨s, buf, B⟩

def cont (comp : Comp) (B : UInt64) (x : X5) : Option Sha :=
  (if x.2.2.2.1 ≥ 64 then
      (comp x.1 x.2.2.1 (x.2.2.2.1 / 64)).bind fun s =>
        some (s, List.drop (x.2.2.2.1 / 64 * 64).toNat x.2.2.1, x.2.2.2.1 - x.2.2.2.1 / 64 * 64)
    else some (x.1, x.2.2.1, x.2.2.2.1)).bind fun y => tail B y.1 x.2.1 y.2.1 y.2.2 x.2.2.2.2

theorem u64_ne_zero (x : UInt64) : x ≠ 0 ↔ x.toNat ≠ 0 := by
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]

theorem tail_spec (B : UInt64) (s : St) (buf data : List UInt8) (len bs : UInt64) (L : Nat) (M : List UInt8)
    (hr : BufRel s buf L M) (hbs : bs.toNat = L % 64) (hlen : len.toNat = data.length) (hd : L % 64 + data.length < 64)
    (hB : B.toNat = L + data.length) :
    ∃ h', tail B s buf data len bs = some h' ∧ BufRel h'.s h'.buf h'.bytes.toNat (M ++ data) := by
  unfold tail
  by_cases h0 : data.length = 0
  · have he : data = [] := List.eq_nil_of_length_eq_zero h0
    subst he
    rw [Sha256.ite_f (by rw [u64_ne_zero, hlen]; simp)]
    refine ⟨_, rfl, ?_⟩
    simp only [List.append_nil, hB, List.length_nil, Nat.add_zero]
    exact hr
  · rw [Sha256.ite_t (by rw [u64_ne_zero, hlen]; exact h0)]
    have hb : buf.length = 64 := hr.2.1
    have hm : memcpy buf bs.toNat data len.toNat =
        some (buf.take (L % 64) ++ data ++ buf.drop (L % 64 + data.length)) := by
      rw [memcpy, Sha256.ite_t (by rw [hbs, hlen, hb]; omega), hbs, hlen, List.take_length]
    rw [hm]
    refine ⟨_, rfl, ?_⟩
    have := Sha256.rel_tail s buf L M data hr hd
    simp only [hB]
    exact this

theorem cont_spec (comp : Comp) (hc : CompOK comp) (B : UInt64) (x : X5) (L : Nat) (M : List UInt8)
    (hr : BufRel x.1 x.2.1 L M) (hlen : x.2.2.2.1.toNat = x.2.2.1.length) (hbs : x.2.2.2.2.toNat = L % 64)
    (hd : L % 64 = 0 ∨ L % 64 + x.2.2.1.length < 64) (hB : B.toNat = L + x.2.2.1.length) :
    ∃ h', cont comp B x = some h' ∧ BufRel h'.s h'.buf h'.bytes.toNat (M ++ x.2.2.1) := by
  obtain ⟨s, buf, data, len, bs⟩ := x
  simp only at hr hlen hbs hd hB
  unfold cont
  simp only
  by_cases hb : 64 ≤ data.length
  · have h0 : L % 64 = 0 := by omega
    have hk : (len / 64).toNat = data.length / 64 := by rw [UInt64.toNat_div, hlen]; rfl
    have hk64 : (len / 64 * 64).toNat = 64 * (data.length / 64) := by
      rw [UInt64.toNat_mul, hk]
      exact (Nat.mod_eq_of_lt (by have := UInt64.toNat_lt len; rw [hlen] at this; simp at this ⊢; omega)).trans
        (Nat.mul_comm _ _)
    have hl2 : (len - len / 64 * 64).toNat = data.length - 64 * (data.length / 64) := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hk64, hlen]; omega), hk64, hlen]
    rw [Sha256.ite_t (by rw [ge_iff_le, UInt64.le_iff_toNat_le, hlen]; simpa using hb),
      hc s data (len / 64) (by rw [hk]; omega)]
    simp only [Option.bind_some, hk, hk64]
    have hr2 := Sha256.rel_blocks s buf L M data (data.length / 64) hr h0 (by omega)
    obtain ⟨h', e, hr'⟩ := tail_spec B _ buf (data.drop (64 * (data.length / 64))) _ bs _ _ hr2
      (by rw [hbs]; omega) (by rw [hl2, List.length_drop]) (by simp; omega) (by simp; omega)
    refine ⟨h', e, ?_⟩
    rw [List.append_assoc, List.take_append_drop] at hr'
    exact hr'
  · rw [Sha256.ite_f (by rw [ge_iff_le, UInt64.le_iff_toNat_le, hlen]; simpa using hb)]
    simp only [Option.bind_some]
    exact tail_spec B s buf data len bs L M hr hbs hlen (by omega) hB

theorem write_spec (chk : Bool) (comp : Comp) (hc : CompOK comp) (h : Sha) (M d : List UInt8)
    (hr : BufRel h.s h.buf h.bytes.toNat M) (hl : M.length + d.length < 2 ^ 64) :
    ∃ h', sha256_write chk comp h d = some h' ∧ BufRel h'.s h'.buf h'.bytes.toNat (M ++ d) := by
  obtain ⟨s, buf, bytes⟩ := h
  have hL : bytes.toNat = M.length := hr.1
  have hn : (UInt64.ofNat d.length).toNat = d.length := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  have hbs : (bytes &&& 63).toNat = bytes.toNat % 64 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 6
  have hcl : (64 - (bytes &&& 63)).toNat = 64 - bytes.toNat % 64 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hbs]; simp; omega), hbs]; rfl
  have hby : (bytes + UInt64.ofNat d.length).toNat = bytes.toNat + d.length := by
    rw [UInt64.toNat_add, hn]; exact Nat.mod_eq_of_lt (by omega)
  have hv : vcheck chk (decide (bytes + UInt64.ofNat d.length ≥ UInt64.ofNat d.length)) = some () := by
    simp only [vcheck, ge_iff_le, UInt64.le_iff_toNat_le, hby, hn]; simp
  simp only [sha256_write, hv, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  split
  · rename_i hc1
    simp only [ne_eq, ← UInt64.toNat_inj, hbs, UInt64.toNat_zero, ge_iff_le, UInt64.le_iff_toNat_le, hcl, hn] at hc1
    have hb : buf.length = 64 := hr.2.1
    have hm : memcpy buf (bytes &&& 63).toNat d (64 - (bytes &&& 63)).toNat =
        some (buf.take (bytes.toNat % 64) ++ d.take (64 - bytes.toNat % 64) ++
          buf.drop (bytes.toNat % 64 + (64 - bytes.toNat % 64))) := by
      rw [memcpy, Sha256.ite_t (by rw [hbs, hcl, hb]; omega), hbs, hcl]
    have hr1 := Sha256.rel_fill s buf bytes.toNat M d hr hc1.2
    have hlen1 : ((buf.take (bytes.toNat % 64) ++ d.take (64 - bytes.toNat % 64) ++
          buf.drop (bytes.toNat % 64 + (64 - bytes.toNat % 64)))).length = 64 := hr1.2.1
    rw [hm, Option.bind_some, hc _ _ 1 (by simp only [hlen1]; decide), Option.bind_some, Option.bind_some]
    simp only [UInt64.toNat_one, Nat.mul_one, List.take_of_length_le (Nat.le_of_eq hlen1),
      Sha256.hb_one _ _ hlen1]
    obtain ⟨h', e, hr'⟩ := cont_spec comp hc (bytes + UInt64.ofNat d.length)
      (compress s _, _, d.drop (64 - (bytes &&& 63)).toNat, UInt64.ofNat d.length - (64 - (bytes &&& 63)), 0)
      (bytes.toNat + (64 - bytes.toNat % 64)) (M ++ d.take (64 - bytes.toNat % 64)) hr1
      (by simp only [List.length_drop, hcl]; rw [UInt64.toNat_sub_of_le _ _ (by
        rw [UInt64.le_iff_toNat_le, hcl, hn]; omega), hcl, hn]) (by simp; omega) (by simp; omega)
      (by simp only [List.length_drop, hcl, hby]; omega)
    refine ⟨h', e, ?_⟩
    simp only [hcl] at hr'
    rw [List.append_assoc, List.take_append_drop] at hr'
    exact hr'
  · rename_i hc1
    simp only [ne_eq, ← UInt64.toNat_inj, hbs, UInt64.toNat_zero, ge_iff_le, UInt64.le_iff_toNat_le, hcl, hn] at hc1
    simp only [Option.bind_some]
    exact cont_spec comp hc (bytes + UInt64.ofNat d.length) (s, buf, d, UInt64.ofNat d.length, bytes &&& 63)
      bytes.toNat M hr hn hbs (by simp only; omega) hby

end Libsecp
