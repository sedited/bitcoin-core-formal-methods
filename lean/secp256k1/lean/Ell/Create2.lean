import Ell.Create
import Sign.Keys

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen Top
open Sha256 (BufRel)

def ellswiftCreateV (chk : Bool) (seckey : List UInt8) (aux : Option (List UInt8)) (fuel : ℕ) :
    Option (Bool × List UInt8) :=
  let valid := decide (1 ≤ beNat seckey ∧ beNat seckey < n)
  match (if valid then beNat seckey else 1) • G with
  | .zero => none
  | .some x y _ => do
    let (u32, t) ← ellFindV chk x (createCands seckey aux fuel)
    let t' := if t.val % 2 = y.val % 2 then t else -t
    pure (valid, if valid then u32 ++ be32 t'.val else List.replicate 64 0)

theorem createV_false (seckey : List UInt8) (aux : Option (List UInt8)) (fuel : ℕ) :
    ellswiftCreateV false seckey aux fuel = ellswiftCreate seckey aux fuel := by
  unfold ellswiftCreateV ellswiftCreate
  simp only [ellFindV_false]
  rfl

theorem createRng_eq (seckey : List UInt8) (aux : Option (List UInt8)) :
    createRng seckey aux = fun c => Sha256.sha256 (Sign.tagPrefix createTag ++ seckey ++ Sign.zeros32 ++
      aux.getD [] ++ Spec.le4 c) := by
  funext c
  rw [createRng, Sign.tagged_eq]
  simp only [List.append_assoc]
  rfl

theorem createCands_eq (seckey : List UInt8) (aux : Option (List UInt8)) (fuel : ℕ) :
    createCands seckey aux fuel = (List.range fuel).map (candOf (fun c => Sha256.sha256 (Sign.tagPrefix createTag ++
      seckey ++ Sign.zeros32 ++ aux.getD [] ++ Spec.le4 c))) := by
  rw [← createRng_eq]
  rfl

theorem hash_create (chk : Bool) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) :
    ∃ h1 h2 h3 h, sha256_initialize_midstate chk freshSha 64 create_midstate = some h1 ∧
      sha256_write chk sha256_transform h1 (seckey.take 32) = some h2 ∧
      sha256_write chk sha256_transform h2 Sign.zeros32 = some h3 ∧
      write_aux chk h3 aux = some h ∧
      BufRel h.s h.buf h.bytes.toNat (Sign.tagPrefix createTag ++ seckey ++ Sign.zeros32 ++ aux.getD []) ∧
      (Sign.tagPrefix createTag ++ seckey ++ Sign.zeros32 ++ aux.getD []).length % 64 ≤ 51 ∧
      (Sign.tagPrefix createTag ++ seckey ++ Sign.zeros32 ++ aux.getD []).length < 2 ^ 40 := by
  obtain ⟨h1, e1, r1⟩ := Sign.midstate_rel chk (Sign.tagPrefix createTag) (Sign.tagPrefix_len _) _ create_mid
  obtain ⟨h2, e2, r2⟩ := write_ok chk h1 _ seckey r1 (by rw [Sign.tagPrefix_len, hk]; omega)
  obtain ⟨h3, e3, r3⟩ := write_ok chk h2 _ Sign.zeros32 r2
    (by rw [List.length_append, Sign.tagPrefix_len, hk]; decide)
  refine ⟨h1, h2, h3, ?_⟩
  rw [List.take_of_length_le (le_of_eq hk)]
  cases aux with
  | none =>
    refine ⟨h3, e1, e2, e3, rfl, by simpa using r3, ?_, ?_⟩ <;>
      simp [Sign.tagPrefix_len, hk, Sign.zeros32]
  | some a =>
    have hal := ha a rfl
    obtain ⟨h4, e4, r4⟩ := write_ok chk h3 _ a r3
      (by rw [List.length_append, List.length_append, Sign.tagPrefix_len, hk, hal]; decide)
    refine ⟨h4, e1, e2, e3, ?_, by simpa using r4, ?_, ?_⟩
    · show sha256_write chk sha256_transform h3 (a.take 32) = some h4
      rw [List.take_of_length_le (le_of_eq hal), e4]
    · simp [Sign.tagPrefix_len, hk, Sign.zeros32, hal]
    · simp [Sign.tagPrefix_len, hk, Sign.zeros32, hal]

theorem cand_mem (seckey : List UInt8) (aux : Option (List UInt8)) (fuel : ℕ) (u32 : List UInt8) (c : ℕ)
    (h : (u32, c) ∈ createCands seckey aux fuel) : u32.length = 32 ∧ c < 8 := by
  unfold createCands at h
  obtain ⟨i, -, hi⟩ := List.mem_map.mp h
  simp only [createCand, Prod.mk.injEq] at hi
  obtain ⟨h1, h2⟩ := hi
  refine ⟨by rw [← h1, createRng]; exact Sign.tag_len _ _, by rw [← h2]; exact Nat.mod_lt _ (by decide)⟩

theorem create_spec (h0 : H0) (h0c : H0c) (chk : Bool) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (seckey : List UInt8) (hk : seckey.length = 32) (aux : Option (List UInt8))
    (ha : ∀ a, aux = some a → a.length = 32) :
    ellswift_create chk ctx fuel seckey aux =
      (ellswiftCreateV chk seckey aux fuel).map (fun r => (if r.1 then 1 else 0, r.2)) := by
  obtain ⟨sk, p, eh, -, hp, hpi, hpon, hpt⟩ := Sign.helper_spec chk h0c ctx hc seckey hk
  obtain ⟨hk1, hkn⟩ := Sign.effKey_range seckey
  obtain ⟨x, y, hxy, hK⟩ := Sign.gen_nonzero (Sign.effKey seckey) hk1 hkn
  obtain ⟨-, fx, fy⟩ := Sign.pt_coords p hpon x y hxy (hpt.trans hK)
  obtain ⟨px, epx, vpx, -, -, fpx, -⟩ := fe_normalize_var_F chk p.x hp.x
  obtain ⟨py, epy, vpy, -, npy, fpy, -⟩ := fe_normalize_var_F chk p.y hp.y
  obtain ⟨h1, h2, h3, h, eh1, eh2, eh3, eh4, rh, hm, hl⟩ := hash_create chk seckey hk aux ha
  have hcurve : y ^ 2 = x ^ 3 + 7 := (nonsingular_iff 7 x y seven_ne).mp hxy
  have hxc : IsSquare (toF px ^ 3 + 7) := ⟨y, by rw [fpx, fx, ← hcurve, pow_two]⟩
  have hell := ell_var_spec h0 chk fuel hf { p with x := px, y := py } vpx vpy npy hxc h _ rh hl hm
  simp only [] at hell
  rw [fpx, fx, fpy, fy, ← createCands_eq] at hell
  have hspec : ellswiftCreateV chk seckey aux fuel = (do
      let (u32, t) ← ellFindV chk x (createCands seckey aux fuel)
      let t' := if t.val % 2 = y.val % 2 then t else -t
      pure (decide (1 ≤ beNat seckey ∧ beNat seckey < n),
        if decide (1 ≤ beNat seckey ∧ beNat seckey < n) then u32 ++ be32 t'.val else List.replicate 64 0)) := by
    unfold ellswiftCreateV
    have e : (if decide (1 ≤ beNat seckey ∧ beNat seckey < n) = true then beNat seckey else 1) = Sign.effKey seckey := by
      unfold Sign.effKey; by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n <;> simp [hv]
    simp only []
    rw [e, hK]
  rw [hspec]
  unfold ellswift_create
  rw [show (ctx.built == 0) = false by simpa using hb]
  simp only [Bool.false_eq_true, ite_false]
  rw [eh, rbind]
  rw [epx, rbind, epy, rbind]
  dsimp only
  rw [eh1, rbind, eh2, rbind, eh3, rbind, eh4, rbind]
  generalize hs : ellFindV chk x (createCands seckey aux fuel) = s at hell ⊢
  rcases s with _ | ⟨u32, tv⟩
  · simp only [ParRel] at hell
    rw [hell]
    rfl
  · obtain ⟨t, et, vt, nt, ft⟩ := hell
    obtain ⟨tb, etb, ltb, btb⟩ := fe_get_b32_F chk t vt nt
    rw [et, rbind]
    dsimp only
    rw [etb, rbind]
    have htb : tb = be32 (if tv.val % 2 = y.val % 2 then tv else -tv).val := by
      rw [← ft, ← btb, be32_bval tb ltb]
    rw [htb]
    by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n
    · simp only [decide_eq_true hv, ite_true, Bool.not_true, Sign.memczero_false]
      rfl
    · simp only [decide_eq_false hv, Bool.false_eq_true, ite_false, Bool.not_false, Sign.memczero_true]
      obtain ⟨⟨c, hmem, -⟩, -⟩ := ellFindV_mem chk x _ u32 tv hs
      obtain ⟨hl32, -⟩ := cand_mem seckey aux fuel u32 c hmem
      simp [be32, hl32]

end Ell
