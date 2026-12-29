import Ell.Loop

namespace Ell

open Field Spec Modinv Group MagConst Libsecp MagGen
open Sha256 (BufRel)

theorem ellFindV_false (x : F) : ∀ l : List (List UInt8 × ℕ), ellFindV false x l = ellFind x l
  | [] => rfl
  | (u32, c) :: rest => by
    simp only [ellFindV, ellFind, Bool.false_eq_true, false_and, ite_false]
    cases xswiftecInv x (beNat u32 : F) c with
    | some t => rfl
    | none => exact ellFindV_false x rest

theorem ellFindV_mem (chk : Bool) (x : F) : ∀ (l : List (List UInt8 × ℕ)) (u32 : List UInt8) (t : F),
    ellFindV chk x l = some (u32, t) →
      (∃ c, (u32, c) ∈ l ∧ xswiftecInv x (beNat u32 : F) c = some t) ∧ (chk = true → (beNat u32 : F) ≠ 0)
  | [] => fun _ _ h => by cases h
  | (v, c) :: rest => fun u32 t h => by
    simp only [ellFindV] at h
    by_cases hz : chk = true ∧ (beNat v : F) = 0
    · rw [ite_eq_left hz] at h; cases h
    · rw [ite_eq_right hz] at h
      rcases hi : xswiftecInv x (beNat v : F) c with _ | t'
      · rw [hi] at h
        obtain ⟨⟨c', hm, hc'⟩, hz'⟩ := ellFindV_mem chk x rest u32 t h
        exact ⟨⟨c', List.mem_cons_of_mem _ hm, hc'⟩, hz'⟩
      · rw [hi] at h
        cases h
        exact ⟨⟨c, List.mem_cons_self, hi⟩, fun hc e => hz ⟨hc, e⟩⟩

theorem ellFindV_true (x : F) : ∀ (l : List (List UInt8 × ℕ)) (r : List UInt8 × F),
    ellFindV true x l = some r → ellFind x l = some r
  | [] => fun _ h => by cases h
  | (v, c) :: rest => fun r h => by
    simp only [ellFindV, true_and] at h
    simp only [ellFind]
    by_cases hz : (beNat v : F) = 0
    · rw [ite_eq_left hz] at h; cases h
    · rw [ite_eq_right hz] at h
      cases hi : xswiftecInv x (beNat v : F) c with
      | some t' => rw [hi] at h; exact h
      | none => rw [hi] at h; exact ellFindV_true x rest r h

def ParRel (r : Option (List UInt8 × Fe)) (s : Option (List UInt8 × F)) (y : F) : Prop :=
  match s with
  | none => r = none
  | some (u32, tv) => ∃ t, r = some (u32, t) ∧ Valid t ∧ t.normalized = 1 ∧
      toF t = (if tv.val % 2 = y.val % 2 then tv else -tv)

theorem ell_var_spec (h0 : H0) (chk : Bool) (fuel : ℕ) (hf : fuel ≤ 2 ^ 31) (p : Ge) (hpx : Valid p.x)
    (hpy : Valid p.y) (hny : p.y.normalized = 1) (hxc : IsSquare (toF p.x ^ 3 + 7)) (hasher : Sha)
    (M : List UInt8) (hr : BufRel hasher.s hasher.buf hasher.bytes.toNat M) (hl : M.length < 2 ^ 40)
    (hm : M.length % 64 ≤ 51) :
    ParRel (elligatorswift_var chk fuel p hasher)
      (ellFindV chk (toF p.x) ((List.range fuel).map (candOf (fun c => Sha256.sha256 (M ++ le4 c))))) (toF p.y) := by
  have hloop := loop_spec h0 chk p.x hpx hxc hasher M hr hl hm fuel 0 [] 0 0 (by omega)
    (by unfold LState; simp)
  rw [← List.range_eq_range'] at hloop
  unfold elligatorswift_var xelligatorswift_var
  generalize ellFindV chk (toF p.x) ((List.range fuel).map (candOf (fun c => Sha256.sha256 (M ++ le4 c)))) = s
    at hloop ⊢
  rcases s with _ | ⟨u32, tv⟩
  · simp only [LoopRel] at hloop
    rw [hloop]
    rfl
  · obtain ⟨t, et, ft, vt, mt⟩ := hloop
    rw [et, rbind]
    dsimp only
    obtain ⟨t1, e1, v1, m1, n1, f1, -⟩ := fe_normalize_var_F chk t vt
    obtain ⟨ot, eot, hot⟩ := fe_is_odd_F chk t1 v1 n1
    obtain ⟨oy, eoy, hoy⟩ := fe_is_odd_F chk p.y hpy hny
    rw [e1, rbind, eot, rbind, eoy, rbind]
    rw [f1, ft] at hot
    by_cases hne : (ot != oy) = true
    · have hpar : ¬ tv.val % 2 = (toF p.y).val % 2 := by
        intro e
        apply bne_iff_ne.mp hne
        apply UInt64.toNat_inj.mp
        rw [hot, hoy, e]
      rw [ite_eq_left hne]
      obtain ⟨t2, e2, v2, m2, -, f2⟩ := fe_negate_F chk t1 1 v1 (by decide) (by decide) (by omega)
      obtain ⟨t3, e3, v3, m3, n3, f3, -⟩ := fe_normalize_var_F chk t2 v2
      rw [e2, rbind, e3, rbind]
      exact ⟨t3, rfl, v3, n3, by rw [f3, f2, f1, ft, ite_eq_right hpar]⟩
    · have hpar : tv.val % 2 = (toF p.y).val % 2 := by
        have e : ot = oy := by simpa using hne
        rw [← hot, ← hoy, e]
      rw [ite_eq_right hne]
      exact ⟨t1, rfl, v1, n1, by rw [f1, ft, ite_eq_left hpar]⟩

end Ell
