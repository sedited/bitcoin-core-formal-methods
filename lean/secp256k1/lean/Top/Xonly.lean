import Top.Parse

namespace Top

open Field Spec Group Modinv

def beM (k v : ℕ) : List UInt8 := (List.range k).map fun i => (v / 256 ^ (k - 1 - i) % 256).toUInt8

theorem be32_eq (v : ℕ) : be32 v = beM 32 v := rfl

theorem beM_succ (k v : ℕ) : beM (k + 1) v = beM k (v / 256) ++ [(v % 256).toUInt8] := by
  simp only [beM, List.range_succ, List.map_append, List.map_cons, List.map_nil, Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [Nat.div_div_eq_div_mul, ← pow_succ']
  congr 4
  omega

theorem bval_snoc (l : List UInt8) (b : UInt8) : bval (l ++ [b]) = bval l * 256 + b.toNat := by
  simp [bval, List.foldl_append]

theorem beM_bval (l : List UInt8) : beM l.length (bval l) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    have hb := b.toNat_lt
    rw [List.length_append, List.length_singleton, beM_succ, bval_snoc,
      show (bval l * 256 + b.toNat) / 256 = bval l by omega,
      show (bval l * 256 + b.toNat) % 256 = b.toNat by omega, ih]
    congr 2
    exact UInt8.toNat_inj.mp (by simp)

theorem be32_bval (l : List UInt8) (h : l.length = 32) : be32 (bval l) = l := by
  rw [be32_eq, ← h, beM_bval]

theorem xonly_save_spec (chk : Bool) (g : Ge) (hg : GeOK g) (hi : g.infinity = 0) (hon : GeOn 7 g)
    (hy : (toF g.y).val % 2 = 0) : xonly_pubkey_save chk g = some (ptBytes (toPt 7 g)) := by
  cases chk
  · simp only [xonly_pubkey_save, Bool.false_eq_true, ite_false]
    rw [pubkey_save_spec false g hg hi hon]
  · obtain ⟨y2, e1, v1, -, n1, f1, -⟩ := fe_normalize_var_F true g.y hg.y
    obtain ⟨o, e2, ho⟩ := fe_is_odd_F true y2 v1 n1
    have o0 : o = 0 := UInt64.toNat_inj.mp (by rw [ho, f1, hy]; rfl)
    simp only [xonly_pubkey_save, ite_true]
    rw [e1, obind, e2, obind, o0, vbind (b := ((0 : UInt64) == 0)) _ rfl, pubkey_save_spec true g hg hi hon]

theorem xonly_pubkey_parse_spec (chk : Bool) (input32 : List UInt8) (hl : input32.length = 32) :
    xonly_pubkey_parse chk input32 = some (match liftX (beNat input32) with
      | some P => (1, ptBytes P)
      | none => (0, zeros64)) := by
  have hb : b32 (at32 input32 0) = beNat input32 := by
    rw [at32_b32 _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega), beNat_eq]
  obtain ⟨o, ok, e1, hok, hv⟩ := fe_set_b32_limit_F chk feU (at32 input32 0)
  simp only [xonly_pubkey_parse, liftX]
  rw [e1, obind]
  simp only
  by_cases hlt : b32 (at32 input32 0) < Field.P
  · have hok' : ok = true := by rw [hok]; simpa using hlt
    obtain ⟨vo, mo, no, fo, -⟩ := hv hok'
    rw [hok']
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hodd : (0 : Int) = 0 ∨ (0 : Int) = 1 := Or.inl rfl
    obtain ⟨r, ret, e2, hgr, ri, rx, h01, -, hroot, hpar, -⟩ := ge_set_xo_var_spec chk o 0 vo (by omega) hodd
    obtain ⟨r', ret', e2', -, l1, l0⟩ := ge_set_xo_var_liftXo chk o 0 vo (by omega) hodd (beNat input32)
      (by rw [fo, hb]) (by rw [← hb, ← P_eq_p]; exact hlt)
    rw [e2] at e2'
    simp only [Option.some.injEq, Prod.mk.injEq] at e2'
    obtain ⟨rfl, rfl⟩ := e2'
    simp only [show decide ((0 : Int) = 1) = false by decide] at l1 l0
    rw [e2, obind]
    simp only
    rcases h01 with h0 | h1
    · rw [h0, l0 h0]
      rfl
    · rw [h1, l1 h1]
      simp only [show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
      simp only [ge_is_in_correct_subgroup]
      rw [ge_verify_ok chk _ hgr, obind]
      simp only [pure_bind, show ((1 : Int) == 0) = false by decide, Bool.false_eq_true, ite_false]
      rw [xonly_save_spec chk r hgr ri (fun _ => onJ1.mpr (by rw [rx]; exact hroot h1)) hpar]
      rfl
  · have hok' : ok = false := by rw [hok]; simpa using hlt
    rw [hok']
    simp only [Bool.not_false, ite_true]
    have : ¬ beNat input32 < p := by rw [← hb, ← P_eq_p]; exact hlt
    simp only [liftXo, ite_eq_right this]
    rfl

end Top
