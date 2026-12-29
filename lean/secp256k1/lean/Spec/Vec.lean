import Spec.ExecStd

namespace Spec

def hexv (s : String) : List UInt8 :=
  let d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else if c ≤ 'F' then c.toNat - 55 else c.toNat - 87
  let rec go : List Char → List UInt8
    | a :: b :: t => (d a * 16 + d b).toUInt8 :: go t
    | _ => []
  go s.toList

def ecdsaVec (pk msg : String) (r s : ℕ) : Bool :=
  match pubkeyParse (hexv pk) with
  | some P => ecdsaValid P (beNat (sha256 (hexv msg))) r s
  | none => false

def ecdsaVecLow (pk msg : String) (r s : ℕ) : Bool :=
  match pubkeyParse (hexv pk) with
  | some P => ecdsaValidLowS P (beNat (sha256 (hexv msg))) r s
  | none => false

def ecdsaVecE (pk msg : String) (r s : ℕ) : Bool :=
  match pubkeyParseE (hexv pk) with
  | some e => ecdsaE e (beNat (sha256 (hexv msg))) r s
  | none => false

def ecdsaVecLowE (pk msg : String) (r s : ℕ) : Bool :=
  match pubkeyParseE (hexv pk) with
  | some e => s ≤ n / 2 && ecdsaE e (beNat (sha256 (hexv msg))) r s
  | none => false

theorem ecdsaVec_eq (pk msg : String) (r s : ℕ) : ecdsaVec pk msg r s = ecdsaVecE pk msg r s := by
  unfold ecdsaVec ecdsaVecE
  have h := pubkeyParseE_rep (hexv pk)
  rcases hT : pubkeyParseE (hexv pk) with _ | e <;> rcases hS : pubkeyParse (hexv pk) with _ | P <;>
    rw [hT, hS] at h <;> simp only [ORep] at h
  exact ecdsa_eq e P h _ _ _

theorem ecdsaVecLow_eq (pk msg : String) (r s : ℕ) : ecdsaVecLow pk msg r s = ecdsaVecLowE pk msg r s := by
  unfold ecdsaVecLow ecdsaVecLowE ecdsaValidLowS
  have h := pubkeyParseE_rep (hexv pk)
  rcases hT : pubkeyParseE (hexv pk) with _ | e <;> rcases hS : pubkeyParse (hexv pk) with _ | P <;>
    rw [hT, hS] at h <;> simp only [ORep] at h
  simp only; rw [ecdsa_eq e P h]

theorem bip_of_exec (l : List (String × String × String × Bool))
    (h : l.all (fun v => bip340E (hexv v.1) (hexv v.2.1) (hexv v.2.2.1) == v.2.2.2) = true) :
    ∀ v ∈ l, bip340Valid (hexv v.1) (hexv v.2.1) (hexv v.2.2.1) = v.2.2.2 := by
  intro v hv
  rw [bip340_eq]
  simpa using List.all_eq_true.mp h v hv

theorem ecdsaVec_of_exec (l : List (ℕ × String × String × ℕ × ℕ × Bool))
    (h : l.all (fun v => ecdsaVecE v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 == v.2.2.2.2.2) = true) :
    ∀ v ∈ l, ecdsaVec v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 = v.2.2.2.2.2 := by
  intro v hv
  rw [ecdsaVec_eq]
  simpa using List.all_eq_true.mp h v hv

theorem ecdsaVecLow_of_exec (l : List (ℕ × String × String × ℕ × ℕ × Bool))
    (h : l.all (fun v => ecdsaVecLowE v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 == v.2.2.2.2.2) = true) :
    ∀ v ∈ l, ecdsaVecLow v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 = v.2.2.2.2.2 := by
  intro v hv
  rw [ecdsaVecLow_eq]
  simpa using List.all_eq_true.mp h v hv

end Spec
