import Sign.Loop

namespace Sign

open Field Spec Group Scalar MagGen Top Modinv

def InnerRes (o : Option (ℕ × ℕ × ℕ)) (v : Bool) (res : Option (Bool × Sc × Sc × Int)) : Prop :=
  match o with
  | none => res = none
  | some (r, s, rc) =>
    if v then ∃ R S, res = some (true, R, S, (rc : Int)) ∧ sval R = r ∧ sval S = s
    else res = some (false, MagGen.scalar_zero, MagGen.scalar_zero, 0)

def attemptsInvalid (seckey msg32 extra : List UInt8) (fuel : ℕ) : Option (ℕ × ℕ × ℕ) :=
  (List.range fuel).findSome? (ecdsaAttemptS 1 seckey msg32 extra)

theorem range_zero_add {α : Type} (g : ℕ → Option α) (fuel : ℕ) :
    (List.range fuel).findSome? (fun j => g (0 + j)) = (List.range fuel).findSome? g := by
  simp only [Nat.zero_add]

theorem cmov0 (chk : Bool) (r a : Sc) (hr : sval r < N) (ha : sval a < N) : scalar_cmov chk r a 0 = some r := by
  rw [scalar_cmov_spec chk r a 0 (Or.inl rfl) hr ha]
  rfl

theorem cmov1 (chk : Bool) (r a : Sc) (hr : sval r < N) (ha : sval a < N) : scalar_cmov chk r a 1 = some a := by
  rw [scalar_cmov_spec chk r a 1 (Or.inr rfl) hr ha]
  rfl

theorem sign_inner_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx) (fuel : ℕ)
    (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    InnerRes (if 1 ≤ beNat seckey ∧ beNat seckey < n then ecdsaSign (beNat seckey) msg32 (data.getD []) fuel
      else attemptsInvalid seckey msg32 (data.getD []) fuel) (decide (1 ≤ beNat seckey ∧ beNat seckey < n))
      (ecdsa_sign_inner chk ctx fuel msg32 seckey none data) := by
  obtain ⟨sec, es, vs⟩ := set_b32_seckey_spec chk (at32 seckey 0)
  rw [b32_at seckey hk] at es vs
  obtain ⟨msg, em, vm, -⟩ := msgmod_spec chk msg32 hm
  have hsl : sval sec < N := by rw [vs]; exact Nat.mod_lt _ (by decide)
  have hvalid : decide (beNat seckey < N ∧ beNat seckey ≠ 0) = decide (1 ≤ beNat seckey ∧ beNat seckey < n) := by
    rw [N_eq]; apply decide_eq_decide.mpr; omega
  unfold ecdsa_sign_inner
  rw [es, obind]
  dsimp only
  rw [hvalid]
  by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n
  · rw [decide_eq_true hv, ite_eq_left hv]
    simp only [↓reduceIte]
    rw [cmov0 chk sec MagGen.scalar_one hsl (by decide), obind, em, obind]
    dsimp only
    have hsv : sval sec = beNat seckey := by rw [vs, N_eq, Nat.mod_eq_of_lt hv.2]
    have hloop := sign_loop_spec chk h0 h0n ctx hc msg32 seckey hm hk data hd sec msg (beNat seckey) hsv hv.2 vm
      fuel 0 (MagGen.scalar_zero, MagGen.scalar_zero, 0) (by omega)
    rw [range_zero_add] at hloop
    have hkey : seckey = be32 (beNat seckey) := by rw [beNat_eq, be32_bval seckey hk]
    have hatt : ecdsaAttemptS (beNat seckey) seckey msg32 (data.getD []) =
        ecdsaAttempt (beNat seckey) msg32 (data.getD []) := by
      funext i
      have e := attemptS_eq (beNat seckey) msg32 (data.getD []) i
      rw [← hkey] at e
      exact e
    rw [hatt] at hloop
    unfold ecdsaSign
    generalize hres : sign_loop chk ctx none msg32 seckey data sec msg fuel 0
      (MagGen.scalar_zero, MagGen.scalar_zero, 0) = res at hloop
    rcases ho : (List.range fuel).findSome? (ecdsaAttempt (beNat seckey) msg32 (data.getD [])) with _ | ⟨r, s, rc⟩
    · rw [ho] at hloop
      simp only [LoopRes] at hloop
      rw [hloop]
      rfl
    · rw [ho] at hloop
      obtain ⟨R, S, eres, hR, hS, hrn, hsn⟩ := hloop
      rw [eres, obind]
      simp only [Bool.and_true, ite_true]
      rw [cmov0 chk R _ (by rw [hR, N_eq]; exact hrn) (by decide), obind,
        cmov0 chk S _ (by rw [hS, N_eq]; exact hsn) (by decide), obind]
      simp only [int_cmov]
      rw [vbind _ (by decide), vbind _ (by simp)]
      simp only [InnerRes, ↓reduceIte]
      exact ⟨R, S, rfl, hR, hS⟩
  · rw [decide_eq_false hv, ite_eq_right hv]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cmov1 chk sec MagGen.scalar_one hsl (by decide), obind, em, obind]
    dsimp only
    have hloop := sign_loop_spec chk h0 h0n ctx hc msg32 seckey hm hk data hd MagGen.scalar_one msg 1 rfl
      (by decide) vm fuel 0 (MagGen.scalar_zero, MagGen.scalar_zero, 0) (by omega)
    rw [range_zero_add] at hloop
    unfold attemptsInvalid
    generalize hres : sign_loop chk ctx none msg32 seckey data MagGen.scalar_one msg fuel 0
      (MagGen.scalar_zero, MagGen.scalar_zero, 0) = res at hloop
    rcases ho : (List.range fuel).findSome? (ecdsaAttemptS 1 seckey msg32 (data.getD [])) with _ | ⟨r, s, rc⟩
    · rw [ho] at hloop
      simp only [LoopRes] at hloop
      rw [hloop]
      rfl
    · rw [ho] at hloop
      obtain ⟨R, S, eres, hR, hS, hrn, hsn⟩ := hloop
      rw [eres, obind]
      simp only [Bool.and_false, Bool.false_eq_true, ite_false]
      rw [cmov1 chk R _ (by rw [hR, N_eq]; exact hrn) (by decide), obind,
        cmov1 chk S _ (by rw [hS, N_eq]; exact hsn) (by decide), obind]
      simp only [int_cmov]
      rw [vbind _ (by decide), vbind _ (by simp)]
      simp only [InnerRes, Bool.false_eq_true, ↓reduceIte]
      rfl

theorem sigsave_zero : signature_save MagGen.scalar_zero MagGen.scalar_zero = zeros64 := by decide

theorem ecdsa_sign_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx) (hb : ctx.built ≠ 0)
    (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32) (hk : seckey.length = 32)
    (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign chk ctx fuel msg32 seckey none data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map (fun x => (1, sigBytes x.1 x.2.1))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64)) := by
  have hi := sign_inner_spec chk h0 h0n ctx hc fuel hf msg32 seckey hm hk data hd
  unfold ecdsa_sign
  rw [show (ctx.built == 0) = false by simpa using hb]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n
  · rw [ite_eq_left hv] at hi ⊢
    rcases ho : ecdsaSign (beNat seckey) msg32 (data.getD []) fuel with _ | ⟨r, s, rc⟩
    · rw [ho] at hi
      simp only [InnerRes] at hi
      rw [hi]
      rfl
    · rw [ho] at hi
      simp only [InnerRes, decide_eq_true hv, ite_true] at hi
      obtain ⟨R, S, e, hR, hS⟩ := hi
      rw [e, obind]
      simp only [ite_true, Option.map_some, signature_save_spec, hR, hS]
      rfl
  · rw [ite_eq_right hv] at hi ⊢
    rcases ho : attemptsInvalid seckey msg32 (data.getD []) fuel with _ | ⟨r, s, rc⟩
    · rw [ho] at hi
      simp only [InnerRes] at hi
      rw [hi]
      rfl
    · rw [ho] at hi
      simp only [InnerRes, decide_eq_false hv, Bool.false_eq_true, ite_false] at hi
      rw [hi, obind]
      simp only [Bool.false_eq_true, ite_false, Option.map_some, sigsave_zero]
      rfl

theorem ecdsa_sign_recoverable_spec (chk : Bool) (h0 : H0c) (h0n : H0nc) (ctx : GenCtx) (hc : GenInv ctx)
    (hb : ctx.built ≠ 0) (fuel : ℕ) (hf : fuel ≤ 2 ^ 32) (msg32 seckey : List UInt8) (hm : msg32.length = 32)
    (hk : seckey.length = 32) (data : Option (List UInt8)) (hd : ∀ d, data = some d → d.length = 32) :
    ecdsa_sign_recoverable chk ctx fuel msg32 seckey none data =
      if 1 ≤ beNat seckey ∧ beNat seckey < n then
        (ecdsaSign (beNat seckey) msg32 (data.getD []) fuel).map
          (fun x => (1, sigBytes x.1 x.2.1 ++ [x.2.2.toUInt8]))
      else (attemptsInvalid seckey msg32 (data.getD []) fuel).map (fun _ => (0, zeros64 ++ [0])) := by
  have hi := sign_inner_spec chk h0 h0n ctx hc fuel hf msg32 seckey hm hk data hd
  unfold ecdsa_sign_recoverable
  rw [show (ctx.built == 0) = false by simpa using hb]
  simp only [Bool.false_eq_true, ite_false]
  by_cases hv : 1 ≤ beNat seckey ∧ beNat seckey < n
  · rw [ite_eq_left hv] at hi ⊢
    rcases ho : ecdsaSign (beNat seckey) msg32 (data.getD []) fuel with _ | ⟨r, s, rc⟩
    · rw [ho] at hi
      simp only [InnerRes] at hi
      rw [hi]
      rfl
    · rw [ho] at hi
      simp only [InnerRes, decide_eq_true hv, ite_true] at hi
      obtain ⟨R, S, e, hR, hS⟩ := hi
      rw [e, obind]
      simp only [ite_true, Option.map_some, recoverable_signature_save, signature_save_spec, hR, hS,
        Int.toNat_natCast]
      rfl
  · rw [ite_eq_right hv] at hi ⊢
    rcases ho : attemptsInvalid seckey msg32 (data.getD []) fuel with _ | ⟨r, s, rc⟩
    · rw [ho] at hi
      simp only [InnerRes] at hi
      rw [hi]
      rfl
    · rw [ho] at hi
      simp only [InnerRes, decide_eq_false hv, Bool.false_eq_true, ite_false] at hi
      rw [hi, obind]
      simp only [Bool.false_eq_true, ite_false, Option.map_some, recoverable_signature_save, sigsave_zero]
      rfl

end Sign
