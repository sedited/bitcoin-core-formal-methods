namespace StrEncodings

def lowBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, v => lowBits k (v / 2) ++ [v % 2 == 1]

def encodeBits (w : Nat) : List Nat → List Bool
  | [] => []
  | x :: xs => lowBits w x ++ encodeBits w xs

theorem lowBits_length (k v : Nat) : (lowBits k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [lowBits, ih]

theorem encodeBits_length (w : Nat) (xs : List Nat) : (encodeBits w xs).length = xs.length * w := by
  induction xs with
  | nil => simp [encodeBits]
  | cons x xs ih =>
    simp [encodeBits, lowBits_length, ih, Nat.succ_mul]
    omega

theorem encodeBits_append (w : Nat) (xs ys : List Nat) :
    encodeBits w (xs ++ ys) = encodeBits w xs ++ encodeBits w ys := by
  induction xs with
  | nil => simp [encodeBits]
  | cons x xs ih => simp [encodeBits, ih, List.append_assoc]

theorem lowBits_mod (k v : Nat) : lowBits k (v % 2 ^ k) = lowBits k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [lowBits]
    have h1 : (v % 2 ^ (k + 1)) % 2 = v % 2 := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_mod]
    have h2 : (v % 2 ^ (k + 1)) / 2 = (v / 2) % 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, Nat.add_comm, Nat.mul_add_div (by decide : 0 < 2)]
      have : v % 2 / 2 = 0 := Nat.div_eq_of_lt (Nat.mod_lt v (by decide))
      omega
    rw [h1, h2, ih]

theorem lowBits_add (a b v : Nat) : lowBits (a + b) v = lowBits a (v / 2 ^ b) ++ lowBits b v := by
  induction b generalizing v with
  | zero => simp [lowBits]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [lowBits]
    rw [ih (v / 2), Nat.div_div_eq_div_mul, ← Nat.pow_succ', List.append_assoc]

theorem lowBits_shift_add (a b acc v : Nat) (hv : v < 2 ^ b) :
    lowBits (a + b) (acc * 2 ^ b + v) = lowBits a acc ++ lowBits b v := by
  rw [lowBits_add]
  have hdiv : (acc * 2 ^ b + v) / 2 ^ b = acc := by
    rw [Nat.mul_comm acc (2 ^ b), Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hv, Nat.add_zero]
  have hmod : lowBits b (acc * 2 ^ b + v) = lowBits b v := by
    rw [← lowBits_mod b (acc * 2 ^ b + v), Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  rw [hdiv, hmod]

theorem lowBits_zero (k : Nat) : lowBits k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [lowBits, Nat.zero_div, Nat.zero_mod]
    rw [ih]
    have hrep : ∀ n (a : Bool), List.replicate n a ++ [a] = List.replicate (n + 1) a := by
      intro n a
      induction n with
      | zero => rfl
      | succ n ihn => simp [List.replicate_succ, ihn]
    exact hrep k false

theorem lowBits_inj (k a b : Nat) (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : lowBits k a = lowBits k b) : a = b := by
  induction k generalizing a b with
  | zero =>
    simp at ha hb
    omega
  | succ k ih =>
    simp only [lowBits] at h
    have hsplit := List.append_inj h (by simp [lowBits_length])
    have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2)
      (by rw [Nat.pow_succ] at ha; omega)
      (by rw [Nat.pow_succ] at hb; omega)
      hsplit.1
    have hmod : (a % 2 == 1) = (b % 2 == 1) := by
      simpa using hsplit.2
    have hm : a % 2 = b % 2 := by
      by_cases ha2 : a % 2 = 1 <;> by_cases hb2 : b % 2 = 1 <;> simp_all <;> omega
    omega

theorem encodeBits_inj (w : Nat) (hw : 0 < w) (xs ys : List Nat)
    (hx : ∀ x ∈ xs, x < 2 ^ w) (hy : ∀ y ∈ ys, y < 2 ^ w)
    (h : encodeBits w xs = encodeBits w ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hl := congrArg List.length h
      simp [encodeBits, lowBits_length] at hl
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hl := congrArg List.length h
      simp [encodeBits, lowBits_length] at hl
      omega
    | cons y ys =>
      simp only [encodeBits] at h
      have hsplit := List.append_inj h (by simp [lowBits_length])
      have hxy := lowBits_inj w x y (hx x (by simp)) (hy y (by simp)) hsplit.1
      have hxs := ih ys (fun a ha => hx a (by simp [ha])) (fun b hb => hy b (by simp [hb])) hsplit.2
      rw [hxy, hxs]

theorem lowBits_eq_replicate_false_iff (k v : Nat) (hv : v < 2 ^ k) :
    lowBits k v = List.replicate k false ↔ v = 0 := by
  constructor
  · intro h
    rw [← lowBits_zero k] at h
    exact lowBits_inj k v 0 hv (Nat.two_pow_pos k) h
  · intro h
    rw [h, lowBits_zero]

private theorem testBit_mul_two_pow_add (a b v i : Nat) (hv : v < 2 ^ b) :
    (a * 2 ^ b + v).testBit i = if i < b then v.testBit i else a.testBit (i - b) := by
  by_cases hi : i < b
  · rw [ite_eq_left hi]
    have h1 : (a * 2 ^ b + v) % 2 ^ b = v := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
    have h2 := congrArg (fun z => z.testBit i) h1
    rw [Nat.testBit_mod_two_pow] at h2
    simpa [hi] using h2
  · rw [ite_eq_right hi]
    have hge : b ≤ i := Nat.le_of_not_lt hi
    have hdiv : (a * 2 ^ b + v) / 2 ^ i = a / 2 ^ (i - b) := by
      have hi_eq : i = b + (i - b) := by omega
      have hpow : 2 ^ i = 2 ^ b * 2 ^ (i - b) := by rw [← Nat.pow_add, ← hi_eq]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ b),
        Nat.mul_add_div (Nat.two_pow_pos b), Nat.div_eq_of_lt hv, Nat.add_zero]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

theorem shiftLeft_or_eq_add (a b v : Nat) (hv : v < 2 ^ b) :
    (a <<< b) ||| v = a * 2 ^ b + v := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_mul_two_pow_add a b v i hv]
  by_cases hi : i < b
  · have hge : ¬ b ≤ i := by omega
    simp [hi, hge]
  · have hge : b ≤ i := by omega
    have hv0 : v.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge))
    simp [hi, hge, hv0]

theorem and_pow_sub_one (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem shiftLeft_one (k : Nat) : 1 <<< k = 2 ^ k := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]

def drainBits (tobits maxv : Nat) (hto : 0 < tobits) (acc bits : Nat) (out : List Nat) : Nat × List Nat :=
  if _h : bits ≥ tobits then
    let bits' := bits - tobits
    let v := (acc >>> bits') &&& maxv
    drainBits tobits maxv hto acc bits' (out ++ [v])
  else
    (bits, out)
termination_by bits
decreasing_by omega

def convertBitsLoop (frombits tobits maxv maxAcc : Nat) (hto : 0 < tobits) (pad : Bool)
    (acc bits : Nat) (out : List Nat) : List Nat → Option (List Nat)
  | [] =>
    if pad then
      if bits > 0 then
        some (out ++ [(acc <<< (tobits - bits)) &&& maxv])
      else
        some out
    else if bits ≥ frombits || ((acc <<< (tobits - bits)) &&& maxv) != 0 then
      none
    else
      some out
  | v :: rest =>
    let acc' := ((acc <<< frombits) ||| v) &&& maxAcc
    let bits' := bits + frombits
    let (bits'', out') := drainBits tobits maxv hto acc' bits' out
    convertBitsLoop frombits tobits maxv maxAcc hto pad acc' bits'' out' rest

def convertBits (frombits tobits : Nat) (pad : Bool) (xs : List Nat) : Option (List Nat) :=
  if h : 0 < frombits ∧ 0 < tobits then
    let maxv := (1 <<< tobits) - 1
    let maxAcc := (1 <<< (frombits + tobits - 1)) - 1
    convertBitsLoop frombits tobits maxv maxAcc h.2 pad 0 0 [] xs
  else
    none

def convertBitsWith (frombits tobits : Nat) (pad : Bool) (infn : α → Option Nat) (xs : List α) :
    Option (List Nat) :=
  match xs.mapM infn with
  | none => none
  | some ns => convertBits frombits tobits pad ns

theorem drainBits_bits_lt (tobits maxv : Nat) (hto : 0 < tobits) (acc bits : Nat) (out : List Nat) :
    (drainBits tobits maxv hto acc bits out).1 < tobits := by
  unfold drainBits
  split
  · exact drainBits_bits_lt tobits maxv hto acc (bits - tobits) _
  · omega
termination_by bits
decreasing_by omega

theorem drainBits_bits_mod (tobits maxv : Nat) (hto : 0 < tobits) (acc bits : Nat) (out : List Nat) :
    (drainBits tobits maxv hto acc bits out).1 = bits % tobits := by
  unfold drainBits
  split
  · rename_i hge
    rw [drainBits_bits_mod tobits maxv hto acc (bits - tobits) _]
    have := Nat.mod_eq_sub_mod hge
    omega
  · rename_i hlt
    exact (Nat.mod_eq_of_lt (Nat.lt_of_not_le hlt)).symm
termination_by bits
decreasing_by omega

theorem drainBits_len (tobits maxv : Nat) (hto : 0 < tobits) (acc bits : Nat) (out : List Nat) :
    (drainBits tobits maxv hto acc bits out).2.length = out.length + bits / tobits := by
  unfold drainBits
  split
  · rename_i hge
    rw [drainBits_len tobits maxv hto acc (bits - tobits) _]
    simp only [List.length_append, List.length_singleton]
    have hdiv : bits / tobits = (bits - tobits) / tobits + 1 := by
      have := Nat.div_eq_sub_div hto hge
      omega
    omega
  · rename_i hlt
    rw [Nat.div_eq_of_lt (Nat.lt_of_not_le hlt), Nat.add_zero]
termination_by bits
decreasing_by omega

theorem drainBits_range (tobits : Nat) (hto : 0 < tobits) (acc bits : Nat) (out : List Nat)
    (hout : ∀ y ∈ out, y < 2 ^ tobits) :
    ∀ y ∈ (drainBits tobits ((1 <<< tobits) - 1) hto acc bits out).2, y < 2 ^ tobits := by
  unfold drainBits
  split
  · apply drainBits_range tobits hto acc (bits - tobits) _
    intro y hy
    simp only [List.mem_append, List.mem_singleton] at hy
    rcases hy with hy | rfl
    · exact hout y hy
    · rw [shiftLeft_one, and_pow_sub_one]
      exact Nat.mod_lt _ (Nat.two_pow_pos tobits)
  · exact hout
termination_by bits
decreasing_by omega

theorem drainBits_inv (tobits : Nat) (hto : 0 < tobits) (acc bits : Nat) (out : List Nat) :
    let res := drainBits tobits ((1 <<< tobits) - 1) hto acc bits out
    encodeBits tobits res.2 ++ lowBits res.1 acc = encodeBits tobits out ++ lowBits bits acc := by
  unfold drainBits
  split
  · rename_i hge
    dsimp only
    have ih := drainBits_inv tobits hto acc (bits - tobits)
      (out ++ [(acc >>> (bits - tobits)) &&& ((1 <<< tobits) - 1)])
    dsimp only at ih
    rw [ih, encodeBits_append]
    simp only [encodeBits, List.append_nil, List.append_assoc]
    congr 1
    rw [shiftLeft_one, and_pow_sub_one, Nat.shiftRight_eq_div_pow, lowBits_mod]
    have hadd : tobits + (bits - tobits) = bits := by omega
    rw [← lowBits_add, hadd]
  · rfl
termination_by bits
decreasing_by omega

theorem convertBitsLoop_range (frombits tobits maxAcc : Nat) (hto : 0 < tobits) (pad : Bool)
    (acc bits : Nat) (out xs res : List Nat)
    (hout : ∀ y ∈ out, y < 2 ^ tobits)
    (h : convertBitsLoop frombits tobits ((1 <<< tobits) - 1) maxAcc hto pad acc bits out xs = some res) :
    ∀ y ∈ res, y < 2 ^ tobits := by
  induction xs generalizing acc bits out with
  | nil =>
    unfold convertBitsLoop at h
    split at h
    · split at h
      · cases h
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact hout y hy
        · rw [shiftLeft_one, and_pow_sub_one]
          exact Nat.mod_lt _ (Nat.two_pow_pos tobits)
      · cases h; exact hout
    · split at h
      · cases h
      · cases h; exact hout
  | cons v rest ih =>
    unfold convertBitsLoop at h
    dsimp only at h
    exact ih _ _ _ (drainBits_range tobits hto _ _ out hout) h

theorem convertBits_range (frombits tobits : Nat) (pad : Bool) (xs res : List Nat)
    (h : convertBits frombits tobits pad xs = some res) :
    ∀ y ∈ res, y < 2 ^ tobits := by
  unfold convertBits at h
  split at h
  · exact convertBitsLoop_range frombits tobits _ _ pad 0 0 [] xs res (by simp) h
  · cases h

theorem convertBitsLoop_pad_some (frombits tobits maxv maxAcc : Nat) (hto : 0 < tobits)
    (acc bits : Nat) (out xs : List Nat) :
    ∃ res, convertBitsLoop frombits tobits maxv maxAcc hto true acc bits out xs = some res := by
  induction xs generalizing acc bits out with
  | nil =>
    unfold convertBitsLoop
    simp only [ite_true]
    split <;> exact ⟨_, rfl⟩
  | cons v rest ih =>
    unfold convertBitsLoop
    exact ih _ _ _

theorem convertBits_pad_some (frombits tobits : Nat) (hfb : 0 < frombits) (htb : 0 < tobits)
    (xs : List Nat) : ∃ res, convertBits frombits tobits true xs = some res := by
  unfold convertBits
  rw [dite_eq_left ⟨hfb, htb⟩]
  exact convertBitsLoop_pad_some frombits tobits _ _ htb 0 0 [] xs

theorem convertBitsLoop_len_pad (frombits tobits maxv maxAcc : Nat) (hto : 0 < tobits)
    (acc bits : Nat) (out xs res : List Nat) (hbits : bits < tobits)
    (h : convertBitsLoop frombits tobits maxv maxAcc hto true acc bits out xs = some res) :
    res.length = out.length + (bits + xs.length * frombits + tobits - 1) / tobits := by
  induction xs generalizing acc bits out with
  | nil =>
    unfold convertBitsLoop at h
    simp only [ite_true] at h
    split at h
    · rename_i hpos
      cases h
      simp only [List.length_append, List.length_singleton, List.length_nil, Nat.zero_mul, Nat.add_zero]
      have h1 : bits + tobits - 1 = tobits * 1 + (bits - 1) := by omega
      have h2 : (bits + tobits - 1) / tobits = 1 := by
        rw [h1, Nat.mul_add_div hto, Nat.div_eq_of_lt (by omega : bits - 1 < tobits)]
      omega
    · rename_i hzero
      cases h
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
      have hb0 : bits = 0 := by omega
      rw [hb0]
      have : (0 + tobits - 1) / tobits = 0 := Nat.div_eq_of_lt (by omega)
      omega
  | cons v rest ih =>
    unfold convertBitsLoop at h
    dsimp only at h
    have hblt := drainBits_bits_lt tobits maxv hto (((acc <<< frombits) ||| v) &&& maxAcc) (bits + frombits) out
    have hres := ih _ _ _ hblt h
    rw [drainBits_len, drainBits_bits_mod] at hres
    rw [hres]
    simp only [List.length_cons, Nat.succ_mul]
    have hdivmod := Nat.div_add_mod (bits + frombits) tobits
    have hrew : bits + (rest.length * frombits + frombits) + tobits - 1 =
        tobits * ((bits + frombits) / tobits) + ((bits + frombits) % tobits + rest.length * frombits + tobits - 1) := by
      omega
    rw [hrew, Nat.mul_add_div hto]
    omega

theorem convertBits_pad_length (frombits tobits : Nat) (hfb : 0 < frombits) (htb : 0 < tobits)
    (xs res : List Nat) (h : convertBits frombits tobits true xs = some res) :
    res.length = (xs.length * frombits + tobits - 1) / tobits := by
  unfold convertBits at h
  rw [dite_eq_left ⟨hfb, htb⟩] at h
  have hlen := convertBitsLoop_len_pad frombits tobits _ _ htb 0 0 [] xs res htb h
  simpa using hlen

theorem convertBitsLoop_len_nopad (frombits tobits maxv maxAcc : Nat) (hto : 0 < tobits)
    (acc bits : Nat) (out xs res : List Nat) (hbits : bits < tobits)
    (h : convertBitsLoop frombits tobits maxv maxAcc hto false acc bits out xs = some res) :
    res.length = out.length + (bits + xs.length * frombits) / tobits := by
  induction xs generalizing acc bits out with
  | nil =>
    unfold convertBitsLoop at h
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    · cases h
      simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
      rw [Nat.div_eq_of_lt hbits, Nat.add_zero]
  | cons v rest ih =>
    unfold convertBitsLoop at h
    dsimp only at h
    have hblt := drainBits_bits_lt tobits maxv hto (((acc <<< frombits) ||| v) &&& maxAcc) (bits + frombits) out
    have hres := ih _ _ _ hblt h
    rw [drainBits_len, drainBits_bits_mod] at hres
    rw [hres]
    simp only [List.length_cons, Nat.succ_mul]
    have hdivmod := Nat.div_add_mod (bits + frombits) tobits
    have hrew : bits + (rest.length * frombits + frombits) =
        tobits * ((bits + frombits) / tobits) + ((bits + frombits) % tobits + rest.length * frombits) := by
      omega
    rw [hrew, Nat.mul_add_div hto]
    omega

theorem convertBits_nopad_length (frombits tobits : Nat) (hfb : 0 < frombits) (htb : 0 < tobits)
    (xs res : List Nat) (h : convertBits frombits tobits false xs = some res) :
    res.length = (xs.length * frombits) / tobits := by
  unfold convertBits at h
  rw [dite_eq_left ⟨hfb, htb⟩] at h
  have hlen := convertBitsLoop_len_nopad frombits tobits _ _ htb 0 0 [] xs res htb h
  simpa using hlen

def convertBitsStep (frombits tobits : Nat) (hto : 0 < tobits)
    (acc bits : Nat) (out : List Nat) : List Nat → Nat × Nat × List Nat
  | [] => (acc, bits, out)
  | v :: rest =>
    let maxv := (1 <<< tobits) - 1
    let maxAcc := (1 <<< (frombits + tobits - 1)) - 1
    let acc' := ((acc <<< frombits) ||| v) &&& maxAcc
    let bits' := bits + frombits
    let (bits'', out') := drainBits tobits maxv hto acc' bits' out
    convertBitsStep frombits tobits hto acc' bits'' out' rest

theorem convertBitsLoop_eq_finalize (frombits tobits : Nat) (hto : 0 < tobits) (pad : Bool)
    (acc bits : Nat) (out xs : List Nat) :
    let maxv := (1 <<< tobits) - 1
    let maxAcc := (1 <<< (frombits + tobits - 1)) - 1
    let (accF, bitsF, outF) := convertBitsStep frombits tobits hto acc bits out xs
    convertBitsLoop frombits tobits maxv maxAcc hto pad acc bits out xs =
      if pad then
        if bitsF > 0 then some (outF ++ [(accF <<< (tobits - bitsF)) &&& maxv]) else some outF
      else if bitsF ≥ frombits || ((accF <<< (tobits - bitsF)) &&& maxv) != 0 then
        none
      else
        some outF := by
  induction xs generalizing acc bits out with
  | nil =>
    simp [convertBitsLoop, convertBitsStep]
  | cons v rest ih =>
    simp only [convertBitsLoop, convertBitsStep]
    exact ih _ _ _

theorem convertBitsStep_inv (frombits tobits : Nat) (hfb : 0 < frombits) (hto : 0 < tobits)
    (acc bits : Nat) (out xs : List Nat)
    (hbits : bits < tobits) (hxs : ∀ x ∈ xs, x < 2 ^ frombits) :
    let (accF, bitsF, outF) := convertBitsStep frombits tobits hto acc bits out xs
    bitsF < tobits ∧
      encodeBits tobits outF ++ lowBits bitsF accF =
        encodeBits tobits out ++ lowBits bits acc ++ encodeBits frombits xs := by
  induction xs generalizing acc bits out with
  | nil =>
    simp [convertBitsStep, encodeBits, hbits]
  | cons v rest ih =>
    simp only [convertBitsStep, encodeBits]
    have hv : v < 2 ^ frombits := hxs v (by simp)
    let maxv := (1 <<< tobits) - 1
    let maxAcc := (1 <<< (frombits + tobits - 1)) - 1
    let acc' := ((acc <<< frombits) ||| v) &&& maxAcc
    have hd_lt := drainBits_bits_lt tobits maxv hto acc' (bits + frombits) out
    have hd_inv := drainBits_inv tobits hto acc' (bits + frombits) out
    dsimp only at hd_inv
    have hstep := ih acc' (drainBits tobits maxv hto acc' (bits + frombits) out).1
      (drainBits tobits maxv hto acc' (bits + frombits) out).2
      hd_lt (fun x hx => hxs x (by simp [hx]))
    rcases hstep with ⟨hbf, heq⟩
    refine ⟨hbf, ?_⟩
    rw [heq, hd_inv]
    have hacc' : lowBits (bits + frombits) acc' = lowBits bits acc ++ lowBits frombits v := by
      have hmask : lowBits (bits + frombits) acc' = lowBits (bits + frombits) ((acc <<< frombits) ||| v) := by
        show lowBits (bits + frombits) (((acc <<< frombits) ||| v) &&& ((1 <<< (frombits + tobits - 1)) - 1)) = _
        rw [shiftLeft_one, and_pow_sub_one]
        have hle : bits + frombits ≤ frombits + tobits - 1 := by omega
        rw [← lowBits_mod (bits + frombits)]
        have hpow : 2 ^ (frombits + tobits - 1) = 2 ^ (bits + frombits) * 2 ^ (frombits + tobits - 1 - (bits + frombits)) := by
          rw [← Nat.pow_add]
          congr 1
          omega
        rw [hpow, Nat.mod_mul_right_mod, lowBits_mod]
      rw [hmask, shiftLeft_or_eq_add acc frombits v hv, lowBits_shift_add bits frombits acc v hv]
    rw [hacc']
    simp [List.append_assoc]

private theorem replicate_append (a : Bool) (m n : Nat) :
    List.replicate m a ++ List.replicate n a = List.replicate (m + n) a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem lowBits_pad_tail (tobits bits acc : Nat) (_hpos : 0 < bits) (hlt : bits < tobits) :
    lowBits tobits ((acc <<< (tobits - bits)) &&& ((1 <<< tobits) - 1)) =
      lowBits bits acc ++ List.replicate (tobits - bits) false := by
  rw [shiftLeft_one, and_pow_sub_one, lowBits_mod, Nat.shiftLeft_eq]
  have hsum : bits + (tobits - bits) = tobits := by omega
  have hz : 0 < 2 ^ (tobits - bits) := Nat.two_pow_pos _
  have h := lowBits_shift_add bits (tobits - bits) acc 0 hz
  rw [hsum, Nat.add_zero, lowBits_zero] at h
  exact h

theorem convertBits_pad_bits (frombits tobits : Nat) (hfb : 0 < frombits) (hto : 0 < tobits)
    (xs ys : List Nat) (hxs : ∀ x ∈ xs, x < 2 ^ frombits)
    (h : convertBits frombits tobits true xs = some ys) :
    ∃ r, r < tobits ∧ encodeBits tobits ys = encodeBits frombits xs ++ List.replicate r false := by
  unfold convertBits at h
  rw [dite_eq_left ⟨hfb, hto⟩] at h
  have hfin := convertBitsLoop_eq_finalize frombits tobits hto true 0 0 [] xs
  have hinv := convertBitsStep_inv frombits tobits hfb hto 0 0 [] xs hto hxs
  rcases hstep : convertBitsStep frombits tobits hto 0 0 [] xs with ⟨accF, bitsF, outF⟩
  rw [hstep] at hfin hinv
  dsimp only at hfin hinv
  rw [hfin] at h
  simp only [ite_true] at h
  rcases hinv with ⟨hbf, heq⟩
  simp only [encodeBits, lowBits, List.nil_append] at heq
  split at h
  · rename_i hpos
    cases h
    refine ⟨tobits - bitsF, by omega, ?_⟩
    rw [encodeBits_append]
    simp only [encodeBits, List.append_nil]
    rw [lowBits_pad_tail tobits bitsF accF hpos hbf, ← List.append_assoc, heq]
  · rename_i hzero
    cases h
    have hb0 : bitsF = 0 := by omega
    rw [hb0] at heq
    simp only [lowBits, List.append_nil] at heq
    exact ⟨0, hto, by simpa using heq⟩

theorem convertBits_roundtrip (fb tb : Nat) (htb : 0 < tb) (hle : tb ≤ fb)
    (xs : List Nat) (hxs : ∀ x ∈ xs, x < 2 ^ fb) :
    ∃ ys, convertBits fb tb true xs = some ys ∧ convertBits tb fb false ys = some xs := by
  have hfb : 0 < fb := Nat.lt_of_lt_of_le htb hle
  obtain ⟨ys, hys⟩ := convertBits_pad_some fb tb hfb htb xs
  refine ⟨ys, hys, ?_⟩
  have hys_range := convertBits_range fb tb true xs ys hys
  obtain ⟨r, hr, hbits_ys⟩ := convertBits_pad_bits fb tb hfb htb xs ys hxs hys
  unfold convertBits
  rw [dite_eq_left ⟨htb, hfb⟩]
  have hfin := convertBitsLoop_eq_finalize tb fb hfb false 0 0 [] ys
  have hinv := convertBitsStep_inv tb fb htb hfb 0 0 [] ys hfb hys_range
  rcases hstep : convertBitsStep tb fb hfb 0 0 [] ys with ⟨accF, bitsF, outF⟩
  rw [hstep] at hfin hinv
  dsimp only at hfin hinv
  rw [hfin]
  simp only [Bool.false_eq_true, ite_false]
  rcases hinv with ⟨hbf, heq⟩
  simp only [encodeBits, lowBits, List.nil_append] at heq
  rw [hbits_ys] at heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, encodeBits_length, lowBits_length, List.length_replicate] at hlen
  have hbr : bitsF = r := by
    have hr_lt : r < fb := Nat.lt_of_lt_of_le hr hle
    have h1 := congrArg (· % fb) hlen
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hbf, Nat.mod_eq_of_lt hr_lt] at h1
    exact h1
  have hlen_out : outF.length = xs.length := by
    rw [hbr] at hlen
    have : outF.length * fb = xs.length * fb := by omega
    exact Nat.eq_of_mul_eq_mul_right hfb this
  have hsplit := List.append_inj heq (by simp [encodeBits_length, hlen_out])
  have hout_range : ∀ y ∈ outF, y < 2 ^ fb := by
    have hstep_r : ∀ (acc bits : Nat) (out zs : List Nat),
        (∀ y ∈ out, y < 2 ^ fb) →
        ∀ y ∈ (convertBitsStep tb fb hfb acc bits out zs).2.2, y < 2 ^ fb := by
      intro acc bits out zs
      induction zs generalizing acc bits out with
      | nil => intro ho; exact ho
      | cons z zs ih =>
        intro ho
        simp only [convertBitsStep]
        exact ih _ _ _ (drainBits_range fb hfb _ _ out ho)
    have hr' := hstep_r 0 0 [] ys (by simp)
    rw [hstep] at hr'
    exact hr'
  have hout_eq : outF = xs := encodeBits_inj fb hfb outF xs hout_range hxs hsplit.1
  have hlow_zero : lowBits bitsF accF = List.replicate bitsF false := by
    have hsp := hsplit.2
    rw [← hbr] at hsp
    exact hsp
  have hnot_ge : ¬ (bitsF ≥ tb) := by omega
  have hpad_zero : ((accF <<< (fb - bitsF)) &&& ((1 <<< fb) - 1)) = 0 := by
    by_cases hpos : bitsF = 0
    · rw [hpos, Nat.sub_zero, shiftLeft_one, and_pow_sub_one, Nat.shiftLeft_eq, Nat.mul_mod_left]
    · have hp : 0 < bitsF := by omega
      have hlb := lowBits_pad_tail fb bitsF accF hp hbf
      rw [hlow_zero] at hlb
      have hrep_app : List.replicate bitsF false ++ List.replicate (fb - bitsF) false = List.replicate fb false := by
        rw [replicate_append]
        congr 1
        omega
      rw [hrep_app] at hlb
      have hlt_pow : ((accF <<< (fb - bitsF)) &&& ((1 <<< fb) - 1)) < 2 ^ fb := by
        rw [shiftLeft_one, and_pow_sub_one]
        exact Nat.mod_lt _ (Nat.two_pow_pos fb)
      exact (lowBits_eq_replicate_false_iff fb _ hlt_pow).mp hlb
  simp [hnot_ge, hpad_zero, hout_eq]

theorem convertBits_8_5_roundtrip (bs : List UInt8) :
    ∃ ys, convertBits 8 5 true (bs.map UInt8.toNat) = some ys ∧
      convertBits 5 8 false ys = some (bs.map UInt8.toNat) :=
  convertBits_roundtrip 8 5 (by decide) (by decide) (bs.map UInt8.toNat) (by
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩
    exact b.toNat_lt)

theorem convertBits_8_6_roundtrip (bs : List UInt8) :
    ∃ ys, convertBits 8 6 true (bs.map UInt8.toNat) = some ys ∧
      convertBits 6 8 false ys = some (bs.map UInt8.toNat) :=
  convertBits_roundtrip 8 6 (by decide) (by decide) (bs.map UInt8.toNat) (by
    intro x hx
    simp only [List.mem_map] at hx
    rcases hx with ⟨b, _, rfl⟩
    exact b.toNat_lt)

theorem convertBitsStep_bits_mod (frombits tobits : Nat) (hto : 0 < tobits)
    (acc bits : Nat) (out xs : List Nat) (hbits : bits < tobits) :
    (convertBitsStep frombits tobits hto acc bits out xs).2.1 = (bits + xs.length * frombits) % tobits := by
  induction xs generalizing acc bits out with
  | nil =>
    simp only [convertBitsStep, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact (Nat.mod_eq_of_lt hbits).symm
  | cons x xs ih =>
    simp only [convertBitsStep, List.length_cons]
    let acc' := ((acc <<< frombits) ||| x) &&& ((1 <<< (frombits + tobits - 1)) - 1)
    have hlt := drainBits_bits_lt tobits ((1 <<< tobits) - 1) hto acc' (bits + frombits) out
    rw [ih _ _ _ hlt, drainBits_bits_mod]
    have h1 : ((bits + frombits) % tobits + xs.length * frombits) % tobits =
        ((bits + frombits) + xs.length * frombits) % tobits := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [h1]
    congr 1
    rw [Nat.succ_mul]
    omega

theorem convertBits_nopad_rejects_excess_bits (frombits tobits : Nat) (hfb : 0 < frombits) (hto : 0 < tobits)
    (xs : List Nat) (h : xs.length * frombits % tobits ≥ frombits) :
    convertBits frombits tobits false xs = none := by
  unfold convertBits
  rw [dite_eq_left ⟨hfb, hto⟩]
  have hfin := convertBitsLoop_eq_finalize frombits tobits hto false 0 0 [] xs
  have hbm := convertBitsStep_bits_mod frombits tobits hto 0 0 [] xs hto
  rcases hstep : convertBitsStep frombits tobits hto 0 0 [] xs with ⟨accF, bitsF, outF⟩
  rw [hstep] at hfin hbm
  dsimp only at hfin hbm
  rw [hfin]
  simp only [Bool.false_eq_true, ite_false]
  rw [Nat.zero_add] at hbm
  have hge : bitsF ≥ frombits := by omega
  simp [hge]

theorem convertBits_nopad_rejects_nonzero_pad (frombits tobits : Nat) (hfb : 0 < frombits) (hto : 0 < tobits)
    (xs : List Nat) (hxs : ∀ x ∈ xs, x < 2 ^ frombits)
    (h : ∃ ys r, r < tobits ∧ encodeBits frombits xs = encodeBits tobits ys ++ lowBits r 1 ∧ r > 0) :
    convertBits frombits tobits false xs = none := by
  rcases h with ⟨ys, r, hr_lt, hbits_eq, hr_pos⟩
  unfold convertBits
  rw [dite_eq_left ⟨hfb, hto⟩]
  have hfin := convertBitsLoop_eq_finalize frombits tobits hto false 0 0 [] xs
  have hinv := convertBitsStep_inv frombits tobits hfb hto 0 0 [] xs hto hxs
  rcases hstep : convertBitsStep frombits tobits hto 0 0 [] xs with ⟨accF, bitsF, outF⟩
  rw [hstep] at hfin hinv
  dsimp only at hfin hinv
  rw [hfin]
  simp only [Bool.false_eq_true, ite_false]
  rcases hinv with ⟨hbf, heq⟩
  simp only [encodeBits, lowBits, List.nil_append] at heq
  rw [hbits_eq] at heq
  have hlen := congrArg List.length heq
  simp only [List.length_append, encodeBits_length, lowBits_length] at hlen
  have hbr : bitsF = r := by
    have h1 := congrArg (· % tobits) hlen
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hbf, Nat.mod_eq_of_lt hr_lt] at h1
    exact h1
  have hlen_out : outF.length = ys.length := by
    rw [hbr] at hlen
    have : outF.length * tobits = ys.length * tobits := by omega
    exact Nat.eq_of_mul_eq_mul_right hto this
  have hsplit := List.append_inj heq (by simp [encodeBits_length, hlen_out])
  have hne : ((accF <<< (tobits - bitsF)) &&& ((1 <<< tobits) - 1)) ≠ 0 := by
    intro hz
    have hlb := lowBits_pad_tail tobits bitsF accF (by omega) hbf
    rw [hz, lowBits_zero] at hlb
    have hrep : List.replicate tobits false = List.replicate bitsF false ++ List.replicate (tobits - bitsF) false := by
      rw [replicate_append]
      congr 1
      omega
    rw [hrep] at hlb
    have hlow := (List.append_inj hlb.symm (by simp [lowBits_length])).1
    have h1eq : lowBits r 1 = List.replicate r false := by
      have hs := hsplit.2.symm.trans hlow
      rw [hbr] at hs
      exact hs
    have h1lt : 1 < 2 ^ r := by
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_pos
      omega
    have h10 := (lowBits_eq_replicate_false_iff r 1 h1lt).mp h1eq
    omega
  simp [hne]

theorem convertBitsWith_map_some (fb tb : Nat) (pad : Bool) (infn : α → Option Nat)
    (f : Nat → α) (xs : List Nat) (h : ∀ x ∈ xs, infn (f x) = some x) :
    convertBitsWith fb tb pad infn (xs.map f) = convertBits fb tb pad xs := by
  unfold convertBitsWith
  have hmapM : (xs.map f).mapM infn = some xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.mapM_cons]
      rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]
      rfl
  rw [hmapM]

end StrEncodings
