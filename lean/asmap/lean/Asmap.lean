namespace Asmap

inductive Instruction where
  | ret
  | jump
  | matchOp
  | defaultOp
  deriving DecidableEq, Repr, BEq

def typeBitSizes : List Nat := [0, 0, 1]
def asnBitSizes : List Nat := [15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def matchBitSizes : List Nat := [1, 2, 3, 4, 5, 6, 7, 8]
def jumpBitSizes : List Nat :=
  [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

def getBitLE (data : ByteArray) (bitpos : Nat) : Bool :=
  let byte := if h : bitpos / 8 < data.size then data[bitpos / 8] else 0
  ((byte.toNat >>> (bitpos % 8)) &&& 1) == 1

def getBitBE (ip : ByteArray) (bitpos : Nat) : Bool :=
  let byte := if h : bitpos / 8 < ip.size then ip[bitpos / 8] else 0
  ((byte.toNat >>> (7 - (bitpos % 8))) &&& 1) == 1

def decodeMantissa (data : ByteArray) (bitpos : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, acc => some (acc, bitpos)
  | k + 1, acc =>
    if bitpos < data.size * 8 then
      let bit := if getBitLE data bitpos then 1 else 0
      decodeMantissa data (bitpos + 1) k (acc + (bit <<< k))
    else
      none

def decodeBitsAux (data : ByteArray) (bitpos : Nat) (val : Nat) : List Nat → Option (Nat × Nat)
  | [] => none
  | [s] => decodeMantissa data bitpos s val
  | s :: rest =>
    if bitpos < data.size * 8 then
      if getBitLE data bitpos then
        decodeBitsAux data (bitpos + 1) (val + (1 <<< s)) rest
      else
        decodeMantissa data (bitpos + 1) s val
    else
      none

def decodeBits (data : ByteArray) (bitpos : Nat) (minval : Nat) (bitSizes : List Nat) : Option (Nat × Nat) :=
  decodeBitsAux data bitpos minval bitSizes

def natToInstruction : Nat → Option Instruction
  | 0 => some .ret
  | 1 => some .jump
  | 2 => some .matchOp
  | 3 => some .defaultOp
  | _ => none

def decodeType (data : ByteArray) (bitpos : Nat) : Option (Instruction × Nat) :=
  match decodeBits data bitpos 0 typeBitSizes with
  | some (v, pos') =>
    match natToInstruction v with
    | some ins => some (ins, pos')
    | none => none
  | none => none

def decodeASN (data : ByteArray) (bitpos : Nat) : Option (Nat × Nat) :=
  decodeBits data bitpos 1 asnBitSizes

def decodeMatch (data : ByteArray) (bitpos : Nat) : Option (Nat × Nat) :=
  decodeBits data bitpos 2 matchBitSizes

def decodeJump (data : ByteArray) (bitpos : Nat) : Option (Nat × Nat) :=
  decodeBits data bitpos 17 jumpBitSizes

def bitWidth : Nat → Nat
  | 0 => 0
  | n + 1 => 1 + bitWidth ((n + 1) / 2)

def sumPow2 : List Nat → Nat
  | [] => 0
  | s :: rest => 2 ^ s + sumPow2 rest

theorem decodeMantissa_pos (data : ByteArray) (pos : Nat) :
    ∀ k acc v pos', decodeMantissa data pos k acc = some (v, pos') →
      pos' = pos + k ∧ pos' ≤ data.size * 8 ∨ (k = 0 ∧ pos' = pos) := by
  intro k
  induction k generalizing pos with
  | zero =>
    intro acc v pos' h
    simp [decodeMantissa] at h
    exact Or.inr ⟨rfl, h.2.symm⟩
  | succ k ih =>
    intro acc v pos' h
    simp [decodeMantissa] at h
    rcases h with ⟨hlt, hrec⟩
    rcases ih (pos + 1) _ v pos' hrec with ⟨hp, hle⟩ | ⟨hk0, hp⟩
    · left; exact ⟨by omega, hle⟩
    · left; subst hk0; exact ⟨by omega, by omega⟩

theorem decodeMantissa_pos_eq (data : ByteArray) (pos k acc v pos')
    (h : decodeMantissa data pos k acc = some (v, pos')) :
    pos' = pos + k := by
  rcases decodeMantissa_pos data pos k acc v pos' h with ⟨hp, _⟩ | ⟨hk0, hp⟩
  · exact hp
  · subst hk0; omega

theorem decodeMantissa_pos_ge (data : ByteArray) (pos k acc v pos')
    (h : decodeMantissa data pos k acc = some (v, pos')) :
    pos ≤ pos' := by
  have := decodeMantissa_pos_eq data pos k acc v pos' h
  omega

theorem decodeMantissa_bounds (data : ByteArray) (pos : Nat) :
    ∀ k acc v pos', decodeMantissa data pos k acc = some (v, pos') →
      acc ≤ v ∧ v < acc + 2 ^ k := by
  intro k
  induction k generalizing pos with
  | zero =>
    intro acc v pos' h
    simp [decodeMantissa] at h
    omega
  | succ k ih =>
    intro acc v pos' h
    simp [decodeMantissa] at h
    rcases h with ⟨_, hrec⟩
    have hb := ih (pos + 1) _ v pos' hrec
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]; omega
    split at hb
    · have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      omega
    · have hsh : 0 <<< k = 0 := by simp [Nat.shiftLeft_eq]
      omega

theorem decodeBitsAux_pos_ge (data : ByteArray) :
    ∀ ss pos val v pos', decodeBitsAux data pos val ss = some (v, pos') →
      pos ≤ pos' := by
  intro ss
  induction ss with
  | nil =>
    intro pos val v pos' h
    simp [decodeBitsAux] at h
  | cons s rest ih =>
    intro pos val v pos' h
    cases rest with
    | nil =>
      simp [decodeBitsAux] at h
      exact decodeMantissa_pos_ge data pos s val v pos' h
    | cons s2 rest2 =>
      simp [decodeBitsAux] at h
      rcases h with ⟨_, hbranch⟩
      split at hbranch
      · have := ih (pos + 1) _ v pos' hbranch
        omega
      · have := decodeMantissa_pos_ge data (pos + 1) s val v pos' hbranch
        omega

theorem decodeBitsAux_pos_gt_of_cons_cons (data : ByteArray) (s1 s2 : Nat) (rest : List Nat)
    (pos val v pos') (h : decodeBitsAux data pos val (s1 :: s2 :: rest) = some (v, pos')) :
    pos < pos' := by
  simp [decodeBitsAux] at h
  rcases h with ⟨_, hbranch⟩
  split at hbranch
  · have := decodeBitsAux_pos_ge data (s2 :: rest) (pos + 1) _ v pos' hbranch
    omega
  · have := decodeMantissa_pos_ge data (pos + 1) s1 val v pos' hbranch
    omega

theorem decodeBitsAux_bounds (data : ByteArray) :
    ∀ ss pos val v pos', decodeBitsAux data pos val ss = some (v, pos') →
      val ≤ v ∧ v < val + sumPow2 ss := by
  intro ss
  induction ss with
  | nil =>
    intro pos val v pos' h
    simp [decodeBitsAux] at h
  | cons s rest ih =>
    intro pos val v pos' h
    cases rest with
    | nil =>
      simp [decodeBitsAux] at h
      have hb := decodeMantissa_bounds data pos s val v pos' h
      simp [sumPow2]
      omega
    | cons s2 rest2 =>
      simp [decodeBitsAux] at h
      rcases h with ⟨_, hbranch⟩
      split at hbranch
      · have hb := ih (pos + 1) _ v pos' hbranch
        have hsh : 1 <<< s = 2 ^ s := by simp [Nat.shiftLeft_eq]
        rw [hsh] at hb
        have hpow : 0 < 2 ^ s := Nat.pow_pos (by omega)
        change val ≤ v ∧ v < val + (2 ^ s + sumPow2 (s2 :: rest2))
        omega
      · have hb := decodeMantissa_bounds data (pos + 1) s val v pos' hbranch
        change val ≤ v ∧ v < val + (2 ^ s + sumPow2 (s2 :: rest2))
        omega

theorem decodeType_pos_gt (data : ByteArray) (pos : Nat) (ins : Instruction) (pos' : Nat)
    (h : decodeType data pos = some (ins, pos')) :
    pos < pos' := by
  unfold decodeType decodeBits typeBitSizes at h
  cases hd : decodeBitsAux data pos 0 [0, 0, 1] with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨v, p'⟩
    simp [hd] at h
    cases hni : natToInstruction v with
    | none => simp [hni] at h
    | some i =>
      simp [hni] at h
      rcases h with ⟨_, rfl⟩
      exact decodeBitsAux_pos_gt_of_cons_cons data 0 0 [1] pos 0 v p' hd

theorem decodeType_valid_nat (data : ByteArray) (pos v pos' : Nat)
    (h : decodeBits data pos 0 typeBitSizes = some (v, pos')) :
    v < 4 := by
  have hb := decodeBitsAux_bounds data typeBitSizes pos 0 v pos' h
  have hs : sumPow2 typeBitSizes = 4 := by decide
  omega

theorem decodeASN_bounds (data : ByteArray) (pos v pos' : Nat)
    (h : decodeASN data pos = some (v, pos')) :
    1 ≤ v ∧ v < 33521665 ∧ pos < pos' := by
  have hb := decodeBitsAux_bounds data asnBitSizes pos 1 v pos' h
  have hs : sumPow2 asnBitSizes = 33521664 := by decide
  have hp := decodeBitsAux_pos_gt_of_cons_cons data 15 16 [17, 18, 19, 20, 21, 22, 23, 24] pos 1 v pos' h
  omega

theorem decodeMatch_bounds (data : ByteArray) (pos v pos' : Nat)
    (h : decodeMatch data pos = some (v, pos')) :
    2 ≤ v ∧ v < 512 ∧ pos < pos' := by
  have hb := decodeBitsAux_bounds data matchBitSizes pos 2 v pos' h
  have hs : sumPow2 matchBitSizes = 510 := by decide
  have hp := decodeBitsAux_pos_gt_of_cons_cons data 1 2 [3, 4, 5, 6, 7, 8] pos 2 v pos' h
  omega

theorem decodeJump_bounds (data : ByteArray) (pos v pos' : Nat)
    (h : decodeJump data pos = some (v, pos')) :
    17 ≤ v ∧ v < 2147483633 ∧ pos < pos' := by
  have hb := decodeBitsAux_bounds data jumpBitSizes pos 17 v pos' h
  have hs : sumPow2 jumpBitSizes = 2147483616 := by decide
  have hp := decodeBitsAux_pos_gt_of_cons_cons data 5 6
    [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
    pos 17 v pos' h
  omega

theorem bitWidth_ge_two_of_ge_two {n : Nat} (h : 2 ≤ n) : 2 ≤ bitWidth n := by
  match n with
  | 0 => omega
  | 1 => omega
  | k + 2 =>
    have h1 : 1 ≤ (k + 2) / 2 := by omega
    unfold bitWidth
    cases hdiv : (k + 2) / 2 with
    | zero => omega
    | succ m =>
      unfold bitWidth
      omega

theorem bitWidth_le_nine_of_lt_512 {n : Nat} (h : n < 512) : bitWidth n ≤ 9 := by
  have step : ∀ m k, m < 2 ^ k → bitWidth m ≤ k := by
    intro m k
    induction k generalizing m with
    | zero =>
      intro hm
      have : m = 0 := by omega
      subst this
      simp [bitWidth]
    | succ k ih =>
      intro hm
      cases m with
      | zero => simp [bitWidth]
      | succ m' =>
        unfold bitWidth
        have hdiv : (m' + 1) / 2 < 2 ^ k := by
          rw [Nat.pow_succ] at hm
          omega
        have := ih ((m' + 1) / 2) hdiv
        omega
  exact step n 9 (by omega)

theorem matchLen_bounds (data : ByteArray) (pos v pos' : Nat)
    (h : decodeMatch data pos = some (v, pos')) :
    1 ≤ bitWidth v - 1 ∧ bitWidth v - 1 ≤ 8 := by
  have ⟨hge, hlt, _⟩ := decodeMatch_bounds data pos v pos' h
  have h1 := bitWidth_ge_two_of_ge_two hge
  have h2 := bitWidth_le_nine_of_lt_512 hlt
  omega

def matchBits (ip : ByteArray) (ipBit : Nat) (pat : Nat) : Nat → Option Nat
  | 0 => some ipBit
  | k + 1 =>
    let ipb := getBitBE ip ipBit
    let patb := ((pat >>> k) &&& 1) == 1
    if ipb == patb then
      matchBits ip (ipBit + 1) pat k
    else
      none

theorem matchBits_some_eq (ip : ByteArray) (ipBit pat : Nat) :
    ∀ k res, matchBits ip ipBit pat k = some res → res = ipBit + k := by
  intro k
  induction k generalizing ipBit with
  | zero =>
    intro res h
    simp [matchBits] at h
    omega
  | succ k ih =>
    intro res h
    simp [matchBits] at h
    have := ih (ipBit + 1) res h.2
    omega

def checkPadding (asmap : ByteArray) (pos endpos : Nat) : Bool :=
  if pos < endpos then
    if getBitLE asmap pos then false
    else checkPadding asmap (pos + 1) endpos
  else true
termination_by endpos - pos

def interpretLoop (asmap ip : ByteArray) (pos ipBit defaultAsn : Nat) : Option UInt32 :=
  let endpos := asmap.size * 8
  let ipEnd := ip.size * 8
  if pos < endpos then
    match decodeType asmap pos with
    | none => none
    | some (.ret, pos1) =>
      match decodeASN asmap pos1 with
      | none => none
      | some (asn, _) => some (UInt32.ofNat asn)
    | some (.jump, pos1) =>
      match decodeJump asmap pos1 with
      | none => none
      | some (jump, pos2) =>
        if ipBit == ipEnd then none
        else if jump ≥ endpos - pos2 then none
        else if getBitBE ip ipBit then
          if pos < pos2 + jump then
            interpretLoop asmap ip (pos2 + jump) (ipBit + 1) defaultAsn
          else none
        else
          if pos < pos2 then
            interpretLoop asmap ip pos2 (ipBit + 1) defaultAsn
          else none
    | some (.matchOp, pos1) =>
      match decodeMatch asmap pos1 with
      | none => none
      | some (mval, pos2) =>
        let matchlen := bitWidth mval - 1
        if ipEnd - ipBit < matchlen then none
        else
          match matchBits ip ipBit mval matchlen with
          | none => some (UInt32.ofNat defaultAsn)
          | some ipBit' =>
            if pos < pos2 then
              interpretLoop asmap ip pos2 ipBit' defaultAsn
            else none
    | some (.defaultOp, pos1) =>
      match decodeASN asmap pos1 with
      | none => none
      | some (asn, pos2) =>
        if pos < pos2 then
          interpretLoop asmap ip pos2 ipBit asn
        else none
  else
    none
termination_by asmap.size * 8 - pos

def interpret (asmap ip : ByteArray) : Option UInt32 :=
  interpretLoop asmap ip 0 0 0

def nextHadIncomp (prev : Instruction) (hadIncomp : Bool) : Bool :=
  if prev != .matchOp then false else hadIncomp

def hasJumpCollision (pos : Nat) : List (Nat × Nat) → Bool
  | (topTarget, _) :: _ => decide (pos ≥ topTarget)
  | [] => false

def sanityLoop (asmap : ByteArray) (pos bits : Nat) (jumps : List (Nat × Nat))
    (prev : Instruction) (hadIncomp : Bool) : Bool :=
  let endpos := asmap.size * 8
  if pos < endpos then
    if hasJumpCollision pos jumps then false
    else
      match decodeType asmap pos with
      | none => false
      | some (.ret, pos1) =>
        if prev == .defaultOp then false
        else
          match decodeASN asmap pos1 with
          | none => false
          | some (_, pos2) =>
            match jumps with
            | [] =>
              if endpos - pos2 > 7 then false
              else checkPadding asmap pos2 endpos
            | (t, tb) :: rest =>
              if pos2 ≠ t then false
              else if pos < pos2 then
                sanityLoop asmap pos2 tb rest .jump hadIncomp
              else false
      | some (.jump, pos1) =>
        match decodeJump asmap pos1 with
        | none => false
        | some (jump, pos2) =>
          if jump > endpos - pos2 then false
          else if bits == 0 then false
          else
            let bits' := bits - 1
            let jumpOffset := pos2 + jump
            if hasJumpCollision jumpOffset jumps then false
            else if pos < pos2 then
              sanityLoop asmap pos2 bits' ((jumpOffset, bits') :: jumps) .jump hadIncomp
            else false
      | some (.matchOp, pos1) =>
        match decodeMatch asmap pos1 with
        | none => false
        | some (mval, pos2) =>
          let matchlen := bitWidth mval - 1
          let hadIncomp' := nextHadIncomp prev hadIncomp
          if matchlen < 8 && hadIncomp' then false
          else if bits < matchlen then false
          else if pos < pos2 then
            sanityLoop asmap pos2 (bits - matchlen) jumps .matchOp (matchlen < 8)
          else false
      | some (.defaultOp, pos1) =>
        if prev == .defaultOp then false
        else
          match decodeASN asmap pos1 with
          | none => false
          | some (_, pos2) =>
            if pos < pos2 then
              sanityLoop asmap pos2 bits jumps .defaultOp hadIncomp
            else false
  else
    false
termination_by asmap.size * 8 - pos

def sanityCheckAsmap (asmap : ByteArray) (bits : Nat) : Bool :=
  sanityLoop asmap 0 bits [] .jump false

def checkStandardAsmap (asmap : ByteArray) : Bool :=
  sanityCheckAsmap asmap 128

theorem sanityLoop_pos_lt (asmap : ByteArray) (pos bits : Nat) (jumps : List (Nat × Nat))
    (prev : Instruction) (hadIncomp : Bool)
    (h : sanityLoop asmap pos bits jumps prev hadIncomp = true) :
    pos < asmap.size * 8 := by
  cases Nat.lt_or_ge pos (asmap.size * 8) with
  | inl hlt => exact hlt
  | inr hge =>
    rw [sanityLoop.eq_def] at h
    have hnot : ¬ pos < asmap.size * 8 := by omega
    simp [hnot] at h

theorem sanityLoop_pops_stack (asmap : ByteArray) :
    ∀ n pos bits jumps prev hadIncomp,
      asmap.size * 8 - pos = n →
      sanityLoop asmap pos bits jumps prev hadIncomp = true →
      ∀ target tbits, (target, tbits) ∈ jumps →
        ∃ jumps' prev' hadIncomp',
          sanityLoop asmap target tbits jumps' prev' hadIncomp' = true := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih pos bits jumps prev hadIncomp hn hs target tbits hmem
  have hlt : pos < asmap.size * 8 := sanityLoop_pos_lt asmap pos bits jumps prev hadIncomp hs
  rw [sanityLoop.eq_def] at hs
  simp only [hlt, ite_true] at hs
  split at hs
  · contradiction
  · cases hdt : decodeType asmap pos with
    | none => simp [hdt] at hs
    | some dp =>
      rcases dp with ⟨ins, pos1⟩
      rw [hdt] at hs
      have h1 := decodeType_pos_gt asmap pos ins pos1 hdt
      cases ins with
      | ret =>
        dsimp only at hs
        split at hs
        · contradiction
        · cases hda : decodeASN asmap pos1 with
          | none => simp [hda] at hs
          | some ap =>
            rcases ap with ⟨asn, pos2⟩
            rw [hda] at hs
            dsimp only at hs
            have h2 := (decodeASN_bounds asmap pos1 asn pos2 hda).2.2
            cases jumps with
            | nil => simp at hmem
            | cons top rest =>
              rcases top with ⟨topTarget, topBits⟩
              dsimp only at hs
              have hstep : pos < pos2 := by omega
              split at hs
              · contradiction
              · rename_i hne
                have heq : pos2 = topTarget := Classical.byContradiction (fun h => hne h)
                subst heq
                rcases List.mem_cons.mp hmem with hhead | htail
                · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
                  exact ⟨rest, .jump, hadIncomp, hs⟩
                · exact ih (asmap.size * 8 - pos2) (by omega) pos2 topBits rest .jump hadIncomp rfl hs target tbits htail
      | jump =>
        dsimp only at hs
        cases hdj : decodeJump asmap pos1 with
        | none => simp [hdj] at hs
        | some jp =>
          rcases jp with ⟨jump, pos2⟩
          rw [hdj] at hs
          dsimp only at hs
          have h2 := (decodeJump_bounds asmap pos1 jump pos2 hdj).2.2
          have hstep : pos < pos2 := by omega
          split at hs
          · contradiction
          · split at hs
            · contradiction
            · split at hs
              · contradiction
              · exact ih (asmap.size * 8 - pos2) (by omega) pos2 (bits - 1)
                  ((pos2 + jump, bits - 1) :: jumps) .jump hadIncomp rfl hs
                  target tbits (List.mem_cons_of_mem _ hmem)
      | matchOp =>
        dsimp only at hs
        cases hdm : decodeMatch asmap pos1 with
        | none => simp [hdm] at hs
        | some mp =>
          rcases mp with ⟨mval, pos2⟩
          rw [hdm] at hs
          dsimp only at hs
          have h2 := (decodeMatch_bounds asmap pos1 mval pos2 hdm).2.2
          have hstep : pos < pos2 := by omega
          split at hs
          · contradiction
          · split at hs
            · contradiction
            · exact ih (asmap.size * 8 - pos2) (by omega) pos2 (bits - (bitWidth mval - 1))
                jumps .matchOp (bitWidth mval - 1 < 8) rfl hs
                target tbits hmem
      | defaultOp =>
        dsimp only at hs
        split at hs
        · contradiction
        · cases hda : decodeASN asmap pos1 with
          | none => simp [hda] at hs
          | some ap =>
            rcases ap with ⟨asn, pos2⟩
            rw [hda] at hs
            dsimp only at hs
            have h2 := (decodeASN_bounds asmap pos1 asn pos2 hda).2.2
            have hstep : pos < pos2 := by omega
            simp only [hstep, ite_true] at hs
            exact ih (asmap.size * 8 - pos2) (by omega) pos2 bits
              jumps .defaultOp hadIncomp rfl hs
              target tbits hmem

theorem sanityLoop_implies_interpretLoop_some (asmap ip : ByteArray) :
    ∀ n pos bits jumps prev hadIncomp ipBit defaultAsn,
      asmap.size * 8 - pos = n →
      sanityLoop asmap pos bits jumps prev hadIncomp = true →
      ipBit + bits ≤ ip.size * 8 →
      ∃ asn, interpretLoop asmap ip pos ipBit defaultAsn = some asn := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih pos bits jumps prev hadIncomp ipBit defaultAsn hn hs hip
  have hlt : pos < asmap.size * 8 := sanityLoop_pos_lt asmap pos bits jumps prev hadIncomp hs
  rw [sanityLoop.eq_def] at hs
  simp only [hlt, ite_true] at hs
  rw [interpretLoop.eq_def]
  simp only [hlt, ite_true]
  split at hs
  · contradiction
  · cases hdt : decodeType asmap pos with
    | none => simp [hdt] at hs
    | some dp =>
      rcases dp with ⟨ins, pos1⟩
      rw [hdt] at hs
      have h1 := decodeType_pos_gt asmap pos ins pos1 hdt
      cases ins with
      | ret =>
        dsimp only at hs ⊢
        split at hs
        · contradiction
        · cases hda : decodeASN asmap pos1 with
          | none => simp [hda] at hs
          | some ap => exact ⟨UInt32.ofNat ap.1, rfl⟩
      | jump =>
        dsimp only at hs ⊢
        cases hdj : decodeJump asmap pos1 with
        | none => simp [hdj] at hs
        | some jp =>
          rcases jp with ⟨jump, pos2⟩
          rw [hdj] at hs
          dsimp only at hs ⊢
          have h2 := (decodeJump_bounds asmap pos1 jump pos2 hdj).2.2
          have hstep2 : pos < pos2 := by omega
          split at hs
          · contradiction
          · split at hs
            · contradiction
            · rename_i _ hbits0
              split at hs
              · contradiction
              · have hbp : bits > 0 := by
                  cases bits with
                  | zero => simp at hbits0
                  | succ _ => omega
                have hpop := sanityLoop_pops_stack asmap (asmap.size * 8 - pos2) pos2 (bits - 1)
                  ((pos2 + jump, bits - 1) :: jumps) .jump hadIncomp rfl hs
                  (pos2 + jump) (bits - 1) (by simp)
                rcases hpop with ⟨j2, p2, h2s, hs2⟩
                have htargetLt := sanityLoop_pos_lt asmap (pos2 + jump) (bits - 1) j2 p2 h2s hs2
                have hipNe : (ipBit == ip.size * 8) = false := by simp; omega
                have hjNotGe : ¬ (jump ≥ asmap.size * 8 - pos2) := by omega
                simp only [hipNe, Bool.false_eq_true, ite_false, hjNotGe]
                split
                · have hstepJ : pos < pos2 + jump := by omega
                  simp only [hstepJ, ite_true]
                  exact ih (asmap.size * 8 - (pos2 + jump)) (by omega) (pos2 + jump) (bits - 1) j2 p2 h2s (ipBit + 1) defaultAsn rfl hs2 (by omega)
                · exact ih (asmap.size * 8 - pos2) (by omega) pos2 (bits - 1) ((pos2 + jump, bits - 1) :: jumps) .jump hadIncomp (ipBit + 1) defaultAsn rfl hs (by omega)
      | matchOp =>
        dsimp only at hs ⊢
        cases hdm : decodeMatch asmap pos1 with
        | none => simp [hdm] at hs
        | some mp =>
          rcases mp with ⟨mval, pos2⟩
          rw [hdm] at hs
          dsimp only at hs ⊢
          have h2 := (decodeMatch_bounds asmap pos1 mval pos2 hdm).2.2
          have hstep2 : pos < pos2 := by omega
          split at hs
          · contradiction
          · split at hs
            · contradiction
            · rename_i _ hge
              have hnotlt : ¬ (ip.size * 8 - ipBit < bitWidth mval - 1) := by omega
              simp only [hnotlt, ite_false]
              cases hmb : matchBits ip ipBit mval (bitWidth mval - 1) with
              | none => exact ⟨UInt32.ofNat defaultAsn, rfl⟩
              | some ipBit' =>
                simp only [hstep2, ite_true]
                have hbitEq := matchBits_some_eq ip ipBit mval (bitWidth mval - 1) ipBit' hmb
                exact ih (asmap.size * 8 - pos2) (by omega) pos2 (bits - (bitWidth mval - 1)) jumps .matchOp (bitWidth mval - 1 < 8) ipBit' defaultAsn rfl hs (by omega)
      | defaultOp =>
        dsimp only at hs ⊢
        split at hs
        · contradiction
        · cases hda : decodeASN asmap pos1 with
          | none => simp [hda] at hs
          | some ap =>
            rcases ap with ⟨asn, pos2⟩
            rw [hda] at hs
            dsimp only at hs ⊢
            have h2 := (decodeASN_bounds asmap pos1 asn pos2 hda).2.2
            have hstep2 : pos < pos2 := by omega
            simp only [hstep2, ite_true] at hs ⊢
            exact ih (asmap.size * 8 - pos2) (by omega) pos2 bits jumps .defaultOp hadIncomp ipBit asn rfl hs hip

theorem sanityCheck_implies_interpret_some (asmap ip : ByteArray)
    (h : sanityCheckAsmap asmap (ip.size * 8) = true) :
    ∃ asn, interpret asmap ip = some asn := by
  exact sanityLoop_implies_interpretLoop_some asmap ip (asmap.size * 8) 0 (ip.size * 8) [] .jump false 0 0
    (by omega) h (by omega)

theorem checkStandardAsmap_implies_interpret_ipv6_some (asmap ip : ByteArray)
    (hs : checkStandardAsmap asmap = true) (hip : ip.size = 16) :
    ∃ asn, interpret asmap ip = some asn := by
  apply sanityCheck_implies_interpret_some
  rw [hip]
  exact hs

theorem sanityCheck_empty_false (bits : Nat) :
    sanityCheckAsmap ByteArray.empty bits = false := by
  unfold sanityCheckAsmap
  rw [sanityLoop.eq_def]
  simp

theorem interpret_empty_none (ip : ByteArray) :
    interpret ByteArray.empty ip = none := by
  unfold interpret
  rw [interpretLoop.eq_def]
  simp

theorem interpret_ret_step (asmap ip : ByteArray) (pos ipBit defaultAsn pos1 asn pos2 : Nat)
    (hlt : pos < asmap.size * 8)
    (hdt : decodeType asmap pos = some (.ret, pos1))
    (hda : decodeASN asmap pos1 = some (asn, pos2)) :
    interpretLoop asmap ip pos ipBit defaultAsn = some (UInt32.ofNat asn) := by
  rw [interpretLoop.eq_def]
  simp [hlt, hdt, hda]

theorem interpret_default_step (asmap ip : ByteArray) (pos ipBit defaultAsn pos1 asn pos2 : Nat)
    (hlt : pos < asmap.size * 8)
    (hdt : decodeType asmap pos = some (.defaultOp, pos1))
    (hda : decodeASN asmap pos1 = some (asn, pos2)) :
    interpretLoop asmap ip pos ipBit defaultAsn = interpretLoop asmap ip pos2 ipBit asn := by
  rw [interpretLoop.eq_def]
  have h1 := decodeType_pos_gt asmap pos .defaultOp pos1 hdt
  have h2 := (decodeASN_bounds asmap pos1 asn pos2 hda).2.2
  have hstep : pos < pos2 := by omega
  simp [hlt, hdt, hda, hstep]

theorem interpret_jump_step (asmap ip : ByteArray) (pos ipBit defaultAsn pos1 jump pos2 : Nat)
    (hlt : pos < asmap.size * 8)
    (hdt : decodeType asmap pos = some (.jump, pos1))
    (hdj : decodeJump asmap pos1 = some (jump, pos2))
    (hip : ipBit ≠ ip.size * 8)
    (hjb : jump < asmap.size * 8 - pos2) :
    interpretLoop asmap ip pos ipBit defaultAsn =
      interpretLoop asmap ip (if getBitBE ip ipBit then pos2 + jump else pos2) (ipBit + 1) defaultAsn := by
  rw [interpretLoop.eq_def]
  have h1 := decodeType_pos_gt asmap pos .jump pos1 hdt
  have h2 := (decodeJump_bounds asmap pos1 jump pos2 hdj).2.2
  have hne : (ipBit == ip.size * 8) = false := by simp [hip]
  have hge : ¬ (jump ≥ asmap.size * 8 - pos2) := by omega
  have hstep1 : pos < pos2 + jump := by omega
  have hstep2 : pos < pos2 := by omega
  cases getBitBE ip ipBit <;> simp [hlt, hdt, hdj, hne, hge, hstep1, hstep2]

theorem interpret_match_mismatch (asmap ip : ByteArray) (pos ipBit defaultAsn pos1 mval pos2 : Nat)
    (hlt : pos < asmap.size * 8)
    (hdt : decodeType asmap pos = some (.matchOp, pos1))
    (hdm : decodeMatch asmap pos1 = some (mval, pos2))
    (hip : bitWidth mval - 1 ≤ ip.size * 8 - ipBit)
    (hmm : matchBits ip ipBit mval (bitWidth mval - 1) = none) :
    interpretLoop asmap ip pos ipBit defaultAsn = some (UInt32.ofNat defaultAsn) := by
  rw [interpretLoop.eq_def]
  have h1 : ¬ (ip.size * 8 - ipBit < bitWidth mval - 1) := by omega
  simp [hlt, hdt, hdm, h1, hmm]

theorem interpret_match_hit (asmap ip : ByteArray) (pos ipBit defaultAsn pos1 mval pos2 ipBit' : Nat)
    (hlt : pos < asmap.size * 8)
    (hdt : decodeType asmap pos = some (.matchOp, pos1))
    (hdm : decodeMatch asmap pos1 = some (mval, pos2))
    (hip : bitWidth mval - 1 ≤ ip.size * 8 - ipBit)
    (hmh : matchBits ip ipBit mval (bitWidth mval - 1) = some ipBit') :
    interpretLoop asmap ip pos ipBit defaultAsn = interpretLoop asmap ip pos2 ipBit' defaultAsn := by
  rw [interpretLoop.eq_def]
  have h1 := decodeType_pos_gt asmap pos .matchOp pos1 hdt
  have h2 := (decodeMatch_bounds asmap pos1 mval pos2 hdm).2.2
  have hstep : pos < pos2 := by omega
  have hnotlt : ¬ (ip.size * 8 - ipBit < bitWidth mval - 1) := by omega
  simp [hlt, hdt, hdm, hnotlt, hmh, hstep]

end Asmap
