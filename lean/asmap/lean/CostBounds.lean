import Asmap
import NetGroup

open NetGroup

namespace Asmap

def IPV4_BITS : Nat := 32
def IPV6_BITS : Nat := 128
def IPV4_BYTES : Nat := 4
def IPV6_BYTES : Nat := 16
def STANDARD_ASMAP_BITS : Nat := 128
def MAINNET_ASMAP_MAX_BYTES : Nat := 5242880
def MAINNET_ASMAP_MAX_BITS : Nat := 41943040
def STANDARD_40M_ASMAP_BYTES : Nat := 5000000
def STANDARD_40M_ASMAP_BITS : Nat := 40000000
def MAX_PADDING_BITS : Nat := 7
def INTERPRET_STEP_SLOPE : Nat := 1
def SANITY_STEP_SLOPE : Nat := 1
def INTERPRET_WORKING_BYTES : Nat := 40
def INTERPRET_HEAP_BYTES : Nat := 0
def JUMP_STACK_ENTRY_BYTES : Nat := 8
def SANITY_FRAME_BYTES : Nat := 48
def GET_MAPPED_AS_CONST_STEPS : Nat := 2
def GET_MAPPED_AS_IP_BUF_BYTES : Nat := 16
def GET_GROUP_CONST_STEPS : Nat := 4
def MAX_GROUP_OUTPUT_BYTES : Nat := 11
def MAX_NETGROUP_OUTPUT_CAP : Nat := 33

structure InterpretCost where
  steps : Nat
  asmapBitReads : Nat
  ipBitReads : Nat
  workingBytes : Nat
  heapBytes : Nat
  deriving DecidableEq, Repr, BEq

structure SanityCost where
  steps : Nat
  asmapBitReads : Nat
  paddingChecks : Nat
  peakJumpStack : Nat
  workingBytes : Nat
  deriving DecidableEq, Repr, BEq

structure NetGroupCost where
  interpretCalls : Nat
  interpretSteps : Nat
  asmapBitReads : Nat
  ipBitReads : Nat
  overheadSteps : Nat
  totalSteps : Nat
  outputBytes : Nat
  workingBytes : Nat
  deriving DecidableEq, Repr, BEq

def sanityWorkingBytes (peakStack : Nat) : Nat :=
  SANITY_FRAME_BYTES + peakStack * JUMP_STACK_ENTRY_BYTES

def decodeMantissaWithCost (data : ByteArray) (bitpos : Nat) : Nat → Nat → Option (Nat × Nat) × Nat
  | 0, acc => (some (acc, bitpos), 0)
  | k + 1, acc =>
    if bitpos < data.size * 8 then
      let bit := if getBitLE data bitpos then 1 else 0
      let (res, reads) := decodeMantissaWithCost data (bitpos + 1) k (acc + (bit <<< k))
      (res, reads + 1)
    else
      (none, 0)

def decodeBitsAuxWithCost (data : ByteArray) (bitpos : Nat) (val : Nat) : List Nat → Option (Nat × Nat) × Nat
  | [] => (none, 0)
  | [s] => decodeMantissaWithCost data bitpos s val
  | s :: rest =>
    if bitpos < data.size * 8 then
      if getBitLE data bitpos then
        let (res, reads) := decodeBitsAuxWithCost data (bitpos + 1) (val + (1 <<< s)) rest
        (res, reads + 1)
      else
        let (res, reads) := decodeMantissaWithCost data (bitpos + 1) s val
        (res, reads + 1)
    else
      (none, 0)

def decodeTypeWithCost (data : ByteArray) (bitpos : Nat) : Option (Instruction × Nat) × Nat :=
  let (res, reads) := decodeBitsAuxWithCost data bitpos 0 typeBitSizes
  match res with
  | some (v, pos') =>
    match natToInstruction v with
    | some ins => (some (ins, pos'), reads)
    | none => (none, reads)
  | none => (none, reads)

def decodeASNWithCost (data : ByteArray) (bitpos : Nat) : Option (Nat × Nat) × Nat :=
  decodeBitsAuxWithCost data bitpos 1 asnBitSizes

def decodeMatchWithCost (data : ByteArray) (bitpos : Nat) : Option (Nat × Nat) × Nat :=
  decodeBitsAuxWithCost data bitpos 2 matchBitSizes

def decodeJumpWithCost (data : ByteArray) (bitpos : Nat) : Option (Nat × Nat) × Nat :=
  decodeBitsAuxWithCost data bitpos 17 jumpBitSizes

def matchBitsWithCost (ip : ByteArray) (ipBit pat : Nat) : Nat → Option Nat × Nat
  | 0 => (some ipBit, 0)
  | k + 1 =>
    let ipb := getBitBE ip ipBit
    let patb := ((pat >>> k) &&& 1) == 1
    if ipb == patb then
      let (res, reads) := matchBitsWithCost ip (ipBit + 1) pat k
      (res, reads + 1)
    else
      (none, 1)

def checkPaddingWithCost (asmap : ByteArray) (pos endpos : Nat) : Bool × Nat :=
  if pos < endpos then
    if getBitLE asmap pos then (false, 1)
    else
      let (ok, steps) := checkPaddingWithCost asmap (pos + 1) endpos
      (ok, steps + 1)
  else
    (true, 0)
termination_by endpos - pos

def interpretLoopWithCost (asmap ip : ByteArray) (pos ipBit defaultAsn : Nat) :
    Option UInt32 × InterpretCost :=
  let endpos := asmap.size * 8
  let ipEnd := ip.size * 8
  if pos < endpos then
    let (tOpt, r1) := decodeTypeWithCost asmap pos
    match tOpt with
    | none =>
      (none, InterpretCost.mk 1 r1 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
    | some (.ret, pos1) =>
      let (aOpt, r2) := decodeASNWithCost asmap pos1
      match aOpt with
      | none =>
        (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
      | some (asn, _) =>
        (some (UInt32.ofNat asn), InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
    | some (.jump, pos1) =>
      let (jOpt, r2) := decodeJumpWithCost asmap pos1
      match jOpt with
      | none =>
        (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
      | some (jump, pos2) =>
        if ipBit == ipEnd then
          (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
        else if jump ≥ endpos - pos2 then
          (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
        else if getBitBE ip ipBit then
          if pos < pos2 + jump then
            let (res, c) := interpretLoopWithCost asmap ip (pos2 + jump) (ipBit + 1) defaultAsn
            (res, InterpretCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) (1 + c.ipBitReads)
              (max INTERPRET_WORKING_BYTES c.workingBytes) (max INTERPRET_HEAP_BYTES c.heapBytes))
          else
            (none, InterpretCost.mk 1 (r1 + r2) 1 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
        else
          if pos < pos2 then
            let (res, c) := interpretLoopWithCost asmap ip pos2 (ipBit + 1) defaultAsn
            (res, InterpretCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) (1 + c.ipBitReads)
              (max INTERPRET_WORKING_BYTES c.workingBytes) (max INTERPRET_HEAP_BYTES c.heapBytes))
          else
            (none, InterpretCost.mk 1 (r1 + r2) 1 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
    | some (.matchOp, pos1) =>
      let (mOpt, r2) := decodeMatchWithCost asmap pos1
      match mOpt with
      | none =>
        (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
      | some (mval, pos2) =>
        let matchlen := bitWidth mval - 1
        if ipEnd - ipBit < matchlen then
          (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
        else
          let (mbOpt, ipR) := matchBitsWithCost ip ipBit mval matchlen
          match mbOpt with
          | none =>
            (some (UInt32.ofNat defaultAsn), InterpretCost.mk 1 (r1 + r2) ipR INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
          | some ipBit' =>
            if pos < pos2 then
              let (res, c) := interpretLoopWithCost asmap ip pos2 ipBit' defaultAsn
              (res, InterpretCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) (ipR + c.ipBitReads)
                (max INTERPRET_WORKING_BYTES c.workingBytes) (max INTERPRET_HEAP_BYTES c.heapBytes))
            else
              (none, InterpretCost.mk 1 (r1 + r2) ipR INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
    | some (.defaultOp, pos1) =>
      let (aOpt, r2) := decodeASNWithCost asmap pos1
      match aOpt with
      | none =>
        (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
      | some (asn, pos2) =>
        if pos < pos2 then
          let (res, c) := interpretLoopWithCost asmap ip pos2 ipBit asn
          (res, InterpretCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) c.ipBitReads
            (max INTERPRET_WORKING_BYTES c.workingBytes) (max INTERPRET_HEAP_BYTES c.heapBytes))
        else
          (none, InterpretCost.mk 1 (r1 + r2) 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
  else
    (none, InterpretCost.mk 0 0 0 INTERPRET_WORKING_BYTES INTERPRET_HEAP_BYTES)
termination_by asmap.size * 8 - pos

def interpretWithCost (asmap ip : ByteArray) : Option UInt32 × InterpretCost :=
  interpretLoopWithCost asmap ip 0 0 0

def sanityLoopWithCost (asmap : ByteArray) (pos bits : Nat) (jumps : List (Nat × Nat))
    (prev : Instruction) (hadIncomp : Bool) : Bool × SanityCost :=
  let endpos := asmap.size * 8
  let curStack := jumps.length
  if pos < endpos then
    if hasJumpCollision pos jumps then
      (false, SanityCost.mk 1 0 0 curStack (sanityWorkingBytes curStack))
    else
      let (tOpt, r1) := decodeTypeWithCost asmap pos
      match tOpt with
      | none =>
        (false, SanityCost.mk 1 r1 0 curStack (sanityWorkingBytes curStack))
      | some (.ret, pos1) =>
        if prev == .defaultOp then
          (false, SanityCost.mk 1 r1 0 curStack (sanityWorkingBytes curStack))
        else
          let (aOpt, r2) := decodeASNWithCost asmap pos1
          match aOpt with
          | none =>
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
          | some (_, pos2) =>
            match jumps with
            | [] =>
              if endpos - pos2 > 7 then
                (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
              else
                let (padOk, padSteps) := checkPaddingWithCost asmap pos2 endpos
                (padOk, SanityCost.mk (1 + padSteps) (r1 + r2 + padSteps) padSteps curStack (sanityWorkingBytes curStack))
            | (t, tb) :: rest =>
              if pos2 ≠ t then
                (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
              else if pos < pos2 then
                let (res, c) := sanityLoopWithCost asmap pos2 tb rest .jump hadIncomp
                let peak := max curStack c.peakJumpStack
                (res, SanityCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) c.paddingChecks peak (sanityWorkingBytes peak))
              else
                (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
      | some (.jump, pos1) =>
        let (jOpt, r2) := decodeJumpWithCost asmap pos1
        match jOpt with
        | none =>
          (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
        | some (jump, pos2) =>
          if jump > endpos - pos2 then
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
          else if bits == 0 then
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
          else
            let bits' := bits - 1
            let jumpOffset := pos2 + jump
            if hasJumpCollision jumpOffset jumps then
              (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
            else if pos < pos2 then
              let jumps' := (jumpOffset, bits') :: jumps
              let (res, c) := sanityLoopWithCost asmap pos2 bits' jumps' .jump hadIncomp
              let peak := max jumps'.length c.peakJumpStack
              (res, SanityCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) c.paddingChecks peak (sanityWorkingBytes peak))
            else
              (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
      | some (.matchOp, pos1) =>
        let (mOpt, r2) := decodeMatchWithCost asmap pos1
        match mOpt with
        | none =>
          (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
        | some (mval, pos2) =>
          let matchlen := bitWidth mval - 1
          let hadIncomp' := nextHadIncomp prev hadIncomp
          if matchlen < 8 && hadIncomp' then
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
          else if bits < matchlen then
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
          else if pos < pos2 then
            let (res, c) := sanityLoopWithCost asmap pos2 (bits - matchlen) jumps .matchOp (matchlen < 8)
            let peak := max curStack c.peakJumpStack
            (res, SanityCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) c.paddingChecks peak (sanityWorkingBytes peak))
          else
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
      | some (.defaultOp, pos1) =>
        if prev == .defaultOp then
          (false, SanityCost.mk 1 r1 0 curStack (sanityWorkingBytes curStack))
        else
          let (aOpt, r2) := decodeASNWithCost asmap pos1
          match aOpt with
          | none =>
            (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
          | some (_, pos2) =>
            if pos < pos2 then
              let (res, c) := sanityLoopWithCost asmap pos2 bits jumps .defaultOp hadIncomp
              let peak := max curStack c.peakJumpStack
              (res, SanityCost.mk (1 + c.steps) (r1 + r2 + c.asmapBitReads) c.paddingChecks peak (sanityWorkingBytes peak))
            else
              (false, SanityCost.mk 1 (r1 + r2) 0 curStack (sanityWorkingBytes curStack))
  else
    (false, SanityCost.mk 0 0 0 curStack (sanityWorkingBytes curStack))
termination_by asmap.size * 8 - pos

def sanityCheckAsmapWithCost (asmap : ByteArray) (bits : Nat) : Bool × SanityCost :=
  sanityLoopWithCost asmap 0 bits [] .jump false

def checkStandardAsmapWithCost (asmap : ByteArray) : Bool × SanityCost :=
  sanityCheckAsmapWithCost asmap STANDARD_ASMAP_BITS

def getMappedASWithCost (asmap : ByteArray) (a : NetAddr) : UInt32 × NetGroupCost :=
  let nc := getNetClass a
  if !usingAsmap asmap || (nc != 1 && nc != 2) then
    (0, NetGroupCost.mk 0 0 0 0 1 1 4 GET_MAPPED_AS_IP_BUF_BYTES)
  else
    let ip16 : ByteArray :=
      if hasLinkedIPv4 a then
        ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray
      else
        a.bytes
    let (resOpt, ic) := interpretWithCost asmap ip16
    let asn := match resOpt with | some v => v | none => 0
    (asn, NetGroupCost.mk 1 ic.steps ic.asmapBitReads ic.ipBitReads GET_MAPPED_AS_CONST_STEPS
      (ic.steps + GET_MAPPED_AS_CONST_STEPS) 4 (GET_MAPPED_AS_IP_BUF_BYTES + ic.workingBytes))

def getGroupWithCost (asmap : ByteArray) (a : NetAddr) : List UInt8 × NetGroupCost :=
  let (asn, mc) := getMappedASWithCost asmap a
  let grp : List UInt8 :=
    if asn != 0 then
      2 :: encodeAsnLE asn
    else
      let nc := getNetClass a
      if isLocal a then
        [nc]
      else if a.net == .internal then
        nc :: (List.range 10).map (fun i => byteAt a.bytes i)
      else if !isRoutable a then
        [nc]
      else if hasLinkedIPv4 a then
        match getLinkedIPv4Bytes a with
        | b0 :: b1 :: _ => [nc, b0, b1]
        | _ => [nc]
      else if a.net == .onion || a.net == .i2p then
        [nc, maskLast4 (byteAt a.bytes 0)]
      else if a.net == .cjdns then
        [nc, byteAt a.bytes 0, maskLast4 (byteAt a.bytes 1)]
      else if isHeNet a then
        [nc, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3, maskLast4 (byteAt a.bytes 4)]
      else
        [nc, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3]
  (grp, NetGroupCost.mk mc.interpretCalls mc.interpretSteps mc.asmapBitReads mc.ipBitReads
    (mc.overheadSteps + 2) (mc.interpretSteps + mc.overheadSteps + 2) grp.length
    (mc.workingBytes + MAX_GROUP_OUTPUT_BYTES))

def validJumpStack (initBits : Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (_, tb) :: rest => tb + rest.length + 1 ≤ initBits ∧ validJumpStack initBits rest

theorem decodeMantissaWithCost_spec (data : ByteArray) (pos : Nat) :
    ∀ k acc,
      (decodeMantissaWithCost data pos k acc).1 = decodeMantissa data pos k acc ∧
      (decodeMantissaWithCost data pos k acc).2 ≤ data.size * 8 - pos ∧
      (decodeMantissaWithCost data pos k acc).2 ≤ k ∧
      (∀ v pos', decodeMantissa data pos k acc = some (v, pos') →
        (decodeMantissaWithCost data pos k acc).2 = pos' - pos) := by
  intro k
  induction k generalizing pos with
  | zero =>
    intro acc
    refine ⟨rfl, Nat.zero_le _, Nat.zero_le _, ?_⟩
    intro v pos' h
    simp [decodeMantissa] at h
    rcases h with ⟨_, rfl⟩
    simp [decodeMantissaWithCost]
  | succ k ih =>
    intro acc
    unfold decodeMantissaWithCost decodeMantissa
    by_cases hlt : pos < data.size * 8
    · simp only [hlt, ↓reduceIte]
      have ⟨heq, hle1, hle2, hsome⟩ := ih (pos + 1) (acc + ((if getBitLE data pos then 1 else 0) <<< k))
      refine ⟨heq, by omega, by omega, ?_⟩
      intro v pos' h
      have hge := decodeMantissa_pos_ge data (pos + 1) k _ v pos' h
      have hsub := hsome v pos' h
      omega
    · simp only [hlt, ↓reduceIte]
      refine ⟨trivial, Nat.zero_le _, Nat.zero_le _, ?_⟩
      intro v pos' h
      cases h

theorem decodeBitsAux_pos_le (data : ByteArray) :
    ∀ ss pos val v pos',
      pos ≤ data.size * 8 →
      decodeBitsAux data pos val ss = some (v, pos') →
      pos' ≤ data.size * 8 := by
  intro ss
  induction ss with
  | nil =>
    intro pos val v pos' _ h
    simp [decodeBitsAux] at h
  | cons s rest ih =>
    intro pos val v pos' hle h
    cases rest with
    | nil =>
      simp [decodeBitsAux] at h
      rcases decodeMantissa_pos data pos s val v pos' h with ⟨_, hle'⟩ | ⟨_, hp⟩
      · exact hle'
      · omega
    | cons s2 rest2 =>
      simp [decodeBitsAux] at h
      rcases h with ⟨hlt, hbranch⟩
      split at hbranch
      · exact ih (pos + 1) _ v pos' (by omega) hbranch
      · rcases decodeMantissa_pos data (pos + 1) s val v pos' hbranch with ⟨_, hle'⟩ | ⟨_, hp⟩
        · exact hle'
        · omega

theorem decodeBitsAux_pos_le_of_cons_cons (data : ByteArray) (s1 s2 : Nat) (rest : List Nat)
    (pos val v pos') (h : decodeBitsAux data pos val (s1 :: s2 :: rest) = some (v, pos')) :
    pos' ≤ data.size * 8 := by
  simp [decodeBitsAux] at h
  rcases h with ⟨hlt, hbranch⟩
  split at hbranch
  · exact decodeBitsAux_pos_le data (s2 :: rest) (pos + 1) _ v pos' (by omega) hbranch
  · rcases decodeMantissa_pos data (pos + 1) s1 val v pos' hbranch with ⟨_, hle'⟩ | ⟨_, hp⟩
    · exact hle'
    · omega

theorem decodeBitsAuxWithCost_spec (data : ByteArray) :
    ∀ ss pos val,
      (decodeBitsAuxWithCost data pos val ss).1 = decodeBitsAux data pos val ss ∧
      (decodeBitsAuxWithCost data pos val ss).2 ≤ data.size * 8 - pos ∧
      (∀ v pos', decodeBitsAux data pos val ss = some (v, pos') →
        (decodeBitsAuxWithCost data pos val ss).2 = pos' - pos) := by
  intro ss
  induction ss with
  | nil =>
    intro pos val
    refine ⟨rfl, Nat.zero_le _, ?_⟩
    intro v pos' h
    simp [decodeBitsAux] at h
  | cons s rest ih =>
    intro pos val
    cases rest with
    | nil =>
      have ⟨heq, hle, _, hsome⟩ := decodeMantissaWithCost_spec data pos s val
      exact ⟨heq, hle, hsome⟩
    | cons s2 rest2 =>
      unfold decodeBitsAuxWithCost decodeBitsAux
      by_cases hlt : pos < data.size * 8
      · simp only [hlt, ↓reduceIte]
        by_cases hb : getBitLE data pos = true
        · simp only [hb, ↓reduceIte]
          have ⟨heq, hle, hsome⟩ := ih (pos + 1) (val + (1 <<< s))
          refine ⟨heq, by omega, ?_⟩
          intro v pos' h
          have hge := decodeBitsAux_pos_ge data (s2 :: rest2) (pos + 1) _ v pos' h
          have hsub := hsome v pos' h
          omega
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          have ⟨heq, hle, _, hsome⟩ := decodeMantissaWithCost_spec data (pos + 1) s val
          refine ⟨heq, by omega, ?_⟩
          intro v pos' h
          have hge := decodeMantissa_pos_ge data (pos + 1) s val v pos' h
          have hsub := hsome v pos' h
          omega
      · simp only [hlt, ↓reduceIte]
        refine ⟨trivial, Nat.zero_le _, ?_⟩
        intro v pos' h
        cases h

theorem decodeTypeWithCost_spec (data : ByteArray) (pos : Nat) :
    (decodeTypeWithCost data pos).1 = decodeType data pos ∧
    (decodeTypeWithCost data pos).2 ≤ data.size * 8 - pos ∧
    (∀ ins pos', decodeType data pos = some (ins, pos') →
      pos < pos' ∧ pos' ≤ data.size * 8 ∧ (decodeTypeWithCost data pos).2 = pos' - pos) := by
  unfold decodeTypeWithCost decodeType decodeBits
  have ⟨heq, hle, hsome⟩ := decodeBitsAuxWithCost_spec data typeBitSizes pos 0
  rcases hwc : decodeBitsAuxWithCost data pos 0 typeBitSizes with ⟨res, reads⟩
  rw [hwc] at heq hle
  dsimp only at heq hle
  rw [← heq]
  cases res with
  | none =>
    dsimp only
    refine ⟨rfl, hle, ?_⟩
    intro ins pos' h
    cases h
  | some p =>
    rcases p with ⟨v, p'⟩
    dsimp only
    cases hni : natToInstruction v with
    | none =>
      dsimp only
      refine ⟨rfl, hle, ?_⟩
      intro ins pos' h
      cases h
    | some i =>
      dsimp only
      refine ⟨rfl, hle, ?_⟩
      intro ins pos' h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hgt := decodeBitsAux_pos_gt_of_cons_cons data 0 0 [1] pos 0 v p' heq.symm
      have hposLe := decodeBitsAux_pos_le_of_cons_cons data 0 0 [1] pos 0 v p' heq.symm
      have hr := hsome v p' heq.symm
      rw [hwc] at hr
      exact ⟨hgt, hposLe, hr⟩

theorem decodeASNWithCost_spec (data : ByteArray) (pos : Nat) :
    (decodeASNWithCost data pos).1 = decodeASN data pos ∧
    (decodeASNWithCost data pos).2 ≤ data.size * 8 - pos ∧
    (∀ v pos', decodeASN data pos = some (v, pos') →
      pos < pos' ∧ pos' ≤ data.size * 8 ∧ (decodeASNWithCost data pos).2 = pos' - pos) := by
  unfold decodeASNWithCost decodeASN decodeBits
  have ⟨heq, hle, hsome⟩ := decodeBitsAuxWithCost_spec data asnBitSizes pos 1
  refine ⟨heq, hle, ?_⟩
  intro v pos' h
  have hgt := decodeBitsAux_pos_gt_of_cons_cons data 15 16 [17, 18, 19, 20, 21, 22, 23, 24] pos 1 v pos' h
  have hposLe := decodeBitsAux_pos_le_of_cons_cons data 15 16 [17, 18, 19, 20, 21, 22, 23, 24] pos 1 v pos' h
  exact ⟨hgt, hposLe, hsome v pos' h⟩

theorem decodeMatchWithCost_spec (data : ByteArray) (pos : Nat) :
    (decodeMatchWithCost data pos).1 = decodeMatch data pos ∧
    (decodeMatchWithCost data pos).2 ≤ data.size * 8 - pos ∧
    (∀ v pos', decodeMatch data pos = some (v, pos') →
      pos < pos' ∧ pos' ≤ data.size * 8 ∧ (decodeMatchWithCost data pos).2 = pos' - pos) := by
  unfold decodeMatchWithCost decodeMatch decodeBits
  have ⟨heq, hle, hsome⟩ := decodeBitsAuxWithCost_spec data matchBitSizes pos 2
  refine ⟨heq, hle, ?_⟩
  intro v pos' h
  have hgt := decodeBitsAux_pos_gt_of_cons_cons data 1 2 [3, 4, 5, 6, 7, 8] pos 2 v pos' h
  have hposLe := decodeBitsAux_pos_le_of_cons_cons data 1 2 [3, 4, 5, 6, 7, 8] pos 2 v pos' h
  exact ⟨hgt, hposLe, hsome v pos' h⟩

theorem decodeJumpWithCost_spec (data : ByteArray) (pos : Nat) :
    (decodeJumpWithCost data pos).1 = decodeJump data pos ∧
    (decodeJumpWithCost data pos).2 ≤ data.size * 8 - pos ∧
    (∀ v pos', decodeJump data pos = some (v, pos') →
      pos < pos' ∧ pos' ≤ data.size * 8 ∧ (decodeJumpWithCost data pos).2 = pos' - pos) := by
  unfold decodeJumpWithCost decodeJump decodeBits
  have ⟨heq, hle, hsome⟩ := decodeBitsAuxWithCost_spec data jumpBitSizes pos 17
  refine ⟨heq, hle, ?_⟩
  intro v pos' h
  have hgt := decodeBitsAux_pos_gt_of_cons_cons data 5 6
    [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
    pos 17 v pos' h
  have hposLe := decodeBitsAux_pos_le_of_cons_cons data 5 6
    [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]
    pos 17 v pos' h
  exact ⟨hgt, hposLe, hsome v pos' h⟩

theorem matchBitsWithCost_spec (ip : ByteArray) (ipBit pat : Nat) :
    ∀ k,
      (matchBitsWithCost ip ipBit pat k).1 = matchBits ip ipBit pat k ∧
      (matchBitsWithCost ip ipBit pat k).2 ≤ k ∧
      (∀ res, matchBits ip ipBit pat k = some res →
        (matchBitsWithCost ip ipBit pat k).2 = k) := by
  intro k
  induction k generalizing ipBit with
  | zero =>
    refine ⟨rfl, Nat.zero_le _, ?_⟩
    intro res _
    rfl
  | succ k ih =>
    unfold matchBitsWithCost matchBits
    dsimp only
    split
    · have ⟨heq, hle, hsome⟩ := ih (ipBit + 1)
      refine ⟨heq, by omega, ?_⟩
      intro res h
      have hs := hsome res h
      omega
    · refine ⟨rfl, by omega, ?_⟩
      intro res h
      cases h

theorem checkPaddingWithCost_spec (asmap : ByteArray) :
    ∀ n pos endpos,
      endpos - pos = n →
      (checkPaddingWithCost asmap pos endpos).1 = checkPadding asmap pos endpos ∧
      (checkPaddingWithCost asmap pos endpos).2 ≤ endpos - pos := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih pos endpos hn
  rw [checkPaddingWithCost.eq_def, checkPadding.eq_def]
  by_cases hlt : pos < endpos
  · simp only [hlt, ↓reduceIte]
    by_cases hb : getBitLE asmap pos = true
    · simp only [hb, ↓reduceIte]
      exact ⟨trivial, by omega⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have ⟨heq, hle⟩ := ih (endpos - (pos + 1)) (by omega) (pos + 1) endpos rfl
      exact ⟨heq, by omega⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨trivial, by omega⟩

theorem interpretLoopWithCost_spec (asmap ip : ByteArray) :
    ∀ n pos ipBit defaultAsn,
      asmap.size * 8 - pos = n →
      ipBit ≤ ip.size * 8 →
      let r := interpretLoopWithCost asmap ip pos ipBit defaultAsn
      r.1 = interpretLoop asmap ip pos ipBit defaultAsn ∧
      r.2.steps ≤ asmap.size * 8 - pos ∧
      r.2.asmapBitReads ≤ asmap.size * 8 - pos ∧
      r.2.ipBitReads ≤ ip.size * 8 - ipBit ∧
      r.2.workingBytes = INTERPRET_WORKING_BYTES ∧
      r.2.heapBytes = INTERPRET_HEAP_BYTES := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih pos ipBit defaultAsn hn hip
  rw [interpretLoopWithCost.eq_def, interpretLoop.eq_def]
  by_cases hlt : pos < asmap.size * 8
  · simp only [hlt, ↓reduceIte]
    have ⟨htEq, htLe, htSome⟩ := decodeTypeWithCost_spec asmap pos
    rcases hdt : decodeTypeWithCost asmap pos with ⟨tOpt, r1⟩
    rw [hdt] at htEq htLe htSome
    dsimp only at htEq htLe htSome
    rw [← htEq]
    cases tOpt with
    | none =>
      dsimp only
      refine ⟨rfl, by omega, htLe, Nat.zero_le _, rfl, rfl⟩
    | some dp =>
      rcases dp with ⟨ins, pos1⟩
      have ⟨h1gt, h1le, hr1⟩ := htSome ins pos1 htEq.symm
      cases ins with
      | ret =>
        dsimp only
        have ⟨haEq, haLe, _⟩ := decodeASNWithCost_spec asmap pos1
        rcases hda : decodeASNWithCost asmap pos1 with ⟨aOpt, r2⟩
        rw [hda] at haEq haLe
        dsimp only at haEq haLe
        rw [← haEq]
        cases aOpt with
        | none =>
          dsimp only
          refine ⟨rfl, by omega, by omega, Nat.zero_le _, rfl, rfl⟩
        | some ap =>
          dsimp only
          refine ⟨rfl, by omega, by omega, Nat.zero_le _, rfl, rfl⟩
      | jump =>
        dsimp only
        have ⟨hjEq, hjLe, hjSome⟩ := decodeJumpWithCost_spec asmap pos1
        rcases hdj : decodeJumpWithCost asmap pos1 with ⟨jOpt, r2⟩
        rw [hdj] at hjEq hjLe hjSome
        dsimp only at hjEq hjLe hjSome
        rw [← hjEq]
        cases jOpt with
        | none =>
          dsimp only
          refine ⟨rfl, by omega, by omega, Nat.zero_le _, rfl, rfl⟩
        | some jp =>
          rcases jp with ⟨jump, pos2⟩
          have ⟨h2gt, h2le, hr2⟩ := hjSome jump pos2 hjEq.symm
          dsimp only
          by_cases hipeq : (ipBit == ip.size * 8) = true
          · simp only [hipeq, ↓reduceIte]
            refine ⟨trivial, by omega, by omega, Nat.zero_le _, trivial, trivial⟩
          · simp only [hipeq, Bool.false_eq_true, ↓reduceIte]
            have hipNe : ipBit ≠ ip.size * 8 := by
              intro h; apply hipeq; simp [h]
            by_cases hjge : jump ≥ asmap.size * 8 - pos2
            · simp only [hjge, ↓reduceIte]
              refine ⟨trivial, by omega, by omega, Nat.zero_le _, trivial, trivial⟩
            · simp only [hjge, ↓reduceIte]
              by_cases hbit : getBitBE ip ipBit = true
              · simp only [hbit, ↓reduceIte]
                have hstep : pos < pos2 + jump := by omega
                simp only [hstep, ↓reduceIte]
                have hrec := ih (asmap.size * 8 - (pos2 + jump)) (by omega) (pos2 + jump) (ipBit + 1) defaultAsn rfl (by omega)
                rcases hcall : interpretLoopWithCost asmap ip (pos2 + jump) (ipBit + 1) defaultAsn with ⟨res, c⟩
                rw [hcall] at hrec
                dsimp only at hrec ⊢
                rcases hrec with ⟨heqR, hstR, hasR, hipR, hwbR, hhbR⟩
                refine ⟨heqR, by omega, by omega, by omega, ?_, ?_⟩
                · rw [hwbR]; exact Nat.max_self _
                · rw [hhbR]; exact Nat.max_self _
              · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
                have hstep : pos < pos2 := by omega
                simp only [hstep, ↓reduceIte]
                have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 (ipBit + 1) defaultAsn rfl (by omega)
                rcases hcall : interpretLoopWithCost asmap ip pos2 (ipBit + 1) defaultAsn with ⟨res, c⟩
                rw [hcall] at hrec
                dsimp only at hrec ⊢
                rcases hrec with ⟨heqR, hstR, hasR, hipR, hwbR, hhbR⟩
                refine ⟨heqR, by omega, by omega, by omega, ?_, ?_⟩
                · rw [hwbR]; exact Nat.max_self _
                · rw [hhbR]; exact Nat.max_self _
      | matchOp =>
        dsimp only
        have ⟨hmEq, hmLe, hmSome⟩ := decodeMatchWithCost_spec asmap pos1
        rcases hdm : decodeMatchWithCost asmap pos1 with ⟨mOpt, r2⟩
        rw [hdm] at hmEq hmLe hmSome
        dsimp only at hmEq hmLe hmSome
        rw [← hmEq]
        cases mOpt with
        | none =>
          dsimp only
          refine ⟨rfl, by omega, by omega, Nat.zero_le _, rfl, rfl⟩
        | some mp =>
          rcases mp with ⟨mval, pos2⟩
          have ⟨h2gt, h2le, hr2⟩ := hmSome mval pos2 hmEq.symm
          dsimp only
          by_cases hrem : ip.size * 8 - ipBit < bitWidth mval - 1
          · simp only [hrem, ↓reduceIte]
            refine ⟨trivial, by omega, by omega, Nat.zero_le _, trivial, trivial⟩
          · simp only [hrem, ↓reduceIte]
            have ⟨hmbEq, hmbLe, hmbSome⟩ := matchBitsWithCost_spec ip ipBit mval (bitWidth mval - 1)
            rcases hmb : matchBitsWithCost ip ipBit mval (bitWidth mval - 1) with ⟨mbOpt, ipR⟩
            rw [hmb] at hmbEq hmbLe hmbSome
            dsimp only at hmbEq hmbLe hmbSome
            rw [← hmbEq]
            cases mbOpt with
            | none =>
              dsimp only
              refine ⟨rfl, by omega, by omega, by omega, rfl, rfl⟩
            | some ipBit' =>
              dsimp only
              have hstep : pos < pos2 := by omega
              simp only [hstep, ↓reduceIte]
              have hipEq := matchBits_some_eq ip ipBit mval (bitWidth mval - 1) ipBit' hmbEq.symm
              have hipREq := hmbSome ipBit' hmbEq.symm
              have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 ipBit' defaultAsn rfl (by omega)
              rcases hcall : interpretLoopWithCost asmap ip pos2 ipBit' defaultAsn with ⟨res, c⟩
              rw [hcall] at hrec
              dsimp only at hrec ⊢
              rcases hrec with ⟨heqR, hstR, hasR, hipR, hwbR, hhbR⟩
              refine ⟨heqR, by omega, by omega, by omega, ?_, ?_⟩
              · rw [hwbR]; exact Nat.max_self _
              · rw [hhbR]; exact Nat.max_self _
      | defaultOp =>
        dsimp only
        have ⟨haEq, haLe, haSome⟩ := decodeASNWithCost_spec asmap pos1
        rcases hda : decodeASNWithCost asmap pos1 with ⟨aOpt, r2⟩
        rw [hda] at haEq haLe haSome
        dsimp only at haEq haLe haSome
        rw [← haEq]
        cases aOpt with
        | none =>
          dsimp only
          refine ⟨rfl, by omega, by omega, Nat.zero_le _, rfl, rfl⟩
        | some ap =>
          rcases ap with ⟨asn, pos2⟩
          dsimp only
          have ⟨h2gt, h2le, hr2⟩ := haSome asn pos2 haEq.symm
          have hstep : pos < pos2 := by omega
          simp only [hstep, ↓reduceIte]
          have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 ipBit asn rfl hip
          rcases hcall : interpretLoopWithCost asmap ip pos2 ipBit asn with ⟨res, c⟩
          rw [hcall] at hrec
          dsimp only at hrec ⊢
          rcases hrec with ⟨heqR, hstR, hasR, hipR, hwbR, hhbR⟩
          refine ⟨heqR, by omega, by omega, by omega, ?_, ?_⟩
          · rw [hwbR]; exact Nat.max_self _
          · rw [hhbR]; exact Nat.max_self _
  · simp only [hlt, ↓reduceIte]
    refine ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, trivial, trivial⟩

theorem interpretWithCost_spec (asmap ip : ByteArray) :
    let r := interpretWithCost asmap ip
    r.1 = interpret asmap ip ∧
    r.2.steps ≤ INTERPRET_STEP_SLOPE * (asmap.size * 8) ∧
    r.2.asmapBitReads ≤ asmap.size * 8 ∧
    r.2.ipBitReads ≤ ip.size * 8 ∧
    r.2.workingBytes = INTERPRET_WORKING_BYTES ∧
    r.2.heapBytes = INTERPRET_HEAP_BYTES := by
  have h := interpretLoopWithCost_spec asmap ip (asmap.size * 8) 0 0 0 (by omega) (Nat.zero_le _)
  unfold interpretWithCost interpret INTERPRET_STEP_SLOPE
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, by omega, by omega, by omega, h5, h6⟩

theorem interpretWithCost_sanity_total (asmap ip : ByteArray)
    (hs : sanityCheckAsmap asmap (ip.size * 8) = true) :
    ∃ asn, (interpretWithCost asmap ip).1 = some asn ∧
      (interpretWithCost asmap ip).2.steps ≤ asmap.size * 8 ∧
      (interpretWithCost asmap ip).2.asmapBitReads ≤ asmap.size * 8 ∧
      (interpretWithCost asmap ip).2.ipBitReads ≤ ip.size * 8 ∧
      (interpretWithCost asmap ip).2.workingBytes = INTERPRET_WORKING_BYTES ∧
      (interpretWithCost asmap ip).2.heapBytes = 0 := by
  have ⟨asn, has⟩ := sanityCheck_implies_interpret_some asmap ip hs
  have ⟨h1, h2, h3, h4, h5, h6⟩ := interpretWithCost_spec asmap ip
  simp only [INTERPRET_STEP_SLOPE] at h2
  simp only [INTERPRET_HEAP_BYTES] at h6
  exact ⟨asn, h1.trans has, by omega, h3, h4, h5, h6⟩

theorem sanityLoopWithCost_spec (asmap : ByteArray) (initBits : Nat) :
    ∀ n pos bits jumps prev hadIncomp,
      asmap.size * 8 - pos = n →
      pos ≤ asmap.size * 8 →
      jumps.length ≤ pos →
      bits + jumps.length ≤ initBits →
      validJumpStack initBits jumps →
      let r := sanityLoopWithCost asmap pos bits jumps prev hadIncomp
      r.1 = sanityLoop asmap pos bits jumps prev hadIncomp ∧
      r.2.steps ≤ asmap.size * 8 - pos ∧
      r.2.asmapBitReads ≤ asmap.size * 8 - pos ∧
      r.2.paddingChecks ≤ MAX_PADDING_BITS ∧
      r.2.peakJumpStack ≤ Nat.min initBits (asmap.size * 8) ∧
      r.2.workingBytes = sanityWorkingBytes r.2.peakJumpStack := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih pos bits jumps prev hadIncomp hn hposLe hlenPos hbitsLe hstk
  have hcurMin : jumps.length ≤ Nat.min initBits (asmap.size * 8) :=
    Nat.le_min.mpr ⟨by omega, by omega⟩
  rw [sanityLoopWithCost.eq_def, sanityLoop.eq_def]
  by_cases hlt : pos < asmap.size * 8
  · simp only [hlt, ↓reduceIte]
    by_cases hcol : hasJumpCollision pos jumps = true
    · simp only [hcol, ↓reduceIte]
      refine ⟨trivial, by omega, Nat.zero_le _, Nat.zero_le _, hcurMin, trivial⟩
    · simp only [hcol, Bool.false_eq_true, ↓reduceIte]
      have ⟨htEq, htLe, htSome⟩ := decodeTypeWithCost_spec asmap pos
      rcases hdt : decodeTypeWithCost asmap pos with ⟨tOpt, r1⟩
      rw [hdt] at htEq htLe htSome
      dsimp only at htEq htLe htSome
      rw [← htEq]
      cases tOpt with
      | none =>
        dsimp only
        refine ⟨rfl, by omega, htLe, Nat.zero_le _, hcurMin, rfl⟩
      | some dp =>
        rcases dp with ⟨ins, pos1⟩
        have ⟨h1gt, h1le, hr1⟩ := htSome ins pos1 htEq.symm
        cases ins with
        | ret =>
          dsimp only
          by_cases hprev : (prev == .defaultOp) = true
          · simp only [hprev, ↓reduceIte]
            refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            have ⟨haEq, haLe, haSome⟩ := decodeASNWithCost_spec asmap pos1
            rcases hda : decodeASNWithCost asmap pos1 with ⟨aOpt, r2⟩
            rw [hda] at haEq haLe haSome
            dsimp only at haEq haLe haSome
            rw [← haEq]
            cases aOpt with
            | none =>
              dsimp only
              refine ⟨rfl, by omega, by omega, Nat.zero_le _, hcurMin, rfl⟩
            | some ap =>
              rcases ap with ⟨asn, pos2⟩
              have ⟨h2gt, h2le, hr2⟩ := haSome asn pos2 haEq.symm
              cases jumps with
              | nil =>
                dsimp only
                by_cases hpad : asmap.size * 8 - pos2 > 7
                · simp only [hpad, ↓reduceIte]
                  refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
                · simp only [hpad, ↓reduceIte]
                  have ⟨hpEq, hpLe⟩ := checkPaddingWithCost_spec asmap (asmap.size * 8 - pos2) pos2 (asmap.size * 8) rfl
                  rcases hcp : checkPaddingWithCost asmap pos2 (asmap.size * 8) with ⟨padOk, padSteps⟩
                  rw [hcp] at hpEq hpLe
                  dsimp only at hpEq hpLe ⊢
                  unfold MAX_PADDING_BITS
                  refine ⟨hpEq, by omega, by omega, by omega, hcurMin, trivial⟩
              | cons top rest =>
                rcases top with ⟨t, tb⟩
                dsimp only
                by_cases heq : pos2 = t
                · subst heq
                  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
                  have hstep : pos < pos2 := by omega
                  simp only [hstep, ↓reduceIte]
                  rcases hstk with ⟨htbLe, hstkRest⟩
                  have hlenRest : rest.length ≤ pos2 := by
                    simp only [List.length_cons] at hlenPos
                    omega
                  have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 tb rest .jump hadIncomp rfl h2le hlenRest (by omega) hstkRest
                  rcases hcall : sanityLoopWithCost asmap pos2 tb rest .jump hadIncomp with ⟨res, c⟩
                  rw [hcall] at hrec
                  dsimp only at hrec ⊢
                  rcases hrec with ⟨heqR, hstR, hasR, hpadR, hpkR, _⟩
                  refine ⟨heqR, by omega, by omega, hpadR, Nat.max_le.mpr ⟨hcurMin, hpkR⟩, trivial⟩
                · simp only [heq, ne_eq, not_false_eq_true, ↓reduceIte]
                  refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
        | jump =>
          dsimp only
          have ⟨hjEq, hjLe, hjSome⟩ := decodeJumpWithCost_spec asmap pos1
          rcases hdj : decodeJumpWithCost asmap pos1 with ⟨jOpt, r2⟩
          rw [hdj] at hjEq hjLe hjSome
          dsimp only at hjEq hjLe hjSome
          rw [← hjEq]
          cases jOpt with
          | none =>
            dsimp only
            refine ⟨rfl, by omega, by omega, Nat.zero_le _, hcurMin, rfl⟩
          | some jp =>
            rcases jp with ⟨jump, pos2⟩
            have ⟨h2gt, h2le, hr2⟩ := hjSome jump pos2 hjEq.symm
            dsimp only
            by_cases hjgt : jump > asmap.size * 8 - pos2
            · simp only [hjgt, ↓reduceIte]
              refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
            · simp only [hjgt, ↓reduceIte]
              by_cases hb0 : (bits == 0) = true
              · simp only [hb0, ↓reduceIte]
                refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
              · simp only [hb0, Bool.false_eq_true, ↓reduceIte]
                have hbp : 0 < bits := by
                  cases bits with
                  | zero => simp at hb0
                  | succ _ => omega
                by_cases hjcol : hasJumpCollision (pos2 + jump) jumps = true
                · simp only [hjcol, ↓reduceIte]
                  refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
                · simp only [hjcol, Bool.false_eq_true, ↓reduceIte]
                  have hstep : pos < pos2 := by omega
                  simp only [hstep, ↓reduceIte]
                  have hstk' : validJumpStack initBits ((pos2 + jump, bits - 1) :: jumps) :=
                    ⟨by omega, hstk⟩
                  have hlen' : ((pos2 + jump, bits - 1) :: jumps).length ≤ pos2 := by
                    simp only [List.length_cons]
                    omega
                  have hbits' : (bits - 1) + ((pos2 + jump, bits - 1) :: jumps).length ≤ initBits := by
                    simp only [List.length_cons]
                    omega
                  have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 (bits - 1)
                    ((pos2 + jump, bits - 1) :: jumps) .jump hadIncomp rfl h2le hlen' hbits' hstk'
                  rcases hcall : sanityLoopWithCost asmap pos2 (bits - 1)
                    ((pos2 + jump, bits - 1) :: jumps) .jump hadIncomp with ⟨res, c⟩
                  rw [hcall] at hrec
                  dsimp only at hrec ⊢
                  rcases hrec with ⟨heqR, hstR, hasR, hpadR, hpkR, _⟩
                  have hpushMin : ((pos2 + jump, bits - 1) :: jumps).length ≤ Nat.min initBits (asmap.size * 8) :=
                    Nat.le_min.mpr ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
                  refine ⟨heqR, by omega, by omega, hpadR, Nat.max_le.mpr ⟨hpushMin, hpkR⟩, trivial⟩
        | matchOp =>
          dsimp only
          have ⟨hmEq, hmLe, hmSome⟩ := decodeMatchWithCost_spec asmap pos1
          rcases hdm : decodeMatchWithCost asmap pos1 with ⟨mOpt, r2⟩
          rw [hdm] at hmEq hmLe hmSome
          dsimp only at hmEq hmLe hmSome
          rw [← hmEq]
          cases mOpt with
          | none =>
            dsimp only
            refine ⟨rfl, by omega, by omega, Nat.zero_le _, hcurMin, rfl⟩
          | some mp =>
            rcases mp with ⟨mval, pos2⟩
            have ⟨h2gt, h2le, hr2⟩ := hmSome mval pos2 hmEq.symm
            dsimp only
            by_cases hinc : (decide (bitWidth mval - 1 < 8) && nextHadIncomp prev hadIncomp) = true
            · simp only [hinc, ↓reduceIte]
              refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
            · simp only [hinc, Bool.false_eq_true, ↓reduceIte]
              by_cases hblt : bits < bitWidth mval - 1
              · simp only [hblt, ↓reduceIte]
                refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
              · simp only [hblt, ↓reduceIte]
                have hstep : pos < pos2 := by omega
                simp only [hstep, ↓reduceIte]
                have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 (bits - (bitWidth mval - 1))
                  jumps .matchOp (decide (bitWidth mval - 1 < 8)) rfl h2le (by omega) (by omega) hstk
                rcases hcall : sanityLoopWithCost asmap pos2 (bits - (bitWidth mval - 1))
                  jumps .matchOp (decide (bitWidth mval - 1 < 8)) with ⟨res, c⟩
                rw [hcall] at hrec
                dsimp only at hrec ⊢
                rcases hrec with ⟨heqR, hstR, hasR, hpadR, hpkR, _⟩
                refine ⟨heqR, by omega, by omega, hpadR, Nat.max_le.mpr ⟨hcurMin, hpkR⟩, trivial⟩
        | defaultOp =>
          dsimp only
          by_cases hprev : (prev == .defaultOp) = true
          · simp only [hprev, ↓reduceIte]
            refine ⟨trivial, by omega, by omega, Nat.zero_le _, hcurMin, trivial⟩
          · simp only [hprev, Bool.false_eq_true, ↓reduceIte]
            have ⟨haEq, haLe, haSome⟩ := decodeASNWithCost_spec asmap pos1
            rcases hda : decodeASNWithCost asmap pos1 with ⟨aOpt, r2⟩
            rw [hda] at haEq haLe haSome
            dsimp only at haEq haLe haSome
            rw [← haEq]
            cases aOpt with
            | none =>
              dsimp only
              refine ⟨rfl, by omega, by omega, Nat.zero_le _, hcurMin, rfl⟩
            | some ap =>
              rcases ap with ⟨asn, pos2⟩
              dsimp only
              have ⟨h2gt, h2le, hr2⟩ := haSome asn pos2 haEq.symm
              have hstep : pos < pos2 := by omega
              simp only [hstep, ↓reduceIte]
              have hrec := ih (asmap.size * 8 - pos2) (by omega) pos2 bits jumps .defaultOp hadIncomp
                rfl h2le (by omega) hbitsLe hstk
              rcases hcall : sanityLoopWithCost asmap pos2 bits jumps .defaultOp hadIncomp with ⟨res, c⟩
              rw [hcall] at hrec
              dsimp only at hrec ⊢
              rcases hrec with ⟨heqR, hstR, hasR, hpadR, hpkR, _⟩
              refine ⟨heqR, by omega, by omega, hpadR, Nat.max_le.mpr ⟨hcurMin, hpkR⟩, trivial⟩
  · simp only [hlt, ↓reduceIte]
    refine ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, hcurMin, trivial⟩

theorem sanityCheckAsmapWithCost_spec (asmap : ByteArray) (bits : Nat) :
    let r := sanityCheckAsmapWithCost asmap bits
    r.1 = sanityCheckAsmap asmap bits ∧
    r.2.steps ≤ SANITY_STEP_SLOPE * (asmap.size * 8) ∧
    r.2.asmapBitReads ≤ asmap.size * 8 ∧
    r.2.paddingChecks ≤ MAX_PADDING_BITS ∧
    r.2.peakJumpStack ≤ Nat.min bits (asmap.size * 8) ∧
    r.2.workingBytes = sanityWorkingBytes r.2.peakJumpStack ∧
    r.2.workingBytes ≤ sanityWorkingBytes (Nat.min bits (asmap.size * 8)) := by
  have h := sanityLoopWithCost_spec asmap bits (asmap.size * 8) 0 bits [] .jump false
    (by omega) (Nat.zero_le _) (by simp) (by simp) trivial
  unfold sanityCheckAsmapWithCost sanityCheckAsmap SANITY_STEP_SLOPE
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, by omega, by omega, h4, h5, h6, ?_⟩
  rw [h6]
  unfold sanityWorkingBytes JUMP_STACK_ENTRY_BYTES
  omega

theorem checkStandardAsmapWithCost_spec (asmap : ByteArray) :
    let r := checkStandardAsmapWithCost asmap
    r.1 = checkStandardAsmap asmap ∧
    r.2.steps ≤ asmap.size * 8 ∧
    r.2.asmapBitReads ≤ asmap.size * 8 ∧
    r.2.paddingChecks ≤ MAX_PADDING_BITS ∧
    r.2.peakJumpStack ≤ Nat.min IPV6_BITS (asmap.size * 8) ∧
    r.2.peakJumpStack ≤ IPV6_BITS ∧
    r.2.workingBytes ≤ sanityWorkingBytes IPV6_BITS := by
  have h := sanityCheckAsmapWithCost_spec asmap STANDARD_ASMAP_BITS
  simp only [STANDARD_ASMAP_BITS, SANITY_STEP_SLOPE] at h
  unfold checkStandardAsmapWithCost checkStandardAsmap STANDARD_ASMAP_BITS IPV6_BITS
  rcases h with ⟨h1, h2, h3, h4, h5, h6, _⟩
  have hpk128 : (sanityCheckAsmapWithCost asmap 128).2.peakJumpStack ≤ 128 :=
    Nat.le_trans h5 (Nat.min_le_left _ _)
  refine ⟨h1, by omega, h3, h4, h5, hpk128, ?_⟩
  rw [h6]
  unfold sanityWorkingBytes JUMP_STACK_ENTRY_BYTES
  omega

theorem getLinkedIPv4Bytes_length (a : NetAddr) :
    (getLinkedIPv4Bytes a).length = 4 := by
  unfold getLinkedIPv4Bytes
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

theorem clearnet_unlinked_is_ipv6 (a : NetAddr)
    (hnc : getNetClass a = 1 ∨ getNetClass a = 2)
    (hunl : hasLinkedIPv4 a = false) :
    a.net = .ipv6 := by
  unfold getNetClass at hnc
  by_cases hi : (a.net == .internal) = true
  · simp [hi] at hnc
  · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hnc
    by_cases hr : (!isRoutable a) = true
    · simp [hr] at hnc
    · simp only [hr, Bool.false_eq_true, ↓reduceIte, hunl] at hnc
      cases hn : a.net with
      | unroutable => simp [hn, netKindCode] at hnc
      | ipv6 => rfl
      | ipv4 =>
        have hrt : isRoutable a = true := by
          cases hrv : isRoutable a <;> simp_all
        have hbeq : (NetKind.ipv4 == NetKind.ipv4) = true := by decide
        unfold hasLinkedIPv4 at hunl
        simp [hrt, hn, hbeq] at hunl
      | onion => simp [hn, netKindCode] at hnc
      | i2p => simp [hn, netKindCode] at hnc
      | cjdns => simp [hn, netKindCode] at hnc
      | internal =>
        have hbeq : (NetKind.internal == NetKind.internal) = true := by decide
        simp [hn, hbeq] at hi

theorem getGroup_length_bound (asmap : ByteArray) (a : NetAddr) :
    1 ≤ (getGroup asmap a).length ∧
    (getGroup asmap a).length ≤ MAX_GROUP_OUTPUT_BYTES ∧
    (getGroup asmap a).length ≤ MAX_NETGROUP_OUTPUT_CAP := by
  have hlen : 1 ≤ (getGroup asmap a).length ∧ (getGroup asmap a).length ≤ 11 := by
    unfold getGroup
    dsimp only
    by_cases h0 : (getMappedAS asmap a != 0) = true
    · simp [h0, encodeAsnLE]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : isLocal a = true
      · simp [h1]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : (a.net == .internal) = true
        · simp [h2]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (!isRoutable a) = true
          · simp [h3]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            by_cases h4 : hasLinkedIPv4 a = true
            · simp only [h4, ↓reduceIte]
              cases getLinkedIPv4Bytes a with
              | nil => simp
              | cons b0 rest =>
                cases rest with
                | nil => simp
                | cons b1 _ => simp
            · simp only [h4, Bool.false_eq_true, ↓reduceIte]
              by_cases h5 : (a.net == .onion || a.net == .i2p) = true
              · simp [h5]
              · simp only [h5, Bool.false_eq_true, ↓reduceIte]
                by_cases h6 : (a.net == .cjdns) = true
                · simp [h6]
                · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                  by_cases h7 : isHeNet a = true
                  · simp [h7]
                  · simp [h7]
  unfold MAX_GROUP_OUTPUT_BYTES MAX_NETGROUP_OUTPUT_CAP
  exact ⟨hlen.1, hlen.2, by omega⟩

theorem getMappedASWithCost_spec (asmap : ByteArray) (a : NetAddr) :
    let r := getMappedASWithCost asmap a
    r.1 = getMappedAS asmap a ∧
    r.2.interpretCalls ≤ 1 ∧
    r.2.interpretSteps ≤ asmap.size * 8 ∧
    r.2.asmapBitReads ≤ asmap.size * 8 ∧
    r.2.totalSteps ≤ asmap.size * 8 + GET_MAPPED_AS_CONST_STEPS ∧
    r.2.workingBytes ≤ GET_MAPPED_AS_IP_BUF_BYTES + INTERPRET_WORKING_BYTES ∧
    ((a.net = .ipv6 → a.bytes.size = IPV6_BYTES) → r.2.ipBitReads ≤ IPV6_BITS) := by
  unfold getMappedASWithCost getMappedAS GET_MAPPED_AS_CONST_STEPS
  by_cases hskip : (!usingAsmap asmap || (getNetClass a != 1 && getNetClass a != 2)) = true
  · simp only [hskip, ↓reduceIte]
    refine ⟨trivial, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by omega, by omega, fun _ => Nat.zero_le _⟩
  · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
    have hnc : getNetClass a = 1 ∨ getNetClass a = 2 := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at hskip
      by_cases h1 : getNetClass a = 1
      · exact Or.inl h1
      · by_cases h2 : getNetClass a = 2
        · exact Or.inr h2
        · exfalso; apply hskip; exact Or.inr ⟨h1, h2⟩
    let ip16 : ByteArray :=
      if hasLinkedIPv4 a then
        ByteArray.mk (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray
      else
        a.bytes
    have ⟨hiEq, hiSt, hiAs, hiIp, hiWb, _⟩ := interpretWithCost_spec asmap ip16
    simp only [INTERPRET_STEP_SLOPE] at hiSt
    rcases hcall : interpretWithCost asmap ip16 with ⟨resOpt, ic⟩
    rw [hcall] at hiEq hiSt hiAs hiIp hiWb
    dsimp only [ip16] at hcall hiEq hiSt hiAs hiIp hiWb
    dsimp only
    refine ⟨?_, by omega, by omega, hiAs, by omega, by omega, ?_⟩
    · rw [← hiEq]
      rfl
    · intro hip6
      have hsz : ip16.size = IPV6_BYTES := by
        dsimp only [ip16]
        by_cases hl : hasLinkedIPv4 a = true
        · simp only [hl, ↓reduceIte]
          change (ipv4InIpv6Prefix ++ getLinkedIPv4Bytes a).toArray.size = IPV6_BYTES
          rw [List.size_toArray, List.length_append, getLinkedIPv4Bytes_length]
          rfl
        · have hlf : hasLinkedIPv4 a = false := by
            cases hv : hasLinkedIPv4 a <;> simp_all
          simp only [hlf, Bool.false_eq_true, ↓reduceIte]
          exact hip6 (clearnet_unlinked_is_ipv6 a hnc hlf)
      dsimp only [ip16] at hsz
      rw [hsz] at hiIp
      simp only [IPV6_BYTES, IPV6_BITS] at hiIp ⊢
      omega

theorem getGroupWithCost_spec (asmap : ByteArray) (a : NetAddr) :
    let r := getGroupWithCost asmap a
    r.1 = getGroup asmap a ∧
    r.2.interpretCalls ≤ 1 ∧
    r.2.interpretSteps ≤ asmap.size * 8 ∧
    r.2.asmapBitReads ≤ asmap.size * 8 ∧
    r.2.totalSteps ≤ asmap.size * 8 + GET_GROUP_CONST_STEPS ∧
    1 ≤ r.1.length ∧
    r.1.length ≤ MAX_GROUP_OUTPUT_BYTES ∧
    r.1.length ≤ MAX_NETGROUP_OUTPUT_CAP ∧
    r.2.outputBytes = r.1.length ∧
    r.2.workingBytes ≤ GET_MAPPED_AS_IP_BUF_BYTES + INTERPRET_WORKING_BYTES + MAX_GROUP_OUTPUT_BYTES ∧
    ((a.net = .ipv6 → a.bytes.size = IPV6_BYTES) → r.2.ipBitReads ≤ IPV6_BITS) := by
  have ⟨hmEq, hmCalls, hmSteps, hmAs, hmTot, hmWb, hmIp⟩ := getMappedASWithCost_spec asmap a
  have hmcOver : (getMappedASWithCost asmap a).2.overheadSteps ≤ GET_MAPPED_AS_CONST_STEPS := by
    unfold getMappedASWithCost GET_MAPPED_AS_CONST_STEPS
    by_cases hskip : (!usingAsmap asmap || (getNetClass a != 1 && getNetClass a != 2)) = true
    · simp only [hskip, ↓reduceIte]
      omega
    · simp only [hskip, Bool.false_eq_true, ↓reduceIte]
      omega
  unfold getGroupWithCost
  rcases hgm : getMappedASWithCost asmap a with ⟨asn, mc⟩
  rw [hgm] at hmEq hmCalls hmSteps hmAs hmTot hmWb hmIp hmcOver
  dsimp only at hmEq hmCalls hmSteps hmAs hmTot hmWb hmIp hmcOver
  have hgrpEq : (if asn != 0 then 2 :: encodeAsnLE asn
      else
        let nc := getNetClass a
        if isLocal a then [nc]
        else if a.net == .internal then nc :: (List.range 10).map (fun i => byteAt a.bytes i)
        else if !isRoutable a then [nc]
        else if hasLinkedIPv4 a then
          match getLinkedIPv4Bytes a with
          | b0 :: b1 :: _ => [nc, b0, b1]
          | _ => [nc]
        else if a.net == .onion || a.net == .i2p then [nc, maskLast4 (byteAt a.bytes 0)]
        else if a.net == .cjdns then [nc, byteAt a.bytes 0, maskLast4 (byteAt a.bytes 1)]
        else if isHeNet a then
          [nc, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3, maskLast4 (byteAt a.bytes 4)]
        else
          [nc, byteAt a.bytes 0, byteAt a.bytes 1, byteAt a.bytes 2, byteAt a.bytes 3]) = getGroup asmap a := by
    unfold getGroup
    dsimp only
    rw [hmEq]
    rfl
  have ⟨hge1, hle11, hle33⟩ := getGroup_length_bound asmap a
  dsimp only
  rw [hgrpEq]
  simp only [GET_MAPPED_AS_CONST_STEPS] at hmcOver
  simp only [GET_GROUP_CONST_STEPS]
  exact ⟨trivial, hmCalls, hmSteps, hmAs, by omega, hge1, hle11, hle33, trivial, by omega, hmIp⟩

theorem interpret_ipv6_mainnet_bound (asmap ip : ByteArray)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES)
    (hip : ip.size = IPV6_BYTES) :
    (interpretWithCost asmap ip).1 = interpret asmap ip ∧
    (interpretWithCost asmap ip).2.steps ≤ MAINNET_ASMAP_MAX_BITS ∧
    (interpretWithCost asmap ip).2.asmapBitReads ≤ MAINNET_ASMAP_MAX_BITS ∧
    (interpretWithCost asmap ip).2.ipBitReads ≤ IPV6_BITS ∧
    (interpretWithCost asmap ip).2.workingBytes = INTERPRET_WORKING_BYTES ∧
    (interpretWithCost asmap ip).2.heapBytes = 0 ∧
    MAINNET_ASMAP_MAX_BITS = 41943040 ∧
    IPV6_BITS = 128 := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := interpretWithCost_spec asmap ip
  simp only [INTERPRET_STEP_SLOPE] at h2
  simp only [INTERPRET_HEAP_BYTES] at h6
  simp only [MAINNET_ASMAP_MAX_BYTES] at has
  simp only [IPV6_BYTES] at hip
  refine ⟨h1, ?_, ?_, ?_, h5, h6, rfl, rfl⟩
  · unfold MAINNET_ASMAP_MAX_BITS; omega
  · unfold MAINNET_ASMAP_MAX_BITS; omega
  · unfold IPV6_BITS; omega

theorem interpret_ipv4_mainnet_bound (asmap ip : ByteArray)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES)
    (hip : ip.size = IPV4_BYTES) :
    (interpretWithCost asmap ip).1 = interpret asmap ip ∧
    (interpretWithCost asmap ip).2.steps ≤ MAINNET_ASMAP_MAX_BITS ∧
    (interpretWithCost asmap ip).2.asmapBitReads ≤ MAINNET_ASMAP_MAX_BITS ∧
    (interpretWithCost asmap ip).2.ipBitReads ≤ IPV4_BITS ∧
    (interpretWithCost asmap ip).2.workingBytes = INTERPRET_WORKING_BYTES ∧
    (interpretWithCost asmap ip).2.heapBytes = 0 ∧
    MAINNET_ASMAP_MAX_BITS = 41943040 ∧
    IPV4_BITS = 32 := by
  have ⟨h1, h2, h3, h4, h5, h6⟩ := interpretWithCost_spec asmap ip
  simp only [INTERPRET_STEP_SLOPE] at h2
  simp only [INTERPRET_HEAP_BYTES] at h6
  simp only [MAINNET_ASMAP_MAX_BYTES] at has
  simp only [IPV4_BYTES] at hip
  refine ⟨h1, ?_, ?_, ?_, h5, h6, rfl, rfl⟩
  · unfold MAINNET_ASMAP_MAX_BITS; omega
  · unfold MAINNET_ASMAP_MAX_BITS; omega
  · unfold IPV4_BITS; omega

theorem interpret_40m_bit_asmap_bound (asmap ip : ByteArray)
    (has : asmap.size ≤ STANDARD_40M_ASMAP_BYTES)
    (hip : ip.size = IPV6_BYTES) :
    (interpretWithCost asmap ip).1 = interpret asmap ip ∧
    (interpretWithCost asmap ip).2.steps ≤ STANDARD_40M_ASMAP_BITS ∧
    (interpretWithCost asmap ip).2.asmapBitReads ≤ STANDARD_40M_ASMAP_BITS ∧
    (interpretWithCost asmap ip).2.ipBitReads ≤ IPV6_BITS ∧
    STANDARD_40M_ASMAP_BITS = 40000000 := by
  have ⟨h1, h2, h3, h4, _, _⟩ := interpretWithCost_spec asmap ip
  simp only [INTERPRET_STEP_SLOPE] at h2
  simp only [STANDARD_40M_ASMAP_BYTES] at has
  simp only [IPV6_BYTES] at hip
  refine ⟨h1, ?_, ?_, ?_, rfl⟩
  · unfold STANDARD_40M_ASMAP_BITS; omega
  · unfold STANDARD_40M_ASMAP_BITS; omega
  · unfold IPV6_BITS; omega

theorem sanityCheck_mainnet_5mib_bound (asmap : ByteArray)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES) :
    (checkStandardAsmapWithCost asmap).1 = checkStandardAsmap asmap ∧
    (checkStandardAsmapWithCost asmap).2.steps ≤ MAINNET_ASMAP_MAX_BITS ∧
    (checkStandardAsmapWithCost asmap).2.asmapBitReads ≤ MAINNET_ASMAP_MAX_BITS ∧
    (checkStandardAsmapWithCost asmap).2.paddingChecks ≤ MAX_PADDING_BITS ∧
    (checkStandardAsmapWithCost asmap).2.peakJumpStack ≤ IPV6_BITS ∧
    (checkStandardAsmapWithCost asmap).2.workingBytes ≤ sanityWorkingBytes IPV6_BITS ∧
    sanityWorkingBytes IPV6_BITS = 1072 := by
  have ⟨h1, h2, h3, h4, _, h6, h7⟩ := checkStandardAsmapWithCost_spec asmap
  simp only [MAINNET_ASMAP_MAX_BYTES] at has
  refine ⟨h1, ?_, ?_, h4, h6, h7, rfl⟩
  · unfold MAINNET_ASMAP_MAX_BITS; omega
  · unfold MAINNET_ASMAP_MAX_BITS; omega

theorem getGroup_mainnet_5mib_bound (asmap : ByteArray) (a : NetAddr)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES)
    (hip6 : a.net = .ipv6 → a.bytes.size = IPV6_BYTES) :
    (getGroupWithCost asmap a).1 = getGroup asmap a ∧
    (getGroupWithCost asmap a).2.interpretCalls ≤ 1 ∧
    (getGroupWithCost asmap a).2.totalSteps ≤ MAINNET_ASMAP_MAX_BITS + GET_GROUP_CONST_STEPS ∧
    (getGroupWithCost asmap a).2.ipBitReads ≤ IPV6_BITS ∧
    (getGroupWithCost asmap a).1.length ≤ MAX_GROUP_OUTPUT_BYTES ∧
    (getGroupWithCost asmap a).1.length ≤ MAX_NETGROUP_OUTPUT_CAP ∧
    (getGroupWithCost asmap a).2.workingBytes ≤
      GET_MAPPED_AS_IP_BUF_BYTES + INTERPRET_WORKING_BYTES + MAX_GROUP_OUTPUT_BYTES ∧
    MAINNET_ASMAP_MAX_BITS + GET_GROUP_CONST_STEPS = 41943044 ∧
    GET_MAPPED_AS_IP_BUF_BYTES + INTERPRET_WORKING_BYTES + MAX_GROUP_OUTPUT_BYTES = 67 := by
  have ⟨h1, h2, _, _, h5, _, h7, h8, _, h10, h11⟩ := getGroupWithCost_spec asmap a
  have hipb := h11 hip6
  simp only [MAINNET_ASMAP_MAX_BYTES] at has
  simp only [GET_GROUP_CONST_STEPS] at h5
  refine ⟨h1, h2, ?_, hipb, h7, h8, h10, rfl, rfl⟩
  unfold MAINNET_ASMAP_MAX_BITS GET_GROUP_CONST_STEPS
  omega

theorem getGroup_interpretCalls_witness :
    ∃ asmap a, (getGroupWithCost asmap a).2.interpretCalls = 1 :=
  ⟨ByteArray.mk #[0], { net := .ipv4, bytes := ByteArray.mk #[8, 8, 8, 8] }, rfl⟩

private def jump01Bytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n (1 : UInt8))

private def zeroBytes (n : Nat) : ByteArray :=
  ByteArray.mk (Array.replicate n (0 : UInt8))

private theorem jump01Bytes_size (n : Nat) : (jump01Bytes n).size = n := by
  simp [jump01Bytes, ByteArray.size]

private theorem zeroBytes_size (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

private theorem getBitLE_jump01Bytes (n k r : Nat) (hk : k < n) (hr : r < 8) :
    getBitLE (jump01Bytes n) (8 * k + r) = decide (r = 0) := by
  unfold getBitLE jump01Bytes
  have hdiv : (8 * k + r) / 8 = k := by omega
  have hmod : (8 * k + r) % 8 = r := by omega
  have hsz : (ByteArray.mk (Array.replicate n (1 : UInt8))).size = n := by
    simp [ByteArray.size]
  have hlt : (8 * k + r) / 8 < (ByteArray.mk (Array.replicate n (1 : UInt8))).size := by
    rw [hdiv, hsz]; exact hk
  simp only [hlt, ↓reduceDIte]
  have hget : (ByteArray.mk (Array.replicate n (1 : UInt8)))[(8 * k + r) / 8] = (1 : UInt8) := by
    change (Array.replicate n (1 : UInt8))[(8 * k + r) / 8] = (1 : UInt8)
    simp
  rw [hget, hmod]
  match r, hr with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl

private theorem getBitBE_zeroBytes (m idx : Nat) :
    getBitBE (zeroBytes m) idx = false := by
  unfold getBitBE zeroBytes
  by_cases hlt : idx / 8 < (ByteArray.mk (Array.replicate m (0 : UInt8))).size
  · simp only [hlt, ↓reduceDIte]
    have hget : (ByteArray.mk (Array.replicate m (0 : UInt8)))[idx / 8] = (0 : UInt8) := by
      change (Array.replicate m (0 : UInt8))[idx / 8] = (0 : UInt8)
      simp
    rw [hget]
    simp
  · simp [hlt]

private theorem decodeTypeWithCost_jump01 (n k : Nat) (hk : k < n) :
    (decodeTypeWithCost (jump01Bytes n) (8 * k)).1 = some (.jump, 8 * k + 2) := by
  unfold decodeTypeWithCost typeBitSizes
  have hsz := jump01Bytes_size n
  have hb0 : getBitLE (jump01Bytes n) (8 * k) = true := by
    simpa using getBitLE_jump01Bytes n k 0 hk (by omega)
  have hb1 : getBitLE (jump01Bytes n) (8 * k + 1) = false := by
    simpa using getBitLE_jump01Bytes n k 1 hk (by omega)
  have hlt0 : 8 * k < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  have hlt1 : 8 * k + 1 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  simp [decodeBitsAuxWithCost, decodeMantissaWithCost, hlt0, hlt1, hb0, hb1, natToInstruction]

private theorem decodeJumpWithCost_jump01 (n k : Nat) (hk : k < n) :
    (decodeJumpWithCost (jump01Bytes n) (8 * k + 2)).1 = some (17, 8 * k + 8) := by
  unfold decodeJumpWithCost jumpBitSizes
  have hsz := jump01Bytes_size n
  have hb2 : getBitLE (jump01Bytes n) (8 * k + 2) = false := by
    simpa using getBitLE_jump01Bytes n k 2 hk (by omega)
  have hb3 : getBitLE (jump01Bytes n) (8 * k + 3) = false := by
    simpa using getBitLE_jump01Bytes n k 3 hk (by omega)
  have hb4 : getBitLE (jump01Bytes n) (8 * k + 4) = false := by
    simpa using getBitLE_jump01Bytes n k 4 hk (by omega)
  have hb5 : getBitLE (jump01Bytes n) (8 * k + 5) = false := by
    simpa using getBitLE_jump01Bytes n k 5 hk (by omega)
  have hb6 : getBitLE (jump01Bytes n) (8 * k + 6) = false := by
    simpa using getBitLE_jump01Bytes n k 6 hk (by omega)
  have hb7 : getBitLE (jump01Bytes n) (8 * k + 7) = false := by
    simpa using getBitLE_jump01Bytes n k 7 hk (by omega)
  have hlt2 : 8 * k + 2 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  have hlt3 : 8 * k + 3 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  have hlt4 : 8 * k + 4 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  have hlt5 : 8 * k + 5 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  have hlt6 : 8 * k + 6 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  have hlt7 : 8 * k + 7 < (jump01Bytes n).size * 8 := by rw [hsz]; omega
  simp [decodeBitsAuxWithCost, decodeMantissaWithCost,
    hlt2, hlt3, hlt4, hlt5, hlt6, hlt7, hb2, hb3, hb4, hb5, hb6, hb7]

private theorem interpretLoopWithCost_jump01_ipBitReads (m : Nat) :
    ∀ (d k : Nat),
      k + d = m * 8 →
      (interpretLoopWithCost (jump01Bytes (m * 8 + 4)) (zeroBytes m) (8 * k) k 0).2.ipBitReads = d := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hszA := jump01Bytes_size (m * 8 + 4)
    have hszI := zeroBytes_size m
    have hklt : k < m * 8 + 4 := by omega
    have hltPos : 8 * k < (jump01Bytes (m * 8 + 4)).size * 8 := by rw [hszA]; omega
    have hdt := decodeTypeWithCost_jump01 (m * 8 + 4) k hklt
    have hdj := decodeJumpWithCost_jump01 (m * 8 + 4) k hklt
    rw [interpretLoopWithCost.eq_def]
    simp only [hltPos, ↓reduceIte]
    rcases ht : decodeTypeWithCost (jump01Bytes (m * 8 + 4)) (8 * k) with ⟨tOpt, r1⟩
    rw [ht] at hdt; dsimp only at hdt; subst hdt
    dsimp only
    rcases hj : decodeJumpWithCost (jump01Bytes (m * 8 + 4)) (8 * k + 2) with ⟨jOpt, r2⟩
    rw [hj] at hdj; dsimp only at hdj; subst hdj
    dsimp only
    have hipeq : (k == (zeroBytes m).size * 8) = true := by rw [hszI]; simp [show k = m * 8 by omega]
    simp [hipeq]
  | succ d' ih =>
    intro k hk
    have hszA := jump01Bytes_size (m * 8 + 4)
    have hszI := zeroBytes_size m
    have hklt : k < m * 8 + 4 := by omega
    have hltPos : 8 * k < (jump01Bytes (m * 8 + 4)).size * 8 := by rw [hszA]; omega
    have hdt := decodeTypeWithCost_jump01 (m * 8 + 4) k hklt
    have hdj := decodeJumpWithCost_jump01 (m * 8 + 4) k hklt
    rw [interpretLoopWithCost.eq_def]
    simp only [hltPos, ↓reduceIte]
    rcases ht : decodeTypeWithCost (jump01Bytes (m * 8 + 4)) (8 * k) with ⟨tOpt, r1⟩
    rw [ht] at hdt; dsimp only at hdt; subst hdt
    dsimp only
    rcases hj : decodeJumpWithCost (jump01Bytes (m * 8 + 4)) (8 * k + 2) with ⟨jOpt, r2⟩
    rw [hj] at hdj; dsimp only at hdj; subst hdj
    dsimp only
    have hipne : (k == (zeroBytes m).size * 8) = false := by
      rw [hszI]; exact beq_false_of_ne (by omega)
    have hjnot : ¬ (17 ≥ (jump01Bytes (m * 8 + 4)).size * 8 - (8 * k + 8)) := by
      rw [hszA]; omega
    have hbit : getBitBE (zeroBytes m) k = false := getBitBE_zeroBytes m k
    have hstep : 8 * k < 8 * k + 8 := by omega
    simp only [hipne, Bool.false_eq_true, ↓reduceIte, hjnot, hbit, hstep]
    have hrec := ih (k + 1) (by omega)
    have hrew : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [hrew] at hrec
    omega

theorem interpret_ipv6_ipBitReads_witness :
    ∃ asmap ip, (asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ ip.size = IPV6_BYTES) ∧
      (interpretWithCost asmap ip).2.ipBitReads = IPV6_BITS := by
  refine ⟨jump01Bytes (IPV6_BYTES * 8 + 4), zeroBytes IPV6_BYTES, ?_, ?_⟩
  · constructor
    · rw [jump01Bytes_size]; decide
    · rw [zeroBytes_size]
  · unfold interpretWithCost
    have h := interpretLoopWithCost_jump01_ipBitReads IPV6_BYTES (IPV6_BYTES * 8) 0 (by simp)
    simpa [IPV6_BYTES, IPV6_BITS] using h

theorem interpret_ipv4_ipBitReads_witness :
    ∃ asmap ip, (asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ ip.size = IPV4_BYTES) ∧
      (interpretWithCost asmap ip).2.ipBitReads = IPV4_BITS := by
  refine ⟨jump01Bytes (IPV4_BYTES * 8 + 4), zeroBytes IPV4_BYTES, ?_, ?_⟩
  · constructor
    · rw [jump01Bytes_size]; decide
    · rw [zeroBytes_size]
  · unfold interpretWithCost
    have h := interpretLoopWithCost_jump01_ipBitReads IPV4_BYTES (IPV4_BYTES * 8) 0 (by simp)
    simpa [IPV4_BYTES, IPV4_BITS] using h

theorem interpret_working_bytes_eq (asmap ip : ByteArray) :
    (interpretWithCost asmap ip).2.workingBytes = INTERPRET_WORKING_BYTES :=
  (interpretWithCost_spec asmap ip).2.2.2.2.1

theorem interpret_heap_bytes_eq (asmap ip : ByteArray) :
    (interpretWithCost asmap ip).2.heapBytes = INTERPRET_HEAP_BYTES :=
  (interpretWithCost_spec asmap ip).2.2.2.2.2

theorem getGroup_interpretCalls_le (asmap : ByteArray) (a : NetAddr) :
    (getGroupWithCost asmap a).2.interpretCalls ≤ 1 :=
  (getGroupWithCost_spec asmap a).2.1

theorem getGroup_length_le_max_output (asmap : ByteArray) (a : NetAddr) :
    (getGroup asmap a).length ≤ MAX_GROUP_OUTPUT_BYTES :=
  (getGroup_length_bound asmap a).2.1

theorem getGroup_length_le_output_cap (asmap : ByteArray) (a : NetAddr) :
    (getGroup asmap a).length ≤ MAX_NETGROUP_OUTPUT_CAP :=
  (getGroup_length_bound asmap a).2.2

theorem interpret_ipv6_mainnet_ipBitReads_le (asmap ip : ByteArray)
    (h : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ ip.size = IPV6_BYTES) :
    (interpretWithCost asmap ip).2.ipBitReads ≤ IPV6_BITS :=
  (interpret_ipv6_mainnet_bound asmap ip h.1 h.2).2.2.2.1

theorem interpret_ipv4_mainnet_ipBitReads_le (asmap ip : ByteArray)
    (h : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ ip.size = IPV4_BYTES) :
    (interpretWithCost asmap ip).2.ipBitReads ≤ IPV4_BITS :=
  (interpret_ipv4_mainnet_bound asmap ip h.1 h.2).2.2.2.1

theorem interpret_ipv6_mainnet_steps_le (asmap ip : ByteArray)
    (h : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ ip.size = IPV6_BYTES) :
    (interpretWithCost asmap ip).2.steps ≤ MAINNET_ASMAP_MAX_BITS :=
  (interpret_ipv6_mainnet_bound asmap ip h.1 h.2).2.1

theorem interpret_40m_bit_asmap_steps_le (asmap ip : ByteArray)
    (h : asmap.size ≤ STANDARD_40M_ASMAP_BYTES ∧ ip.size = IPV6_BYTES) :
    (interpretWithCost asmap ip).2.steps ≤ STANDARD_40M_ASMAP_BITS :=
  (interpret_40m_bit_asmap_bound asmap ip h.1 h.2).2.1

theorem sanityCheck_mainnet_5mib_steps_le (asmap : ByteArray)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES) :
    (checkStandardAsmapWithCost asmap).2.steps ≤ MAINNET_ASMAP_MAX_BITS :=
  (sanityCheck_mainnet_5mib_bound asmap has).2.1

theorem sanityCheck_mainnet_5mib_jumpStack_le (asmap : ByteArray)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES) :
    (checkStandardAsmapWithCost asmap).2.peakJumpStack ≤ IPV6_BITS :=
  (sanityCheck_mainnet_5mib_bound asmap has).2.2.2.2.1

theorem sanityCheck_mainnet_5mib_workingBytes_le (asmap : ByteArray)
    (has : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES) :
    (checkStandardAsmapWithCost asmap).2.workingBytes ≤ sanityWorkingBytes IPV6_BITS :=
  (sanityCheck_mainnet_5mib_bound asmap has).2.2.2.2.2.1

theorem getGroup_mainnet_5mib_steps_le (asmap : ByteArray) (a : NetAddr)
    (h : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ (a.net = .ipv6 → a.bytes.size = IPV6_BYTES)) :
    (getGroupWithCost asmap a).2.totalSteps ≤ MAINNET_ASMAP_MAX_BITS + GET_GROUP_CONST_STEPS :=
  (getGroup_mainnet_5mib_bound asmap a h.1 h.2).2.2.1

theorem getGroup_mainnet_5mib_workingBytes_le (asmap : ByteArray) (a : NetAddr)
    (h : asmap.size ≤ MAINNET_ASMAP_MAX_BYTES ∧ (a.net = .ipv6 → a.bytes.size = IPV6_BYTES)) :
    (getGroupWithCost asmap a).2.workingBytes ≤
      GET_MAPPED_AS_IP_BUF_BYTES + INTERPRET_WORKING_BYTES + MAX_GROUP_OUTPUT_BYTES :=
  (getGroup_mainnet_5mib_bound asmap a h.1 h.2).2.2.2.2.2.2.1

end Asmap
