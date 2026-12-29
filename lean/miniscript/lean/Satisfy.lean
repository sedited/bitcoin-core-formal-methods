import Types
import Parse

open Miniscript

namespace Miniscript

inductive Availability where
  | no
  | yes
  | maybe
  deriving Repr, DecidableEq, Inhabited

structure InputStack where
  available : Availability
  hasSig : Bool
  malleable : Bool
  nonCanon : Bool
  size : Nat
  stack : List (List UInt8)
  deriving Repr, DecidableEq, Inhabited

def InputStack.empty : InputStack :=
  ⟨.yes, false, false, false, 0, []⟩

def InputStack.single (elem : List UInt8) : InputStack :=
  ⟨.yes, false, false, false, elem.length + 1, [elem]⟩

def InputStack.invalid : InputStack :=
  ⟨.no, false, false, false, 0, []⟩

def InputStack.zero : InputStack :=
  InputStack.single []

def InputStack.zero32 : InputStack :=
  { InputStack.single (List.replicate 32 0) with malleable := true }

def InputStack.one : InputStack :=
  InputStack.single [1]

def InputStack.setAvailable (s : InputStack) (av : Availability) : InputStack :=
  match av with
  | .no => ⟨.no, false, false, false, 0, []⟩
  | _ => { s with available := av }

def InputStack.setWithSig (s : InputStack) : InputStack :=
  { s with hasSig := true }

def InputStack.setNonCanon (s : InputStack) : InputStack :=
  { s with nonCanon := true }

def InputStack.setMalleable (s : InputStack) (x : Bool := true) : InputStack :=
  { s with malleable := x }

def InputStack.add (a b : InputStack) : InputStack :=
  if a.available == .no || b.available == .no then
    InputStack.invalid
  else
    let av := if a.available == .maybe || b.available == .maybe then Availability.maybe else Availability.yes
    ⟨av, a.hasSig || b.hasSig, a.malleable || b.malleable, a.nonCanon || b.nonCanon,
     a.size + b.size, a.stack ++ b.stack⟩

def InputStack.or (a b : InputStack) : InputStack :=
  if a.available == .no then b
  else if b.available == .no then a
  else if !a.hasSig && b.hasSig then a
  else if !b.hasSig && a.hasSig then b
  else if !a.hasSig && !b.hasSig then
    let a' := { a with malleable := true }
    let b' := { b with malleable := true }
    if a'.available == .yes && b'.available == .yes then
      if a'.size ≤ b'.size then a' else b'
    else if a'.available == .maybe && b'.available == .maybe then
      if a'.size ≥ b'.size then a' else b'
    else if a'.available == .yes then a'
    else b'
  else
    if b.malleable && !a.malleable then a
    else if a.malleable && !b.malleable then b
    else if a.available == .yes && b.available == .yes then
      if a.size ≤ b.size then a else b
    else if a.available == .maybe && b.available == .maybe then
      if a.size ≥ b.size then a else b
    else if a.available == .yes then a
    else b

structure InputResult where
  nsat : InputStack
  sat : InputStack
  deriving Repr, DecidableEq, Inhabited

structure SatCtx where
  ctx : MsContext
  sign : UInt8 → Availability × List UInt8
  checkOlder : UInt32 → Bool
  checkAfter : UInt32 → Bool
  satSha256 : List UInt8 → Availability × List UInt8
  satRipemd160 : List UInt8 → Availability × List UInt8
  satHash256 : List UInt8 → Availability × List UInt8
  satHash160 : List UInt8 → Availability × List UInt8

def dpStepAddLoop (sats : Array InputStack) (nsat sat : InputStack)
    (j : Nat) (acc : Array InputStack) : Array InputStack :=
  if j < sats.size then
    let a := (sats.getD j InputStack.invalid).add nsat
    let b := (sats.getD (j - 1) InputStack.invalid).add sat
    dpStepAddLoop sats nsat sat (j + 1) (acc.push (a.or b))
  else
    acc.push ((sats.getD (sats.size - 1) InputStack.invalid).add sat)
termination_by sats.size - j

def dpStepAdd (sats : Array InputStack) (nsat sat : InputStack) : Array InputStack :=
  let acc := (Array.mkEmpty (sats.size + 1)).push ((sats.getD 0 InputStack.invalid).add nsat)
  dpStepAddLoop sats nsat sat 1 acc

def dpStepKeepLoop (sats : Array InputStack) (sat : InputStack)
    (j : Nat) (acc : Array InputStack) : Array InputStack :=
  if j < sats.size then
    let a := sats.getD j InputStack.invalid
    let b := (sats.getD (j - 1) InputStack.invalid).add sat
    dpStepKeepLoop sats sat (j + 1) (acc.push (a.or b))
  else
    acc.push ((sats.getD (sats.size - 1) InputStack.invalid).add sat)
termination_by sats.size - j

def dpStepKeep (sats : Array InputStack) (sat : InputStack) : Array InputStack :=
  let acc := (Array.mkEmpty (sats.size + 1)).push (sats.getD 0 InputStack.invalid)
  dpStepKeepLoop sats sat 1 acc

def multiALoop (sctx : SatCtx) : List UInt8 → Array InputStack → Array InputStack
  | [], sats => sats
  | key :: rest, sats =>
    let (av, sig) := sctx.sign key
    let sat := ((InputStack.single sig).setWithSig).setAvailable av
    multiALoop sctx rest (dpStepAdd sats InputStack.zero sat)

def multiLoop (sctx : SatCtx) : List UInt8 → Array InputStack → Array InputStack
  | [], sats => sats
  | key :: rest, sats =>
    let (av, sig) := sctx.sign key
    let sat := ((InputStack.single sig).setWithSig).setAvailable av
    multiLoop sctx rest (dpStepKeep sats sat)

def multiNsat : Nat → InputStack → InputStack
  | 0, acc => acc
  | n + 1, acc => multiNsat n (acc.add InputStack.zero)

def threshSatLoop : List InputResult → Array InputStack → Array InputStack
  | [], sats => sats
  | res :: rest, sats =>
    threshSatLoop rest (dpStepAdd sats res.nsat res.sat)

def threshNsatLoop (sats : Array InputStack) (k : Nat) (i : Nat) (acc : InputStack) : InputStack :=
  if i < sats.size then
    let s0 := sats.getD i InputStack.invalid
    let s := if i != 0 && i != k then (s0.setMalleable true).setNonCanon else s0
    let acc' := if i != k then acc.or s else acc
    threshNsatLoop sats k (i + 1) acc'
  else
    acc
termination_by sats.size - i

mutual
def produceInput : Node → SatCtx → InputResult
  | .mk frag k keys data subs _, sctx =>
    let subres := produceInputList subs sctx
    let r0 := subres.getD 0 ⟨InputStack.invalid, InputStack.invalid⟩
    let r1 := subres.getD 1 ⟨InputStack.invalid, InputStack.invalid⟩
    let r2 := subres.getD 2 ⟨InputStack.invalid, InputStack.invalid⟩
    match frag with
    | .pkK =>
      let (av, sig) := sctx.sign (keys.getD 0 0)
      ⟨InputStack.zero, ((InputStack.single sig).setWithSig).setAvailable av⟩
    | .pkH =>
      let key := keys.getD 0 0
      let pkBytes := toPKBytes sctx.ctx key
      let (av, sig) := sctx.sign key
      ⟨InputStack.zero.add (InputStack.single pkBytes),
       (((InputStack.single sig).setWithSig).add (InputStack.single pkBytes)).setAvailable av⟩
    | .multiA =>
      let sats := multiALoop sctx keys.reverse #[InputStack.empty]
      ⟨sats.getD 0 InputStack.invalid, sats.getD k.toNat InputStack.invalid⟩
    | .multi =>
      let sats := multiLoop sctx keys #[InputStack.zero]
      let nsat := multiNsat k.toNat InputStack.zero
      ⟨nsat, sats.getD k.toNat InputStack.invalid⟩
    | .thresh =>
      let sats := threshSatLoop subres.reverse #[InputStack.empty]
      let nsat := threshNsatLoop sats k.toNat 0 InputStack.invalid
      ⟨nsat, sats.getD k.toNat InputStack.invalid⟩
    | .older =>
      ⟨InputStack.invalid, if sctx.checkOlder k then InputStack.empty else InputStack.invalid⟩
    | .after =>
      ⟨InputStack.invalid, if sctx.checkAfter k then InputStack.empty else InputStack.invalid⟩
    | .sha256 =>
      let (av, pre) := sctx.satSha256 data
      ⟨InputStack.zero32, (InputStack.single pre).setAvailable av⟩
    | .ripemd160 =>
      let (av, pre) := sctx.satRipemd160 data
      ⟨InputStack.zero32, (InputStack.single pre).setAvailable av⟩
    | .hash256 =>
      let (av, pre) := sctx.satHash256 data
      ⟨InputStack.zero32, (InputStack.single pre).setAvailable av⟩
    | .hash160 =>
      let (av, pre) := sctx.satHash160 data
      ⟨InputStack.zero32, (InputStack.single pre).setAvailable av⟩
    | .andV =>
      ⟨(r1.nsat.add r0.sat).setNonCanon, r1.sat.add r0.sat⟩
    | .andB =>
      let d := ((r1.nsat.add r0.nsat).or (((r1.sat.add r0.nsat).setMalleable true).setNonCanon)).or
               (((r1.nsat.add r0.sat).setMalleable true).setNonCanon)
      ⟨d, r1.sat.add r0.sat⟩
    | .orB =>
      let s := ((r1.nsat.add r0.sat).or (r1.sat.add r0.nsat)).or
               (((r1.sat.add r0.sat).setMalleable true).setNonCanon)
      ⟨r1.nsat.add r0.nsat, s⟩
    | .orC =>
      ⟨InputStack.invalid, r0.sat.or (r1.sat.add r0.nsat)⟩
    | .orD =>
      ⟨r1.nsat.add r0.nsat, r0.sat.or (r1.sat.add r0.nsat)⟩
    | .orI =>
      ⟨(r0.nsat.add InputStack.one).or (r1.nsat.add InputStack.zero),
       (r0.sat.add InputStack.one).or (r1.sat.add InputStack.zero)⟩
    | .andOr =>
      ⟨((r1.nsat.add r0.sat).setNonCanon).or (r2.nsat.add r0.nsat),
       (r1.sat.add r0.sat).or (r2.sat.add r0.nsat)⟩
    | .wrapA | .wrapS | .wrapC | .wrapN => r0
    | .wrapD => ⟨InputStack.zero, r0.sat.add InputStack.one⟩
    | .wrapJ =>
      ⟨InputStack.zero.setMalleable (r0.nsat.available != .no && !r0.nsat.hasSig), r0.sat⟩
    | .wrapV => ⟨InputStack.invalid, r0.sat⟩
    | .just0 => ⟨InputStack.empty, InputStack.invalid⟩
    | .just1 => ⟨InputStack.invalid, InputStack.empty⟩

def produceInputList : List Node → SatCtx → List InputResult
  | [], _ => []
  | s :: ss, sctx => produceInput s sctx :: produceInputList ss sctx
end

def satisfy (n : Node) (sctx : SatCtx) (nonMalleable : Bool := true) : Availability × List (List UInt8) :=
  let ret := produceInput n sctx
  if nonMalleable && (ret.sat.malleable || !ret.sat.hasSig) then
    (.no, [])
  else
    (ret.sat.available, ret.sat.stack)

theorem inputStack_add_invalid_left (b : InputStack) :
    InputStack.add InputStack.invalid b = InputStack.invalid := by
  unfold InputStack.add InputStack.invalid
  rfl

theorem inputStack_add_invalid_right (a : InputStack) :
    InputStack.add a InputStack.invalid = InputStack.invalid := by
  cases a with
  | mk av hs mal nc sz st =>
    unfold InputStack.add InputStack.invalid
    cases av <;> rfl

theorem inputStack_or_invalid_left (b : InputStack) :
    InputStack.or InputStack.invalid b = b := by
  unfold InputStack.or InputStack.invalid
  rfl

theorem inputStack_or_invalid_right (a : InputStack) (ha : a.available ≠ .no) :
    InputStack.or a InputStack.invalid = a := by
  cases a with
  | mk av hs mal nc sz st =>
    dsimp only at ha
    unfold InputStack.or InputStack.invalid
    cases av
    · exact absurd rfl ha
    · rfl
    · rfl

theorem inputStack_or_no_sig_malleable (a b : InputStack)
    (ha : a.available ≠ .no) (hb : b.available ≠ .no)
    (hsa : a.hasSig = false) (hsb : b.hasSig = false) :
    (InputStack.or a b).malleable = true := by
  cases a with
  | mk ava hsa mala nca sza sta =>
    cases b with
    | mk avb hsb malb ncb szb stb =>
      dsimp only at ha hb hsa hsb
      subst hsa hsb
      unfold InputStack.or
      cases ava <;> cases avb <;> simp_all <;> split <;> rfl

theorem inputStack_or_preserves_nonmalleable_sig (a b : InputStack)
    (ha : a.available ≠ .no) (hb : b.available ≠ .no)
    (hsa : a.hasSig = true) (hsb : b.hasSig = true)
    (hnm : a.malleable = false ∨ b.malleable = false) :
    (InputStack.or a b).malleable = false := by
  cases a with
  | mk ava hsa mala nca sza sta =>
    cases b with
    | mk avb hsb malb ncb szb stb =>
      dsimp only at ha hb hsa hsb hnm
      subst hsa hsb
      unfold InputStack.or
      cases ava <;> cases avb <;> simp_all
      all_goals
        cases mala <;> cases malb <;> simp_all
        try (split <;> rfl)

theorem satisfy_nonmalleable_sound (n : Node) (sctx : SatCtx)
    (h : (satisfy n sctx true).1 ≠ .no) :
    (produceInput n sctx).sat.malleable = false ∧ (produceInput n sctx).sat.hasSig = true := by
  unfold satisfy at h
  dsimp only at h
  cases hm : (produceInput n sctx).sat.malleable <;> cases hs : (produceInput n sctx).sat.hasSig <;> simp_all

def stackWireSize : List (List UInt8) → Nat
  | [] => 0
  | e :: es => e.length + 1 + stackWireSize es

theorem stackWireSize_append (a b : List (List UInt8)) :
    stackWireSize (a ++ b) = stackWireSize a + stackWireSize b := by
  induction a with
  | nil => simp [stackWireSize]
  | cons x xs ih =>
    simp only [List.cons_append, stackWireSize, ih]
    omega

def InputStack.WellSized (s : InputStack) : Prop :=
  s.size = stackWireSize s.stack ∧
  (s.available = .no → s.stack = [] ∧ s.hasSig = false ∧ s.size = 0)

theorem InputStack.wellSized_empty : InputStack.empty.WellSized :=
  ⟨rfl, fun h => nomatch h⟩

theorem InputStack.wellSized_invalid : InputStack.invalid.WellSized :=
  ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem InputStack.wellSized_single (elem : List UInt8) : (InputStack.single elem).WellSized :=
  ⟨by simp [InputStack.single, stackWireSize], fun h => nomatch h⟩

theorem InputStack.wellSized_zero : InputStack.zero.WellSized :=
  InputStack.wellSized_single []

theorem InputStack.wellSized_zero32 : InputStack.zero32.WellSized :=
  ⟨by simp [InputStack.zero32, InputStack.single, stackWireSize], fun h => nomatch h⟩

theorem InputStack.wellSized_one : InputStack.one.WellSized :=
  InputStack.wellSized_single [1]

theorem InputStack.wellSized_setAvailable (s : InputStack) (av : Availability)
    (hs : s.WellSized) : (s.setAvailable av).WellSized := by
  cases av with
  | no => exact InputStack.wellSized_invalid
  | yes => exact ⟨hs.1, fun h => nomatch h⟩
  | maybe => exact ⟨hs.1, fun h => nomatch h⟩

theorem InputStack.wellSized_setWithSig (s : InputStack) (hs : s.WellSized)
    (hav : s.available ≠ .no) : (s.setWithSig).WellSized :=
  ⟨hs.1, fun h => absurd h hav⟩

theorem InputStack.wellSized_setNonCanon (s : InputStack) (hs : s.WellSized) :
    (s.setNonCanon).WellSized :=
  ⟨hs.1, hs.2⟩

theorem InputStack.wellSized_setMalleable (s : InputStack) (x : Bool) (hs : s.WellSized) :
    (s.setMalleable x).WellSized :=
  ⟨hs.1, hs.2⟩

theorem InputStack.wellSized_add (a b : InputStack) (ha : a.WellSized) (hb : b.WellSized) :
    (a.add b).WellSized := by
  unfold InputStack.add
  split
  · exact InputStack.wellSized_invalid
  · refine ⟨?_, ?_⟩
    · dsimp only
      rw [stackWireSize_append, ha.1, hb.1]
    · intro h
      split at h <;> cases h

theorem InputStack.wellSized_or (a b : InputStack) (ha : a.WellSized) (hb : b.WellSized) :
    (a.or b).WellSized := by
  unfold InputStack.or
  repeat' first
    | exact ha
    | exact hb
    | exact ⟨ha.1, ha.2⟩
    | exact ⟨hb.1, hb.2⟩
    | dsimp only
    | split

theorem array_getD_push_lt {α : Type} (arr : Array α) (x d : α) {i : Nat} (hi : i < arr.size) :
    (arr.push x).getD i d = arr.getD i d := by
  have h1 : i < (arr.push x).size := by simp; omega
  simp only [Array.getD, h1, hi, ↓reduceDIte]
  exact Array.getElem_push_lt hi

theorem array_getD_push_eq {α : Type} (arr : Array α) (x d : α) :
    (arr.push x).getD arr.size d = x := by
  have h1 : arr.size < (arr.push x).size := by simp
  simp only [Array.getD, h1, ↓reduceDIte]
  exact Array.getElem_push_eq

theorem array_getD_push_eq' {α : Type} (arr : Array α) (x d : α) {i : Nat} (hi : i = arr.size) :
    (arr.push x).getD i d = x := by
  subst hi
  exact array_getD_push_eq arr x d

theorem array_getInternal_eq_getD {α : Type} (arr : Array α) (d : α) {i : Nat} (h : i < arr.size) :
    arr.getInternal i h = arr.getD i d := by
  simp [Array.getD, h]

theorem push_wellSized (arr : Array InputStack) (x : InputStack)
    (ha : ∀ i, (arr.getD i InputStack.invalid).WellSized) (hx : x.WellSized) :
    ∀ i, ((arr.push x).getD i InputStack.invalid).WellSized := by
  intro i
  by_cases hlt : i < arr.size
  · rw [array_getD_push_lt arr x InputStack.invalid hlt]
    exact ha i
  · by_cases heq : i = arr.size
    · subst heq
      rw [array_getD_push_eq]
      exact hx
    · have hgt : ¬ i < (arr.push x).size := by simp; omega
      simp only [Array.getD, hgt, ↓reduceDIte]
      exact InputStack.wellSized_invalid

theorem dpStepAddLoop_wellSized (sats : Array InputStack) (nsat sat : InputStack)
    (j : Nat) (acc : Array InputStack)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized)
    (hn : nsat.WellSized) (hs : sat.WellSized)
    (hacc : ∀ i, (acc.getD i InputStack.invalid).WellSized) :
    ∀ i, ((dpStepAddLoop sats nsat sat j acc).getD i InputStack.invalid).WellSized := by
  unfold dpStepAddLoop
  split
  · rename_i hlt
    apply dpStepAddLoop_wellSized sats nsat sat (j + 1) _ hsats hn hs
    rw [array_getInternal_eq_getD sats InputStack.invalid hlt]
    exact push_wellSized acc _ hacc
      (InputStack.wellSized_or _ _
        (InputStack.wellSized_add _ _ (hsats j) hn)
        (InputStack.wellSized_add _ _ (hsats (j - 1)) hs))
  · exact push_wellSized acc _ hacc (InputStack.wellSized_add _ _ (hsats (sats.size - 1)) hs)
termination_by sats.size - j

theorem dpStepAdd_wellSized (sats : Array InputStack) (nsat sat : InputStack)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized)
    (hn : nsat.WellSized) (hs : sat.WellSized) :
    ∀ i, ((dpStepAdd sats nsat sat).getD i InputStack.invalid).WellSized := by
  unfold dpStepAdd
  apply dpStepAddLoop_wellSized sats nsat sat 1 _ hsats hn hs
  exact push_wellSized _ _ (fun _ => by simp [Array.getD]; exact InputStack.wellSized_invalid)
    (InputStack.wellSized_add _ _ (hsats 0) hn)

theorem dpStepKeepLoop_wellSized (sats : Array InputStack) (sat : InputStack)
    (j : Nat) (acc : Array InputStack)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized)
    (hs : sat.WellSized)
    (hacc : ∀ i, (acc.getD i InputStack.invalid).WellSized) :
    ∀ i, ((dpStepKeepLoop sats sat j acc).getD i InputStack.invalid).WellSized := by
  unfold dpStepKeepLoop
  split
  · rename_i hlt
    apply dpStepKeepLoop_wellSized sats sat (j + 1) _ hsats hs
    rw [array_getInternal_eq_getD sats InputStack.invalid hlt]
    exact push_wellSized acc _ hacc
      (InputStack.wellSized_or _ _ (hsats j)
        (InputStack.wellSized_add _ _ (hsats (j - 1)) hs))
  · exact push_wellSized acc _ hacc (InputStack.wellSized_add _ _ (hsats (sats.size - 1)) hs)
termination_by sats.size - j

theorem dpStepKeep_wellSized (sats : Array InputStack) (sat : InputStack)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized)
    (hs : sat.WellSized) :
    ∀ i, ((dpStepKeep sats sat).getD i InputStack.invalid).WellSized := by
  unfold dpStepKeep
  apply dpStepKeepLoop_wellSized sats sat 1 _ hsats hs
  exact push_wellSized _ _ (fun _ => by simp [Array.getD]; exact InputStack.wellSized_invalid) (hsats 0)

theorem multiALoop_wellSized (sctx : SatCtx) (ks : List UInt8) (sats : Array InputStack)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized) :
    ∀ i, ((multiALoop sctx ks sats).getD i InputStack.invalid).WellSized := by
  induction ks generalizing sats with
  | nil => exact hsats
  | cons key rest ih =>
    unfold multiALoop
    apply ih
    exact dpStepAdd_wellSized sats InputStack.zero _ hsats InputStack.wellSized_zero
      (InputStack.wellSized_setAvailable _ _
        (InputStack.wellSized_setWithSig _ (InputStack.wellSized_single _) (fun h => nomatch h)))

theorem multiLoop_wellSized (sctx : SatCtx) (ks : List UInt8) (sats : Array InputStack)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized) :
    ∀ i, ((multiLoop sctx ks sats).getD i InputStack.invalid).WellSized := by
  induction ks generalizing sats with
  | nil => exact hsats
  | cons key rest ih =>
    unfold multiLoop
    apply ih
    exact dpStepKeep_wellSized sats _ hsats
      (InputStack.wellSized_setAvailable _ _
        (InputStack.wellSized_setWithSig _ (InputStack.wellSized_single _) (fun h => nomatch h)))

theorem multiNsat_wellSized (n : Nat) (acc : InputStack) (hacc : acc.WellSized) :
    (multiNsat n acc).WellSized := by
  induction n generalizing acc with
  | zero => exact hacc
  | succ m ih => exact ih _ (InputStack.wellSized_add _ _ hacc InputStack.wellSized_zero)

theorem threshSatLoop_wellSized (rs : List InputResult) (sats : Array InputStack)
    (hrs : ∀ r ∈ rs, r.sat.WellSized ∧ r.nsat.WellSized)
    (hsats : ∀ i, (sats.getD i InputStack.invalid).WellSized) :
    ∀ i, ((threshSatLoop rs sats).getD i InputStack.invalid).WellSized := by
  induction rs generalizing sats with
  | nil => exact hsats
  | cons r rest ih =>
    unfold threshSatLoop
    have hr := hrs r (List.Mem.head _)
    exact ih _ (fun x hx => hrs x (List.Mem.tail _ hx))
      (dpStepAdd_wellSized sats r.nsat r.sat hsats hr.2 hr.1)

theorem threshNsatLoop_wellSized (sats : Array InputStack) (k i : Nat) (acc : InputStack)
    (hsats : ∀ j, (sats.getD j InputStack.invalid).WellSized)
    (hacc : acc.WellSized) :
    (threshNsatLoop sats k i acc).WellSized := by
  unfold threshNsatLoop
  split
  · rename_i hlt
    apply threshNsatLoop_wellSized sats k (i + 1) _ hsats
    have hsi : (sats.getInternal i hlt).WellSized := by
      rw [array_getInternal_eq_getD sats InputStack.invalid hlt]
      exact hsats i
    have hs : (if (i != 0 && i != k) = true then
        ((sats.getInternal i hlt).setMalleable true).setNonCanon
      else sats.getInternal i hlt).WellSized := by
      split
      · exact InputStack.wellSized_setNonCanon _ (InputStack.wellSized_setMalleable _ true hsi)
      · exact hsi
    split
    · exact InputStack.wellSized_or _ _ hacc hs
    · exact hacc
  · exact hacc
termination_by sats.size - i

theorem produceInputList_mem_wellSized (subs : List Node) (sctx : SatCtx)
    (hsub : ∀ s ∈ subs, (produceInput s sctx).sat.WellSized ∧ (produceInput s sctx).nsat.WellSized) :
    ∀ r ∈ produceInputList subs sctx, r.sat.WellSized ∧ r.nsat.WellSized := by
  induction subs with
  | nil => intro r hr; simp [produceInputList] at hr
  | cons s ss ih =>
    intro r hr
    simp only [produceInputList, List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact hsub s (List.Mem.head _)
    · exact ih (fun x hx => hsub x (List.Mem.tail _ hx)) r hmem

theorem getD_produceInputList_wellSized (subs : List Node) (sctx : SatCtx)
    (hsub : ∀ s ∈ subs, (produceInput s sctx).sat.WellSized ∧ (produceInput s sctx).nsat.WellSized)
    (i : Nat) :
    ((produceInputList subs sctx).getD i ⟨InputStack.invalid, InputStack.invalid⟩).sat.WellSized ∧
    ((produceInputList subs sctx).getD i ⟨InputStack.invalid, InputStack.invalid⟩).nsat.WellSized := by
  induction subs generalizing i with
  | nil => exact ⟨InputStack.wellSized_invalid, InputStack.wellSized_invalid⟩
  | cons s ss ih =>
    cases i with
    | zero =>
      simp only [produceInputList, List.getD_cons_zero]
      exact hsub s (List.Mem.head _)
    | succ j =>
      simp only [produceInputList, List.getD_cons_succ]
      exact ih (fun x hx => hsub x (List.Mem.tail _ hx)) j

theorem produceInput_wellSized (n : Node) (sctx : SatCtx) :
    (produceInput n sctx).sat.WellSized ∧ (produceInput n sctx).nsat.WellSized := by
  cases n with
  | mk frag k keys data subs ctx =>
    have hsub : ∀ s ∈ subs, (produceInput s sctx).sat.WellSized ∧ (produceInput s sctx).nsat.WellSized := by
      intro s hs
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hs
        simp [Node.mk.sizeOf_spec]
        omega
      exact produceInput_wellSized s sctx
    have hr0 := getD_produceInputList_wellSized subs sctx hsub 0
    have hr1 := getD_produceInputList_wellSized subs sctx hsub 1
    have hr2 := getD_produceInputList_wellSized subs sctx hsub 2
    have hinitEmpty : ∀ i, (#[InputStack.empty].getD i InputStack.invalid).WellSized := by
      intro i
      cases i with
      | zero => exact InputStack.wellSized_empty
      | succ _ => simp [Array.getD]; exact InputStack.wellSized_invalid
    have hinitZero : ∀ i, (#[InputStack.zero].getD i InputStack.invalid).WellSized := by
      intro i
      cases i with
      | zero => exact InputStack.wellSized_zero
      | succ _ => simp [Array.getD]; exact InputStack.wellSized_invalid
    unfold produceInput
    cases frag with
    | pkK =>
      exact ⟨InputStack.wellSized_setAvailable _ _
        (InputStack.wellSized_setWithSig _ (InputStack.wellSized_single _) (fun h => nomatch h)),
        InputStack.wellSized_zero⟩
    | pkH =>
      exact ⟨InputStack.wellSized_setAvailable _ _
        (InputStack.wellSized_add _ _
          (InputStack.wellSized_setWithSig _ (InputStack.wellSized_single _) (fun h => nomatch h))
          (InputStack.wellSized_single _)),
        InputStack.wellSized_add _ _ InputStack.wellSized_zero (InputStack.wellSized_single _)⟩
    | multiA =>
      have hsats := multiALoop_wellSized sctx keys.reverse #[InputStack.empty] hinitEmpty
      exact ⟨hsats k.toNat, hsats 0⟩
    | multi =>
      have hsats := multiLoop_wellSized sctx keys #[InputStack.zero] hinitZero
      exact ⟨hsats k.toNat, multiNsat_wellSized k.toNat InputStack.zero InputStack.wellSized_zero⟩
    | thresh =>
      have hrs : ∀ r ∈ (produceInputList subs sctx).reverse, r.sat.WellSized ∧ r.nsat.WellSized := by
        intro r hr
        exact produceInputList_mem_wellSized subs sctx hsub r (List.mem_reverse.mp hr)
      have hsats := threshSatLoop_wellSized (produceInputList subs sctx).reverse #[InputStack.empty] hrs hinitEmpty
      exact ⟨hsats k.toNat, threshNsatLoop_wellSized _ k.toNat 0 InputStack.invalid hsats InputStack.wellSized_invalid⟩
    | older | after =>
      refine ⟨?_, InputStack.wellSized_invalid⟩
      dsimp only
      split
      · exact InputStack.wellSized_empty
      · exact InputStack.wellSized_invalid
    | sha256 | ripemd160 | hash256 | hash160 =>
      exact ⟨InputStack.wellSized_setAvailable _ _ (InputStack.wellSized_single _),
        InputStack.wellSized_zero32⟩
    | andV =>
      exact ⟨InputStack.wellSized_add _ _ hr1.1 hr0.1,
        InputStack.wellSized_setNonCanon _ (InputStack.wellSized_add _ _ hr1.2 hr0.1)⟩
    | andB =>
      refine ⟨InputStack.wellSized_add _ _ hr1.1 hr0.1, ?_⟩
      exact InputStack.wellSized_or _ _
        (InputStack.wellSized_or _ _
          (InputStack.wellSized_add _ _ hr1.2 hr0.2)
          (InputStack.wellSized_setNonCanon _ (InputStack.wellSized_setMalleable _ true
            (InputStack.wellSized_add _ _ hr1.1 hr0.2))))
        (InputStack.wellSized_setNonCanon _ (InputStack.wellSized_setMalleable _ true
          (InputStack.wellSized_add _ _ hr1.2 hr0.1)))
    | orB =>
      refine ⟨?_, InputStack.wellSized_add _ _ hr1.2 hr0.2⟩
      exact InputStack.wellSized_or _ _
        (InputStack.wellSized_or _ _
          (InputStack.wellSized_add _ _ hr1.2 hr0.1)
          (InputStack.wellSized_add _ _ hr1.1 hr0.2))
        (InputStack.wellSized_setNonCanon _ (InputStack.wellSized_setMalleable _ true
          (InputStack.wellSized_add _ _ hr1.1 hr0.1)))
    | orC =>
      exact ⟨InputStack.wellSized_or _ _ hr0.1 (InputStack.wellSized_add _ _ hr1.1 hr0.2),
        InputStack.wellSized_invalid⟩
    | orD =>
      exact ⟨InputStack.wellSized_or _ _ hr0.1 (InputStack.wellSized_add _ _ hr1.1 hr0.2),
        InputStack.wellSized_add _ _ hr1.2 hr0.2⟩
    | orI =>
      exact ⟨InputStack.wellSized_or _ _
          (InputStack.wellSized_add _ _ hr0.1 InputStack.wellSized_one)
          (InputStack.wellSized_add _ _ hr1.1 InputStack.wellSized_zero),
        InputStack.wellSized_or _ _
          (InputStack.wellSized_add _ _ hr0.2 InputStack.wellSized_one)
          (InputStack.wellSized_add _ _ hr1.2 InputStack.wellSized_zero)⟩
    | andOr =>
      exact ⟨InputStack.wellSized_or _ _
          (InputStack.wellSized_add _ _ hr1.1 hr0.1)
          (InputStack.wellSized_add _ _ hr2.1 hr0.2),
        InputStack.wellSized_or _ _
          (InputStack.wellSized_setNonCanon _ (InputStack.wellSized_add _ _ hr1.2 hr0.1))
          (InputStack.wellSized_add _ _ hr2.2 hr0.2)⟩
    | wrapA | wrapS | wrapC | wrapN =>
      exact hr0
    | wrapD =>
      exact ⟨InputStack.wellSized_add _ _ hr0.1 InputStack.wellSized_one, InputStack.wellSized_zero⟩
    | wrapJ =>
      exact ⟨hr0.1, InputStack.wellSized_setMalleable _ _ InputStack.wellSized_zero⟩
    | wrapV =>
      exact ⟨hr0.1, InputStack.wellSized_invalid⟩
    | just0 =>
      exact ⟨InputStack.wellSized_invalid, InputStack.wellSized_empty⟩
    | just1 =>
      exact ⟨InputStack.wellSized_empty, InputStack.wellSized_invalid⟩
termination_by sizeOf n

theorem produceInput_size_eq_wireSize (n : Node) (sctx : SatCtx) :
    (produceInput n sctx).sat.size = stackWireSize (produceInput n sctx).sat.stack ∧
    (produceInput n sctx).nsat.size = stackWireSize (produceInput n sctx).nsat.stack :=
  ⟨(produceInput_wellSized n sctx).1.1, (produceInput_wellSized n sctx).2.1⟩

theorem produceInput_unavailable_clean (n : Node) (sctx : SatCtx) :
    ((produceInput n sctx).sat.available = .no →
      (produceInput n sctx).sat.stack = [] ∧ (produceInput n sctx).sat.hasSig = false ∧ (produceInput n sctx).sat.size = 0) ∧
    ((produceInput n sctx).nsat.available = .no →
      (produceInput n sctx).nsat.stack = [] ∧ (produceInput n sctx).nsat.hasSig = false ∧ (produceInput n sctx).nsat.size = 0) :=
  ⟨(produceInput_wellSized n sctx).1.2, (produceInput_wellSized n sctx).2.2⟩

def InputStack.HasSigIfAvail (s : InputStack) : Prop :=
  s.available ≠ .no → s.hasSig = true

theorem InputStack.hasSigIfAvail_invalid : InputStack.invalid.HasSigIfAvail :=
  fun h => absurd rfl h

theorem InputStack.hasSigIfAvail_add_left (a b : InputStack) (ha : a.HasSigIfAvail) :
    (a.add b).HasSigIfAvail := by
  intro hav
  unfold InputStack.add at hav ⊢
  by_cases hno : (a.available == .no || b.available == .no) = true
  · rw [hno] at hav; exact absurd rfl hav
  · have hnof : (a.available == .no || b.available == .no) = false := Bool.eq_false_iff.mpr hno
    rw [hnof]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    have ha_ne : a.available ≠ .no := by
      intro heq; rw [heq] at hnof; simp at hnof
    exact Or.inl (ha ha_ne)

theorem InputStack.hasSigIfAvail_add_right (a b : InputStack) (hb : b.HasSigIfAvail) :
    (a.add b).HasSigIfAvail := by
  intro hav
  unfold InputStack.add at hav ⊢
  by_cases hno : (a.available == .no || b.available == .no) = true
  · rw [hno] at hav; exact absurd rfl hav
  · have hnof : (a.available == .no || b.available == .no) = false := Bool.eq_false_iff.mpr hno
    rw [hnof]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    have hb_ne : b.available ≠ .no := by
      intro heq; rw [heq] at hnof; simp at hnof
    exact Or.inr (hb hb_ne)

theorem InputStack.hasSigIfAvail_or (a b : InputStack)
    (ha : a.HasSigIfAvail) (hb : b.HasSigIfAvail) : (a.or b).HasSigIfAvail := by
  intro hav
  unfold InputStack.or at hav ⊢
  by_cases ha0 : (a.available == .no) = true
  · rw [ha0] at hav ⊢; exact hb hav
  · have ha0f : (a.available == .no) = false := Bool.eq_false_iff.mpr ha0
    rw [ha0f] at hav ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at hav ⊢
    have hane : a.available ≠ .no := fun heq => ha0 (by simp [heq])
    have hasig : a.hasSig = true := ha hane
    by_cases hb0 : (b.available == .no) = true
    · rw [hb0]; exact hasig
    · have hb0f : (b.available == .no) = false := Bool.eq_false_iff.mpr hb0
      rw [hb0f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbne : b.available ≠ .no := fun heq => hb0 (by simp [heq])
      have hbsig : b.hasSig = true := hb hbne
      simp only [hasig, hbsig, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      repeat' first | exact hasig | exact hbsig | split

theorem InputStack.hasSigIfAvail_setMalleable (s : InputStack) (x : Bool)
    (h : s.HasSigIfAvail) : (s.setMalleable x).HasSigIfAvail := h

theorem InputStack.hasSigIfAvail_setNonCanon (s : InputStack)
    (h : s.HasSigIfAvail) : s.setNonCanon.HasSigIfAvail := h

theorem InputStack.hasSigIfAvail_signed (sig : List UInt8) (av : Availability) :
    (((InputStack.single sig).setWithSig).setAvailable av).HasSigIfAvail := by
  cases av with
  | no => exact InputStack.hasSigIfAvail_invalid
  | yes | maybe => intro _; rfl

theorem dpStepAddLoop_spec (sats : Array InputStack) (nsat sat : InputStack)
    (j : Nat) (acc : Array InputStack)
    (hj : 1 ≤ j) (hjle : j ≤ sats.size) (hacc_sz : acc.size = j)
    (hacc_prop : ∀ m, m < j →
      (m = 0 → acc.getD m InputStack.invalid = (sats.getD 0 InputStack.invalid).add nsat) ∧
      (m ≥ 1 → acc.getD m InputStack.invalid =
        ((sats.getD m InputStack.invalid).add nsat).or ((sats.getD (m - 1) InputStack.invalid).add sat))) :
    (dpStepAddLoop sats nsat sat j acc).size = sats.size + 1 ∧
    ∀ m,
      (m = 0 → (dpStepAddLoop sats nsat sat j acc).getD m InputStack.invalid =
        (sats.getD 0 InputStack.invalid).add nsat) ∧
      (1 ≤ m ∧ m < sats.size → (dpStepAddLoop sats nsat sat j acc).getD m InputStack.invalid =
        ((sats.getD m InputStack.invalid).add nsat).or ((sats.getD (m - 1) InputStack.invalid).add sat)) ∧
      (m = sats.size → (dpStepAddLoop sats nsat sat j acc).getD m InputStack.invalid =
        (sats.getD (sats.size - 1) InputStack.invalid).add sat) := by
  unfold dpStepAddLoop
  split
  · rename_i hlt
    apply dpStepAddLoop_spec sats nsat sat (j + 1) _ (by omega) (by omega) (by simp [hacc_sz])
    intro m hm
    by_cases hmlt : m < j
    · rw [array_getD_push_lt acc _ InputStack.invalid (by omega)]
      exact hacc_prop m hmlt
    · have hmj : m = j := by omega
      subst hmj
      rw [array_getD_push_eq' acc _ InputStack.invalid hacc_sz.symm]
      rw [array_getInternal_eq_getD sats InputStack.invalid hlt]
      exact ⟨fun h0 => by omega, fun _ => rfl⟩
  · rename_i hge
    have hjeq : j = sats.size := by omega
    refine ⟨by simp [hacc_sz, hjeq], ?_⟩
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro hm0
      subst hm0
      rw [array_getD_push_lt acc _ InputStack.invalid (by omega)]
      exact (hacc_prop 0 (by omega)).1 rfl
    · rintro ⟨hm1, hmlt⟩
      rw [array_getD_push_lt acc _ InputStack.invalid (by omega)]
      exact (hacc_prop m (by omega)).2 hm1
    · intro hmsz
      rw [array_getD_push_eq' acc _ InputStack.invalid (by omega)]
termination_by sats.size - j

theorem dpStepAdd_spec (sats : Array InputStack) (nsat sat : InputStack) (hsz : 1 ≤ sats.size) :
    (dpStepAdd sats nsat sat).size = sats.size + 1 ∧
    ∀ m,
      (m = 0 → (dpStepAdd sats nsat sat).getD m InputStack.invalid =
        (sats.getD 0 InputStack.invalid).add nsat) ∧
      (1 ≤ m ∧ m < sats.size → (dpStepAdd sats nsat sat).getD m InputStack.invalid =
        ((sats.getD m InputStack.invalid).add nsat).or ((sats.getD (m - 1) InputStack.invalid).add sat)) ∧
      (m = sats.size → (dpStepAdd sats nsat sat).getD m InputStack.invalid =
        (sats.getD (sats.size - 1) InputStack.invalid).add sat) := by
  unfold dpStepAdd
  apply dpStepAddLoop_spec sats nsat sat 1 _ (by omega) hsz (by simp)
  intro m hm
  have hm0 : m = 0 := by omega
  subst hm0
  exact ⟨fun _ => by simp [Array.getD], fun h => by omega⟩

theorem dpStepKeepLoop_spec (sats : Array InputStack) (sat : InputStack)
    (j : Nat) (acc : Array InputStack)
    (hj : 1 ≤ j) (hjle : j ≤ sats.size) (hacc_sz : acc.size = j)
    (hacc_prop : ∀ m, m < j →
      (m = 0 → acc.getD m InputStack.invalid = sats.getD 0 InputStack.invalid) ∧
      (m ≥ 1 → acc.getD m InputStack.invalid =
        (sats.getD m InputStack.invalid).or ((sats.getD (m - 1) InputStack.invalid).add sat))) :
    (dpStepKeepLoop sats sat j acc).size = sats.size + 1 ∧
    ∀ m,
      (m = 0 → (dpStepKeepLoop sats sat j acc).getD m InputStack.invalid =
        sats.getD 0 InputStack.invalid) ∧
      (1 ≤ m ∧ m < sats.size → (dpStepKeepLoop sats sat j acc).getD m InputStack.invalid =
        (sats.getD m InputStack.invalid).or ((sats.getD (m - 1) InputStack.invalid).add sat)) ∧
      (m = sats.size → (dpStepKeepLoop sats sat j acc).getD m InputStack.invalid =
        (sats.getD (sats.size - 1) InputStack.invalid).add sat) := by
  unfold dpStepKeepLoop
  split
  · rename_i hlt
    apply dpStepKeepLoop_spec sats sat (j + 1) _ (by omega) (by omega) (by simp [hacc_sz])
    intro m hm
    by_cases hmlt : m < j
    · rw [array_getD_push_lt acc _ InputStack.invalid (by omega)]
      exact hacc_prop m hmlt
    · have hmj : m = j := by omega
      subst hmj
      rw [array_getD_push_eq' acc _ InputStack.invalid hacc_sz.symm]
      rw [array_getInternal_eq_getD sats InputStack.invalid hlt]
      exact ⟨fun h0 => by omega, fun _ => rfl⟩
  · rename_i hge
    have hjeq : j = sats.size := by omega
    refine ⟨by simp [hacc_sz, hjeq], ?_⟩
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro hm0
      subst hm0
      rw [array_getD_push_lt acc _ InputStack.invalid (by omega)]
      exact (hacc_prop 0 (by omega)).1 rfl
    · rintro ⟨hm1, hmlt⟩
      rw [array_getD_push_lt acc _ InputStack.invalid (by omega)]
      exact (hacc_prop m (by omega)).2 hm1
    · intro hmsz
      rw [array_getD_push_eq' acc _ InputStack.invalid (by omega)]
termination_by sats.size - j

theorem dpStepKeep_spec (sats : Array InputStack) (sat : InputStack) (hsz : 1 ≤ sats.size) :
    (dpStepKeep sats sat).size = sats.size + 1 ∧
    ∀ m,
      (m = 0 → (dpStepKeep sats sat).getD m InputStack.invalid =
        sats.getD 0 InputStack.invalid) ∧
      (1 ≤ m ∧ m < sats.size → (dpStepKeep sats sat).getD m InputStack.invalid =
        (sats.getD m InputStack.invalid).or ((sats.getD (m - 1) InputStack.invalid).add sat)) ∧
      (m = sats.size → (dpStepKeep sats sat).getD m InputStack.invalid =
        (sats.getD (sats.size - 1) InputStack.invalid).add sat) := by
  unfold dpStepKeep
  apply dpStepKeepLoop_spec sats sat 1 _ (by omega) hsz (by simp)
  intro m hm
  have hm0 : m = 0 := by omega
  subst hm0
  exact ⟨fun _ => by simp [Array.getD], fun h => by omega⟩

theorem dpStepAdd_hasSig_same (sats : Array InputStack) (nsat sat : InputStack) (t : Nat)
    (hsz : 1 ≤ sats.size)
    (hsats : ∀ j, j ≥ t → (sats.getD j InputStack.invalid).HasSigIfAvail)
    (hsat : sat.HasSigIfAvail) :
    ∀ j, j ≥ t → ((dpStepAdd sats nsat sat).getD j InputStack.invalid).HasSigIfAvail := by
  obtain ⟨hsz', hspec⟩ := dpStepAdd_spec sats nsat sat hsz
  intro j hjt
  by_cases hj0 : j = 0
  · rw [(hspec j).1 hj0]
    exact InputStack.hasSigIfAvail_add_left _ _ (hsats 0 (by omega))
  · by_cases hjlt : j < sats.size
    · rw [(hspec j).2.1 ⟨by omega, hjlt⟩]
      exact InputStack.hasSigIfAvail_or _ _
        (InputStack.hasSigIfAvail_add_left _ _ (hsats j hjt))
        (InputStack.hasSigIfAvail_add_right _ _ hsat)
    · by_cases hjeq : j = sats.size
      · rw [(hspec j).2.2 hjeq]
        exact InputStack.hasSigIfAvail_add_right _ _ hsat
      · have hgt : ¬ j < (dpStepAdd sats nsat sat).size := by omega
        simp only [Array.getD, hgt, ↓reduceDIte]
        exact InputStack.hasSigIfAvail_invalid

theorem dpStepAdd_hasSig_inc (sats : Array InputStack) (nsat sat : InputStack) (t : Nat)
    (hsz : 1 ≤ sats.size)
    (hsats : ∀ j, j ≥ t → (sats.getD j InputStack.invalid).HasSigIfAvail) :
    ∀ j, j ≥ t + 1 → ((dpStepAdd sats nsat sat).getD j InputStack.invalid).HasSigIfAvail := by
  obtain ⟨hsz', hspec⟩ := dpStepAdd_spec sats nsat sat hsz
  intro j hjt
  by_cases hjlt : j < sats.size
  · rw [(hspec j).2.1 ⟨by omega, hjlt⟩]
    exact InputStack.hasSigIfAvail_or _ _
      (InputStack.hasSigIfAvail_add_left _ _ (hsats j (by omega)))
      (InputStack.hasSigIfAvail_add_left _ _ (hsats (j - 1) (by omega)))
  · by_cases hjeq : j = sats.size
    · rw [(hspec j).2.2 hjeq]
      exact InputStack.hasSigIfAvail_add_left _ _ (hsats (sats.size - 1) (by omega))
    · have hgt : ¬ j < (dpStepAdd sats nsat sat).size := by omega
      simp only [Array.getD, hgt, ↓reduceDIte]
      exact InputStack.hasSigIfAvail_invalid

theorem dpStepKeep_hasSig_same (sats : Array InputStack) (sat : InputStack) (t : Nat)
    (hsz : 1 ≤ sats.size)
    (hsats : ∀ j, j ≥ t → (sats.getD j InputStack.invalid).HasSigIfAvail)
    (hsat : sat.HasSigIfAvail) :
    ∀ j, j ≥ t → ((dpStepKeep sats sat).getD j InputStack.invalid).HasSigIfAvail := by
  obtain ⟨hsz', hspec⟩ := dpStepKeep_spec sats sat hsz
  intro j hjt
  by_cases hj0 : j = 0
  · rw [(hspec j).1 hj0]
    exact hsats 0 (by omega)
  · by_cases hjlt : j < sats.size
    · rw [(hspec j).2.1 ⟨by omega, hjlt⟩]
      exact InputStack.hasSigIfAvail_or _ _
        (hsats j hjt)
        (InputStack.hasSigIfAvail_add_right _ _ hsat)
    · by_cases hjeq : j = sats.size
      · rw [(hspec j).2.2 hjeq]
        exact InputStack.hasSigIfAvail_add_right _ _ hsat
      · have hgt : ¬ j < (dpStepKeep sats sat).size := by omega
        simp only [Array.getD, hgt, ↓reduceDIte]
        exact InputStack.hasSigIfAvail_invalid

theorem multiALoop_hasSig (sctx : SatCtx) (ks : List UInt8) (sats : Array InputStack)
    (hsz : 1 ≤ sats.size)
    (hsats : ∀ j, j ≥ 1 → (sats.getD j InputStack.invalid).HasSigIfAvail) :
    ∀ j, j ≥ 1 → ((multiALoop sctx ks sats).getD j InputStack.invalid).HasSigIfAvail := by
  induction ks generalizing sats with
  | nil => exact hsats
  | cons key rest ih =>
    unfold multiALoop
    have hsz' : 1 ≤ (dpStepAdd sats InputStack.zero
        (((InputStack.single (sctx.sign key).2).setWithSig).setAvailable (sctx.sign key).1)).size := by
      rw [(dpStepAdd_spec _ _ _ hsz).1]; omega
    exact ih _ hsz' (dpStepAdd_hasSig_same sats InputStack.zero _ 1 hsz hsats
      (InputStack.hasSigIfAvail_signed _ _))

theorem multiLoop_hasSig (sctx : SatCtx) (ks : List UInt8) (sats : Array InputStack)
    (hsz : 1 ≤ sats.size)
    (hsats : ∀ j, j ≥ 1 → (sats.getD j InputStack.invalid).HasSigIfAvail) :
    ∀ j, j ≥ 1 → ((multiLoop sctx ks sats).getD j InputStack.invalid).HasSigIfAvail := by
  induction ks generalizing sats with
  | nil => exact hsats
  | cons key rest ih =>
    unfold multiLoop
    have hsz' : 1 ≤ (dpStepKeep sats
        (((InputStack.single (sctx.sign key).2).setWithSig).setAvailable (sctx.sign key).1)).size := by
      rw [(dpStepKeep_spec _ _ hsz).1]; omega
    exact ih _ hsz' (dpStepKeep_hasSig_same sats _ 1 hsz hsats
      (InputStack.hasSigIfAvail_signed _ _))

def nonTsCount : List Node → Nat
  | [] => 0
  | s :: ss => (if has (nodeType s) ts then 0 else 1) + nonTsCount ss

theorem nonTsCount_append (a b : List Node) :
    nonTsCount (a ++ b) = nonTsCount a + nonTsCount b := by
  induction a with
  | nil => simp [nonTsCount]
  | cons x xs ih =>
    simp only [List.cons_append, nonTsCount, ih]
    omega

theorem nonTsCount_reverse (l : List Node) : nonTsCount l.reverse = nonTsCount l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.reverse_cons, nonTsCount_append, nonTsCount, ih]
    omega

theorem nonTsCount_add_countTs (l : List Node) :
    nonTsCount l + countTs (nodeTypeList l) = l.length := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    simp only [nonTsCount, nodeTypeList, countTs, List.length_cons]
    cases has (nodeType s) ts <;> simp <;> omega

theorem produceInputList_append (a b : List Node) (sctx : SatCtx) :
    produceInputList (a ++ b) sctx = produceInputList a sctx ++ produceInputList b sctx := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [produceInputList, ih]

theorem produceInputList_reverse (l : List Node) (sctx : SatCtx) :
    (produceInputList l sctx).reverse = produceInputList l.reverse sctx := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [produceInputList, produceInputList_append, ih]

theorem threshSatLoop_pigeonhole (l : List Node) (sctx : SatCtx) (sats : Array InputStack) (t : Nat)
    (hsz : 1 ≤ sats.size)
    (hsats : ∀ j, j ≥ t → (sats.getD j InputStack.invalid).HasSigIfAvail)
    (hrec : ∀ s ∈ l, has (nodeType s) ts = true → (produceInput s sctx).sat.HasSigIfAvail) :
    ∀ j, j ≥ t + nonTsCount l →
      ((threshSatLoop (produceInputList l sctx) sats).getD j InputStack.invalid).HasSigIfAvail := by
  induction l generalizing sats t with
  | nil =>
    simpa [nonTsCount, produceInputList, threshSatLoop] using hsats
  | cons s ss ih =>
    simp only [produceInputList, threshSatLoop, nonTsCount]
    have hsz' : 1 ≤ (dpStepAdd sats (produceInput s sctx).nsat (produceInput s sctx).sat).size := by
      rw [(dpStepAdd_spec _ _ _ hsz).1]; omega
    have hrec' : ∀ x ∈ ss, has (nodeType x) ts = true → (produceInput x sctx).sat.HasSigIfAvail :=
      fun x hx => hrec x (List.Mem.tail _ hx)
    by_cases hts : has (nodeType s) ts = true
    · simp only [hts, ↓reduceIte]
      have hstep := dpStepAdd_hasSig_same sats (produceInput s sctx).nsat (produceInput s sctx).sat
        t hsz hsats (hrec s (List.Mem.head _) hts)
      simpa [Nat.zero_add] using ih _ t hsz' hstep hrec'
    · have htsf : has (nodeType s) ts = false := Bool.eq_false_iff.mpr hts
      simp only [htsf, Bool.false_eq_true, ↓reduceIte]
      have hstep := dpStepAdd_hasSig_inc sats (produceInput s sctx).nsat (produceInput s sctx).sat
        t hsz hsats
      intro j hj
      exact ih _ (t + 1) hsz' hstep hrec' j (by omega)

theorem needsSignature_produceInput_hasSig (n : Node) (sctx : SatCtx)
    (hwf : WellFormedNode n) (hs : needsSignature n = true) :
    (produceInput n sctx).sat.HasSigIfAvail := by
  cases n with
  | mk frag k keys data subs ctx =>
    have hrec : ∀ s ∈ subs, WellFormedNode s → needsSignature s = true →
        (produceInput s sctx).sat.HasSigIfAvail := by
      intro s hmem hws hss
      have : sizeOf s < sizeOf (Node.mk frag k keys data subs ctx) := by
        have h1 := List.sizeOf_lt_of_mem hmem
        simp [Node.mk.sizeOf_spec]
        omega
      exact needsSignature_produceInput_hasSig s sctx hws hss
    have hhead := hwf.1
    have hsubs := hwf.2
    unfold needsSignature nodeType at hs
    cases frag with
    | just0 =>
      exact InputStack.hasSigIfAvail_invalid
    | just1 | older | after | sha256 | ripemd160 | hash256 | hash160 =>
      rw [calcType_nosig_leaf_ts_false _ _ _ _ _ k subs.length ctx (by decide)] at hs
      exact absurd hs (by decide)
    | pkK =>
      unfold produceInput
      exact InputStack.hasSigIfAvail_signed _ _
    | pkH =>
      unfold produceInput
      intro hav
      dsimp only at hav ⊢
      cases hav0 : (sctx.sign (keys.getD 0 0)).1 with
      | no =>
        rw [hav0] at hav
        exact absurd rfl hav
      | yes | maybe => rfl
    | multiA =>
      dsimp only [WellFormedNodeHead] at hhead
      obtain ⟨_, _, _, hk1⟩ := hhead
      unfold produceInput
      dsimp only
      have hinit : ∀ j, j ≥ 1 → (#[InputStack.empty].getD j InputStack.invalid).HasSigIfAvail := by
        intro j hj
        have hgt : ¬ j < (#[InputStack.empty]).size := by simp; omega
        simp only [Array.getD, hgt, ↓reduceDIte]
        exact InputStack.hasSigIfAvail_invalid
      exact multiALoop_hasSig sctx keys.reverse #[InputStack.empty] (by simp) hinit k.toNat hk1
    | multi =>
      dsimp only [WellFormedNodeHead] at hhead
      obtain ⟨_, _, hk1⟩ := hhead
      unfold produceInput
      dsimp only
      have hinit : ∀ j, j ≥ 1 → (#[InputStack.zero].getD j InputStack.invalid).HasSigIfAvail := by
        intro j hj
        have hgt : ¬ j < (#[InputStack.zero]).size := by simp; omega
        simp only [Array.getD, hgt, ↓reduceDIte]
        exact InputStack.hasSigIfAvail_invalid
      exact multiLoop_hasSig sctx keys #[InputStack.zero] (by simp) hinit k.toNat hk1
    | wrapA | wrapS | wrapN | wrapV | wrapJ =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0], _, ⟨hws0, _⟩, hrec, hs =>
        have hs0 := calcType_wrap_ts_implies _ _ _ _ _ k 1 ctx (by simp) hs
        simp only [nodeTypeList, List.getD_cons_zero] at hs0
        simpa [produceInput, produceInputList] using hrec s0 (List.Mem.head _) hws0 hs0
    | wrapD =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0], _, ⟨hws0, _⟩, hrec, hs =>
        have hs0 := calcType_wrap_ts_implies _ _ _ _ _ k 1 ctx (by simp) hs
        simp only [nodeTypeList, List.getD_cons_zero] at hs0
        simp only [produceInput, produceInputList, List.getD_cons_zero]
        exact InputStack.hasSigIfAvail_add_left _ _ (hrec s0 (List.Mem.head _) hws0 hs0)
    | wrapC =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0], _, ⟨hws0, _⟩, hrec, hs =>
        have htk := calcType_wrapC_ts_implies_tK _ _ _ _ k 1 ctx hs
        simp only [nodeTypeList, List.getD_cons_zero] at htk
        have hs0 := nodeType_tK_implies_ts s0 htk
        simpa [produceInput, produceInputList] using hrec s0 (List.Mem.head _) hws0 hs0
    | andV | andB =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0, s1], _, ⟨hws0, hws1, _⟩, hrec, hs =>
        have hor := calcType_and_ts_implies _ _ _ _ _ k 2 ctx (by simp) hs
        simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at hor
        simp only [produceInput, produceInputList, List.getD_cons_zero, List.getD_cons_succ]
        rcases hor with hs0 | hs1
        · exact InputStack.hasSigIfAvail_add_right _ _ (hrec s0 (List.Mem.head _) hws0 hs0)
        · exact InputStack.hasSigIfAvail_add_left _ _ (hrec s1 (List.Mem.tail _ (List.Mem.head _)) hws1 hs1)
    | orB =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0, s1], _, ⟨hws0, hws1, _⟩, hrec, hs =>
        have ⟨hs0, hs1⟩ := calcType_or_ts_implies _ _ _ _ _ k 2 ctx (by simp) hs
        simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at hs0 hs1
        have hi0 := hrec s0 (List.Mem.head _) hws0 hs0
        have hi1 := hrec s1 (List.Mem.tail _ (List.Mem.head _)) hws1 hs1
        simp only [produceInput, produceInputList, List.getD_cons_zero, List.getD_cons_succ]
        exact InputStack.hasSigIfAvail_or _ _
          (InputStack.hasSigIfAvail_or _ _
            (InputStack.hasSigIfAvail_add_right _ _ hi0)
            (InputStack.hasSigIfAvail_add_left _ _ hi1))
          (InputStack.hasSigIfAvail_setNonCanon _ (InputStack.hasSigIfAvail_setMalleable _ true
            (InputStack.hasSigIfAvail_add_left _ _ hi1)))
    | orC | orD =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0, s1], _, ⟨hws0, hws1, _⟩, hrec, hs =>
        have ⟨hs0, hs1⟩ := calcType_or_ts_implies _ _ _ _ _ k 2 ctx (by simp) hs
        simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at hs0 hs1
        have hi0 := hrec s0 (List.Mem.head _) hws0 hs0
        have hi1 := hrec s1 (List.Mem.tail _ (List.Mem.head _)) hws1 hs1
        simp only [produceInput, produceInputList, List.getD_cons_zero, List.getD_cons_succ]
        exact InputStack.hasSigIfAvail_or _ _ hi0 (InputStack.hasSigIfAvail_add_left _ _ hi1)
    | orI =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0, s1], _, ⟨hws0, hws1, _⟩, hrec, hs =>
        have ⟨hs0, hs1⟩ := calcType_or_ts_implies _ _ _ _ _ k 2 ctx (by simp) hs
        simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at hs0 hs1
        have hi0 := hrec s0 (List.Mem.head _) hws0 hs0
        have hi1 := hrec s1 (List.Mem.tail _ (List.Mem.head _)) hws1 hs1
        simp only [produceInput, produceInputList, List.getD_cons_zero, List.getD_cons_succ]
        exact InputStack.hasSigIfAvail_or _ _
          (InputStack.hasSigIfAvail_add_left _ _ hi0)
          (InputStack.hasSigIfAvail_add_left _ _ hi1)
    | andOr =>
      dsimp only [WellFormedNodeHead] at hhead
      match subs, hhead, hsubs, hrec, hs with
      | [s0, s1, s2], _, ⟨hws0, hws1, hws2, _⟩, hrec, hs =>
        have ⟨hs2, hor⟩ := calcType_andOr_ts_implies _ _ _ _ k 3 ctx hs
        simp only [nodeTypeList, List.getD_cons_zero, List.getD_cons_succ] at hs2 hor
        have hi2 := hrec s2 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) hws2 hs2
        have hi01 : ((produceInput s1 sctx).sat.add (produceInput s0 sctx).sat).HasSigIfAvail := by
          rcases hor with hs0 | hs1
          · exact InputStack.hasSigIfAvail_add_right _ _ (hrec s0 (List.Mem.head _) hws0 hs0)
          · exact InputStack.hasSigIfAvail_add_left _ _ (hrec s1 (List.Mem.tail _ (List.Mem.head _)) hws1 hs1)
        simp only [produceInput, produceInputList, List.getD_cons_zero, List.getD_cons_succ]
        exact InputStack.hasSigIfAvail_or _ _ hi01 (InputStack.hasSigIfAvail_add_left _ _ hi2)
    | thresh =>
      have hcnt := calcType_thresh_ts_implies _ _ _ _ k subs.length ctx hs
      have hsum := nonTsCount_add_countTs subs
      have hk_ge : k.toNat ≥ 1 + nonTsCount subs.reverse := by
        rw [nonTsCount_reverse]
        omega
      have hinit : ∀ j, j ≥ 1 → (#[InputStack.empty].getD j InputStack.invalid).HasSigIfAvail := by
        intro j hj
        have hgt : ¬ j < (#[InputStack.empty]).size := by simp; omega
        simp only [Array.getD, hgt, ↓reduceDIte]
        exact InputStack.hasSigIfAvail_invalid
      have hrev_rec : ∀ s ∈ subs.reverse, has (nodeType s) ts = true →
          (produceInput s sctx).sat.HasSigIfAvail := by
        intro s hmem hts
        have hmem' : s ∈ subs := List.mem_reverse.mp hmem
        exact hrec s hmem' (WellFormedNodes_mem hsubs hmem') hts
      unfold produceInput
      dsimp only
      rw [produceInputList_reverse]
      exact threshSatLoop_pigeonhole subs.reverse sctx #[InputStack.empty] 1 (by simp) hinit hrev_rec k.toNat hk_ge
termination_by sizeOf n

theorem isSane_produceInput_hasSig (n : Node) (sctx : SatCtx)
    (hwf : WellFormedNode n) (hsane : isSane n = true)
    (hav : (produceInput n sctx).sat.available ≠ .no) :
    (produceInput n sctx).sat.hasSig = true :=
  needsSignature_produceInput_hasSig n sctx hwf (isSane_implies_needs_sig n hsane) hav

end Miniscript
