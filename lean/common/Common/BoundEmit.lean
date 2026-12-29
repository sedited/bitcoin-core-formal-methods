namespace BoundEmit

structure BoundSpec where
  private mk ::
  name : String
  value : Nat
  thm : Lean.Name
  tight : Bool
  wThm : Option Lean.Name := none

structure ZeroHeapSpec where
  id : String
  bound : String
  constant : String
  thm : Lean.Name
  workingBound : String
  desc : String

structure BenchMemSpec where
  id : String
  model : String
  prefixes : List String
  bound : String
  desc : String

def thmNameStr (n : Lean.Name) : String :=
  match n with
  | .str _ s => s
  | _ => n.toString

def leVal (name : String) (thm : Lean.Name) {x B : Nat} (_ : x ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def eqVal (name : String) (thm : Lean.Name) {x B : Nat} (_ : x = B) : BoundSpec :=
  ⟨name, B, thm, true, some thm⟩

def forallLe1 (name : String) (thm : Lean.Name) {α : Type u} {f : α → Nat} {B : Nat}
    (_ : ∀ x, f x ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallCondLe1 (name : String) (thm : Lean.Name) {α : Type u} {p : α → Prop} {f : α → Nat} {B : Nat}
    (_ : ∀ x, p x → f x ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallLe2 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v} {f : α → β → Nat} {B : Nat}
    (_ : ∀ a b, f a b ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallCondLe2 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v}
    {p : α → β → Prop} {f : α → β → Nat} {B : Nat}
    (_ : ∀ a b, p a b → f a b ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallLe3 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v} {γ : Type w}
    {f : α → β → γ → Nat} {B : Nat}
    (_ : ∀ a b c, f a b c ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallCondLe3 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v} {γ : Type w}
    {p : α → β → γ → Prop} {f : α → β → γ → Nat} {B : Nat}
    (_ : ∀ a b c, p a b c → f a b c ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallLe4 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v} {γ : Type w} {δ : Type u4}
    {f : α → β → γ → δ → Nat} {B : Nat}
    (_ : ∀ a b c d, f a b c d ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallCondLe4 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v} {γ : Type w} {δ : Type u4}
    {p : α → β → γ → δ → Prop} {f : α → β → γ → δ → Nat} {B : Nat}
    (_ : ∀ a b c d, p a b c d → f a b c d ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallCondExistsLe1 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v}
    {p : α → Prop} {q : α → β → Prop} {f : α → β → Nat} {B : Nat}
    (_ : ∀ x, p x → ∃ y, q x y ∧ f x y ≤ B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallEq1Upper (name : String) (thm : Lean.Name) {α : Type u} {f : α → Nat} {B : Nat}
    (_ : ∀ x, f x = B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def forallCondEq1Upper (name : String) (thm : Lean.Name) {α : Type u} {p : α → Prop} {f : α → Nat} {B : Nat}
    (_ : ∀ x, p x → f x = B) : BoundSpec :=
  ⟨name, B, thm, false, none⟩

def tightForallLe1 (name : String) (thm wThm : Lean.Name) {α : Type u} {f : α → Nat} {B : Nat}
    (_ : ∀ x, f x ≤ B) (_ : ∃ x, f x = B) : BoundSpec :=
  ⟨name, B, thm, true, some wThm⟩

def tightForallCondLe1 (name : String) (thm wThm : Lean.Name) {α : Type u} {p : α → Prop} {f : α → Nat} {B : Nat}
    (_ : ∀ x, p x → f x ≤ B) (_ : ∃ x, p x ∧ f x = B) : BoundSpec :=
  ⟨name, B, thm, true, some wThm⟩

def tightForallLe2 (name : String) (thm wThm : Lean.Name) {α : Type u} {β : Type v} {f : α → β → Nat} {B : Nat}
    (_ : ∀ a b, f a b ≤ B) (_ : ∃ a b, f a b = B) : BoundSpec :=
  ⟨name, B, thm, true, some wThm⟩

def tightForallCondLe2 (name : String) (thm wThm : Lean.Name) {α : Type u} {β : Type v}
    {p : α → β → Prop} {f : α → β → Nat} {B : Nat}
    (_ : ∀ a b, p a b → f a b ≤ B) (_ : ∃ a b, p a b ∧ f a b = B) : BoundSpec :=
  ⟨name, B, thm, true, some wThm⟩

def tightForallEq1 (name : String) (thm : Lean.Name) {α : Type u} {f : α → Nat} {B : Nat}
    (_ : ∀ x, f x = B) (_ : α) : BoundSpec :=
  ⟨name, B, thm, true, some thm⟩

def tightForallEq2 (name : String) (thm : Lean.Name) {α : Type u} {β : Type v} {f : α → β → Nat} {B : Nat}
    (_ : ∀ a b, f a b = B) (_ : α) (_ : β) : BoundSpec :=
  ⟨name, B, thm, true, some thm⟩

def tightForallCondEq1 (name : String) (thm wThm : Lean.Name) {α : Type u} {p : α → Prop} {f : α → Nat} {B : Nat}
    (_ : ∀ x, p x → f x = B) (_ : ∃ x, p x) : BoundSpec :=
  ⟨name, B, thm, true, some wThm⟩

macro "boundConst" k:str t:ident : term =>
  `(BoundEmit.leVal $k (``$t) $t)

macro "boundExact" k:str t:ident : term =>
  `(BoundEmit.eqVal $k (``$t) $t)

macro "boundLe1" k:str t:ident : term =>
  `(BoundEmit.forallLe1 $k (``$t) $t)

macro "boundLe1Tight" k:str t:ident w:ident : term =>
  `(BoundEmit.tightForallLe1 $k (``$t) (``$w) $t $w)

macro "boundCondLe1" k:str t:ident : term =>
  `(BoundEmit.forallCondLe1 $k (``$t) $t)

macro "boundCondLe1Tight" k:str t:ident w:ident : term =>
  `(BoundEmit.tightForallCondLe1 $k (``$t) (``$w) $t $w)

macro "boundLe2" k:str t:ident : term =>
  `(BoundEmit.forallLe2 $k (``$t) $t)

macro "boundLe2Tight" k:str t:ident w:ident : term =>
  `(BoundEmit.tightForallLe2 $k (``$t) (``$w) $t $w)

macro "boundCondLe2" k:str t:ident : term =>
  `(BoundEmit.forallCondLe2 $k (``$t) $t)

macro "boundCondLe2Tight" k:str t:ident w:ident : term =>
  `(BoundEmit.tightForallCondLe2 $k (``$t) (``$w) $t $w)

macro "boundLe3" k:str t:ident : term =>
  `(BoundEmit.forallLe3 $k (``$t) $t)

macro "boundCondLe3" k:str t:ident : term =>
  `(BoundEmit.forallCondLe3 $k (``$t) $t)

macro "boundLe4" k:str t:ident : term =>
  `(BoundEmit.forallLe4 $k (``$t) $t)

macro "boundCondLe4" k:str t:ident : term =>
  `(BoundEmit.forallCondLe4 $k (``$t) $t)

macro "boundCondExistsLe1" k:str t:ident : term =>
  `(BoundEmit.forallCondExistsLe1 $k (``$t) $t)

macro "boundEq1Upper" k:str t:ident : term =>
  `(BoundEmit.forallEq1Upper $k (``$t) $t)

macro "boundEq1Tight" k:str t:ident x:term:max : term =>
  `(BoundEmit.tightForallEq1 $k (``$t) $t $x)

macro "boundEq2Tight" k:str t:ident x:term:max y:term:max : term =>
  `(BoundEmit.tightForallEq2 $k (``$t) $t $x $y)

macro "boundCondEq1Upper" k:str t:ident : term =>
  `(BoundEmit.forallCondEq1Upper $k (``$t) $t)

macro "boundCondEq1Tight" k:str t:ident w:ident : term =>
  `(BoundEmit.tightForallCondEq1 $k (``$t) (``$w) $t $w)

macro "zeroHeapSpec" id:str bound:str constant:str t:ident workingBound:str desc:str : term =>
  `(BoundEmit.ZeroHeapSpec.mk $id $bound $constant (``$t) $workingBound $desc)

def tightnessLabel (b : BoundSpec) : String :=
  if b.tight && b.wThm.isSome then "tight" else "upper_only"

def renderJsonEntries (entries : List String) : List String :=
  let rec go : List String → List String
    | [] => []
    | [x] => [x]
    | x :: xs => (x ++ ",") :: go xs
  go entries

def renderTheoremsLines (theorems : List Lean.Name) : List String :=
  renderJsonEntries (theorems.map fun t => s!"    \"{thmNameStr t}\"")

def renderBoundLines (specs : List BoundSpec) : List String :=
  specs.map fun b => s!"    \"{b.name}\": {b.value}"

def renderTightnessLines (specs : List BoundSpec) : List String :=
  renderJsonEntries (specs.map fun b => s!"    \"{b.name}\": \"{tightnessLabel b}\"")

def renderBoundTheoremLines (specs : List BoundSpec) : List String :=
  renderJsonEntries (specs.map fun b =>
    let wJson := match b.wThm with
      | some w => s!"\"{thmNameStr w}\""
      | none => "null"
    s!"    \"{b.name}\": \{ \"theorem\": \"{thmNameStr b.thm}\", \"tight_witness\": {wJson}, \"label\": \"proved\" }")

def renderZeroHeapCheck (z : ZeroHeapSpec) : List String :=
  [ "  \"zero_heap_check\": {",
    s!"    \"id\": \"{z.id}\",",
    s!"    \"bound\": \"{z.bound}\",",
    s!"    \"constant\": \"{z.constant}\",",
    s!"    \"theorem\": \"{thmNameStr z.thm}\",",
    s!"    \"working_bound\": \"{z.workingBound}\",",
    s!"    \"desc\": \"{z.desc}\"",
    "  }" ]

def renderBenchMemCheck (b : BenchMemSpec) : List String :=
  let pfxs := String.intercalate ", " (b.prefixes.map fun p => s!"\"{p}\"")
  [ "  \"bench_mem_check\": {",
    s!"    \"id\": \"{b.id}\",",
    s!"    \"model\": \"{b.model}\",",
    s!"    \"prefixes\": [{pfxs}],",
    s!"    \"bound\": \"{b.bound}\",",
    s!"    \"desc\": \"{b.desc}\"",
    "  }" ]

def validateSpecs (specs : List BoundSpec) (theorems : List Lean.Name) : Bool :=
  let names := specs.map (·.name)
  let noDupBounds := names.eraseDups.length == names.length
  let thmStrs := theorems.map thmNameStr
  let noDupThms := thmStrs.eraseDups.length == thmStrs.length
  let refsOk := specs.all fun b =>
    theorems.contains b.thm &&
    match b.wThm with
    | none => !b.tight
    | some w => b.tight && theorems.contains w
  noDupBounds && noDupThms && refsOk

def validateZeroHeapSpec (z : ZeroHeapSpec) (specs : List BoundSpec) (theorems : List Lean.Name) : Bool :=
  let hasZeroBound := specs.any fun b => b.name == z.bound && b.value == 0 && b.thm == z.thm
  let hasWorkingBound := specs.any fun b => b.name == z.workingBound && b.value > 0
  theorems.contains z.thm && hasZeroBound && hasWorkingBound

def validateBenchMemSpec (b : BenchMemSpec) (specs : List BoundSpec) : Bool :=
  specs.any fun s => s.name == b.bound

inductive ConstVal where
  | nat (n : Nat)
  | int (i : Int)
  | str (s : String)

instance : Coe Nat ConstVal := ⟨ConstVal.nat⟩
instance : Coe Int ConstVal := ⟨ConstVal.int⟩
instance : Coe String ConstVal := ⟨ConstVal.str⟩
instance : Coe (List (String × Nat)) (List (String × ConstVal)) :=
  ⟨fun xs => xs.map fun (k, v) => (k, .nat v)⟩

def ConstVal.render : ConstVal → String
  | .nat n => toString n
  | .int i => toString i
  | .str s => s!"\"{s}\""

structure CoreConstCheck where
  id : String
  metric : String
  unit : String
  op : String
  cmp : Option String := none
  lhs : String
  rhs : Option String := none
  add : Option String := none
  factors : List String := []
  sumTerms : List String := []
  requiredTheorems : List String := []
  desc : String

def CoreConstCheck.eq (id metric unit lhs rhs desc : String) (requiredTheorems : List String := []) : CoreConstCheck :=
  { id, metric, unit, op := "eq", lhs, rhs := some rhs, requiredTheorems, desc }

def CoreConstCheck.le (id metric unit lhs rhs desc : String) (requiredTheorems : List String := []) : CoreConstCheck :=
  { id, metric, unit, op := "le", lhs, rhs := some rhs, requiredTheorems, desc }

def CoreConstCheck.sum (id metric unit lhs : String) (sumTerms : List String) (desc : String)
    (op : String := "eq") (requiredTheorems : List String := []) : CoreConstCheck :=
  { id, metric, unit, op, lhs, sumTerms, requiredTheorems, desc }

def CoreConstCheck.prod (id metric unit lhs : String) (factors : List String) (desc : String)
    (cmp : Option String := none) (add : Option String := none) (requiredTheorems : List String := []) : CoreConstCheck :=
  { id, metric, unit, op := "prod", cmp, lhs, add, factors, requiredTheorems, desc }

private def renderStrList (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map fun x => s!"\"{x}\"") ++ "]"

private def appendToLast (suffix : String) : List String → List String
  | [] => []
  | [x] => [x ++ suffix]
  | x :: xs => x :: appendToLast suffix xs

def renderCoreConstCheck (c : CoreConstCheck) : List String :=
  let optField (k : String) : Option String → List String
    | some v => [s!"      \"{k}\": \"{v}\""]
    | none => []
  let listField (k : String) (xs : List String) : List String :=
    if xs.isEmpty then [] else [s!"      \"{k}\": {renderStrList xs}"]
  let fields :=
    [ s!"      \"id\": \"{c.id}\"", s!"      \"metric\": \"{c.metric}\"",
      s!"      \"unit\": \"{c.unit}\"", s!"      \"op\": \"{c.op}\"" ] ++
    optField "cmp" c.cmp ++ [ s!"      \"lhs\": \"{c.lhs}\"" ] ++
    optField "rhs" c.rhs ++ optField "add" c.add ++
    listField "factors" c.factors ++ listField "sum_terms" c.sumTerms ++
    listField "required_theorems" c.requiredTheorems ++ [ s!"      \"desc\": \"{c.desc}\"" ]
  [ "    {" ] ++ renderJsonEntries fields ++ [ "    }" ]

def renderCoreConstChecks (checks : List CoreConstCheck) (trailingComma : Bool := false) : List String :=
  let comma := if trailingComma then "," else ""
  if checks.isEmpty then [ s!"  \"core_const_checks\": []{comma}" ]
  else
    let rec go : List CoreConstCheck → List String
      | [] => []
      | [c] => renderCoreConstCheck c
      | c :: cs => appendToLast "," (renderCoreConstCheck c) ++ go cs
    [ "  \"core_const_checks\": [" ] ++ go checks ++ [ s!"  ]{comma}" ]

structure CostBoundsDoc where
  pkg : String
  theorems : List Lean.Name
  constants : List (String × ConstVal)
  bounds : List BoundSpec
  coreConstChecks : List CoreConstCheck := []
  soundnessViolations : Option Nat := none
  extraBeforeChecks : List String := []
  zeroHeapCheck : Option ZeroHeapSpec := none
  benchMemCheck : Option BenchMemSpec := none

def renderCostBoundsJson (doc : CostBoundsDoc) : String :=
  let trailing :=
    (doc.zeroHeapCheck.map renderZeroHeapCheck).toList ++
    (doc.benchMemCheck.map renderBenchMemCheck).toList
  let rec joinSections : List (List String) → List String
    | [] => []
    | [s] => s
    | s :: ss => appendToLast "," s ++ joinSections ss
  let sv := match doc.soundnessViolations with
    | some n => [s!"  \"soundness_violations\": {n},"]
    | none => []
  String.intercalate "\n" (
    [ "{", "  \"schema\": \"lean-cost-bounds-v1\",", s!"  \"package\": \"{doc.pkg}\",",
      "  \"evidence_label\": \"proved\"," ] ++ sv ++ [ "  \"theorems\": [" ] ++
    renderTheoremsLines doc.theorems ++ [ "  ],", "  \"constants\": {" ] ++
    renderJsonEntries (doc.constants.map fun (k, v) => s!"    \"{k}\": {v.render}") ++
    [ "  },", "  \"bounds\": {" ] ++ renderJsonEntries (renderBoundLines doc.bounds) ++
    [ "  },", "  \"tightness\": {" ] ++ renderTightnessLines doc.bounds ++
    [ "  },", "  \"bound_theorems\": {" ] ++ renderBoundTheoremLines doc.bounds ++
    [ "  }," ] ++ doc.extraBeforeChecks ++
    renderCoreConstChecks doc.coreConstChecks (!trailing.isEmpty) ++
    joinSections trailing ++ [ "}" ]
  )

def runCostBoundsMain (prog : String) (doc : CostBoundsDoc) (args : List String)
    (flags : List String := ["--cost-bounds", "bounds"])
    (usageFlags : Option String := none) : IO UInt32 := do
  if let [arg] := args then
    if flags.contains arg then
      IO.println (renderCostBoundsJson doc)
      return 0
  IO.eprintln s!"usage: {prog} <{usageFlags.getD (String.intercalate " | " flags)}>"
  return 2

end BoundEmit
