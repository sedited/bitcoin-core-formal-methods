import BytesUtil
import Settings
import Config
import Args

open BytesUtil
open SettingsModel
open ConfigModel
open ArgsModel

namespace ArgsProofs

private theorem list_cases_last {α : Type} (xs : List α) :
    xs = [] ∨ ∃ init last, xs = init ++ [last] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x rest ih =>
    rcases ih with rfl | ⟨init, last, h⟩
    · exact Or.inr ⟨[], x, rfl⟩
    · exact Or.inr ⟨x :: init, last, by simp [h]⟩

private theorem getLast?_append_singleton {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).getLast? = some x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail => simpa [List.getLast?] using ih

private theorem getLastD_singleton {α : Type} (x d : α) :
    ([x]).getLastD d = x := rfl

private theorem getLastD_append_singleton {α : Type} (xs : List α) (x d : α) :
    (xs ++ [x]).getLastD d = x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simpa [List.getLastD] using ih

theorem trimLeftBy_idempotent (p : UInt8 → Bool) (xs : Bytes) :
    trimLeftBy p (trimLeftBy p xs) = trimLeftBy p xs := by
  induction xs with
  | nil => rfl
  | cons b rest ih =>
    simp only [trimLeftBy]
    split
    · exact ih
    · simp [trimLeftBy, *]

theorem trimConfig_empty : trimConfig [] = [] := rfl

theorem assocFind_set_same {α : Type} (k : Bytes) (v : α) (m : List (Bytes × α)) :
    assocFind k (assocSet k v m) = some v := by
  induction m with
  | nil => simp [assocSet, assocFind]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocSet]
    by_cases h1 : (k == k') = true
    · simp [h1, assocFind]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : bytesLt k k' = true
      · simp [h2, assocFind]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, assocFind]
        have h1' : (k' == k) = false := by
          cases hkeq : (k' == k) with
          | false => rfl
          | true =>
            have : k' = k := beq_iff_eq.mp hkeq
            subst this
            simp at h1
        simp [h1', ih]

theorem assocFind_set_other {α : Type} (k1 k2 : Bytes) (v : α) (m : List (Bytes × α))
    (hne : k1 ≠ k2) :
    assocFind k1 (assocSet k2 v m) = assocFind k1 m := by
  induction m with
  | nil =>
    have hneq : (k2 == k1) = false := beq_false_of_ne hne.symm
    simp [assocSet, assocFind, hneq]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    have h21 : (k2 == k1) = false := beq_false_of_ne hne.symm
    simp only [assocSet]
    by_cases h1 : (k2 == k') = true
    · have hk : k2 = k' := beq_iff_eq.mp h1
      subst hk
      simp [assocFind, h21]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : bytesLt k2 k' = true
      · simp [h2, assocFind, h21]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte, assocFind]
        by_cases h3 : (k' == k1) = true
        · simp [h3]
        · simp [h3, ih]

theorem assocFind_erase_same {α : Type} (k : Bytes) (m : List (Bytes × α)) :
    assocFind k (assocErase k m) = none := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocErase]
    by_cases h : (k == k') = true
    · simp [h, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, assocFind]
      have h' : (k' == k) = false := by
        cases hkeq : (k' == k) with
        | false => rfl
        | true =>
          have : k' = k := beq_iff_eq.mp hkeq
          subst this
          simp at h
      simp [h', ih]

theorem assocFind_erase_other {α : Type} (k1 k2 : Bytes) (m : List (Bytes × α))
    (hne : k1 ≠ k2) :
    assocFind k1 (assocErase k2 m) = assocFind k1 m := by
  induction m with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocErase]
    by_cases h : (k2 == k') = true
    · have hk : k2 = k' := beq_iff_eq.mp h
      subst hk
      have h21 : (k2 == k1) = false := beq_false_of_ne hne.symm
      simp [assocFind, h21, ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, assocFind]
      by_cases h3 : (k' == k1) = true
      · simp [h3]
      · simp [h3, ih]

theorem settingsSpan_negatedAux_le (idx best : Nat) (xs : List SettingsValue)
    (hbest : best ≤ idx) :
    SettingsSpan.negatedAux idx best xs ≤ idx + xs.length := by
  induction xs generalizing idx best with
  | nil => simp [SettingsSpan.negatedAux]; omega
  | cons v rest ih =>
    simp only [SettingsSpan.negatedAux, List.length_cons]
    have hnext : (if v.isFalse then idx + 1 else best) ≤ idx + 1 := by
      split <;> omega
    have h := ih (idx + 1) (if v.isFalse then idx + 1 else best) hnext
    omega

theorem settingsSpan_negated_le_length (xs : List SettingsValue) :
    SettingsSpan.negated xs ≤ xs.length := by
  simpa [SettingsSpan.negated] using settingsSpan_negatedAux_le 0 0 xs (Nat.le_refl 0)

theorem settingsSpan_negatedAux_last_false (idx best : Nat) (xs : List SettingsValue) :
    SettingsSpan.negatedAux idx best (xs ++ [.vbool false]) = idx + xs.length + 1 := by
  induction xs generalizing idx best with
  | nil => simp [SettingsSpan.negatedAux, SettingsValue.isFalse]
  | cons v rest ih =>
    simp only [List.cons_append, SettingsSpan.negatedAux, List.length_cons]
    have h := ih (idx + 1) (if v.isFalse then idx + 1 else best)
    omega

theorem settingsSpan_negatedAux_no_false (idx best : Nat) (xs : List SettingsValue)
    (h : ∀ v ∈ xs, v.isFalse = false) :
    SettingsSpan.negatedAux idx best xs = best := by
  induction xs generalizing idx best with
  | nil => rfl
  | cons v rest ih =>
    have hv : v.isFalse = false := h v (List.mem_cons_self ..)
    have hrest : ∀ u ∈ rest, u.isFalse = false := fun u hu => h u (List.mem_cons_of_mem _ hu)
    simp [SettingsSpan.negatedAux, hv, ih (idx + 1) best hrest]

theorem settingsSpan_negated_no_false (xs : List SettingsValue)
    (h : ∀ v ∈ xs, v.isFalse = false) :
    SettingsSpan.negated xs = 0 :=
  settingsSpan_negatedAux_no_false 0 0 xs h

theorem settingsSpan_lastNegated_implies_empty (xs : List SettingsValue)
    (h : SettingsSpan.lastNegated xs = true) :
    SettingsSpan.empty xs = true := by
  simp [SettingsSpan.empty, h]

theorem settingsSpan_lastNegated_active_empty (xs : List SettingsValue)
    (h : SettingsSpan.lastNegated xs = true) :
    SettingsSpan.active xs = [] := by
  rcases list_cases_last xs with rfl | ⟨init, last, rfl⟩
  · simp [SettingsSpan.lastNegated] at h
  · simp only [SettingsSpan.lastNegated, getLast?_append_singleton] at h
    cases last with
    | vbool b =>
      cases b with
      | true => simp at h
      | false =>
        simp only [SettingsSpan.active, SettingsSpan.negated]
        rw [settingsSpan_negatedAux_last_false]
        exact List.drop_eq_nil_of_le (by simp)
    | _ => simp at h

private theorem settingsSpan_negatedAux_last_nonfalse (idx best : Nat) (ys : List SettingsValue)
    (last : SettingsValue) (hlf : last.isFalse = false) (hb : best ≤ idx) :
    SettingsSpan.negatedAux idx best (ys ++ [last]) ≤ idx + ys.length := by
  induction ys generalizing idx best with
  | nil => simp [SettingsSpan.negatedAux, hlf]; omega
  | cons v r ih =>
    simp only [List.cons_append, SettingsSpan.negatedAux, List.length_cons]
    have hnext : (if v.isFalse then idx + 1 else best) ≤ idx + 1 := by split <;> omega
    have := ih (idx + 1) _ hnext
    omega

theorem settingsSpan_empty_iff_active_empty (xs : List SettingsValue) :
    SettingsSpan.empty xs = (SettingsSpan.active xs).isEmpty := by
  rcases list_cases_last xs with rfl | ⟨init, last, rfl⟩
  · rfl
  · cases last with
    | vbool b =>
      cases b with
      | false =>
        have hln : SettingsSpan.lastNegated (init ++ [.vbool false]) = true := by
          simp [SettingsSpan.lastNegated]
        rw [settingsSpan_lastNegated_implies_empty _ hln, settingsSpan_lastNegated_active_empty _ hln]
        rfl
      | true =>
        have hln : SettingsSpan.lastNegated (init ++ [.vbool true]) = false := by
          simp [SettingsSpan.lastNegated]
        have hneg : SettingsSpan.negated (init ++ [.vbool true]) ≤ init.length := by
          simpa [SettingsSpan.negated] using
            settingsSpan_negatedAux_last_nonfalse 0 0 init (SettingsValue.vbool true) rfl (Nat.le_refl 0)
        have hlen : (SettingsSpan.active (init ++ [.vbool true])).length > 0 := by
          simp [SettingsSpan.active, List.length_drop]; omega
        have hact : (SettingsSpan.active (init ++ [.vbool true])).isEmpty = false := by
          cases h : SettingsSpan.active (init ++ [.vbool true]) with
          | nil => rw [h] at hlen; simp at hlen
          | cons _ _ => rfl
        simp [SettingsSpan.empty, hln, hact]
    | vnull =>
      have hln : SettingsSpan.lastNegated (init ++ [.vnull]) = false := by
        simp [SettingsSpan.lastNegated]
      have hneg : SettingsSpan.negated (init ++ [.vnull]) ≤ init.length := by
        simpa [SettingsSpan.negated] using
          settingsSpan_negatedAux_last_nonfalse 0 0 init .vnull rfl (Nat.le_refl 0)
      have hlen : (SettingsSpan.active (init ++ [.vnull])).length > 0 := by
        simp [SettingsSpan.active, List.length_drop]; omega
      have hact : (SettingsSpan.active (init ++ [.vnull])).isEmpty = false := by
        cases h : SettingsSpan.active (init ++ [.vnull]) with
        | nil => rw [h] at hlen; simp at hlen
        | cons _ _ => rfl
      simp [SettingsSpan.empty, hln, hact]
    | vstr s =>
      have hln : SettingsSpan.lastNegated (init ++ [.vstr s]) = false := by
        simp [SettingsSpan.lastNegated]
      have hneg : SettingsSpan.negated (init ++ [.vstr s]) ≤ init.length := by
        simpa [SettingsSpan.negated] using
          settingsSpan_negatedAux_last_nonfalse 0 0 init (.vstr s) rfl (Nat.le_refl 0)
      have hlen : (SettingsSpan.active (init ++ [.vstr s])).length > 0 := by
        simp [SettingsSpan.active, List.length_drop]; omega
      have hact : (SettingsSpan.active (init ++ [.vstr s])).isEmpty = false := by
        cases h : SettingsSpan.active (init ++ [.vstr s]) with
        | nil => rw [h] at hlen; simp at hlen
        | cons _ _ => rfl
      simp [SettingsSpan.empty, hln, hact]
    | vnum s =>
      have hln : SettingsSpan.lastNegated (init ++ [.vnum s]) = false := by
        simp [SettingsSpan.lastNegated]
      have hneg : SettingsSpan.negated (init ++ [.vnum s]) ≤ init.length := by
        simpa [SettingsSpan.negated] using
          settingsSpan_negatedAux_last_nonfalse 0 0 init (.vnum s) rfl (Nat.le_refl 0)
      have hlen : (SettingsSpan.active (init ++ [.vnum s])).length > 0 := by
        simp [SettingsSpan.active, List.length_drop]; omega
      have hact : (SettingsSpan.active (init ++ [.vnum s])).isEmpty = false := by
        cases h : SettingsSpan.active (init ++ [.vnum s]) with
        | nil => rw [h] at hlen; simp at hlen
        | cons _ _ => rfl
      simp [SettingsSpan.empty, hln, hact]
    | varr elems =>
      have hln : SettingsSpan.lastNegated (init ++ [.varr elems]) = false := by
        simp [SettingsSpan.lastNegated]
      have hneg : SettingsSpan.negated (init ++ [.varr elems]) ≤ init.length := by
        simpa [SettingsSpan.negated] using
          settingsSpan_negatedAux_last_nonfalse 0 0 init (.varr elems) rfl (Nat.le_refl 0)
      have hlen : (SettingsSpan.active (init ++ [.varr elems])).length > 0 := by
        simp [SettingsSpan.active, List.length_drop]; omega
      have hact : (SettingsSpan.active (init ++ [.varr elems])).isEmpty = false := by
        cases h : SettingsSpan.active (init ++ [.varr elems]) with
        | nil => rw [h] at hlen; simp at hlen
        | cons _ _ => rfl
      simp [SettingsSpan.empty, hln, hact]
    | vobj kvs =>
      have hln : SettingsSpan.lastNegated (init ++ [.vobj kvs]) = false := by
        simp [SettingsSpan.lastNegated]
      have hneg : SettingsSpan.negated (init ++ [.vobj kvs]) ≤ init.length := by
        simpa [SettingsSpan.negated] using
          settingsSpan_negatedAux_last_nonfalse 0 0 init (.vobj kvs) rfl (Nat.le_refl 0)
      have hlen : (SettingsSpan.active (init ++ [.vobj kvs])).length > 0 := by
        simp [SettingsSpan.active, List.length_drop]; omega
      have hact : (SettingsSpan.active (init ++ [.vobj kvs])).isEmpty = false := by
        cases h : SettingsSpan.active (init ++ [.vobj kvs]) with
        | nil => rw [h] at hlen; simp at hlen
        | cons _ _ => rfl
      simp [SettingsSpan.empty, hln, hact]

theorem settingsSpan_single_nonfalse (v : SettingsValue) (h : v.isFalse = false) :
    SettingsSpan.empty [v] = false ∧ SettingsSpan.active [v] = [v] := by
  have hln : SettingsSpan.lastNegated [v] = false := by
    cases v with
    | vbool b => cases b <;> simp_all [SettingsValue.isFalse, SettingsSpan.lastNegated]
    | _ => rfl
  have hneg : SettingsSpan.negated [v] = 0 := by
    simp [SettingsSpan.negated, SettingsSpan.negatedAux, h]
  constructor
  · simp [SettingsSpan.empty, hln]
  · simp [SettingsSpan.active, hneg]

private def optSpan (o : Option (List SettingsValue)) (src : Source) : List (List SettingsValue × Source) :=
  match o with
  | some vs => [(vs, src)]
  | none => []

private def forcedSrc (s : Settings) (name : Bytes) : Option (List SettingsValue) :=
  match assocFind name s.forcedSettings with
  | some v => some [v]
  | none => none

private def cliSrc (s : Settings) (name : Bytes) : Option (List SettingsValue) :=
  assocFind name s.commandLineOptions

private def rwSrc (s : Settings) (name : Bytes) : Option (List SettingsValue) :=
  match assocFind name s.rwSettings with
  | some v => some [v]
  | none => none

private def netSrc (s : Settings) (sec name : Bytes) : Option (List SettingsValue) :=
  if !sec.isEmpty then
    match assocFind sec s.roConfig with
    | some m => assocFind name m
    | none => none
  else none

private def defSrc (s : Settings) (name : Bytes) : Option (List SettingsValue) :=
  match assocFind [] s.roConfig with
  | some m => assocFind name m
  | none => none

private def mergeSources (s : Settings) (sec name : Bytes) : List (List SettingsValue × Source) :=
  optSpan (forcedSrc s name) .forced ++
  optSpan (cliSrc s name) .commandLine ++
  optSpan (rwSrc s name) .rwSettings ++
  optSpan (netSrc s sec name) .configFileNetworkSection ++
  optSpan (defSrc s name) .configFileDefaultSection

private theorem foldl_optSpan {α : Type} (o : Option (List SettingsValue)) (src : Source)
    (init : α) (fn : α → List SettingsValue → Source → α) :
    (optSpan o src).foldl (fun acc p => fn acc p.1 p.2) init =
      match o with
      | some vs => fn init vs src
      | none => init := by
  cases o <;> rfl

private theorem mergeSettings_eq_foldl {α : Type} (s : Settings) (sec name : Bytes) (init : α)
    (fn : α → List SettingsValue → Source → α) :
    mergeSettings s sec name init fn =
      (mergeSources s sec name).foldl (fun acc p => fn acc p.1 p.2) init := by
  unfold mergeSources
  simp only [List.foldl_append, foldl_optSpan]
  unfold mergeSettings forcedSrc cliSrc rwSrc netSrc defSrc
  have h1 : ∀ (a : α),
      (match (match assocFind name s.forcedSettings with | some v => some [v] | none => none) with
       | some vs => fn a vs .forced | none => a) =
      (match assocFind name s.forcedSettings with | some v => fn a [v] .forced | none => a) := by
    intro a; cases assocFind name s.forcedSettings <;> rfl
  have h3 : ∀ (a : α),
      (match (match assocFind name s.rwSettings with | some v => some [v] | none => none) with
       | some vs => fn a vs .rwSettings | none => a) =
      (match assocFind name s.rwSettings with | some v => fn a [v] .rwSettings | none => a) := by
    intro a; cases assocFind name s.rwSettings <;> rfl
  have h4 : ∀ (a : α),
      (match (if !sec.isEmpty then (match assocFind sec s.roConfig with | some m => assocFind name m | none => none) else none) with
       | some vs => fn a vs .configFileNetworkSection | none => a) =
      (if !sec.isEmpty then
         (match assocFind sec s.roConfig with
          | some m => (match assocFind name m with | some vs => fn a vs .configFileNetworkSection | none => a)
          | none => a)
       else a) := by
    intro a
    cases hsec : sec.isEmpty
    · simp only [Bool.not_false, ↓reduceIte]
      cases assocFind sec s.roConfig with
      | none => rfl
      | some m => cases assocFind name m <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have h5 : ∀ (a : α),
      (match (match assocFind [] s.roConfig with | some m => assocFind name m | none => none) with
       | some vs => fn a vs .configFileDefaultSection | none => a) =
      (match assocFind [] s.roConfig with
       | some m => (match assocFind name m with | some vs => fn a vs .configFileDefaultSection | none => a)
       | none => a) := by
    intro a
    cases assocFind [] s.roConfig with
    | none => rfl
    | some m => cases assocFind name m <;> rfl
  simp only [h1, h3, h4, h5]
  rfl

private theorem foldl_fixed {α β : Type} (f : α → β → α) (a : α) (xs : List β)
    (h : ∀ x ∈ xs, f a x = a) :
    xs.foldl f a = a := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [h x (List.mem_cons_self ..)]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem foldl_inv {α β : Type} (P : α → Prop) (f : α → β → α) (a : α) (xs : List β)
    (ha : P a) (hstep : ∀ acc x, P acc → P (f acc x)) :
    P (xs.foldl f a) := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (f a x) (hstep a x ha)

private def getSettingStep (ignDef ignNonp getChain : Bool) (st : SettingsValue × Bool)
    (span : List SettingsValue) (source : Source) : SettingsValue × Bool :=
  let (res, done) := st
  let neverIgnoreNegated := SettingsSpan.lastNegated span
  let reversePrecedence :=
    (source == .configFileNetworkSection || source == .configFileDefaultSection) && !getChain
  let skipNegatedCommandLine := getChain
  if done then (res, true)
  else if ignDef && source == .configFileDefaultSection && !neverIgnoreNegated then
    (res, false)
  else if ignNonp && (source == .commandLine || source == .forced) then
    (res, false)
  else if skipNegatedCommandLine && SettingsSpan.lastNegated span then
    (res, false)
  else if !(SettingsSpan.empty span) then
    let act := SettingsSpan.active span
    let chosen :=
      if reversePrecedence then act.headD .vnull
      else act.getLastD .vnull
    (chosen, true)
  else if SettingsSpan.lastNegated span then
    (.vbool false, true)
  else
    (res, false)

private theorem getSetting_eq_foldl (s : Settings) (sec name : Bytes)
    (ignDef ignNonp getChain : Bool) :
    getSetting s sec name ignDef ignNonp getChain =
      ((mergeSources s sec name).foldl
        (fun acc p => getSettingStep ignDef ignNonp getChain acc p.1 p.2)
        (.vnull, false)).1 := by
  unfold getSetting
  rw [mergeSettings_eq_foldl]
  rfl

private theorem getSettingStep_done (ignDef ignNonp getChain : Bool) (v : SettingsValue)
    (sp : List SettingsValue) (src : Source) :
    getSettingStep ignDef ignNonp getChain (v, true) sp src = (v, true) := rfl

private def getSettingsListStep (ignDef : Bool) (st : List SettingsValue × Bool × Bool)
    (span : List SettingsValue) (source : Source) : List SettingsValue × Bool × Bool :=
  let (res, done, prevNegEmpty) := st
  let addZombieConfigValues :=
    (source == .configFileNetworkSection || source == .configFileDefaultSection) && !prevNegEmpty
  if ignoreDefaultSectionConfig ignDef source then
    (res, done, prevNegEmpty)
  else
    let res' :=
      if !done || addZombieConfigValues then
        res ++ (SettingsSpan.active span).flatMap fun v =>
          match v with
          | .varr elems => elems
          | other => [other]
      else res
    let done' := done || (SettingsSpan.negated span > 0) || (source == .forced)
    let prevNegEmpty' := prevNegEmpty || (SettingsSpan.lastNegated span && res'.isEmpty)
    (res', done', prevNegEmpty')
where
  ignoreDefaultSectionConfig (ignDef : Bool) (source : Source) : Bool :=
    ignDef && source == .configFileDefaultSection

private theorem getSettingsList_eq_foldl (s : Settings) (sec name : Bytes) (ignDef : Bool) :
    getSettingsList s sec name ignDef =
      ((mergeSources s sec name).foldl
        (fun acc p => getSettingsListStep ignDef acc p.1 p.2)
        ([], false, false)).1 := by
  unfold getSettingsList
  rw [mergeSettings_eq_foldl]
  rfl

private theorem getSettingsListStep_done_neg_empty (ignDef : Bool)
    (sp : List SettingsValue) (src : Source) :
    getSettingsListStep ignDef ([], true, true) sp src = ([], true, true) := by
  unfold getSettingsListStep getSettingsListStep.ignoreDefaultSectionConfig
  by_cases h : (ignDef && src == .configFileDefaultSection) = true <;> simp [h]

private def onlyDefStep (st : Bool × Bool) (span : List SettingsValue) (source : Source) : Bool × Bool :=
  let (hd, ho) := st
  if SettingsSpan.empty span then (hd, ho)
  else if source == .configFileDefaultSection then (true, ho)
  else (hd, true)

private theorem onlyHasDefaultSectionSetting_eq_foldl (s : Settings) (sec name : Bytes) :
    onlyHasDefaultSectionSetting s sec name =
      let st := (mergeSources s sec name).foldl (fun acc p => onlyDefStep acc p.1 p.2) (false, false)
      st.1 && !st.2 := by
  unfold onlyHasDefaultSectionSetting
  rw [mergeSettings_eq_foldl]
  rfl

theorem mergeSettings_empty_sources {α : Type} (s : Settings) (sec name : Bytes) (init : α)
    (fn : α → List SettingsValue → Source → α)
    (h1 : assocFind name s.forcedSettings = none)
    (h2 : assocFind name s.commandLineOptions = none)
    (h3 : assocFind name s.rwSettings = none)
    (h4 : assocFind sec s.roConfig = none ∨ sec = [])
    (h5 : assocFind [] s.roConfig = none) :
    mergeSettings s sec name init fn = init := by
  rw [mergeSettings_eq_foldl]
  have hnet : netSrc s sec name = none := by
    unfold netSrc
    rcases h4 with h4a | h4b
    · by_cases he : sec.isEmpty <;> simp [he, h4a]
    · subst h4b; simp
  simp [mergeSources, forcedSrc, cliSrc, rwSrc, defSrc, optSpan, h1, h2, h3, hnet, h5]

theorem getSetting_absent (s : Settings) (sec name : Bytes)
    (ignDef ignNonp getChain : Bool)
    (h1 : assocFind name s.forcedSettings = none)
    (h2 : assocFind name s.commandLineOptions = none)
    (h3 : assocFind name s.rwSettings = none)
    (h4 : assocFind sec s.roConfig = none ∨ sec = [])
    (h5 : assocFind [] s.roConfig = none) :
    getSetting s sec name ignDef ignNonp getChain = .vnull := by
  unfold getSetting
  rw [mergeSettings_empty_sources s sec name _ _ h1 h2 h3 h4 h5]

theorem getSetting_forced_precedence (s : Settings) (sec name : Bytes) (v : SettingsValue)
    (ignDef : Bool)
    (hforced : assocFind name s.forcedSettings = some v)
    (hnf : v.isFalse = false) :
    getSetting s sec name ignDef false false = v := by
  rw [getSetting_eq_foldl]
  unfold mergeSources
  simp only [forcedSrc, hforced, optSpan, List.cons_append, List.nil_append, List.foldl_cons]
  obtain ⟨hempty, hact⟩ := settingsSpan_single_nonfalse v hnf
  have hstep : getSettingStep ignDef false false (.vnull, false) [v] .forced = (v, true) := by
    unfold getSettingStep
    simp only [hempty, hact, getLastD_singleton]
    cases ignDef <;> rfl
  rw [hstep]
  rw [foldl_fixed _ (v, true) _ (fun p _ => getSettingStep_done ignDef false false v p.1 p.2)]

theorem getSetting_forced_negation_dominance (s : Settings) (sec name : Bytes)
    (ignDef : Bool)
    (hforced : assocFind name s.forcedSettings = some (.vbool false)) :
    getSetting s sec name ignDef false false = .vbool false := by
  rw [getSetting_eq_foldl]
  unfold mergeSources
  simp only [forcedSrc, hforced, optSpan, List.cons_append, List.nil_append, List.foldl_cons]
  have hstep : getSettingStep ignDef false false (.vnull, false) [.vbool false] .forced = (.vbool false, true) := by
    cases ignDef <;> rfl
  rw [hstep]
  rw [foldl_fixed (fun acc (p : List SettingsValue × Source) => getSettingStep ignDef false false acc p.1 p.2)
    (.vbool false, true) _ (fun p _ => getSettingStep_done ignDef false false (.vbool false) p.1 p.2)]

theorem getSetting_cli_overrides_rw_and_config (s : Settings) (sec name : Bytes)
    (cliVals : List SettingsValue) (v : SettingsValue) (ignDef : Bool)
    (hnoForced : assocFind name s.forcedSettings = none)
    (hcli : assocFind name s.commandLineOptions = some (cliVals ++ [v]))
    (hnf : v.isFalse = false) :
    getSetting s sec name ignDef false false = v := by
  rw [getSetting_eq_foldl]
  unfold mergeSources
  simp only [forcedSrc, hnoForced, cliSrc, hcli, optSpan, List.nil_append, List.cons_append, List.foldl_cons]
  have hln : SettingsSpan.lastNegated (cliVals ++ [v]) = false := by
    simp only [SettingsSpan.lastNegated, getLast?_append_singleton]
    cases v with
    | vbool b => cases b <;> simp_all [SettingsValue.isFalse]
    | _ => rfl
  have hempty : SettingsSpan.empty (cliVals ++ [v]) = false := by
    simp [SettingsSpan.empty, hln]
  have hlast : (SettingsSpan.active (cliVals ++ [v])).getLastD .vnull = v := by
    have hnegle : SettingsSpan.negated (cliVals ++ [v]) ≤ cliVals.length := by
      simpa [SettingsSpan.negated] using
        settingsSpan_negatedAux_last_nonfalse 0 0 cliVals v hnf (Nat.le_refl 0)
    have hdrop : (cliVals ++ [v]).drop (SettingsSpan.negated (cliVals ++ [v])) =
        cliVals.drop (SettingsSpan.negated (cliVals ++ [v])) ++ [v] := by
      rw [List.drop_append]
      have : SettingsSpan.negated (cliVals ++ [v]) - cliVals.length = 0 := by omega
      rw [this, List.drop_zero]
    simp only [SettingsSpan.active, hdrop, getLastD_append_singleton]
  have hstep : getSettingStep ignDef false false (.vnull, false) (cliVals ++ [v]) .commandLine = (v, true) := by
    unfold getSettingStep
    simp only [hempty, hlast]
    cases ignDef <;> rfl
  rw [hstep]
  rw [foldl_fixed _ (v, true) _ (fun p _ => getSettingStep_done ignDef false false v p.1 p.2)]

theorem getSetting_cli_negation_dominance (s : Settings) (sec name : Bytes)
    (cliVals : List SettingsValue) (ignDef : Bool)
    (hnoForced : assocFind name s.forcedSettings = none)
    (hcli : assocFind name s.commandLineOptions = some (cliVals ++ [.vbool false])) :
    getSetting s sec name ignDef false false = .vbool false := by
  rw [getSetting_eq_foldl]
  unfold mergeSources
  simp only [forcedSrc, hnoForced, cliSrc, hcli, optSpan, List.nil_append, List.cons_append, List.foldl_cons]
  have hln : SettingsSpan.lastNegated (cliVals ++ [.vbool false]) = true := by
    simp [SettingsSpan.lastNegated]
  have hempty : SettingsSpan.empty (cliVals ++ [.vbool false]) = true :=
    settingsSpan_lastNegated_implies_empty _ hln
  have hstep : getSettingStep ignDef false false (.vnull, false) (cliVals ++ [.vbool false]) .commandLine = (.vbool false, true) := by
    unfold getSettingStep
    simp only [hempty, hln]
    cases ignDef <;> rfl
  rw [hstep]
  rw [foldl_fixed (fun acc (p : List SettingsValue × Source) => getSettingStep ignDef false false acc p.1 p.2)
    (.vbool false, true) _ (fun p _ => getSettingStep_done ignDef false false (.vbool false) p.1 p.2)]

theorem getSetting_rw_overrides_config (s : Settings) (sec name : Bytes) (v : SettingsValue)
    (ignDef ignNonp : Bool)
    (hnoForced : assocFind name s.forcedSettings = none)
    (hnoCli : assocFind name s.commandLineOptions = none)
    (hrw : assocFind name s.rwSettings = some v)
    (hnf : v.isFalse = false) :
    getSetting s sec name ignDef ignNonp false = v := by
  rw [getSetting_eq_foldl]
  unfold mergeSources
  simp only [forcedSrc, hnoForced, cliSrc, hnoCli, rwSrc, hrw, optSpan, List.nil_append, List.cons_append, List.foldl_cons]
  obtain ⟨hempty, hact⟩ := settingsSpan_single_nonfalse v hnf
  have hstep : getSettingStep ignDef ignNonp false (.vnull, false) [v] .rwSettings = (v, true) := by
    unfold getSettingStep
    simp only [hempty, hact, getLastD_singleton]
    cases ignDef <;> cases ignNonp <;> rfl
  rw [hstep]
  rw [foldl_fixed _ (v, true) _ (fun p _ => getSettingStep_done ignDef ignNonp false v p.1 p.2)]

theorem getSetting_network_overrides_default (s : Settings) (sec name : Bytes)
    (v : SettingsValue) (rest : List SettingsValue) (ignDef ignNonp : Bool)
    (hsecNe : sec.isEmpty = false)
    (hnoForced : assocFind name s.forcedSettings = none)
    (hnoCli : assocFind name s.commandLineOptions = none)
    (hnoRw : assocFind name s.rwSettings = none)
    (hnet : ∃ m, assocFind sec s.roConfig = some m ∧ assocFind name m = some (v :: rest))
    (hnf : ∀ u ∈ v :: rest, u.isFalse = false) :
    getSetting s sec name ignDef ignNonp false = v := by
  rcases hnet with ⟨m, hm, hmv⟩
  rw [getSetting_eq_foldl]
  unfold mergeSources
  have hnetSrc : netSrc s sec name = some (v :: rest) := by
    simp [netSrc, hsecNe, hm, hmv]
  simp only [forcedSrc, hnoForced, cliSrc, hnoCli, rwSrc, hnoRw, hnetSrc, optSpan,
    List.nil_append, List.cons_append, List.foldl_cons]
  have hneg : SettingsSpan.negated (v :: rest) = 0 := settingsSpan_negated_no_false (v :: rest) hnf
  have hact : SettingsSpan.active (v :: rest) = v :: rest := by
    simp [SettingsSpan.active, hneg]
  have hempty : SettingsSpan.empty (v :: rest) = false := by
    rw [settingsSpan_empty_iff_active_empty, hact]; rfl
  have hstep : getSettingStep ignDef ignNonp false (.vnull, false) (v :: rest) .configFileNetworkSection = (v, true) := by
    unfold getSettingStep
    simp only [hempty, hact, List.headD_cons]
    cases ignDef <;> cases ignNonp <;> rfl
  rw [hstep]
  rw [foldl_fixed _ (v, true) _ (fun p _ => getSettingStep_done ignDef ignNonp false v p.1 p.2)]

theorem getSetting_ignoreNonpersistent_ignores_forced_and_cli (s : Settings) (sec name : Bytes)
    (ignDef getChain : Bool) :
    getSetting s sec name ignDef true getChain =
      getSetting { s with forcedSettings := [], commandLineOptions := [] } sec name ignDef true getChain := by
  rw [getSetting_eq_foldl, getSetting_eq_foldl]
  unfold mergeSources
  simp only [List.foldl_append, foldl_optSpan]
  have hf : (match forcedSrc s name with
      | some vs => getSettingStep ignDef true getChain (.vnull, false) vs .forced
      | none => (.vnull, false)) = (.vnull, false) := by
    cases forcedSrc s name with
    | none => rfl
    | some vs => unfold getSettingStep; cases ignDef <;> rfl
  have hc : (match cliSrc s name with
      | some vs => getSettingStep ignDef true getChain (.vnull, false) vs .commandLine
      | none => (.vnull, false)) = (.vnull, false) := by
    cases cliSrc s name with
    | none => rfl
    | some vs => unfold getSettingStep; cases ignDef <;> rfl
  have hf0 : forcedSrc { s with forcedSettings := [], commandLineOptions := [] } name = none := rfl
  have hc0 : cliSrc { s with forcedSettings := [], commandLineOptions := [] } name = none := rfl
  rw [hf, hc, hf0, hc0]
  rfl

theorem getSettingsList_absent (s : Settings) (sec name : Bytes) (ignDef : Bool)
    (h1 : assocFind name s.forcedSettings = none)
    (h2 : assocFind name s.commandLineOptions = none)
    (h3 : assocFind name s.rwSettings = none)
    (h4 : assocFind sec s.roConfig = none ∨ sec = [])
    (h5 : assocFind [] s.roConfig = none) :
    getSettingsList s sec name ignDef = [] := by
  unfold getSettingsList
  rw [mergeSettings_empty_sources s sec name _ _ h1 h2 h3 h4 h5]

theorem getSettingsList_cli_negation_clears_lower (s : Settings) (sec name : Bytes)
    (cliVals : List SettingsValue) (ignDef : Bool)
    (hnoForced : assocFind name s.forcedSettings = none)
    (hcli : assocFind name s.commandLineOptions = some (cliVals ++ [.vbool false])) :
    getSettingsList s sec name ignDef = [] := by
  rw [getSettingsList_eq_foldl]
  unfold mergeSources
  simp only [forcedSrc, hnoForced, cliSrc, hcli, optSpan, List.nil_append, List.cons_append, List.foldl_cons]
  have hln : SettingsSpan.lastNegated (cliVals ++ [.vbool false]) = true := by
    simp [SettingsSpan.lastNegated]
  have hact : SettingsSpan.active (cliVals ++ [.vbool false]) = [] :=
    settingsSpan_lastNegated_active_empty _ hln
  have hneg : SettingsSpan.negated (cliVals ++ [.vbool false]) > 0 := by
    simp only [SettingsSpan.negated]
    rw [settingsSpan_negatedAux_last_false]
    omega
  have hstep : getSettingsListStep ignDef ([], false, false) (cliVals ++ [.vbool false]) .commandLine = ([], true, true) := by
    unfold getSettingsListStep getSettingsListStep.ignoreDefaultSectionConfig
    simp only [hact, hln, hneg, List.flatMap_nil, List.append_nil, decide_true]
    cases ignDef <;> rfl
  rw [hstep]
  rw [foldl_fixed _ ([], true, true) _ (fun p _ => getSettingsListStep_done_neg_empty ignDef p.1 p.2)]

theorem getSetting_getSettingsList_cli_consistent (name : Bytes) (v : SettingsValue)
    (hnonarr : ∀ elems, v ≠ .varr elems) (hnf : v.isFalse = false) :
    let s : Settings := { commandLineOptions := [(name, [v])] }
    getSetting s [] name false false false = v ∧
    getSettingsList s [] name false = [v] := by
  intro s
  have hfind : assocFind name s.commandLineOptions = some [v] := by
    simp [s, assocFind]
  obtain ⟨_, hact⟩ := settingsSpan_single_nonfalse v hnf
  have h1 : getSetting s [] name false false false = v :=
    getSetting_cli_overrides_rw_and_config s [] name [] v false rfl hfind hnf
  have h2 : getSettingsList s [] name false = [v] := by
    rw [getSettingsList_eq_foldl]
    have hms : mergeSources s [] name = [([v], .commandLine)] := by
      simp [mergeSources, forcedSrc, cliSrc, rwSrc, netSrc, defSrc, optSpan, s, assocFind]
    rw [hms]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold getSettingsListStep getSettingsListStep.ignoreDefaultSectionConfig
    simp only [hact, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    cases v with
    | varr elems => exact absurd rfl (hnonarr elems)
    | _ => rfl
  exact ⟨h1, h2⟩

theorem onlyHasDefaultSectionSetting_characterization (s : Settings) (sec name : Bytes)
    (hnoForced : assocFind name s.forcedSettings = none)
    (hnoCli : assocFind name s.commandLineOptions = none)
    (hnoRw : assocFind name s.rwSettings = none)
    (hnoNet : sec = [] ∨ assocFind sec s.roConfig = none) :
    onlyHasDefaultSectionSetting s sec name =
      match assocFind [] s.roConfig with
      | some dm =>
        match assocFind name dm with
        | some vs => !(SettingsSpan.empty vs)
        | none => false
      | none => false := by
  rw [onlyHasDefaultSectionSetting_eq_foldl]
  have hnet : netSrc s sec name = none := by
    unfold netSrc
    rcases hnoNet with rfl | hnone
    · simp
    · by_cases he : sec.isEmpty <;> simp [he, hnone]
  have hms : mergeSources s sec name = optSpan (defSrc s name) .configFileDefaultSection := by
    simp [mergeSources, forcedSrc, cliSrc, rwSrc, optSpan, hnoForced, hnoCli, hnoRw, hnet]
  rw [hms, foldl_optSpan]
  unfold defSrc
  cases assocFind [] s.roConfig with
  | none => rfl
  | some dm =>
    dsimp only
    cases assocFind name dm with
    | none => rfl
    | some vs =>
      dsimp only
      unfold onlyDefStep
      cases SettingsSpan.empty vs <;> rfl

theorem onlyHasDefaultSectionSetting_false_when_cli_nonempty (s : Settings) (sec name : Bytes)
    (vs : List SettingsValue)
    (hcli : assocFind name s.commandLineOptions = some vs)
    (hne : SettingsSpan.empty vs = false) :
    onlyHasDefaultSectionSetting s sec name = false := by
  rw [onlyHasDefaultSectionSetting_eq_foldl]
  unfold mergeSources
  simp only [List.foldl_append, cliSrc, hcli, optSpan, List.foldl_cons, List.foldl_nil]
  let st1 := (optSpan (forcedSrc s name) .forced).foldl (fun acc p => onlyDefStep acc p.1 p.2) (false, false)
  let st2 := onlyDefStep st1 vs .commandLine
  let st3 := (optSpan (rwSrc s name) .rwSettings).foldl (fun acc p => onlyDefStep acc p.1 p.2) st2
  let st4 := (optSpan (netSrc s sec name) .configFileNetworkSection).foldl (fun acc p => onlyDefStep acc p.1 p.2) st3
  let st5 := (optSpan (defSrc s name) .configFileDefaultSection).foldl (fun acc p => onlyDefStep acc p.1 p.2) st4
  have hs2 : st2.2 = true := by
    change (onlyDefStep st1 vs .commandLine).2 = true
    unfold onlyDefStep
    simp only [hne]
    rfl
  have hpres : ∀ (st : Bool × Bool) (p : List SettingsValue × Source),
      st.2 = true → (onlyDefStep st p.1 p.2).2 = true := by
    intro st p hst
    unfold onlyDefStep
    by_cases he : SettingsSpan.empty p.1 = true
    · simp [he, hst]
    · by_cases hd : (p.2 == .configFileDefaultSection) = true <;> simp [he, hd, hst]
  have hs3 : st3.2 = true := foldl_inv (fun st => st.2 = true) _ st2 _ hs2 hpres
  have hs4 : st4.2 = true := foldl_inv (fun st => st.2 = true) _ st3 _ hs3 hpres
  have hs5 : st5.2 = true := foldl_inv (fun st => st.2 = true) _ st4 _ hs4 hpres
  change (st5.1 && !st5.2) = false
  simp [hs5]

theorem readSettings_rejects_non_object (xs : Bytes) (v : SettingsValue)
    (hp : parseJson xs = some v) (hno : v.isObject = false) :
    readSettings xs = none := by
  unfold readSettings
  rw [hp]
  cases v <;> simp_all [SettingsValue.isObject]

private theorem insertUniqueSettings_none_of_mem_acc (acc kvs : List (Bytes × SettingsValue))
    (k : Bytes) (v0 v : SettingsValue)
    (hacc : assocFind k acc = some v0) (hmem : (k, v) ∈ kvs) :
    insertUniqueSettings acc kvs = none := by
  induction kvs generalizing acc with
  | nil => cases hmem
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [insertUniqueSettings]
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with hk hv
      subst hk
      simp [hacc]
    · cases hf : assocFind k' acc with
      | some _ => rfl
      | none =>
        have hne : k ≠ k' := by
          intro h; subst h; rw [hacc] at hf; cases hf
        exact ih (assocSet k' v' acc) (by rw [assocFind_set_other k k' v' acc hne]; exact hacc) htail

theorem insertUniqueSettings_rejects_dup (acc : List (Bytes × SettingsValue))
    (k : Bytes) (v1 v2 : SettingsValue) (rest : List (Bytes × SettingsValue))
    (hmem : (k, v2) ∈ rest) :
    insertUniqueSettings acc ((k, v1) :: rest) = none := by
  simp only [insertUniqueSettings]
  cases assocFind k acc with
  | some _ => rfl
  | none =>
    exact insertUniqueSettings_none_of_mem_acc (assocSet k v1 acc) rest k v1 v2
      (assocFind_set_same k v1 acc) hmem

theorem insertUniqueSettings_rejects_any_dup (acc pre mid suf : List (Bytes × SettingsValue))
    (k : Bytes) (v1 v2 : SettingsValue) :
    insertUniqueSettings acc (pre ++ (k, v1) :: mid ++ (k, v2) :: suf) = none := by
  induction pre generalizing acc with
  | nil =>
    simp only [List.nil_append, List.cons_append]
    exact insertUniqueSettings_rejects_dup acc k v1 v2 (mid ++ (k, v2) :: suf) (by simp)
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [List.cons_append, insertUniqueSettings]
    cases assocFind k' acc with
    | some _ => rfl
    | none => exact ih (assocSet k' v' acc)

theorem readSettings_rejects_dup_key (xs : Bytes) (pre mid suf : List (Bytes × SettingsValue))
    (k : Bytes) (v1 v2 : SettingsValue)
    (hp : parseJson xs = some (.vobj (pre ++ (k, v1) :: mid ++ (k, v2) :: suf))) :
    readSettings xs = none := by
  unfold readSettings
  rw [hp]
  dsimp only
  rw [insertUniqueSettings_rejects_any_dup [] pre mid suf k v1 v2]

theorem readSettings_strips_warning_universal (xs : Bytes) (m : List (Bytes × SettingsValue))
    (h : readSettings xs = some m) :
    assocFind settingsWarnMsgKey m = none := by
  unfold readSettings at h
  cases hp : parseJson xs with
  | none => rw [hp] at h; cases h
  | some v =>
    rw [hp] at h
    cases v with
    | vobj kvs =>
      dsimp only at h
      cases hi : insertUniqueSettings [] kvs with
      | none => rw [hi] at h; cases h
      | some m0 =>
        rw [hi] at h
        injection h with hm
        subst hm
        exact assocFind_erase_same settingsWarnMsgKey m0
    | _ => cases h

theorem writeSettings_nonempty_and_framed (values : List (Bytes × SettingsValue)) :
    (writeSettings values).head? = some 0x7b ∧
    (writeSettings values).getLast? = some 0x0a := by
  unfold writeSettings
  constructor
  · unfold writeJsonAux; rfl
  · exact getLast?_append_singleton _ 0x0a

private theorem hexVal_hexDigitLower (d : Nat) (hd : d < 16) :
    hexVal (hexDigitLower d) = some d := by
  have : ∀ k : Fin 16, hexVal (hexDigitLower k.val) = some k.val := by decide
  exact this ⟨d, hd⟩

private theorem lexJsonStringAux_escapeByte (b : UInt8) (acc rest : Bytes) :
    lexJsonStringAux acc none (jsonEscapeByte b ++ rest) =
      lexJsonStringAux (b :: acc) none rest := by
  unfold jsonEscapeByte
  by_cases h22 : (b == 0x22) = true
  · have hb : b = 0x22 := beq_iff_eq.mp h22
    subst hb; rfl
  · simp only [h22, Bool.false_eq_true, ↓reduceIte]
    by_cases h5c : (b == 0x5c) = true
    · have hb : b = 0x5c := beq_iff_eq.mp h5c
      subst hb; rfl
    · simp only [h5c, Bool.false_eq_true, ↓reduceIte]
      by_cases h08 : (b == 0x08) = true
      · have hb : b = 0x08 := beq_iff_eq.mp h08
        subst hb; rfl
      · simp only [h08, Bool.false_eq_true, ↓reduceIte]
        by_cases h0c : (b == 0x0c) = true
        · have hb : b = 0x0c := beq_iff_eq.mp h0c
          subst hb; rfl
        · simp only [h0c, Bool.false_eq_true, ↓reduceIte]
          by_cases h0a : (b == 0x0a) = true
          · have hb : b = 0x0a := beq_iff_eq.mp h0a
            subst hb; rfl
          · simp only [h0a, Bool.false_eq_true, ↓reduceIte]
            by_cases h0d : (b == 0x0d) = true
            · have hb : b = 0x0d := beq_iff_eq.mp h0d
              subst hb; rfl
            · simp only [h0d, Bool.false_eq_true, ↓reduceIte]
              by_cases h09 : (b == 0x09) = true
              · have hb : b = 0x09 := beq_iff_eq.mp h09
                subst hb; rfl
              · simp only [h09, Bool.false_eq_true, ↓reduceIte]
                by_cases hctrl : (decide (b < 0x20) || (b == 0x7f)) = true
                · simp only [hctrl, ↓reduceIte, List.cons_append, List.nil_append]
                  have hb_lt : b.toNat < 0x80 := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hctrl
                    rcases hctrl with hlt | heq
                    · have : b.toNat < 0x20 := hlt
                      omega
                    · subst heq; decide
                  have hhi : b.toNat / 16 < 16 := by omega
                  have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by omega)
                  have hv0 : hexVal 0x30 = some 0 := by decide
                  have hvhi := hexVal_hexDigitLower (b.toNat / 16) hhi
                  have hvlo := hexVal_hexDigitLower (b.toNat % 16) hlo
                  have hcp : 0 * 4096 + 0 * 256 + (b.toNat / 16) * 16 + (b.toNat % 16) = b.toNat := by omega
                  have hd1 : decide (55296 ≤ b.toNat) = false := decide_eq_false (by omega)
                  have hd2 : decide (56320 ≤ b.toNat) = false := decide_eq_false (by omega)
                  have hutf : encodeUtf8Codepoint b.toNat = [b] := by
                    unfold encodeUtf8Codepoint
                    simp only [hb_lt, ↓reduceIte, UInt8.ofNat_toNat]
                  conv => lhs; unfold lexJsonStringAux
                  simp only [hv0, hvhi, hvlo, hcp, hd1, hd2, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, Option.isSome_none, hutf, List.reverse_cons, List.reverse_nil,
                    List.nil_append, List.singleton_append]
                · simp only [hctrl, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
                  have hne22 : b ≠ 0x22 := fun h => h22 (beq_iff_eq.mpr h)
                  have hne5c : b ≠ 0x5c := fun h => h5c (beq_iff_eq.mpr h)
                  have hge20 : ¬ (b < 0x20) := by
                    intro hlt; apply hctrl; simp [hlt]
                  have hdec20 : decide (b < 0x20) = false := decide_eq_false hge20
                  conv => lhs; unfold lexJsonStringAux
                  split
                  · contradiction
                  · rename_i r heq; injection heq with hb _; exact absurd hb hne22
                  · rename_i r heq; injection heq with hb _; exact absurd hb hne5c
                  · rename_i b' r heq
                    injection heq with hb hr
                    subst hb hr
                    simp [hge20]

theorem lexJsonStringAux_jsonEscape (s acc rest : Bytes) :
    lexJsonStringAux acc none (jsonEscape s ++ 0x22 :: rest) =
      some (acc.reverse ++ s, rest) := by
  induction s generalizing acc with
  | nil => simp [jsonEscape, lexJsonStringAux]
  | cons b bs ih =>
    have hcons : jsonEscape (b :: bs) = jsonEscapeByte b ++ jsonEscape bs := rfl
    rw [hcons, List.append_assoc]
    rw [lexJsonStringAux_escapeByte b acc (jsonEscape bs ++ 0x22 :: rest)]
    rw [ih (b :: acc)]
    simp [List.reverse_cons]

def JsonDelim : Bytes → Prop
  | [] => True
  | c :: _ => c = 0x0a ∨ c = 0x2c ∨ c = 0x20 ∨ c = 0x5d ∨ c = 0x7d

def ValidJsonNum (s : Bytes) : Prop :=
  s ≠ [] ∧
  (match s with | b :: _ => b = 0x2d ∨ isDigitByte b = true | [] => False) ∧
  ∀ rest, JsonDelim rest → lexJsonNumber (s ++ rest) = some (s, rest)

private theorem jsonDelim_not_num_cont (b : UInt8) (rest : Bytes) (hd : JsonDelim (b :: rest)) :
    isDigitByte b = false ∧ b ≠ 0x2e ∧ b ≠ 0x65 ∧ b ≠ 0x45 := by
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem takeDigitsTail_append_delim (acc ds rest : Bytes)
    (hds : ∀ b ∈ ds, isDigitByte b = true) (hrest : JsonDelim rest) :
    takeDigitsTail acc (ds ++ rest) = (acc.reverse ++ ds, rest) := by
  induction ds generalizing acc with
  | nil =>
    cases rest with
    | nil => simp [takeDigitsTail]
    | cons b r =>
      have hnd := (jsonDelim_not_num_cont b r hrest).1
      simp [takeDigitsTail, hnd]
  | cons d tail ih =>
    have hd : isDigitByte d = true := hds d (List.mem_cons_self ..)
    simp only [List.cons_append, takeDigitsTail, hd, ↓reduceIte]
    rw [ih (d :: acc) (fun b hb => hds b (List.mem_cons_of_mem _ hb))]
    simp [List.reverse_cons]

private theorem lexJsonNumber_int (neg : Bool) (d0 : UInt8) (ds rest : Bytes)
    (hdig : isDigitByte d0 = true)
    (hlead : d0 = 0x30 → ds = [])
    (hds : ∀ b ∈ ds, isDigitByte b = true)
    (hrest : JsonDelim rest) :
    lexJsonNumber ((if neg then [0x2d] else []) ++ (d0 :: ds) ++ rest) =
      some ((if neg then [0x2d] else []) ++ (d0 :: ds), rest) := by
  have hd_nat : 48 ≤ d0.toNat ∧ d0.toNat ≤ 57 := by
    simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hdig
    exact hdig
  have hne_minus : d0 ≠ 0x2d := fun h => by subst h; simp at hd_nat
  have hne_m : ∀ r, d0 :: (ds ++ rest) ≠ 0x2d :: r := fun _ h => hne_minus (List.cons.inj h).1
  have htd := takeDigitsTail_append_delim [] ds rest hds hrest
  cases neg with
  | false =>
    unfold lexJsonNumber
    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.cons_append,
      hdig, Bool.not_true, htd, List.reverse_nil]
    cases rest with
    | nil =>
      simp
      intro hz; rw [hlead hz]
    | cons b r =>
      have hnc := jsonDelim_not_num_cont b r hrest
      have hne_e : (b == 0x65) = false := beq_false_of_ne hnc.2.2.1
      have hne_E : (b == 0x45) = false := beq_false_of_ne hnc.2.2.2
      have hne_dot1 : ∀ d r3, b :: r ≠ 0x2e :: d :: r3 := fun _ _ h => hnc.2.1 (List.cons.inj h).1
      have hne_dot2 : b :: r ≠ [0x2e] := fun h => hnc.2.1 (List.cons.inj h).1
      simp [hne_e, hne_E]
      intro hz; rw [hlead hz]; simp [hnc.1]
  | true =>
    unfold lexJsonNumber
    simp only [↓reduceIte, List.cons_append,
      hdig, Bool.not_true, Bool.false_eq_true, htd, List.reverse_nil, List.nil_append]
    cases rest with
    | nil =>
      simp
      intro hz; rw [hlead hz]
    | cons b r =>
      have hnc := jsonDelim_not_num_cont b r hrest
      have hne_e : (b == 0x65) = false := beq_false_of_ne hnc.2.2.1
      have hne_E : (b == 0x45) = false := beq_false_of_ne hnc.2.2.2
      have hne_dot1 : ∀ d r3, b :: r ≠ 0x2e :: d :: r3 := fun _ _ h => hnc.2.1 (List.cons.inj h).1
      have hne_dot2 : b :: r ≠ [0x2e] := fun h => hnc.2.1 (List.cons.inj h).1
      simp [hne_e, hne_E]
      intro hz; rw [hlead hz]; simp [hnc.1]

theorem validJsonNum_zero : ValidJsonNum [0x30] :=
  ⟨by decide, Or.inr (by decide), fun rest hrest =>
    lexJsonNumber_int false 0x30 [] rest (by decide) (fun _ => rfl) (by simp) hrest⟩

theorem validJsonNum_neg_zero : ValidJsonNum [0x2d, 0x30] :=
  ⟨by decide, Or.inl rfl, fun rest hrest =>
    lexJsonNumber_int true 0x30 [] rest (by decide) (fun _ => rfl) (by simp) hrest⟩

theorem validJsonNum_pos_digits (d : UInt8) (ds : Bytes)
    (hlo : 0x31 ≤ d) (hhi : d ≤ 0x39)
    (hds : ∀ b ∈ ds, isDigitByte b = true) :
    ValidJsonNum (d :: ds) := by
  have hd_nat : 49 ≤ d.toNat ∧ d.toNat ≤ 57 := ⟨hlo, hhi⟩
  have hdig : isDigitByte d = true := by
    unfold isDigitByte
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 48 ≤ d.toNat; omega, hhi⟩
  exact ⟨by simp, Or.inr hdig, fun rest hrest =>
    lexJsonNumber_int false d ds rest hdig (fun h => by subst h; simp at hd_nat) hds hrest⟩

theorem validJsonNum_neg_pos_digits (d : UInt8) (ds : Bytes)
    (hlo : 0x31 ≤ d) (hhi : d ≤ 0x39)
    (hds : ∀ b ∈ ds, isDigitByte b = true) :
    ValidJsonNum (0x2d :: d :: ds) := by
  have hd_nat : 49 ≤ d.toNat ∧ d.toNat ≤ 57 := ⟨hlo, hhi⟩
  have hdig : isDigitByte d = true := by
    unfold isDigitByte
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 48 ≤ d.toNat; omega, hhi⟩
  exact ⟨by simp, Or.inl rfl, fun rest hrest =>
    lexJsonNumber_int true d ds rest hdig (fun h => by subst h; simp at hd_nat) hds hrest⟩

def ValidJsonValue (d : Nat) : SettingsValue → Prop
  | .vnull => True
  | .vbool _ => True
  | .vstr _ => True
  | .vnum s => ValidJsonNum s
  | .varr elems => match d with | 0 => False | d' + 1 => ∀ e ∈ elems, ValidJsonValue d' e
  | .vobj kvs => match d with | 0 => False | d' + 1 => ∀ kv ∈ kvs, ValidJsonValue d' kv.2

def jsonTokens : SettingsValue → List JsonTok
  | .vnull => [.kwNull]
  | .vbool true => [.kwTrue]
  | .vbool false => [.kwFalse]
  | .vnum s => [.num s]
  | .vstr s => [.str s]
  | .varr elems => .arrOpen :: jsonArrTokens elems ++ [.arrClose]
  | .vobj kvs => .objOpen :: jsonObjTokens kvs ++ [.objClose]
where
  jsonArrTokens : List SettingsValue → List JsonTok
    | [] => []
    | [v] => jsonTokens v
    | v :: rest => jsonTokens v ++ [.comma] ++ jsonArrTokens rest
  jsonObjTokens : List (Bytes × SettingsValue) → List JsonTok
    | [] => []
    | [(k, v)] => [.str k, .colon] ++ jsonTokens v
    | (k, v) :: rest => [.str k, .colon] ++ jsonTokens v ++ [.comma] ++ jsonObjTokens rest

private theorem trimLeftBy_isJsonSpaceByte_replicate_space (n : Nat) (xs : Bytes) :
    trimLeftBy isJsonSpaceByte (List.replicate n 0x20 ++ xs) = trimLeftBy isJsonSpaceByte xs := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, trimLeftBy, isJsonSpaceByte,
      beq_self_eq_true, Bool.true_or, ↓reduceIte]
    exact ih

private theorem trimLeftBy_isJsonSpaceByte_nl (xs : Bytes) :
    trimLeftBy isJsonSpaceByte (0x0a :: xs) = trimLeftBy isJsonSpaceByte xs := by
  simp [trimLeftBy, isJsonSpaceByte]

private theorem trimLeftBy_isJsonSpaceByte_space (xs : Bytes) :
    trimLeftBy isJsonSpaceByte (0x20 :: xs) = trimLeftBy isJsonSpaceByte xs := by
  simp [trimLeftBy, isJsonSpaceByte]

private theorem lexJsonAux_skip_spaces (fuel : Nat) (acc : List JsonTok) (n : Nat) (xs : Bytes) :
    lexJsonAux fuel acc (List.replicate n 0x20 ++ xs) = lexJsonAux fuel acc xs := by
  cases fuel with
  | zero => simp [lexJsonAux, trimLeftBy_isJsonSpaceByte_replicate_space]
  | succ f => simp [lexJsonAux, trimLeftBy_isJsonSpaceByte_replicate_space]

private theorem lexJsonAux_skip_nl (fuel : Nat) (acc : List JsonTok) (xs : Bytes) :
    lexJsonAux fuel acc (0x0a :: xs) = lexJsonAux fuel acc xs := by
  cases fuel with
  | zero => simp [lexJsonAux, trimLeftBy_isJsonSpaceByte_nl]
  | succ f => simp [lexJsonAux, trimLeftBy_isJsonSpaceByte_nl]

private theorem lexJsonAux_skip_space (fuel : Nat) (acc : List JsonTok) (xs : Bytes) :
    lexJsonAux fuel acc (0x20 :: xs) = lexJsonAux fuel acc xs := by
  cases fuel with
  | zero => simp [lexJsonAux, trimLeftBy_isJsonSpaceByte_space]
  | succ f => simp [lexJsonAux, trimLeftBy_isJsonSpaceByte_space]

private theorem lexJsonAux_str_step (f : Nat) (acc : List JsonTok) (s rest : Bytes) :
    lexJsonAux (f + 1) acc (0x22 :: (jsonEscape s ++ 0x22 :: rest)) =
      lexJsonAux f (.str s :: acc) rest := by
  have hstr := lexJsonStringAux_jsonEscape s [] rest
  simp only [List.reverse_nil, List.nil_append] at hstr
  change (match lexJsonStringAux [] none (jsonEscape s ++ 0x22 :: rest) with
    | some (s, r) => lexJsonAux f (.str s :: acc) r
    | none => none) = lexJsonAux f (.str s :: acc) rest
  rw [hstr]

private theorem isDigitByte_not_punct (b : UInt8) (hd : isDigitByte b = true) :
    isJsonSpaceByte b = false ∧ isAsciiSpaceByte b = false ∧
    b ≠ 0x7b ∧ b ≠ 0x7d ∧ b ≠ 0x5b ∧ b ≠ 0x5d ∧ b ≠ 0x3a ∧ b ≠ 0x2c ∧
    b ≠ 0x6e ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x22 ∧ b ≠ 0x2b ∧ b ≠ 0x2d := by
  have hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
    simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd
  have hne : ∀ c : UInt8, (c.toNat < 48 ∨ 57 < c.toNat) → b ≠ c := by
    intro c hc heq; subst heq; omega
  have h1 : b ≠ 0x20 := hne 0x20 (by decide)
  have h2 : b ≠ 0x09 := hne 0x09 (by decide)
  have h3 : b ≠ 0x0a := hne 0x0a (by decide)
  have h4 : b ≠ 0x0d := hne 0x0d (by decide)
  have h5 : b ≠ 0x0c := hne 0x0c (by decide)
  have h6 : b ≠ 0x0b := hne 0x0b (by decide)
  refine ⟨?_, ?_, hne 0x7b (by decide), hne 0x7d (by decide), hne 0x5b (by decide),
    hne 0x5d (by decide), hne 0x3a (by decide), hne 0x2c (by decide),
    hne 0x6e (by decide), hne 0x74 (by decide), hne 0x66 (by decide),
    hne 0x22 (by decide), hne 0x2b (by decide), hne 0x2d (by decide)⟩
  · simp [isJsonSpaceByte, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h4]
  · simp [isAsciiSpaceByte, beq_false_of_ne h1, beq_false_of_ne h5, beq_false_of_ne h3,
      beq_false_of_ne h4, beq_false_of_ne h2, beq_false_of_ne h6]

private theorem lexJsonAux_num_step (f : Nat) (acc : List JsonTok) (s rest : Bytes)
    (hs : ValidJsonNum s) (hrest : JsonDelim rest) :
    lexJsonAux (f + 1) acc (s ++ rest) = lexJsonAux f (.num s :: acc) rest := by
  rcases hs with ⟨hne, hhead, hlex⟩
  cases s with
  | nil => exact absurd rfl hne
  | cons b bs =>
    simp only [List.cons_append]
    have hns : isJsonSpaceByte b = false := by
      rcases hhead with rfl | hd
      · decide
      · exact (isDigitByte_not_punct b hd).1
    have htrim : trimLeftBy isJsonSpaceByte (b :: (bs ++ rest)) = b :: (bs ++ rest) := by
      simp [trimLeftBy, hns]
    have hnumB : (b == 0x2d || isDigitByte b) = true := by
      rcases hhead with rfl | hd
      · decide
      · simp [hd]
    have hne_punct : b ≠ 0x7b ∧ b ≠ 0x7d ∧ b ≠ 0x5b ∧ b ≠ 0x5d ∧ b ≠ 0x3a ∧ b ≠ 0x2c ∧
        b ≠ 0x6e ∧ b ≠ 0x74 ∧ b ≠ 0x66 ∧ b ≠ 0x22 := by
      rcases hhead with rfl | hd
      · decide
      · have hp := isDigitByte_not_punct b hd
        exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
          hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1⟩
    conv => lhs; unfold lexJsonAux
    rw [htrim]
    split
    · contradiction
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.2.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.2.2.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.2.2.2.2.2.1
    · rename_i r heq; injection heq with hb _; exact absurd hb hne_punct.2.2.2.2.2.2.2.2.2
    · rename_i b' r heq
      injection heq with hb hr
      subst hb hr
      have hlex' : lexJsonNumber (b :: (bs ++ rest)) = some (b :: bs, rest) := by
        simpa [List.cons_append] using hlex rest hrest
      simp only [hnumB, ↓reduceIte, hlex']

private theorem jsonTokens_le_writeJsonAux_and_lex :
    ∀ (d : Nat) (v : SettingsValue), ValidJsonValue d v →
      ∀ (l : Nat),
        (jsonTokens v).length ≤ (writeJsonAux 4 l v).length ∧
        ∀ (fuel : Nat) (acc : List JsonTok) (rest : Bytes),
          (jsonTokens v).length ≤ fuel →
          JsonDelim rest →
          lexJsonAux fuel acc (writeJsonAux 4 l v ++ rest) =
            lexJsonAux (fuel - (jsonTokens v).length) ((jsonTokens v).reverse ++ acc) rest
  | _, .vnull, _, l => by
    refine ⟨by simp [jsonTokens, writeJsonAux, ascii], ?_⟩
    intro fuel acc rest hfuel _
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | _, .vbool true, _, l => by
    refine ⟨by simp [jsonTokens, writeJsonAux, ascii], ?_⟩
    intro fuel acc rest hfuel _
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | _, .vbool false, _, l => by
    refine ⟨by simp [jsonTokens, writeJsonAux, ascii], ?_⟩
    intro fuel acc rest hfuel _
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | d, .vnum s, hv, l => by
    have hvn : ValidJsonNum s := by cases d <;> exact hv
    have hlen : 1 ≤ s.length := by
      cases s with
      | nil => exact absurd rfl hvn.1
      | cons _ _ => simp
    refine ⟨by simpa [writeJsonAux, jsonTokens] using hlen, ?_⟩
    intro fuel acc rest hfuel hrest
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f =>
      simpa [writeJsonAux, jsonTokens] using lexJsonAux_num_step f acc s rest hvn hrest
  | _, .vstr s, _, l => by
    refine ⟨by simp [writeJsonAux, jsonTokens], ?_⟩
    intro fuel acc rest hfuel _
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f =>
      simp only [writeJsonAux, jsonTokens, List.length_singleton, Nat.add_sub_cancel,
        List.reverse_cons, List.reverse_nil, List.nil_append,
        List.append_assoc, List.cons_append]
      exact lexJsonAux_str_step f acc s rest
  | 0, .varr _, hv, _ => False.elim hv
  | d + 1, .varr elems, hv, l => by
    have harr : ∀ (es : List SettingsValue) (m : Nat),
        (∀ e ∈ es, ValidJsonValue d e) →
        (jsonTokens.jsonArrTokens es).length ≤ (writeJsonAux.writeJsonArrayElems 4 m es).length ∧
        ∀ (fuel : Nat) (acc : List JsonTok) (rest : Bytes),
          (jsonTokens.jsonArrTokens es).length ≤ fuel →
          JsonDelim rest →
          lexJsonAux fuel acc (writeJsonAux.writeJsonArrayElems 4 m es ++ rest) =
            lexJsonAux (fuel - (jsonTokens.jsonArrTokens es).length)
              ((jsonTokens.jsonArrTokens es).reverse ++ acc) rest := by
      intro es m hes
      induction es with
      | nil =>
        refine ⟨by simp [jsonTokens.jsonArrTokens, writeJsonAux.writeJsonArrayElems], ?_⟩
        intro fuel acc rest _ _
        simp [jsonTokens.jsonArrTokens, writeJsonAux.writeJsonArrayElems]
      | cons e tail ih =>
        have he := jsonTokens_le_writeJsonAux_and_lex d e (hes e (List.mem_cons_self ..)) (m + 1)
        cases tail with
        | nil =>
          refine ⟨?_, ?_⟩
          · simp only [jsonTokens.jsonArrTokens, writeJsonAux.writeJsonArrayElems, List.length_append]
            have := he.1
            omega
          · intro fuel acc rest hfuel _
            simp only [jsonTokens.jsonArrTokens, writeJsonAux.writeJsonArrayElems,
              show (4 : Nat) > 0 by decide, ↓reduceIte, indentBytes, List.append_assoc,
              List.singleton_append]
            rw [lexJsonAux_skip_spaces]
            rw [he.2 fuel acc (0x0a :: rest) hfuel (Or.inl rfl)]
            rw [lexJsonAux_skip_nl]
        | cons e2 rest2 =>
          have htail := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx))
          refine ⟨?_, ?_⟩
          · simp only [jsonTokens.jsonArrTokens, writeJsonAux.writeJsonArrayElems, List.length_append]
            have h1 := he.1
            have h2 := htail.1
            simp only [List.length_singleton]
            omega
          · intro fuel acc rest hfuel hrest
            simp only [jsonTokens.jsonArrTokens, writeJsonAux.writeJsonArrayElems,
              show (4 : Nat) > 0 by decide, ↓reduceIte, indentBytes, List.append_assoc,
              List.cons_append, List.nil_append]
            rw [lexJsonAux_skip_spaces]
            have hf1 : (jsonTokens e).length ≤ fuel := by
              simp only [jsonTokens.jsonArrTokens, List.length_append, List.length_singleton] at hfuel
              omega
            rw [he.2 fuel acc (0x2c :: 0x0a :: (writeJsonAux.writeJsonArrayElems 4 m (e2 :: rest2) ++ rest))
              hf1 (Or.inr (Or.inl rfl))]
            have hf_pos : 1 ≤ fuel - (jsonTokens e).length := by
              simp only [jsonTokens.jsonArrTokens, List.length_append, List.length_singleton] at hfuel
              omega
            cases hrem : fuel - (jsonTokens e).length with
            | zero => omega
            | succ f1 =>
              have hcomma : lexJsonAux (f1 + 1) ((jsonTokens e).reverse ++ acc)
                  (0x2c :: 0x0a :: (writeJsonAux.writeJsonArrayElems 4 m (e2 :: rest2) ++ rest)) =
                  lexJsonAux f1 (.comma :: ((jsonTokens e).reverse ++ acc))
                    (0x0a :: (writeJsonAux.writeJsonArrayElems 4 m (e2 :: rest2) ++ rest)) := rfl
              rw [hcomma, lexJsonAux_skip_nl]
              have hf2 : (jsonTokens.jsonArrTokens (e2 :: rest2)).length ≤ f1 := by
                simp only [jsonTokens.jsonArrTokens, List.length_append, List.length_singleton] at hfuel
                omega
              rw [htail.2 f1 (.comma :: ((jsonTokens e).reverse ++ acc)) rest hf2 hrest]
              have hsub : f1 - (jsonTokens.jsonArrTokens (e2 :: rest2)).length =
                  fuel - (jsonTokens.jsonArrTokens (e :: e2 :: rest2)).length := by
                simp only [jsonTokens.jsonArrTokens, List.length_append, List.length_singleton]
                omega
              rw [hsub]
              simp [jsonTokens.jsonArrTokens, List.reverse_append, List.append_assoc]
    have hbody := harr elems (if l == 0 then 1 else l) hv
    refine ⟨?_, ?_⟩
    · simp only [jsonTokens, writeJsonAux, show (4 : Nat) > 0 by decide, ↓reduceIte,
        List.length_cons, List.length_append]
      have := hbody.1
      omega
    · intro fuel acc rest hfuel hrest
      simp only [jsonTokens, writeJsonAux, show (4 : Nat) > 0 by decide, ↓reduceIte,
        indentBytes, List.cons_append, List.nil_append, List.append_assoc]
      cases fuel with
      | zero => simp [jsonTokens] at hfuel
      | succ f1 =>
        have hopen : lexJsonAux (f1 + 1) acc
            (0x5b :: 0x0a :: (writeJsonAux.writeJsonArrayElems 4 (if l == 0 then 1 else l) elems ++
              (List.replicate (4 * ((if l == 0 then 1 else l) - 1)) 0x20 ++ 0x5d :: rest))) =
            lexJsonAux f1 (.arrOpen :: acc)
              (0x0a :: (writeJsonAux.writeJsonArrayElems 4 (if l == 0 then 1 else l) elems ++
                (List.replicate (4 * ((if l == 0 then 1 else l) - 1)) 0x20 ++ 0x5d :: rest))) := rfl
        rw [hopen, lexJsonAux_skip_nl]
        have hfbody : (jsonTokens.jsonArrTokens elems).length ≤ f1 := by
          simp only [jsonTokens, List.length_cons, List.length_append] at hfuel
          omega
        have hdelim_close : JsonDelim (List.replicate (4 * ((if l == 0 then 1 else l) - 1)) 0x20 ++ 0x5d :: rest) := by
          cases hrep : 4 * ((if l == 0 then 1 else l) - 1) with
          | zero => simp [JsonDelim]
          | succ k => simp [List.replicate_succ, JsonDelim]
        rw [hbody.2 f1 (.arrOpen :: acc) _ hfbody hdelim_close]
        rw [lexJsonAux_skip_spaces]
        have hfclose : 1 ≤ f1 - (jsonTokens.jsonArrTokens elems).length := by
          simp only [jsonTokens, List.length_cons, List.length_append] at hfuel
          omega
        cases hrem : f1 - (jsonTokens.jsonArrTokens elems).length with
        | zero => omega
        | succ f2 =>
          have hclose : lexJsonAux (f2 + 1) ((jsonTokens.jsonArrTokens elems).reverse ++ (.arrOpen :: acc)) (0x5d :: rest) =
              lexJsonAux f2 (.arrClose :: ((jsonTokens.jsonArrTokens elems).reverse ++ (.arrOpen :: acc))) rest := rfl
          rw [hclose]
          have hsub : f2 = (f1 + 1) - (jsonTokens (.varr elems)).length := by
            simp only [jsonTokens, List.length_cons, List.length_append, List.length_nil]
            omega
          rw [hsub]
          simp [jsonTokens, List.reverse_append, List.append_assoc]
  | 0, .vobj _, hv, _ => False.elim hv
  | d + 1, .vobj kvs, hv, l => by
    have hobj : ∀ (es : List (Bytes × SettingsValue)) (m : Nat),
        (∀ kv ∈ es, ValidJsonValue d kv.2) →
        (jsonTokens.jsonObjTokens es).length ≤ (writeJsonAux.writeJsonObjElems 4 m es).length ∧
        ∀ (fuel : Nat) (acc : List JsonTok) (rest : Bytes),
          (jsonTokens.jsonObjTokens es).length ≤ fuel →
          JsonDelim rest →
          lexJsonAux fuel acc (writeJsonAux.writeJsonObjElems 4 m es ++ rest) =
            lexJsonAux (fuel - (jsonTokens.jsonObjTokens es).length)
              ((jsonTokens.jsonObjTokens es).reverse ++ acc) rest := by
      intro es m hes
      induction es with
      | nil =>
        refine ⟨by simp [jsonTokens.jsonObjTokens, writeJsonAux.writeJsonObjElems], ?_⟩
        intro fuel acc rest _ _
        simp [jsonTokens.jsonObjTokens, writeJsonAux.writeJsonObjElems]
      | cons kv tail ih =>
        rcases kv with ⟨k, val⟩
        have hval := jsonTokens_le_writeJsonAux_and_lex d val (hes (k, val) (List.mem_cons_self ..)) (m + 1)
        cases tail with
        | nil =>
          refine ⟨?_, ?_⟩
          · simp only [jsonTokens.jsonObjTokens, writeJsonAux.writeJsonObjElems,
              show (4 : Nat) > 0 by decide, ↓reduceIte, List.length_append, List.length_cons,
              List.length_nil]
            have := hval.1
            omega
          · intro fuel acc rest hfuel _
            simp only [jsonTokens.jsonObjTokens, writeJsonAux.writeJsonObjElems,
              show (4 : Nat) > 0 by decide, ↓reduceIte, indentBytes, List.append_assoc,
              List.cons_append, List.nil_append]
            rw [lexJsonAux_skip_spaces]
            have hfk : 2 + (jsonTokens val).length ≤ fuel := by
              simp only [jsonTokens.jsonObjTokens, List.length_append, List.length_cons, List.length_nil] at hfuel
              omega
            cases fuel with
            | zero => omega
            | succ f1 =>
              cases f1 with
              | zero => omega
              | succ f2 =>
                rw [lexJsonAux_str_step (f2 + 1) acc k (0x3a :: 0x20 :: (writeJsonAux 4 (m + 1) val ++ 0x0a :: rest))]
                have hcol_step : lexJsonAux (f2 + 1) (.str k :: acc)
                    (0x3a :: 0x20 :: (writeJsonAux 4 (m + 1) val ++ 0x0a :: rest)) =
                    lexJsonAux f2 (.colon :: .str k :: acc)
                      (0x20 :: (writeJsonAux 4 (m + 1) val ++ 0x0a :: rest)) := rfl
                rw [hcol_step, lexJsonAux_skip_space]
                rw [hval.2 f2 (.colon :: .str k :: acc) (0x0a :: rest) (by omega) (Or.inl rfl)]
                rw [lexJsonAux_skip_nl]
                have hsub : f2 - (jsonTokens val).length = (f2 + 2) - (jsonTokens.jsonObjTokens [(k, val)]).length := by
                  simp [jsonTokens.jsonObjTokens]
                rw [hsub]
                simp [jsonTokens.jsonObjTokens, List.append_assoc]
        | cons kv2 rest2 =>
          have htail := ih (fun x hx => hes x (List.mem_cons_of_mem _ hx))
          refine ⟨?_, ?_⟩
          · simp only [jsonTokens.jsonObjTokens, writeJsonAux.writeJsonObjElems,
              show (4 : Nat) > 0 by decide, ↓reduceIte, List.length_append, List.length_cons,
              List.length_nil]
            have h1 := hval.1
            have h2 := htail.1
            omega
          · intro fuel acc rest hfuel hrest
            simp only [jsonTokens.jsonObjTokens, writeJsonAux.writeJsonObjElems,
              show (4 : Nat) > 0 by decide, ↓reduceIte, indentBytes, List.append_assoc,
              List.cons_append, List.nil_append]
            rw [lexJsonAux_skip_spaces]
            have hfk : 2 + (jsonTokens val).length + 1 + (jsonTokens.jsonObjTokens (kv2 :: rest2)).length ≤ fuel := by
              simp only [jsonTokens.jsonObjTokens, List.length_append, List.length_cons,
                List.length_nil] at hfuel
              omega
            cases fuel with
            | zero => omega
            | succ f1 =>
              cases f1 with
              | zero => omega
              | succ f2 =>
                rw [lexJsonAux_str_step (f2 + 1) acc k
                  (0x3a :: 0x20 :: (writeJsonAux 4 (m + 1) val ++ 0x2c :: 0x0a ::
                    (writeJsonAux.writeJsonObjElems 4 m (kv2 :: rest2) ++ rest)))]
                have hcol_step : lexJsonAux (f2 + 1) (.str k :: acc)
                    (0x3a :: 0x20 :: (writeJsonAux 4 (m + 1) val ++ 0x2c :: 0x0a ::
                      (writeJsonAux.writeJsonObjElems 4 m (kv2 :: rest2) ++ rest))) =
                    lexJsonAux f2 (.colon :: .str k :: acc)
                      (0x20 :: (writeJsonAux 4 (m + 1) val ++ 0x2c :: 0x0a ::
                        (writeJsonAux.writeJsonObjElems 4 m (kv2 :: rest2) ++ rest))) := rfl
                rw [hcol_step, lexJsonAux_skip_space]
                rw [hval.2 f2 (.colon :: .str k :: acc)
                  (0x2c :: 0x0a :: (writeJsonAux.writeJsonObjElems 4 m (kv2 :: rest2) ++ rest))
                  (by omega) (Or.inr (Or.inl rfl))]
                cases hrem : f2 - (jsonTokens val).length with
                | zero => omega
                | succ f3 =>
                  have hcomma : lexJsonAux (f3 + 1) ((jsonTokens val).reverse ++ (.colon :: .str k :: acc))
                      (0x2c :: 0x0a :: (writeJsonAux.writeJsonObjElems 4 m (kv2 :: rest2) ++ rest)) =
                      lexJsonAux f3 (.comma :: ((jsonTokens val).reverse ++ (.colon :: .str k :: acc)))
                        (0x0a :: (writeJsonAux.writeJsonObjElems 4 m (kv2 :: rest2) ++ rest)) := rfl
                  rw [hcomma, lexJsonAux_skip_nl]
                  rw [htail.2 f3 _ rest (by omega) hrest]
                  have hsub : f3 - (jsonTokens.jsonObjTokens (kv2 :: rest2)).length =
                      (f2 + 2) - (jsonTokens.jsonObjTokens ((k, val) :: kv2 :: rest2)).length := by
                    simp only [jsonTokens.jsonObjTokens, List.length_append, List.length_cons,
                      List.length_nil]
                    omega
                  rw [hsub]
                  simp [jsonTokens.jsonObjTokens, List.reverse_append, List.append_assoc]
    have hbody := hobj kvs (if l == 0 then 1 else l) hv
    refine ⟨?_, ?_⟩
    · simp only [jsonTokens, writeJsonAux, show (4 : Nat) > 0 by decide, ↓reduceIte,
        List.length_cons, List.length_append]
      have := hbody.1
      omega
    · intro fuel acc rest hfuel hrest
      simp only [jsonTokens, writeJsonAux, show (4 : Nat) > 0 by decide, ↓reduceIte,
        indentBytes, List.cons_append, List.nil_append, List.append_assoc]
      cases fuel with
      | zero => simp [jsonTokens] at hfuel
      | succ f1 =>
        have hopen : lexJsonAux (f1 + 1) acc
            (0x7b :: 0x0a :: (writeJsonAux.writeJsonObjElems 4 (if l == 0 then 1 else l) kvs ++
              (List.replicate (4 * ((if l == 0 then 1 else l) - 1)) 0x20 ++ 0x7d :: rest))) =
            lexJsonAux f1 (.objOpen :: acc)
              (0x0a :: (writeJsonAux.writeJsonObjElems 4 (if l == 0 then 1 else l) kvs ++
                (List.replicate (4 * ((if l == 0 then 1 else l) - 1)) 0x20 ++ 0x7d :: rest))) := rfl
        rw [hopen, lexJsonAux_skip_nl]
        have hfbody : (jsonTokens.jsonObjTokens kvs).length ≤ f1 := by
          simp only [jsonTokens, List.length_cons, List.length_append] at hfuel
          omega
        have hdelim_close : JsonDelim (List.replicate (4 * ((if l == 0 then 1 else l) - 1)) 0x20 ++ 0x7d :: rest) := by
          cases hrep : 4 * ((if l == 0 then 1 else l) - 1) with
          | zero => simp [JsonDelim]
          | succ k => simp [List.replicate_succ, JsonDelim]
        rw [hbody.2 f1 (.objOpen :: acc) _ hfbody hdelim_close]
        rw [lexJsonAux_skip_spaces]
        have hfclose : 1 ≤ f1 - (jsonTokens.jsonObjTokens kvs).length := by
          simp only [jsonTokens, List.length_cons, List.length_append] at hfuel
          omega
        cases hrem : f1 - (jsonTokens.jsonObjTokens kvs).length with
        | zero => omega
        | succ f2 =>
          have hclose : lexJsonAux (f2 + 1) ((jsonTokens.jsonObjTokens kvs).reverse ++ (.objOpen :: acc)) (0x7d :: rest) =
              lexJsonAux f2 (.objClose :: ((jsonTokens.jsonObjTokens kvs).reverse ++ (.objOpen :: acc))) rest := rfl
          rw [hclose]
          have hsub : f2 = (f1 + 1) - (jsonTokens (.vobj kvs)).length := by
            simp only [jsonTokens, List.length_cons, List.length_append, List.length_nil]
            omega
          rw [hsub]
          simp [jsonTokens, List.reverse_append, List.append_assoc]
termination_by d _ _ _ => d

private theorem jsonTokens_head_ne_arrClose (v : SettingsValue) :
    (jsonTokens v).head? ≠ some .arrClose := by
  cases v with
  | vnull => simp [jsonTokens]
  | vbool b => cases b <;> simp [jsonTokens]
  | vnum _ => simp [jsonTokens]
  | vstr _ => simp [jsonTokens]
  | varr _ => simp [jsonTokens]
  | vobj _ => simp [jsonTokens]

private theorem parseJsonStep_jsonTokens :
    ∀ (d : Nat) (v : SettingsValue), ValidJsonValue d v →
      ∀ (fuel depth : Nat) (rest : List JsonTok),
        depth + d ≤ maxJsonDepth →
        (jsonTokens v).length ≤ fuel →
        parseJsonStep fuel depth .val (jsonTokens v ++ rest) = some (v, rest)
  | _, .vnull, _, fuel, depth, rest, _, hfuel => by
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | _, .vbool true, _, fuel, depth, rest, _, hfuel => by
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | _, .vbool false, _, fuel, depth, rest, _, hfuel => by
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | _, .vnum s, _, fuel, depth, rest, _, hfuel => by
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | _, .vstr s, _, fuel, depth, rest, _, hfuel => by
    cases fuel with
    | zero => simp [jsonTokens] at hfuel
    | succ f => rfl
  | 0, .varr _, hv, _, _, _, _, _ => False.elim hv
  | d + 1, .varr elems, hv, fuel, depth, rest, hdepth, hfuel => by
    have hnotgt : ¬ (depth + 1 > maxJsonDepth) := by omega
    cases elems with
    | nil =>
      cases fuel with
      | zero => simp [jsonTokens] at hfuel
      | succ f =>
        simp [jsonTokens, jsonTokens.jsonArrTokens, parseJsonStep, hnotgt]
    | cons e0 es0 =>
      have harr : ∀ (es : List SettingsValue) (acc : List SettingsValue) (f : Nat),
          es ≠ [] →
          (∀ e ∈ es, ValidJsonValue d e) →
          (jsonTokens.jsonArrTokens es).length + 1 ≤ f →
          parseJsonStep f (depth + 1) (.arr acc) (jsonTokens.jsonArrTokens es ++ .arrClose :: rest) =
            some (.varr (acc ++ es), rest) := by
        intro es
        induction es with
        | nil => intro _ _ hne; exact absurd rfl hne
        | cons e tail ih =>
          intro acc f _ hes hf
          have he := parseJsonStep_jsonTokens d e (hes e (List.mem_cons_self ..))
          cases f with
          | zero => omega
          | succ f' =>
            cases tail with
            | nil =>
              simp only [jsonTokens.jsonArrTokens]
              conv => lhs; unfold parseJsonStep
              have hfe : (jsonTokens e).length ≤ f' := by
                simp only [jsonTokens.jsonArrTokens] at hf; omega
              rw [he f' (depth + 1) (.arrClose :: rest) (by omega) hfe]
            | cons e2 rest2 =>
              simp only [jsonTokens.jsonArrTokens, List.append_assoc, List.cons_append, List.nil_append]
              conv => lhs; unfold parseJsonStep
              dsimp only
              have hfe : (jsonTokens e).length ≤ f' := by
                simp only [jsonTokens.jsonArrTokens, List.length_append, List.length_singleton] at hf
                omega
              rw [he f' (depth + 1) (.comma :: (jsonTokens.jsonArrTokens (e2 :: rest2) ++ .arrClose :: rest))
                (by omega) hfe]
              dsimp only
              have hft : (jsonTokens.jsonArrTokens (e2 :: rest2)).length + 1 ≤ f' := by
                simp only [jsonTokens.jsonArrTokens, List.length_append, List.length_singleton] at hf
                have hpos : 0 < (jsonTokens e).length := by
                  cases e with
                  | vnull => simp [jsonTokens]
                  | vbool b => cases b <;> simp [jsonTokens]
                  | vnum _ => simp [jsonTokens]
                  | vstr _ => simp [jsonTokens]
                  | varr _ => simp [jsonTokens]
                  | vobj _ => simp [jsonTokens]
                omega
              rw [ih (acc ++ [e]) f' (by simp) (fun x hx => hes x (List.mem_cons_of_mem _ hx)) hft]
              simp [List.append_assoc]
      cases fuel with
      | zero => simp [jsonTokens] at hfuel
      | succ f' =>
        simp only [jsonTokens, List.cons_append, List.append_assoc]
        conv => lhs; unfold parseJsonStep
        simp only [hnotgt, ↓reduceIte]
        have hne_close : (jsonTokens.jsonArrTokens (e0 :: es0) ++ .arrClose :: rest).head? ≠ some .arrClose := by
          cases es0 with
          | nil =>
            simp only [jsonTokens.jsonArrTokens]
            cases htok : jsonTokens e0 with
            | nil =>
              exfalso
              cases e0 with
              | vnull | vnum _ | vstr _ | varr _ | vobj _ => simp [jsonTokens] at htok
              | vbool b => cases b <;> simp [jsonTokens] at htok
            | cons t ts =>
              have hhd := jsonTokens_head_ne_arrClose e0
              rw [htok] at hhd
              simpa using hhd
          | cons e2 r2 =>
            simp only [jsonTokens.jsonArrTokens, List.append_assoc]
            cases htok : jsonTokens e0 with
            | nil =>
              exfalso
              cases e0 with
              | vnull | vnum _ | vstr _ | varr _ | vobj _ => simp [jsonTokens] at htok
              | vbool b => cases b <;> simp [jsonTokens] at htok
            | cons t ts =>
              have hhd := jsonTokens_head_ne_arrClose e0
              rw [htok] at hhd
              simpa using hhd
        split
        · rename_i r heq
          exfalso
          apply hne_close
          simp only [List.nil_append] at heq
          rw [heq]; rfl
        · have hf' : (jsonTokens.jsonArrTokens (e0 :: es0)).length + 1 ≤ f' := by
            simp only [jsonTokens, List.length_cons, List.length_append] at hfuel
            omega
          have hres := harr (e0 :: es0) [] f' (by simp) hv hf'
          simpa using hres
  | 0, .vobj _, hv, _, _, _, _, _ => False.elim hv
  | d + 1, .vobj kvs, hv, fuel, depth, rest, hdepth, hfuel => by
    have hnotgt : ¬ (depth + 1 > maxJsonDepth) := by omega
    cases kvs with
    | nil =>
      cases fuel with
      | zero => simp [jsonTokens] at hfuel
      | succ f =>
        simp [jsonTokens, jsonTokens.jsonObjTokens, parseJsonStep, hnotgt]
    | cons kv0 kvs0 =>
      have hobj : ∀ (es : List (Bytes × SettingsValue)) (acc : List (Bytes × SettingsValue)) (f : Nat),
          es ≠ [] →
          (∀ kv ∈ es, ValidJsonValue d kv.2) →
          (jsonTokens.jsonObjTokens es).length + 1 ≤ f →
          parseJsonStep f (depth + 1) (.obj acc) (jsonTokens.jsonObjTokens es ++ .objClose :: rest) =
            some (.vobj (acc ++ es), rest) := by
        intro es
        induction es with
        | nil => intro _ _ hne; exact absurd rfl hne
        | cons kv tail ih =>
          rcases kv with ⟨k, val⟩
          intro acc f _ hes hf
          have hval := parseJsonStep_jsonTokens d val (hes (k, val) (List.mem_cons_self ..))
          cases f with
          | zero => omega
          | succ f' =>
            cases tail with
            | nil =>
              simp only [jsonTokens.jsonObjTokens, List.cons_append, List.nil_append]
              conv => lhs; unfold parseJsonStep
              dsimp only
              have hfv : (jsonTokens val).length ≤ f' := by
                simp only [jsonTokens.jsonObjTokens, List.length_append, List.length_cons,
                  List.length_nil] at hf
                omega
              rw [hval f' (depth + 1) (.objClose :: rest) (by omega) hfv]
            | cons kv2 rest2 =>
              simp only [jsonTokens.jsonObjTokens, List.cons_append, List.nil_append,
                List.append_assoc]
              conv => lhs; unfold parseJsonStep
              dsimp only
              have hfv : (jsonTokens val).length ≤ f' := by
                simp only [jsonTokens.jsonObjTokens, List.length_append, List.length_cons,
                  List.length_nil] at hf
                omega
              rw [hval f' (depth + 1) (.comma :: (jsonTokens.jsonObjTokens (kv2 :: rest2) ++ .objClose :: rest))
                (by omega) hfv]
              dsimp only
              have hft : (jsonTokens.jsonObjTokens (kv2 :: rest2)).length + 1 ≤ f' := by
                simp only [jsonTokens.jsonObjTokens, List.length_append, List.length_cons,
                  List.length_nil] at hf
                omega
              rw [ih (acc ++ [(k, val)]) f' (by simp) (fun x hx => hes x (List.mem_cons_of_mem _ hx)) hft]
              simp [List.append_assoc]
      cases fuel with
      | zero => simp [jsonTokens] at hfuel
      | succ f' =>
        rcases kv0 with ⟨k0, v0⟩
        simp only [jsonTokens, List.cons_append, List.append_assoc]
        conv => lhs; unfold parseJsonStep
        simp only [hnotgt, ↓reduceIte]
        have hf' : (jsonTokens.jsonObjTokens ((k0, v0) :: kvs0)).length + 1 ≤ f' := by
          simp only [jsonTokens, List.length_cons, List.length_append] at hfuel
          omega
        cases kvs0 with
        | nil =>
          have hres := hobj [(k0, v0)] [] f' (by simp) hv hf'
          simpa [jsonTokens.jsonObjTokens] using hres
        | cons kv2 r2 =>
          have hres := hobj ((k0, v0) :: kv2 :: r2) [] f' (by simp) hv hf'
          simpa [jsonTokens.jsonObjTokens] using hres
termination_by d _ _ _ _ _ _ _ => d

theorem parseJson_writeSettings (values : List (Bytes × SettingsValue))
    (hvalid : ∀ kv ∈ values, ValidJsonValue 510 kv.2) :
    parseJson (writeSettings values) =
      some (.vobj ((settingsWarnMsgKey, .vstr settingsWarnMsgValue) :: values)) := by
  let obj : SettingsValue := .vobj ((settingsWarnMsgKey, .vstr settingsWarnMsgValue) :: values)
  have hv_obj : ValidJsonValue 511 obj := by
    intro kv hkv
    rcases List.mem_cons.mp hkv with rfl | hmem
    · trivial
    · exact hvalid kv hmem
  have hlex := jsonTokens_le_writeJsonAux_and_lex 511 obj hv_obj 1
  have hlex_res : lexJson (writeSettings values) = some (jsonTokens obj) := by
    unfold lexJson writeSettings
    have hstep := hlex.2 ((writeJsonAux 4 1 obj ++ [0x0a]).length + 1) [] [0x0a]
      (by rw [List.length_append]; have := hlex.1; omega) (Or.inl rfl)
    change lexJsonAux ((writeJsonAux 4 1 obj ++ [0x0a]).length + 1) [] (writeJsonAux 4 1 obj ++ [0x0a]) =
      some (jsonTokens obj)
    rw [hstep]
    cases hrem : (writeJsonAux 4 1 obj ++ [0x0a]).length + 1 - (jsonTokens obj).length with
    | zero =>
      simp [lexJsonAux, trimLeftBy, isJsonSpaceByte]
    | succ f =>
      simp [lexJsonAux, trimLeftBy, isJsonSpaceByte]
  unfold parseJson
  rw [hlex_res]
  dsimp only
  have hp := parseJsonStep_jsonTokens 511 obj hv_obj ((jsonTokens obj).length + 1) 0 []
    (by unfold maxJsonDepth; omega) (by omega)
  simp only [List.append_nil] at hp
  rw [hp]

def UniqueKeys : List (Bytes × SettingsValue) → Prop
  | [] => True
  | (k, _) :: rest => assocFind k rest = none ∧ UniqueKeys rest

private theorem insertUniqueSettings_spec (kvs acc : List (Bytes × SettingsValue))
    (hu : UniqueKeys kvs)
    (hdisj : ∀ k v, assocFind k kvs = some v → assocFind k acc = none) :
    ∃ m, insertUniqueSettings acc kvs = some m ∧
      ∀ k, assocFind k m =
        match assocFind k kvs with
        | some v => some v
        | none => assocFind k acc := by
  induction kvs generalizing acc with
  | nil =>
    refine ⟨acc, rfl, ?_⟩
    intro k; rfl
  | cons kv rest ih =>
    rcases kv with ⟨k0, v0⟩
    rcases hu with ⟨hnotmem, hurest⟩
    have hacc0 : assocFind k0 acc = none :=
      hdisj k0 v0 (by simp [assocFind])
    have hdisj' : ∀ k v, assocFind k rest = some v → assocFind k (assocSet k0 v0 acc) = none := by
      intro k v hfind
      have hne : k ≠ k0 := by
        intro heq; subst heq; rw [hnotmem] at hfind; cases hfind
      rw [assocFind_set_other k k0 v0 acc hne]
      exact hdisj k v (by simp [assocFind, beq_false_of_ne hne.symm, hfind])
    obtain ⟨m, hins, hlookup⟩ := ih (assocSet k0 v0 acc) hurest hdisj'
    refine ⟨m, ?_, ?_⟩
    · simp only [insertUniqueSettings, hacc0, hins]
    · intro k
      rw [hlookup k]
      by_cases hkk : k = k0
      · subst hkk
        simp [hnotmem, assocFind, assocFind_set_same]
      · have hne : (k0 == k) = false := beq_false_of_ne (Ne.symm hkk)
        simp only [assocFind, hne, Bool.false_eq_true, ↓reduceIte, assocFind_set_other k k0 v0 acc hkk]

theorem readSettings_writeSettings_roundtrip (values : List (Bytes × SettingsValue))
    (hvalid : ∀ kv ∈ values, ValidJsonValue 510 kv.2)
    (huniq : UniqueKeys values)
    (hnowarn : assocFind settingsWarnMsgKey values = none) :
    ∃ m, readSettings (writeSettings values) = some m ∧
      ∀ k, assocFind k m = assocFind k values := by
  have hp := parseJson_writeSettings values hvalid
  have hu_all : UniqueKeys ((settingsWarnMsgKey, .vstr settingsWarnMsgValue) :: values) :=
    ⟨hnowarn, huniq⟩
  obtain ⟨m0, hins, hlookup⟩ :=
    insertUniqueSettings_spec ((settingsWarnMsgKey, .vstr settingsWarnMsgValue) :: values) []
      hu_all (fun _ _ _ => rfl)
  refine ⟨assocErase settingsWarnMsgKey m0, ?_, ?_⟩
  · unfold readSettings
    rw [hp]
    dsimp only
    rw [hins]
  · intro k
    by_cases hkw : k = settingsWarnMsgKey
    · subst hkw
      rw [assocFind_erase_same, hnowarn]
    · rw [assocFind_erase_other k settingsWarnMsgKey m0 hkw, hlookup k]
      have hne : (settingsWarnMsgKey == k) = false := beq_false_of_ne (Ne.symm hkw)
      simp only [assocFind, hne, Bool.false_eq_true, ↓reduceIte]
      cases assocFind k values <;> rfl

example :
    let vals : List (Bytes × SettingsValue) :=
      [ (ascii "escaped", .vstr (ascii "hello \"world\"\n\\path\t" ++ [0x01])),
        (ascii "posnum", .vnum (ascii "42195")),
        (ascii "negnum", .vnum (ascii "-9876")),
        (ascii "zero", .vnum [0x30]),
        (ascii "flag", .vbool true),
        (ascii "empty", .vnull),
        (ascii "empty_arr", .varr []),
        (ascii "arr", .varr [.vstr (ascii "a\nb"), .vnum (ascii "10")]),
        (ascii "obj", .vobj [(ascii "nested", .vnum (ascii "-7")), (ascii "off", .vbool false)]) ]
    ∃ m, readSettings (writeSettings vals) = some m ∧
      ∀ k, assocFind k m = assocFind k vals := by
  intro vals
  have hv_pos : ValidJsonNum (ascii "42195") :=
    validJsonNum_pos_digits 0x34 (ascii "2195") (by decide) (by decide) (by decide)
  have hv_neg : ValidJsonNum (ascii "-9876") :=
    validJsonNum_neg_pos_digits 0x39 (ascii "876") (by decide) (by decide) (by decide)
  have hv_10 : ValidJsonNum (ascii "10") :=
    validJsonNum_pos_digits 0x31 [0x30] (by decide) (by decide) (by decide)
  have hv_m7 : ValidJsonNum (ascii "-7") :=
    validJsonNum_neg_pos_digits 0x37 [] (by decide) (by decide) (by decide)
  apply readSettings_writeSettings_roundtrip vals
  · intro kv hkv
    simp only [vals, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · exact hv_pos
    · exact hv_neg
    · exact validJsonNum_zero
    · trivial
    · trivial
    · intro e he; cases he
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · trivial
      · exact hv_10
    · intro kv2 hkv2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv2
      rcases hkv2 with rfl | rfl
      · exact hv_m7
      · trivial
  · repeat (constructor; · decide)
    trivial
  · decide

theorem getConfigOptions_empty (filepath : Bytes) :
    getConfigOptions [] filepath = { ok := true, options := [], sections := [] } := rfl

theorem parseConfigLine_blank_invariant (filepath prefixStr : Bytes) (linenr : Nat) :
    parseConfigLine filepath linenr prefixStr [] = some (prefixStr, none, none) := by
  simp [parseConfigLine, findFirstByte, findFirstByteAux, trimConfig, trimBy, trimLeftBy]

theorem parseConfigLine_comment_invariant (filepath prefixStr comment : Bytes) (linenr : Nat) :
    parseConfigLine filepath linenr prefixStr (0x23 :: comment) = some (prefixStr, none, none) := by
  simp [parseConfigLine, findFirstByte, findFirstByteAux, trimConfig, trimBy, trimLeftBy]

theorem getConfigOptionsLoop_blank_line_invariant (filepath prefixStr : Bytes) (linenr : Nat)
    (opts : List (Bytes × Bytes)) (secs : List SectionInfo) (rest : List Bytes) :
    (getConfigOptionsLoop filepath linenr prefixStr opts secs ([] :: rest)).ok =
      (getConfigOptionsLoop filepath (linenr + 1) prefixStr opts secs rest).ok ∧
    (getConfigOptionsLoop filepath linenr prefixStr opts secs ([] :: rest)).options =
      (getConfigOptionsLoop filepath (linenr + 1) prefixStr opts secs rest).options := by
  simp [getConfigOptionsLoop, parseConfigLine_blank_invariant]

theorem getConfigOptionsLoop_comment_line_invariant (filepath prefixStr comment : Bytes) (linenr : Nat)
    (opts : List (Bytes × Bytes)) (secs : List SectionInfo) (rest : List Bytes) :
    (getConfigOptionsLoop filepath linenr prefixStr opts secs ((0x23 :: comment) :: rest)).ok =
      (getConfigOptionsLoop filepath (linenr + 1) prefixStr opts secs rest).ok ∧
    (getConfigOptionsLoop filepath linenr prefixStr opts secs ((0x23 :: comment) :: rest)).options =
      (getConfigOptionsLoop filepath (linenr + 1) prefixStr opts secs rest).options := by
  simp [getConfigOptionsLoop, parseConfigLine_comment_invariant]

theorem isConfSupported_iff (k : Bytes) :
    isConfSupported k = true ↔ k ≠ ascii "conf" := by
  unfold isConfSupported confBytes
  exact bne_iff_ne

theorem settingName_strips_dash (rest : Bytes) :
    settingName (0x2d :: rest) = rest := rfl

theorem settingName_no_dash (b : UInt8) (rest : Bytes) (h : b ≠ 0x2d) :
    settingName (b :: rest) = b :: rest := by
  unfold settingName
  split
  · next heq => exact absurd (by injection heq) h
  · rfl

private theorem findFirstByteAux_none_iff (target : UInt8) (idx : Nat) (xs : Bytes) :
    findFirstByteAux target idx xs = none ↔ target ∉ xs := by
  induction xs generalizing idx with
  | nil => simp [findFirstByteAux]
  | cons b rest ih =>
    simp only [findFirstByteAux, List.mem_cons, not_or]
    by_cases h : b = target
    · subst h; simp
    · have hb : (b == target) = false := beq_false_of_ne h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, ih (idx + 1)]
      exact ⟨fun hnr => ⟨Ne.symm h, hnr⟩, fun hpair => hpair.2⟩

theorem findFirstByte_none_iff (target : UInt8) (xs : Bytes) :
    findFirstByte target xs = none ↔ target ∉ xs :=
  findFirstByteAux_none_iff target 0 xs

private theorem findFirstByteAux_append_of_not_mem (target : UInt8) (idx : Nat) (pre suf : Bytes)
    (h : target ∉ pre) :
    findFirstByteAux target idx (pre ++ target :: suf) = some (idx + pre.length) := by
  induction pre generalizing idx with
  | nil => simp [findFirstByteAux]
  | cons b rest ih =>
    simp only [List.mem_cons, not_or] at h
    have hb : (b == target) = false := beq_false_of_ne (Ne.symm h.1)
    simp only [List.cons_append, findFirstByteAux, hb, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [ih (idx + 1) h.2]
    congr 1; omega

theorem findFirstByte_append_of_not_mem (target : UInt8) (pre suf : Bytes) (h : target ∉ pre) :
    findFirstByte target (pre ++ target :: suf) = some pre.length := by
  simpa [findFirstByte] using findFirstByteAux_append_of_not_mem target 0 pre suf h

private theorem findFirstByteAux_take_not_mem (target : UInt8) (idx pos : Nat) (xs : Bytes)
    (h : findFirstByteAux target idx xs = some pos) :
    idx ≤ pos ∧ target ∉ xs.take (pos - idx) := by
  induction xs generalizing idx with
  | nil => simp [findFirstByteAux] at h
  | cons b rest ih =>
    simp only [findFirstByteAux] at h
    by_cases heq : b = target
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp
    · have hb : (b == target) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hle, hnm⟩ := ih (idx + 1) h
      refine ⟨by omega, ?_⟩
      have hsub : pos - idx = (pos - (idx + 1)) + 1 := by omega
      rw [hsub, List.take_succ_cons]
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm heq, hnm⟩

private theorem matchNo_false (sec k : Bytes) :
    (∀ tail, k ≠ 0x6e :: 0x6f :: tail) →
    (match k with
      | 0x6e :: 0x6f :: tail => KeyInfo.mk tail sec true
      | other => KeyInfo.mk other sec false) = { name := k, sectionName := sec, negated := false } := by
  split
  · rename_i tail; intro h; exact absurd rfl (h tail)
  · intro _; rfl

theorem interpretKey_plain (k : Bytes) (hnodot : (0x2e : UInt8) ∉ k)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail) :
    interpretKey k = { name := k, sectionName := [], negated := false } := by
  unfold interpretKey
  rw [(findFirstByte_none_iff 0x2e k).mpr hnodot]
  dsimp only
  exact matchNo_false [] k hnono

theorem interpretKey_negated (k : Bytes) (hnodot : (0x2e : UInt8) ∉ k) :
    interpretKey (0x6e :: 0x6f :: k) = { name := k, sectionName := [], negated := true } := by
  have hnm : (0x2e : UInt8) ∉ (0x6e :: 0x6f :: k) := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, hnodot⟩
  unfold interpretKey
  rw [(findFirstByte_none_iff 0x2e _).mpr hnm]
  rfl

theorem interpretKey_section_plain (sec k : Bytes) (hnodot : (0x2e : UInt8) ∉ sec)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail) :
    interpretKey (sec ++ 0x2e :: k) = { name := k, sectionName := sec, negated := false } := by
  unfold interpretKey
  rw [findFirstByte_append_of_not_mem 0x2e sec k hnodot]
  dsimp only
  have htake : (sec ++ 0x2e :: k).take sec.length = sec := List.take_left
  have hdrop : (sec ++ 0x2e :: k).drop (sec.length + 1) = k := by
    rw [show sec ++ 0x2e :: k = (sec ++ [0x2e]) ++ k by simp]
    have hlen : (sec ++ [0x2e]).length = sec.length + 1 := by simp
    rw [← hlen, List.drop_left]
  rw [htake, hdrop]
  exact matchNo_false sec k hnono

theorem interpretKey_section_negated (sec k : Bytes) (hnodot : (0x2e : UInt8) ∉ sec) :
    interpretKey (sec ++ 0x2e :: 0x6e :: 0x6f :: k) =
      { name := k, sectionName := sec, negated := true } := by
  unfold interpretKey
  rw [findFirstByte_append_of_not_mem 0x2e sec (0x6e :: 0x6f :: k) hnodot]
  dsimp only
  have htake : (sec ++ 0x2e :: 0x6e :: 0x6f :: k).take sec.length = sec := List.take_left
  have hdrop : (sec ++ 0x2e :: 0x6e :: 0x6f :: k).drop (sec.length + 1) = 0x6e :: 0x6f :: k := by
    rw [show sec ++ 0x2e :: 0x6e :: 0x6f :: k = (sec ++ [0x2e]) ++ (0x6e :: 0x6f :: k) by simp]
    have hlen : (sec ++ [0x2e]).length = sec.length + 1 := by simp
    rw [← hlen, List.drop_left]
  rw [htake, hdrop]
  rfl

theorem interpretKey_nosec_section (sec k : Bytes) (hnodot : (0x2e : UInt8) ∉ sec)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail) :
    interpretKey (0x6e :: 0x6f :: (sec ++ 0x2e :: k)) =
      { name := k, sectionName := 0x6e :: 0x6f :: sec, negated := false } := by
  have hnm : (0x2e : UInt8) ∉ (0x6e :: 0x6f :: sec) := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, hnodot⟩
  simpa [List.cons_append] using interpretKey_section_plain (0x6e :: 0x6f :: sec) k hnm hnono

theorem interpretKey_dash_forms (sec k : Bytes)
    (hnodot_k : (0x2e : UInt8) ∉ k) (hnodot_s : (0x2e : UInt8) ∉ sec)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail) :
    interpretKey (settingName (0x2d :: k)) = { name := k, sectionName := [], negated := false } ∧
    interpretKey (settingName (0x2d :: 0x6e :: 0x6f :: k)) = { name := k, sectionName := [], negated := true } ∧
    interpretKey (settingName (0x2d :: (sec ++ 0x2e :: k))) = { name := k, sectionName := sec, negated := false } ∧
    interpretKey (settingName (0x2d :: 0x6e :: 0x6f :: (sec ++ 0x2e :: k))) =
      { name := k, sectionName := 0x6e :: 0x6f :: sec, negated := false } :=
  ⟨interpretKey_plain k hnodot_k hnono,
   interpretKey_negated k hnodot_k,
   interpretKey_section_plain sec k hnodot_s hnono,
   interpretKey_nosec_section sec k hnodot_s hnono⟩

theorem interpretKey_nondash_preserves (b : UInt8) (rest : Bytes)
    (hnd : b ≠ 0x2d) (hnodot : (0x2e : UInt8) ∉ b :: rest)
    (hnono : ∀ tail, b :: rest ≠ 0x6e :: 0x6f :: tail) :
    interpretKey (settingName (b :: rest)) = { name := b :: rest, sectionName := [], negated := false } := by
  rw [settingName_no_dash b rest hnd]
  exact interpretKey_plain (b :: rest) hnodot hnono

theorem interpretKey_section_dot_free (key : Bytes) :
    (0x2e : UInt8) ∉ (interpretKey key).sectionName := by
  unfold interpretKey
  cases hf : findFirstByte 0x2e key with
  | none =>
    dsimp only
    split <;> simp
  | some idx =>
    have hnm := (findFirstByteAux_take_not_mem 0x2e 0 idx key hf).2
    simp only [Nat.sub_zero] at hnm
    dsimp only
    split <;> exact hnm

theorem interpretValue_negated_none (k : KeyInfo) (flags : UInt32)
    (hneg : k.negated = true) (hallow : (flags &&& Flags.disallowNegation) = 0) :
    interpretValue k none flags = some (.vbool false) := by
  simp [interpretValue, hneg, hallow]

theorem interpretValue_negated_some (k : KeyInfo) (v : Bytes) (flags : UInt32)
    (hneg : k.negated = true) (hallow : (flags &&& Flags.disallowNegation) = 0) :
    interpretValue k (some v) flags = some (.vbool (!interpretBool v)) := by
  unfold interpretValue
  simp only [hneg, ↓reduceIte, hallow, bne_self_eq_false, Bool.false_eq_true]
  cases interpretBool v <;> rfl

theorem interpretValue_nonneg_some (k : KeyInfo) (v : Bytes) (flags : UInt32)
    (hneg : k.negated = false) :
    interpretValue k (some v) flags = some (.vstr v) := by
  simp [interpretValue, hneg]

theorem interpretValue_nonneg_elided (k : KeyInfo) (flags : UInt32)
    (hneg : k.negated = false) (hallow : (flags &&& Flags.disallowElision) = 0) :
    interpretValue k none flags = some (.vstr []) := by
  simp [interpretValue, hneg, hallow]

theorem interpretValue_disallow_negation (k : KeyInfo) (val : Option Bytes) (flags : UInt32)
    (hneg : k.negated = true) (hdis : (flags &&& Flags.disallowNegation) ≠ 0) :
    interpretValue k val flags = none := by
  simp [interpretValue, hneg, hdis]

theorem interpretValue_disallow_elision (k : KeyInfo) (flags : UInt32)
    (hneg : k.negated = false) (hdis : (flags &&& Flags.disallowElision) ≠ 0) :
    interpretValue k none flags = none := by
  simp [interpretValue, hneg, hdis]

theorem interpretValue_allowAny_negated_none (k : KeyInfo) (hneg : k.negated = true) :
    interpretValue k none Flags.allowAny = some (.vbool false) := by
  simp [interpretValue, hneg, Flags.allowAny, Flags.disallowNegation]

theorem interpretValue_allowAny_nonneg (k : KeyInfo) (val : Option Bytes)
    (hneg : k.negated = false) :
    interpretValue k val Flags.allowAny = some (.vstr (val.getD [])) := by
  cases val <;> simp [interpretValue, hneg, Flags.allowAny, Flags.disallowElision]

theorem settingToString_all_constructors (b : Bool) (s : Bytes)
    (xs : List SettingsValue) (kvs : List (Bytes × SettingsValue)) :
    settingToString .vnull = none ∧
    settingToString (.vbool b) = some (if b then [0x31] else [0x30]) ∧
    settingToString (.vstr s) = some s ∧
    settingToString (.vnum s) = some s ∧
    settingToString (.varr xs) = none ∧
    settingToString (.vobj kvs) = none := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem settingToString_isSome_iff (v : SettingsValue) :
    (settingToString v).isSome = true ↔
      (∃ b, v = .vbool b) ∨ (∃ s, v = .vstr s) ∨ (∃ s, v = .vnum s) := by
  cases v with
  | vnull => simp [settingToString]
  | vbool b => cases b <;> simp [settingToString]
  | vstr s => simp [settingToString]
  | vnum s => simp [settingToString]
  | varr xs => simp [settingToString]
  | vobj kvs => simp [settingToString]

theorem settingToBool_all_constructors (b : Bool) (s : Bytes)
    (xs : List SettingsValue) (kvs : List (Bytes × SettingsValue)) :
    settingToBool .vnull = none ∧
    settingToBool (.vbool b) = some b ∧
    settingToBool (.vstr s) = some (interpretBool s) ∧
    settingToBool (.vnum s) = none ∧
    settingToBool (.varr xs) = none ∧
    settingToBool (.vobj kvs) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem settingToBool_isSome_iff (v : SettingsValue) :
    (settingToBool v).isSome = true ↔ (∃ b, v = .vbool b) ∨ (∃ s, v = .vstr s) := by
  cases v with
  | vnull => simp [settingToBool]
  | vbool b => simp [settingToBool]
  | vstr s => simp [settingToBool]
  | vnum s => simp [settingToBool]
  | varr xs => simp [settingToBool]
  | vobj kvs => simp [settingToBool]

private theorem digitsToNat_foldl_ge (acc : Nat) (ds : Bytes) :
    acc ≤ ds.foldl (fun a b => a * 10 + (b.toNat - 0x30)) acc := by
  induction ds generalizing acc with
  | nil => exact Nat.le_refl acc
  | cons b rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih (acc * 10 + (b.toNat - 0x30))
    omega

private theorem trimLeftBy_head_false (p : UInt8 → Bool) (b : UInt8) (rest : Bytes)
    (hp : p b = false) :
    trimLeftBy p (b :: rest) = b :: rest := by
  simp [trimLeftBy, hp]

private theorem trimBy_head_nonspace (p : UInt8 → Bool) (b : UInt8) (rest : Bytes)
    (hp : p b = false) :
    ∃ tail, trimBy p (b :: rest) = b :: tail := by
  unfold trimBy
  rw [trimLeftBy_head_false p b rest hp]
  have hrev : ∀ (xs : Bytes),
      ∃ tail, (trimLeftBy p (xs ++ [b])).reverse = b :: tail := by
    intro xs
    induction xs with
    | nil => simp [trimLeftBy, hp]
    | cons x xr ih =>
      simp only [List.cons_append, trimLeftBy]
      split
      · exact ih
      · exact ⟨(x :: xr).reverse, by simp⟩
  simpa [List.reverse_cons] using hrev rest.reverse

theorem settingToBool_vstr_cases (s : Bytes) :
    settingToBool (.vstr s) = some (if s.isEmpty then true else localeIndependentAtoiInt32 s != 0) := by
  cases s <;> rfl

theorem settingToBool_vstr_nonempty (s : Bytes) (hne : s ≠ []) :
    settingToBool (.vstr s) = some (localeIndependentAtoiInt32 s != 0) := by
  cases s with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

theorem settingToBool_vstr_pos_digit (d : UInt8) (rest : Bytes)
    (hlo : 0x31 ≤ d) (hhi : d ≤ 0x39) :
    settingToBool (.vstr (d :: rest)) = some true := by
  have hd_nat : 49 ≤ d.toNat ∧ d.toNat ≤ 57 := ⟨hlo, hhi⟩
  have hdig : isDigitByte d = true := by
    unfold isDigitByte
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 48 ≤ d.toNat; omega, hhi⟩
  have hp := isDigitByte_not_punct d hdig
  have hnotsp : isAsciiSpaceByte d = false := hp.2.1
  have hne_plus : d ≠ 0x2b := hp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hne_minus : d ≠ 0x2d := hp.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨tail, htrim⟩ := trimBy_head_nonspace isAsciiSpaceByte d rest hnotsp
  have hne_pm : ∀ t, d :: tail ≠ 0x2b :: 0x2d :: t := fun _ h => hne_plus (List.cons.inj h).1
  have hne_p : ∀ t, d :: tail ≠ 0x2b :: t := fun _ h => hne_plus (List.cons.inj h).1
  have hne_m : ∀ t, d :: tail ≠ 0x2d :: t := fun _ h => hne_minus (List.cons.inj h).1
  have hatoi : localeIndependentAtoiInt32 (d :: rest) > 0 := by
    unfold localeIndependentAtoiInt32 localeIndependentAtoiSigned trimAsciiSpace
    dsimp only
    rw [htrim]
    simp only [takeDigits, hdig, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
      digitsToNat, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    have hge := digitsToNat_foldl_ge (d.toNat - 48) (takeDigits tail)
    have hpos : 0 < List.foldl (fun acc b => acc * 10 + (b.toNat - 48)) (d.toNat - 48) (takeDigits tail) := by
      omega
    split
    · unfold int32Max; omega
    · exact Int.ofNat_lt.mpr hpos
  unfold settingToBool interpretBool
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  exact bne_iff_ne.mpr (by omega)

theorem settingToBool_vstr_non_numeric (b : UInt8) (rest : Bytes)
    (hnotsp : isAsciiSpaceByte b = false)
    (hnotdig : isDigitByte b = false)
    (hne_plus : b ≠ 0x2b) (hne_minus : b ≠ 0x2d) :
    settingToBool (.vstr (b :: rest)) = some false := by
  obtain ⟨tail, htrim⟩ := trimBy_head_nonspace isAsciiSpaceByte b rest hnotsp
  have hne_pm : ∀ t, b :: tail ≠ 0x2b :: 0x2d :: t := fun _ h => hne_plus (List.cons.inj h).1
  have hne_p : ∀ t, b :: tail ≠ 0x2b :: t := fun _ h => hne_plus (List.cons.inj h).1
  have hne_m : ∀ t, b :: tail ≠ 0x2d :: t := fun _ h => hne_minus (List.cons.inj h).1
  have hatoi : localeIndependentAtoiInt32 (b :: rest) = 0 := by
    unfold localeIndependentAtoiInt32 localeIndependentAtoiSigned trimAsciiSpace
    dsimp only
    rw [htrim]
    simp [takeDigits, hnotdig]
  simp [settingToBool, interpretBool, hatoi]

private theorem digitsToNat_replicate_zero (n : Nat) :
    digitsToNat (List.replicate n (0x30 : UInt8)) = 0 := by
  have haux : ∀ k, List.foldl (fun acc (b : UInt8) => acc * 10 + (b.toNat - 48)) 0 (List.replicate k (0x30 : UInt8)) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [List.replicate_succ, List.foldl_cons]
      exact ih
  exact haux n

private theorem takeDigits_replicate_zero (n : Nat) :
    takeDigits (List.replicate n (0x30 : UInt8)) = List.replicate n (0x30 : UInt8) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [List.replicate_succ, takeDigits, isDigitByte, ih]

private theorem trimBy_head2_nonspace (p : UInt8 → Bool) (b1 b2 : UInt8) (rest : Bytes)
    (hp1 : p b1 = false) (hp2 : p b2 = false) :
    ∃ tail, trimBy p (b1 :: b2 :: rest) = b1 :: b2 :: tail := by
  unfold trimBy
  rw [trimLeftBy_head_false p b1 (b2 :: rest) hp1]
  have hrev : ∀ (xs : Bytes),
      ∃ tail, (trimLeftBy p (xs ++ [b2, b1])).reverse = b1 :: b2 :: tail := by
    intro xs
    induction xs with
    | nil => simp [trimLeftBy, hp2]
    | cons x xr ih =>
      simp only [List.cons_append, trimLeftBy]
      split
      · exact ih
      · exact ⟨(x :: xr).reverse, by simp⟩
  have hr : (b1 :: b2 :: rest).reverse = rest.reverse ++ [b2, b1] := by
    simp [List.reverse_cons, List.append_assoc]
  rw [hr]
  exact hrev rest.reverse

theorem settingToBool_vstr_zeros (n : Nat) :
    settingToBool (.vstr (List.replicate (n + 1) (0x30 : UInt8))) = some false := by
  have hnotsp : ∀ b ∈ List.replicate (n + 1) (0x30 : UInt8), isAsciiSpaceByte b = false := by
    intro b hb
    rw [List.mem_replicate] at hb
    rw [hb.2]; decide
  have htrim : trimAsciiSpace (List.replicate (n + 1) (0x30 : UInt8)) = List.replicate (n + 1) (0x30 : UInt8) := by
    unfold trimAsciiSpace trimBy
    have hleft : ∀ ys : Bytes, (∀ b ∈ ys, isAsciiSpaceByte b = false) → trimLeftBy isAsciiSpaceByte ys = ys := by
      intro ys hys
      cases ys with
      | nil => rfl
      | cons b r => simp [trimLeftBy, hys b (List.mem_cons_self ..)]
    rw [hleft _ hnotsp]
    rw [hleft _ (fun b hb => hnotsp b (List.mem_reverse.mp hb))]
    exact List.reverse_reverse _
  have hatoi : localeIndependentAtoiInt32 (List.replicate (n + 1) (0x30 : UInt8)) = 0 := by
    unfold localeIndependentAtoiInt32 localeIndependentAtoiSigned
    dsimp only
    rw [htrim, List.replicate_succ]
    have hne_pm : ∀ t, (0x30 : UInt8) :: List.replicate n (0x30 : UInt8) ≠ 0x2b :: 0x2d :: t := fun _ h => by cases h
    have hne_p : ∀ t, (0x30 : UInt8) :: List.replicate n (0x30 : UInt8) ≠ 0x2b :: t := fun _ h => by cases h
    have hne_m : ∀ t, (0x30 : UInt8) :: List.replicate n (0x30 : UInt8) ≠ 0x2d :: t := fun _ h => by cases h
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← List.replicate_succ, takeDigits_replicate_zero, digitsToNat_replicate_zero]
    simp [int32Max]
  unfold settingToBool interpretBool
  dsimp only
  rw [hatoi]
  simp [List.isEmpty_replicate]

theorem settingToBool_vstr_zero_then_nondigit (b : UInt8) (rest : Bytes)
    (hnd : isDigitByte b = false) (hnotsp : isAsciiSpaceByte b = false) :
    settingToBool (.vstr (0x30 :: b :: rest)) = some false := by
  obtain ⟨tail, htrim⟩ := trimBy_head2_nonspace isAsciiSpaceByte 0x30 b rest (by decide) hnotsp
  have hatoi : localeIndependentAtoiInt32 (0x30 :: b :: rest) = 0 := by
    unfold localeIndependentAtoiInt32 localeIndependentAtoiSigned trimAsciiSpace
    dsimp only
    rw [htrim]
    have hne_pm : ∀ t, (0x30 : UInt8) :: b :: tail ≠ 0x2b :: 0x2d :: t := fun _ h => by cases h
    have hne_p : ∀ t, (0x30 : UInt8) :: b :: tail ≠ 0x2b :: t := fun _ h => by cases h
    have hne_m : ∀ t, (0x30 : UInt8) :: b :: tail ≠ 0x2d :: t := fun _ h => by cases h
    simp only [takeDigits, show isDigitByte 0x30 = true by decide, hnd, ↓reduceIte,
      Bool.false_eq_true, List.isEmpty_cons, digitsToNat, List.foldl_cons, List.foldl_nil]
    decide
  simp [settingToBool, interpretBool, hatoi]

theorem settingToBool_vstr_neg_nonzero (d : UInt8) (rest : Bytes)
    (hlo : 0x31 ≤ d) (hhi : d ≤ 0x39) :
    settingToBool (.vstr (0x2d :: d :: rest)) = some true := by
  have hd_nat : 49 ≤ d.toNat ∧ d.toNat ≤ 57 := ⟨hlo, hhi⟩
  have hdig : isDigitByte d = true := by
    unfold isDigitByte
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by change 48 ≤ d.toNat; omega, hhi⟩
  have hnotsp_d : isAsciiSpaceByte d = false := (isDigitByte_not_punct d hdig).2.1
  obtain ⟨tail, htrim⟩ := trimBy_head2_nonspace isAsciiSpaceByte 0x2d d rest (by decide) hnotsp_d
  have hatoi : localeIndependentAtoiInt32 (0x2d :: d :: rest) < 0 := by
    unfold localeIndependentAtoiInt32 localeIndependentAtoiSigned trimAsciiSpace
    dsimp only
    rw [htrim]
    have hne_pm : ∀ t, (0x2d : UInt8) :: d :: tail ≠ 0x2b :: 0x2d :: t := fun _ h => by cases h
    have hne_p : ∀ t, (0x2d : UInt8) :: d :: tail ≠ 0x2b :: t := fun _ h => by cases h
    simp only [takeDigits, hdig, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
      digitsToNat, List.foldl_cons, Nat.zero_mul, Nat.zero_add]
    have hge := digitsToNat_foldl_ge (d.toNat - 48) (takeDigits tail)
    have hpos : 0 < List.foldl (fun acc b => acc * 10 + (b.toNat - 48)) (d.toNat - 48) (takeDigits tail) := by
      omega
    split
    · unfold int32Min; omega
    · have hlt : (0 : Int) < Int.ofNat (List.foldl (fun acc b => acc * 10 + (b.toNat - 48)) (d.toNat - 48) (takeDigits tail)) :=
        Int.ofNat_lt.mpr hpos
      omega
  unfold settingToBool interpretBool
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  exact bne_iff_ne.mpr (by omega)

theorem settingTo_all_constructors (b : Bool) (s : Bytes)
    (xs : List SettingsValue) (kvs : List (Bytes × SettingsValue)) :
    settingTo .vnull = none ∧
    settingTo (.vbool b) = some (if b then 1 else 0) ∧
    settingTo (.vnum s) = parseStrictInt64 s ∧
    settingTo (.vstr s) = some (localeIndependentAtoiInt64 s) ∧
    settingTo (.varr xs) = none ∧
    settingTo (.vobj kvs) = none := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem atoiSigned_body_bounds (minVal maxVal : Int) (hmin : minVal ≤ 0) (hmax : 0 ≤ maxVal)
    (neg : Bool) (rest : Bytes) :
    let ds := takeDigits rest
    let res := if ds.isEmpty then 0
      else if neg then
        let v := -(Int.ofNat (digitsToNat ds))
        if v < minVal then minVal else v
      else
        let v := Int.ofNat (digitsToNat ds)
        if v > maxVal then maxVal else v
    minVal ≤ res ∧ res ≤ maxVal := by
  dsimp only
  have hnn : (0 : Int) ≤ Int.ofNat (digitsToNat (takeDigits rest)) := Int.natCast_nonneg _
  split
  · omega
  · cases neg <;> split <;> omega

theorem settingTo_bounds (v : SettingsValue) (n : Int) (h : settingTo v = some n) :
    int64Min ≤ n ∧ n ≤ int64Max := by
  cases v with
  | vnull => simp [settingTo] at h
  | vbool b =>
    cases b <;> simp only [settingTo, Option.some.injEq] at h <;> subst h <;>
      unfold int64Min int64Max <;> omega
  | vnum s =>
    unfold settingTo parseStrictInt64 parseStrictSignedInt at h
    dsimp only at h
    split at h <;> (simp at h; rcases h with ⟨_, hb, rfl⟩; exact hb)
  | vstr s =>
    unfold settingTo localeIndependentAtoiInt64 localeIndependentAtoiSigned at h
    injection h with hn
    subst hn
    exact atoiSigned_body_bounds int64Min int64Max (by unfold int64Min; omega) (by unfold int64Max; omega) _ _
  | varr _ => simp [settingTo] at h
  | vobj _ => simp [settingTo] at h

theorem settingTo_vnum_single_digit (d : UInt8) (hd : isDigitByte d = true) :
    settingTo (.vnum [d]) = some (Int.ofNat (d.toNat - 0x30)) := by
  have hne_minus : d ≠ 0x2d := (isDigitByte_not_punct d hd).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hne_m : ∀ t, [d] ≠ 0x2d :: t := fun _ h => hne_minus (List.cons.inj h).1
  have hd_nat : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by
    simp only [isDigitByte, Bool.and_eq_true, decide_eq_true_eq] at hd
    exact hd
  unfold settingTo parseStrictInt64 parseStrictSignedInt
  dsimp only
  simp only [List.isEmpty_cons, List.all_cons, hd, List.all_nil, Bool.and_true,
    Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, digitsToNat, List.foldl_cons,
    List.foldl_nil, Nat.zero_mul, Nat.zero_add, ite_eq_left_iff,
    Bool.and_eq_true, decide_eq_true_eq]
  intro hbad
  exfalso
  apply hbad
  change int64Min ≤ ↑(d.toNat - 48) ∧ ↑(d.toNat - 48) ≤ int64Max
  unfold int64Min int64Max
  omega

theorem isArgNegated_implies_isArgSet (mgr : ArgsManager) (arg : Bytes)
    (h : mgr.isArgNegated arg = true) :
    mgr.isArgSet arg = true := by
  unfold ArgsManager.isArgNegated ArgsManager.isArgSet at *
  cases hv : mgr.getSetting arg <;> simp_all [SettingsValue.isFalse, SettingsValue.isNull]

theorem isArgNegated_implies_getBoolArg_false (mgr : ArgsManager) (arg : Bytes)
    (h : mgr.isArgNegated arg = true) :
    mgr.getBoolArg arg = some false := by
  unfold ArgsManager.isArgNegated ArgsManager.getBoolArg at *
  cases hv : mgr.getSetting arg with
  | vbool b =>
    cases b <;> simp_all [SettingsValue.isFalse, settingToBool]
  | _ => simp_all [SettingsValue.isFalse]

theorem isArgNegated_implies_getIntArg_zero (mgr : ArgsManager) (arg : Bytes)
    (h : mgr.isArgNegated arg = true) :
    mgr.getIntArg arg = some 0 := by
  unfold ArgsManager.isArgNegated ArgsManager.getIntArg at *
  cases hv : mgr.getSetting arg with
  | vbool b =>
    cases b <;> simp_all [SettingsValue.isFalse, settingTo]
  | _ => simp_all [SettingsValue.isFalse]

theorem isArgNegated_implies_getArg_zero (mgr : ArgsManager) (arg : Bytes)
    (h : mgr.isArgNegated arg = true) :
    mgr.getArg arg = some (ascii "0") := by
  unfold ArgsManager.isArgNegated ArgsManager.getArg at *
  cases hv : mgr.getSetting arg with
  | vbool b =>
    cases b <;> simp_all [SettingsValue.isFalse, settingToString, ascii]
  | _ => simp_all [SettingsValue.isFalse]

theorem forceSetArg_overrides_getArg (mgr : ArgsManager) (arg val : Bytes) :
    (mgr.forceSetArg arg val).getArg arg = some val := by
  unfold ArgsManager.forceSetArg ArgsManager.getArg ArgsManager.getSetting
  dsimp only
  have hfind : assocFind (settingName arg) (assocSet (settingName arg) (.vstr val) mgr.settings.forcedSettings) = some (.vstr val) :=
    assocFind_set_same (settingName arg) (.vstr val) mgr.settings.forcedSettings
  have hset := getSetting_forced_precedence
    { mgr.settings with forcedSettings := assocSet (settingName arg) (.vstr val) mgr.settings.forcedSettings }
    mgr.network (settingName arg) (.vstr val) (!mgr.useDefaultSection arg) hfind rfl
  change settingToString (getSetting { mgr.settings with forcedSettings := assocSet (settingName arg) (.vstr val) mgr.settings.forcedSettings }
    mgr.network (settingName arg) (!mgr.useDefaultSection arg) false false) = some val
  rw [hset]
  rfl

theorem softSetArg_preserves_existing (mgr : ArgsManager) (arg val : Bytes)
    (hset : mgr.isArgSet arg = true) :
    mgr.softSetArg arg val = (false, mgr) := by
  unfold ArgsManager.isArgSet at hset
  unfold ArgsManager.softSetArg
  simp [hset]

theorem softSetArg_sets_when_unset (mgr : ArgsManager) (arg val : Bytes)
    (hunset : mgr.isArgSet arg = false) :
    (mgr.softSetArg arg val).1 = true ∧ (mgr.softSetArg arg val).2.getArg arg = some val := by
  unfold ArgsManager.isArgSet at hunset
  have hnull : (mgr.getSetting arg).isNull = true := by
    cases h : (mgr.getSetting arg).isNull <;> simp_all
  unfold ArgsManager.softSetArg
  simp [hnull, forceSetArg_overrides_getArg]

theorem softSetBoolArg_sets_when_unset (mgr : ArgsManager) (arg : Bytes) (b : Bool)
    (hunset : mgr.isArgSet arg = false) :
    (mgr.softSetBoolArg arg b).1 = true ∧
    (mgr.softSetBoolArg arg b).2.getBoolArg arg = some b := by
  unfold ArgsManager.softSetBoolArg
  obtain ⟨h1, _⟩ := softSetArg_sets_when_unset mgr arg (if b then [0x31] else [0x30]) hunset
  refine ⟨h1, ?_⟩
  unfold ArgsManager.softSetArg at *
  unfold ArgsManager.isArgSet at hunset
  have hnull : (mgr.getSetting arg).isNull = true := by
    cases h : (mgr.getSetting arg).isNull <;> simp_all
  simp only [hnull, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  unfold ArgsManager.getBoolArg ArgsManager.getSetting ArgsManager.forceSetArg
  dsimp only
  have hfind : assocFind (settingName arg) (assocSet (settingName arg) (.vstr (if b then [0x31] else [0x30])) mgr.settings.forcedSettings) =
      some (.vstr (if b then [0x31] else [0x30])) :=
    assocFind_set_same _ _ _
  have hs := getSetting_forced_precedence
    { mgr.settings with forcedSettings := assocSet (settingName arg) (.vstr (if b then [0x31] else [0x30])) mgr.settings.forcedSettings }
    mgr.network (settingName arg) (.vstr (if b then [0x31] else [0x30])) (!mgr.useDefaultSection arg) hfind rfl
  change settingToBool (getSetting { mgr.settings with forcedSettings := assocSet (settingName arg) (.vstr (if b then [0x31] else [0x30])) mgr.settings.forcedSettings }
    mgr.network (settingName arg) (!mgr.useDefaultSection arg) false false) = some b
  rw [hs]
  cases b <;> decide

private theorem mem_insertSortedBytes_iff (x z : Bytes) (xs : List Bytes) :
    z ∈ ArgsManager.insertSortedBytes x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [ArgsManager.insertSortedBytes]
  | cons y rest ih =>
    unfold ArgsManager.insertSortedBytes
    by_cases hxy : (x == y) = true
    · have heq : x = y := beq_iff_eq.mp hxy
      subst heq
      simp
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : bytesLt x y = true
      · simp [hlt]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
        constructor
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | h | h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem useDefaultSection_iff (mgr : ArgsManager) (arg : Bytes) :
    mgr.useDefaultSection arg = true ↔
      mgr.network = chainTypeToBytes .main ∨ arg ∉ mgr.networkOnlyArgs := by
  unfold ArgsManager.useDefaultSection
  simp

theorem selectConfigNetwork_main_uses_default (mgr : ArgsManager) (arg : Bytes) :
    (mgr.selectConfigNetwork (chainTypeToBytes .main)).useDefaultSection arg = true := by
  simp [ArgsManager.selectConfigNetwork, ArgsManager.useDefaultSection]

theorem selectConfigNetwork_nonmain_networkOnly_false (mgr : ArgsManager) (net arg : Bytes)
    (hnm : net ≠ chainTypeToBytes .main) (hno : arg ∈ mgr.networkOnlyArgs) :
    (mgr.selectConfigNetwork net).useDefaultSection arg = false := by
  unfold ArgsManager.selectConfigNetwork ArgsManager.useDefaultSection
  have hne : (net == chainTypeToBytes .main) = false := beq_false_of_ne hnm
  simp [hne, hno]

theorem selectConfigNetwork_nonmain_regular_true (mgr : ArgsManager) (net arg : Bytes)
    (hno : arg ∉ mgr.networkOnlyArgs) :
    (mgr.selectConfigNetwork net).useDefaultSection arg = true := by
  rw [useDefaultSection_iff]
  exact Or.inr hno

theorem addArg_networkOnly_disables_default_on_nonmain (mgr : ArgsManager)
    (name net : Bytes) (flags : UInt32)
    (hnoeq : findFirstByte 0x3d name = none)
    (hflag : (flags &&& Flags.networkOnly) ≠ 0)
    (hnm : net ≠ chainTypeToBytes .main) :
    ((mgr.addArg name flags).selectConfigNetwork net).useDefaultSection name = false := by
  apply selectConfigNetwork_nonmain_networkOnly_false _ net name hnm
  unfold ArgsManager.addArg
  have hb : ((flags &&& Flags.networkOnly) != 0) = true := bne_iff_ne.mpr hflag
  simp only [hnoeq, hb, ↓reduceIte]
  exact (mem_insertSortedBytes_iff name name mgr.networkOnlyArgs).mpr (Or.inl rfl)

theorem argsManager_getSetting_forced_override (mgr : ArgsManager) (arg : Bytes) (v : SettingsValue)
    (hforced : assocFind (settingName arg) mgr.settings.forcedSettings = some v)
    (hnf : v.isFalse = false) :
    mgr.getSetting arg = v :=
  getSetting_forced_precedence mgr.settings mgr.network (settingName arg) v
    (!mgr.useDefaultSection arg) hforced hnf

theorem argsManager_getSetting_cli_override (mgr : ArgsManager) (arg : Bytes)
    (cliVals : List SettingsValue) (v : SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (cliVals ++ [v]))
    (hnf : v.isFalse = false) :
    mgr.getSetting arg = v :=
  getSetting_cli_overrides_rw_and_config mgr.settings mgr.network (settingName arg)
    cliVals v (!mgr.useDefaultSection arg) hnoForced hcli hnf

theorem argsManager_getSetting_cli_negated (mgr : ArgsManager) (arg : Bytes)
    (cliVals : List SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (cliVals ++ [.vbool false])) :
    mgr.getSetting arg = .vbool false :=
  getSetting_cli_negation_dominance mgr.settings mgr.network (settingName arg)
    cliVals (!mgr.useDefaultSection arg) hnoForced hcli

theorem argsManager_getSetting_networkOnly_ignores_default_on_nonmain (mgr : ArgsManager)
    (arg net : Bytes)
    (hnm : net ≠ chainTypeToBytes .main)
    (hno : arg ∈ mgr.networkOnlyArgs)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hnoCli : assocFind (settingName arg) mgr.settings.commandLineOptions = none)
    (hnoRw : assocFind (settingName arg) mgr.settings.rwSettings = none)
    (hnoNet : assocFind net mgr.settings.roConfig = none ∨ net = [])
    (hnotNeg : ∀ dm vs, assocFind [] mgr.settings.roConfig = some dm →
      assocFind (settingName arg) dm = some vs → SettingsSpan.lastNegated vs = false) :
    (mgr.selectConfigNetwork net).getSetting arg = .vnull := by
  unfold ArgsManager.getSetting
  have huse := selectConfigNetwork_nonmain_networkOnly_false mgr net arg hnm hno
  rw [huse]
  simp only [Bool.not_false, ArgsManager.selectConfigNetwork]
  rw [getSetting_eq_foldl]
  have hnet : netSrc mgr.settings net (settingName arg) = none := by
    unfold netSrc
    rcases hnoNet with hnone | rfl
    · by_cases he : net.isEmpty <;> simp [he, hnone]
    · simp
  have hms : mergeSources mgr.settings net (settingName arg) =
      optSpan (defSrc mgr.settings (settingName arg)) .configFileDefaultSection := by
    simp [mergeSources, forcedSrc, cliSrc, rwSrc, optSpan, hnoForced, hnoCli, hnoRw, hnet]
  rw [hms, foldl_optSpan]
  unfold defSrc
  cases hdm : assocFind [] mgr.settings.roConfig with
  | none => rfl
  | some dm =>
    dsimp only
    cases hvs : assocFind (settingName arg) dm with
    | none => rfl
    | some vs =>
      have hln := hnotNeg dm vs hdm hvs
      have hsrc : (Source.configFileDefaultSection == Source.configFileDefaultSection) = true := rfl
      simp [getSettingStep, hln, hsrc]

theorem argsManager_getSetting_uses_default_on_main (mgr : ArgsManager) (arg : Bytes)
    (v : SettingsValue) (rest : List SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hnoCli : assocFind (settingName arg) mgr.settings.commandLineOptions = none)
    (hnoRw : assocFind (settingName arg) mgr.settings.rwSettings = none)
    (hnoNet : assocFind (chainTypeToBytes .main) mgr.settings.roConfig = none)
    (hdef : ∃ dm, assocFind [] mgr.settings.roConfig = some dm ∧
      assocFind (settingName arg) dm = some (v :: rest))
    (hnf : ∀ u ∈ v :: rest, u.isFalse = false) :
    (mgr.selectConfigNetwork (chainTypeToBytes .main)).getSetting arg = v := by
  rcases hdef with ⟨dm, hdm, hvs⟩
  unfold ArgsManager.getSetting
  rw [selectConfigNetwork_main_uses_default mgr arg]
  simp only [Bool.not_true, ArgsManager.selectConfigNetwork]
  rw [getSetting_eq_foldl]
  have hnet : netSrc mgr.settings (chainTypeToBytes .main) (settingName arg) = none := by
    simp [netSrc, hnoNet]
  have hms : mergeSources mgr.settings (chainTypeToBytes .main) (settingName arg) =
      [(v :: rest, .configFileDefaultSection)] := by
    simp [mergeSources, forcedSrc, cliSrc, rwSrc, defSrc, optSpan, hnoForced, hnoCli, hnoRw,
      hnet, hdm, hvs]
  rw [hms]
  have hneg := settingsSpan_negated_no_false (v :: rest) hnf
  have hact : SettingsSpan.active (v :: rest) = v :: rest := by simp [SettingsSpan.active, hneg]
  have hempty : SettingsSpan.empty (v :: rest) = false := by
    rw [settingsSpan_empty_iff_active_empty, hact]; rfl
  have hsrc : (Source.configFileDefaultSection == Source.configFileDefaultSection) = true := rfl
  simp [List.foldl_cons, List.foldl_nil, getSettingStep, hempty, hact, hsrc]

theorem getUnsuitableSectionOnlyArgs_main_empty (mgr : ArgsManager) :
    (mgr.selectConfigNetwork (chainTypeToBytes .main)).getUnsuitableSectionOnlyArgs = [] := by
  simp [ArgsManager.selectConfigNetwork, ArgsManager.getUnsuitableSectionOnlyArgs]

theorem getUnsuitableSectionOnlyArgs_empty_network (mgr : ArgsManager) (h : mgr.network = []) :
    mgr.getUnsuitableSectionOnlyArgs = [] := by
  simp [ArgsManager.getUnsuitableSectionOnlyArgs, h]

theorem mem_getUnsuitableSectionOnlyArgs_iff (mgr : ArgsManager) (arg : Bytes)
    (hne : mgr.network ≠ []) (hnm : mgr.network ≠ chainTypeToBytes .main) :
    arg ∈ mgr.getUnsuitableSectionOnlyArgs ↔
      arg ∈ mgr.networkOnlyArgs ∧
      onlyHasDefaultSectionSetting mgr.settings mgr.network (settingName arg) = true := by
  unfold ArgsManager.getUnsuitableSectionOnlyArgs
  have h1 : mgr.network.isEmpty = false := by
    cases h : mgr.network with
    | nil => exact absurd h hne
    | cons _ _ => rfl
  have h2 : (mgr.network == chainTypeToBytes .main) = false := beq_false_of_ne hnm
  simp [h1, h2, List.mem_filter]

theorem getUnsuitableSectionOnlyArgs_detects_default_only_nonmain (mgr : ArgsManager)
    (c : ChainType) (arg : Bytes) (dm : List (Bytes × List SettingsValue)) (vs : List SettingsValue)
    (hc : c ≠ .main)
    (hno : arg ∈ mgr.networkOnlyArgs)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hnoCli : assocFind (settingName arg) mgr.settings.commandLineOptions = none)
    (hnoRw : assocFind (settingName arg) mgr.settings.rwSettings = none)
    (hnoNet : assocFind (chainTypeToBytes c) mgr.settings.roConfig = none)
    (hdm : assocFind [] mgr.settings.roConfig = some dm)
    (hvs : assocFind (settingName arg) dm = some vs)
    (hnonempty : SettingsSpan.empty vs = false) :
    arg ∈ (mgr.selectConfigNetwork (chainTypeToBytes c)).getUnsuitableSectionOnlyArgs := by
  have hne : chainTypeToBytes c ≠ [] := by cases c <;> decide
  have hnm : chainTypeToBytes c ≠ chainTypeToBytes .main := by
    cases c with
    | main => exact absurd rfl hc
    | testnet | signet | regtest | testnet4 => decide
  rw [mem_getUnsuitableSectionOnlyArgs_iff _ arg hne hnm]
  refine ⟨hno, ?_⟩
  simp only [ArgsManager.selectConfigNetwork]
  rw [onlyHasDefaultSectionSetting_characterization mgr.settings (chainTypeToBytes c) (settingName arg)
    hnoForced hnoCli hnoRw (Or.inr hnoNet), hdm]
  dsimp only
  rw [hvs]
  dsimp only
  rw [hnonempty]
  rfl

theorem getUnsuitableSectionOnlyArgs_cleared_by_cli (mgr : ArgsManager) (arg : Bytes)
    (vs : List SettingsValue)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some vs)
    (hne : SettingsSpan.empty vs = false) :
    arg ∉ mgr.getUnsuitableSectionOnlyArgs := by
  unfold ArgsManager.getUnsuitableSectionOnlyArgs
  split
  · simp
  · simp only [List.mem_filter, not_and]
    intro _
    rw [onlyHasDefaultSectionSetting_false_when_cli_nonempty mgr.settings mgr.network (settingName arg) vs hcli hne]
    decide

theorem getUnsuitableSectionOnlyArgs_cleared_by_network_section (mgr : ArgsManager) (arg : Bytes)
    (sm : List (Bytes × List SettingsValue)) (vs : List SettingsValue)
    (hsm : assocFind mgr.network mgr.settings.roConfig = some sm)
    (hvs : assocFind (settingName arg) sm = some vs)
    (hne : SettingsSpan.empty vs = false) :
    arg ∉ mgr.getUnsuitableSectionOnlyArgs := by
  unfold ArgsManager.getUnsuitableSectionOnlyArgs
  split
  · simp
  · rename_i hcond
    have hne_net : mgr.network.isEmpty = false := by
      cases h : mgr.network.isEmpty
      · rfl
      · exfalso; apply hcond; simp [h]
    simp only [List.mem_filter, not_and]
    intro _
    have hfalse : onlyHasDefaultSectionSetting mgr.settings mgr.network (settingName arg) = false := by
      rw [onlyHasDefaultSectionSetting_eq_foldl]
      unfold mergeSources
      have hnet : netSrc mgr.settings mgr.network (settingName arg) = some vs := by
        simp [netSrc, hne_net, hsm, hvs]
      rw [hnet]
      simp only [List.foldl_append, foldl_optSpan]
      let st3 :=
        (optSpan (rwSrc mgr.settings (settingName arg)) .rwSettings).foldl (fun acc p => onlyDefStep acc p.1 p.2)
          ((optSpan (cliSrc mgr.settings (settingName arg)) .commandLine).foldl (fun acc p => onlyDefStep acc p.1 p.2)
            ((optSpan (forcedSrc mgr.settings (settingName arg)) .forced).foldl (fun acc p => onlyDefStep acc p.1 p.2)
              (false, false)))
      have hst4 : (onlyDefStep st3 vs .configFileNetworkSection).2 = true := by
        have hsrc : (Source.configFileNetworkSection == Source.configFileDefaultSection) = false := rfl
        unfold onlyDefStep; simp [hne, hsrc]
      have hpres : ∀ (st : Bool × Bool) (p : List SettingsValue × Source),
          st.2 = true → (onlyDefStep st p.1 p.2).2 = true := by
        intro st p hst
        unfold onlyDefStep
        by_cases he : SettingsSpan.empty p.1 = true
        · simp [he, hst]
        · by_cases hd : (p.2 == .configFileDefaultSection) = true <;> simp [he, hd, hst]
      have hst5 : (match defSrc mgr.settings (settingName arg) with
          | some vs0 => onlyDefStep (onlyDefStep st3 vs .configFileNetworkSection) vs0 .configFileDefaultSection
          | none => onlyDefStep st3 vs .configFileNetworkSection).2 = true := by
        cases defSrc mgr.settings (settingName arg) with
        | none => exact hst4
        | some vs0 => exact hpres _ (vs0, .configFileDefaultSection) hst4
      have hst5' : (match defSrc mgr.settings (settingName arg) with
          | some vs0 => onlyDefStep (onlyDefStep
              (match rwSrc mgr.settings (settingName arg) with
               | some vs1 => onlyDefStep
                   (match cliSrc mgr.settings (settingName arg) with
                    | some vs2 => onlyDefStep
                        (match forcedSrc mgr.settings (settingName arg) with
                         | some vs3 => onlyDefStep (false, false) vs3 .forced
                         | none => (false, false)) vs2 .commandLine
                    | none =>
                        match forcedSrc mgr.settings (settingName arg) with
                        | some vs3 => onlyDefStep (false, false) vs3 .forced
                        | none => (false, false)) vs1 .rwSettings
               | none =>
                   match cliSrc mgr.settings (settingName arg) with
                   | some vs2 => onlyDefStep
                       (match forcedSrc mgr.settings (settingName arg) with
                        | some vs3 => onlyDefStep (false, false) vs3 .forced
                        | none => (false, false)) vs2 .commandLine
                   | none =>
                       match forcedSrc mgr.settings (settingName arg) with
                       | some vs3 => onlyDefStep (false, false) vs3 .forced
                       | none => (false, false)) vs .configFileNetworkSection) vs0 .configFileDefaultSection
          | none => onlyDefStep
              (match rwSrc mgr.settings (settingName arg) with
               | some vs1 => onlyDefStep
                   (match cliSrc mgr.settings (settingName arg) with
                    | some vs2 => onlyDefStep
                        (match forcedSrc mgr.settings (settingName arg) with
                         | some vs3 => onlyDefStep (false, false) vs3 .forced
                         | none => (false, false)) vs2 .commandLine
                    | none =>
                        match forcedSrc mgr.settings (settingName arg) with
                        | some vs3 => onlyDefStep (false, false) vs3 .forced
                        | none => (false, false)) vs1 .rwSettings
               | none =>
                   match cliSrc mgr.settings (settingName arg) with
                   | some vs2 => onlyDefStep
                       (match forcedSrc mgr.settings (settingName arg) with
                        | some vs3 => onlyDefStep (false, false) vs3 .forced
                        | none => (false, false)) vs2 .commandLine
                   | none =>
                       match forcedSrc mgr.settings (settingName arg) with
                       | some vs3 => onlyDefStep (false, false) vs3 .forced
                       | none => (false, false)) vs .configFileNetworkSection).2 = true := by
        simpa [st3, foldl_optSpan] using hst5
      simp [hst5']
    rw [hfalse]
    decide

theorem getPersistentSetting_ignores_cli (mgr : ArgsManager) (name : Bytes) :
    mgr.getPersistentSetting name =
      { mgr with settings := { mgr.settings with forcedSettings := [], commandLineOptions := [] } }.getPersistentSetting name := by
  unfold ArgsManager.getPersistentSetting
  exact getSetting_ignoreNonpersistent_ignores_forced_and_cli mgr.settings mgr.network name
    (!mgr.useDefaultSection (0x2d :: name)) false

theorem argsManager_getSettingsList_eq_model (mgr : ArgsManager) (arg : Bytes) :
    mgr.getSettingsList arg =
      SettingsModel.getSettingsList mgr.settings mgr.network (settingName arg) (!mgr.useDefaultSection arg) :=
  rfl

theorem argsManager_getSettingsList_cli_negation_empty (mgr : ArgsManager) (arg : Bytes)
    (cliVals : List SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (cliVals ++ [.vbool false])) :
    mgr.getSettingsList arg = [] :=
  getSettingsList_cli_negation_clears_lower mgr.settings mgr.network (settingName arg)
    cliVals (!mgr.useDefaultSection arg) hnoForced hcli

private theorem flatMap_nonarr (vs : List SettingsValue)
    (hnonarr : ∀ v ∈ vs, ∀ elems, v ≠ .varr elems) :
    (vs.flatMap fun v => match v with | .varr elems => elems | other => [other]) = vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.flatMap_cons]
    have hv := hnonarr v (List.mem_cons_self ..)
    have htail := ih (fun u hu => hnonarr u (List.mem_cons_of_mem _ hu))
    cases v with
    | varr elems => exact absurd rfl (hv elems)
    | _ => simp [htail]

theorem argsManager_getSettingsList_cli_multi (mgr : ArgsManager) (arg : Bytes)
    (vs : List SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some vs)
    (hnoRw : assocFind (settingName arg) mgr.settings.rwSettings = none)
    (hnoNet : assocFind mgr.network mgr.settings.roConfig = none ∨ mgr.network = [])
    (hnoDef : assocFind [] mgr.settings.roConfig = none)
    (hnf : ∀ v ∈ vs, v.isFalse = false)
    (hnonarr : ∀ v ∈ vs, ∀ elems, v ≠ .varr elems) :
    mgr.getSettingsList arg = vs := by
  unfold ArgsManager.getSettingsList
  rw [getSettingsList_eq_foldl]
  have hnet : netSrc mgr.settings mgr.network (settingName arg) = none := by
    unfold netSrc
    rcases hnoNet with hnone | hempty
    · by_cases he : mgr.network.isEmpty <;> simp [he, hnone]
    · simp [hempty]
  have hms : mergeSources mgr.settings mgr.network (settingName arg) = [(vs, .commandLine)] := by
    simp [mergeSources, forcedSrc, cliSrc, rwSrc, defSrc, optSpan, hnoForced, hcli, hnoRw, hnet, hnoDef]
  rw [hms]
  simp only [List.foldl_cons, List.foldl_nil]
  unfold getSettingsListStep getSettingsListStep.ignoreDefaultSectionConfig
  have hneg := settingsSpan_negated_no_false vs hnf
  have hact : SettingsSpan.active vs = vs := by simp [SettingsSpan.active, hneg]
  have hsrc : (Source.commandLine == Source.configFileDefaultSection) = false := rfl
  simp [hact, flatMap_nonarr vs hnonarr, hsrc]

theorem argsManager_getSettingsList_networkOnly_ignores_default (mgr : ArgsManager)
    (arg net : Bytes)
    (hnm : net ≠ chainTypeToBytes .main)
    (hno : arg ∈ mgr.networkOnlyArgs)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hnoCli : assocFind (settingName arg) mgr.settings.commandLineOptions = none)
    (hnoRw : assocFind (settingName arg) mgr.settings.rwSettings = none)
    (hnoNet : assocFind net mgr.settings.roConfig = none ∨ net = []) :
    (mgr.selectConfigNetwork net).getSettingsList arg = [] := by
  unfold ArgsManager.getSettingsList
  rw [selectConfigNetwork_nonmain_networkOnly_false mgr net arg hnm hno]
  simp only [Bool.not_false, ArgsManager.selectConfigNetwork]
  rw [getSettingsList_eq_foldl]
  have hnet : netSrc mgr.settings net (settingName arg) = none := by
    unfold netSrc
    rcases hnoNet with hnone | rfl
    · by_cases he : net.isEmpty <;> simp [he, hnone]
    · simp
  have hms : mergeSources mgr.settings net (settingName arg) =
      optSpan (defSrc mgr.settings (settingName arg)) .configFileDefaultSection := by
    simp [mergeSources, forcedSrc, cliSrc, rwSrc, optSpan, hnoForced, hnoCli, hnoRw, hnet]
  rw [hms, foldl_optSpan]
  have hsrc : (Source.configFileDefaultSection == Source.configFileDefaultSection) = true := rfl
  cases defSrc mgr.settings (settingName arg) <;>
    simp [getSettingsListStep, getSettingsListStep.ignoreDefaultSectionConfig, hsrc]

theorem getArgs_empty_when_list_empty (mgr : ArgsManager) (arg : Bytes)
    (h : mgr.getSettingsList arg = []) :
    mgr.getArgs arg = [] := by
  simp [ArgsManager.getArgs, h]

theorem argsManager_getArgs_eq_map_settingToString (mgr : ArgsManager) (arg : Bytes) :
    mgr.getArgs arg = (mgr.getSettingsList arg).map (fun v => (settingToString v).getD []) := by
  unfold ArgsManager.getArgs
  congr 1
  funext v
  cases v with
  | vnull => rfl
  | vbool b => cases b <;> rfl
  | vstr s => rfl
  | vnum s => rfl
  | varr _ => rfl
  | vobj _ => rfl

theorem argsManager_getArgs_length (mgr : ArgsManager) (arg : Bytes) :
    (mgr.getArgs arg).length = (mgr.getSettingsList arg).length := by
  simp [ArgsManager.getArgs]

theorem argsManager_getArgs_cli_strings (mgr : ArgsManager) (arg : Bytes) (ss : List Bytes)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (ss.map .vstr))
    (hnoRw : assocFind (settingName arg) mgr.settings.rwSettings = none)
    (hnoNet : assocFind mgr.network mgr.settings.roConfig = none ∨ mgr.network = [])
    (hnoDef : assocFind [] mgr.settings.roConfig = none) :
    mgr.getArgs arg = ss := by
  have hlist : mgr.getSettingsList arg = ss.map .vstr := by
    apply argsManager_getSettingsList_cli_multi mgr arg (ss.map .vstr) hnoForced hcli hnoRw hnoNet hnoDef
    · intro v hv
      simp only [List.mem_map] at hv
      rcases hv with ⟨s, _, rfl⟩
      rfl
    · intro v hv elems
      simp only [List.mem_map] at hv
      rcases hv with ⟨s, _, rfl⟩
      intro h; cases h
  rw [argsManager_getArgs_eq_map_settingToString, hlist, List.map_map]
  simp [Function.comp_def, settingToString]

theorem argsManager_getArgs_cli_negated (mgr : ArgsManager) (arg : Bytes)
    (cliVals : List SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (cliVals ++ [.vbool false])) :
    mgr.getArgs arg = [] :=
  getArgs_empty_when_list_empty mgr arg
    (argsManager_getSettingsList_cli_negation_empty mgr arg cliVals hnoForced hcli)

private theorem assocFind_modify_of_none {α : Type} (k : Bytes) (d : α) (f : α → α)
    (m : List (Bytes × α)) (hnone : assocFind k m = none) :
    assocFind k (assocModify k d f m) = some (f d) := by
  induction m with
  | nil => simp [assocModify, assocFind]
  | cons kv rest ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocFind] at hnone
    by_cases h1 : (k' == k) = true
    · simp [h1] at hnone
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnone
      have h1' : (k == k') = false := beq_false_of_ne (fun h => h1 (beq_iff_eq.mpr h.symm))
      simp only [assocModify, h1', Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : bytesLt k k' = true
      · simp [h2, assocFind]
      · simp [h2, assocFind, h1, ih hnone]

theorem parseParameters_clears_prior_cli (mgr : ArgsManager) (args : List Bytes) :
    mgr.parseParameters args =
      ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).parseParameters args := rfl

private theorem parseParamsLoop_preserves_other_fields (mgr : ArgsManager) (args : List Bytes) :
    let r := (ArgsManager.parseParamsLoop mgr args).2
    r.settings.forcedSettings = mgr.settings.forcedSettings ∧
    r.settings.rwSettings = mgr.settings.rwSettings ∧
    r.settings.roConfig = mgr.settings.roConfig ∧
    r.network = mgr.network ∧
    r.networkOnlyArgs = mgr.networkOnlyArgs ∧
    r.availableArgs = mgr.availableArgs ∧
    r.defaultFlags = mgr.defaultFlags ∧
    r.configSections = mgr.configSections := by
  induction args generalizing mgr with
  | nil =>
    simp [ArgsManager.parseParamsLoop]
  | cons arg rest ih =>
    unfold ArgsManager.parseParamsLoop
    dsimp only
    split
    · simp
    · split
      · split
        · simp
        · split <;> (split <;> first | simp | (split <;> first | simp | exact ih _))
      · split
        · split
          · split <;> simp
          · simp
        · simp

theorem parseParameters_preserves_other_fields (mgr : ArgsManager) (args : List Bytes) :
    let r := (mgr.parseParameters args).2
    r.settings.forcedSettings = mgr.settings.forcedSettings ∧
    r.settings.rwSettings = mgr.settings.rwSettings ∧
    r.settings.roConfig = mgr.settings.roConfig ∧
    r.network = mgr.network ∧
    r.networkOnlyArgs = mgr.networkOnlyArgs ∧
    r.availableArgs = mgr.availableArgs ∧
    r.defaultFlags = mgr.defaultFlags ∧
    r.configSections = mgr.configSections := by
  unfold ArgsManager.parseParameters
  dsimp only
  have h := parseParamsLoop_preserves_other_fields
    { mgr with settings := { mgr.settings with commandLineOptions := [] } } args
  dsimp only at h ⊢
  cases hloop : ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } } args with
  | mk ok mgr1 =>
    rw [hloop] at h
    dsimp only at h
    cases ok with
    | false => exact h
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases assocFind ArgsManager.includeconfBytes mgr1.settings.commandLineOptions with
      | none => exact h
      | some includes =>
        by_cases hne : (!SettingsSpan.empty includes) = true <;> simp only [hne, Bool.false_eq_true, ↓reduceIte] <;> exact h

theorem parseParameters_single_dash_stops (mgr : ArgsManager) (rest : List Bytes) :
    mgr.parseParameters ([0x2d] :: rest) =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [] } }) := by
  simp [ArgsManager.parseParameters, ArgsManager.parseParamsLoop, assocFind]

theorem parseParameters_inserts_cli_arg_and_overrides_config (mgr : ArgsManager)
    (k v : Bytes) (flags : UInt32)
    (hnoeq : (0x3d : UInt8) ∉ k)
    (hnodot : (0x2e : UInt8) ∉ k)
    (hnodash : ∀ tail, k ≠ 0x2d :: tail)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hne_inc : k ≠ ArgsManager.includeconfBytes)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags) :
    let res := mgr.parseParameters [(0x2d :: k) ++ (0x3d :: v)]
    res.1 = true ∧
    assocFind k res.2.settings.commandLineOptions = some [.vstr v] ∧
    (assocFind k mgr.settings.forcedSettings = none → res.2.getArg (0x2d :: k) = some v) := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: k) := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, hnoeq⟩
  have hfind_eq : findFirstByte 0x3d ((0x2d :: k) ++ 0x3d :: v) = some (0x2d :: k).length :=
    findFirstByte_append_of_not_mem 0x3d (0x2d :: k) v hnoeq'
  have htake : ((0x2d :: k) ++ 0x3d :: v).take (0x2d :: k).length = 0x2d :: k := List.take_left
  have hdrop : ((0x2d :: k) ++ 0x3d :: v).drop ((0x2d :: k).length + 1) = v := by
    rw [show (0x2d :: k) ++ 0x3d :: v = ((0x2d :: k) ++ [0x3d]) ++ v by simp]
    have hlen : ((0x2d :: k) ++ [0x3d]).length = (0x2d :: k).length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hne_single : (((0x2d :: k) ++ 0x3d :: v) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h
    have hlen := congrArg List.length h
    simp at hlen
  have hki : interpretKey k = { name := k, sectionName := [], negated := false } :=
    interpretKey_plain k hnodot hnono
  have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) = some flags :=
    hflags
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        [(0x2d :: k) ++ (0x3d :: v)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v])] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
    rw [hki, hfl0]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      interpretValue, assocPush, assocModify, List.nil_append]
    rfl
  have hinc_none : assocFind ArgsManager.includeconfBytes [(k, [SettingsValue.vstr v])] = none := by
    have hne : (k == ArgsManager.includeconfBytes) = false := beq_false_of_ne hne_inc
    simp [assocFind, hne]
  have hres : mgr.parseParameters [(0x2d :: k) ++ (0x3d :: v)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v])] } }) := by
    unfold ArgsManager.parseParameters
    dsimp only
    rw [hloop]
    simp [hinc_none]
  dsimp only
  rw [hres]
  refine ⟨rfl, by simp [assocFind], ?_⟩
  intro hnoForced
  unfold ArgsManager.getArg
  have hset : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v])] } }).getSetting (0x2d :: k) = .vstr v :=
    argsManager_getSetting_cli_override _ (0x2d :: k) [] (.vstr v) hnoForced (by simp [settingName, assocFind]) rfl
  rw [hset]
  rfl

theorem parseParameters_double_dash_arg (mgr : ArgsManager) (k v : Bytes) (flags : UInt32)
    (hnoeq : (0x3d : UInt8) ∉ k)
    (hnodot : (0x2e : UInt8) ∉ k)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hne_inc : k ≠ ArgsManager.includeconfBytes)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags) :
    let res := mgr.parseParameters [(0x2d :: 0x2d :: k) ++ (0x3d :: v)]
    res.1 = true ∧
    assocFind k res.2.settings.commandLineOptions = some [.vstr v] ∧
    (assocFind k mgr.settings.forcedSettings = none → res.2.getArg (0x2d :: k) = some v) := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: 0x2d :: k) := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, hnoeq⟩
  have hfind_eq : findFirstByte 0x3d ((0x2d :: 0x2d :: k) ++ 0x3d :: v) = some (0x2d :: 0x2d :: k).length :=
    findFirstByte_append_of_not_mem 0x3d (0x2d :: 0x2d :: k) v hnoeq'
  have htake : ((0x2d :: 0x2d :: k) ++ 0x3d :: v).take (0x2d :: 0x2d :: k).length = 0x2d :: 0x2d :: k := List.take_left
  have hdrop : ((0x2d :: 0x2d :: k) ++ 0x3d :: v).drop ((0x2d :: 0x2d :: k).length + 1) = v := by
    rw [show (0x2d :: 0x2d :: k) ++ 0x3d :: v = ((0x2d :: 0x2d :: k) ++ [0x3d]) ++ v by simp]
    have hlen : ((0x2d :: 0x2d :: k) ++ [0x3d]).length = (0x2d :: 0x2d :: k).length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hne_single : (((0x2d :: 0x2d :: k) ++ 0x3d :: v) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h
    have hlen := congrArg List.length h
    simp at hlen
  have hki : interpretKey k = { name := k, sectionName := [], negated := false } :=
    interpretKey_plain k hnodot hnono
  have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) = some flags :=
    hflags
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        [(0x2d :: 0x2d :: k) ++ (0x3d :: v)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v])] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
    rw [hki, hfl0]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      interpretValue, assocPush, assocModify, List.nil_append]
    rfl
  have hinc_none : assocFind ArgsManager.includeconfBytes [(k, [SettingsValue.vstr v])] = none := by
    have hne : (k == ArgsManager.includeconfBytes) = false := beq_false_of_ne hne_inc
    simp [assocFind, hne]
  have hres : mgr.parseParameters [(0x2d :: 0x2d :: k) ++ (0x3d :: v)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v])] } }) := by
    unfold ArgsManager.parseParameters
    dsimp only
    rw [hloop]
    simp [hinc_none]
  dsimp only
  rw [hres]
  refine ⟨rfl, by simp [assocFind], ?_⟩
  intro hnoForced
  unfold ArgsManager.getArg
  have hset : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v])] } }).getSetting (0x2d :: k) = .vstr v :=
    argsManager_getSetting_cli_override _ (0x2d :: k) [] (.vstr v) hnoForced (by simp [settingName, assocFind]) rfl
  rw [hset]
  rfl

theorem parseParameters_negated_with_value (mgr : ArgsManager) (k v : Bytes) (flags : UInt32)
    (hnoeq : (0x3d : UInt8) ∉ k)
    (hnodot : (0x2e : UInt8) ∉ k)
    (hne_inc : k ≠ ArgsManager.includeconfBytes)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags)
    (hallow : (flags &&& Flags.disallowNegation) = 0) :
    let res := mgr.parseParameters [(0x2d :: 0x6e :: 0x6f :: k) ++ (0x3d :: v)]
    res.1 = true ∧
    assocFind k res.2.settings.commandLineOptions = some [.vbool (!interpretBool v)] ∧
    (assocFind k mgr.settings.forcedSettings = none →
      res.2.getBoolArg (0x2d :: k) = some (!interpretBool v)) := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: 0x6e :: 0x6f :: k) := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, by decide, hnoeq⟩
  have hfind_eq : findFirstByte 0x3d ((0x2d :: 0x6e :: 0x6f :: k) ++ 0x3d :: v) =
      some (0x2d :: 0x6e :: 0x6f :: k).length :=
    findFirstByte_append_of_not_mem 0x3d (0x2d :: 0x6e :: 0x6f :: k) v hnoeq'
  have htake : ((0x2d :: 0x6e :: 0x6f :: k) ++ 0x3d :: v).take (0x2d :: 0x6e :: 0x6f :: k).length =
      0x2d :: 0x6e :: 0x6f :: k := List.take_left
  have hdrop : ((0x2d :: 0x6e :: 0x6f :: k) ++ 0x3d :: v).drop ((0x2d :: 0x6e :: 0x6f :: k).length + 1) = v := by
    rw [show (0x2d :: 0x6e :: 0x6f :: k) ++ 0x3d :: v = ((0x2d :: 0x6e :: 0x6f :: k) ++ [0x3d]) ++ v by simp]
    have hlen : ((0x2d :: 0x6e :: 0x6f :: k) ++ [0x3d]).length = (0x2d :: 0x6e :: 0x6f :: k).length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hne_single : (((0x2d :: 0x6e :: 0x6f :: k) ++ 0x3d :: v) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h; have hlen := congrArg List.length h; simp at hlen
  have hnodash_no : ∀ tail, (0x6e : UInt8) :: 0x6f :: k ≠ 0x2d :: tail := fun _ h => by cases h
  have hki : interpretKey (0x6e :: 0x6f :: k) = { name := k, sectionName := [], negated := true } :=
    interpretKey_negated k hnodot
  have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) = some flags :=
    hflags
  have hival : interpretValue { name := k, sectionName := [], negated := true } (some v) flags =
      some (.vbool (!interpretBool v)) :=
    interpretValue_negated_some _ v flags rfl hallow
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        [(0x2d :: 0x6e :: 0x6f :: k) ++ (0x3d :: v)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool (!interpretBool v)])] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
    rw [hki, hfl0]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hival, assocPush, assocModify, List.nil_append]
    rfl
  have hinc_none : assocFind ArgsManager.includeconfBytes [(k, [SettingsValue.vbool (!interpretBool v)])] = none := by
    have hne : (k == ArgsManager.includeconfBytes) = false := beq_false_of_ne hne_inc
    simp [assocFind, hne]
  have hres : mgr.parseParameters [(0x2d :: 0x6e :: 0x6f :: k) ++ (0x3d :: v)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool (!interpretBool v)])] } }) := by
    unfold ArgsManager.parseParameters
    dsimp only
    rw [hloop]
    simp [hinc_none]
  dsimp only
  rw [hres]
  refine ⟨rfl, by simp [assocFind], ?_⟩
  intro hnoForced
  unfold ArgsManager.getBoolArg
  cases hb : interpretBool v with
  | false =>
    simp only [Bool.not_false]
    have hset : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool true])] } }).getSetting (0x2d :: k) = .vbool true :=
      argsManager_getSetting_cli_override _ (0x2d :: k) [] (.vbool true) hnoForced (by simp [settingName, assocFind]) rfl
    rw [hset]
    rfl
  | true =>
    simp only [Bool.not_true]
    have hset : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool false])] } }).getSetting (0x2d :: k) = .vbool false :=
      argsManager_getSetting_cli_negated _ (0x2d :: k) [] hnoForced (by simp [settingName, assocFind])
    rw [hset]
    rfl

theorem parseParameters_multi_arg_same_key (mgr : ArgsManager) (k v1 v2 : Bytes) (flags : UInt32)
    (hnoeq : (0x3d : UInt8) ∉ k)
    (hnodot : (0x2e : UInt8) ∉ k)
    (hnodash : ∀ tail, k ≠ 0x2d :: tail)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hne_inc : k ≠ ArgsManager.includeconfBytes)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags) :
    let res := mgr.parseParameters [(0x2d :: k) ++ (0x3d :: v1), (0x2d :: k) ++ (0x3d :: v2)]
    res.1 = true ∧
    assocFind k res.2.settings.commandLineOptions = some [.vstr v1, .vstr v2] ∧
    (assocFind k mgr.settings.forcedSettings = none →
      res.2.getArg (0x2d :: k) = some v2 ∧
      (assocFind k mgr.settings.rwSettings = none →
       (assocFind mgr.network mgr.settings.roConfig = none ∨ mgr.network = []) →
       assocFind [] mgr.settings.roConfig = none →
       res.2.getArgs (0x2d :: k) = [v1, v2])) := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: k) := by
    simp only [List.mem_cons, not_or]; exact ⟨by decide, hnoeq⟩
  have hfind1 : findFirstByte 0x3d ((0x2d :: k) ++ 0x3d :: v1) = some (0x2d :: k).length :=
    findFirstByte_append_of_not_mem 0x3d (0x2d :: k) v1 hnoeq'
  have hfind2 : findFirstByte 0x3d ((0x2d :: k) ++ 0x3d :: v2) = some (0x2d :: k).length :=
    findFirstByte_append_of_not_mem 0x3d (0x2d :: k) v2 hnoeq'
  have htake1 : ((0x2d :: k) ++ 0x3d :: v1).take (0x2d :: k).length = 0x2d :: k := List.take_left
  have htake2 : ((0x2d :: k) ++ 0x3d :: v2).take (0x2d :: k).length = 0x2d :: k := List.take_left
  have hdrop1 : ((0x2d :: k) ++ 0x3d :: v1).drop ((0x2d :: k).length + 1) = v1 := by
    rw [show (0x2d :: k) ++ 0x3d :: v1 = ((0x2d :: k) ++ [0x3d]) ++ v1 by simp]
    have hlen : ((0x2d :: k) ++ [0x3d]).length = (0x2d :: k).length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hdrop2 : ((0x2d :: k) ++ 0x3d :: v2).drop ((0x2d :: k).length + 1) = v2 := by
    rw [show (0x2d :: k) ++ 0x3d :: v2 = ((0x2d :: k) ++ [0x3d]) ++ v2 by simp]
    have hlen : ((0x2d :: k) ++ [0x3d]).length = (0x2d :: k).length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hne1 : (((0x2d :: k) ++ 0x3d :: v1) == [0x2d]) = false := by
    apply beq_false_of_ne; intro h; have hlen := congrArg List.length h; simp at hlen
  have hne2 : (((0x2d :: k) ++ 0x3d :: v2) == [0x2d]) = false := by
    apply beq_false_of_ne; intro h; have hlen := congrArg List.length h; simp at hlen
  have hki := interpretKey_plain k hnodot hnono
  have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) = some flags :=
    hflags
  have hfl1 : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v1])] } }).getArgFlags (0x2d :: k) = some flags :=
    hflags
  have hstep2 :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v1])] } }
        [(0x2d :: k) ++ (0x3d :: v2)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v1, SettingsValue.vstr v2])] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne2, hfind2]
    simp only [Bool.false_eq_true, ↓reduceIte, htake2, hdrop2]
    rw [hki, hfl1]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      interpretValue, assocPush, assocModify, beq_self_eq_true, List.cons_append, List.nil_append]
    rfl
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        [(0x2d :: k) ++ (0x3d :: v1), (0x2d :: k) ++ (0x3d :: v2)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v1, SettingsValue.vstr v2])] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne1, hfind1]
    simp only [Bool.false_eq_true, ↓reduceIte, htake1, hdrop1]
    rw [hki, hfl0]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      interpretValue, assocPush, assocModify, List.nil_append]
    exact hstep2
  have hinc_none : assocFind ArgsManager.includeconfBytes [(k, [SettingsValue.vstr v1, SettingsValue.vstr v2])] = none := by
    have hne : (k == ArgsManager.includeconfBytes) = false := beq_false_of_ne hne_inc
    simp [assocFind, hne]
  have hres : mgr.parseParameters [(0x2d :: k) ++ (0x3d :: v1), (0x2d :: k) ++ (0x3d :: v2)] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v1, SettingsValue.vstr v2])] } }) := by
    unfold ArgsManager.parseParameters
    dsimp only
    rw [hloop]
    simp [hinc_none]
  dsimp only
  rw [hres]
  refine ⟨rfl, by simp [assocFind], ?_⟩
  intro hnoForced
  refine ⟨?_, ?_⟩
  · unfold ArgsManager.getArg
    have hset : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vstr v1, SettingsValue.vstr v2])] } }).getSetting (0x2d :: k) = .vstr v2 :=
      argsManager_getSetting_cli_override _ (0x2d :: k) [.vstr v1] (.vstr v2) hnoForced (by simp [settingName, assocFind]) rfl
    rw [hset]
    rfl
  · intro hnoRw hnoNet hnoDef
    exact argsManager_getArgs_cli_strings
      { mgr with settings := { mgr.settings with commandLineOptions := [(k, [.vstr v1, .vstr v2])] } }
      (0x2d :: k) [v1, v2] hnoForced (by simp [settingName, assocFind]) hnoRw hnoNet hnoDef

theorem parseParameters_negated_arg (mgr : ArgsManager) (k : Bytes) (flags : UInt32)
    (hnoeq : (0x3d : UInt8) ∉ k)
    (hnodot : (0x2e : UInt8) ∉ k)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags)
    (hallow : (flags &&& Flags.disallowNegation) = 0) :
    let res := mgr.parseParameters [0x2d :: 0x6e :: 0x6f :: k]
    res.1 = true ∧
    assocFind k res.2.settings.commandLineOptions = some [.vbool false] ∧
    (assocFind k mgr.settings.forcedSettings = none → res.2.isArgNegated (0x2d :: k) = true) := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: 0x6e :: 0x6f :: k) := by
    simp only [List.mem_cons, not_or]
    exact ⟨by decide, by decide, by decide, hnoeq⟩
  have hfind_eq : findFirstByte 0x3d (0x2d :: 0x6e :: 0x6f :: k) = none :=
    (findFirstByte_none_iff 0x3d _).mpr hnoeq'
  have hne_single : ((0x2d :: 0x6e :: 0x6f :: k) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h; cases h
  have hnodash_no : ∀ tail, (0x6e : UInt8) :: 0x6f :: k ≠ 0x2d :: tail := fun _ h => by cases h
  have hki : interpretKey (0x6e :: 0x6f :: k) = { name := k, sectionName := [], negated := true } :=
    interpretKey_negated k hnodot
  have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) = some flags :=
    hflags
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        [0x2d :: 0x6e :: 0x6f :: k] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool false])] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hki, hfl0]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      interpretValue, hallow, bne_self_eq_false, assocPush, assocModify, List.nil_append]
    rfl
  have hres : mgr.parseParameters [0x2d :: 0x6e :: 0x6f :: k] =
      (true, { mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool false])] } }) := by
    unfold ArgsManager.parseParameters
    dsimp only
    rw [hloop]
    by_cases hinc : k = ArgsManager.includeconfBytes
    · subst hinc
      simp [assocFind, SettingsSpan.empty, SettingsSpan.lastNegated]
    · have hne : (k == ArgsManager.includeconfBytes) = false := beq_false_of_ne hinc
      simp [assocFind, hne]
  dsimp only
  rw [hres]
  refine ⟨rfl, by simp [assocFind], ?_⟩
  intro hnoForced
  unfold ArgsManager.isArgNegated
  have hset : ({ mgr with settings := { mgr.settings with commandLineOptions := [(k, [SettingsValue.vbool false])] } }).getSetting (0x2d :: k) = .vbool false :=
    argsManager_getSetting_cli_negated _ (0x2d :: k) [] hnoForced (by simp [settingName, assocFind])
  rw [hset]
  rfl

theorem parseParameters_rejects_unknown_arg (mgr : ArgsManager) (k : Bytes) (rest : List Bytes)
    (hnoeq : (0x3d : UInt8) ∉ k)
    (hnodot : (0x2e : UInt8) ∉ k)
    (hne_nil : k ≠ [])
    (hnodash : ∀ tail, k ≠ 0x2d :: tail)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hunk : mgr.getArgFlags (0x2d :: k) = none) :
    (mgr.parseParameters ((0x2d :: k) :: rest)).1 = false := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: k) := by
    simp only [List.mem_cons, not_or]; exact ⟨by decide, hnoeq⟩
  have hfind_eq : findFirstByte 0x3d (0x2d :: k) = none :=
    (findFirstByte_none_iff 0x3d _).mpr hnoeq'
  have hne_single : ((0x2d :: k) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h; injection h with _ hk; exact hne_nil hk
  have hki := interpretKey_plain k hnodot hnono
  have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) = none :=
    hunk
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        ((0x2d :: k) :: rest) =
      (false, { mgr with settings := { mgr.settings with commandLineOptions := [] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hki, hfl0]
  unfold ArgsManager.parseParameters
  dsimp only
  rw [hloop]
  rfl

theorem parseParameters_rejects_section_prefix (mgr : ArgsManager) (sec k : Bytes) (rest : List Bytes)
    (hsec_ne : sec ≠ [])
    (hnoeq_s : (0x3d : UInt8) ∉ sec)
    (hnoeq_k : (0x3d : UInt8) ∉ k)
    (hnodot_s : (0x2e : UInt8) ∉ sec)
    (hnodash_s : ∀ tail, sec ≠ 0x2d :: tail)
    (hnono_k : ∀ tail, k ≠ 0x6e :: 0x6f :: tail) :
    (mgr.parseParameters ((0x2d :: (sec ++ 0x2e :: k)) :: rest)).1 = false := by
  have hnoeq' : (0x3d : UInt8) ∉ (0x2d :: (sec ++ 0x2e :: k)) := by
    simp only [List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, hnoeq_s, by decide, hnoeq_k⟩
  have hfind_eq : findFirstByte 0x3d (0x2d :: (sec ++ 0x2e :: k)) = none :=
    (findFirstByte_none_iff 0x3d _).mpr hnoeq'
  have hne_single : ((0x2d :: (sec ++ 0x2e :: k)) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h; injection h with _ hk; cases sec <;> simp at hk
  have hnodash_all : ∀ tail, sec ++ 0x2e :: k ≠ 0x2d :: tail := by
    cases sec with
    | nil => exact absurd rfl hsec_ne
    | cons b r =>
      intro tail heq
      injection heq with hb _
      subst hb
      exact hnodash_s r rfl
  have hki := interpretKey_section_plain sec k hnodot_s hnono_k
  have hsec_nonempty : sec.isEmpty = false := by
    cases sec with
    | nil => exact absurd rfl hsec_ne
    | cons _ _ => rfl
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        ((0x2d :: (sec ++ 0x2e :: k)) :: rest) =
      (false, { mgr with settings := { mgr.settings with commandLineOptions := [] } }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hki]
    cases ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags (0x2d :: k) with
    | none => rfl
    | some flags => simp [hsec_nonempty]
  unfold ArgsManager.parseParameters
  dsimp only
  rw [hloop]
  rfl

theorem parseParameters_rejects_includeconf_universal (mgr : ArgsManager) (v : Bytes) :
    (mgr.parseParameters [(0x2d :: ArgsManager.includeconfBytes) ++ (0x3d :: v)]).1 = false := by
  have hnoeq : (0x3d : UInt8) ∉ (0x2d :: ArgsManager.includeconfBytes) := by decide
  have hfind_eq : findFirstByte 0x3d ((0x2d :: ArgsManager.includeconfBytes) ++ 0x3d :: v) =
      some (0x2d :: ArgsManager.includeconfBytes).length :=
    findFirstByte_append_of_not_mem 0x3d (0x2d :: ArgsManager.includeconfBytes) v hnoeq
  have htake : ((0x2d :: ArgsManager.includeconfBytes) ++ 0x3d :: v).take (0x2d :: ArgsManager.includeconfBytes).length =
      0x2d :: ArgsManager.includeconfBytes := List.take_left
  have hdrop : ((0x2d :: ArgsManager.includeconfBytes) ++ 0x3d :: v).drop ((0x2d :: ArgsManager.includeconfBytes).length + 1) = v := by
    rw [show (0x2d :: ArgsManager.includeconfBytes) ++ 0x3d :: v = ((0x2d :: ArgsManager.includeconfBytes) ++ [0x3d]) ++ v by simp]
    have hlen : ((0x2d :: ArgsManager.includeconfBytes) ++ [0x3d]).length = (0x2d :: ArgsManager.includeconfBytes).length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hne_single : (((0x2d :: ArgsManager.includeconfBytes) ++ 0x3d :: v) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h; have hlen := congrArg List.length h; simp [ArgsManager.includeconfBytes, ascii] at hlen
  have hki : interpretKey ArgsManager.includeconfBytes =
      { name := ArgsManager.includeconfBytes, sectionName := [], negated := false } := by decide
  have hnodash_inc : ∀ tail, ArgsManager.includeconfBytes ≠ 0x2d :: tail := by
    intro tail h; simp [ArgsManager.includeconfBytes, ascii] at h
  unfold ArgsManager.parseParameters
  dsimp only
  cases hfl : mgr.getArgFlags (0x2d :: ArgsManager.includeconfBytes) with
  | none =>
    have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags
        (0x2d :: ArgsManager.includeconfBytes) = none := hfl
    have hloop :
        ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
          [(0x2d :: ArgsManager.includeconfBytes) ++ (0x3d :: v)] =
        (false, { mgr with settings := { mgr.settings with commandLineOptions := [] } }) := by
      unfold ArgsManager.parseParamsLoop
      dsimp only
      rw [hne_single, hfind_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
      rw [hki, hfl0]
    rw [hloop]; rfl
  | some flags =>
    have hfl0 : ({ mgr with settings := { mgr.settings with commandLineOptions := [] } }).getArgFlags
        (0x2d :: ArgsManager.includeconfBytes) = some flags := hfl
    have hloop :
        ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
          [(0x2d :: ArgsManager.includeconfBytes) ++ (0x3d :: v)] =
        (true, { mgr with settings := { mgr.settings with commandLineOptions := [(ArgsManager.includeconfBytes, [SettingsValue.vstr v])] } }) := by
      unfold ArgsManager.parseParamsLoop
      dsimp only
      rw [hne_single, hfind_eq]
      simp only [Bool.false_eq_true, ↓reduceIte, htake, hdrop]
      rw [hki, hfl0]
      simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        interpretValue, assocPush, assocModify, List.nil_append]
      rfl
    rw [hloop]
    simp [assocFind, SettingsSpan.empty, SettingsSpan.lastNegated]

theorem parseParameters_captures_command (mgr : ArgsManager) (b : UInt8) (cmdTail : Bytes)
    (rest : List Bytes) (hany : mgr.acceptAnyCommand = true) (hnd : b ≠ 0x2d)
    (hnoeq : (0x3d : UInt8) ∉ b :: cmdTail) :
    mgr.parseParameters ((b :: cmdTail) :: rest) =
      (true, { mgr with
        settings := { mgr.settings with commandLineOptions := [] }
        command := mgr.command ++ [b :: cmdTail] ++ rest }) := by
  have hne_single : ((b :: cmdTail) == [0x2d]) = false := by
    apply beq_false_of_ne
    intro h; injection h with hb _; exact hnd hb
  have hfind_eq : findFirstByte 0x3d (b :: cmdTail) = none :=
    (findFirstByte_none_iff 0x3d _).mpr hnoeq
  have hloop :
      ArgsManager.parseParamsLoop { mgr with settings := { mgr.settings with commandLineOptions := [] } }
        ((b :: cmdTail) :: rest) =
      (true, { mgr with
        settings := { mgr.settings with commandLineOptions := [] }
        command := mgr.command ++ [b :: cmdTail] ++ rest }) := by
    unfold ArgsManager.parseParamsLoop
    dsimp only
    rw [hne_single, hfind_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    revert hnd
    split
    · rename_i _ heq; intro hnd; injection heq with hb _; exact absurd hb hnd
    · intro _; simp [hany]
  unfold ArgsManager.parseParameters
  dsimp only
  rw [hloop]
  simp [assocFind]

private theorem applyConfigOptions_preserves_non_roConfig (mgr : ArgsManager)
    (ign : Bool) (opts : List (Bytes × Bytes)) :
    let r := (mgr.applyConfigOptions ign opts).2
    r.settings.forcedSettings = mgr.settings.forcedSettings ∧
    r.settings.commandLineOptions = mgr.settings.commandLineOptions ∧
    r.settings.rwSettings = mgr.settings.rwSettings ∧
    r.network = mgr.network ∧
    r.networkOnlyArgs = mgr.networkOnlyArgs ∧
    r.availableArgs = mgr.availableArgs ∧
    r.defaultFlags = mgr.defaultFlags ∧
    r.configSections = mgr.configSections := by
  induction opts generalizing mgr with
  | nil => simp [ArgsManager.applyConfigOptions]
  | cons kv rest ih =>
    rcases kv with ⟨ok, ov⟩
    unfold ArgsManager.applyConfigOptions
    dsimp only
    by_cases hcs : (!isConfSupported (interpretKey ok).name) = true
    · simp [hcs]
    · simp only [hcs, Bool.false_eq_true, ↓reduceIte]
      cases mgr.getArgFlags (0x2d :: (interpretKey ok).name) with
      | some flags =>
        dsimp only
        cases interpretValue (interpretKey ok) (some ov) flags with
        | none => simp
        | some v => exact ih _
      | none =>
        dsimp only
        cases ign with
        | true => exact ih mgr
        | false => simp

theorem readConfigStream_preserves_cli_and_forced (mgr : ArgsManager)
    (input filepath : Bytes) (ign : Bool) :
    let r := (mgr.readConfigStream input filepath ign).2
    r.settings.forcedSettings = mgr.settings.forcedSettings ∧
    r.settings.commandLineOptions = mgr.settings.commandLineOptions ∧
    r.settings.rwSettings = mgr.settings.rwSettings ∧
    r.network = mgr.network ∧
    r.networkOnlyArgs = mgr.networkOnlyArgs := by
  unfold ArgsManager.readConfigStream
  dsimp only
  split
  · simp
  · have h := applyConfigOptions_preserves_non_roConfig
      { mgr with configSections := (getConfigOptions input filepath mgr.configSections).sections }
      ign (getConfigOptions input filepath mgr.configSections).options
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

theorem readConfigStream_preserves_cli_precedence (mgr : ArgsManager)
    (input filepath arg : Bytes) (ign : Bool)
    (cliVals : List SettingsValue) (v : SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (cliVals ++ [v]))
    (hnf : v.isFalse = false) :
    ((mgr.readConfigStream input filepath ign).2).getSetting arg = v := by
  have hp := readConfigStream_preserves_cli_and_forced mgr input filepath ign
  apply argsManager_getSetting_cli_override _ arg cliVals v
  · rw [hp.1]; exact hnoForced
  · rw [hp.2.1]; exact hcli
  · exact hnf

theorem readConfigString_preserves_cli_precedence (mgr : ArgsManager)
    (input arg : Bytes) (cliVals : List SettingsValue) (v : SettingsValue)
    (hnoForced : assocFind (settingName arg) mgr.settings.forcedSettings = none)
    (hcli : assocFind (settingName arg) mgr.settings.commandLineOptions = some (cliVals ++ [v]))
    (hnf : v.isFalse = false) :
    ((mgr.readConfigString input).2).getSetting arg = v := by
  unfold ArgsManager.readConfigString
  exact readConfigStream_preserves_cli_precedence _ input [] arg false cliVals v hnoForced hcli hnf

theorem applyConfigOptions_rejects_conf_universal (mgr : ArgsManager) (ign : Bool)
    (val : Bytes) (rest : List (Bytes × Bytes)) :
    (mgr.applyConfigOptions ign ((confBytes, val) :: rest)).1 = false := by
  have hki : interpretKey confBytes = { name := confBytes, sectionName := [], negated := false } := by decide
  have hcs : isConfSupported confBytes = false := by decide
  simp [ArgsManager.applyConfigOptions, hki, hcs]

theorem applyConfigOptions_rejects_section_conf_universal (mgr : ArgsManager) (ign : Bool)
    (sec val : Bytes) (rest : List (Bytes × Bytes)) (hnodot : (0x2e : UInt8) ∉ sec) :
    (mgr.applyConfigOptions ign ((sec ++ 0x2e :: confBytes, val) :: rest)).1 = false := by
  have hnono : ∀ tail, confBytes ≠ 0x6e :: 0x6f :: tail := by
    intro tail h; simp [confBytes, ascii] at h
  have hki := interpretKey_section_plain sec confBytes hnodot hnono
  have hcs : isConfSupported confBytes = false := by decide
  simp [ArgsManager.applyConfigOptions, hki, hcs]

theorem applyConfigOptions_unknown_key_behavior (mgr : ArgsManager) (k v : Bytes)
    (rest : List (Bytes × Bytes))
    (hnodot : (0x2e : UInt8) ∉ k)
    (hnono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hnotconf : k ≠ confBytes)
    (hunk : mgr.getArgFlags (0x2d :: k) = none) :
    mgr.applyConfigOptions false ((k, v) :: rest) = (false, mgr) ∧
    mgr.applyConfigOptions true ((k, v) :: rest) = mgr.applyConfigOptions true rest := by
  have hki := interpretKey_plain k hnodot hnono
  have hcs : isConfSupported k = true := by simp [isConfSupported, hnotconf]
  constructor <;> simp [ArgsManager.applyConfigOptions, hki, hcs, hunk]

private theorem splitGetlineAux_no_nl (cur xs : Bytes) (h : (0x0a : UInt8) ∉ xs) :
    splitGetlineAux cur xs =
      if (cur.reverse ++ xs).isEmpty then [] else [cur.reverse ++ xs] := by
  induction xs generalizing cur with
  | nil =>
    simp only [splitGetlineAux, List.append_nil]
    cases cur <;> simp
  | cons b rest ih =>
    simp only [List.mem_cons, not_or] at h
    have hne : (b == 0x0a) = false := beq_false_of_ne (Ne.symm h.1)
    simp only [splitGetlineAux, hne, Bool.false_eq_true, ↓reduceIte]
    rw [ih (b :: cur) h.2]
    simp [List.reverse_cons, List.append_assoc]

private theorem splitGetline_single_line (line : Bytes) (hne : line ≠ []) (hnonl : (0x0a : UInt8) ∉ line) :
    splitGetline line = [line] := by
  unfold splitGetline
  rw [splitGetlineAux_no_nl [] line hnonl]
  cases line with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem trimBy_all_false (p : UInt8 → Bool) (xs : Bytes) (h : ∀ b ∈ xs, p b = false) :
    trimBy p xs = xs := by
  have hleft : ∀ ys : Bytes, (∀ b ∈ ys, p b = false) → trimLeftBy p ys = ys := by
    intro ys hys
    cases ys with
    | nil => rfl
    | cons b r => simp [trimLeftBy, hys b (List.mem_cons_self ..)]
  unfold trimBy
  rw [hleft xs h]
  rw [hleft xs.reverse (fun b hb => h b (List.mem_reverse.mp hb))]
  exact List.reverse_reverse xs

private theorem splitGetline_two_lines (line1 line2 : Bytes)
    (hnonl1 : (0x0a : UInt8) ∉ line1)
    (hnonl2 : (0x0a : UInt8) ∉ line2)
    (hne2 : line2 ≠ []) :
    splitGetline (line1 ++ 0x0a :: line2) = [line1, line2] := by
  have haux : ∀ cur xs : Bytes, (0x0a : UInt8) ∉ xs →
      splitGetlineAux cur (xs ++ 0x0a :: line2) =
        (cur.reverse ++ xs) :: splitGetlineAux [] line2 := by
    intro cur xs
    induction xs generalizing cur with
    | nil =>
      intro _
      simp [splitGetlineAux]
    | cons b r ih =>
      intro h
      simp only [List.mem_cons, not_or] at h
      have hne : (b == 0x0a) = false := beq_false_of_ne (Ne.symm h.1)
      simp only [List.cons_append, splitGetlineAux, hne, Bool.false_eq_true, ↓reduceIte]
      rw [ih (b :: cur) h.2]
      simp [List.reverse_cons, List.append_assoc]
  unfold splitGetline
  rw [haux [] line1 hnonl1, List.reverse_nil, List.nil_append]
  rw [splitGetlineAux_no_nl [] line2 hnonl2]
  cases line2 with
  | nil => exact absurd rfl hne2
  | cons _ _ => rfl

private theorem findLastByteAux_not_mem (target : UInt8) (idx : Nat) (best : Option Nat) (xs : Bytes)
    (h : target ∉ xs) :
    findLastByteAux target idx best xs = best := by
  induction xs generalizing idx with
  | nil => rfl
  | cons b r ih =>
    simp only [List.mem_cons, not_or] at h
    have hb : (b == target) = false := beq_false_of_ne (Ne.symm h.1)
    simp only [findLastByteAux, hb, Bool.false_eq_true, ↓reduceIte]
    exact ih (idx + 1) h.2

private theorem findLastByte_append_of_not_mem (target : UInt8) (pre suf : Bytes)
    (h : target ∉ suf) :
    findLastByte target (pre ++ target :: suf) = some pre.length := by
  have haux : ∀ (idx : Nat) (best : Option Nat) (xs : Bytes),
      findLastByteAux target idx best (xs ++ target :: suf) = some (idx + xs.length) := by
    intro idx best xs
    induction xs generalizing idx best with
    | nil =>
      simp only [List.nil_append, findLastByteAux, beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
      exact findLastByteAux_not_mem target (idx + 1) (some idx) suf h
    | cons b r ih =>
      simp only [List.cons_append, findLastByteAux, List.length_cons]
      rw [ih (idx + 1) _]
      congr 1; omega
  simpa [findLastByte] using haux 0 none pre

private theorem containsSublist_of_prefix (needle tail : Bytes) :
    containsSublist needle (needle ++ tail) = true := by
  cases needle with
  | nil =>
    cases tail <;> simp [containsSublist, hasPrefix]
  | cons b r =>
    simp only [List.cons_append, containsSublist, hasPrefix, List.length_cons]
    have htake : (b :: (r ++ tail)).take (r.length + 1) = b :: r := by
      have h1 : (b :: r).length = r.length + 1 := rfl
      rw [← h1]
      exact List.take_left
    simp [htake]

private theorem containsSublist_append_left (needle pre suf : Bytes)
    (h : containsSublist needle suf = true) :
    containsSublist needle (pre ++ suf) = true := by
  induction pre with
  | nil => exact h
  | cons b r ih =>
    simp only [List.cons_append, containsSublist, Bool.or_eq_true]
    exact Or.inr ih

theorem parseConfigLine_rejects_leading_dash (filepath prefixStr line : Bytes) (linenr : Nat)
    (hnohash : (0x23 : UInt8) ∉ line)
    (hhead : (trimConfig line).head? = some 0x2d) :
    parseConfigLine filepath linenr prefixStr line = none := by
  have hhash : findFirstByte 0x23 line = none := (findFirstByte_none_iff 0x23 line).mpr hnohash
  unfold parseConfigLine
  rw [hhash]
  cases ht : trimConfig line with
  | nil => rw [ht] at hhead; cases hhead
  | cons b r =>
    rw [ht] at hhead
    injection hhead with hb
    subst hb
    simp [ht]

theorem getConfigOptions_rejects_leading_dash (line filepath : Bytes) (initSecs : List SectionInfo)
    (hnohash : (0x23 : UInt8) ∉ line)
    (hnonl : (0x0a : UInt8) ∉ line)
    (hhead : (trimConfig line).head? = some 0x2d) :
    (getConfigOptions line filepath initSecs).ok = false := by
  have hne : line ≠ [] := by
    intro h; subst h; simp [trimConfig, trimBy, trimLeftBy] at hhead
  have hsplit := splitGetline_single_line line hne hnonl
  unfold getConfigOptions
  rw [hsplit]
  simp [getConfigOptionsLoop, parseConfigLine_rejects_leading_dash filepath [] line 1 hnohash hhead]

theorem parseConfigLine_rejects_missing_equals (filepath prefixStr line : Bytes) (linenr : Nat)
    (hnohash : (0x23 : UInt8) ∉ line)
    (hne : trimConfig line ≠ [])
    (hnobrak : (trimConfig line).head? ≠ some 0x5b)
    (hnodash : (trimConfig line).head? ≠ some 0x2d)
    (hnoeq : (0x3d : UInt8) ∉ trimConfig line) :
    parseConfigLine filepath linenr prefixStr line = none := by
  have hhash : findFirstByte 0x23 line = none := (findFirstByte_none_iff 0x23 line).mpr hnohash
  have heq : findFirstByte 0x3d (trimConfig line) = none :=
    (findFirstByte_none_iff 0x3d (trimConfig line)).mpr hnoeq
  have hisempty : (trimConfig line).isEmpty = false := by
    cases ht : trimConfig line with
    | nil => exact absurd ht hne
    | cons _ _ => rfl
  have hnb : ((trimConfig line).head? == some 0x5b) = false := beq_false_of_ne hnobrak
  have hnd : ((trimConfig line).head? == some 0x2d) = false := beq_false_of_ne hnodash
  unfold parseConfigLine
  simp [hhash, hisempty, hnb, hnd, heq]

theorem getConfigOptions_rejects_missing_equals (line filepath : Bytes) (initSecs : List SectionInfo)
    (hnohash : (0x23 : UInt8) ∉ line)
    (hnonl : (0x0a : UInt8) ∉ line)
    (hne : trimConfig line ≠ [])
    (hnobrak : (trimConfig line).head? ≠ some 0x5b)
    (hnodash : (trimConfig line).head? ≠ some 0x2d)
    (hnoeq : (0x3d : UInt8) ∉ trimConfig line) :
    (getConfigOptions line filepath initSecs).ok = false := by
  have hne_line : line ≠ [] := by
    intro h; subst h; exact hne (by simp [trimConfig, trimBy, trimLeftBy])
  have hsplit := splitGetline_single_line line hne_line hnonl
  unfold getConfigOptions
  rw [hsplit]
  simp [getConfigOptionsLoop,
    parseConfigLine_rejects_missing_equals filepath [] line 1 hnohash hne hnobrak hnodash hnoeq]

theorem getConfigOptions_rejects_rpcpassword_hash (val comment filepath : Bytes)
    (initSecs : List SectionInfo)
    (hnohash_v : (0x23 : UInt8) ∉ val)
    (hnonl_v : (0x0a : UInt8) ∉ val)
    (hnonl_c : (0x0a : UInt8) ∉ comment) :
    (getConfigOptions ((rpcPasswordBytes ++ 0x3d :: val) ++ 0x23 :: comment) filepath initSecs).ok = false := by
  let before := rpcPasswordBytes ++ 0x3d :: val
  let line := before ++ 0x23 :: comment
  have hnonl : (0x0a : UInt8) ∉ line := by
    simp only [line, before, List.mem_append, List.mem_cons, not_or]
    exact ⟨⟨by decide, by decide, hnonl_v⟩, by decide, hnonl_c⟩
  have hne : line ≠ [] := by simp [line, before, rpcPasswordBytes, ascii]
  have hsplit := splitGetline_single_line line hne hnonl
  have hnohash_b : (0x23 : UInt8) ∉ before := by
    simp only [before, List.mem_append, List.mem_cons, not_or]
    exact ⟨by decide, by decide, hnohash_v⟩
  have hhash : findFirstByte 0x23 line = some before.length :=
    findFirstByte_append_of_not_mem 0x23 before comment hnohash_b
  have htake_hash : line.take before.length = before := List.take_left
  have htrim_before : ∃ tail, trimConfig before = rpcPasswordBytes ++ 0x3d :: tail := by
    have hnotrim_rpc : ∀ b ∈ rpcPasswordBytes ++ [0x3d], isConfigTrimByte b = false := by decide
    have hleft : trimLeftBy isConfigTrimByte before = before := by
      simp [before, rpcPasswordBytes, ascii, trimLeftBy, isConfigTrimByte]
    have hrev_keep : ∀ (xs : Bytes),
        ∃ tail, (trimLeftBy isConfigTrimByte (xs ++ (rpcPasswordBytes ++ [0x3d]).reverse)).reverse =
          (rpcPasswordBytes ++ [0x3d]) ++ tail := by
      intro xs
      induction xs with
      | nil =>
        have hhd : trimLeftBy isConfigTrimByte (rpcPasswordBytes ++ [0x3d]).reverse =
            (rpcPasswordBytes ++ [0x3d]).reverse := by decide
        rw [List.nil_append, hhd, List.reverse_reverse]
        exact ⟨[], by simp⟩
      | cons x xr ih =>
        simp only [List.cons_append, trimLeftBy]
        split
        · exact ih
        · refine ⟨(x :: xr).reverse, ?_⟩
          simp [List.reverse_append, List.reverse_reverse]
    unfold trimConfig trimBy
    rw [hleft]
    have hbe : before = (rpcPasswordBytes ++ [0x3d]) ++ val := by simp [before]
    rw [hbe, List.reverse_append]
    obtain ⟨tail, htail⟩ := hrev_keep val.reverse
    exact ⟨tail, by simpa [List.append_assoc] using htail⟩
  obtain ⟨vtail, htrim⟩ := htrim_before
  have hfind_eq : findFirstByte 0x3d (rpcPasswordBytes ++ 0x3d :: vtail) = some rpcPasswordBytes.length :=
    findFirstByte_append_of_not_mem 0x3d rpcPasswordBytes vtail (by decide)
  have htake_eq : (rpcPasswordBytes ++ 0x3d :: vtail).take rpcPasswordBytes.length = rpcPasswordBytes :=
    List.take_left
  have hparse : parseConfigLine filepath 1 [] line = none := by
    unfold parseConfigLine
    simp only [hhash, htake_hash, htrim]
    have hne_t : (rpcPasswordBytes ++ 0x3d :: vtail).isEmpty = false := by
      simp [rpcPasswordBytes, ascii]
    have hhd : (rpcPasswordBytes ++ 0x3d :: vtail).head? = some 0x72 := rfl
    have htr_rpc : trimConfig rpcPasswordBytes = rpcPasswordBytes := by decide
    have hsub : containsSublist rpcPasswordBytes rpcPasswordBytes = true := by decide
    simp [hne_t, hhd, hfind_eq, htake_eq, htr_rpc, hsub]
  unfold getConfigOptions
  rw [hsplit]
  simp [getConfigOptionsLoop, hparse]

theorem getConfigOptions_section_scoping (sec k v filepath : Bytes)
    (initSecs : List SectionInfo)
    (hk_ne : k ≠ [])
    (hsec_clean : ∀ b ∈ sec, isConfigTrimByte b = false ∧ b ≠ 0x23)
    (hk_clean : ∀ b ∈ k, isConfigTrimByte b = false ∧ b ≠ 0x23 ∧ b ≠ 0x3d ∧ b ≠ 0x2e)
    (hv_clean : ∀ b ∈ v, isConfigTrimByte b = false ∧ b ≠ 0x23)
    (hk_nodash : k.head? ≠ some 0x2d)
    (hk_nobrak : k.head? ≠ some 0x5b) :
    let line1 := (0x5b :: sec) ++ [0x5d]
    let line2 := k ++ 0x3d :: v
    getConfigOptions (line1 ++ 0x0a :: line2) filepath initSecs =
      { ok := true
        options := [(sec ++ 0x2e :: k, v)]
        sections := initSecs ++ [SectionInfo.mk sec filepath 1] } := by
  let line1 : Bytes := (0x5b :: sec) ++ [0x5d]
  let line2 : Bytes := k ++ 0x3d :: v
  have hnonl1 : (0x0a : UInt8) ∉ line1 := by
    simp only [line1, List.cons_append, List.mem_cons, List.mem_append, not_or]
    refine ⟨by decide, fun h => ?_, by decide⟩
    have hc := (hsec_clean 0x0a h).1; simp [isConfigTrimByte] at hc
  have hnonl2 : (0x0a : UInt8) ∉ line2 := by
    simp only [line2, List.mem_append, List.mem_cons, not_or]
    refine ⟨fun h => ?_, by decide, fun h => ?_⟩
    · have hc := (hk_clean 0x0a h).1; simp [isConfigTrimByte] at hc
    · have hc := (hv_clean 0x0a h).1; simp [isConfigTrimByte] at hc
  have hne2 : line2 ≠ [] := by cases k <;> simp_all [line2]
  have hsplit := splitGetline_two_lines line1 line2 hnonl1 hnonl2 hne2
  have hnohash1 : (0x23 : UInt8) ∉ line1 := by
    simp only [line1, List.cons_append, List.mem_cons, List.mem_append, not_or]
    exact ⟨by decide, fun h => (hsec_clean 0x23 h).2 rfl, by decide⟩
  have hnotrim1 : ∀ b ∈ line1, isConfigTrimByte b = false := by
    intro b hb
    simp only [line1, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hs | rfl
    · decide
    · exact (hsec_clean b hs).1
    · decide
  have hparse1 : parseConfigLine filepath 1 [] line1 =
      some (sec ++ [0x2e], none, some (SectionInfo.mk sec filepath 1)) := by
    have hhash1 : findFirstByte 0x23 line1 = none := (findFirstByte_none_iff 0x23 _).mpr hnohash1
    have htrim1 : trimConfig line1 = line1 := trimBy_all_false isConfigTrimByte _ hnotrim1
    have hlast1 : line1.getLast? = some 0x5d := getLast?_append_singleton (0x5b :: sec) 0x5d
    unfold parseConfigLine
    dsimp only
    rw [hhash1]
    dsimp only
    rw [htrim1, hlast1]
    simp [line1]
  have hnohash2 : (0x23 : UInt8) ∉ line2 := by
    simp only [line2, List.mem_append, List.mem_cons, not_or]
    exact ⟨fun h => (hk_clean 0x23 h).2.1 rfl, by decide, fun h => (hv_clean 0x23 h).2 rfl⟩
  have hnotrim2 : ∀ b ∈ line2, isConfigTrimByte b = false := by
    intro b hb
    simp only [line2, List.mem_append, List.mem_cons] at hb
    rcases hb with hk | rfl | hv
    · exact (hk_clean b hk).1
    · decide
    · exact (hv_clean b hv).1
  have hhash2 : findFirstByte 0x23 line2 = none := (findFirstByte_none_iff 0x23 _).mpr hnohash2
  have htrim2 : trimConfig line2 = line2 := trimBy_all_false isConfigTrimByte _ hnotrim2
  have htrim_k : trimConfig k = k := trimBy_all_false isConfigTrimByte k (fun b hb => (hk_clean b hb).1)
  have htrim_v : trimConfig v = v := trimBy_all_false isConfigTrimByte v (fun b hb => (hv_clean b hb).1)
  have hnoeq_k : (0x3d : UInt8) ∉ k := fun h => (hk_clean 0x3d h).2.2.1 rfl
  have hnodot_k : (0x2e : UInt8) ∉ k := fun h => (hk_clean 0x2e h).2.2.2 rfl
  have hfind_eq : findFirstByte 0x3d line2 = some k.length :=
    findFirstByte_append_of_not_mem 0x3d k v hnoeq_k
  have htake : line2.take k.length = k := List.take_left
  have hdrop : line2.drop (k.length + 1) = v := by
    rw [show line2 = (k ++ [0x3d]) ++ v by simp [line2]]
    have hlen : (k ++ [0x3d]).length = k.length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hhead_ne_brak : (line2.head? == some 0x5b) = false := by
    cases k with
    | nil => exact absurd rfl hk_ne
    | cons b r => apply beq_false_of_ne; intro h; exact hk_nobrak (by simpa [line2] using h)
  have hhead_ne_dash : (line2.head? == some 0x2d) = false := by
    cases k with
    | nil => exact absurd rfl hk_ne
    | cons b r => apply beq_false_of_ne; intro h; exact hk_nodash (by simpa [line2] using h)
  have hne_empty2 : line2.isEmpty = false := by cases k <;> simp_all [line2]
  have hlast_dot : findLastByte 0x2e ((sec ++ [0x2e]) ++ k) = some sec.length := by
    simpa [List.append_assoc] using findLastByte_append_of_not_mem 0x2e sec k hnodot_k
  have hparse2 : parseConfigLine filepath 2 (sec ++ [0x2e]) line2 =
      some (sec ++ [0x2e], some (sec ++ 0x2e :: k, v), none) := by
    unfold parseConfigLine
    simp only [hhash2, htrim2, hne_empty2, Bool.false_eq_true, ↓reduceIte, hhead_ne_brak,
      Bool.false_and, hhead_ne_dash, hfind_eq, htake, hdrop, htrim_k, htrim_v, hlast_dot]
    simp [List.append_assoc]
  unfold getConfigOptions
  dsimp only
  rw [hsplit]
  simp [getConfigOptionsLoop, hparse1, hparse2]

theorem getConfigOptions_prefixed_key_section (sec k v filepath : Bytes)
    (initSecs : List SectionInfo)
    (hsec_ne : sec ≠ [])
    (hsec_clean : ∀ b ∈ sec, isConfigTrimByte b = false ∧ b ≠ 0x23 ∧ b ≠ 0x3d)
    (hk_clean : ∀ b ∈ k, isConfigTrimByte b = false ∧ b ≠ 0x23 ∧ b ≠ 0x3d ∧ b ≠ 0x2e)
    (hv_clean : ∀ b ∈ v, isConfigTrimByte b = false ∧ b ≠ 0x23)
    (hsec_nodash : sec.head? ≠ some 0x2d)
    (hsec_nobrak : sec.head? ≠ some 0x5b) :
    let key := sec ++ 0x2e :: k
    getConfigOptions (key ++ 0x3d :: v) filepath initSecs =
      { ok := true
        options := [(key, v)]
        sections := initSecs ++ [SectionInfo.mk sec filepath 1] } := by
  let key : Bytes := sec ++ 0x2e :: k
  let line : Bytes := key ++ 0x3d :: v
  have hnonl : (0x0a : UInt8) ∉ line := by
    simp only [line, key, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨fun h => ?_, by decide, fun h => ?_⟩, by decide, fun h => ?_⟩
    · have hc := (hsec_clean 0x0a h).1; simp [isConfigTrimByte] at hc
    · have hc := (hk_clean 0x0a h).1; simp [isConfigTrimByte] at hc
    · have hc := (hv_clean 0x0a h).1; simp [isConfigTrimByte] at hc
  have hnohash : (0x23 : UInt8) ∉ line := by
    simp only [line, key, List.mem_append, List.mem_cons, not_or]
    exact ⟨⟨fun h => (hsec_clean 0x23 h).2.1 rfl, by decide, fun h => (hk_clean 0x23 h).2.1 rfl⟩,
      by decide, fun h => (hv_clean 0x23 h).2 rfl⟩
  have hnotrim_key : ∀ b ∈ key, isConfigTrimByte b = false := by
    intro b hb
    simp only [key, List.mem_append, List.mem_cons] at hb
    rcases hb with hs | rfl | hk
    · exact (hsec_clean b hs).1
    · decide
    · exact (hk_clean b hk).1
  have hnotrim : ∀ b ∈ line, isConfigTrimByte b = false := by
    intro b hb
    simp only [line, List.mem_append, List.mem_cons] at hb
    rcases hb with hk | rfl | hv
    · exact hnotrim_key b hk
    · decide
    · exact (hv_clean b hv).1
  have hne : line ≠ [] := by cases sec <;> simp_all [line, key]
  have hsplit := splitGetline_single_line line hne hnonl
  have hhash : findFirstByte 0x23 line = none := (findFirstByte_none_iff 0x23 _).mpr hnohash
  have htrim : trimConfig line = line := trimBy_all_false isConfigTrimByte _ hnotrim
  have htrim_key : trimConfig key = key := trimBy_all_false isConfigTrimByte key hnotrim_key
  have htrim_v : trimConfig v = v := trimBy_all_false isConfigTrimByte v (fun b hb => (hv_clean b hb).1)
  have hnoeq_key : (0x3d : UInt8) ∉ key := by
    simp only [key, List.mem_append, List.mem_cons, not_or]
    exact ⟨fun h => (hsec_clean 0x3d h).2.2 rfl, by decide, fun h => (hk_clean 0x3d h).2.2.1 rfl⟩
  have hnodot_k : (0x2e : UInt8) ∉ k := fun h => (hk_clean 0x2e h).2.2.2 rfl
  have hfind_eq : findFirstByte 0x3d line = some key.length :=
    findFirstByte_append_of_not_mem 0x3d key v hnoeq_key
  have htake : line.take key.length = key := List.take_left
  have hdrop : line.drop (key.length + 1) = v := by
    rw [show line = (key ++ [0x3d]) ++ v by simp [line]]
    have hlen : (key ++ [0x3d]).length = key.length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hhead_ne_brak : (line.head? == some 0x5b) = false := by
    cases sec with
    | nil => exact absurd rfl hsec_ne
    | cons b r => apply beq_false_of_ne; intro h; exact hsec_nobrak (by simpa [line, key] using h)
  have hhead_ne_dash : (line.head? == some 0x2d) = false := by
    cases sec with
    | nil => exact absurd rfl hsec_ne
    | cons b r => apply beq_false_of_ne; intro h; exact hsec_nodash (by simpa [line, key] using h)
  have hne_empty : line.isEmpty = false := by cases sec <;> simp_all [line, key]
  have hlast_dot : findLastByte 0x2e key = some sec.length :=
    findLastByte_append_of_not_mem 0x2e sec k hnodot_k
  have htake_sec : key.take sec.length = sec := List.take_left
  have hparse : parseConfigLine filepath 1 [] line =
      some ([], some (key, v), some (SectionInfo.mk sec filepath 1)) := by
    unfold parseConfigLine
    simp only [hhash, htrim, hne_empty, Bool.false_eq_true, ↓reduceIte, hhead_ne_brak,
      Bool.false_and, hhead_ne_dash, hfind_eq, htake, hdrop, htrim_key, htrim_v, List.nil_append,
      hlast_dot, List.length_nil, Nat.zero_le, htake_sec]
  unfold getConfigOptions
  dsimp only
  rw [hsplit]
  simp [getConfigOptionsLoop, hparse, key]

theorem readConfigStream_rejects_conf_universal (mgr : ArgsManager) (val filepath : Bytes)
    (ign : Bool)
    (hv_clean : ∀ b ∈ val, isConfigTrimByte b = false ∧ b ≠ 0x23) :
    (mgr.readConfigStream (confBytes ++ (0x3d :: val)) filepath ign).1 = false := by
  have hnonl : (0x0a : UInt8) ∉ confBytes ++ 0x3d :: val := by
    simp only [List.mem_append, List.mem_cons, not_or]
    refine ⟨by decide, by decide, fun h => ?_⟩
    have hc := (hv_clean 0x0a h).1; simp [isConfigTrimByte] at hc
  have hnohash : (0x23 : UInt8) ∉ confBytes ++ 0x3d :: val := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨by decide, by decide, fun h => (hv_clean 0x23 h).2 rfl⟩
  have hnotrim : ∀ b ∈ confBytes ++ 0x3d :: val, isConfigTrimByte b = false := by
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hc | rfl | hv
    · have : ∀ x ∈ confBytes, isConfigTrimByte x = false := by decide
      exact this b hc
    · decide
    · exact (hv_clean b hv).1
  have hsplit := splitGetline_single_line (confBytes ++ 0x3d :: val) (by simp [confBytes, ascii]) hnonl
  have hhash : findFirstByte 0x23 (confBytes ++ 0x3d :: val) = none :=
    (findFirstByte_none_iff 0x23 _).mpr hnohash
  have htrim : trimConfig (confBytes ++ 0x3d :: val) = confBytes ++ 0x3d :: val :=
    trimBy_all_false isConfigTrimByte _ hnotrim
  have htrim_val : trimConfig val = val :=
    trimBy_all_false isConfigTrimByte val (fun b hb => (hv_clean b hb).1)
  have hfind_eq : findFirstByte 0x3d (confBytes ++ 0x3d :: val) = some confBytes.length :=
    findFirstByte_append_of_not_mem 0x3d confBytes val (by decide)
  have htake : (confBytes ++ 0x3d :: val).take confBytes.length = confBytes := List.take_left
  have hdrop : (confBytes ++ 0x3d :: val).drop (confBytes.length + 1) = val := by
    rw [show confBytes ++ 0x3d :: val = (confBytes ++ [0x3d]) ++ val by simp]
    have hlen : (confBytes ++ [0x3d]).length = confBytes.length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hparse : parseConfigLine filepath 1 [] (confBytes ++ 0x3d :: val) =
      some ([], some (confBytes, val), none) := by
    unfold parseConfigLine
    simp only [hhash, htrim, hfind_eq, htake, hdrop, htrim_val, List.nil_append]
    have hne : (confBytes ++ 0x3d :: val).isEmpty = false := by simp [confBytes, ascii]
    have hch : confBytes.head? = some 0x63 := rfl
    have htc : trimConfig confBytes = confBytes := by decide
    have hld : findLastByte 0x2e confBytes = none := by decide
    simp [hne, hch, htc, hld]
  have hcfg : getConfigOptions (confBytes ++ 0x3d :: val) filepath mgr.configSections =
      { ok := true, options := [(confBytes, val)], sections := mgr.configSections } := by
    unfold getConfigOptions
    rw [hsplit]
    simp [getConfigOptionsLoop, hparse]
  unfold ArgsManager.readConfigStream
  rw [hcfg]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  exact applyConfigOptions_rejects_conf_universal _ ign val []

theorem readConfigString_rejects_conf_universal (mgr : ArgsManager) (val : Bytes)
    (hv_clean : ∀ b ∈ val, isConfigTrimByte b = false ∧ b ≠ 0x23) :
    (mgr.readConfigString (confBytes ++ (0x3d :: val))).1 = false := by
  unfold ArgsManager.readConfigString
  exact readConfigStream_rejects_conf_universal _ val [] false hv_clean

theorem readConfigStream_section_header_universal (mgr : ArgsManager) (sec filepath : Bytes)
    (ign : Bool)
    (hclean : ∀ b ∈ sec, isConfigTrimByte b = false ∧ b ≠ 0x23) :
    let res := mgr.readConfigStream ((0x5b :: sec) ++ [0x5d]) filepath ign
    res.1 = true ∧
    res.2.configSections = mgr.configSections ++ [SectionInfo.mk sec filepath 1] := by
  let line : Bytes := (0x5b :: sec) ++ [0x5d]
  have hline_eq : line = 0x5b :: (sec ++ [0x5d]) := rfl
  have hnonl : (0x0a : UInt8) ∉ line := by
    rw [hline_eq]
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨by decide, ?_, by decide⟩
    intro hmem
    have h := (hclean 0x0a hmem).1
    simp [isConfigTrimByte] at h
  have hnohash : (0x23 : UInt8) ∉ line := by
    rw [hline_eq]
    simp only [List.mem_cons, List.mem_append, not_or]
    refine ⟨by decide, ?_, by decide⟩
    intro hmem
    exact (hclean 0x23 hmem).2 rfl
  have hnotrim : ∀ b ∈ line, isConfigTrimByte b = false := by
    intro b hb
    rw [hline_eq] at hb
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hsec | rfl
    · decide
    · exact (hclean b hsec).1
    · decide
  have hsplit : splitGetline line = [line] :=
    splitGetline_single_line line (by rw [hline_eq]; simp) hnonl
  have hhash : findFirstByte 0x23 line = none :=
    (findFirstByte_none_iff 0x23 _).mpr hnohash
  have htrim : trimConfig line = line :=
    trimBy_all_false isConfigTrimByte _ hnotrim
  have hlast : line.getLast? = some 0x5d :=
    getLast?_append_singleton (0x5b :: sec) 0x5d
  have hparse :
      parseConfigLine filepath 1 [] line =
        some (sec ++ [0x2e], none, some (SectionInfo.mk sec filepath 1)) := by
    unfold parseConfigLine
    dsimp only
    rw [hhash]
    dsimp only
    rw [htrim, hlast]
    have hne : line.isEmpty = false := by rw [hline_eq]; rfl
    have hhd : line.head? = some 0x5b := by rw [hline_eq]; rfl
    have hdl : line.tail.dropLast = sec := by
      rw [hline_eq]
      simp [List.dropLast_append_of_ne_nil]
    simp [hne, hhd, hdl]
  have hcfg : getConfigOptions line filepath mgr.configSections =
      { ok := true
        options := []
        sections := mgr.configSections ++ [SectionInfo.mk sec filepath 1] } := by
    unfold getConfigOptions
    rw [hsplit]
    simp [getConfigOptionsLoop, hparse]
  change (mgr.readConfigStream line filepath ign).1 = true ∧
    (mgr.readConfigStream line filepath ign).2.configSections =
      mgr.configSections ++ [SectionInfo.mk sec filepath 1]
  unfold ArgsManager.readConfigStream
  dsimp only
  rw [hcfg]
  simp [ArgsManager.applyConfigOptions]

theorem readConfigStream_inserts_kv_universal (mgr : ArgsManager)
    (k v filepath : Bytes) (flags : UInt32) (ign : Bool)
    (hk_ne : k ≠ [])
    (hk_clean : ∀ b ∈ k, isConfigTrimByte b = false ∧ b ≠ 0x23 ∧ b ≠ 0x3d ∧ b ≠ 0x2e)
    (hv_clean : ∀ b ∈ v, isConfigTrimByte b = false ∧ b ≠ 0x23)
    (hk_nodash : k.head? ≠ some 0x2d)
    (hk_nobrak : k.head? ≠ some 0x5b)
    (hk_nono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hk_notconf : k ≠ confBytes)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags) :
    let res := mgr.readConfigStream (k ++ (0x3d :: v)) filepath ign
    res.1 = true ∧
    (assocFind [] mgr.settings.roConfig = none →
      assocFind [] res.2.settings.roConfig = some [(k, [.vstr v])]) ∧
    (∀ defMap rest, mgr.settings.roConfig = ([], defMap) :: rest →
      assocFind [] res.2.settings.roConfig = some (assocPush k (.vstr v) defMap)) := by
  have hnonl : (0x0a : UInt8) ∉ k ++ 0x3d :: v := by
    simp only [List.mem_append, List.mem_cons, not_or]
    refine ⟨fun h => ?_, by decide, fun h => ?_⟩
    · have hc := (hk_clean 0x0a h).1; simp [isConfigTrimByte] at hc
    · have hc := (hv_clean 0x0a h).1; simp [isConfigTrimByte] at hc
  have hnohash : (0x23 : UInt8) ∉ k ++ 0x3d :: v := by
    simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨fun h => (hk_clean 0x23 h).2.1 rfl, by decide, fun h => (hv_clean 0x23 h).2 rfl⟩
  have hnotrim : ∀ b ∈ k ++ 0x3d :: v, isConfigTrimByte b = false := by
    intro b hb
    simp only [List.mem_append, List.mem_cons] at hb
    rcases hb with hk | rfl | hv
    · exact (hk_clean b hk).1
    · decide
    · exact (hv_clean b hv).1
  have hsplit := splitGetline_single_line (k ++ 0x3d :: v) (by cases k <;> simp_all) hnonl
  have hhash : findFirstByte 0x23 (k ++ 0x3d :: v) = none :=
    (findFirstByte_none_iff 0x23 _).mpr hnohash
  have htrim : trimConfig (k ++ 0x3d :: v) = k ++ 0x3d :: v :=
    trimBy_all_false isConfigTrimByte _ hnotrim
  have htrim_k : trimConfig k = k :=
    trimBy_all_false isConfigTrimByte k (fun b hb => (hk_clean b hb).1)
  have htrim_v : trimConfig v = v :=
    trimBy_all_false isConfigTrimByte v (fun b hb => (hv_clean b hb).1)
  have hnoeq_k : (0x3d : UInt8) ∉ k := fun h => (hk_clean 0x3d h).2.2.1 rfl
  have hnodot_k : (0x2e : UInt8) ∉ k := fun h => (hk_clean 0x2e h).2.2.2 rfl
  have hfind_eq : findFirstByte 0x3d (k ++ 0x3d :: v) = some k.length :=
    findFirstByte_append_of_not_mem 0x3d k v hnoeq_k
  have htake : (k ++ 0x3d :: v).take k.length = k := List.take_left
  have hdrop : (k ++ 0x3d :: v).drop (k.length + 1) = v := by
    rw [show k ++ 0x3d :: v = (k ++ [0x3d]) ++ v by simp]
    have hlen : (k ++ [0x3d]).length = k.length + 1 := by simp
    rw [← hlen, List.drop_left]
  have hlast_dot : findLastByte 0x2e k = none := by
    have haux : ∀ idx : Nat, ∀ xs : Bytes, (0x2e : UInt8) ∉ xs → findLastByteAux 0x2e idx none xs = none := by
      intro idx xs
      induction xs generalizing idx with
      | nil => intro _; rfl
      | cons b r ih =>
        intro hnm
        simp only [List.mem_cons, not_or] at hnm
        have hb : (b == 0x2e) = false := beq_false_of_ne (Ne.symm hnm.1)
        simp [findLastByteAux, hb, ih (idx + 1) hnm.2]
    exact haux 0 k hnodot_k
  have hhead_ne_brak : ((k ++ 0x3d :: v).head? == some 0x5b) = false := by
    cases k with
    | nil => exact absurd rfl hk_ne
    | cons b r =>
      apply beq_false_of_ne
      intro h; exact hk_nobrak (by simpa using h)
  have hhead_ne_dash : ((k ++ 0x3d :: v).head? == some 0x2d) = false := by
    cases k with
    | nil => exact absurd rfl hk_ne
    | cons b r =>
      apply beq_false_of_ne
      intro h; exact hk_nodash (by simpa using h)
  have hne_empty : (k ++ 0x3d :: v).isEmpty = false := by cases k <;> simp_all
  have hparse : parseConfigLine filepath 1 [] (k ++ 0x3d :: v) = some ([], some (k, v), none) := by
    unfold parseConfigLine
    simp only [hhash, htrim, hne_empty, Bool.false_eq_true, ↓reduceIte, hhead_ne_brak,
      Bool.false_and, hhead_ne_dash, hfind_eq, htake, hdrop, htrim_k, htrim_v, List.nil_append,
      hlast_dot]
  have hcfg : getConfigOptions (k ++ 0x3d :: v) filepath mgr.configSections =
      { ok := true, options := [(k, v)], sections := mgr.configSections } := by
    unfold getConfigOptions
    rw [hsplit]
    simp [getConfigOptionsLoop, hparse]
  have hki := interpretKey_plain k hnodot_k hk_nono
  have hcs : isConfSupported k = true := by simp [isConfSupported, hk_notconf]
  unfold ArgsManager.readConfigStream
  rw [hcfg]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ArgsManager.applyConfigOptions,
    hki, hcs, hflags, interpretValue, assocPush]
  refine ⟨trivial, ?_, ?_⟩
  · intro hnoDef
    exact assocFind_modify_of_none [] [] (fun secMap => assocModify k [] (fun xs => xs ++ [.vstr v]) secMap)
      mgr.settings.roConfig hnoDef
  · intro defMap rest hdef
    rw [hdef]
    simp [assocModify, assocFind]

theorem readConfigString_inserts_kv_universal (mgr : ArgsManager)
    (k v : Bytes) (flags : UInt32)
    (hk_ne : k ≠ [])
    (hk_clean : ∀ b ∈ k, isConfigTrimByte b = false ∧ b ≠ 0x23 ∧ b ≠ 0x3d ∧ b ≠ 0x2e)
    (hv_clean : ∀ b ∈ v, isConfigTrimByte b = false ∧ b ≠ 0x23)
    (hk_nodash : k.head? ≠ some 0x2d)
    (hk_nobrak : k.head? ≠ some 0x5b)
    (hk_nono : ∀ tail, k ≠ 0x6e :: 0x6f :: tail)
    (hk_notconf : k ≠ confBytes)
    (hflags : mgr.getArgFlags (0x2d :: k) = some flags) :
    let res := mgr.readConfigString (k ++ (0x3d :: v))
    res.1 = true ∧
    assocFind [] res.2.settings.roConfig = some [(k, [.vstr v])] := by
  unfold ArgsManager.readConfigString
  have h := readConfigStream_inserts_kv_universal
    { mgr with settings := { mgr.settings with roConfig := [] }, configSections := [] }
    k v [] flags false hk_ne hk_clean hv_clean hk_nodash hk_nobrak hk_nono hk_notconf hflags
  exact ⟨h.1, h.2.1 rfl⟩

theorem mem_getUnrecognizedSections_iff (mgr : ArgsManager) (si : SectionInfo) :
    si ∈ mgr.getUnrecognizedSections ↔
      si ∈ mgr.configSections ∧ si.name ∉ ArgsManager.recognizedSections := by
  unfold ArgsManager.getUnrecognizedSections
  simp [List.mem_filter]

private theorem mem_recognizedSections_iff_chainTypeFromBytes (s : Bytes) :
    s ∈ ArgsManager.recognizedSections ↔ (chainTypeFromBytes s).isSome = true := by
  unfold ArgsManager.recognizedSections chainTypeFromBytes chainTypeToBytes
  by_cases h1 : s = ascii "main"
  · subst h1; simp [ascii]
  · by_cases h2 : s = ascii "test"
    · subst h2; simp [ascii]
    · by_cases h3 : s = ascii "testnet4"
      · subst h3; simp [ascii]
      · by_cases h4 : s = ascii "signet"
        · subst h4; simp [ascii]
        · by_cases h5 : s = ascii "regtest"
          · subst h5; simp [ascii]
          · have b1 : (s == ascii "main") = false := beq_false_of_ne h1
            have b2 : (s == ascii "test") = false := beq_false_of_ne h2
            have b3 : (s == ascii "testnet4") = false := beq_false_of_ne h3
            have b4 : (s == ascii "signet") = false := beq_false_of_ne h4
            have b5 : (s == ascii "regtest") = false := beq_false_of_ne h5
            simp [h1, h2, h3, h4, h5, b1, b2, b3, b4, b5]

theorem mem_getUnrecognizedSections_iff_chainTypeFromBytes_none (mgr : ArgsManager) (si : SectionInfo) :
    si ∈ mgr.getUnrecognizedSections ↔
      si ∈ mgr.configSections ∧ chainTypeFromBytes si.name = none := by
  rw [mem_getUnrecognizedSections_iff, mem_recognizedSections_iff_chainTypeFromBytes]
  cases chainTypeFromBytes si.name <;> simp

theorem getUnrecognizedSections_excludes_known (mgr : ArgsManager) (c : ChainType) (si : SectionInfo)
    (hname : si.name = chainTypeToBytes c) :
    si ∉ mgr.getUnrecognizedSections := by
  rw [mem_getUnrecognizedSections_iff]
  intro ⟨_, hnot⟩
  apply hnot
  rw [hname]
  cases c <;> simp [ArgsManager.recognizedSections]

theorem getUnrecognizedSections_empty_of_all_known (mgr : ArgsManager)
    (hall : ∀ si ∈ mgr.configSections, ∃ c : ChainType, si.name = chainTypeToBytes c) :
    mgr.getUnrecognizedSections = [] := by
  cases h : mgr.getUnrecognizedSections with
  | nil => rfl
  | cons si rest =>
    exfalso
    have hmem : si ∈ mgr.getUnrecognizedSections := by rw [h]; exact List.mem_cons_self ..
    have hsec : si ∈ mgr.configSections := ((mem_getUnrecognizedSections_iff mgr si).mp hmem).1
    obtain ⟨c, hc⟩ := hall si hsec
    exact getUnrecognizedSections_excludes_known mgr c si hc hmem

theorem getUnrecognizedSections_detects_unknown (mgr : ArgsManager) (si : SectionInfo)
    (hmem : si ∈ mgr.configSections) (hunk : chainTypeFromBytes si.name = none) :
    si ∈ mgr.getUnrecognizedSections :=
  (mem_getUnrecognizedSections_iff_chainTypeFromBytes_none mgr si).mpr ⟨hmem, hunk⟩

theorem getChainArg_default_is_main_universal (mgr : ArgsManager)
    (hchain : mgr.getArg (ascii "-chain") = none)
    (hreg : mgr.getNetFlag (ascii "-regtest") = false)
    (hsig : mgr.getNetFlag (ascii "-signet") = false)
    (htest : mgr.getNetFlag (ascii "-testnet") = false)
    (htest4 : mgr.getNetFlag (ascii "-testnet4") = false) :
    mgr.getChainArg = .known .main ∧
    mgr.getChainType = some .main ∧
    mgr.getChainTypeString = some (ascii "main") := by
  have harg : mgr.getChainArg = .known .main := by
    unfold ArgsManager.getChainArg
    simp [hchain, hreg, hsig, htest, htest4]
  simp [ArgsManager.getChainType, ArgsManager.getChainTypeString, harg, chainTypeToBytes]

theorem getChainArg_conflict_regtest_testnet (mgr : ArgsManager)
    (hreg : mgr.getNetFlag (ascii "-regtest") = true)
    (htest : mgr.getNetFlag (ascii "-testnet") = true) :
    mgr.getChainArg = .conflict ∧
    mgr.getChainType = none ∧
    mgr.getChainTypeString = none := by
  have harg : mgr.getChainArg = .conflict := by
    unfold ArgsManager.getChainArg
    rw [hreg, htest]
    have hgt :
        (if (mgr.getArg (ascii "-chain")).isSome then 1 else 0) + 1 +
        (if mgr.getNetFlag (ascii "-signet") then 1 else 0) + 1 +
        (if mgr.getNetFlag (ascii "-testnet4") then 1 else 0) > 1 := by omega
    simp [hgt]
  simp [ArgsManager.getChainType, ArgsManager.getChainTypeString, harg]

theorem getChainArg_conflict_chain_and_signet (mgr : ArgsManager) (ch : Bytes)
    (hchain : mgr.getArg (ascii "-chain") = some ch)
    (hsig : mgr.getNetFlag (ascii "-signet") = true) :
    mgr.getChainArg = .conflict ∧
    mgr.getChainType = none ∧
    mgr.getChainTypeString = none := by
  have harg : mgr.getChainArg = .conflict := by
    unfold ArgsManager.getChainArg
    rw [hchain, hsig]
    have hgt :
        1 + (if mgr.getNetFlag (ascii "-regtest") then 1 else 0) + 1 +
        (if mgr.getNetFlag (ascii "-testnet") then 1 else 0) +
        (if mgr.getNetFlag (ascii "-testnet4") then 1 else 0) > 1 := by omega
    simp [hgt]
  simp [ArgsManager.getChainType, ArgsManager.getChainTypeString, harg]

theorem getChainArg_unknown_chain_string (mgr : ArgsManager) (ch : Bytes)
    (hchain : mgr.getArg (ascii "-chain") = some ch)
    (hunk : chainTypeFromBytes ch = none)
    (hreg : mgr.getNetFlag (ascii "-regtest") = false)
    (hsig : mgr.getNetFlag (ascii "-signet") = false)
    (htest : mgr.getNetFlag (ascii "-testnet") = false)
    (htest4 : mgr.getNetFlag (ascii "-testnet4") = false) :
    mgr.getChainArg = .unknown ch ∧
    mgr.getChainType = none ∧
    mgr.getChainTypeString = some ch := by
  have harg : mgr.getChainArg = .unknown ch := by
    unfold ArgsManager.getChainArg
    simp [hchain, hunk, hreg, hsig, htest, htest4]
  simp [ArgsManager.getChainType, ArgsManager.getChainTypeString, harg]

theorem getChainArg_regtest_only (mgr : ArgsManager)
    (hchain : mgr.getArg (ascii "-chain") = none)
    (hreg : mgr.getNetFlag (ascii "-regtest") = true)
    (hsig : mgr.getNetFlag (ascii "-signet") = false)
    (htest : mgr.getNetFlag (ascii "-testnet") = false)
    (htest4 : mgr.getNetFlag (ascii "-testnet4") = false) :
    mgr.getChainArg = .known .regtest ∧
    mgr.getChainType = some .regtest ∧
    mgr.getChainTypeString = some (ascii "regtest") := by
  have harg : mgr.getChainArg = .known .regtest := by
    unfold ArgsManager.getChainArg
    simp [hchain, hreg, hsig, htest, htest4]
  simp [ArgsManager.getChainType, ArgsManager.getChainTypeString, harg, chainTypeToBytes]

theorem addArg_sets_getArgFlags (mgr : ArgsManager) (name : Bytes) (flags : UInt32)
    (hnoeq : findFirstByte 0x3d name = none) :
    (mgr.addArg name flags).getArgFlags name = some flags := by
  unfold ArgsManager.addArg ArgsManager.getArgFlags
  simp [hnoeq, assocFind_set_same]

theorem setDefaultFlags_fallback (mgr : ArgsManager) (name : Bytes) (f : Option UInt32)
    (habsent : assocFind name mgr.availableArgs = none) :
    (mgr.setDefaultFlags f).getArgFlags name = f := by
  unfold ArgsManager.setDefaultFlags ArgsManager.getArgFlags
  simp [habsent]

theorem getArgDefault_unset (mgr : ArgsManager) (arg default : Bytes)
    (h : mgr.getArg arg = none) :
    mgr.getArgDefault arg default = default := by
  simp [ArgsManager.getArgDefault, h]

theorem getIntArgDefault_unset (mgr : ArgsManager) (arg : Bytes) (default : Int)
    (h : mgr.getIntArg arg = none) :
    mgr.getIntArgDefault arg default = default := by
  simp [ArgsManager.getIntArgDefault, h]

theorem getBoolArgDefault_unset (mgr : ArgsManager) (arg : Bytes) (default : Bool)
    (h : mgr.getBoolArg arg = none) :
    mgr.getBoolArgDefault arg default = default := by
  simp [ArgsManager.getBoolArgDefault, h]

end ArgsProofs
