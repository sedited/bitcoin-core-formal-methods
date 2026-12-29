namespace CTime

inductive Ev where
  | br : Bool → Ev
  | idx : Nat → Ev
  | leak : List Nat → Ev
  | decl : List Nat → Ev
deriving DecidableEq

def TM (α : Type) : Type := Option (α × List Ev)

def TM.pure {α : Type} (a : α) : TM α := some (a, [])

def TM.bind {α β : Type} (x : TM α) (f : α → TM β) : TM β :=
  Option.bind x fun p => Option.map (fun q => (q.1, p.2 ++ q.2)) (f p.1)

instance : Monad TM where
  pure := TM.pure
  bind := TM.bind

def lift {α : Type} (x : Option α) : TM α := Option.map (fun a => (a, [])) x

def emit (e : Ev) : TM Unit := some ((), [e])

def res {α : Type} (x : TM α) : Option α := Option.map Prod.fst x

def isDecl : Ev → Bool
  | .decl _ => true
  | _ => false

def declOf (t : List Ev) : List Ev := t.filter isDecl

theorem pure_def {α : Type} (a : α) : (pure a : TM α) = some (a, []) := rfl

theorem res_bind {α β : Type} (x : TM α) (f : α → TM β) :
    res (x >>= f) = Option.bind (res x) fun a => res (f a) := by
  rcases x with _ | ⟨a, t⟩
  · rfl
  · show res (Option.map (fun q => (q.1, t ++ q.2)) (f a)) = res (f a)
    rcases f a with _ | ⟨b, u⟩ <;> rfl

theorem res_lift {α : Type} (x : Option α) : res (lift x) = x := by
  cases x <;> rfl

theorem res_emit (e : Ev) : res (emit e) = some () := rfl

theorem res_pure {α : Type} (a : α) : res (pure a : TM α) = some a := rfl

theorem res_ite {α : Type} (c : Prop) [Decidable c] (x y : TM α) :
    res (if c then x else y) = if c then res x else res y := by
  split <;> rfl

theorem tm_inj {α : Type} {a b : α × List Ev} (h : (some a : TM α) = some b) : a = b := Option.some.inj h

theorem opt_some_bind {α β : Type} (a : α) (f : α → Option β) : (some a >>= f) = f a := rfl

def Tr {α : Type} (x : TM α) (T : List Ev) : Prop := ∀ a t, x = some (a, t) → t = T

def TrQ {α : Type} (x : TM α) (T : List Ev) (Q : α → Prop) : Prop := ∀ a t, x = some (a, t) → t = T ∧ Q a

theorem tr_lift {α : Type} (x : Option α) : Tr (lift x) [] := by
  intro a t h
  cases x with
  | none => cases h
  | some v => exact (Prod.mk.inj (tm_inj h)).2.symm

theorem tr_emit (e : Ev) : Tr (emit e) [e] := by
  intro a t h
  exact (Prod.mk.inj (tm_inj h)).2.symm

theorem tr_pure {α : Type} (a : α) : Tr (pure a : TM α) [] := by
  intro b t h
  exact (Prod.mk.inj (tm_inj h)).2.symm

theorem bind_some_cases {α β : Type} (x : TM α) (f : α → TM β) (b : β) (t : List Ev)
    (h : (x >>= f) = some (b, t)) : ∃ a t1 t2, x = some (a, t1) ∧ f a = some (b, t2) ∧ t = t1 ++ t2 := by
  change Option.bind x (fun p => Option.map (fun q => (q.1, p.2 ++ q.2)) (f p.1)) = some (b, t) at h
  obtain ⟨⟨a, t1⟩, hx, hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b', t2⟩, hf, he⟩ := Option.map_eq_some_iff.mp hm
  have hh := Prod.mk.inj he
  simp only at hh
  rw [hh.1] at hf
  exact ⟨a, t1, t2, hx, hf, hh.2.symm⟩

theorem tr_bind {α β : Type} (x : TM α) (f : α → TM β) (T1 T2 : List Ev) (h1 : Tr x T1) (h2 : ∀ a, Tr (f a) T2) :
    Tr (x >>= f) (T1 ++ T2) := by
  intro b t h
  obtain ⟨a, t1, t2, hx, hf, ht⟩ := bind_some_cases x f b t h
  rw [ht, h1 a t1 hx, h2 a b t2 hf]

theorem trq_bind {α β : Type} (x : TM α) (f : α → TM β) (T1 T2 : List Ev) (Q : α → Prop) (R : β → Prop)
    (h1 : TrQ x T1 Q) (h2 : ∀ a, Q a → TrQ (f a) T2 R) : TrQ (x >>= f) (T1 ++ T2) R := by
  intro b t h
  obtain ⟨a, t1, t2, hx, hf, ht⟩ := bind_some_cases x f b t h
  obtain ⟨e1, qa⟩ := h1 a t1 hx
  obtain ⟨e2, rb⟩ := h2 a qa b t2 hf
  exact ⟨by rw [ht, e1, e2], rb⟩

theorem tr_of_trq {α : Type} (x : TM α) (T : List Ev) (Q : α → Prop) (h : TrQ x T Q) : Tr x T :=
  fun a t e => (h a t e).1

theorem trq_of_tr {α : Type} (x : TM α) (T : List Ev) (h : Tr x T) : TrQ x T (fun _ => True) :=
  fun a t e => ⟨h a t e, trivial⟩

theorem tr_ite {α : Type} (c : Prop) [Decidable c] (x y : TM α) (T1 T2 : List Ev) (h1 : Tr x T1) (h2 : Tr y T2) :
    Tr (if c then x else y) (if c then T1 else T2) := by
  split
  · exact h1
  · exact h2

theorem tr_congr {α : Type} (x : TM α) (T T' : List Ev) (h : Tr x T) (e : T = T') : Tr x T' := e ▸ h

theorem tr_bind' {α β : Type} (x : TM α) (f : α → TM β) (T1 T2 T : List Ev) (h1 : Tr x T1) (h2 : ∀ a, Tr (f a) T2)
    (e : T1 ++ T2 = T) : Tr (x >>= f) T := e ▸ tr_bind x f T1 T2 h1 h2

theorem trq_bind' {α β : Type} (x : TM α) (f : α → TM β) (T1 T2 T : List Ev) (Q : α → Prop) (R : β → Prop)
    (h1 : TrQ x T1 Q) (h2 : ∀ a, Q a → TrQ (f a) T2 R) (e : T1 ++ T2 = T) : TrQ (x >>= f) T R :=
  e ▸ trq_bind x f T1 T2 Q R h1 h2

theorem trq_pure {α : Type} (a : α) (T : List Ev) (R : α → Prop) (e : [] = T) (h : R a) : TrQ (pure a : TM α) T R := by
  intro b t hb
  have e' := Prod.mk.inj (tm_inj hb)
  exact ⟨by rw [← e'.2, ← e], by rw [← e'.1]; exact h⟩

theorem trq_lift {α : Type} (x : Option α) (R : α → Prop) (h : ∀ a, x = some a → R a) : TrQ (lift x) [] R := by
  intro b t hb
  refine ⟨tr_lift x b t hb, h b ?_⟩
  cases x with
  | none => cases hb
  | some v => exact congrArg some (Prod.mk.inj (tm_inj hb)).1

theorem lift_some {α : Type} {x : Option α} {a : α} {t : List Ev} (h : lift x = some (a, t)) : x = some a ∧ t = [] := by
  cases x with
  | none => cases h
  | some v =>
    have e := Prod.mk.inj (tm_inj h)
    exact ⟨by rw [e.1], e.2.symm⟩

theorem res_of_some {α : Type} {x : TM α} {a : α} {t : List Ev} (h : x = some (a, t)) : res x = some a := by
  rw [h]; rfl

end CTime
