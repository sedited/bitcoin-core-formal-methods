import ClusterLinearize.Sfl

namespace ClusterLinearize

inductive Conn (E : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (x : Nat) : Conn E x x
  | fwd {x y z : Nat} : Conn E x y → E y z → Conn E x z
  | bwd {x y z : Nat} : Conn E x y → E z y → Conn E x z

def edgeMinus (E : Nat → Nat → Prop) (p c : Nat) : Nat → Nat → Prop :=
  fun a b => E a b ∧ ¬(a = p ∧ b = c)

def edgePlus (E : Nat → Nat → Prop) (p c : Nat) : Nat → Nat → Prop :=
  fun a b => E a b ∨ (a = p ∧ b = c)

def Forest (E : Nat → Nat → Prop) : Prop :=
  ∀ p c, E p c → ¬Conn (edgeMinus E p c) p c

theorem sfwConn_trans {E : Nat → Nat → Prop} {x y z : Nat} (h1 : Conn E x y) (h2 : Conn E y z) :
    Conn E x z := by
  induction h2 with
  | refl => exact h1
  | fwd _ e ih => exact Conn.fwd ih e
  | bwd _ e ih => exact Conn.bwd ih e

theorem Conn.edge {E : Nat → Nat → Prop} {a b : Nat} (h : E a b) : Conn E a b := by
  exact Conn.fwd (Conn.refl a) h

theorem Conn.symm {E : Nat → Nat → Prop} {x y : Nat} (h : Conn E x y) : Conn E y x := by
  induction h with
  | refl => exact Conn.refl _
  | fwd _ e ih => exact sfwConn_trans (Conn.bwd (Conn.refl _) e) ih
  | bwd _ e ih => exact sfwConn_trans (Conn.fwd (Conn.refl _) e) ih

theorem Conn.trans {E : Nat → Nat → Prop} {x y z : Nat} (h1 : Conn E x y) (h2 : Conn E y z) :
    Conn E x z := by
  exact sfwConn_trans h1 h2

theorem Conn.mono {E E' : Nat → Nat → Prop} (hE : ∀ a b, E a b → E' a b) {x y : Nat}
    (h : Conn E x y) : Conn E' x y := by
  induction h with
  | refl => exact Conn.refl _
  | fwd _ e ih => exact Conn.fwd ih (hE _ _ e)
  | bwd _ e ih => exact Conn.bwd ih (hE _ _ e)

theorem conn_edgePlus_iff (E : Nat → Nat → Prop) (u v x y : Nat) :
    Conn (edgePlus E u v) x y ↔
      Conn E x y ∨ (Conn E x u ∧ Conn E v y) ∨ (Conn E x v ∧ Conn E u y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Conn.refl _)
    | @fwd y z _ e ih =>
      rcases e with e | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Conn.fwd h e)
        · exact Or.inr (Or.inl ⟨h1, Conn.fwd h2 e⟩)
        · exact Or.inr (Or.inr ⟨h1, Conn.fwd h2 e⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h, Conn.refl _⟩)
        · exact Or.inr (Or.inl ⟨h1, Conn.refl _⟩)
        · exact Or.inl h1
    | @bwd y z _ e ih =>
      rcases e with e | ⟨rfl, rfl⟩
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Conn.bwd h e)
        · exact Or.inr (Or.inl ⟨h1, Conn.bwd h2 e⟩)
        · exact Or.inr (Or.inr ⟨h1, Conn.bwd h2 e⟩)
      · rcases ih with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr (Or.inr ⟨h, Conn.refl _⟩)
        · exact Or.inl h1
        · exact Or.inr (Or.inr ⟨h1, Conn.refl _⟩)
  · have hm : ∀ a b, E a b → edgePlus E u v a b := fun a b h => Or.inl h
    have huv : Conn (edgePlus E u v) u v := Conn.edge (Or.inr ⟨rfl, rfl⟩)
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Conn.mono hm h
    · exact Conn.trans (Conn.trans (Conn.mono hm h1) huv) (Conn.mono hm h2)
    · exact Conn.trans (Conn.trans (Conn.mono hm h1) huv.symm) (Conn.mono hm h2)

theorem conn_edgeMinus_of_not_conn (E : Nat → Nat → Prop) (p c x y : Nat)
    (hx : ¬Conn E x p) : Conn (edgeMinus E p c) x y ↔ Conn E x y := by
  constructor
  · exact Conn.mono (fun a b h => h.1)
  · intro h
    induction h with
    | refl => exact Conn.refl _
    | @fwd y z h0 e ih =>
      refine Conn.fwd ih ⟨e, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hx h0
    | @bwd y z h0 e ih =>
      refine Conn.bwd ih ⟨e, ?_⟩
      rintro ⟨rfl, rfl⟩
      exact hx (Conn.bwd h0 e)

theorem forest_mono {E E' : Nat → Nat → Prop} (hF : Forest E) (hE : ∀ a b, E' a b → E a b) :
    Forest E' := by
  intro p c h hc
  exact hF p c (hE p c h) (Conn.mono (fun a b h' => ⟨hE a b h'.1, h'.2⟩) hc)

theorem forest_edgePlus {E : Nat → Nat → Prop} (hF : Forest E) {p c : Nat} (hpc : ¬Conn E p c) :
    Forest (edgePlus E p c) := by
  intro a b hab hc
  by_cases hq : a = p ∧ b = c
  · obtain ⟨rfl, rfl⟩ := hq
    apply hpc
    refine Conn.mono ?_ hc
    rintro x y ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · have hab' : E a b := by
      rcases hab with h | h
      · exact h
      · exact absurd h hq
    have hc' : Conn (edgePlus (edgeMinus E a b) p c) a b := by
      refine Conn.mono ?_ hc
      rintro x y ⟨h1 | h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr h1
    have hm : ∀ x y, edgeMinus E a b x y → E x y := fun x y h => h.1
    rcases (conn_edgePlus_iff _ _ _ _ _).1 hc' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hF a b hab' h
    · exact hpc (Conn.trans (Conn.trans (Conn.mono hm h1).symm (Conn.edge hab')) (Conn.mono hm h2).symm)
    · exact hpc (Conn.trans (Conn.trans (Conn.mono hm h2) (Conn.edge hab').symm) (Conn.mono hm h1))

theorem sfwConn_congr {E E' : Nat → Nat → Prop} (h : ∀ a b, E a b ↔ E' a b) {x y : Nat} :
    Conn E x y ↔ Conn E' x y :=
  ⟨Conn.mono (fun a b hab => (h a b).1 hab), Conn.mono (fun a b hab => (h a b).2 hab)⟩

theorem sfw_plus_minus {E : Nat → Nat → Prop} {p c : Nat} (he : E p c) (a b : Nat) :
    edgePlus (edgeMinus E p c) p c a b ↔ E a b := by
  constructor
  · rintro (⟨h, _⟩ | ⟨rfl, rfl⟩)
    · exact h
    · exact he
  · intro h
    by_cases hq : a = p ∧ b = c
    · exact Or.inr hq
    · exact Or.inl ⟨h, hq⟩

theorem sfw_minus_congr {E E' : Nat → Nat → Prop} (h : ∀ a b, E a b ↔ E' a b) (p c a b : Nat) :
    edgeMinus E p c a b ↔ edgeMinus E' p c a b :=
  ⟨fun ⟨h1, h2⟩ => ⟨(h a b).1 h1, h2⟩, fun ⟨h1, h2⟩ => ⟨(h a b).2 h1, h2⟩⟩

theorem sfw_minus_plus_comm {E : Nat → Nat → Prop} {p c p' c' : Nat} (hne : ¬(p' = p ∧ c' = c))
    (a b : Nat) : edgeMinus (edgePlus E p c) p' c' a b ↔ edgePlus (edgeMinus E p' c') p c a b := by
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl⟩)
    · exact ⟨Or.inl h1, h2⟩
    · refine ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
      rintro ⟨h1, h2⟩
      exact hne ⟨h1.symm, h2.symm⟩

theorem forest_split {E : Nat → Nat → Prop} (_hF : Forest E) {p c : Nat} (he : E p c) (x y : Nat) :
    Conn E x y ↔
      Conn (edgeMinus E p c) x y ∨
      (Conn (edgeMinus E p c) x p ∧ Conn (edgeMinus E p c) c y) ∨
      (Conn (edgeMinus E p c) x c ∧ Conn (edgeMinus E p c) p y) := by
  exact (sfwConn_congr (sfw_plus_minus he)).symm.trans (conn_edgePlus_iff _ _ _ _ _)

theorem forest_split_disjoint {E : Nat → Nat → Prop} (hF : Forest E) {p c : Nat} (he : E p c)
    (y : Nat) (h1 : Conn (edgeMinus E p c) p y) (h2 : Conn (edgeMinus E p c) c y) : False := by
  exact hF p c he (Conn.trans h1 h2.symm)

theorem top_after_activate_left {E : Nat → Nat → Prop} (_hF : Forest E) {p c p' c' : Nat}
    (hpc : ¬Conn E p c) (he' : E p' c') (hcomp : Conn E p p') (y : Nat) :
    Conn (edgeMinus (edgePlus E p c) p' c') p' y ↔
      Conn (edgeMinus E p' c') p' y ∨ (Conn (edgeMinus E p' c') p' p ∧ Conn E c y) := by
  have hne : ¬(p' = p ∧ c' = c) := by
    rintro ⟨rfl, rfl⟩
    exact hpc (Conn.edge he')
  have hm : ∀ a b, edgeMinus E p' c' a b → E a b := fun a b h => h.1
  rw [sfwConn_congr (sfw_minus_plus_comm hne), conn_edgePlus_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1, Conn.mono hm h2⟩
    · exact absurd (Conn.trans hcomp (Conn.mono hm h1)) hpc
  · have hx : ¬Conn E c p' := fun h => hpc (Conn.trans hcomp h.symm)
    rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h1, (conn_edgeMinus_of_not_conn E p' c' c y hx).2 h2⟩)

theorem top_after_activate_right {E : Nat → Nat → Prop} (_hF : Forest E) {p c p' c' : Nat}
    (hpc : ¬Conn E p c) (he' : E p' c') (hcomp : Conn E c p') (y : Nat) :
    Conn (edgeMinus (edgePlus E p c) p' c') p' y ↔
      Conn (edgeMinus E p' c') p' y ∨ (Conn (edgeMinus E p' c') p' c ∧ Conn E p y) := by
  have hne : ¬(p' = p ∧ c' = c) := by
    rintro ⟨rfl, rfl⟩
    exact hpc (Conn.edge he')
  have hm : ∀ a b, edgeMinus E p' c' a b → E a b := fun a b h => h.1
  rw [sfwConn_congr (sfw_minus_plus_comm hne), conn_edgePlus_iff]
  constructor
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact absurd (Conn.trans hcomp (Conn.mono hm h1)).symm hpc
    · exact Or.inr ⟨h1, Conn.mono hm h2⟩
  · have hx : ¬Conn E p p' := fun h => hpc (Conn.trans h hcomp.symm)
    rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h1, (conn_edgeMinus_of_not_conn E p' c' p y hx).2 h2⟩)

theorem top_after_deactivate_top {E : Nat → Nat → Prop} (hF : Forest E) {p c p' c' : Nat}
    (he : E p c) (he' : E p' c') (hne : ¬(p' = p ∧ c' = c))
    (hcomp : Conn (edgeMinus E p c) p p') (y : Nat) :
    Conn (edgeMinus (edgeMinus E p c) p' c') p' y ↔
      Conn (edgeMinus E p' c') p' y ∧
        ¬(Conn (edgeMinus E p' c') p' p ∧ Conn (edgeMinus E p c) c y) := by
  have hF0 : Forest (edgeMinus E p c) := forest_mono hF (fun a b h => h.1)
  have he0 : edgeMinus E p c p' c' := ⟨he', hne⟩
  have key := top_after_activate_left hF0 (hF p c he) he0 hcomp y
  rw [sfwConn_congr (sfw_minus_congr (sfw_plus_minus he) p' c')] at key
  constructor
  · intro hB
    refine ⟨key.2 (Or.inl hB), ?_⟩
    rintro ⟨_, h2⟩
    have : Conn (edgeMinus E p c) p' y := Conn.mono (fun a b h => h.1) hB
    exact forest_split_disjoint hF he y (Conn.trans hcomp this) h2
  · rintro ⟨hA, hn⟩
    rcases key.1 hA with h | ⟨h1, h2⟩
    · exact h
    · exact absurd ⟨Conn.mono (fun a b h => ⟨h.1.1, h.2⟩) h1, h2⟩ hn

theorem top_after_deactivate_bottom {E : Nat → Nat → Prop} (hF : Forest E) {p c p' c' : Nat}
    (he : E p c) (he' : E p' c') (hne : ¬(p' = p ∧ c' = c))
    (hcomp : Conn (edgeMinus E p c) c p') (y : Nat) :
    Conn (edgeMinus (edgeMinus E p c) p' c') p' y ↔
      Conn (edgeMinus E p' c') p' y ∧
        ¬(Conn (edgeMinus E p' c') p' c ∧ Conn (edgeMinus E p c) p y) := by
  have hF0 : Forest (edgeMinus E p c) := forest_mono hF (fun a b h => h.1)
  have he0 : edgeMinus E p c p' c' := ⟨he', hne⟩
  have key := top_after_activate_right hF0 (hF p c he) he0 hcomp y
  rw [sfwConn_congr (sfw_minus_congr (sfw_plus_minus he) p' c')] at key
  constructor
  · intro hB
    refine ⟨key.2 (Or.inl hB), ?_⟩
    rintro ⟨_, h2⟩
    have : Conn (edgeMinus E p c) p' y := Conn.mono (fun a b h => h.1) hB
    exact forest_split_disjoint hF he y h2 (Conn.trans hcomp this)
  · rintro ⟨hA, hn⟩
    rcases key.1 hA with h | ⟨h1, h2⟩
    · exact h
    · exact absurd ⟨Conn.mono (fun a b h => ⟨h.1.1, h.2⟩) h1, h2⟩ hn

open Classical in
noncomputable def wsum (U : List Nat) (P : Nat → Prop) (w : Nat → Int) : Int :=
  ((U.filter (fun y => decide (P y))).map w).sum

open Classical in
noncomputable def sfwInd (P : Prop) : Int := if P then 1 else 0

theorem sfwInd_pos {P : Prop} (h : P) : sfwInd P = 1 := by simp [sfwInd, h]

theorem sfwInd_neg {P : Prop} (h : ¬P) : sfwInd P = 0 := by simp [sfwInd, h]

theorem sfwInd_nonneg (P : Prop) : 0 ≤ sfwInd P := by
  by_cases h : P
  · rw [sfwInd_pos h]; omega
  · rw [sfwInd_neg h]; omega

theorem sfwInd_congr {P Q : Prop} (h : P ↔ Q) : sfwInd P = sfwInd Q := by
  rw [propext h]

theorem sfwInd_or2 {P A B : Prop} (h : P ↔ A ∨ B) (hAB : ¬(A ∧ B)) :
    sfwInd P = sfwInd A + sfwInd B := by
  by_cases hA : A
  · have hB : ¬B := fun hB => hAB ⟨hA, hB⟩
    rw [sfwInd_pos (h.2 (Or.inl hA)), sfwInd_pos hA, sfwInd_neg hB]; omega
  · by_cases hB : B
    · rw [sfwInd_pos (h.2 (Or.inr hB)), sfwInd_neg hA, sfwInd_pos hB]; omega
    · have hP : ¬P := fun hP => by rcases h.1 hP with h' | h' <;> contradiction
      rw [sfwInd_neg hP, sfwInd_neg hA, sfwInd_neg hB]; omega

theorem sfwInd_or3 {P A B C : Prop} (h : P ↔ A ∨ B ∨ C) (hAB : ¬(A ∧ B)) (hAC : ¬(A ∧ C))
    (hBC : ¬(B ∧ C)) : sfwInd P = sfwInd A + sfwInd B + sfwInd C := by
  have h1 : sfwInd P = sfwInd A + sfwInd (B ∨ C) :=
    sfwInd_or2 h (fun ⟨hA, hBC'⟩ => by rcases hBC' with hB | hC; exact hAB ⟨hA, hB⟩; exact hAC ⟨hA, hC⟩)
  have h2 : sfwInd (B ∨ C) = sfwInd B + sfwInd C := sfwInd_or2 Iff.rfl hBC
  omega

theorem sfwSum_add (L : List Nat) (f g : Nat → Int) :
    (L.map (fun a => f a + g a)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

theorem sfwSum_mul (L : List Nat) (k : Int) (f : Nat → Int) :
    (L.map (fun a => k * f a)).sum = k * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem sfwSum_congr (L : List Nat) {f g : Nat → Int} (h : ∀ a ∈ L, f a = g a) :
    (L.map f).sum = (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

theorem sfwSum_zero (L : List Nat) {f : Nat → Int} (h : ∀ a ∈ L, f a = 0) :
    (L.map f).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (List.mem_cons_self ..), ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rfl

theorem sfwSum_nonpos (L : List Nat) {f : Nat → Int} (h : ∀ a ∈ L, f a ≤ 0) :
    (L.map f).sum ≤ 0 := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

theorem sfwSum_nonneg (L : List Nat) {f : Nat → Int} (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    omega

theorem sfwSum_swap (L M : List Nat) (F : Nat → Nat → Int) :
    (L.map fun a => (M.map fun b => F a b).sum).sum =
      (M.map fun b => (L.map fun a => F a b).sum).sum := by
  induction L with
  | nil => simp only [List.map_nil, List.sum_nil]; exact (sfwSum_zero M (fun _ _ => rfl)).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sfwSum_add M (fun b => F x b) (fun b => (xs.map fun a => F a b).sum)).symm

theorem sfwSum_ind_eq (L : List Nat) (hL : L.Nodup) (c : Nat) :
    (L.map fun b => sfwInd (b = c)).sum = sfwInd (c ∈ L) := by
  induction L with
  | nil => simp [sfwInd]
  | cons x xs ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons]
    by_cases hx : x = c
    · subst hx
      rw [sfwInd_pos rfl, sfwInd_pos (List.mem_cons_self ..),
        sfwSum_zero xs (fun b hb => sfwInd_neg (fun h => hL.1 (by subst h; exact hb)))]
      rfl
    · rw [sfwInd_neg hx, ih hL.2]
      have : c ∈ xs ↔ c ∈ x :: xs := by
        rw [List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (h | h)
          · exact absurd h.symm hx
          · exact h
      rw [sfwInd_congr this]; omega

noncomputable def sfwD (U : List Nat) (F : Nat → Nat → Int) : Int :=
  (U.map fun a => (U.map fun b => F a b).sum).sum

theorem sfwD_congr (U : List Nat) {F G : Nat → Nat → Int} (h : ∀ a b, F a b = G a b) :
    sfwD U F = sfwD U G := by
  unfold sfwD
  exact sfwSum_congr U (fun a _ => sfwSum_congr U (fun b _ => h a b))

theorem sfwD_add3 (U : List Nat) (F G H : Nat → Nat → Int) :
    sfwD U (fun a b => F a b + G a b + H a b) = sfwD U F + sfwD U G + sfwD U H := by
  unfold sfwD
  rw [sfwSum_congr U (fun a _ => (sfwSum_add U (fun b => F a b + G a b) (fun b => H a b)).trans
    (congrArg (· + _) (sfwSum_add U (fun b => F a b) (fun b => G a b))))]
  rw [sfwSum_add, sfwSum_add]

theorem sfwD_add (U : List Nat) (F G : Nat → Nat → Int) :
    sfwD U (fun a b => F a b + G a b) = sfwD U F + sfwD U G := by
  have := sfwD_add3 U F G (fun _ _ => 0)
  have h0 : sfwD U (fun _ _ => (0 : Int)) = 0 := by
    unfold sfwD
    exact sfwSum_zero U (fun _ _ => sfwSum_zero U (fun _ _ => rfl))
  rw [h0, Int.add_zero] at this
  rw [← this]
  exact sfwD_congr U (fun a b => (Int.add_zero _).symm)

theorem sfwD_zero (U : List Nat) {F : Nat → Nat → Int} (h : ∀ a b, F a b = 0) : sfwD U F = 0 := by
  unfold sfwD
  exact sfwSum_zero U (fun a _ => sfwSum_zero U (fun b _ => h a b))

theorem sfwD_nonneg (U : List Nat) {F : Nat → Nat → Int} (h : ∀ a b, 0 ≤ F a b) : 0 ≤ sfwD U F := by
  unfold sfwD
  exact sfwSum_nonneg U (fun a _ => sfwSum_nonneg U (fun b _ => h a b))

theorem sfwD_nonpos (U : List Nat) {F : Nat → Nat → Int} (h : ∀ a b, F a b ≤ 0) : sfwD U F ≤ 0 := by
  unfold sfwD
  exact sfwSum_nonpos U (fun a _ => sfwSum_nonpos U (fun b _ => h a b))

theorem sfwD_pair (U : List Nat) (hU : U.Nodup) {p c : Nat} (hp : p ∈ U) (hc : c ∈ U) (Q : Prop) :
    sfwD U (fun a b => sfwInd (a = p ∧ b = c ∧ Q)) = sfwInd Q := by
  by_cases hQ : Q
  · rw [sfwInd_pos hQ]
    have h1 : ∀ a b, sfwInd (a = p ∧ b = c ∧ Q) = sfwInd (a = p) * sfwInd (b = c) := by
      intro a b
      by_cases ha : a = p
      · by_cases hb : b = c
        · rw [sfwInd_pos ⟨ha, hb, hQ⟩, sfwInd_pos ha, sfwInd_pos hb]; rfl
        · rw [sfwInd_neg (fun h => hb h.2.1), sfwInd_neg hb, Int.mul_zero]
      · rw [sfwInd_neg (fun h => ha h.1), sfwInd_neg ha, Int.zero_mul]
    rw [sfwD_congr U h1]
    unfold sfwD
    rw [sfwSum_congr U (fun a _ => (sfwSum_mul U (sfwInd (a = p)) (fun b => sfwInd (b = c))))]
    rw [sfwSum_congr U (fun a _ => congrArg (sfwInd (a = p) * ·) (sfwSum_ind_eq U hU c))]
    rw [sfwInd_pos hc]
    simp only [Int.mul_one]
    rw [sfwSum_ind_eq U hU p, sfwInd_pos hp]
  · rw [sfwInd_neg hQ]
    exact sfwD_zero U (fun a b => sfwInd_neg (fun h => hQ h.2.2))

theorem sfw_wsum_eq (U : List Nat) (P : Nat → Prop) (w : Nat → Int) :
    wsum U P w = (U.map fun y => sfwInd (P y) * w y).sum := by
  unfold wsum
  induction U with
  | nil => simp
  | cons x xs ih =>
    by_cases h : P x
    · rw [List.filter_cons_of_pos (by simp [h]), List.map_cons, List.sum_cons, List.map_cons,
        List.sum_cons, ih, sfwInd_pos h, Int.one_mul]
    · rw [List.filter_cons_of_neg (by simp [h]), List.map_cons, List.sum_cons, ih, sfwInd_neg h,
        Int.zero_mul, Int.zero_add]

def sfwCross (E : Nat → Nat → Prop) (r : Nat) (S : Nat → Prop) (a b : Nat) : Prop :=
  E a b ∧ Conn E r a ∧ S a ∧ ¬S b

noncomputable def sfwF (U : List Nat) (E : Nat → Nat → Prop) (r : Nat) (S : Nat → Prop) (x : Nat) :
    Int :=
  sfwD U (fun a b => sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a x))

theorem sfw_topE_left {E : Nat → Nat → Prop} (hF : Forest E) {p c a b : Nat} (he : E p c)
    (h0 : edgeMinus E p c a b) (hpa : Conn (edgeMinus E p c) p a) (y : Nat) :
    Conn (edgeMinus E a b) a y ↔
      Conn (edgeMinus (edgeMinus E p c) a b) a y ∨
        (Conn (edgeMinus (edgeMinus E p c) a b) a p ∧ Conn (edgeMinus E p c) c y) := by
  have key := top_after_activate_left (forest_mono hF (fun a b h => h.1)) (hF p c he) h0 hpa y
  rw [sfwConn_congr (sfw_minus_congr (sfw_plus_minus he) a b)] at key
  exact key

theorem sfw_topE_right {E : Nat → Nat → Prop} (hF : Forest E) {p c a b : Nat} (he : E p c)
    (h0 : edgeMinus E p c a b) (hca : Conn (edgeMinus E p c) c a) (y : Nat) :
    Conn (edgeMinus E a b) a y ↔
      Conn (edgeMinus (edgeMinus E p c) a b) a y ∨
        (Conn (edgeMinus (edgeMinus E p c) a b) a c ∧ Conn (edgeMinus E p c) p y) := by
  have key := top_after_activate_right (forest_mono hF (fun a b h => h.1)) (hF p c he) h0 hca y
  rw [sfwConn_congr (sfw_minus_congr (sfw_plus_minus he) a b)] at key
  exact key

theorem sfw_side {E : Nat → Nat → Prop} (hF : Forest E) {p c a : Nat} (he : E p c)
    (hpa : Conn E p a) : Conn (edgeMinus E p c) p a ∨ Conn (edgeMinus E p c) c a := by
  rcases (forest_split hF he p a).1 hpa with h | ⟨_, h⟩ | ⟨h1, _⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd h1 (hF p c he)

theorem sfw_point_top {E : Nat → Nat → Prop} (hF : Forest E) {p c r x : Nat} {S : Nat → Prop}
    (he : E p c) (hrp : Conn E r p) (hxt : Conn (edgeMinus E p c) p x) (a b : Nat) :
    sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a x) =
      sfwInd (sfwCross (edgeMinus E p c) p (fun y => S y ∧ Conn (edgeMinus E p c) p y) a b ∧
          Conn (edgeMinus (edgeMinus E p c) a b) a x) +
        sfwInd (sfwCross (edgeMinus E p c) c (fun y => S y ∧ Conn (edgeMinus E p c) c y) a b ∧
          Conn (edgeMinus (edgeMinus E p c) a b) a c) +
        sfwInd (a = p ∧ b = c ∧ (S p ∧ ¬S c)) := by
  have hm : ∀ u v, edgeMinus E p c u v → E u v := fun u v h => h.1
  apply sfwInd_or3
  · constructor
    · rintro ⟨⟨hab, hra, hSa, hSb⟩, htop⟩
      by_cases hq : a = p ∧ b = c
      · obtain ⟨rfl, rfl⟩ := hq
        exact Or.inr (Or.inr ⟨rfl, rfl, hSa, hSb⟩)
      have h0 : edgeMinus E p c a b := ⟨hab, hq⟩
      rcases sfw_side hF he (Conn.trans hrp.symm hra) with h | h
      · rcases (sfw_topE_left hF he h0 h x).1 htop with h' | ⟨_, h'⟩
        · exact Or.inl ⟨⟨h0, h, ⟨hSa, h⟩, fun hh => hSb hh.1⟩, h'⟩
        · exact absurd h' (fun h' => forest_split_disjoint hF he x hxt h')
      · rcases (sfw_topE_right hF he h0 h x).1 htop with h' | ⟨h', _⟩
        · exact absurd (Conn.trans h (Conn.mono (fun u v h => h.1) h'))
            (fun h' => forest_split_disjoint hF he x hxt h')
        · exact Or.inr (Or.inl ⟨⟨h0, h, ⟨hSa, h⟩, fun hh => hSb hh.1⟩, h'⟩)
    · rintro (⟨⟨h0, hpa, ⟨hSa, _⟩, hSb⟩, htop⟩ | ⟨⟨h0, hca, ⟨hSa, _⟩, hSb⟩, htop⟩ |
        ⟨rfl, rfl, hSp, hSc⟩)
      · exact ⟨⟨h0.1, Conn.trans hrp (Conn.mono hm hpa), hSa, fun hh => hSb ⟨hh, Conn.fwd hpa h0⟩⟩,
          (sfw_topE_left hF he h0 hpa x).2 (Or.inl htop)⟩
      · exact ⟨⟨h0.1, Conn.trans (Conn.fwd hrp he) (Conn.mono hm hca), hSa,
          fun hh => hSb ⟨hh, Conn.fwd hca h0⟩⟩, (sfw_topE_right hF he h0 hca x).2 (Or.inr ⟨htop, hxt⟩)⟩
      · exact ⟨⟨he, hrp, hSp, hSc⟩, hxt⟩
  · rintro ⟨⟨⟨_, h1, _⟩, _⟩, ⟨⟨_, h2, _⟩, _⟩⟩
    exact forest_split_disjoint hF he a h1 h2
  · rintro ⟨⟨⟨⟨_, hq⟩, _⟩, _⟩, ⟨h1, h2, _⟩⟩
    exact hq ⟨h1, h2⟩
  · rintro ⟨⟨⟨⟨_, hq⟩, _⟩, _⟩, ⟨h1, h2, _⟩⟩
    exact hq ⟨h1, h2⟩

theorem sfw_point_bot {E : Nat → Nat → Prop} (hF : Forest E) {p c r x : Nat} {S : Nat → Prop}
    (he : E p c) (hrp : Conn E r p) (hxb : Conn (edgeMinus E p c) c x) (a b : Nat) :
    sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a x) =
      sfwInd (sfwCross (edgeMinus E p c) p (fun y => S y ∧ Conn (edgeMinus E p c) p y) a b ∧
          Conn (edgeMinus (edgeMinus E p c) a b) a p) +
        sfwInd (sfwCross (edgeMinus E p c) c (fun y => S y ∧ Conn (edgeMinus E p c) c y) a b ∧
          Conn (edgeMinus (edgeMinus E p c) a b) a x) := by
  have hm : ∀ u v, edgeMinus E p c u v → E u v := fun u v h => h.1
  apply sfwInd_or2
  · constructor
    · rintro ⟨⟨hab, hra, hSa, hSb⟩, htop⟩
      by_cases hq : a = p ∧ b = c
      · obtain ⟨rfl, rfl⟩ := hq
        exact absurd htop (fun h' => forest_split_disjoint hF he x h' hxb)
      have h0 : edgeMinus E p c a b := ⟨hab, hq⟩
      rcases sfw_side hF he (Conn.trans hrp.symm hra) with h | h
      · rcases (sfw_topE_left hF he h0 h x).1 htop with h' | ⟨h', _⟩
        · exact absurd (Conn.trans h (Conn.mono (fun u v h => h.1) h'))
            (fun h' => forest_split_disjoint hF he x h' hxb)
        · exact Or.inl ⟨⟨h0, h, ⟨hSa, h⟩, fun hh => hSb hh.1⟩, h'⟩
      · rcases (sfw_topE_right hF he h0 h x).1 htop with h' | ⟨_, h'⟩
        · exact Or.inr ⟨⟨h0, h, ⟨hSa, h⟩, fun hh => hSb hh.1⟩, h'⟩
        · exact absurd h' (fun h' => forest_split_disjoint hF he x h' hxb)
    · rintro (⟨⟨h0, hpa, ⟨hSa, _⟩, hSb⟩, htop⟩ | ⟨⟨h0, hca, ⟨hSa, _⟩, hSb⟩, htop⟩)
      · exact ⟨⟨h0.1, Conn.trans hrp (Conn.mono hm hpa), hSa, fun hh => hSb ⟨hh, Conn.fwd hpa h0⟩⟩,
          (sfw_topE_left hF he h0 hpa x).2 (Or.inr ⟨htop, hxb⟩)⟩
      · exact ⟨⟨h0.1, Conn.trans (Conn.fwd hrp he) (Conn.mono hm hca), hSa,
          fun hh => hSb ⟨hh, Conn.fwd hca h0⟩⟩, (sfw_topE_right hF he h0 hca x).2 (Or.inl htop)⟩
  · rintro ⟨⟨⟨_, h1, _⟩, _⟩, ⟨⟨_, h2, _⟩, _⟩⟩
    exact forest_split_disjoint hF he a h1 h2

theorem sfw_count_identity (U : List Nat) (hU : U.Nodup) (n : Nat) :
    ∀ E : Nat → Nat → Prop, (∀ a b, E a b → a ∈ U ∧ b ∈ U) → Forest E →
    sfwD U (fun a b => sfwInd (E a b)) < n →
    ∀ r : Nat, ∀ S : Nat → Prop, (∀ x, S x → Conn E r x) → (∀ a b, E a b → S b → S a) →
    ∃ κ : Int, ∀ x, Conn E r x → sfwF U E r S x = κ + sfwInd (S x) := by
  induction n with
  | zero =>
    intro E _ _ hn
    have := sfwD_nonneg U (fun a b => sfwInd_nonneg (E a b))
    omega
  | succ n ih =>
    intro E hEU hF hn r S hSsub hScl
    by_cases hex : ∃ p c, E p c ∧ Conn E r p
    · obtain ⟨p, c, he, hrp⟩ := hex
      have hcnt : sfwD U (fun a b => sfwInd (edgeMinus E p c a b)) + 1 =
          sfwD U (fun a b => sfwInd (E a b)) := by
        have h1 := sfwD_pair U hU (hEU p c he).1 (hEU p c he).2 True
        rw [sfwInd_pos trivial] at h1
        rw [← h1, ← sfwD_add]
        refine sfwD_congr U (fun a b => ?_)
        by_cases hq : a = p ∧ b = c
        · obtain ⟨rfl, rfl⟩ := hq
          rw [sfwInd_neg (fun h => h.2 ⟨rfl, rfl⟩), sfwInd_pos ⟨rfl, rfl, trivial⟩, sfwInd_pos he]
          rfl
        · rw [sfwInd_neg (P := a = p ∧ b = c ∧ True) (fun h => hq ⟨h.1, h.2.1⟩)]
          by_cases hab : E a b
          · rw [sfwInd_pos ⟨hab, hq⟩, sfwInd_pos hab]; rfl
          · rw [sfwInd_neg (fun h => hab h.1), sfwInd_neg hab]; rfl
      have hF0 : Forest (edgeMinus E p c) := forest_mono hF (fun a b h => h.1)
      have hEU0 : ∀ a b, edgeMinus E p c a b → a ∈ U ∧ b ∈ U := fun a b h => hEU a b h.1
      obtain ⟨κt, hκt⟩ := ih (edgeMinus E p c) hEU0 hF0 (by omega) p
        (fun y => S y ∧ Conn (edgeMinus E p c) p y) (fun _ h => h.2)
        (fun a b hab h => ⟨hScl a b hab.1 h.1, Conn.bwd h.2 hab⟩)
      obtain ⟨κb, hκb⟩ := ih (edgeMinus E p c) hEU0 hF0 (by omega) c
        (fun y => S y ∧ Conn (edgeMinus E p c) c y) (fun _ h => h.2)
        (fun a b hab h => ⟨hScl a b hab.1 h.1, Conn.bwd h.2 hab⟩)
      have hSpc : sfwInd (S c) + sfwInd (S p ∧ ¬S c) = sfwInd (S p) := by
        by_cases hc : S c
        · rw [sfwInd_pos hc, sfwInd_neg (fun h => h.2 hc), sfwInd_pos (hScl p c he hc)]; rfl
        · rw [sfwInd_neg hc]
          by_cases hp : S p
          · rw [sfwInd_pos ⟨hp, hc⟩, sfwInd_pos hp]; rfl
          · rw [sfwInd_neg (fun h => hp h.1), sfwInd_neg hp]; rfl
      refine ⟨κt + κb + sfwInd (S p), fun x hx => ?_⟩
      rcases sfw_side hF he (Conn.trans hrp.symm hx) with hxt | hxb
      · have h1 : sfwF U E r S x = sfwF U (edgeMinus E p c) p
            (fun y => S y ∧ Conn (edgeMinus E p c) p y) x +
            sfwF U (edgeMinus E p c) c (fun y => S y ∧ Conn (edgeMinus E p c) c y) c +
            sfwInd (S p ∧ ¬S c) := by
          rw [← sfwD_pair U hU (hEU p c he).1 (hEU p c he).2 (S p ∧ ¬S c)]
          unfold sfwF
          rw [← sfwD_add3]
          exact sfwD_congr U (fun a b => sfw_point_top hF he hrp hxt a b)
        have h2 := hκt x hxt
        have h3 := hκb c (Conn.refl c)
        rw [sfwInd_congr (show (S x ∧ Conn (edgeMinus E p c) p x) ↔ S x from
          ⟨fun h => h.1, fun h => ⟨h, hxt⟩⟩)] at h2
        rw [sfwInd_congr (show (S c ∧ Conn (edgeMinus E p c) c c) ↔ S c from
          ⟨fun h => h.1, fun h => ⟨h, Conn.refl c⟩⟩)] at h3
        omega
      · have h1 : sfwF U E r S x = sfwF U (edgeMinus E p c) p
            (fun y => S y ∧ Conn (edgeMinus E p c) p y) p +
            sfwF U (edgeMinus E p c) c (fun y => S y ∧ Conn (edgeMinus E p c) c y) x := by
          unfold sfwF
          rw [← sfwD_add]
          exact sfwD_congr U (fun a b => sfw_point_bot hF he hrp hxb a b)
        have h2 := hκt p (Conn.refl p)
        have h3 := hκb x hxb
        rw [sfwInd_congr (show (S p ∧ Conn (edgeMinus E p c) p p) ↔ S p from
          ⟨fun h => h.1, fun h => ⟨h, Conn.refl p⟩⟩)] at h2
        rw [sfwInd_congr (show (S x ∧ Conn (edgeMinus E p c) c x) ↔ S x from
          ⟨fun h => h.1, fun h => ⟨h, hxb⟩⟩)] at h3
        omega
    · have hsing : ∀ x, Conn E r x → x = r := by
        intro x hx
        induction hx with
        | refl => rfl
        | @fwd y z h e _ => exact absurd ⟨y, z, e, h⟩ hex
        | @bwd y z h e _ => exact absurd ⟨z, y, e, Conn.bwd h e⟩ hex
      refine ⟨-sfwInd (S r), fun x hx => ?_⟩
      have hxr := hsing x hx
      subst hxr
      have : sfwF U E x S x = 0 :=
        sfwD_zero U (fun a b => sfwInd_neg (fun h => hex ⟨a, b, h.1.1, h.1.2.1⟩))
      omega

theorem forest_closed_excess_le
    (U : List Nat) (hU : U.Nodup)
    (E : Nat → Nat → Prop) (hEU : ∀ a b, E a b → a ∈ U ∧ b ∈ U) (hF : Forest E)
    (w : Nat → Int) (r : Nat) (_hr : r ∈ U)
    (S : Nat → Prop) (hSsub : ∀ x, S x → Conn E r x)
    (hSclosed : ∀ a b, E a b → S b → S a)
    (htops : ∀ a b, E a b → Conn E r a → wsum U (fun y => Conn (edgeMinus E a b) a y) w ≤ 0)
    (hC : wsum U (fun y => Conn E r y) w = 0) :
    wsum U S w ≤ 0 := by
  obtain ⟨κ, hκ⟩ := sfw_count_identity U hU ((sfwD U (fun a b => sfwInd (E a b))).toNat + 1) E hEU
    hF (by omega) r S hSsub hSclosed
  have hL : sfwD U (fun a b => sfwInd (sfwCross E r S a b) *
      wsum U (fun y => Conn (edgeMinus E a b) a y) w) ≤ 0 := by
    refine sfwD_nonpos U (fun a b => ?_)
    by_cases hx : sfwCross E r S a b
    · rw [sfwInd_pos hx, Int.one_mul]
      exact htops a b hx.1 hx.2.1
    · rw [sfwInd_neg hx, Int.zero_mul]
      exact Int.le_refl 0
  have hpt : ∀ a b, sfwInd (sfwCross E r S a b) * wsum U (fun y => Conn (edgeMinus E a b) a y) w =
      (U.map fun y => w y * sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a y)).sum := by
    intro a b
    rw [sfw_wsum_eq, ← sfwSum_mul]
    refine sfwSum_congr U (fun y _ => ?_)
    by_cases h1 : sfwCross E r S a b
    · by_cases h2 : Conn (edgeMinus E a b) a y
      · rw [sfwInd_pos h1, sfwInd_pos h2, sfwInd_pos ⟨h1, h2⟩, Int.one_mul, Int.one_mul,
          Int.mul_one]
      · rw [sfwInd_pos h1, sfwInd_neg h2, sfwInd_neg (fun h => h2 h.2), Int.one_mul, Int.zero_mul,
          Int.mul_zero]
    · rw [sfwInd_neg h1, sfwInd_neg (P := sfwCross E r S a b ∧ Conn (edgeMinus E a b) a y)
        (fun h => h1 h.1), Int.zero_mul, Int.mul_zero]
  rw [sfwD_congr U hpt] at hL
  unfold sfwD at hL
  rw [sfwSum_congr U (fun a _ => sfwSum_swap U U (fun b y =>
    w y * sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a y)))] at hL
  rw [sfwSum_swap U U] at hL
  have hy : ∀ y ∈ U, (U.map fun a => (U.map fun b =>
      w y * sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a y)).sum).sum =
      κ * (sfwInd (Conn E r y) * w y) + sfwInd (S y) * w y := by
    intro y _
    rw [sfwSum_congr U (fun a _ => sfwSum_mul U (w y) _), sfwSum_mul]
    have hF' : (U.map fun a => (U.map fun b =>
        sfwInd (sfwCross E r S a b ∧ Conn (edgeMinus E a b) a y)).sum).sum = sfwF U E r S y := rfl
    rw [hF']
    by_cases hT : Conn E r y
    · rw [hκ y hT, sfwInd_pos hT, Int.one_mul, Int.mul_add, Int.mul_comm (w y) κ,
        Int.mul_comm (w y)]
    · have hS : ¬S y := fun h => hT (hSsub y h)
      have h0 : sfwF U E r S y = 0 := sfwD_zero U (fun a b => sfwInd_neg (fun h =>
        hT (Conn.trans h.1.2.1 (Conn.mono (fun u v h' => h'.1) h.2))))
      rw [h0, sfwInd_neg hT, sfwInd_neg hS]
      simp
  rw [sfwSum_congr U hy, sfwSum_add, sfwSum_mul, ← sfw_wsum_eq, ← sfw_wsum_eq, hC, Int.mul_zero,
    Int.zero_add] at hL
  exact hL

end ClusterLinearize
