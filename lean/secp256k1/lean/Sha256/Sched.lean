import Sha256.Spec

namespace Sha256

theorem words_length : ∀ l : List UInt8, (words l).length = l.length / 4
  | b0 :: b1 :: b2 :: b3 :: r => by simp only [words, List.length_cons, words_length r]; omega
  | [] => by simp [words]
  | [_] => by simp [words]
  | [_, _] => by simp [words]
  | [_, _, _] => by simp [words]

theorem words_getD : ∀ (j : Nat) (l : List UInt8), 4 * j + 3 < l.length →
    (words l).getD j 0 = be32 (l.getD (4 * j) 0) (l.getD (4 * j + 1) 0) (l.getD (4 * j + 2) 0) (l.getD (4 * j + 3) 0)
  | 0, b0 :: b1 :: b2 :: b3 :: r, _ => rfl
  | j + 1, b0 :: b1 :: b2 :: b3 :: r, h => by
    rw [words, List.getD_cons_succ, words_getD j r (by simp at h; omega)]
    simp only [show 4 * (j + 1) = 4 * j + 3 + 1 by omega, show 4 * j + 3 + 1 + 1 = 4 * j + 1 + 3 + 1 by omega,
      show 4 * j + 3 + 1 + 2 = 4 * j + 2 + 3 + 1 by omega, show 4 * j + 3 + 1 + 3 = 4 * j + 3 + 3 + 1 by omega,
      List.getD_cons_succ]
  | 0, [], h | 0, [_], h | 0, [_, _], h | 0, [_, _, _], h => by simp at h
  | _ + 1, [], h | _ + 1, [_], h | _ + 1, [_, _], h | _ + 1, [_, _, _], h => by simp at h <;> omega

theorem expand_length : ∀ (k : Nat) (w : List UInt32), (expand k w).length = k
  | 0, _ => rfl
  | k + 1, w => by simp only [expand, List.length_cons, expand_length k]

theorem schedule_length (m : List UInt32) : (schedule m).length = m.length + 48 := by
  simp only [schedule, List.length_append, expand_length]

theorem expand_shift (k : Nat) (x : UInt32) (t : List UInt32) (i : Nat) :
    (x :: t ++ expand (k + 1) (x :: t)).getD (i + 1) 0 =
      (t ++ [nextW (x :: t)] ++ expand k (t ++ [nextW (x :: t)])).getD i 0 := by
  rw [expand, List.cons_append, List.getD_cons_succ, List.tail_cons, List.append_assoc, List.singleton_append]

theorem getD_app_left (l l' : List UInt32) (n : Nat) (h : n < l.length) : (l ++ l').getD n 0 = l.getD n 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem expand_rec : ∀ (k : Nat) (w : List UInt32), w.length = 16 → ∀ j, j < k →
    (w ++ expand k w).getD (j + 16) 0 =
      sigma1 ((w ++ expand k w).getD (j + 14) 0) + (w ++ expand k w).getD (j + 9) 0 +
        sigma0 ((w ++ expand k w).getD (j + 1) 0) + (w ++ expand k w).getD j 0
  | 0, _, _, j, h => absurd h (Nat.not_lt_zero j)
  | k + 1, x :: t, hw, 0, _ => by
    have ht : t.length = 15 := by simp at hw; omega
    have hn : (t ++ [nextW (x :: t)]).getD 15 0 = nextW (x :: t) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ht]; rfl
    have h16 : (t ++ [nextW (x :: t)]).length = 16 := by simp [ht]
    rw [show (0 : Nat) + 16 = 15 + 1 from rfl, show (0 : Nat) + 14 = 13 + 1 from rfl,
      show (0 : Nat) + 9 = 8 + 1 from rfl, expand_shift, expand_shift, expand_shift, expand_shift,
      getD_app_left _ _ 15 (by omega), getD_app_left _ _ 13 (by omega), getD_app_left _ _ 8 (by omega),
      getD_app_left _ _ 0 (by omega), hn, getD_app_left t _ 13 (by omega), getD_app_left t _ 8 (by omega),
      getD_app_left t _ 0 (by omega)]
    rfl
  | k + 1, x :: t, hw, j + 1, hj => by
    have ht : (t ++ [nextW (x :: t)]).length = 16 := by simp at hw; simp; omega
    have ih := expand_rec k (t ++ [nextW (x :: t)]) ht j (by omega)
    rw [show j + 1 + 16 = (j + 16) + 1 by omega, show j + 1 + 14 = (j + 14) + 1 by omega,
      show j + 1 + 9 = (j + 9) + 1 by omega, show j + 1 + 1 = (j + 1) + 1 by omega,
      expand_shift, expand_shift, expand_shift, expand_shift, expand_shift, ih]

theorem sched_lo (m : List UInt32) (r : Nat) (h : r < m.length) : (schedule m).getD r 0 = m.getD r 0 :=
  getD_app_left _ _ r h

theorem sched_rec (m : List UInt32) (hm : m.length = 16) (r : Nat) (h : r < 48) :
    (schedule m).getD (r + 16) 0 = sigma1 ((schedule m).getD (r + 14) 0) + (schedule m).getD (r + 9) 0 +
      sigma0 ((schedule m).getD (r + 1) 0) + (schedule m).getD r 0 :=
  expand_rec 48 m hm r h

theorem zip_getD : ∀ (l1 l2 : List UInt32) (r : Nat), r < l1.length → r < l2.length →
    (l1.zip l2).getD r (0, 0) = (l1.getD r 0, l2.getD r 0)
  | a :: l1, b :: l2, 0, _, _ => rfl
  | a :: l1, b :: l2, r + 1, h1, h2 => by
    simp only [List.zip_cons_cons, List.getD_cons_succ]
    exact zip_getD l1 l2 r (by simp at h1; omega) (by simp at h2; omega)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, h => absurd h (Nat.not_lt_zero _)

theorem foldl_take_succ (f : St → UInt32 × UInt32 → St) (s : St) (P : List (UInt32 × UInt32)) (r : Nat)
    (h : r < P.length) : List.foldl f s (P.take (r + 1)) = f (List.foldl f s (P.take r)) (P.getD r (0, 0)) := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.foldl_append, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h]
  rfl

def S (p : List UInt8) : List UInt32 := schedule (words (p.take 64))

def P (p : List UInt8) : List (UInt32 × UInt32) := K.zip (S p)

theorem S_length (p : List UInt8) (hp : 64 ≤ p.length) : (S p).length = 64 := by
  simp only [S, schedule_length, words_length, List.length_take]; omega

theorem P_length (p : List UInt8) (hp : 64 ≤ p.length) : (P p).length = 64 := by
  simp only [P, List.length_zip, S_length p hp]; rfl

theorem P_getD (p : List UInt8) (hp : 64 ≤ p.length) (r : Nat) (h : r < 64) :
    (P p).getD r (0, 0) = (K.getD r 0, (S p).getD r 0) :=
  zip_getD _ _ r (by simp [K]; omega) (by rw [S_length p hp]; exact h)

theorem S_lo (p : List UInt8) (hp : 64 ≤ p.length) (r : Nat) (h : r < 16) :
    (S p).getD r 0 = be32 (p.getD (4 * r) 0) (p.getD (4 * r + 1) 0) (p.getD (4 * r + 2) 0) (p.getD (4 * r + 3) 0) := by
  have hl : (p.take 64).length = 64 := by simp; omega
  rw [S, sched_lo _ _ (by rw [words_length, hl]; omega), words_getD r _ (by rw [hl]; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, show 4 * r < 64 by omega,
    show 4 * r + 1 < 64 by omega, show 4 * r + 2 < 64 by omega, show 4 * r + 3 < 64 by omega, ite_true]

theorem S_rec (p : List UInt8) (hp : 64 ≤ p.length) (r : Nat) (h : r < 48) :
    (S p).getD (r + 16) 0 = sigma1 ((S p).getD (r + 14) 0) + (S p).getD (r + 9) 0 +
      sigma0 ((S p).getD (r + 1) 0) + (S p).getD r 0 :=
  sched_rec _ (by rw [words_length]; simp; omega) r h

def fin (H s : St) : St := ⟨s.a + H.a, s.b + H.b, s.c + H.c, s.d + H.d, s.e + H.e, s.f + H.f, s.g + H.g, s.h + H.h⟩

theorem compress_P (H : St) (p : List UInt8) : compress H (p.take 64) = fin H (List.foldl shaRound H (P p)) := rfl

end Sha256
