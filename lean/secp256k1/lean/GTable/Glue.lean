import GTable.T1_0
import GTable.T1_1
import GTable.T1_2
import GTable.T1_3
import GTable.T1_4
import GTable.T1_5
import GTable.T1_6
import GTable.T1_7
import GTable.T2_0
import GTable.T2_1
import GTable.T2_2
import GTable.T2_3
import GTable.T2_4
import GTable.T2_5
import GTable.T2_6
import GTable.T2_7
import GTable.Data

namespace GTable

theorem t1_links : T1_1_prev = T1_0.tail.getLast?.getD G ∧
    T1_2_prev = T1_1.getLast?.getD T1_1_prev ∧
    T1_3_prev = T1_2.getLast?.getD T1_2_prev ∧
    T1_4_prev = T1_3.getLast?.getD T1_3_prev ∧
    T1_5_prev = T1_4.getLast?.getD T1_4_prev ∧
    T1_6_prev = T1_5.getLast?.getD T1_5_prev ∧
    T1_7_prev = T1_6.getLast?.getD T1_6_prev := by decide +kernel

theorem t2_links : T2_1_prev = T2_0.tail.getLast?.getD G128 ∧
    T2_2_prev = T2_1.getLast?.getD T2_1_prev ∧
    T2_3_prev = T2_2.getLast?.getD T2_2_prev ∧
    T2_4_prev = T2_3.getLast?.getD T2_3_prev ∧
    T2_5_prev = T2_4.getLast?.getD T2_4_prev ∧
    T2_6_prev = T2_5.getLast?.getD T2_5_prev ∧
    T2_7_prev = T2_6.getLast?.getD T2_6_prev := by decide +kernel

theorem t1_head : T1_0.head! = G := by decide +kernel
theorem t2_head : T2_0.head! = G128 := by decide +kernel

theorem t1_len0 : T1_0.length = 1024 := by decide +kernel
theorem t2_len0 : T2_0.length = 1024 := by decide +kernel

theorem t1_len : table1.length = 8192 := by decide +kernel
theorem t2_len : table2.length = 8192 := by decide +kernel

theorem chainOk_append (d p : Nat × Nat) (a b : List (Nat × Nat)) :
    chainOk d p (a ++ b) = (chainOk d p a && chainOk d (a.getLast?.getD p) b) := by
  induction a generalizing p with
  | nil => simp [chainOk]
  | cons q rest ih =>
    simp only [List.cons_append, chainOk, ih, List.getLast?_cons, Option.getD_some, Bool.and_assoc]

theorem ne_of_len (a : List (Nat × Nat)) (h : 0 < a.length) : a ≠ [] := by
  intro e; rw [e] at h; simp at h

theorem table1_chain : chainOk D1 G table1.tail = true := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := t1_links
  have h0 : chainOk D1 G T1_0.tail = true := by rw [← t1_head]; exact T1_0_chain
  have ht : table1.tail = T1_0.tail ++ (T1_1 ++ (T1_2 ++ (T1_3 ++ (T1_4 ++ (T1_5 ++ (T1_6 ++ T1_7)))))) := by
    simp only [table1, List.append_assoc]
    exact List.tail_append_of_ne_nil (ne_of_len _ (by rw [t1_len0]; decide))
  rw [ht, chainOk_append, h0, Bool.true_and, ← k1,
    chainOk_append, T1_1_chain, Bool.true_and, ← k2,
    chainOk_append, T1_2_chain, Bool.true_and, ← k3,
    chainOk_append, T1_3_chain, Bool.true_and, ← k4,
    chainOk_append, T1_4_chain, Bool.true_and, ← k5,
    chainOk_append, T1_5_chain, Bool.true_and, ← k6,
    chainOk_append, T1_6_chain, Bool.true_and, ← k7]
  exact T1_7_chain

theorem table2_chain : chainOk D2 G128 table2.tail = true := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := t2_links
  have h0 : chainOk D2 G128 T2_0.tail = true := by rw [← t2_head]; exact T2_0_chain
  have ht : table2.tail = T2_0.tail ++ (T2_1 ++ (T2_2 ++ (T2_3 ++ (T2_4 ++ (T2_5 ++ (T2_6 ++ T2_7)))))) := by
    simp only [table2, List.append_assoc]
    exact List.tail_append_of_ne_nil (ne_of_len _ (by rw [t2_len0]; decide))
  rw [ht, chainOk_append, h0, Bool.true_and, ← k1,
    chainOk_append, T2_1_chain, Bool.true_and, ← k2,
    chainOk_append, T2_2_chain, Bool.true_and, ← k3,
    chainOk_append, T2_3_chain, Bool.true_and, ← k4,
    chainOk_append, T2_4_chain, Bool.true_and, ← k5,
    chainOk_append, T2_5_chain, Bool.true_and, ← k6,
    chainOk_append, T2_6_chain, Bool.true_and, ← k7]
  exact T2_7_chain

end GTable
