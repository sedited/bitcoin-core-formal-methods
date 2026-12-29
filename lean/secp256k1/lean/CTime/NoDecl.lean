import CTime.Rfc
import CTime.Gen
import CTime.Const

namespace CTime

open MagGen

theorem nd_dloop : ∀ i, (dloopTrace i).filter isDecl = []
  | i => by
    rw [dloopTrace]
    by_cases h : i < 62
    · rw [ite_eq_left h, List.filter_cons]
      simp only [isDecl, Bool.false_eq_true, ite_false]
      exact nd_dloop (i + 1)
    · rw [ite_eq_right h]; rfl
termination_by i => 62 - i

theorem nd_mloop : ∀ i, (mloopTrace i).filter isDecl = []
  | i => by
    rw [mloopTrace]
    by_cases h : i < 10
    · rw [ite_eq_left h, List.filter_cons, List.filter_append, nd_dloop]
      simp only [isDecl, Bool.false_eq_true, ite_false, List.nil_append]
      exact nd_mloop (i + 1)
    · rw [ite_eq_right h]; rfl
termination_by i => 10 - i

theorem nd_inv : invTrace.filter isDecl = [] := nd_mloop 0

theorem nd_recode : ∀ k i, (recodeTrace k i).filter isDecl = []
  | 0, _ => rfl
  | k + 1, i => by
    rw [recodeTrace]
    split
    · simp only [List.filter_cons, isDecl, Bool.false_eq_true, ite_false]
      exact nd_recode k (i + 1)
    · rfl

theorem nd_tooth : ∀ k tooth bp, (toothTrace k tooth bp).filter isDecl = []
  | 0, _, _ => rfl
  | k + 1, tooth, bp => by
    rw [toothTrace]
    split
    · simp only [List.filter_cons, isDecl, Bool.false_eq_true, ite_false]
      exact nd_tooth k _ _
    · rfl

theorem nd_cmov (block : Nat) : ∀ k i, (cmovTrace block k i).filter isDecl = []
  | 0, _ => rfl
  | k + 1, i => by
    rw [cmovTrace]
    split
    · simp only [List.filter_cons, isDecl, Bool.false_eq_true, ite_false]
      exact nd_cmov block k _
    · rfl

theorem nd_combBlock (block : Nat) (bp : UInt32) (first : Bool) : (combBlockTrace block bp first).filter isDecl = [] := by
  simp [combBlockTrace, List.filter_append, nd_tooth, nd_cmov, isDecl]

theorem nd_block : ∀ k block first bp, (blockTrace k block first bp).filter isDecl = []
  | 0, _, _, _ => rfl
  | k + 1, block, first, bp => by
    rw [blockTrace]
    split
    · simp only [List.filter_cons, List.filter_append, isDecl, Bool.false_eq_true, ite_false, nd_combBlock,
        List.nil_append]
      exact nd_block k _ _ _
    · rfl

theorem nd_comb : ∀ k off first, (combTrace k off first).filter isDecl = []
  | 0, _, _ => rfl
  | k + 1, off, first => by
    rw [combTrace]
    simp only [List.filter_cons, List.filter_append, isDecl, Bool.false_eq_true, ite_false, nd_block, List.nil_append]
    split
    · rfl
    · exact nd_comb k _ _

theorem nd_gen : genTrace.filter isDecl = [] := by
  simp [genTrace, List.filter_append, nd_recode, nd_comb]

theorem nd_write (bytes : UInt64) (n : Nat) : (writeTrace bytes n).filter isDecl = [] := by
  simp only [writeTrace, wt1, wt2, wt3, List.filter_append, List.filter_cons, isDecl, Bool.false_eq_true, ite_false]
  split <;> split <;> split <;> rfl

theorem nd_fin (bytes : UInt64) : (finTrace bytes).filter isDecl = [] := by
  simp [finTrace, List.filter_append, nd_write]

theorem nd_hfold : ∀ ib ns, (hfoldTrace ib ns).filter isDecl = []
  | _, [] => rfl
  | ib, n :: ns => by
    rw [hfoldTrace, List.filter_append, List.filter_append, nd_write, nd_hfold]
    rfl

theorem nd_kv (kl vl : Nat) (el : List Nat) : (kvTrace kl vl el).filter isDecl = [] := by
  simp only [kvTrace, hinitTrace, hkeyTrace, hfinTrace, List.filter_append, nd_write, nd_fin, nd_hfold,
    List.filter_cons, isDecl, Bool.false_eq_true, ite_false, List.nil_append, List.filter_nil]
  split <;> simp [List.filter_append, nd_write, nd_fin]

theorem nd_init (n : Nat) : (initTrace n).filter isDecl = [] := by
  simp [initTrace, List.filter_append, nd_kv]

theorem nd_genLoop (kl : Nat) : ∀ fuel outlen, (genLoopTrace kl fuel outlen).filter isDecl = []
  | 0, _ => rfl
  | fuel + 1, outlen => by
    rw [genLoopTrace]
    split
    · simp only [List.filter_cons, List.filter_append, isDecl, Bool.false_eq_true, ite_false, nd_kv, List.nil_append,
        List.filter_nil]
      exact nd_genLoop kl fuel _
    · rfl

theorem nd_generate (retry : Bool) (outlen : Nat) : (generateTrace retry outlen).filter isDecl = [] := by
  simp only [generateTrace, List.filter_append, List.filter_cons, isDecl, Bool.false_eq_true, ite_false,
    nd_genLoop, List.filter_nil, List.nil_append]
  split <;> simp [List.filter_append, nd_kv]

theorem nd_genN : ∀ c retry, (genNTrace c retry).filter isDecl = []
  | 0, retry => by simp [genNTrace, List.filter_append, nd_generate, isDecl]
  | c + 1, retry => by
    rw [genNTrace, List.filter_append, List.filter_append, nd_generate, nd_genN]
    rfl

theorem nd_nonce (key32 : List UInt8) (algo16 data : Option (List UInt8)) (counter : UInt32) :
    (nonceTrace key32 algo16 data counter).filter isDecl = [] := by
  simp [nonceTrace, List.filter_append, nd_init, nd_genN, isDecl]

theorem nd_bits (o c : UInt32) : (bitsTrace o c).filter isDecl = [] := by
  unfold bitsTrace
  split <;> rfl

theorem nd_ccmov : ∀ k m, (ccmovTrace k m).filter isDecl = []
  | 0, _ => rfl
  | k + 1, m => by
    rw [ccmovTrace]
    split
    · simp only [List.filter_cons, isDecl, Bool.false_eq_true, ite_false]
      exact nd_ccmov k _
    · rfl

theorem nd_table : tableTrace.filter isDecl = [] := by
  simp [tableTrace, nd_ccmov, isDecl]

theorem nd_dbl : ∀ k, (dblTrace k).filter isDecl = []
  | 0 => rfl
  | k + 1 => by
    rw [dblTrace, List.filter_cons]
    simp only [isDecl, Bool.false_eq_true, ite_false]
    exact nd_dbl k

theorem nd_step (g : Nat) : (stepTrace g).filter isDecl = [] := by
  simp only [stepTrace, List.filter_append, nd_bits, nd_table, List.filter_cons, isDecl, Bool.false_eq_true,
    ite_false, List.filter_nil, List.nil_append]
  split
  · rfl
  · rw [nd_dbl]; rfl

theorem nd_cloop : ∀ k, (loopTrace k).filter isDecl = []
  | 0 => rfl
  | k + 1 => by
    rw [loopTrace, List.filter_cons, List.filter_append, nd_step]
    simp only [isDecl, Bool.false_eq_true, ite_false, List.nil_append]
    exact nd_cloop k

theorem nd_const (a : Group.Ge) : (constTrace a).filter isDecl = [] := by
  unfold constTrace
  rw [List.filter_cons]
  simp only [isDecl, Bool.false_eq_true, ite_false]
  split
  · rfl
  · rw [List.filter_cons]
    simp only [isDecl, Bool.false_eq_true, ite_false]
    exact nd_cloop _

end CTime
