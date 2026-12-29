import MagGen.GenD
import MagGen.GenTab

namespace MagGen

def dblChain6 : List (Nat × Nat) → Bool
  | p :: q :: rest => GTable.onCurve p.1 p.2 && decide (p.1 < GTable.P) && decide (p.2 < GTable.P) &&
      GTable.jeqAffine (GTable.jiter 6 ⟨p.1, p.2, 1⟩) q.1 q.2 && dblChain6 (q :: rest)
  | [p] => GTable.onCurve p.1 p.2 && decide (p.1 < GTable.P) && decide (p.2 < GTable.P)
  | [] => true

def genHeads : List (Nat × Nat) := genTab.map (fun l => l.headD (0, 0))

theorem genD_chain : dblChain6 genD = true := by decide +kernel

theorem genHeads_chain : dblChain6 genHeads = true := by decide +kernel

theorem genD_head : genD.headD (0, 0) = GTable.G := by decide +kernel

theorem genD_len : genD.length = 43 := by decide +kernel

theorem genTab_len : genTab.length = 43 := by decide +kernel

theorem genTab_lens : genTab.all (fun l => l.length == 32) = true := by decide +kernel

theorem genH_dbl : GTable.dblOk (genT0.getD 31 (0, 0)).1 (GTable.fsub 0 (genT0.getD 31 (0, 0)).2)
    GTable.G.1 GTable.G.2 = true := by decide +kernel

end MagGen
