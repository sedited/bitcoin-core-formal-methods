import Common.FeeFrac
import Common.ChunkLinearize

open Common
open Common.ChunkLinearize

namespace TxGraph

structure DepGraph where
  fees : Array FeeFrac
  anc : Array Nat
  desc : Array Nat
  deriving Repr, BEq

def DepGraph.empty : DepGraph := ⟨#[], #[], #[]⟩

def DepGraph.feeRate (g : DepGraph) (i : Nat) : FeeFrac :=
  g.fees.getD i FeeFrac.empty

def DepGraph.ancestors (g : DepGraph) (i : Nat) : Nat :=
  g.anc.getD i 0

def DepGraph.descendants (g : DepGraph) (i : Nat) : Nat :=
  g.desc.getD i 0

def DepGraph.toGraphOps (g : DepGraph) : GraphOps :=
  ⟨g.feeRate, g.ancestors, g.descendants⟩

def DepGraph.addTransaction (g : DepGraph) (fr : FeeFrac) : DepGraph :=
  let idx := g.fees.size
  let bit := 1 <<< idx
  { fees := g.fees.push fr
    anc := g.anc.push bit
    desc := g.desc.push bit }

def chunkLinearization (g : DepGraph) (lin : List Nat) : List FeeFrac :=
  Common.ChunkLinearize.chunkLinearization g.toGraphOps lin

def postLinearizePass (g : DepGraph) (rev : Bool) (lin : List Nat) : List Nat :=
  Common.ChunkLinearize.postLinearizePass g.toGraphOps rev lin

def postLinearize (g : DepGraph) (lin : List Nat) : List Nat :=
  Common.ChunkLinearize.postLinearize g.toGraphOps lin

def TopoValid (g : DepGraph) (lin : List Nat) : Prop :=
  Common.ChunkLinearize.TopoValid g.toGraphOps lin

def DepGraphSymmetric (g : DepGraph) : Prop :=
  Common.ChunkLinearize.GraphOpsSymmetric g.toGraphOps

theorem chunkLinearization_sum (g : DepGraph) (lin : List Nat) :
    sumFeeFrac (chunkLinearization g lin) = sumFeeFrac (lin.map g.feeRate) :=
  Common.ChunkLinearize.chunkLinearization_sum g.toGraphOps lin

theorem chunkLinearization_allPos (g : DepGraph) (lin : List Nat)
    (h : AllPos (lin.map g.feeRate)) : AllPos (chunkLinearization g lin) :=
  Common.ChunkLinearize.chunkLinearization_allPos g.toGraphOps lin h

theorem chunkLinearization_monotone (g : DepGraph) (lin : List Nat) :
    MonotoneChunks (chunkLinearization g lin) :=
  Common.ChunkLinearize.chunkLinearization_monotone g.toGraphOps lin

theorem postLinearizePass_preserves_topo_fwd (g : DepGraph) (lin : List Nat)
    (htopo : TopoValid g lin) :
    TopoValid g (postLinearizePass g false lin) :=
  Common.ChunkLinearize.postLinearizePass_preserves_topo_fwd g.toGraphOps lin htopo

theorem postLinearizePass_preserves_topo_bwd (g : DepGraph) (hsym : DepGraphSymmetric g) (lin : List Nat)
    (htopo : TopoValid g lin) :
    TopoValid g (postLinearizePass g true lin) :=
  Common.ChunkLinearize.postLinearizePass_preserves_topo_bwd g.toGraphOps hsym lin htopo

theorem postLinearize_preserves_topo (g : DepGraph) (hsym : DepGraphSymmetric g) (lin : List Nat)
    (htopo : TopoValid g lin) :
    TopoValid g (postLinearize g lin) :=
  Common.ChunkLinearize.postLinearize_preserves_topo g.toGraphOps hsym lin htopo

theorem postLinearizePass_fwd_never_worsens (g : DepGraph) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) :
    AllPos ((postLinearizePass g false lin).map g.feeRate) ∧
    (compareChunks (chunkLinearization g (postLinearizePass g false lin)) (chunkLinearization g lin)).isGe = true :=
  Common.ChunkLinearize.postLinearizePass_fwd_never_worsens g.toGraphOps lin hpos

theorem postLinearizePass_bwd_never_worsens (g : DepGraph) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) :
    AllPos ((postLinearizePass g true lin).map g.feeRate) ∧
    (compareChunks (chunkLinearization g (postLinearizePass g true lin)) (chunkLinearization g lin)).isGe = true :=
  Common.ChunkLinearize.postLinearizePass_bwd_never_worsens g.toGraphOps lin hpos

theorem postLinearize_never_worsens (g : DepGraph) (lin : List Nat)
    (hpos : AllPos (lin.map g.feeRate)) :
    (compareChunks (chunkLinearization g (postLinearize g lin)) (chunkLinearization g lin)).isGe = true :=
  Common.ChunkLinearize.postLinearize_never_worsens g.toGraphOps lin hpos

end TxGraph
