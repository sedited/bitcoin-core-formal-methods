import ClusterLinearize.SflDeactivate
import ClusterLinearize.SflMerge
import ClusterLinearize.SflInit
import ClusterLinearize.SflOptProofs

open Common

namespace ClusterLinearize

def SpanningForestState.rate (st : SpanningForestState) (x : Nat) : FeeFrac :=
  (st.info (st.slot x)).feerate

def SpanningForestState.chunkFrs (st : SpanningForestState) : List FeeFrac :=
  (maskToList st.chunkIdxs).map (fun s => (st.info s).feerate)

def LegGe (st0 st1 : SpanningForestState) : Prop :=
  ∀ p q : Int, 0 < q → legendreExcess st0.chunkFrs p q ≤ legendreExcess st1.chunkFrs p q

def StrictTopo (g : DepGraph) (st : SpanningForestState) : Prop :=
  ∀ x y, redpar g x y → st.slot x ≠ st.slot y → feeRateLt (st.rate y) (st.rate x) = true

def RankTopo (g : DepGraph) (st : SpanningForestState) : Prop :=
  ∃ rank : Nat → Nat, ∀ x y, redpar g x y → st.slot x ≠ st.slot y →
    rank (st.slot x) < rank (st.slot y) ∧ feeRateLe (st.rate y) (st.rate x) = true

def TopsLe (st : SpanningForestState) : Prop :=
  ∀ a b, st.act a b → feeRateLe (st.info (st.depSlot a b)).feerate (st.rate a) = true

def QueueOk (st : SpanningForestState) : Prop :=
  st.suboptimalChunks.Nodup ∧ ∀ s, maskHas st.suboptimalIdxs s = true ↔ s ∈ st.suboptimalChunks

def QueueCovers (st : SpanningForestState) : Prop :=
  ∀ a b, st.act a b → feeRateLt (st.rate a) (st.info (st.depSlot a b)).feerate = true →
    st.slot a ∈ st.suboptimalChunks

theorem legGe_refl (st : SpanningForestState) : LegGe st st := fun _ _ _ => Int.le_refl _

theorem legGe_trans {a b c : SpanningForestState} (h1 : LegGe a b) (h2 : LegGe b c) : LegGe a c :=
  fun p q hq => Int.le_trans (h1 p q hq) (h2 p q hq)

theorem legGe_of_frs_eq {a b c : SpanningForestState} (h : LegGe a b) (he : b.chunkFrs = c.chunkFrs) :
    LegGe a c := by
  intro p q hq; rw [← he]; exact h p q hq

end ClusterLinearize
