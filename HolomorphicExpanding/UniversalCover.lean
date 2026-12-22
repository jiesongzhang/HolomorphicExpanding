import TauCeti.AlgebraicTopology.UniversalCover.Covering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import HolomorphicExpanding.CoverGeometry

/-!
# Universal coverings of connected manifolds

The path-class construction and its covering and simple connectivity proofs are
by Kim Morrison and the Tau Ceti contributors. The thirteen files under
`TauCeti/` are reproduced without changes from
https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0
under Apache 2.0. See also https://github.com/leanprover-community/mathlib4/pull/38292.

The lemmas here verify the local hypotheses using balls in coordinate charts and
then obtain a Hausdorff, simply connected covering with surjective projection.
-/

open Metric TauCeti
open scoped Topology

namespace HolomorphicExpanding

variable (E X : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X]

include E

/-- A sufficiently small coordinate ball is a simply connected neighbourhood. -/
theorem charted_semilocallySimplyConnected : SemilocallySimplyConnectedSpace X := by
  refine .of_forall_exists_mem_nhds_isSimplyConnected fun x => ?_
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (e.open_target.mem_nhds (e.map_source hx))
  refine ⟨e.symm '' ball (e x) r, ?_, ?_⟩
  · simpa only [e.left_inv hx] using
      e.symm.image_mem_nhds (e.map_source hx) (ball_mem_nhds (e x) hr)
  · let h := e.symm.homeomorphOfImageSubsetSource hsub rfl
    have : ContractibleSpace (e.symm '' ball (e x) r) := h.contractibleSpace_iff.mp
      ((convex_ball (e x) r).contractibleSpace ⟨e x, mem_ball_self hr⟩)
    exact inferInstanceAs (SimplyConnectedSpace (e.symm '' ball (e x) r))

/-- A connected locally compact Hausdorff manifold admits a universal covering. -/
theorem existsUniversalCover [ConnectedSpace X] [T2Space X] [LocallyCompactSpace X] :
    ∃ (Y : Type) (_ : TopologicalSpace Y),
      SimplyConnectedSpace Y ∧ LocallyPathConnectedSpace Y ∧ T3Space Y ∧
      ∃ p : Y → X, IsCoveringMap p ∧ Function.Surjective p := by
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := .of_locallyPathConnectedSpace
  have : SemilocallySimplyConnectedSpace X := charted_semilocallySimplyConnected E X
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hp := UniversalCover.isCoveringMap x
  have : T2Space (UniversalCover x) := hp.t2Space
  have : LocallyCompactSpace (UniversalCover x) := locallyCompact_of_covering hp
  refine ⟨UniversalCover x, inferInstance, inferInstance, inferInstance, inferInstance,
    UniversalCover.proj, hp, fun y => ?_⟩
  exact ⟨⟨y, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)⟩, rfl⟩

end HolomorphicExpanding
