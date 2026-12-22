import HolomorphicExpanding.BaseCoords
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Real Lie group structure of unspecified dimension

Any finite-dimensional real model is admissible at the realization step.
The dimension is determined later by regularity of the orbit map.
-/
open scoped Manifold ContDiff
namespace HolomorphicExpanding
set_option autoImplicit false

def HasAnyLieAtlas (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (_ : ChartedSpace E G), LieGroup 𝓘(ℝ,E) ∞ G

theorem HasAnyLieAtlas.topological {G : Type} [Group G] [TopologicalSpace G]
    (h : HasAnyLieAtlas G) : IsTopologicalGroup G := by
  obtain ⟨E, _, _, _, _, _⟩ := h
  exact topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞

theorem HasAnyLieAtlas.locallyCompact {G : Type} [Group G] [TopologicalSpace G]
    (h : HasAnyLieAtlas G) : LocallyCompactSpace G := by
  obtain ⟨E, _, _, _, _, _⟩ := h
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ChartedSpace.locallyCompactSpace E G

end HolomorphicExpanding
