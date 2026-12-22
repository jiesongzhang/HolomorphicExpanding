import HolomorphicExpanding.RealSmooth

/-!
# Real smoothness of a complex atlas

Complex differentiability on the open domains of the transition maps
implies smoothness over the reals in the same coordinates.
-/

namespace HolomorphicExpanding
open scoped Manifold ContDiff
set_option autoImplicit false

theorem complex_real_manifold {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coord d) X] [IsManifold (CI d) 1 X] : IsManifold (RI d) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := ((contDiffGroupoid 1 (CI d)).compatible he he').1
  let u := e.symm.trans e'
  change ContDiffOn ℂ 1 u (u.source ∩ Set.range (CI d)) at h
  change ContDiffOn ℝ ∞ u (u.source ∩ Set.range (RI d))
  rw [ModelWithCorners.range_eq_univ, Set.inter_univ] at h ⊢
  exact (holomorphic_contDiffOn u.open_source (h.differentiableOn one_ne_zero)).restrict_scalars ℝ

end HolomorphicExpanding
