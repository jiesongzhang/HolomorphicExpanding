import HolomorphicExpanding.Classification
import HolomorphicExpanding.ExpandingGroup
import HolomorphicExpanding.ShubConjugacy
import HolomorphicExpanding.MalcevPowers

/-!
# Holomorphic expanding maps

Theorem A is proved from one explicit affine realization statement.
See `Expanding.fundamentalGroup` for the unconditional conclusion about
the fundamental group and `classification_of_model` for the independent
complex-analytic result. The remaining argument is displayed here.
-/

noncomputable section
open scoped Manifold ContDiff
namespace HolomorphicExpanding
set_option autoImplicit false

/-- Remaining input. Realize the actual deck group and its endomorphism
on a simply connected nilpotent real Lie group of dimension 2d. The
affine lift may have a translation part. Its expansion, a comparison map,
a conjugacy, the covering projection and the lattice are all derived. -/
def AffineRealization (d : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] (f : X → X), Expanding d f →
      ∀ D : LiftGeometry f, D.DeckFacts → Nonempty (AffineData d D)

/-- For a single map, an affine realization suffices. -/
theorem classification_of_affineData {d : ℕ}
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (CI d) 1 X] [IsManifold (RI d) ∞ X] {f : X → X}
    {D : LiftGeometry f} (R : AffineData d D)
    (hfC : MDifferentiable (CI d) (CI d) f) (hf : Expanding d f) :
    Nonempty (Classification d f) :=
  classification_of_model R.model hfC hf

/-- Recover the normalized topological classification from the realization step. -/
theorem shubFranksGromov_of_realization (d : ℕ) (r : AffineRealization d) :
    ShubFranksGromov d := by
  intro X _ _ _ _ _ _ _ f hf
  obtain ⟨D⟩ := hf.liftGeometry
  obtain ⟨R⟩ := r X f hf D D.deckFacts
  exact ⟨R.model⟩

/-- The main reduction. The only external argument is affine realization. -/
theorem theoremA_of_realization (d : ℕ) (r : AffineRealization d) : TheoremA d :=
  theoremA d (shubFranksGromov_of_realization d r)

end HolomorphicExpanding
end
