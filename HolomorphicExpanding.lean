import HolomorphicExpanding.Classification
import HolomorphicExpanding.ExpandingGroup
import HolomorphicExpanding.ShubConjugacy
import HolomorphicExpanding.MalcevPowers
import HolomorphicExpanding.MalcevAction
import HolomorphicExpanding.RealAtlas

/-!
# Holomorphic expanding maps

The proof constructs the affine model from the expanding lift and the
real completion of an invariant nilpotent subgroup. The complex structure
and the final real Lie atlas are recovered from the orbit map.
-/

noncomputable section
open scoped Manifold ContDiff
namespace HolomorphicExpanding
set_option autoImplicit false

/-- The affine realization step for the actual deck endomorphism.
The real dimension is recovered later from the smooth orbit map. -/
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

/-- The abstract reduction, useful for alternative constructions. -/
theorem theoremA_of_realization (d : ℕ) (r : AffineRealization d) : TheoremA d :=
  theoremA_of_sfg d (shubFranksGromov_of_realization d r)

/-- The algebraic step, with no outside realization hypothesis. -/
theorem affineRealization (d : ℕ) : AffineRealization d := by
  intro X _ _ _ _ _ _ _ f _ D h
  exact D.realize h d

/-- The normalized topological model of an expanding map. -/
theorem shubFranksGromov (d : ℕ) : ShubFranksGromov d :=
  shubFranksGromov_of_realization d (affineRealization d)

/-- Theorem A of Jiesong Zhang, *Holomorphic expanding maps*. -/
theorem theoremA (d : ℕ) : TheoremA d :=
  theoremA_of_sfg d (shubFranksGromov d)

/-- A direct formulation that obtains the underlying real smooth structure
from the complex atlas. Expansion refers to this same atlas. -/
theorem classification {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (Coord d) X] [IsManifold (CI d) 1 X] {f : X → X}
    (hf : MDifferentiable (CI d) (CI d) f)
    (he : letI : IsManifold (RI d) ∞ X := complex_real_manifold
          Expanding d f) : Nonempty (Classification d f) := by
  let : IsManifold (RI d) ∞ X := complex_real_manifold
  exact theoremA d X f hf he

end HolomorphicExpanding
end
