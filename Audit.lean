import HolomorphicExpanding
import Lean.Util.CollectAxioms

/-!
# Verification of the reduction in Theorem A

Run `lake env lean Audit.lean` after `lake build`. The two classical results
are arguments of the theorem. Inspect their types separately from the axioms.
-/

open HolomorphicExpanding
open scoped Manifold ContDiff

set_option autoImplicit false

#print HolomorphicExpanding.TheoremA
#print HolomorphicExpanding.ShubFranksGromov
#print HolomorphicExpanding.BochnerMontgomery
#check HolomorphicExpanding.theoremA
#check HolomorphicExpanding.classification_of_model
#check HolomorphicExpanding.TopModel.upgrade

-- A change that adds an extra hypothesis to theoremA must fail this test.
example (d : ℕ) : ShubFranksGromov d → BochnerMontgomery d → TheoremA d :=
  HolomorphicExpanding.theoremA d

namespace HolomorphicExpanding.Audit

/-- On the atlas pulled back by q, left translations and their inverses
are holomorphic as soon as we are given the real model. This test uses
neither of the two external theorems. -/
theorem translations {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] [IsManifold (CI d) 1 X] {f : X → X}
    (D : TopModel d f) (hfC : MDifferentiable (CI d) (CI d) f)
    (hf : Expanding d f) :
    letI := liftedAtlas (Coord d) D.covering.isLocalHomeomorph
    ∀ g : D.G, MDifferentiable (CI d) (CI d) (fun z => g * z) ∧
               MDifferentiable (CI d) (CI d) (fun z => g⁻¹ * z) := by
  letI := liftedAtlas (Coord d) D.covering.isLocalHomeomorph
  have H := D.upgrade hfC hf
  exact fun g => ⟨H.left g, H.left g⁻¹⟩

end HolomorphicExpanding.Audit

#print axioms HolomorphicExpanding.theoremA
#print axioms HolomorphicExpanding.TopModel.upgrade
#print axioms HolomorphicExpanding.Audit.translations

-- Make the audit fail on any unapproved axiom, including sorryAx.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``HolomorphicExpanding.theoremA,
    ``HolomorphicExpanding.classification_of_model,
    ``HolomorphicExpanding.TopModel.upgrade,
    ``HolomorphicExpanding.Audit.translations,
    ``HolomorphicExpanding.all_translations,
    ``HolomorphicExpanding.dense_gammaInfinity,
    ``HolomorphicExpanding.holomorphic_limit,
    ``HolomorphicExpanding.Expanding.transport,
    ``HolomorphicExpanding.smooth_orbit]
  for decl in targets do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
  Lean.logInfo m!"Axiom audit passed for {targets.length} declarations."
