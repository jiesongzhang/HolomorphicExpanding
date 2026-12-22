import HolomorphicExpanding
import Lean.Util.CollectAxioms

import Lean.Util.FoldConsts

/-!
# Verification of Theorem A

Run `lake env lean Audit.lean` after `lake build`. The type tests track the
mathematical inputs. The axiom audit checks the declarations used in the proof.
A separate test checks that the main proof actually reaches the key results.
-/

open HolomorphicExpanding
open scoped Manifold ContDiff

set_option autoImplicit false

#print HolomorphicExpanding.TheoremA
#print HolomorphicExpanding.Expanding
#print HolomorphicExpanding.Classification
#print HolomorphicExpanding.TopModel
#print HolomorphicExpanding.Lifted
#print HolomorphicExpanding.AffineRealization
#print HolomorphicExpanding.LiftGeometry.DeckFacts
#print HolomorphicExpanding.AffineData
#check HolomorphicExpanding.classification
#check HolomorphicExpanding.affineRealization
#check HolomorphicExpanding.shubFranksGromov
#check HolomorphicExpanding.malcev_completion
#check HolomorphicExpanding.theoremA_of_realization
#check HolomorphicExpanding.theoremA
#check HolomorphicExpanding.classification_of_model
#check HolomorphicExpanding.Expanding.fundamentalGroup
#check HolomorphicExpanding.regularOrbit
#check OMA.solution

example (d : ℕ) : AffineRealization d → TheoremA d := theoremA_of_realization d
example (d : ℕ) : ShubFranksGromov d → TheoremA d := theoremA_of_sfg d
example (d : ℕ) : AffineRealization d := affineRealization d
example (d : ℕ) : ShubFranksGromov d := shubFranksGromov d
example : ∀ d : ℕ, TheoremA d := theoremA

-- Spell out the hypotheses independently of the abbreviation TheoremA.
example {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (CI d) 1 X] [IsManifold (RI d) ∞ X] {f : X → X}
    (hf : MDifferentiable (CI d) (CI d) f) (he : Expanding d f) :
    Nonempty (Classification d f) := theoremA d X f hf he

example {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (Coord d) X] [IsManifold (CI d) 1 X] [IsManifold (RI d) ∞ X]
    {f : X → X} (D : TopModel d f) :
    MDifferentiable (CI d) (CI d) f → Expanding d f → Nonempty (Classification d f) :=
  classification_of_model D

example {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] {f : X → X} (hf : Expanding d f) (x : X) :
    Group.IsVirtuallyNilpotent (FundamentalGroup X x) ∧
    IsMulTorsionFree (FundamentalGroup X x) := hf.fundamentalGroup x

namespace HolomorphicExpanding.Audit

/-- On the atlas pulled back by q, left translations and their inverses
are holomorphic as soon as we are given the real model. The only input beyond the hypotheses on f is the given model. -/
theorem translations {d : ℕ} {X : Type}
    [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] [IsManifold (CI d) 1 X] {f : X → X}
    (D : TopModel d f) (hfC : MDifferentiable (CI d) (CI d) f)
    (hf : Expanding d f) :
    letI := liftedAtlas (Coord d) D.covering.isLocalHomeomorph
    ∀ g : D.G, MDifferentiable (CI d) (CI d) (fun z => g * z) ∧
               MDifferentiable (CI d) (CI d) (fun z => g⁻¹ * z) := by
  let := liftedAtlas (Coord d) D.covering.isLocalHomeomorph
  have H := D.upgrade hfC hf
  exact fun g => ⟨H.left g, H.left g⁻¹⟩

end HolomorphicExpanding.Audit

#print axioms HolomorphicExpanding.theoremA
#print axioms HolomorphicExpanding.classification
#print axioms HolomorphicExpanding.shubFranksGromov
#print axioms HolomorphicExpanding.affineRealization
#print axioms HolomorphicExpanding.malcev_completion
#print axioms HolomorphicExpanding.classification_of_model
#print axioms HolomorphicExpanding.Expanding.fundamentalGroup
#print axioms HolomorphicExpanding.regularOrbit
#print axioms OMA.solution

-- Fail on any additional axiom, including a proof placeholder.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let targets := [
    ``HolomorphicExpanding.classification,
    ``HolomorphicExpanding.complex_real_manifold,
    ``HolomorphicExpanding.Classification.compatibleDimension,
    ``HolomorphicExpanding.shubFranksGromov,
    ``HolomorphicExpanding.affineRealization,
    ``HolomorphicExpanding.LiftGeometry.realize,
    ``HolomorphicExpanding.Malcev.conjugation,
    ``HolomorphicExpanding.Malcev.intertwine,
    ``HolomorphicExpanding.malcev_completion,
    ``HolomorphicExpanding.affineExtension,
    ``HolomorphicExpanding.FiniteSplitting.trivialize,
    ``HolomorphicExpanding.FiniteSplitting.oneCoboundary,
    ``HolomorphicExpanding.finiteIndex_restricted,
    ``HolomorphicExpanding.proper_of_finiteIndex_translations,
    ``HolomorphicExpanding.nilpotent_cyclic_induction,
    ``HolomorphicExpanding.nilpotent_integer_quotient,
    ``HolomorphicExpanding.nilpotent_subgroup_fg,
    ``HolomorphicExpanding.exists_hall_coordinates,
    ``HolomorphicExpanding.Hall.conjIterate,
    ``HolomorphicExpanding.Hall.zpow,
    ``HolomorphicExpanding.Hall.map,
    ``HolomorphicExpanding.IPol.accum,
    ``HolomorphicExpanding.Pol.extInt,
    ``HolomorphicExpanding.Hall.realize,
    ``HolomorphicExpanding.HallReal.lattice_embedding,
    ``HolomorphicExpanding.HallReal.lie_atlas,
    ``HolomorphicExpanding.HallReal.Power.roots,
    ``HolomorphicExpanding.HallReal.Power.powers,
    ``HolomorphicExpanding.HallReal.unique,
    ``HolomorphicExpanding.HallReal.automorphism,
    ``HolomorphicExpanding.hall_real_properties,
    ``HolomorphicExpanding.regularTranslationsAny,
    ``HolomorphicExpanding.inverse_smooth_somewhere_of_homeomorph,
    ``HolomorphicExpanding.orbit_finrank,
    ``OMA.solution,
    ``TauCeti.UniversalCover.isCoveringMap,
    ``TauCeti.UniversalCover.simplyConnectedSpace,
    ``HolomorphicExpanding.theoremA_of_realization,
    ``HolomorphicExpanding.shubFranksGromov_of_realization,
    ``HolomorphicExpanding.theoremA,
    ``HolomorphicExpanding.classification_of_affineData,
    ``HolomorphicExpanding.classification_of_model,
    ``HolomorphicExpanding.TopModel.upgrade,
    ``HolomorphicExpanding.Audit.translations,
    ``HolomorphicExpanding.all_translations,
    ``HolomorphicExpanding.dense_gammaInfinity,
    ``HolomorphicExpanding.holomorphic_limit,
    ``HolomorphicExpanding.Expanding.transport,
    ``HolomorphicExpanding.regularOrbit,
    ``HolomorphicExpanding.regularTranslations,
    ``HolomorphicExpanding.smoothOrbitAtOne,
    ``HolomorphicExpanding.realSmooth,
    ``HolomorphicExpanding.localInverse_holAverage,
    ``HolomorphicExpanding.smoothAverage_one,
    ``HolomorphicExpanding.Expanding.covering,
    ``HolomorphicExpanding.existsUniversalCover,
    ``HolomorphicExpanding.covering_lift_homeomorph,
    ``HolomorphicExpanding.Expanding.lengthExpansion,
    ``HolomorphicExpanding.riem_lt_iff,
    ``HolomorphicExpanding.Expanding.onUniversalCover,
    ``HolomorphicExpanding.CoverGeometry.toLiftGeometry,
    ``HolomorphicExpanding.Expanding.liftGeometry,
    ``HolomorphicExpanding.LiftGeometry.polynomialGrowth,
    ``HolomorphicExpanding.franksGrowth,
    ``HolomorphicExpanding.LiftGeometry.virtuallyNilpotent,
    ``HolomorphicExpanding.LiftGeometry.deckEquivPiOne,
    ``HolomorphicExpanding.LiftGeometry.virtuallyNilpotent_pi1,
    ``HolomorphicExpanding.existsInvariantCore,
    ``HolomorphicExpanding.LiftGeometry.finiteIndex,
    ``HolomorphicExpanding.LiftGeometry.not_isConj_iterates,
    ``HolomorphicExpanding.finiteTorsionClasses,
    ``HolomorphicExpanding.torsionQuotient,
    ``HolomorphicExpanding.torsionCoset,
    ``HolomorphicExpanding.torsionPower,
    ``HolomorphicExpanding.LiftGeometry.torsionFree,
    ``HolomorphicExpanding.LiftGeometry.deckFacts,
    ``HolomorphicExpanding.Expanding.fundamentalGroup,
    ``HolomorphicExpanding.shubBoundedLimit,
    ``HolomorphicExpanding.shubSemiconjOfAction,
    ``HolomorphicExpanding.AffineData.properSemiconjugacy,
    ``HolomorphicExpanding.AffineData.ontoSemiconjugacy,
    ``HolomorphicExpanding.AffineData.injectiveSemiconjugacy,
    ``HolomorphicExpanding.AffineData.conjugacy,
    ``HolomorphicExpanding.AffineData.fixedPoint,
    ``HolomorphicExpanding.AffineData.recenter,
    ``HolomorphicExpanding.AffineData.normalizedConjugacy,
    ``HolomorphicExpanding.AffineData.contracts,
    ``HolomorphicExpanding.AffineData.lattice,
    ``HolomorphicExpanding.AffineData.model,
    ``HolomorphicExpanding.powers_of_log,
    ``HolomorphicExpanding.powers_of_unipotent]
  for decl in targets do
    for ax in (← Lean.collectAxioms decl) do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
  Lean.logInfo m!"Axiom audit passed for {targets.length} declarations."

-- Follow proof terms inside this project. A mere import does not count.
private partial def proofDependencies (env : Lean.Environment) (n : Lean.Name)
    (seen : Lean.NameSet) : Lean.NameSet := Id.run do
  if seen.contains n then return seen
  let mut result := seen.insert n
  if !(`HolomorphicExpanding).isPrefixOf n then return result
  let some info := env.find? n | return result
  let some value := info.value? (allowOpaque := true) | return result
  for c in value.getUsedConstants do
    result := proofDependencies env c result
  return result

run_cmd do
  let deps := proofDependencies (← Lean.getEnv) ``HolomorphicExpanding.theoremA {}
  let required := [
    ``HolomorphicExpanding.shubFranksGromov,
    ``HolomorphicExpanding.affineRealization,
    ``HolomorphicExpanding.LiftGeometry.realize,
    ``HolomorphicExpanding.malcev_completion,
    ``HolomorphicExpanding.exists_hall_coordinates,
    ``HolomorphicExpanding.Hall.conjIterate,
    ``HolomorphicExpanding.Hall.realize,
    ``HolomorphicExpanding.HallReal.lie_atlas,
    ``HolomorphicExpanding.HallReal.automorphism,
    ``HolomorphicExpanding.HallReal.unique,
    ``HolomorphicExpanding.affineExtension,
    ``HolomorphicExpanding.FiniteSplitting.trivialize,
    ``HolomorphicExpanding.FiniteSplitting.oneCoboundary,
    ``HolomorphicExpanding.proper_of_finiteIndex_translations,
    ``HolomorphicExpanding.regularTranslationsAny,
    ``HolomorphicExpanding.inverse_smooth_somewhere_of_homeomorph,
    ``OMA.solution,
    ``HolomorphicExpanding.existsUniversalCover,
    ``HolomorphicExpanding.Expanding.onUniversalCover,
    ``HolomorphicExpanding.finiteTorsionClasses,
    ``HolomorphicExpanding.AffineData.injectiveSemiconjugacy,
    ``HolomorphicExpanding.AffineData.recenter,
    ``HolomorphicExpanding.AffineData.contracts,
    ``HolomorphicExpanding.regularOrbit]
  for n in required do
    unless deps.contains n do
      throwError "Missing proof dependency {n}"
  Lean.logInfo m!"Proof dependency check passed for {required.length} results."
