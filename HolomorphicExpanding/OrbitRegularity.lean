import HolomorphicExpanding.AnyLieAtlas
import HolomorphicExpanding.Dimension
import HolomorphicExpanding.ChartAverage
import HolomorphicExpanding.RealSmooth
import HolomorphicExpanding.RigidityCore

/-!
# Smoothness of a simply transitive holomorphic action

The orbit is a homeomorphism by hypothesis. Averaging chart coordinates
makes it smooth, and the constant rank theorem gives a smooth inverse near one
point. Equivariance then gives a smooth inverse everywhere. The source
model may have any finite real dimension.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Metric MeasureTheory
namespace HolomorphicExpanding

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Type} [Group L] [TopologicalSpace L] [T2Space L]
  [SecondCountableTopology L] [ChartedSpace E L] [LieGroup 𝓘(ℝ,E) ∞ L]
  {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Coord d) M] [IsManifold (RI d) ∞ M] [IsManifold (CI d) 1 M]

/-- In averaged coordinates the orbit at the identity is a smooth convolution. -/
theorem smoothOrbitAtOneAux [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [μ.IsHaarMeasure] (e : L ≃ₜ M)
    (h : ∀ g : L, MDifferentiable (CI d) (CI d) (fun x => e (g * e.symm x))) :
    ContMDiffAt 𝓘(ℝ,E) (RI d) ∞ e (1 : L) := by
  let T : L → M → M := fun g x => e (g⁻¹ * e.symm x)
  have hc : Continuous (uncurry T) :=
    e.continuous.comp (continuous_fst.inv.mul (e.symm.continuous.comp continuous_snd))
  have hi (x : M) : T 1 x = x := by simp [T]
  let b := chartAt (Coord d) (e 1)
  let a := b (e 1)
  obtain ⟨F,hF,hb⟩ := extendChart (d := d) (e 1)
  let u (g : L) (z : Coord d) := F (T g (b.symm z))
  obtain ⟨r,hr,U,hU,hu⟩ := closeInChart T hc hi (fun g => h g⁻¹) (e 1) F hF hb
  obtain ⟨χ,hχ,hk,hsub,hs,hn,hint⟩ := smallKernel (E := E) μ hU
  obtain ⟨W,hW,hinv⟩ := localInverse_holAverage (μ := μ) (χ := χ) (u := u) (a := a)
    hr hχ.continuous hk hn hint
    (fun g hg z hz => (hu g (hsub hg) z hz).1)
    (fun g hg z hz => (hu g (hsub hg) z hz).2.1)
    (fun g hg z hz => (hu g (hsub hg) z hz).2.2)
  let A : L → Coord d := fun t => ∫ g, χ g • F (e (g⁻¹ * t)) ∂μ
  have hA : ContMDiffAt 𝓘(ℝ,E) (RI d) ∞ A 1 :=
    smoothAverage_one μ hχ hk hs (hF.comp e.continuous)
  have heq (t : L) (ht : e t ∈ b.source) :
      (∫ g, χ g • u g (b (e t)) ∂μ) = A t := by
    simp only [u, T, b.left_inv ht, e.symm_apply_apply, A]
  have he : e 1 ∈ b.source := mem_chart_source _ _
  have hw' : ContDiffAt ℝ ∞ W (A 1) := by
    rw [← heq 1 he]
    exact hW
  refine contMDiffAt_iff_target.mpr ⟨e.continuous.continuousAt, ?_⟩
  refine (hw'.contMDiffAt.comp 1 hA).congr_of_eventuallyEq ?_
  have hbc : Tendsto (fun t => b (e t)) (𝓝 1) (𝓝 a) :=
    (b.continuousAt he).comp e.continuous.continuousAt
  filter_upwards [hbc.eventually hinv, e.continuous.continuousAt (b.open_source.mem_nhds he)]
    with t ht ht'
  change W (∫ g, χ g • u g (b (e t)) ∂μ) = b (e t) at ht
  change b (e t) = W (A t)
  rw [← heq t ht']
  exact ht.symm

theorem smoothOrbitAtOne (e : L ≃ₜ M)
    (h : ∀ g : L, MDifferentiable (CI d) (CI d) (fun x => e (g * e.symm x))) :
    ContMDiffAt 𝓘(ℝ,E) (RI d) ∞ e (1 : L) := by
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ,E) ∞
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace E L
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let μ : Measure L := Measure.haar
  exact smoothOrbitAtOneAux μ e h

/-- The exact orbit result needed for the classification. -/
theorem regularOrbit (e : L ≃ₜ M)
    (h : ∀ g : L, MDifferentiable (CI d) (CI d) (fun x => e (g * e.symm x))) :
    ContMDiff 𝓘(ℝ,E) (RI d) ∞ e ∧ ContMDiff (RI d) 𝓘(ℝ,E) ∞ e.symm := by
  have hT (g : L) : ContMDiff (RI d) (RI d) ∞ (fun x => e (g * e.symm x)) :=
    realSmooth (h g)
  have hs : ContMDiff 𝓘(ℝ,E) (RI d) ∞ e := by
    intro t
    have h₀ := smoothOrbitAtOne (E := E) e h
    have hp : ContMDiffAt 𝓘(ℝ,E) (RI d) ∞ e (t⁻¹ * t) := by rw [inv_mul_cancel]; exact h₀
    have h₁ := hp.comp t (contMDiff_mul_left (I := 𝓘(ℝ,E)) (n := ∞) (a := t⁻¹) t)
    have h₂ := (hT t _).comp t h₁
    simpa only [comp_def, e.symm_apply_apply, mul_inv_cancel_left] using h₂
  refine ⟨hs, ?_⟩
  obtain ⟨y,hy⟩ := inverse_smooth_somewhere_of_homeomorph e hs
  intro x
  let g := e.symm y * (e.symm x)⁻¹
  have hxy : e (g * e.symm x) = y := by simp [g]
  have h₁ : ContMDiffAt (RI d) 𝓘(ℝ,E) ∞ e.symm (e (g * e.symm x)) := hxy.symm ▸ hy
  have h₂ := (contMDiff_mul_left (I := 𝓘(ℝ,E)) (n := ∞) (a := g⁻¹)).contMDiffAt.comp x
    (h₁.comp x (hT g x))
  simpa only [comp_def, e.symm_apply_apply, inv_mul_cancel_left] using h₂

/-- The dimension follows from the orbit map and its regularity. -/
theorem orbit_finrank (e : L ≃ₜ M)
    (h : ∀ g : L, MDifferentiable (CI d) (CI d) (fun x => e (g * e.symm x))) :
    Module.finrank ℝ E = Module.finrank ℝ (Coord d) :=
  finrank_eq_of_smooth_homeomorph e (regularOrbit e h).1

/-- Transport group operations from a real model of arbitrary dimension. -/
theorem lie_of_orbit_any {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Type} [Group L] [TopologicalSpace L] [ChartedSpace E L]
    [LieGroup 𝓘(ℝ,E) ∞ L]
    {M : Type} [Group M] [TopologicalSpace M] [ChartedSpace (Coord d) M]
    [IsManifold (RI d) ∞ M] (e : L ≃ₜ M) (he : ∀ g h, e (g * h) = e g * e h)
    (hs : ContMDiff 𝓘(ℝ,E) (RI d) ∞ e) (ht : ContMDiff (RI d) 𝓘(ℝ,E) ∞ e.symm) :
    LieGroup (RI d) ∞ M := by
  have h₁ : e 1 = 1 := by
    apply mul_left_cancel (a := e 1)
    rw [← he, one_mul, mul_one]
  have hi (g : L) : e g⁻¹ = (e g)⁻¹ := by
    apply mul_left_cancel (a := e g)
    rw [← he, mul_inv_cancel, h₁, mul_inv_cancel]
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have h := hs.comp ((contMDiff_mul 𝓘(ℝ,E) ∞ (G := L)).comp (ht.prodMap ht))
    simpa only [Function.comp_def, Prod.map, he, e.apply_symm_apply] using h
  · have h := hs.comp ht.inv
    simpa only [Function.comp_def, hi, e.apply_symm_apply] using h

/-- The complex charts give a real Lie atlas. No dimension is prescribed
for the auxiliary Lie atlas. -/
theorem regularTranslationsAny {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [cg : ChartedSpace (Coord d) G]
    [rg : IsManifold (RI d) ∞ G] [ig : IsManifold (CI d) 1 G]
    (hL : HasAnyLieAtlas G)
    (h : ∀ g : G, MDifferentiable (CI d) (CI d) (fun z => g * z)) :
    LieGroup (RI d) ∞ G := by
  obtain ⟨V, vnorm, vspace, vfin, old, hOld⟩ := hL
  obtain ⟨hs,ht⟩ := @regularOrbit d V vnorm vspace vfin G _ _ _ _ old hOld
    G _ _ cg rg ig (Homeomorph.refl G) h
  exact @lie_of_orbit_any d V vnorm vspace G _ _ old hOld G _ _ cg rg (Homeomorph.refl G)
    (fun _ _ => rfl) hs ht

/-- The equal-dimensional case follows immediately. -/
theorem regularTranslations {G : Type} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [cg : ChartedSpace (Coord d) G]
    [rg : IsManifold (RI d) ∞ G] [ig : IsManifold (CI d) 1 G]
    (hL : HasLieAtlas d G)
    (h : ∀ g : G, MDifferentiable (CI d) (CI d) (fun z => g * z)) :
    LieGroup (RI d) ∞ G := by
  refine regularTranslationsAny ?_ h
  obtain ⟨old,hOld⟩ := hL
  exact ⟨Coord d, inferInstance, inferInstance, inferInstance,
    old, hOld⟩

end HolomorphicExpanding
end
