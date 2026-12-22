import HolomorphicExpanding.BaseCoords
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Smoothing along the Lie group

The continuous factor in a convolution need not be differentiable. On a fixed compact
set we push the measure forward by the graph of this factor in one coordinate chart.
The resulting integral has a smooth integrand in both variables.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function MeasureTheory

namespace HolomorphicExpanding

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem smoothIntegralGraph
    {L : Type} [TopologicalSpace L] [T2Space L] [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [IsFiniteMeasureOnCompacts μ]
    {K : Set L} (hK : IsCompact K)
    {p : L → E × Coord d} (hp : ContinuousOn p K)
    {u : Set E} (hu : IsOpen u)
    {C : E → E × Coord d → Coord d}
    (hC : ContDiffOn ℝ ∞ C.uncurry (u ×ˢ (p '' K))) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ g in K, C x (p g) ∂μ) u := by
  let : MeasurableSpace (E × Coord d) := borel _
  let : BorelSpace (E × Coord d) := ⟨rfl⟩
  let ν := (μ.restrict K).map p
  have hQ := hK.image_of_continuousOn hp
  have hm : AEMeasurable p (μ.restrict K) := hp.aemeasurable hK.measurableSet
  have : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hν : ν.restrict (p '' K) = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff hm hQ.measurableSet).mpr
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with g hg
    exact mem_image_of_mem p hg
  have hc : ContDiffOn ℝ ∞ (fun x ↦ ∫ y in p '' K, C x y ∂ν) u :=
    ContDiffOn.parametric_integral hu hQ (Subset.refl _) hC (measure_ne_top _ _)
  refine hc.congr fun x hx ↦ ?_
  have hcx : ContinuousOn (C x) (p '' K) :=
    hC.continuousOn.comp (f := fun y => (x, y))
      (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)
  have hm' : AEStronglyMeasurable (C x) (ν.restrict (p '' K)) :=
    hcx.aestronglyMeasurable hQ.measurableSet
  rw [hν] at hm' ⊢
  exact (integral_map hm hm').symm

variable {L : Type} [Group L] [TopologicalSpace L] [T2Space L]
    [ChartedSpace E L] [LieGroup 𝓘(ℝ,E) ∞ L]
    [IsTopologicalGroup L] [MeasurableSpace L] [BorelSpace L]

/-- Convolution with a smooth kernel supported within the identity chart smooths
a continuous vector-valued function at the identity. Only left invariance is used. -/
theorem smoothAverage_one (μ : Measure L) [μ.IsHaarMeasure]
    {χ : L → ℝ} (hχ : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ, ℝ) ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ (chartAt E (1 : L)).source)
    {F : L → Coord d} (hF : Continuous F) :
    ContMDiffAt 𝓘(ℝ,E) (RI d) ∞ (fun t ↦ ∫ g, χ g • F (g⁻¹ * t) ∂μ) (1 : L) := by
  let a := chartAt E (1 : L)
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace E L
  obtain ⟨K, hK, hK₁, hK₂⟩ := exists_compact_between hc a.open_source hs
  let s := {q : L × L | q.1⁻¹ * q.2 ∈ interior K}
  have ho : IsOpen s := isOpen_interior.preimage (continuous_fst.inv.mul continuous_snd)
  have hsub : {(1 : L)} ×ˢ tsupport χ ⊆ s := by
    rintro ⟨t, g⟩ ⟨ht, hg⟩
    change t = 1 at ht
    change t⁻¹ * g ∈ interior K
    simpa only [ht, inv_one, one_mul] using hK₁ hg
  obtain ⟨U, V, hU, _, h1, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hc ho hsub
  let p : L → E × Coord d := fun g ↦ (a g, F g⁻¹)
  have hp : ContinuousOn p K :=
    (a.continuousOn.mono hK₂).prodMk (hF.comp continuous_inv).continuousOn
  let C : E → E × Coord d → Coord d :=
    fun x y ↦ χ (a.symm x * a.symm y.1) • y.2
  have hc' : ContDiffOn ℝ ∞ C.uncurry (a.target ×ˢ (p '' K)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy' : y.1 ∈ a.target := by
      obtain ⟨g, hg, rfl⟩ := hy
      exact a.map_source (hK₂ hg)
    have hinv : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a.symm a.target :=
      contMDiffOn_chart_symm
    have hx' := hinv.contMDiffAt (a.open_target.mem_nhds hx)
    have hy'' := hinv.contMDiffAt (a.open_target.mem_nhds hy')
    have ht₁ : ContMDiffAt 𝓘(ℝ, E × E × Coord d) 𝓘(ℝ,E) ∞
        (fun w ↦ a.symm w.1) (x, y) :=
      hx'.comp _ (contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst)
    have ht₂ : ContMDiffAt 𝓘(ℝ, E × E × Coord d) 𝓘(ℝ,E) ∞
        (fun w ↦ a.symm w.2.1) (x, y) :=
      hy''.comp (x, y) (f := fun w : E × E × Coord d => w.2.1)
        (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd.fst)
    have ht : ContDiffAt ℝ ∞
        (fun w : E × E × Coord d ↦ χ (a.symm w.1 * a.symm w.2.1)) (x, y) :=
      contMDiffAt_iff_contDiffAt.mp ((hχ _).comp _ (ht₁.mul ht₂))
    exact (ht.smul contDiffAt_snd.snd).contDiffWithinAt
  have ha : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ a (1 : L) :=
    contMDiffOn_chart.contMDiffAt (a.open_source.mem_nhds (mem_chart_source _ _))
  have hf := (smoothIntegralGraph μ hK hp a.open_target hc').contDiffAt
    (a.open_target.mem_nhds (mem_chart_target _ _))
  have hcomp := (contMDiffAt_iff_contDiffAt.mpr hf).comp (1 : L) ha
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds (h1 (mem_singleton _)),
    a.open_source.mem_nhds (mem_chart_source _ _)] with t ht ht'
  change (∫ g, χ g • F (g⁻¹ * t) ∂μ) = ∫ g in K, C (a t) (p g) ∂μ
  calc
    _ = ∫ g, χ (t * g) • F ((t * g)⁻¹ * t) ∂μ :=
      (integral_mul_left_eq_self (μ := μ) (fun g => χ g • F (g⁻¹ * t)) t).symm
    _ = ∫ g, χ (t * g) • F g⁻¹ ∂μ := by simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    _ = ∫ g in K, χ (t * g) • F g⁻¹ ∂μ := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro g hg
      have hz : χ (t * g) = 0 := by
        by_contra hne
        have hv : t * g ∈ V := hV (subset_tsupport χ (show t * g ∈ support χ from hne))
        have hi : t⁻¹ * (t * g) ∈ interior K := hUV (show (t, t * g) ∈ U ×ˢ V from ⟨ht, hv⟩)
        exact hg (interior_subset (by simpa only [inv_mul_cancel_left] using hi))
      rw [hz, zero_smul]
    _ = _ := by
      apply setIntegral_congr_fun hK.measurableSet
      intro g hg
      simp only [C, p, a.left_inv ht', a.left_inv (hK₂ hg)]

end HolomorphicExpanding
end
