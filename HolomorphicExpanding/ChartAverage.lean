import HolomorphicExpanding.SmoothAverage
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Local coordinates for regularizing an orbit

The same kernel has two uses. As a function of the group parameter it smooths a
continuous orbit. In complex coordinates it averages holomorphic maps close
to the identity on a common closed ball.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Function Metric
namespace HolomorphicExpanding
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Type} [Group L] [TopologicalSpace L] [T2Space L]
  [ChartedSpace E L] [LieGroup 𝓘(ℝ,E) ∞ L] [IsTopologicalGroup L]
  {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Coord d) M] [IsManifold (RI d) ∞ M] [IsManifold (CI d) 1 M]

omit [IsTopologicalGroup L] in
/-- A nonnegative normalized smooth kernel supported in a prescribed neighborhood. -/
theorem smallKernel [MeasurableSpace L] [BorelSpace L]
    (μ : Measure L) [μ.IsHaarMeasure] {U : Set L} (hU : U ∈ 𝓝 (1 : L)) :
    ∃ χ : L → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ tsupport χ ⊆ (chartAt E (1 : L)).source ∧
      (∀ g, 0 ≤ χ g) ∧ (∫ g, χ g ∂μ) = 1 := by
  obtain ⟨b, _, hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ,E)) (1 : L)).mem_iff.mp hU
  let I := ∫ g, b g ∂μ
  have hI : 0 < I := integral_pos_of_integrable_nonneg_ne_zero b.continuous
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
    (fun _ => b.nonneg) (b.eq_one.trans_ne one_ne_zero)
  let χ : L → ℝ := fun g => I⁻¹ * b g
  have hs : tsupport χ ⊆ tsupport b := tsupport_mul_subset_right
  have hc : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun _ : L => I⁻¹) := contMDiff_const
  refine ⟨χ, hc.smul b.contMDiff, ?_, hs.trans hb,
    hs.trans b.tsupport_subset_chartAt_source,
    fun g => mul_nonneg (inv_nonneg.mpr hI.le) b.nonneg, ?_⟩
  · exact b.hasCompactSupport.of_isClosed_subset isClosed_closure hs
  · exact (integral_const_mul I⁻¹ b).trans (inv_mul_cancel₀ hI.ne')

omit [IsManifold (CI d) 1 M] in
/-- Globalize target coordinates solely to make the Haar convolution defined
by a continuous integrand. The cut-off is identically one on a neighborhood. -/
theorem extendChart (y : M) :
    ∃ F : M → Coord d, Continuous F ∧ F =ᶠ[𝓝 y] (chartAt (Coord d) y) := by
  let b : SmoothBumpFunction (RI d) y := Classical.arbitrary _
  refine ⟨_, (b.contMDiff_smul (contMDiffOn_chart (I := RI d) (x := y))).continuous, ?_⟩
  filter_upwards [b.eventuallyEq_one] with z hz
  change b z = 1 at hz
  simp only [hz, one_smul]

omit [ChartedSpace E L] [LieGroup 𝓘(ℝ,E) ∞ L] [IsTopologicalGroup L] [T2Space L]
  [T2Space M] [IsManifold (RI d) ∞ M] in
/-- A continuous family of holomorphic maps through the identity admits a
common coordinate ball. We choose its radius before shrinking the parameter
neighborhood for the quantitative estimate. -/
theorem closeInChart (T : L → M → M) (hc : Continuous (uncurry T))
    (hi : ∀ x, T 1 x = x) (hh : ∀ g, MDifferentiable (CI d) (CI d) (T g))
    (y : M) (F : M → Coord d) (hf : Continuous F)
    (he : F =ᶠ[𝓝 y] chartAt (Coord d) y) :
    let b := chartAt (Coord d) y
    let a := b y
    let u := fun (g : L) (z : Coord d) => F (T g (b.symm z))
    ∃ r : ℝ, 0 < r ∧ ∃ U ∈ 𝓝 (1 : L), ∀ g ∈ U, ∀ z ∈ closedBall a (r+r),
      ContinuousAt (uncurry u) (g,z) ∧ DifferentiableAt ℂ (u g) z ∧
      ‖u g z - z‖ ≤ r / 4 := by
  intro b a u
  have ha : a ∈ b.target := mem_chart_target _ _
  have hy : b.symm a = y := b.left_inv (mem_chart_source _ _)
  let w : L × Coord d → M := fun p => T p.1 (b.symm p.2)
  have hw (g : L) (z : Coord d) (hz : z ∈ b.target) : ContinuousAt w (g,z) :=
    hc.continuousAt.comp (f := fun q : L × Coord d => (q.1, b.symm q.2))
      (continuousAt_fst.prodMk ((b.continuousAt_symm hz).comp continuousAt_snd))
  let S := b.source ∩ interior {x | F x = b x}
  have hS : S ∈ 𝓝 (w (1,a)) := by
    have h0 : w (1,a) = y := (hi _).trans hy
    rw [h0]
    exact inter_mem (b.open_source.mem_nhds (mem_chart_source _ _)) (interior_mem_nhds.mpr he)
  obtain ⟨U,hU,B,hB,hUB⟩ := mem_nhds_prod_iff.mp (hw 1 a ha hS)
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (b.open_target.mem_nhds ha))
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  let K := closedBall a (r+r)
  have hK : K ⊆ B ∩ b.target :=
    (closedBall_subset_ball (show r+r < R by unfold r; linarith)).trans hR'
  have hs (g : L) (hg : g ∈ U) (z : Coord d) (hz : z ∈ K) : T g (b.symm z) ∈ S :=
    hUB (show (g,z) ∈ U ×ˢ B from ⟨hg, (hK hz).1⟩)
  have hu (g : L) (z : Coord d) (hz : z ∈ K) : ContinuousAt (uncurry u) (g,z) :=
    hf.continuousAt.comp (hw g z (hK hz).2)
  let V := {p : L × Coord d | ‖u p.1 p.2 - p.2‖ < r / 4}
  have hv : {(1 : L)} ×ˢ K ⊆ interior V := by
    rintro ⟨g,z⟩ ⟨hg,hz⟩
    change g = 1 at hg
    subst g
    have h0 : u 1 z = z := by
      have h : F (T 1 (b.symm z)) = b (T 1 (b.symm z)) :=
        interior_subset (hs 1 (mem_of_mem_nhds hU) z hz).2
      exact h.trans (by rw [hi, b.right_inv (hK hz).2])
    apply mem_interior_iff_mem_nhds.mpr
    have hu' : ContinuousAt (fun p : L × Coord d => ‖u p.1 p.2 - p.2‖) (1,z) :=
      ((hu 1 z hz).sub continuousAt_snd).norm
    apply hu' (gt_mem_nhds _)
    change ‖u 1 z - z‖ < r / 4
    rw [h0, sub_self, norm_zero]
    exact div_pos hr (by norm_num)
  obtain ⟨P,Q,hP,_,hp,hq,hPQ⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_closedBall _ _) isOpen_interior hv
  refine ⟨r,hr,U ∩ P,inter_mem hU (hP.mem_nhds (hp (mem_singleton _))), ?_⟩
  intro g hg z hz
  have ht : (g,z) ∈ V := interior_subset (hPQ (show (g,z) ∈ P ×ˢ Q from ⟨hg.2,hq hz⟩))
  refine ⟨hu g z hz, ?_, le_of_lt ht⟩
  have hzt := (hK hz).2
  have hgz := hs g hg.1 z hz
  have H := ((mdifferentiableAt_iff_of_mem_source (x := y) (y := y)
    (b.map_target hzt) hgz.1).mp (hh g (b.symm z))).2
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at H
  change DifferentiableAt ℂ (fun v => b (T g (b.symm v))) (b (b.symm z)) at H
  rw [b.right_inv hzt] at H
  apply H.congr_of_eventuallyEq
  have hcont := (hh g (b.symm z)).continuousAt.comp (b.continuousAt_symm hzt)
  exact hcont (mem_interior_iff_mem_nhds.mp hgz.2)

end HolomorphicExpanding
end
