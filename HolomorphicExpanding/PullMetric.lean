import HolomorphicExpanding.RigidityCore

/-!
# Smooth Riemannian metrics in lifted charts

The preferred coordinates of a lifted point are the preferred coordinates of
its projection. Inverse charts agree after projection on the chosen sheet.
This local equality identifies the tangent coordinate changes and allows a
smooth metric to be pulled back without changing its matrix.
-/

noncomputable section
namespace HolomorphicExpanding

open scoped Manifold ContDiff Topology
open Bundle Function Set Filter

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] {p : Y → X} (hp : IsLocalHomeomorph p)

theorem lifted_chart_apply (a y : Y) :
    letI := liftedAtlas (Coord d) hp
    chartAt (Coord d) a y = chartAt (Coord d) (p a) (p y) := by
  let := liftedAtlas (Coord d) hp
  change chartAt (Coord d) (p a) (sheet hp a y) = _
  rw [← sheet_eq hp a]

theorem lifted_chart_mem (a y : Y) :
    letI := liftedAtlas (Coord d) hp
    y ∈ (chartAt (Coord d) a).source → p y ∈ (chartAt (Coord d) (p a)).source := by
  let := liftedAtlas (Coord d) hp
  intro hy
  have h : sheet hp a y ∈ (chartAt (Coord d) (p a)).source := hy.2
  rwa [← sheet_eq hp a] at h

theorem lifted_chart_inverse (a : Y) (z : Coord d) :
    letI := liftedAtlas (Coord d) hp
    z ∈ (chartAt (Coord d) a).target →
      p ((chartAt (Coord d) a).symm z) = (chartAt (Coord d) (p a)).symm z := by
  let := liftedAtlas (Coord d) hp
  intro hz
  let b := chartAt (Coord d) (p a)
  change p ((sheet hp a).symm (b.symm z)) = b.symm z
  exact (congrFun (sheet_eq hp a) _).trans ((sheet hp a).right_inv hz.2)

/-- The projection in the lifted charts is smooth. -/
theorem projection_smooth :
    letI := liftedAtlas (Coord d) hp
    ContMDiff (RI d) (RI d) ∞ p := by
  let := liftedAtlas (Coord d) hp
  intro y
  let a := chartAt (Coord d) y
  let b := chartAt (Coord d) (p y)
  rw [contMDiffAt_iff, ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]
  refine ⟨hp.continuous.continuousAt, ?_⟩
  change ContDiffAt ℝ ∞ (fun z => b (p (a.symm z))) (a y)
  apply contDiffAt_id.congr_of_eventuallyEq
  filter_upwards [a.open_target.mem_nhds (mem_chart_target _ _)] with z hz
  rw [lifted_chart_inverse hp y z hz]
  exact b.right_inv hz.1

section Curves
variable {u : ℝ → Y}

theorem lift_real_curve (hu : Continuous u) (hc : ContMDiff 𝓘(ℝ, ℝ) (RI d) 1 (p ∘ u)) :
    letI := liftedAtlas (Coord d) hp
    ContMDiff 𝓘(ℝ, ℝ) (RI d) 1 u := by
  let := liftedAtlas (Coord d) hp
  intro t
  refine contMDiffAt_iff.mpr ⟨hu.continuousAt, ?_⟩
  have h := (contMDiffAt_iff.mp (hc t)).2
  convert! h using 1
  funext z
  exact lifted_chart_apply hp (u t) (u z)

private theorem lifted_curve_written (t : ℝ) :
    letI := liftedAtlas (Coord d) hp
    writtenInExtChartAt 𝓘(ℝ,ℝ) (RI d) t u =
      writtenInExtChartAt 𝓘(ℝ,ℝ) (RI d) t (p ∘ u) := by
  let := liftedAtlas (Coord d) hp
  funext z
  exact lifted_chart_apply hp (u t) (u z)

theorem lift_real_curve_mdiff (hu : Continuous u) (hc : MDifferentiable 𝓘(ℝ, ℝ) (RI d) (p ∘ u)) :
    letI := liftedAtlas (Coord d) hp
    MDifferentiable 𝓘(ℝ, ℝ) (RI d) u := by
  let := liftedAtlas (Coord d) hp
  intro t
  rw [mdifferentiableAt_iff, lifted_curve_written hp t]
  exact ⟨hu.continuousAt, ((mdifferentiableAt_iff _ _).mp (hc t)).2⟩

/-- In the model vector space, lifting a differentiable curve preserves its velocity. -/
theorem lift_real_curve_mfderiv (hu : Continuous u)
    (hc : MDifferentiable 𝓘(ℝ, ℝ) (RI d) (p ∘ u)) (t : ℝ) :
    letI := liftedAtlas (Coord d) hp
    (mfderiv 𝓘(ℝ, ℝ) (RI d) u t : ℝ →L[ℝ] Coord d) =
      mfderiv 𝓘(ℝ, ℝ) (RI d) (p ∘ u) t := by
  let := liftedAtlas (Coord d) hp
  have h := lift_real_curve_mdiff hp hu hc
  rw [(h t).mfderiv, (hc t).mfderiv, lifted_curve_written hp t]
  rfl

end Curves

variable [IsManifold (RI d) ∞ X]

/-- Tangent coordinate changes agree on a sheet with the changes downstairs. -/
theorem symm_pull (a y : Y) :
    letI := liftedAtlas (Coord d) hp
    letI := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
    y ∈ (chartAt (Coord d) a).source →
    ((trivializationAt (Coord d) (TangentSpace (RI d)) a).symmL ℝ y : Coord d →L[ℝ] Coord d) =
    (trivializationAt (Coord d) (TangentSpace (RI d)) (p a)).symmL ℝ (p y) := by
  let := liftedAtlas (Coord d) hp
  let := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
  intro hy
  have ht := lifted_chart_mem (d := d) hp a y hy
  rw [TangentBundle.symmL_trivializationAt_eq_core hy,
    TangentBundle.symmL_trivializationAt_eq_core ht,
    tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart]
  let b := chartAt (Coord d) a
  let c := chartAt (Coord d) (p a)
  change fderivWithin ℝ ((⇑(chartAt (Coord d) y)) ∘ (⇑b.symm)) (range (RI d)) (b y) =
    fderivWithin ℝ ((⇑(chartAt (Coord d) (p y))) ∘ (⇑c.symm)) (range (RI d)) (c (p y))
  have hby : b y = c (p y) := lifted_chart_apply hp a y
  rw [← hby]
  apply Filter.EventuallyEq.fderivWithin_eq_of_nhds
  filter_upwards [b.open_target.mem_nhds (b.map_source hy)] with z hz
  exact (lifted_chart_apply hp y (b.symm z)).trans
    (congrArg (chartAt (Coord d) (p y)) (lifted_chart_inverse hp a z hz))

theorem pulled_form (m : SmoothMetric d X) (a y : Y) :
    letI := liftedAtlas (Coord d) hp
    letI := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
    y ∈ (chartAt (Coord d) a).source →
    formInChart (d := d) a y (m.inner (p y)) = formInChart (p a) (p y) (m.inner (p y)) := by
  let := liftedAtlas (Coord d) hp
  let := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
  intro hy
  have ht := lifted_chart_mem (d := d) hp a y hy
  ext v w
  erw [formInChart_apply a y hy, formInChart_apply (p a) (p y) ht]
  have h := symm_pull (d := d) hp a y hy
  exact congrArg₂ (fun v w : Coord d => m.inner (p y) v w)
    (DFunLike.congr_fun h v) (DFunLike.congr_fun h w)

/-- Pullback of a smooth Riemannian metric along a local homeomorphism using
the lifted smooth structure on its domain. -/
def pullMetric (m : SmoothMetric d X) :
    letI := liftedAtlas (Coord d) hp
    letI := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
    SmoothMetric d Y := by
  let := liftedAtlas (Coord d) hp
  let := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
  refine ⟨fun y => m.inner (p y), fun y => m.symm (p y), fun y => m.pos (p y),
    fun y => m.isVonNBounded (p y), ?_⟩
  intro a
  have hm := m.contMDiff (p a)
  erw [contMDiffAt_section_iff] at hm ⊢
  have he := projection_smooth (d := d) hp a
  apply (hm.comp a he).congr_of_eventuallyEq
  filter_upwards [(chartAt (Coord d) a).open_source.mem_nhds
    (mem_chart_source (Coord d) a)] with y hy
  exact pulled_form hp m a y hy

end HolomorphicExpanding
end
