import HolomorphicExpanding.RigidityCore
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The distance of a smooth Riemannian metric

Extended distances are finite on a connected manifold. We pass to a metric
space preserving the given topology, and describe its distance by ordinary
continuously differentiable curves on the real line.
-/
noncomputable section
open scoped ENNReal Topology ContDiff Manifold
open MeasureTheory Set Filter
namespace HolomorphicExpanding
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Coord d) Y]
  [IsManifold (RI d) ∞ Y]

/-- Riemannian length on the unit interval in the supplied metric. -/
def curveLength (m : SmoothMetric d Y) (γ : ℝ → Y) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, ENNReal.ofReal
    (Real.sqrt (m.inner (γ t) (mfderiv 𝓘(ℝ,ℝ) (RI d) γ t 1)
      (mfderiv 𝓘(ℝ,ℝ) (RI d) γ t 1)))

open Bundle Manifold Metric

/-- In an extended metric space finite-distance components are clopen. -/
private theorem connected_edist_ne_top {Z : Type} [EMetricSpace Z] [ConnectedSpace Z]
    (x y : Z) : edist x y ≠ ⊤ := by
  rw [← lt_top_iff_ne_top, ← mem_eball]
  exact isPreconnected_univ.subset_isClopen isClopen_eball_top
    ⟨y, mem_univ _, by simp⟩ (mem_univ x)

/-- Identification of our explicit square-root integrand with the extended
norm on the Riemannian tangent bundle. -/
theorem curveLength_eq_pathELength (m : SmoothMetric d Y) (γ : ℝ → Y) :
    letI : RiemannianBundle (fun y : Y => TangentSpace (RI d) y) :=
      ⟨m.toContinuousRiemannianMetric.toRiemannianMetric⟩
    curveLength m γ = pathELength (RI d) γ 0 1 := by
  let : RiemannianBundle (fun y : Y => TangentSpace (RI d) y) :=
    ⟨m.toContinuousRiemannianMetric.toRiemannianMetric⟩
  rw [curveLength, pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  dsimp only
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

variable [T3Space Y] [ConnectedSpace Y]

/-- The length metric induces, definitionally, the original topology. -/
@[reducible] def riemMetricSpace (m : SmoothMetric d Y) : MetricSpace Y :=
  letI : RiemannianBundle (fun y : Y => TangentSpace (RI d) y) :=
    ⟨m.toContinuousRiemannianMetric.toRiemannianMetric⟩
  letI : EMetricSpace Y := EMetricSpace.ofRiemannianMetric (RI d) Y
  EMetricSpace.toMetricSpace connected_edist_ne_top

/-- The strict distance bound is equivalent to a strict length bound along a
globally defined C¹ curve with prescribed endpoints. -/
theorem riem_lt_iff (m : SmoothMetric d Y) (x y : Y) (r : ℝ≥0∞) :
    letI := riemMetricSpace m
    edist x y < r ↔ ∃ γ : ℝ → Y, γ 0 = x ∧ γ 1 = y ∧
      ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 γ ∧ curveLength m γ < r := by
  let : RiemannianBundle (fun y : Y => TangentSpace (RI d) y) :=
    ⟨m.toContinuousRiemannianMetric.toRiemannianMetric⟩
  change riemannianEDist (RI d) x y < r ↔ _
  constructor
  · intro h
    obtain ⟨γ,hx,hy,hγ,hl,_⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt h zero_lt_one
    exact ⟨γ,hx,hy,hγ,(curveLength_eq_pathELength m γ).trans_lt hl⟩
  · rintro ⟨γ,hx,hy,hγ,hl⟩
    exact (riemannianEDist_le_pathELength hγ.contMDiffOn hx hy zero_le_one).trans_lt
      ((curveLength_eq_pathELength m γ).symm.trans_lt hl)

end HolomorphicExpanding
end
