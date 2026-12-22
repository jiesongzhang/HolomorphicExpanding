import HolomorphicExpanding.PullMetric
import HolomorphicExpanding.CurveExpansion
import HolomorphicExpanding.CoverGeometry

/-!
# Metric geometry of the universal cover of an expanding map

We start with a topological universal covering, use the actual Riemannian
metric witnessing expansion, and obtain a globally contracting inverse lift.
-/
noncomputable section
open scoped Manifold ContDiff NNReal
open MeasureTheory Function
namespace HolomorphicExpanding
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coord d) X]
  [IsManifold (RI d) ∞ X] {Y : Type} [TopologicalSpace Y] {p : Y → X}

theorem liftedLength (hp : IsLocalHomeomorph p) (m : SmoothMetric d X)
    (γ : ℝ → Y) (hc : Continuous γ) (hγ : ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 (p ∘ γ)) :
    letI := liftedAtlas (Coord d) hp
    letI := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
    curveLength (pullMetric hp m) γ = curveLength m (p ∘ γ) := by
  let := liftedAtlas (Coord d) hp
  let := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
  unfold curveLength
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _
  have h := DFunLike.congr_fun (lift_real_curve_mfderiv hp hc
    (hγ.mdifferentiable one_ne_zero) t) (1 : ℝ)
  exact congrArg (fun v : Coord d => ENNReal.ofReal (Real.sqrt (m.inner (p (γ t)) v v))) h

theorem pulledDistance [T3Space Y] [ConnectedSpace Y]
    (hp : IsLocalHomeomorph p) (m : SmoothMetric d X) :
    letI := liftedAtlas (Coord d) hp
    letI := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
    letI := riemMetricSpace (pullMetric hp m)
    MeasuresLiftedLengths p m := by
  let := liftedAtlas (Coord d) hp
  let := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
  let := riemMetricSpace (pullMetric hp m)
  intro x y r
  rw [riem_lt_iff (pullMetric hp m) x y r]
  constructor
  · rintro ⟨γ,hx,hy,hγ,hl⟩
    have hc := ((projection_smooth (d := d) hp).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).comp hγ
    exact ⟨γ,hx,hy,hγ.continuous,hc,(liftedLength hp m γ hγ.continuous hc).symm.trans_lt hl⟩
  · rintro ⟨γ,hx,hy,hc,hγ,hl⟩
    exact ⟨γ,hx,hy,lift_real_curve hp hc hγ,(liftedLength hp m γ hc hγ).trans_lt hl⟩

/-- No dynamical assumption on the covering projection. -/
theorem Expanding.onUniversalCover [T2Space X] [ConnectedSpace X] [CompactSpace X]
    [T3Space Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {f : X → X} (hf : Expanding d f) (hp : IsCoveringMap p) (hs : Surjective p) :
    Nonempty (CoverGeometry f) := by
  obtain ⟨F,hF⟩ := covering_lift_homeomorph hp hs hf.covering.1
  obtain ⟨m,k,hk,he⟩ := hf.lengthExpansion
  let hl := hp.isLocalHomeomorph
  let := liftedAtlas (Coord d) hl
  let := liftedManifold (𝕜 := ℝ) (E := Coord d) hl ∞
  let := riemMetricSpace (pullMetric hl m)
  have h : MeasuresLiftedLengths p m := pulledDistance hl m
  exact ⟨{
    Y := Y
    p := p
    covering := hp
    onto := hs
    iso := fun g => h.deck_isometry g.val g.property
    F := F
    lift := hF
    c := k⁻¹
    contracting := h.contracting hp.continuous hf hk he F hF }⟩

end HolomorphicExpanding
end
