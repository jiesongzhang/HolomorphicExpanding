import HolomorphicExpanding.BaseCoords
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.CompactOpen

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Metric
namespace HolomorphicExpanding

set_option autoImplicit false
set_option maxHeartbeats 800000

section Weierstrass

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Cauchy estimate on complex lines. The dimension is arbitrary. -/
theorem cauchyBound {a x : E} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hx : x ∈ ball a r) {u : E → V}
    (hu : ∀ y ∈ closedBall a (r + r), DifferentiableAt ℂ u y)
    (hub : ∀ y ∈ closedBall a (r + r), ‖u y‖ ≤ C) :
    ‖fderiv ℂ u x‖ ≤ C / r := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hC hr.le)
  intro v hv
  let l : ℂ → E := fun t => x + t • v
  have ld (t : ℂ) : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const v).const_add x
  have lincl (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) r) : l t ∈ closedBall a (r + r) := by
    rw [mem_closedBall]
    refine (dist_triangle (l t) x a).trans (add_le_add ?_ (mem_ball.mp hx).le)
    simpa [l, dist_eq_norm, norm_smul, hv] using (mem_closedBall.mp ht)
  have hd (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) r) :
      DifferentiableAt ℂ (u ∘ l) t :=
    (hu _ (lincl t ht)).comp t (ld t).differentiableAt
  have he : HasDerivAt (u ∘ l) (fderiv ℂ u x v) 0 := by
    have h := (hu _ (lincl 0 (mem_closedBall_self hr.le))).hasFDerivAt.comp_hasDerivAt
      0 (ld 0)
    simpa only [show l 0 = x by simp [l]] using h
  rw [← he.deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · exact ⟨fun t ht => (hd t (ball_subset_closedBall ht)).differentiableWithinAt,
      fun t ht => (hd t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt⟩
  · exact fun t ht => hub _ (lincl t (sphere_subset_closedBall ht))

/-- Uniform convergence on one closed ball suffices at its centre. -/
theorem differentiableAt_uniformLimit [CompleteSpace V] {a : E} {r : ℝ}
    (hr : 0 < r) {u : ℕ → E → V} {v : E → V}
    (hc : TendstoUniformlyOn u v atTop (closedBall a (r + r)))
    (hu : ∀ n, ∀ y ∈ closedBall a (r + r), DifferentiableAt ℂ (u n) y) :
    DifferentiableAt ℂ v a := by
  let D := fun n => fderiv ℂ (u n)
  have hD : UniformCauchySeqOn D atTop (ball a r) := by
    refine Metric.uniformCauchySeqOn_iff.mpr ?_
    intro ε hε
    have ht : 0 < ε / 2 * r := mul_pos (half_pos hε) hr
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc.uniformCauchySeqOn _ ht
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    have hsub (z) (hz : z ∈ closedBall a (r + r)) :
        DifferentiableAt ℂ (u m - u n) z :=
      (hu m z hz).sub (hu n z hz)
    have hbound (z) (hz : z ∈ closedBall a (r + r)) :
        ‖(u m - u n) z‖ ≤ ε / 2 * r := by
      simpa [dist_eq_norm] using (hN m hm n hn z hz).le
    have h := cauchyBound hr ht.le hx hsub hbound
    have hz := (closedBall_subset_closedBall (le_add_of_nonneg_right hr.le))
      (ball_subset_closedBall hx)
    rw [fderiv_sub (hu m _ hz) (hu n _ hz), mul_div_cancel_right₀ _ hr.ne'] at h
    rw [dist_eq_norm]
    exact h.trans_lt (half_lt_self hε)
  let w (x : E) := limUnder atTop fun n => D n x
  have hw : TendstoUniformlyOn D w atTop (ball a r) := by
    apply hD.tendstoUniformlyOn_of_tendsto
    intro x hx
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (hD.cauchySeq hx)
    unfold w
    rw [hy.limUnder_eq]
    exact hy
  have hs : ball a r ⊆ closedBall a (r + r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (le_add_of_nonneg_right hr.le))
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hw
    (fun n z hz => (hu n z (hs hz)).hasFDerivAt)
    (fun z hz => hc.tendsto_at (hs hz)) (mem_ball_self hr)).differentiableAt

end Weierstrass


section Families

variable {P E V : Type*} [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace V]

/-- Joint continuity along a compact slice gives uniform convergence on that slice. -/
theorem uniform_slice {W : Type*} [MetricSpace W] {T : P → E → W}
    {K : Set E} (hK : IsCompact K) {p : P} {u : ℕ → P} (hu : Tendsto u atTop (𝓝 p))
    (hc : ∀ x ∈ K, ContinuousAt (uncurry T) (p, x)) :
    TendstoUniformlyOn (fun n => T (u n)) (T p) atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  let s := {w : P × E | dist (T p w.2) (T w.1 w.2) < ε}
  have h : {p} ×ˢ K ⊆ interior s := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    change t = p at ht
    subst t
    apply mem_interior_iff_mem_nhds.mpr
    have h₁ : ContinuousAt (fun w : P × E => T p w.2) (p,x) :=
      (hc x hx).comp (x := (p,x)) (f := fun w : P × E => (p,w.2))
        (continuousAt_const.prodMk continuousAt_snd)
    have h₂ : ContinuousAt (fun w : P × E => dist (T p w.2) (T w.1 w.2)) (p,x) :=
      h₁.dist (hc x hx)
    exact h₂ (gt_mem_nhds (by simpa using hε))
  obtain ⟨U, W', hU, _, hp, hW, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior h
  filter_upwards [hu.eventually (hU.eventually_mem (hp (mem_singleton p)))] with n hn
  exact fun x hx => (show (u n,x) ∈ s from interior_subset (hsub (show (u n,x) ∈ U ×ˢ W' from ⟨hn,hW hx⟩)))

end Families

end HolomorphicExpanding
end
