import HolomorphicExpanding.InverseSomewhere

open scoped Manifold ContDiff
open Module

namespace HolomorphicExpanding
set_option autoImplicit false
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]

/-- A homeomorphism smooth in just one direction forces equal dimensions. -/
theorem finrank_eq_of_smooth_homeomorph {L M : Type} [Nonempty L]
    [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace E L]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ,E) ∞ L] [IsManifold 𝓘(ℝ,F) ∞ M]
    (e : L ≃ₜ M) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ e) :
    finrank ℝ E = finrank ℝ F := by
  obtain ⟨y,hy⟩ := inverse_smooth_somewhere_of_homeomorph e hs
  have h₁ := hs.mdifferentiable (by simp) (e.symm y)
  have h₂ := hy.mdifferentiableAt (by simp)
  let f : E →L[ℝ] F := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) e (e.symm y)
  let g : F →L[ℝ] E := mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) e.symm y
  have hfg : f.comp g = ContinuousLinearMap.id ℝ F := by
    have h := mfderiv_comp y h₁ h₂
    rw [e.self_comp_symm,mfderiv_id] at h
    exact h.symm
  have hgf : g.comp f = ContinuousLinearMap.id ℝ E := by
    have h := mfderiv_comp_of_eq h₂ h₁ (e.apply_symm_apply y)
    rw [e.symm_comp_self,mfderiv_id,e.apply_symm_apply] at h
    exact h.symm
  exact (LinearEquiv.ofBijective f.toLinearMap
    ⟨(ContinuousLinearMap.leftInverse_of_comp hgf).injective,
      (ContinuousLinearMap.leftInverse_of_comp hfg).surjective⟩).finrank_eq
end HolomorphicExpanding
