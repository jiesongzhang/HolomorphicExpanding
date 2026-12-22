import HolomorphicExpanding.AnyLieAtlas
import HolomorphicExpanding.PolyBasic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# A global smooth chart for polynomial group laws
-/

noncomputable section
open scoped Manifold ContDiff
open TopologicalSpace
namespace HolomorphicExpanding.HallReal
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- In a global system of real coordinates, polynomial multiplication and
inversion give a finite-dimensional Lie group on a contractible space. -/
theorem lie_atlas {I G : Type} [Group G] [TopologicalSpace G] [Fintype I]
    (E : G ≃ₜ (I → ℝ))
    (hm : ∀ i, Pol (fun x : I ⊕ I → ℝ =>
      E (E.symm (fun k => x (.inl k)) * E.symm (fun k => x (.inr k))) i))
    (hv : ∀ i, Pol (fun x : I → ℝ => E ((E.symm x)⁻¹) i)) :
    HasAnyLieAtlas G ∧ T2Space G ∧ SecondCountableTopology G ∧ SimplyConnectedSpace G := by
  have := E.contractibleSpace
  refine ⟨?_,E.symm.t2Space,E.secondCountableTopology,inferInstance⟩
  let A := 𝓘(ℝ,I → ℝ)
  let : ChartedSpace (I → ℝ) G := E.toOpenPartialHomeomorph.singletonChartedSpace rfl
  have : IsManifold A ∞ G := E.toOpenPartialHomeomorph.isManifold_singleton rfl
  have hE : ContMDiff A A ∞ E := by
    apply contMDiffOn_univ.mp
    exact contMDiffOn_chart (I := A) (x := (1 : G))
  have hS : ContMDiff A A ∞ E.symm := by
    apply contMDiffOn_univ.mp
    exact contMDiffOn_chart_symm (I := A) (x := (1 : G))
  refine ⟨I → ℝ,inferInstance,inferInstance,inferInstance,‹ChartedSpace (I → ℝ) G›,
    { toIsManifold := ‹IsManifold A ∞ G›, contMDiff_mul := ?_, contMDiff_inv := ?_ }⟩
  · let u (p : G × G) : I ⊕ I → ℝ := Sum.elim (E p.1) (E p.2)
    have hu : ContMDiff (A.prod A) 𝓘(ℝ,I ⊕ I → ℝ) ∞ u := by
      apply contMDiff_pi_module_iff.mpr
      rintro (i | i)
      · exact (contMDiff_pi_module_iff.mp hE i).comp contMDiff_fst
      · exact (contMDiff_pi_module_iff.mp hE i).comp contMDiff_snd
    have hf : ContMDiff (A.prod A) A ∞ (fun p : G × G => E (p.1 * p.2)) := by
      apply contMDiff_pi_module_iff.mpr
      intro i
      simpa only [Function.comp_def, u, Sum.elim_inl, Sum.elim_inr, E.symm_apply_apply] using
        (hm i).smooth.contMDiff.comp hu
    simpa only [Function.comp_def,E.symm_apply_apply] using hS.comp hf
  · have hf : ContMDiff A A ∞ (fun x : I → ℝ => E ((E.symm x)⁻¹)) :=
      (contDiff_pi.mpr fun i => (hv i).smooth).contMDiff
    simpa only [Function.comp_def,E.symm_apply_apply] using hS.comp (hf.comp hE)

end HolomorphicExpanding.HallReal
end
