import HolomorphicExpanding.HallSection
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Continuous extension of lattice endomorphisms

For an endomorphism with finite-index image the polynomial extension has
a smooth right inverse. Its image is closed because it is a section and
open by the inverse function theorem, so the section is surjective.
-/

noncomputable section
namespace HolomorphicExpanding
open Function Filter Topology
open scoped ContDiff
set_option autoImplicit false

namespace HallReal

private theorem smooth_section {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V] {f g : V → V}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : LeftInverse f g) :
    Surjective g := by
  have ho : IsOpen (Set.range g) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x,rfl⟩
    have hds := hg.hasStrictFDerivAt (x := x) (by simp)
    have hd := (hf.hasStrictFDerivAt (x := g x) (by simp)).hasFDerivAt.comp x
      hds.hasFDerivAt
    rw [show f ∘ g = id from funext h] at hd
    have hl : LeftInverse (fderiv ℝ f (g x)) (fderiv ℝ g x) := by
      intro y
      exact congrArg (fun u : V →L[ℝ] V => u y) (hd.unique (hasFDerivAt_id _))
    have hr : (fderiv ℝ g x).toLinearMap.range = ⊤ :=
      LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hl.injective)
    rw [← hds.map_nhds_eq_of_surj hr]
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall fun y => Set.mem_range_self y)
  have hc : IsClopen (Set.range g) := ⟨h.isClosed_range hf.continuous hg.continuous,ho⟩
  exact Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty g))

variable {I M G : Type} [Group M] [Group G] [TopologicalSpace G] [Finite I]
  (e : M ≃ (I → ℤ)) (h : Hall e) (E : G ≃ₜ (I → ℝ)) (j : M →* G)
  (hj : ∀ x, E (j x) = icast (e x)) (hm : PMul E) (p : Power E)

include h hj hm p in
theorem automorphism (φ : M →* M) (hφ : Family e (fun x => φ (e.symm x)))
    (hfi : φ.range.FiniteIndex) :
    ∃ A : G ≃* G, Continuous A ∧ Continuous A.symm ∧ ∀ x, A (j x) = j (φ x) := by
  let _ := Fintype.ofFinite I
  obtain ⟨F,hF,hFj⟩ := endomorphism e E j hj hm φ hφ
  have hc : Continuous F := by
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
      hF.continuous.comp E.continuous
  obtain ⟨v,hv,hv'⟩ := section_of_finiteIndex e h E j hj hm p φ hfi F hc hFj
  have hs : Surjective (fun x => E (v x)) := by
    apply smooth_section hF.smooth hv.smooth
    intro x
    simp only [Homeomorph.symm_apply_apply,hv',Homeomorph.apply_symm_apply]
  have hi : LeftInverse (v ∘ E) F := by
    intro x
    obtain ⟨y,hy⟩ := hs (E x)
    have he : v y = x := E.injective hy
    rw [← he,hv',Function.comp_apply,Homeomorph.apply_symm_apply]
  have hr : RightInverse (v ∘ E) F := fun x => (hv' (E x)).trans (E.symm_apply_apply x)
  let A : G ≃* G := { F with invFun := v ∘ E, left_inv := hi, right_inv := hr }
  exact ⟨A,hc,hv.continuous.comp E.continuous,hFj⟩

end HallReal

open HallReal

theorem hall_real_properties {M I G : Type} [Group M] [Finite I] [Group G] [TopologicalSpace G]
    (e : M ≃ (I → ℤ)) (h : Hall e) (E : G ≃ₜ (I → ℝ)) (j : M →* G)
    (hj : ∀ x, E (j x) = icast (e x))
    (hmul : ∀ i, Pol (fun x : I ⊕ I → ℝ => E (E.symm (fun k => x (.inl k)) *
      E.symm (fun k => x (.inr k))) i))
    (hpow : Family e (fun x : Option I → ℤ => (e.symm (fun i => x (some i))) ^ x none))
    (hφ : ∀ φ : M →* M, Family e (fun x => φ (e.symm x))) :
    FiniteSplitting.Roots G ∧
    (∀ K : Set G, IsCompact K → ∀ x : G, (∀ n : ℕ, x ^ n ∈ K) → x = 1) ∧
    (∀ φ : M →* M, Injective φ → φ.range.FiniteIndex →
      ∃ A : G ≃* G, Continuous A ∧ Continuous A.symm ∧ ∀ x, A (j x) = j (φ x)) ∧
    (∀ A B : G ≃* G, Continuous A → Continuous B → (∀ x, A (j x) = B (j x)) → A = B) := by
  obtain ⟨p⟩ := interpolate e E j hj hmul hpow
  exact ⟨p.roots, p.powers, fun φ _ => automorphism e h E j hj hmul p φ (hφ φ),
    HallReal.unique e h E j hj hmul p⟩

end HolomorphicExpanding
end
