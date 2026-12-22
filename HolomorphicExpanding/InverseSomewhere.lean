import TauCeti.Analysis.Calculus.ConstantRank
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth homeomorphisms between manifolds of unspecified dimensions

In local coordinates choose a point of maximal differential rank.
The constant rank theorem of the Tau Ceti contributors conjugates the map
locally to its differential at this point. Since that linear map is locally
a homeomorphism, it is bijective. This gives both equality of dimensions
and smoothness of the inverse on a nonempty open set.
-/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function Filter Module
namespace HolomorphicExpanding
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private theorem exists_nonzero_smul_mem (x : E) {s : Set E} (hs : s ∈ 𝓝 0) :
    ∃ t : ℝ, t ≠ 0 ∧ t • x ∈ s := by
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • x) := continuous_id.smul continuous_const
    have h0 : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 ((0 : ℝ) • x)) := hc.tendsto _
    rw [zero_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact (Eventually.and (eventually_mem_nhdsWithin) (ht.eventually (eventually_mem_set.mpr hs))).exists

/-- The derivative is bijective somewhere, with no dimension assumption. -/
theorem exists_bijective_fderiv (u : OpenPartialHomeomorph E F)
    (hne : u.source.Nonempty) (hu : ∀ z ∈ u.source, ContDiffAt ℝ ∞ u z) :
    ∃ a ∈ u.source, Bijective (fderiv ℝ u a) := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let r := fun x => finrank ℝ (LinearMap.range (fderiv ℝ u x).toLinearMap)
  have hbound : BddAbove (r '' u.source) := by
    refine ⟨finrank ℝ F, ?_⟩
    rintro _ ⟨x,_,rfl⟩
    exact Submodule.finrank_le _
  obtain ⟨a,ha,hmax⟩ := Nat.sSup_mem (hne.image r) hbound
  have hrank (x : E) (hx : x ∈ u.source) : r x ≤ r a := by
    rw [hmax]
    exact le_csSup hbound (mem_image_of_mem _ hx)
  have hd : ContDiffOn ℝ ∞ u u.source := fun x hx => (hu x hx).contDiffWithinAt
  obtain ⟨φ,ψ,haφ,hφu,hφ₀,_,_,_,hψ₀,_,_,_,hmap,he⟩ :=
    hd.exists_openPartialHomeomorph_comp_eq_fderiv_comp u.open_source ha (by simp) hrank
  have hz : (0 : E) ∈ φ.target := hφ₀ ▸ φ.map_source haφ
  refine ⟨a,ha,?_,?_⟩
  · intro x y hxy
    obtain ⟨t,ht,hm⟩ := exists_nonzero_smul_mem (x-y) (φ.open_target.mem_nhds hz)
    apply sub_eq_zero.mp
    apply (smul_eq_zero_iff_right ht).mp
    exact φ.symm.injOn hm hz (u.injOn (hφu (φ.map_target hm)) (hφu (φ.map_target hz))
      (ψ.injOn (hmap (φ.map_target hm)) (hmap (φ.map_target hz)) (by
        rw [he _ (φ.map_target hm),he _ (φ.map_target hz),φ.right_inv hm,φ.right_inv hz,
          map_smul,map_sub,hxy,sub_self,smul_zero,map_zero])))
  · intro y
    have ho := ψ.isOpen_image_of_subset_source
      (u.isOpen_image_of_subset_source φ.open_source hφu) (mapsTo_iff_image_subset.mp hmap)
    have hmem : (0 : F) ∈ ψ '' (u '' φ.source) :=
      ⟨u a,mem_image_of_mem u haφ,hψ₀⟩
    obtain ⟨t,ht,hm⟩ := exists_nonzero_smul_mem y (ho.mem_nhds hmem)
    obtain ⟨_,⟨x,hx,rfl⟩,heq⟩ := hm
    exact ⟨t⁻¹ • φ x, by rw [map_smul, ← he x hx, heq, inv_smul_smul₀ ht]⟩

/-- An inverse function theorem for a smooth homeomorphism at a regular point. -/
theorem inverse_smooth_somewhere_in_charts (u : OpenPartialHomeomorph E F)
    (hne : u.source.Nonempty) (hu : ∀ z ∈ u.source, ContDiffAt ℝ ∞ u z) :
    ∃ z ∈ u.source, ContDiffAt ℝ ∞ u.symm (u z) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨z,hz,hb⟩ := exists_bijective_fderiv u hne hu
  let A := (LinearEquiv.ofBijective (fderiv ℝ u z).toLinearMap hb).toContinuousLinearEquiv
  refine ⟨z, hz, u.contDiffAt_symm (f₀' := A) (u.map_source hz) ?_ ?_⟩
  · rw [u.left_inv hz]
    exact ((hu z hz).differentiableAt (by simp)).hasFDerivAt
  · rw [u.left_inv hz]
    exact hu z hz

/-- A smooth homeomorphism is a local diffeomorphism at some point. -/
theorem inverse_smooth_somewhere_of_homeomorph {L M : Type} [Nonempty L]
    [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace E L]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ,E) ∞ L] [IsManifold 𝓘(ℝ,F) ∞ M]
    (e : L ≃ₜ M) (hs : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ e) :
    ∃ y, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ e.symm y := by
  obtain ⟨x⟩ := ‹Nonempty L›
  let a := chartAt E x
  let b := chartAt F (e x)
  let u := a.symm.trans (e.toOpenPartialHomeomorph.trans b)
  have hne : u.source.Nonempty := by
    refine ⟨a x, mem_chart_target _ _, Set.mem_univ _, ?_⟩
    change e (a.symm (a x)) ∈ b.source
    rw [a.left_inv (mem_chart_source _ _)]
    exact mem_chart_source _ _
  have hu (z) (hz : z ∈ u.source) : ContDiffAt ℝ ∞ u z := by
    have ha : z ∈ a.target := hz.1
    have hb : e (a.symm z) ∈ b.source := hz.2.2
    have h := ((contMDiffAt_iff_of_mem_source (x := x) (y := e x)
      (a.map_target ha) hb).mp (hs (a.symm z))).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at h
    change ContDiffAt ℝ ∞ u (a (a.symm z)) at h
    rwa [a.right_inv ha] at h
  obtain ⟨z,hz,hi⟩ := inverse_smooth_somewhere_in_charts u hne hu
  have h₁ : e (a.symm z) ∈ b.source := hz.2.2
  have h₂ : e.symm (e (a.symm z)) ∈ a.source := by
    rw [e.symm_apply_apply]
    exact a.map_target hz.1
  refine ⟨e (a.symm z), (contMDiffAt_iff_of_mem_source (x := e x) (y := x) h₁ h₂).mpr
    ⟨e.symm.continuous.continuousAt, ?_⟩⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]
  exact hi

end HolomorphicExpanding
end
