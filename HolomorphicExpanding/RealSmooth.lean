import HolomorphicExpanding.BaseCoords
import HolomorphicExpanding.HolAverage

/-!
# Smoothness of a fixed holomorphic map

We work in a pair of charts whose model spaces are finite-dimensional complex
vector spaces of the same dimension. Holomorphic transition maps need not have
been given as real smooth maps in these charts.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function

namespace HolomorphicExpanding

set_option autoImplicit false

/-- A holomorphic map is smooth in the underlying real charts. -/
theorem realSmooth {d : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Coord d) M] [IsManifold (RI d) ∞ M] [IsManifold (CI d) 1 M]
    {f : M → M} (hf : MDifferentiable (CI d) (CI d) f) :
    ContMDiff (RI d) (RI d) ∞ f := by
  intro x
  let a := chartAt (Coord d) x
  let b := chartAt (Coord d) (f x)
  let u : Coord d → Coord d := fun z => b (f (a.symm z))
  have h₁ : x ∈ a.source := mem_chart_source _ _
  have h₂ : f x ∈ b.source := mem_chart_source _ _
  refine (contMDiffAt_iff_of_mem_source (x := x) (y := f x) h₁ h₂).mpr
    ⟨(hf x).continuousAt, ?_⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]
  have h₃ : f (a.symm (a x)) ∈ b.source := by rw [a.left_inv h₁]; exact h₂
  have ha := a.open_target.mem_nhds (a.map_source h₁)
  have hb := ((hf _).continuousAt.comp (a.continuousAt_symm (a.map_source h₁)))
    (b.open_source.mem_nhds h₃)
  obtain ⟨s, hs, ho, hx⟩ := mem_nhds_iff.mp (inter_mem ha hb)
  have hd : DifferentiableOn ℂ u s := by
    intro z hz
    have ht : z ∈ a.target := (hs hz).1
    have hsrc := a.map_target ht
    have htgt : f (a.symm z) ∈ b.source := (hs hz).2
    have h := ((mdifferentiableAt_iff_of_mem_source (x := x) (y := f x) hsrc htgt).mp
      (hf (a.symm z))).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at h
    change DifferentiableAt ℂ u (a (a.symm z)) at h
    rw [a.right_inv ht] at h
    exact h.differentiableWithinAt
  exact ((holomorphic_contDiffOn ho hd).restrict_scalars ℝ).contDiffAt (ho.mem_nhds hx)

end HolomorphicExpanding
end
