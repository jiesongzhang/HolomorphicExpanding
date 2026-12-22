import HolomorphicExpanding.OrbitRegularity

/-! # Theorem A from a topological model -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Function Metric
namespace HolomorphicExpanding

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Given the real model, the classification requires no further input. -/
theorem classification_of_model {d : ℕ}
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (CI d) 1 X] [IsManifold (RI d) ∞ X] {f : X → X}
    (D : TopModel d f) (hfC : MDifferentiable (CI d) (CI d) f) (hf : Expanding d f) :
    Nonempty (Classification d f) := by
  let e := D.quotientHomeo
  let : T2Space D.OrbitSpace := e.symm.t2Space
  let : SecondCountableTopology D.OrbitSpace := e.secondCountableTopology
  let : CompactSpace D.OrbitSpace := e.symm.compactSpace
  let : ConnectedSpace D.OrbitSpace := e.symm.surjective.connectedSpace e.symm.continuous
  let := transportAtlas d e
  let := transportManifold (d := d) e (𝕜 := ℂ) 1
  let := transportManifold (d := d) e (𝕜 := ℝ) ∞
  have hs := transport_smooth (d := d) e (𝕜 := ℂ) 1
  have he := hs.1.mdifferentiable one_ne_zero
  have hi := hs.2.mdifferentiable one_ne_zero
  have hq (y) : e (D.quotientMap y) = f (e y) := D.quotient_intertwines y
  have hα : MDifferentiable (CI d) (CI d) D.quotientMap := by
    have eq : D.quotientMap = e.symm ∘ f ∘ e := by
      funext y
      simp only [comp_apply, ← hq, e.symm_apply_apply]
    rw [eq]
    exact hi.comp (hfC.comp he)
  have hx : Expanding d D.quotientMap := hf.transport e hq
  have hconj : e.symm ∘ f = D.quotientMap ∘ e.symm := by
    funext x
    apply e.injective
    simp only [comp_apply, hq, e.apply_symm_apply]
  let P := D.onQuotient
  let := liftedAtlas (Coord d) P.covering.isLocalHomeomorph
  have hl : Lifted P := P.upgrade hα hx
  let := hl.complexCharts
  let := hl.smoothCharts
  have hlie := regularTranslationsAny P.realLie hl.left
  exact ⟨{ N := D.OrbitSpace, α := D.quotientMap, holomorphic := hα, expanding := hx,
           model := P, lie := hlie, lifted := hl, h := e.symm, forward := hi,
           backward := he, conjugacy := hconj }⟩

/-! The original real classification suffices on its own. -/
theorem theoremA_of_sfg (d : ℕ) (sfg : ShubFranksGromov d) :
    TheoremA d := by
  intro X _ _ _ _ _ _ _ _ f hfC hf
  obtain ⟨D⟩ := sfg X f hf
  exact classification_of_model D hfC hf

/-- The final atlas is modeled on the real space underlying ℂ^d, even though
the auxiliary real Lie group was constructed without a dimension hypothesis. -/
theorem Classification.compatibleDimension {d : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coord d) X] {f : X → X} (c : Classification d f) :
    letI := c.topN
    HasLieAtlas d c.model.G := by
  let := c.topN
  exact ⟨c.groupCharts, c.lie⟩

end HolomorphicExpanding
end
