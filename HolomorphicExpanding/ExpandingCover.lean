import HolomorphicExpanding.RigidityCore

/-!
# Expanding self-maps are coverings

The inverse function theorem in real coordinates makes an expanding self-map
a local homeomorphism. Compactness gives a covering and connectedness forces
its image to be the entire manifold.
-/

namespace HolomorphicExpanding

open scoped Manifold ContDiff Topology
open Function Set Filter
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Coord d) X] [IsManifold (RI d) ∞ X] {f : X → X}

/-- Expansion makes the derivative invertible in the fixed-dimensional charts. -/
theorem Expanding.isLocalHomeomorph (hf : Expanding d f) : IsLocalHomeomorph f := by
  refine IsLocalHomeomorph.mk f fun x => ?_
  let a := chartAt (Coord d) x
  let b := chartAt (Coord d) (f x)
  let F := (⇑b) ∘ f ∘ (⇑a.symm)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : f x ∈ b.source := mem_chart_source _ _
  have hF := (contMDiffAt_iff.mp (hf.1 x)).2
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at hF
  change ContDiffAt ℝ 1 F (a x) at hF
  have hinj := hf.injective_derivative x
  rw [(hf.1.mdifferentiable one_ne_zero x).mfderiv,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ] at hinj
  let D := fderiv ℝ F (a x)
  have hi : Injective D.toLinearMap := hinj
  let e : Coord d ≃L[ℝ] Coord d :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hD : HasFDerivAt F (e : Coord d →L[ℝ] Coord d) (a x) :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  let u := hF.toOpenPartialHomeomorph F hD one_ne_zero
  have hu : a x ∈ u.source := hF.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  -- Restrict the domain to ensure b.symm is applied to a point of b.target.
  let c := a.restrOpen (f ⁻¹' b.source) (b.open_source.preimage hf.1.continuous)
  refine ⟨c.trans (u.trans b.symm), ?_, ?_⟩
  · refine ⟨⟨ha, hb⟩, hu, ?_⟩
    change b (f (a.symm (a x))) ∈ b.target
    rw [a.left_inv ha]
    exact b.map_source hb
  · intro y hy
    have hy₁ : y ∈ a.source := hy.1.1
    have hy₂ : f y ∈ b.source := hy.1.2
    change f y = b.symm (b (f (a.symm (a y))))
    rw [a.left_inv hy₁, b.left_inv hy₂]

/-- An expanding self-map of a compact connected manifold is a surjective covering. -/
theorem Expanding.covering [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hf : Expanding d f) : IsCoveringMap f ∧ Function.Surjective f := by
  have hl := hf.isLocalHomeomorph
  have hr : IsClopen (range f) :=
    ⟨(isCompact_range hf.1.continuous).isClosed, hl.isOpenMap.isOpen_range⟩
  exact ⟨isLocalHomeomorph_iff_isCoveringMap.mp hl,
    range_eq_univ.mp (hr.eq_univ (range_nonempty f))⟩

/-- A continuous local inverse is continuously differentiable in real charts. -/
theorem Expanding.real_inverse (hf : Expanding d f)
    (x : X) {u : X → X} (hu : ContinuousAt u (f x)) (hx : u (f x) = x)
    (hfu : ∀ᶠ y in 𝓝 (f x), f (u y) = y) :
    ContMDiffAt (RI d) (RI d) 1 u (f x) := by
  let a := chartAt (Coord d) x
  let b := chartAt (Coord d) (f x)
  let F := (⇑b) ∘ f ∘ (⇑a.symm)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : f x ∈ b.source := mem_chart_source _ _
  have hF := (contMDiffAt_iff.mp (hf.1 x)).2
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at hF
  change ContDiffAt ℝ 1 F (a x) at hF
  have hinj := hf.injective_derivative x
  rw [(hf.1.mdifferentiable one_ne_zero x).mfderiv,
    ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ] at hinj
  let D := fderiv ℝ F (a x)
  have hi : Injective D.toLinearMap := hinj
  let e : Coord d ≃L[ℝ] Coord d :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hD : HasFDerivAt F (e : Coord d →L[ℝ] Coord d) (a x) :=
    (hF.differentiableAt one_ne_zero).hasFDerivAt
  let U := (⇑a) ∘ u ∘ (⇑b.symm)
  let V := hF.toOpenPartialHomeomorph F hD one_ne_zero
  have hv : a x ∈ V.source := hF.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  have hFa : F (a x) = b (f x) := by simp only [F, comp_apply, a.left_inv ha]
  have hV : ContDiffAt ℝ 1 V.symm (b (f x)) := by
    rw [← hFa]
    exact hF.to_localInverse hD one_ne_zero
  have hby := b.left_inv hb
  have hUb : U (b (f x)) = a x := by simp only [U, comp_apply,hby,hx]
  have hcb := b.continuousAt_symm (b.map_source hb)
  have hcb' : Tendsto b.symm (𝓝 (b (f x))) (𝓝 (f x)) := by
    simpa only [hby] using hcb.tendsto
  have hc' : Tendsto (u ∘ b.symm) (𝓝 (b (f x))) (𝓝 x) := by
    simpa only [hx] using hu.tendsto.comp hcb'
  have huc : ContinuousAt U (b (f x)) := by
    rw [ContinuousAt, hUb]
    exact (a.continuousAt ha).tendsto.comp hc'
  have heq : ∀ᶠ t in 𝓝 (b (f x)), F (U t) = t := by
    filter_upwards [hc'.eventually (a.eventually_left_inverse ha), hcb'.eventually hfu,
      b.eventually_right_inverse (b.map_source hb)] with t h₁ h₂ h₃
    simp only [Function.comp_apply] at h₁
    simp only [F, U, comp_apply, h₁, h₂, h₃]
  have heU : U =ᶠ[𝓝 (b (f x))] V.symm := by
    have hmem := huc (V.open_source.mem_nhds (hUb.symm ▸ hv))
    filter_upwards [hmem,heq] with t ht he
    exact (V.left_inv ht).symm.trans (congrArg V.symm he)
  rw [contMDiffAt_iff, ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ,hx]
  exact ⟨hu,hV.congr_of_eventuallyEq heU⟩

/-- A lift through an expanding map preserves the regularity of a C¹ curve. -/
theorem Expanding.cancel_c1 (hf : Expanding d f) {u : ℝ → X} (hu : Continuous u)
    (hc : ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 (f ∘ u)) : ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 u := by
  intro y
  obtain ⟨e, he, hfe⟩ := hf.isLocalHomeomorph (u y)
  have H := hf.real_inverse (u y) (u := e.symm)
    (by rw [hfe]; exact e.continuousAt_symm (e.map_source he))
    (by rw [hfe]; exact e.left_inv he)
    (by rw [hfe]; exact e.eventually_right_inverse (e.map_source he))
  apply (H.comp y (hc y)).congr_of_eventuallyEq
  rw [hfe]
  exact (hu.continuousAt.eventually (e.eventually_left_inverse he)).mono fun _ h => h.symm

end HolomorphicExpanding
