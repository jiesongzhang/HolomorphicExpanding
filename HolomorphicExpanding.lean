import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Topology.Covering
import Mathlib.GroupTheory.Nilpotent
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.CompactOpen
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Holomorphic expanding maps

A formalization of the rigidity argument of Jiesong Zhang, *Holomorphic
expanding maps*, Theorem A. See the last section for the exact statement
and the two external inputs. All manifolds use finite-dimensional,
boundaryless coordinate spaces.
-/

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

/-- Coordinate space of complex dimension d, used over both ℂ and ℝ. -/
abbrev Coord (d : ℕ) := Fin d → ℂ
abbrev CI (d : ℕ) := 𝓘(ℂ, Coord d)
abbrev RI (d : ℕ) := 𝓘(ℝ, Coord d)

section HolLimits
variable {d : ℕ} {X P : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
  [IsManifold (CI d) 1 X] [TopologicalSpace P]

/-- A continuous family of maps is holomorphic at every limiting parameter
of holomorphic members. Both the domain and the range may be noncompact. -/
theorem holomorphic_limit (F : P → X → X) (hc : Continuous (uncurry F))
    {u : ℕ → P} {p : P} (hu : Tendsto u atTop (𝓝 p))
    (hhol : ∀ n, MDifferentiable (CI d) (CI d) (F (u n))) :
    MDifferentiable (CI d) (CI d) (F p) := by
  intro x
  let e := chartAt (Coord d) x
  let b := chartAt (Coord d) (F p x)
  let a := e x
  let w : P → Coord d → Coord d := fun s z => b (F s (e.symm z))
  have ha : a ∈ e.target := mem_chart_target _ _
  have hx : e.symm a = x := e.left_inv (mem_chart_source _ _)
  have hcont (s : P) (z : Coord d) (hz : z ∈ e.target) :
      ContinuousAt (fun q : P × Coord d => F q.1 (e.symm q.2)) (s,z) :=
    hc.continuousAt.comp (f := fun q : P × Coord d => (q.1, e.symm q.2))
      (continuousAt_fst.prodMk ((e.continuousAt_symm hz).comp continuousAt_snd))
  have hba : F p (e.symm a) ∈ b.source := by rw [hx]; exact mem_chart_source _ _
  obtain ⟨U, hU, T, hT, hsub⟩ := mem_nhds_prod_iff.mp
    (hcont p a ha (b.open_source.mem_nhds hba))
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp (inter_mem hT (e.open_target.mem_nhds ha))
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  let K := closedBall a (r+r)
  have hK : K ⊆ T ∩ e.target :=
    (closedBall_subset_ball (show r+r < R by unfold r; linarith)).trans hR'
  have hb (s : P) (hs : s ∈ U) (z : Coord d) (hz : z ∈ K) : F s (e.symm z) ∈ b.source :=
    hsub (show (s,z) ∈ U ×ˢ T from ⟨hs, (hK hz).1⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (eventually_mem_set.mpr hU))
  have hlim := hu.comp (tendsto_add_atTop_nat N)
  have huni : TendstoUniformlyOn (fun n => w (u (n+N))) (w p) atTop K := by
    apply uniform_slice (T := w) (isCompact_closedBall _ _) hlim
    intro z hz
    exact (b.continuousAt (hb _ (mem_of_mem_nhds hU) z hz)).comp
      (x := (p,z)) (f := fun q : P × Coord d => F q.1 (e.symm q.2))
      (hcont p z (hK hz).2)
  have hdiff (n : ℕ) (z : Coord d) (hz : z ∈ K) :
      DifferentiableAt ℂ (w (u (n+N))) z := by
    have he : e.symm z ∈ e.source := e.map_target (hK hz).2
    have hy := hb _ (hN (n+N) (Nat.le_add_left _ _)) z hz
    have H := ((mdifferentiableAt_iff_of_mem_source (x := x) (y := F p x) he hy).mp
      (hhol (n+N) (e.symm z))).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at H
    change DifferentiableAt ℂ (w (u (n+N))) (e (e.symm z)) at H
    rwa [e.right_inv (hK hz).2] at H
  rw [mdifferentiableAt_iff, ModelWithCorners.Boundaryless.range_eq_univ,
    differentiableWithinAt_univ]
  exact ⟨hc.continuousAt.comp (f := fun y => (p,y)) (continuousAt_const.prodMk continuousAt_id),
    differentiableAt_uniformLimit hr huni hdiff⟩
end HolLimits

section Pullback

variable {E X Y : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace E X] {p : Y → X}

/-- The charts over evenly covered sheets. -/
def sheet (hp : IsLocalHomeomorph p) (x : Y) := (hp x).choose

theorem sheet_eq (hp : IsLocalHomeomorph p) (x : Y) :
    p = ⇑(sheet hp x) := (hp x).choose_spec.2

variable (E) in
def liftedChart (hp : IsLocalHomeomorph p) (x : Y) : OpenPartialHomeomorph Y E :=
  (sheet hp x).trans (chartAt E (p x))

variable (E) in
def liftedAtlas (hp : IsLocalHomeomorph p) : ChartedSpace E Y where
  atlas := range (liftedChart E hp)
  chartAt := liftedChart E hp
  mem_chart_source x := by
    refine ⟨(hp x).choose_spec.1, ?_⟩
    change sheet hp x x ∈ (chartAt E (p x)).source
    rw [← sheet_eq hp x]
    exact mem_chart_source _ _
  chart_mem_atlas x := mem_range_self x

end Pullback

section Compatibility

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X]
    {p : Y → X}

/-- Pulling the atlas up a local homeomorphism preserves differentiability class. -/
theorem liftedManifold (hp : IsLocalHomeomorph p) (n : WithTop ℕ∞)
    [IsManifold 𝓘(𝕜,E) n X] :
    letI := liftedAtlas E hp
    IsManifold 𝓘(𝕜,E) n Y := by
  letI := liftedAtlas E hp
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let c := chartAt E (p x)
  let b := chartAt E (p y)
  have h := ((contDiffGroupoid n 𝓘(𝕜,E)).compatible
    (ChartedSpace.chart_mem_atlas (H := E) (p x))
    (ChartedSpace.chart_mem_atlas (H := E) (p y))).1
  apply h.congr_mono
  · intro z hz
    change b (sheet hp y ((sheet hp x).symm (c.symm z))) = b (c.symm z)
    have hz' : c.symm z ∈ (sheet hp x).target := hz.1.1.2
    rw [(sheet_eq hp y).symm.trans (sheet_eq hp x), (sheet hp x).right_inv hz']
  · intro z hz
    refine ⟨⟨hz.1.1.1, ?_⟩, hz.2⟩
    have hzy : sheet hp y ((sheet hp x).symm (c.symm z)) ∈ b.source := hz.1.2.2
    have hz' : c.symm z ∈ (sheet hp x).target := hz.1.1.2
    rw [(sheet_eq hp y).symm.trans (sheet_eq hp x), (sheet hp x).right_inv hz'] at hzy
    exact hzy

end Compatibility

section LiftTest
variable {d : ℕ} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [ChartedSpace (Coord d) X] [ChartedSpace (Coord d) Z]
    {p : Y → X}

/-- Cancellation of the covering projection in local holomorphic coordinates. -/
theorem lift_iff (hp : IsLocalHomeomorph p) {u : Z → Y} {z : Z}
    (hu : ContinuousAt u z) :
    letI := liftedAtlas (Coord d) hp
    MDifferentiableAt (CI d) (CI d) u z ↔
      MDifferentiableAt (CI d) (CI d) (p ∘ u) z := by
  letI := liftedAtlas (Coord d) hp
  have huv : ContinuousAt (p ∘ u) z := hp.continuous.continuousAt.comp hu
  rw [mdifferentiableAt_iff, mdifferentiableAt_iff, and_iff_right hu, and_iff_right huv]
  have he : writtenInExtChartAt (CI d) (CI d) z u =
      writtenInExtChartAt (CI d) (CI d) z (p ∘ u) := by
    funext t
    change chartAt (Coord d) (p (u z)) (sheet hp (u z) (u ((chartAt (Coord d) z).symm t))) =
      chartAt (Coord d) (p (u z)) (p (u ((chartAt (Coord d) z).symm t)))
    rw [← sheet_eq hp (u z)]
  rw [he]

/-- Both directions of every covering chart are holomorphic. -/
def HolCover (d : ℕ) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] [ChartedSpace (Coord d) Y] (q : Y → X) : Prop :=
  MDifferentiable (CI d) (CI d) q ∧
  ∀ y : Y, ∃ e : OpenPartialHomeomorph Y X, y ∈ e.source ∧ q = ⇑e ∧
    ∀ x ∈ e.target, MDifferentiableAt (CI d) (CI d) e.symm x

theorem holCover_lifted (hp : IsLocalHomeomorph p) :
    letI := liftedAtlas (Coord d) hp
    HolCover d p := by
  letI := liftedAtlas (Coord d) hp
  constructor
  · intro y
    exact (lift_iff (d := d) hp (u := id) (z := y) continuousAt_id).mp
      (mdifferentiable_id y)
  · intro y
    obtain ⟨e,he,h⟩ := hp y
    refine ⟨e,he,h,fun x hx => ?_⟩
    apply (lift_iff (d := d) hp (e.continuousAt_symm hx)).mpr
    apply (mdifferentiable_id (I := CI d) x).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hx] with t ht
    exact (congrFun h (e.symm t)).trans (e.right_inv ht)

end LiftTest

section Expansion

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X]

/-- Uniform expansion in a smooth Riemannian metric. The constant c is
the square of the length expansion factor, so no choice of norm
on a model tangent space is made. -/
def Expanding (d : ℕ) {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] (f : X → X) : Prop :=
  ContMDiff (RI d) (RI d) 1 f ∧
  ∃ m : Bundle.ContMDiffRiemannianMetric (RI d) ∞ (Coord d)
      (fun x : X => TangentSpace (RI d) x),
    ∃ c : ℝ, 1 < c ∧ ∀ (x : X) (v : TangentSpace (RI d) x),
      c * m.inner x v v ≤
        m.inner (f x) (mfderiv (RI d) (RI d) f x v) (mfderiv (RI d) (RI d) f x v)

variable {f : X → X}

theorem Expanding.injective_derivative (hf : Expanding d f) (x : X) :
    Injective (mfderiv (RI d) (RI d) f x) := by
  obtain ⟨_, m, c, hc, he⟩ := hf
  intro v w h
  by_contra hne
  have hn := mul_pos (lt_trans zero_lt_one hc) (m.pos x (v-w) (sub_ne_zero.mpr hne))
  have hle := he x (v-w)
  have hvw : mfderiv (RI d) (RI d) f x (v-w) = 0 := by rw [map_sub,h,sub_self]
  rw [hvw, map_zero] at hle
  exact (not_lt_of_ge hle) hn

/-- A continuous branch of the inverse is holomorphic. We use the derivative
of the real map for injectivity and the complex derivative for the inverse. -/
theorem Expanding.holomorphic_inverse (hf : Expanding d f)
    (hfC : MDifferentiable (CI d) (CI d) f)
    (x : X) {u : X → X} (hu : ContinuousAt u (f x)) (hx : u (f x) = x)
    (hfu : ∀ᶠ y in 𝓝 (f x), f (u y) = y) :
    MDifferentiableAt (CI d) (CI d) u (f x) := by
  let a := chartAt (Coord d) x
  let b := chartAt (Coord d) (f x)
  let F := (⇑b) ∘ f ∘ (⇑a.symm)
  let U := (⇑a) ∘ u ∘ (⇑b.symm)
  have ha : x ∈ a.source := mem_chart_source _ _
  have hb : f x ∈ b.source := mem_chart_source _ _
  have hf' := ((mdifferentiableAt_iff f x).mp (hfC x)).2
  rw [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] at hf'
  change DifferentiableAt ℂ F (a x) at hf'
  have hinj := hf.injective_derivative x
  rw [(hf.1.mdifferentiable le_rfl x).mfderiv, ModelWithCorners.Boundaryless.range_eq_univ,
      fderivWithin_univ] at hinj
  change Injective (fderiv ℝ F (a x)) at hinj
  rw [(hf'.hasFDerivAt.restrictScalars ℝ).fderiv] at hinj
  let D := fderiv ℂ F (a x)
  have hi : Injective D.toLinearMap := hinj
  let e : Coord d ≃L[ℂ] Coord d :=
    ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi))
  have hD : HasFDerivAt F (e : Coord d →L[ℂ] Coord d) (a x) := hf'.hasFDerivAt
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
  rw [← hUb] at hD
  have hu' := HasFDerivAt.of_local_left_inverse huc hD heq
  rw [mdifferentiableAt_iff, ModelWithCorners.Boundaryless.range_eq_univ,
    differentiableWithinAt_univ]
  refine ⟨hu, ?_⟩
  unfold writtenInExtChartAt
  rw [hx]
  exact hu'.differentiableAt

theorem Expanding.cancel_holomorphic {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (Coord d) Y] (hf : Expanding d f)
    (hfC : MDifferentiable (CI d) (CI d) f) (hl : IsLocalHomeomorph f)
    {g : Y → X} (hg : Continuous g)
    (hc : MDifferentiable (CI d) (CI d) (f ∘ g)) :
    MDifferentiable (CI d) (CI d) g := by
  intro y
  obtain ⟨e, he, rfl⟩ := hl (g y)
  have H := hf.holomorphic_inverse hfC _ (e.continuousAt_symm (e.map_source he))
    (e.left_inv he) (e.eventually_right_inverse (e.map_source he))
  apply (H.comp y (hc y)).congr_of_eventuallyEq
  exact (hg.continuousAt.eventually (e.eventually_left_inverse he)).mono fun _ h => h.symm

end Expansion

section Density
variable {G : Type*} [Group G]

/-- Iteration bundled as a multiplicative equivalence. -/
def power (A : G ≃* G) : ℕ → (G ≃* G)
  | 0 => MulEquiv.refl G
  | n+1 => A.trans (power A n)

/-- The inverse images of the lattice, written as a union. -/
def GammaInfinity (A : G ≃* G) (Γ : Subgroup G) : Set G :=
  {x | ∃ n : ℕ, power A n x ∈ Γ}

variable [TopologicalSpace G] [IsTopologicalGroup G]

def CocompactLattice (Γ : Subgroup G) : Prop :=
  DiscreteTopology Γ ∧
  ∃ K : Set G, IsCompact K ∧ ∀ g : G, ∃ γ ∈ Γ, ∃ k ∈ K, g = γ * k

/-- Inverse powers tend to the identity element uniformly on compact sets. -/
def ContractsBackwards (A : G ≃* G) : Prop :=
  ∀ K : Set G, IsCompact K → ∀ V ∈ 𝓝 (1 : G),
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, (power A n).symm x ∈ V

/-- The sequence in Lemma 2.1. The order of the factors matters. -/
theorem lattice_approximation {Γ : Subgroup G} {A : G ≃* G}
    (hΓ : CocompactLattice Γ) (ha : ContractsBackwards A) (g : G) :
    ∃ δ : ℕ → G, (∀ n, δ n ∈ GammaInfinity A Γ) ∧ Tendsto δ atTop (𝓝 g) := by
  obtain ⟨_,K,hK,hcover⟩ := hΓ
  choose γ hγ k hk heq using fun n => hcover (power A n g)
  let δ (n : ℕ) := (power A n).symm (γ n)
  refine ⟨δ, fun n => ⟨n, ?_⟩, ?_⟩
  · simpa only [δ, MulEquiv.apply_symm_apply] using hγ n
  have ht : Tendsto (fun n => (power A n).symm (k n)) atTop (𝓝 1) := by
    intro V hV
    exact (ha K hK V hV).mono fun n hn => hn _ (hk n)
  have ht' := (tendsto_const_nhds (x := g) (f := atTop (α := ℕ))).mul ht.inv
  rw [inv_one, mul_one] at ht'
  refine ht'.congr' (Eventually.of_forall fun n => ?_)
  change g * ((power A n).symm (k n))⁻¹ = (power A n).symm (γ n)
  apply (power A n).injective
  rw [map_mul, map_inv, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, heq,
    mul_inv_cancel_right]

/-- Lemma 2.1. No abelian hypothesis on G. -/
theorem dense_gammaInfinity {Γ : Subgroup G} {A : G ≃* G}
    (hΓ : CocompactLattice Γ) (ha : ContractsBackwards A) : Dense (GammaInfinity A Γ) := by
  intro g
  obtain ⟨_,hδ,ht⟩ := lattice_approximation hΓ ha g
  exact mem_closure_of_tendsto ht (Eventually.of_forall hδ)
end Density

section Translations
variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [ChartedSpace (Coord d) G] [IsManifold (CI d) 1 G]
    {Γ : Subgroup G} {A : G ≃* G}

omit [IsTopologicalGroup G] [IsManifold (CI d) 1 G] in
/-- The conjugacy identity for left translations, iterated backwards. -/
theorem holomorphic_gammaInfinity
    (ha : MDifferentiable (CI d) (CI d) A)
    (hai : MDifferentiable (CI d) (CI d) A.symm)
    (hΓ : ∀ γ ∈ Γ, MDifferentiable (CI d) (CI d) (fun z => γ * z))
    {x : G} (hx : x ∈ GammaInfinity A Γ) :
    MDifferentiable (CI d) (CI d) (fun z => x * z) := by
  obtain ⟨n,hn⟩ := hx
  induction n generalizing x with
  | zero => exact hΓ x hn
  | succ n ih =>
    have ht := ih (x := A x) hn
    have eq : (fun z => x * z) = A.symm ∘ (fun z => A x * z) ∘ A := by
      funext z
      simp only [comp_apply, ← map_mul, MulEquiv.symm_apply_apply]
    rw [eq]
    exact hai.comp (ht.comp ha)

/-- Lemma 2.2 in the pulled-back atlas. Applying the result to g⁻¹ also
gives the holomorphic inverse. -/
theorem all_translations (hc : CocompactLattice Γ) (hctr : ContractsBackwards A)
    (ha : MDifferentiable (CI d) (CI d) A)
    (hai : MDifferentiable (CI d) (CI d) A.symm)
    (hΓ : ∀ γ ∈ Γ, MDifferentiable (CI d) (CI d) (fun z => γ * z))
    (g : G) : MDifferentiable (CI d) (CI d) (fun z => g * z) := by
  obtain ⟨δ,hδ,ht⟩ := lattice_approximation hc hctr g
  exact holomorphic_limit (d := d) (fun a z : G => a * z) continuous_mul ht
    (fun n => holomorphic_gammaInfinity ha hai hΓ (hδ n))

end Translations

/-! ## Quotient presentations

A quotient presentation uses its projection, not an abstract symbol for
"infra-nilmanifold". The deck group is the full group of homeomorphisms
over the projection. Its orbits are the fibres. Its linear parts form
a finite set. The pure translations are a cocompact lattice.
-/

def IsDeck {G X : Type*} [TopologicalSpace G] (q : G → X) (e : G ≃ₜ G) : Prop :=
  ∀ x, q (e x) = q x

def HasLieAtlas (d : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ atlasG : ChartedSpace (Coord d) G, @LieGroup ℝ _ (Coord d) _ (Coord d) _ _
    (RI d) ∞ G _ _ atlasG

/-- A normalized *topological* affine model, with no complex structure
prescribed on the covering group. The map q is the quotient projection
followed by the inverse of the topological conjugacy. -/
structure TopModel (d : ℕ) {X : Type} [TopologicalSpace X] (f : X → X) where
  G : Type
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [hausdorff : T2Space G]
  [countable : SecondCountableTopology G]
  [topGroup : IsTopologicalGroup G]
  [nilpotent : Group.IsNilpotent G]
  [simplyConnected : SimplyConnectedSpace G]
  realLie : HasLieAtlas d G
  q : G → X
  onto : Surjective q
  covering : IsCoveringMap q
  orbits : ∀ x y, q x = q y → ∃ τ : G ≃ₜ G, IsDeck q τ ∧ τ x = y
  finiteLinearParts : ∃ L : Set (G ≃* G), L.Finite ∧
    ∀ τ : G ≃ₜ G, IsDeck q τ → ∃ B ∈ L, ∀ z, τ z = τ 1 * B z
  Γ : Subgroup G
  translations : ∀ g : G, g ∈ Γ ↔ ∀ x, q (g * x) = q x
  lattice : CocompactLattice Γ
  A : G ≃* G
  continuousA : Continuous A
  continuousInv : Continuous A.symm
  contracts : ContractsBackwards A
  equivariant : ∀ x, q (A x) = f (q x)

attribute [instance] TopModel.groupG TopModel.topG TopModel.hausdorff
  TopModel.countable TopModel.topGroup TopModel.nilpotent TopModel.simplyConnected

namespace TopModel
variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X} (D : TopModel d f)

theorem maps_lattice (g : D.G) (hg : g ∈ D.Γ) : D.A g ∈ D.Γ := by
  rw [D.translations]
  intro x
  obtain ⟨z,rfl⟩ := D.A.surjective x
  rw [← map_mul, D.equivariant, (D.translations g).mp hg z, D.equivariant]

include D in
theorem localHomeomorph : IsLocalHomeomorph f := by
  let e : D.G ≃ₜ D.G := ⟨D.A.toEquiv, D.continuousA, D.continuousInv⟩
  have hq := D.covering.isLocalHomeomorph
  have he : IsLocalHomeomorph (f ∘ D.q) := by
    have heq : f ∘ D.q = D.q ∘ e := funext fun z => (D.equivariant z).symm
    rw [heq]
    exact hq.comp e.isLocalHomeomorph
  have ht := (he.isLocalHomeomorphOn (s := Set.univ)).of_comp_right hq.isLocalHomeomorphOn
  rw [Set.image_univ, D.onto.range_eq] at ht
  exact isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr ht

/-- The actual orbit space, with equivalence relation given by equality of fibres. -/
abbrev OrbitSpace := Quotient (Setoid.ker D.q)

theorem fibre_iff (x y : D.G) : D.q x = D.q y ↔
    ∃ τ : D.G ≃ₜ D.G, IsDeck D.q τ ∧ τ x = y := by
  refine ⟨D.orbits x y, ?_⟩
  rintro ⟨τ,hτ,rfl⟩
  exact (hτ x).symm

def quotientHomeo : D.OrbitSpace ≃ₜ X :=
  Topology.IsQuotientMap.homeomorph (f := ⟨D.q, D.covering.continuous⟩)
    (D.covering.isQuotientMap D.onto)

def quotientMap : D.OrbitSpace → D.OrbitSpace :=
  Quotient.map D.A (by
    intro x y h
    change D.q x = D.q y at h
    change D.q (D.A x) = D.q (D.A y)
    rw [D.equivariant, D.equivariant,h])

theorem quotient_intertwines (x : D.OrbitSpace) :
    D.quotientHomeo (D.quotientMap x) = f (D.quotientHomeo x) := by
  induction x using Quotient.inductionOn with
  | _ z => exact D.equivariant z

end TopModel

/-! ## The holomorphic rigidity step -/

/-- All complex assertions on the cover, without a smoothness assumption
on the group operations in the new charts. -/
structure Lifted {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coord d) X]
    {f : X → X} (D : TopModel d f) [ChartedSpace (Coord d) D.G] : Prop where
  complexCharts : IsManifold (CI d) 1 D.G
  smoothCharts : IsManifold (RI d) ∞ D.G
  quotient : HolCover d D.q
  left : ∀ g : D.G, MDifferentiable (CI d) (CI d) (fun z => g * z)
  deck : ∀ τ : D.G ≃ₜ D.G, IsDeck D.q τ → MDifferentiable (CI d) (CI d) τ
  automorphism : MDifferentiable (CI d) (CI d) D.A
  inverse : MDifferentiable (CI d) (CI d) D.A.symm

namespace TopModel
variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] [IsManifold (CI d) 1 X] {f : X → X}

/-- Put the complex charts of X directly on the model cover via q.
The inverse branch argument gives A⁻¹, then density gives every left
translation. Neither of the two external results is used in this step. -/
theorem upgrade (D : TopModel d f)
    (hfC : MDifferentiable (CI d) (CI d) f) (hf : Expanding d f) :
    letI := liftedAtlas (Coord d) D.covering.isLocalHomeomorph
    Lifted D := by
  let hp := D.covering.isLocalHomeomorph
  letI := liftedAtlas (Coord d) hp
  letI : IsManifold (CI d) 1 D.G := liftedManifold (𝕜 := ℂ) (E := Coord d) hp 1
  have hr : IsManifold (RI d) ∞ D.G := liftedManifold (𝕜 := ℝ) (E := Coord d) hp ∞
  have hq := holCover_lifted (d := d) hp
  have lift : ∀ u : D.G → D.G, Continuous u → MDifferentiable (CI d) (CI d) (D.q ∘ u) →
      MDifferentiable (CI d) (CI d) u :=
    fun u hu hh z => (lift_iff (d := d) hp (u := u) (z := z) hu.continuousAt).mpr (hh z)
  have ha : MDifferentiable (CI d) (CI d) D.A := by
    apply lift _ D.continuousA
    rw [show D.q ∘ D.A = f ∘ D.q from funext D.equivariant]
    exact hfC.comp hq.1
  have hi : MDifferentiable (CI d) (CI d) D.A.symm := by
    apply lift _ D.continuousInv
    apply hf.cancel_holomorphic hfC D.localHomeomorph (hp.continuous.comp D.continuousInv)
    have h : f ∘ (D.q ∘ D.A.symm) = D.q := by
      funext z
      simp only [comp_apply, ← D.equivariant, MulEquiv.apply_symm_apply]
    rw [h]
    exact hq.1
  have deck : ∀ τ : D.G ≃ₜ D.G, IsDeck D.q τ → MDifferentiable (CI d) (CI d) τ := by
    intro τ hτ
    apply lift _ τ.continuous
    rw [show D.q ∘ τ = D.q from funext hτ]
    exact hq.1
  have hΓ : ∀ γ ∈ D.Γ, MDifferentiable (CI d) (CI d) (fun z => γ * z) :=
    fun γ hγ => deck (Homeomorph.mulLeft γ) ((D.translations γ).mp hγ)
  exact ⟨inferInstance, hr, hq, all_translations D.lattice D.contracts ha hi hΓ, deck, ha, hi⟩

end TopModel

/-! ## Subgroup and deck transformations -/

section Power
variable {G : Type*} [Group G]

theorem power_succ (A : G ≃* G) (n : ℕ) (x : G) :
    power A (n+1) x = A (power A n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (A x)

theorem power_mem_mono {A : G ≃* G} {Γ : Subgroup G}
    (h : ∀ x ∈ Γ, A x ∈ Γ) {x : G} {n m : ℕ} (hn : power A n x ∈ Γ) (hm : n ≤ m) :
    power A m x ∈ Γ := by
  induction m, hm using Nat.le_induction with
  | base => exact hn
  | succ m _ ih =>
    rw [power_succ]
    exact h _ ih

end Power

namespace TopModel
variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X} (D : TopModel d f)

/-- Γ∞ as an actual subgroup, using A(Γ) ⊆ Γ. -/
def backwardLattice : Subgroup D.G where
  carrier := GammaInfinity D.A D.Γ
  one_mem' := ⟨0, D.Γ.one_mem⟩
  mul_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    refine ⟨max m n, ?_⟩
    rw [map_mul]
    exact D.Γ.mul_mem (power_mem_mono D.maps_lattice hx (le_max_left m n))
      (power_mem_mono D.maps_lattice hy (le_max_right m n))
  inv_mem' := by
    rintro x ⟨n,hx⟩
    refine ⟨n, ?_⟩
    rw [map_inv]
    exact D.Γ.inv_mem hx

theorem backwardLattice_dense : Dense (D.backwardLattice : Set D.G) :=
  dense_gammaInfinity D.lattice D.contracts

/-- Freeness follows from uniqueness of lifts. -/
theorem deck_free (τ : D.G ≃ₜ D.G) (ht : IsDeck D.q τ) (z : D.G) (hz : τ z = z) :
    τ = Homeomorph.refl D.G := by
  have h : (τ : D.G → D.G) = id :=
    D.covering.eq_of_comp_eq τ.continuous continuous_id (funext ht) z hz
  exact Homeomorph.ext (fun x => congrFun h x)

/-- The inclusion A Π A⁻¹ ⊆ Π. -/
theorem conjugate_deck (τ : D.G ≃ₜ D.G) (ht : IsDeck D.q τ) :
    ∃ σ : D.G ≃ₜ D.G, IsDeck D.q σ ∧ ∀ z, σ z = D.A (τ (D.A.symm z)) := by
  let a : D.G ≃ₜ D.G := ⟨D.A.toEquiv, D.continuousA, D.continuousInv⟩
  refine ⟨a.symm.trans (τ.trans a), ?_, fun _ => rfl⟩
  intro z
  change D.q (D.A (τ (D.A.symm z))) = D.q z
  rw [D.equivariant, ht, ← D.equivariant, MulEquiv.apply_symm_apply]

end TopModel

section Biholomorphisms
variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coord d) X]
    {f : X → X} {D : TopModel d f} [ChartedSpace (Coord d) D.G]

theorem Lifted.biholomorphic_left (H : Lifted D) (g : D.G) :
    MDifferentiable (CI d) (CI d) (Homeomorph.mulLeft g) ∧
    MDifferentiable (CI d) (CI d) (Homeomorph.mulLeft g).symm := by
  rw [Homeomorph.mulLeft_symm]
  exact ⟨H.left g, H.left g⁻¹⟩

theorem Lifted.biholomorphic_deck (H : Lifted D) (τ : D.G ≃ₜ D.G) (ht : IsDeck D.q τ) :
    MDifferentiable (CI d) (CI d) τ ∧ MDifferentiable (CI d) (CI d) τ.symm := by
  refine ⟨H.deck τ ht, H.deck τ.symm ?_⟩
  intro x
  exact (ht (τ.symm x)).symm.trans (congrArg D.q (τ.apply_symm_apply x))

end Biholomorphisms

/-! ## Transport of the atlas and the expanding metric to the orbit space -/

section Transport
variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] (e : Y ≃ₜ X)

def transportChart (y : Y) : OpenPartialHomeomorph Y (Coord d) :=
  e.toOpenPartialHomeomorph.trans (chartAt (Coord d) (e y))

def transportAtlas (d : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] (e : Y ≃ₜ X) : ChartedSpace (Coord d) Y where
  atlas := range (transportChart (d := d) e)
  chartAt := transportChart e
  mem_chart_source y := ⟨Set.mem_univ _, mem_chart_source _ (e y)⟩
  chart_mem_atlas y := mem_range_self y

theorem transportManifold {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 (Coord d)] (n : WithTop ℕ∞)
    [IsManifold 𝓘(𝕜, Coord d) n X] :
    letI := transportAtlas d e
    IsManifold 𝓘(𝕜, Coord d) n Y := by
  letI := transportAtlas d e
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
  let c := chartAt (Coord d) (e x)
  let b := chartAt (Coord d) (e y)
  have h := ((contDiffGroupoid n 𝓘(𝕜, Coord d)).compatible
    (ChartedSpace.chart_mem_atlas (H := Coord d) (e x))
    (ChartedSpace.chart_mem_atlas (H := Coord d) (e y))).1
  apply h.congr_mono
  · intro z _
    change b (e (e.symm (c.symm z))) = b (c.symm z)
    rw [e.apply_symm_apply]
  · intro z hz
    refine ⟨⟨hz.1.1.1, ?_⟩, hz.2⟩
    have ht : e (e.symm (c.symm z)) ∈ b.source := hz.1.2.2
    rwa [e.apply_symm_apply] at ht

theorem transport_smooth {𝕜 : Type} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 (Coord d)] (n : WithTop ℕ∞)
    [IsManifold 𝓘(𝕜, Coord d) n X] :
    letI := transportAtlas d e
    ContMDiff 𝓘(𝕜, Coord d) 𝓘(𝕜, Coord d) n e ∧
      ContMDiff 𝓘(𝕜, Coord d) 𝓘(𝕜, Coord d) n e.symm := by
  letI := transportAtlas d e
  constructor
  · intro y
    rw [contMDiffAt_iff]
    refine ⟨e.continuous.continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(𝕜, Coord d))
      (n := n) (x := e y))).2
    convert h using 1
    funext z
    change chartAt (Coord d) (e y) (e (e.symm ((chartAt (Coord d) (e y)).symm z))) = _
    rw [e.apply_symm_apply]
    rfl
  · intro x
    rw [contMDiffAt_iff]
    refine ⟨e.symm.continuous.continuousAt, ?_⟩
    have h := (contMDiffAt_iff.mp (contMDiffAt_id (I := 𝓘(𝕜, Coord d))
      (n := n) (x := x))).2
    convert h using 1
    funext z
    change chartAt (Coord d) (e (e.symm x)) (e (e.symm ((chartAt (Coord d) x).symm z))) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    rfl

end Transport

section MetricTransfer
open Bundle ContinuousLinearMap
variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] [IsManifold (RI d) ∞ X]

abbrev SmoothMetric (d : ℕ) (X : Type) [TopologicalSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] :=
  ContMDiffRiemannianMetric (RI d) ∞ (Coord d) (fun x : X => TangentSpace (RI d) x)

/-- The matrix of a bilinear form in the preferred coordinates at a. -/
def formInChart (a x : X) (u : TangentSpace (RI d) x →L[ℝ] TangentSpace (RI d) x →L[ℝ] ℝ) :
    Coord d →L[ℝ] Coord d →L[ℝ] ℝ :=
  (trivializationAt (Coord d →L[ℝ] Coord d →L[ℝ] ℝ)
    (fun z : X => TangentSpace (RI d) z →L[ℝ] TangentSpace (RI d) z →L[ℝ] ℝ) a
    ⟨x, u⟩).2

theorem formInChart_apply (a x : X) (hx : x ∈ (chartAt (Coord d) a).source)
    (u : TangentSpace (RI d) x →L[ℝ] TangentSpace (RI d) x →L[ℝ] ℝ)
    (v w : Coord d) :
    formInChart a x u v w =
      u ((trivializationAt (Coord d) (TangentSpace (RI d)) a).symmL ℝ x v)
        ((trivializationAt (Coord d) (TangentSpace (RI d)) a).symmL ℝ x w) := by
  have hx' : x ∈ (trivializationAt (Coord d) (TangentSpace (RI d)) a).baseSet := hx
  let T := trivializationAt (Coord d) (TangentSpace (RI d)) a
  let S := trivializationAt (Coord d →L[ℝ] ℝ)
    (fun z : X => TangentSpace (RI d) z →L[ℝ] ℝ) a
  have hs : x ∈ S.baseSet := ⟨hx', Set.mem_univ _⟩
  change S.continuousLinearMapAt ℝ x (u (T.symmL ℝ x v)) w = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hs]
  let R := trivializationAt ℝ (fun _ : X => ℝ) a
  have hr : x ∈ R.baseSet := Set.mem_univ _
  change R.continuousLinearMapAt ℝ x (u (T.symmL ℝ x v) (T.symmL ℝ x w)) = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.linearMapAt_apply, if_pos hr]
  rfl

variable (e : Y ≃ₜ X)

/-- Tangent coordinate changes agree exactly in the transported atlas. -/
theorem symm_transport (a y : Y) :
    letI := transportAtlas d e
    letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
    y ∈ (chartAt (Coord d) a).source →
    ((trivializationAt (Coord d) (TangentSpace (RI d)) a).symmL ℝ y : Coord d →L[ℝ] Coord d) =
    (trivializationAt (Coord d) (TangentSpace (RI d)) (e a)).symmL ℝ (e y) := by
  letI := transportAtlas d e
  letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
  intro hy
  have ht : e y ∈ (chartAt (Coord d) (e a)).source := hy.2
  rw [TangentBundle.symmL_trivializationAt_eq_core hy,
    TangentBundle.symmL_trivializationAt_eq_core ht,
    tangentBundleCore_coordChange_achart, tangentBundleCore_coordChange_achart]
  congr 1
  funext z
  change chartAt (Coord d) (e y) (e (e.symm ((chartAt (Coord d) (e a)).symm z))) = _
  rw [e.apply_symm_apply]
  rfl

end MetricTransfer

section MetricSmooth
open Bundle
variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] [IsManifold (RI d) ∞ X] (e : Y ≃ₜ X)

theorem transported_form (m : SmoothMetric d X) (a y : Y) :
    letI := transportAtlas d e
    letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
    y ∈ (chartAt (Coord d) a).source →
    formInChart (d := d) a y (m.inner (e y)) = formInChart (e a) (e y) (m.inner (e y)) := by
  letI := transportAtlas d e
  letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
  intro hy
  have ht : e y ∈ (chartAt (Coord d) (e a)).source := hy.2
  ext v w
  rw [formInChart_apply a y hy, formInChart_apply (e a) (e y) ht]
  have h := symm_transport (d := d) e a y hy
  exact congrArg₂ (fun v w : Coord d => m.inner (e y) v w)
    (DFunLike.congr_fun h v) (DFunLike.congr_fun h w)

/-- Transport of a smooth Riemannian metric. Smoothness is proved for
the actual section of the bilinear-form bundle. -/
def transportMetric (m : SmoothMetric d X) :
    letI := transportAtlas d e
    letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
    SmoothMetric d Y := by
  letI := transportAtlas d e
  letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
  refine ⟨fun y => m.inner (e y), fun y => m.symm (e y), fun y => m.pos (e y),
    fun y => m.isVonNBounded (e y), ?_⟩
  intro a
  have hm := m.contMDiff (e a)
  rw [contMDiffAt_section] at hm ⊢
  have he := (transport_smooth (d := d) e (𝕜 := ℝ) ∞).1 a
  apply (hm.comp a he).congr_of_eventuallyEq
  filter_upwards [(chartAt (Coord d) a).open_source.mem_nhds
    (mem_chart_source (Coord d) a)] with y hy
  exact transported_form e m a y hy

end MetricSmooth

section Transfer
variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Coord d) X] [IsManifold (RI d) ∞ X] (e : Y ≃ₜ X)
    {f : X → X} {g : Y → Y}

omit [IsManifold (RI d) ∞ X] in
theorem derivatives_transport (hf : ContMDiff (RI d) (RI d) 1 f)
    (hc : ∀ y, e (g y) = f (e y)) (y : Y) :
    letI := transportAtlas d e
    ContMDiff (RI d) (RI d) 1 g →
    (mfderiv (RI d) (RI d) g y : Coord d →L[ℝ] Coord d) =
      mfderiv (RI d) (RI d) f (e y) := by
  letI := transportAtlas d e
  intro hg
  rw [(hg.mdifferentiable le_rfl y).mfderiv, (hf.mdifferentiable le_rfl (e y)).mfderiv]
  congr 1
  funext z
  change chartAt (Coord d) (e (g y)) (e (g (e.symm ((chartAt (Coord d) (e y)).symm z)))) = _
  rw [hc, hc, e.apply_symm_apply]
  rfl

/-- The induced map is expanding with exactly the original expansion factor. -/
theorem Expanding.transport (hf : Expanding d f) (hc : ∀ y, e (g y) = f (e y)) :
    letI := transportAtlas d e
    letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
    Expanding d g := by
  letI := transportAtlas d e
  letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
  have he := transport_smooth (d := d) e (𝕜 := ℝ) ∞
  obtain ⟨h, m, c, hc₁, hm⟩ := hf
  have hg : ContMDiff (RI d) (RI d) 1 g := by
    rw [show g = e.symm ∘ f ∘ e from funext fun y => by
      simp only [comp_apply, ← hc, e.symm_apply_apply]]
    exact (he.2.of_le (by simp)).comp (h.comp (he.1.of_le (by simp)))
  refine ⟨hg, transportMetric e m, c, hc₁, ?_⟩
  intro y v
  have hv := DFunLike.congr_fun (derivatives_transport e h hc y hg) v
  let M (x : X) (w : Coord d) : ℝ := m.inner x w w
  change c * M (e y) v ≤ M (e (g y)) (mfderiv (RI d) (RI d) g y v)
  rw [hc y, hv]
  exact hm (e y) v

end Transfer

/-! ## Descent to the actual quotient -/

/-- Postcomposition with a homeomorphism reflects covering maps. -/
theorem covering_of_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Y ≃ₜ X) (p : Z → Y)
    (hp : IsCoveringMap (e ∘ p)) : IsCoveringMap p := by
  intro y
  obtain ⟨hi, U, hu, ho, hpu, H, hH⟩ := hp (e y)
  let I := (e ∘ p) ⁻¹' {e y}
  let V := e ⁻¹' U
  let b : V ≃ₜ U := e.subtype (fun _ => Iff.rfl)
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := I)
  refine ⟨hi, V, hu, ho.preimage e.continuous, hpu,
    H.trans (b.symm.prodCongr (Homeomorph.refl I)), ?_⟩
  intro z
  apply e.injective
  exact (congrArg Subtype.val (b.apply_symm_apply (H z).1)).trans (hH z)

namespace TopModel
variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X} (D : TopModel d f)

def projection (x : D.G) : D.OrbitSpace := Quotient.mk _ x

theorem projection_eq (x y : D.G) : D.projection x = D.projection y ↔ D.q x = D.q y :=
  ⟨Quotient.exact, fun h => @Quotient.sound D.G (Setoid.ker D.q) x y h⟩

theorem projection_fibres (x y : D.G) : D.projection x = D.projection y ↔
    ∃ τ : D.G ≃ₜ D.G, IsDeck D.q τ ∧ τ x = y :=
  (D.projection_eq x y).trans (D.fibre_iff x y)

theorem projection_covering : IsCoveringMap D.projection :=
  covering_of_comp D.quotientHomeo D.projection D.covering

theorem deck_iff (τ : D.G ≃ₜ D.G) : IsDeck D.projection τ ↔ IsDeck D.q τ :=
  forall_congr' fun z => D.projection_eq (τ z) z

/-- The same affine action presented over its orbit space. -/
def onQuotient : TopModel d D.quotientMap where
  G := D.G
  realLie := D.realLie
  q := D.projection
  onto := Quotient.mk_surjective
  covering := D.projection_covering
  orbits := by
    intro x y h
    obtain ⟨τ,hτ,ht⟩ := (D.projection_fibres x y).mp h
    exact ⟨τ,(D.deck_iff τ).mpr hτ,ht⟩
  finiteLinearParts := by
    obtain ⟨L,hL,h⟩ := D.finiteLinearParts
    exact ⟨L,hL,fun τ hτ => h τ ((D.deck_iff τ).mp hτ)⟩
  Γ := D.Γ
  translations := fun g => (D.translations g).trans
    (forall_congr' fun x => (D.projection_eq (g * x) x).symm)
  lattice := D.lattice
  A := D.A
  continuousA := D.continuousA
  continuousInv := D.continuousInv
  contracts := D.contracts
  equivariant := fun _ => rfl

end TopModel

/-! ## Inverting an orbit homeomorphism

An equal-dimensional Sard argument supplies one regular point. Equivariance
then propagates smoothness of the inverse. This avoids an external theorem
about Lie algebras of stabilizers. -/

section RegularPoint
open MeasureTheory

theorem inverse_smooth_somewhere_chart {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (u : OpenPartialHomeomorph E E)
    (hne : u.source.Nonempty) (hu : ∀ z ∈ u.source, ContDiffAt ℝ ∞ u z) :
    ∃ z ∈ u.source, ContDiffAt ℝ ∞ u.symm (u z) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hreg : ∃ z ∈ u.source, (fderiv ℝ u z).det ≠ 0 := by
    by_contra! h
    have hzero := addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f := u) (f' := fderiv ℝ u) (s := u.source)
      (fun x hx => ((hu x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt) h
    rw [u.image_source_eq_target] at hzero
    obtain ⟨x,hx⟩ := hne
    exact (u.open_target.measure_pos μ ⟨u x, u.map_source hx⟩).ne' hzero
  obtain ⟨z,hz,hd⟩ := hreg
  let A := ((fderiv ℝ u z).toLinearMap.equivOfDetNeZero hd).toContinuousLinearEquiv
  refine ⟨z, hz, u.contDiffAt_symm (f₀' := A) (u.map_source hz) ?_ ?_⟩
  · rw [u.left_inv hz]
    exact ((hu z hz).differentiableAt (by simp)).hasFDerivAt
  · rw [u.left_inv hz]
    exact hu z hz

theorem inverse_smooth_somewhere {d : ℕ} {L M : Type} [Nonempty L]
    [TopologicalSpace L] [TopologicalSpace M] [ChartedSpace (Coord d) L]
    [ChartedSpace (Coord d) M] [IsManifold (RI d) ∞ L] [IsManifold (RI d) ∞ M]
    (e : L ≃ₜ M) (hs : ContMDiff (RI d) (RI d) ∞ e) :
    ∃ y, ContMDiffAt (RI d) (RI d) ∞ e.symm y := by
  obtain ⟨x⟩ := ‹Nonempty L›
  let a := chartAt (Coord d) x
  let b := chartAt (Coord d) (e x)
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
  obtain ⟨z,hz,hi⟩ := inverse_smooth_somewhere_chart u hne hu
  have h₁ : e (a.symm z) ∈ b.source := hz.2.2
  have h₂ : e.symm (e (a.symm z)) ∈ a.source := by
    rw [e.symm_apply_apply]
    exact a.map_target hz.1
  refine ⟨e (a.symm z), (contMDiffAt_iff_of_mem_source (x := e x) (y := x) h₁ h₂).mpr
    ⟨e.symm.continuous.continuousAt, ?_⟩⟩
  rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ]
  exact hi

end RegularPoint

/-! ## The two external inputs

These are propositions, supplied as explicit arguments to the final theorem.
Neither is declared as a new axiom. -/

/-- The real topological classification, in the normalized presentation used
in the paper. This includes the expanding automorphism model and compact
contraction of the inverse powers. There is no holomorphic hypothesis. -/
def ShubFranksGromov (d : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (RI d) ∞ X] (f : X → X), Expanding d f → Nonempty (TopModel d f)

/-- Bochner–Montgomery in the case used here. A continuous effective action
by biholomorphisms is jointly smooth over ℝ. This input does not assert that
any orbit map is invertible or has a smooth inverse. -/
def BochnerMontgomery (d : ℕ) : Prop :=
  ∀ (L : Type) [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace (Coord d) L] [LieGroup (RI d) ∞ L]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Coord d) M] [IsManifold (RI d) ∞ M] [IsManifold (CI d) 1 M]
    (Φ : L → M → M), Continuous (uncurry Φ) →
    (∀ x, Φ 1 x = x) → (∀ g h x, Φ (g * h) x = Φ g (Φ h x)) →
    (∀ g, (∀ x, Φ g x = x) → g = 1) →
    (∀ g, MDifferentiable (CI d) (CI d) (Φ g)) →
    ContMDiff ((RI d).prod (RI d)) (RI d) ∞ (uncurry Φ)

/-- A smooth action whose orbit map is a homeomorphism has a smooth orbit
inverse. The image of one regular point can be translated to any point. -/
theorem smooth_orbit {d : ℕ}
    {L : Type} [Group L] [TopologicalSpace L] [ChartedSpace (Coord d) L]
    [LieGroup (RI d) ∞ L]
    {M : Type} [TopologicalSpace M] [ChartedSpace (Coord d) M]
    [IsManifold (RI d) ∞ M] (e : L ≃ₜ M)
    (ha : ContMDiff ((RI d).prod (RI d)) (RI d) ∞
      (fun p : L × M => e (p.1 * e.symm p.2))) :
    ContMDiff (RI d) (RI d) ∞ e ∧ ContMDiff (RI d) (RI d) ∞ e.symm := by
  have hs : ContMDiff (RI d) (RI d) ∞ e := by
    have h := ha.comp (contMDiff_id.prodMk (contMDiff_const (c := e 1))
      (I := RI d) (I' := RI d) (J' := RI d) (M := L))
    simpa only [comp_def, id_eq, e.symm_apply_apply, mul_one] using h
  refine ⟨hs, ?_⟩
  obtain ⟨y, hy⟩ := inverse_smooth_somewhere e hs
  intro x
  let g := e.symm y * (e.symm x)⁻¹
  let T (z : M) := e (g * e.symm z)
  have ht : ContMDiff (RI d) (RI d) ∞ T :=
    ha.comp ((contMDiff_const (c := g)).prodMk contMDiff_id)
  have hxy : T x = y := by simp [T, g]
  have h₁ : ContMDiffAt (RI d) (RI d) ∞ e.symm (T x) := hxy.symm ▸ hy
  have h₂ := (contMDiff_mul_left (I := RI d) (n := ∞) (a := g⁻¹)).contMDiffAt.comp x
    (h₁.comp x (ht x))
  simpa only [comp_def, T, e.symm_apply_apply, inv_mul_cancel_left] using h₂

/-- The action obtained by transporting left translations is continuous
and effective. Its orbit homeomorphism is therefore a diffeomorphism. -/
theorem orbit_diffeomorphism {d : ℕ} (bm : BochnerMontgomery d)
    (L : Type) [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
    [ChartedSpace (Coord d) L] [LieGroup (RI d) ∞ L]
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Coord d) M] [IsManifold (RI d) ∞ M] [IsManifold (CI d) 1 M]
    (e : L ≃ₜ M)
    (h : ∀ g : L, MDifferentiable (CI d) (CI d) (fun x => e (g * e.symm x))) :
    ContMDiff (RI d) (RI d) ∞ e ∧ ContMDiff (RI d) (RI d) ∞ e.symm := by
  refine smooth_orbit e (bm L M (fun g x => e (g * e.symm x)) ?_ ?_ ?_ ?_ h)
  · letI : ContinuousMul L := ⟨(contMDiff_mul (RI d) ∞).continuous⟩
    exact e.continuous.comp (continuous_fst.mul (e.symm.continuous.comp continuous_snd))
  · intro x
    simp
  · intro g k x
    simp [mul_assoc]
  · intro g hg
    simpa using e.injective (hg (e 1))

/-- Transport the *real* Lie group operations along a smooth isomorphism. -/
theorem lie_of_orbit {d : ℕ}
    {L : Type} [Group L] [TopologicalSpace L] [ChartedSpace (Coord d) L]
    [LieGroup (RI d) ∞ L]
    {M : Type} [Group M] [TopologicalSpace M] [ChartedSpace (Coord d) M]
    [IsManifold (RI d) ∞ M] (e : L ≃ₜ M) (he : ∀ g h, e (g * h) = e g * e h)
    (hs : ContMDiff (RI d) (RI d) ∞ e) (ht : ContMDiff (RI d) (RI d) ∞ e.symm) :
    LieGroup (RI d) ∞ M := by
  have h₁ : e 1 = 1 := by
    apply mul_left_cancel (a := e 1)
    rw [← he, one_mul, mul_one]
  have hi (g : L) : e g⁻¹ = (e g)⁻¹ := by
    apply mul_left_cancel (a := e g)
    rw [← he, mul_inv_cancel, h₁, mul_inv_cancel]
  refine { contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · have h := hs.comp ((contMDiff_mul (RI d) ∞ (G := L)).comp (ht.prodMap ht))
    simpa only [Function.comp_def, Prod.map, he, e.apply_symm_apply] using h
  · have h := hs.comp ht.inv
    simpa only [Function.comp_def, hi, e.apply_symm_apply] using h

/-- The old and new atlases have the same topology. Use the identity as the
orbit homeomorphism from the old real Lie group to the new manifold. -/
theorem translation_regularity {d : ℕ} (bm : BochnerMontgomery d)
    {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [cg : ChartedSpace (Coord d) G] [rg : IsManifold (RI d) ∞ G]
    [ig : IsManifold (CI d) 1 G] (hL : HasLieAtlas d G)
    (h : ∀ g : G, MDifferentiable (CI d) (CI d) (fun z => g * z)) :
    LieGroup (RI d) ∞ G := by
  obtain ⟨old, hOld⟩ := hL
  obtain ⟨hs,ht⟩ := @orbit_diffeomorphism d bm G _ _ _ _ old hOld G _ _ _ cg rg ig (Homeomorph.refl G) h
  exact @lie_of_orbit d G _ _ old hOld G _ _ cg rg (Homeomorph.refl G)
    (fun _ _ => rfl) hs ht

/-! ## Theorem A -/

/-- Output data of Theorem A. The affine presentation uses the projection
model.q : model.G → N. The group is a real Lie group, and its complex atlas
makes left translations and all deck transformations holomorphic. The metric
expansion of α and both directions of the conjugacy are explicit. -/
structure Classification (d : ℕ) {X : Type} [TopologicalSpace X]
    [ChartedSpace (Coord d) X] (f : X → X) where
  N : Type
  [topN : TopologicalSpace N]
  [t2N : T2Space N]
  [countableN : SecondCountableTopology N]
  [compactN : CompactSpace N]
  [connectedN : ConnectedSpace N]
  [chartsN : ChartedSpace (Coord d) N]
  [complexN : IsManifold (CI d) 1 N]
  [realN : IsManifold (RI d) ∞ N]
  α : N → N
  holomorphic : MDifferentiable (CI d) (CI d) α
  expanding : Expanding d α
  model : TopModel d α
  [groupCharts : ChartedSpace (Coord d) model.G]
  lie : LieGroup (RI d) ∞ model.G
  lifted : Lifted model
  h : X ≃ₜ N
  forward : MDifferentiable (CI d) (CI d) h
  backward : MDifferentiable (CI d) (CI d) h.symm
  conjugacy : h ∘ f = α ∘ h

/-- The statement, without any assumptions about the availability of
the two external results. Here d is the complex dimension. -/
def TheoremA (d : ℕ) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (CI d) 1 X] [IsManifold (RI d) ∞ X] (f : X → X),
    MDifferentiable (CI d) (CI d) f → Expanding d f → Nonempty (Classification d f)

/-- Conditional only on joint smoothness of the action once the real model is given.
The target N is the orbit quotient of G and α is literally Quotient.map A. -/
theorem classification_of_model {d : ℕ} (bm : BochnerMontgomery d)
    {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ChartedSpace (Coord d) X]
    [IsManifold (CI d) 1 X] [IsManifold (RI d) ∞ X] {f : X → X}
    (D : TopModel d f) (hfC : MDifferentiable (CI d) (CI d) f) (hf : Expanding d f) :
    Nonempty (Classification d f) := by
  let e := D.quotientHomeo
  letI : T2Space D.OrbitSpace := e.symm.t2Space
  letI : SecondCountableTopology D.OrbitSpace := e.secondCountableTopology
  letI : CompactSpace D.OrbitSpace := e.symm.compactSpace
  letI : ConnectedSpace D.OrbitSpace := e.symm.surjective.connectedSpace e.symm.continuous
  letI := transportAtlas d e
  letI := transportManifold (d := d) e (𝕜 := ℂ) 1
  letI := transportManifold (d := d) e (𝕜 := ℝ) ∞
  have hs := transport_smooth (d := d) e (𝕜 := ℂ) 1
  have he := hs.1.mdifferentiable le_rfl
  have hi := hs.2.mdifferentiable le_rfl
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
  letI := liftedAtlas (Coord d) P.covering.isLocalHomeomorph
  have hl : Lifted P := P.upgrade hα hx
  letI := hl.complexCharts
  letI := hl.smoothCharts
  have hlie := translation_regularity bm P.realLie hl.left
  exact ⟨{ N := D.OrbitSpace, α := D.quotientMap, holomorphic := hα, expanding := hx,
           model := P, lie := hlie, lifted := hl, h := e.symm, forward := hi,
           backward := he, conjugacy := hconj }⟩

/-- Theorem A reduced to the two stated external inputs. -/
theorem theoremA (d : ℕ) (sfg : ShubFranksGromov d) (bm : BochnerMontgomery d) :
    TheoremA d := by
  intro X _ _ _ _ _ _ _ _ f hfC hf
  obtain ⟨D⟩ := sfg X f hf
  exact classification_of_model bm D hfC hf

end HolomorphicExpanding
end
