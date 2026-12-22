import HolomorphicExpanding.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Holomorphic averages as local smooth coordinates

The estimates here apply in arbitrary finite complex dimension. We first obtain
smoothness directly from Cauchy's inequality on complex lines. The same estimate
permits differentiation of a compactly supported average in a fixed chart.
-/

noncomputable section
open scoped ContDiff Topology
open Set Filter Function Metric Asymptotics MeasureTheory
namespace HolomorphicExpanding

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- For a continuous family of holomorphic maps, the derivative at a fixed
point varies continuously with the parameter. -/
private theorem continuousOn_family_fderiv {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] {K : Set P} {u : P → E → E} {a x : E} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ ball a r)
    (hu : ∀ p ∈ K, ∀ z ∈ closedBall a (r+r), ContinuousAt (uncurry u) (p,z))
    (hd : ∀ p ∈ K, ∀ z ∈ closedBall a (r+r), DifferentiableAt ℂ (u p) z) :
    ContinuousOn (fun p => fderiv ℂ (u p) x) K := by
  intro p hp
  refine tendsto_iff_seq_tendsto.mpr ?_
  intro q hq
  obtain ⟨ht,hm⟩ := tendsto_nhdsWithin_iff.mp hq
  have unif := uniform_slice (T := u) (isCompact_closedBall _ _) ht (hu p hp)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  have hN := Metric.tendstoUniformlyOn_iff.mp unif _ (mul_pos (half_pos he) hr)
  filter_upwards [hN,hm] with n hn hn'
  have bound (z) (hz : z ∈ closedBall a (r+r)) : ‖(u p - u (q n)) z‖ ≤ ε / 2 * r := by
    simpa only [Pi.sub_apply, ← dist_eq_norm] using (hn z hz).le
  have hb := cauchyBound hr (mul_pos (half_pos he) hr).le hx
    (fun z hz => (hd p hp z hz).sub (hd (q n) hn' z hz)) bound
  have hx' := (closedBall_subset_closedBall (le_add_of_nonneg_right hr.le))
    (ball_subset_closedBall hx)
  rw [fderiv_sub (hd p hp x hx') (hd (q n) hn' x hx'), mul_div_cancel_right₀ _ hr.ne'] at hb
  rw [comp_apply, dist_comm, dist_eq_norm]
  exact hb.trans_lt (half_lt_self he)

section SeveralVariables

variable {s : Set E} {f : E → E}

/-- Apply the family estimate to translations of a single coordinate map. -/
private theorem holomorphic_fderiv_continuousAt (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) {x : E} (hx : x ∈ s) :
    ContinuousAt (fderiv ℂ f) x := by
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  have hmem (p : E) (hp : p ∈ ball x r) (z : E) (hz : z ∈ closedBall (0 : E) (r+r)) :
      p + z ∈ s := by
    apply hsub
    rw [mem_ball]
    have h := dist_triangle (p + z) p x
    rw [add_comm _ _, dist_add_self_left] at h
    rw [add_comm _ _]
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball] at hp
    unfold r at *
    linarith
  have h := continuousOn_family_fderiv (u := fun p z => f (p + z))
    (K := ball x r) hr (mem_ball_self (x := (0 : E)) hr)
    (fun p hp z hz => (hf.continuousOn.continuousAt (hs.mem_nhds (hmem p hp z hz))).comp
      (f := fun q : E × E => q.1 + q.2) (continuousAt_fst.add continuousAt_snd))
    (fun p hp z hz => (hf.differentiableAt (hs.mem_nhds (hmem p hp z hz))).comp z
      (f := fun w => p + w) (differentiableAt_id.const_add p))
  simpa only [fderiv_comp_add_left, add_zero] using h.continuousAt (ball_mem_nhds x hr)

private def directionalQuotient (f : E → E) (v : E) (t : ℂ) (x : E) :=
  if t = 0 then fderiv ℂ f x v else t⁻¹ • (f (x + t • v) - f x)

/-- Strict differentiability controls the difference quotient uniformly as
the base point moves. At a zero step it is filled in by the derivative. -/
private theorem directionalQuotient_continuousAt (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (v : E) {x : E} (hx : x ∈ s) :
    ContinuousAt (uncurry (directionalQuotient f v)) (0,x) := by
  have hc := holomorphic_fderiv_continuousAt hs hf hx
  have hstrict : HasStrictFDerivAt f (fderiv ℂ f x) x :=
    hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
      (eventually_of_mem (hs.mem_nhds hx) fun y hy =>
        (hf.differentiableAt (hs.mem_nhds hy)).hasFDerivAt) hc
  let l := 𝓝 ((0 : ℂ),x)
  let P (q : ℂ × E) := (q.2 + q.1 • v, q.2)
  have hP : Tendsto P l (𝓝 (x,x)) := by
    have h : Continuous P := (continuous_snd.add (continuous_fst.smul continuous_const)).prodMk
      continuous_snd
    simpa only [P, zero_smul, add_zero] using h.tendsto (0,x)
  have hO : (fun q => (P q).1 - (P q).2) =O[l] (fun q => q.1) := by
    apply isBigO_of_le' (c := ‖v‖)
    intro q
    simp [P, norm_smul, mul_comm]
  have hlim := ((hstrict.isLittleO.comp_tendsto hP).trans_isBigO hO).tendsto_inv_smul_nhds_zero
  have hzero : Tendsto (fun q : ℂ × E => fderiv ℂ f q.2 v) l (𝓝 (fderiv ℂ f x v)) :=
    (hc.clm_apply (continuousAt_const (y := v))).tendsto.comp (continuous_snd.tendsto (0,x))
  have hne := hlim.add (tendsto_const_nhds (x := fderiv ℂ f x v))
  rw [zero_add] at hne
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hzero ε he,Metric.tendsto_nhds.mp hne ε he] with q h₁ h₂
  by_cases hq : q.1 = 0
  · simpa only [uncurry, directionalQuotient, ite_eq_left hq, ite_true] using h₁
  · simpa only [uncurry, directionalQuotient, ite_eq_right hq, ite_true, P, comp_apply, add_sub_cancel_left,
      map_smul, smul_sub, inv_smul_smul₀ hq, sub_add_cancel] using h₂

private theorem directional_holomorphic (hs : IsOpen s)
    (hf : DifferentiableOn ℂ f s) (v : E) :
    DifferentiableOn ℂ (fun x => fderiv ℂ f x v) s := by
  intro x hx
  obtain ⟨R,hR,hsub⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hx)
  let r := R/4
  have hr : 0 < r := by unfold r; positivity
  let K := closedBall x (r+r)
  have hK : K ⊆ s :=
    (closedBall_subset_ball (show r+r < R by unfold r; linarith)).trans hsub
  obtain ⟨t,ht⟩ := Filter.exists_seq_tendsto (𝓝[≠] (0 : ℂ))
  obtain ⟨ht₀,ht'⟩ := tendsto_nhdsWithin_iff.mp ht
  have tv : Tendsto (fun n => t n • v) atTop (𝓝 0) := by
    simpa using ht₀.smul (tendsto_const_nhds (x := v))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht'.and (tv.eventually (ball_mem_nhds 0 hr)))
  have hlim := uniform_slice (T := directionalQuotient f v)
    (isCompact_closedBall x (r+r)) (ht₀.comp (tendsto_add_atTop_nat N))
    (fun z hz => directionalQuotient_continuousAt hs hf v (hK hz))
  have hd (n : ℕ) (z : E) (hz : z ∈ K) :
      DifferentiableAt ℂ (directionalQuotient f v (t (n+N))) z := by
    obtain ⟨hne, hb⟩ := hN (n+N) (Nat.le_add_left _ _)
    have hmem : z + t (n+N) • v ∈ s := by
      apply hsub
      rw [mem_ball]
      have h := dist_triangle (z + t (n+N) • v) z x
      rw [add_comm _ _, dist_add_self_left] at h
      rw [add_comm _ _]
      rw [dist_zero_right] at hb
      rw [show K = closedBall x (r+r) from rfl, mem_closedBall] at hz
      unfold r at *
      linarith
    have hne' : t (n+N) ≠ 0 := hne
    unfold directionalQuotient
    simp only [ite_eq_right hne']
    exact (( (hf.differentiableAt (hs.mem_nhds hmem)).comp z
      (f := fun w => w + t (n+N) • v) (differentiableAt_id.add_const _)).sub
      (hf.differentiableAt (hs.mem_nhds (hK hz)))).const_smul _
  have H := differentiableAt_uniformLimit hr hlim hd
  have h₀ : directionalQuotient f v 0 = fun y => fderiv ℂ f y v := by
    funext y
    simp [directionalQuotient]
  rw [h₀] at H
  exact H.differentiableWithinAt

/-- Complex differentiability on an open set implies smoothness, also in
several variables. The induction takes one directional derivative at a time. -/
theorem holomorphic_contDiffOn (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing f with
  | zero => simpa using hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨hf, by simp, contDiffOn_clm_apply.mpr fun v => ih (directional_holomorphic hs hf v)⟩

end SeveralVariables

section Average

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  {L : Type*} [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L] {μ : Measure L} [IsFiniteMeasureOnCompacts μ]

/-- An average of holomorphic maps uniformly close to the identity supplies
a smooth local chart. The first derivative of the deviation from the identity
has norm at most 1/4 by Cauchy's inequality. -/
theorem localInverse_holAverage {χ : L → ℝ} {u : L → E → E} {a : E} {r : ℝ}
    (hr : 0 < r) (hc : Continuous χ) (hk : HasCompactSupport χ)
    (hn : ∀ g, 0 ≤ χ g) (hi : ∫ g, χ g ∂μ = 1)
    (hu : ∀ g ∈ tsupport χ, ∀ z ∈ closedBall a (r+r), ContinuousAt (uncurry u) (g,z))
    (hd : ∀ g ∈ tsupport χ, ∀ z ∈ closedBall a (r+r), DifferentiableAt ℂ (u g) z)
    (hb : ∀ g ∈ tsupport χ, ∀ z ∈ closedBall a (r+r), ‖u g z - z‖ ≤ r/4) :
    ∃ W : E → E, ContDiffAt ℝ ∞ W (∫ g, χ g • u g a ∂μ) ∧
      ∀ᶠ z in 𝓝 a, W (∫ g, χ g • u g z ∂μ) = z := by
  let := FiniteDimensional.completeSpace ℂ E
  let K := tsupport χ
  let ν := μ.restrict K
  let B := ball a r
  let v (g : L) (x : E) := u g x - x
  let F (x : E) (g : L) := χ g • v g x
  let D (x : E) (g : L) := χ g • fderiv ℂ (v g) x
  let A (x : E) := x + ∫ g, F x g ∂ν
  let T (x : E) := ∫ g, D x g ∂ν
  have hK : IsCompact K := hk
  have hsub : B ⊆ closedBall a (r+r) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (le_add_of_nonneg_right hr.le))
  have hKae : ∀ᵐ g ∂ν, g ∈ K := ae_restrict_mem hK.measurableSet
  have hχ : Integrable χ ν := (hc.integrable_of_hasCompactSupport hk).restrict
  have hnχ : ∫ g, χ g ∂ν = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hg => image_eq_zero_of_notMem_tsupport hg)).trans hi
  have hv (g : L) (hg : g ∈ K) (x : E) (hx : x ∈ closedBall a (r+r)) :
      ContinuousAt (uncurry v) (g,x) :=
    (hu g hg x hx).sub continuousAt_snd
  have hv' (g : L) (hg : g ∈ K) (x : E) (hx : x ∈ closedBall a (r+r)) :
      DifferentiableAt ℂ (v g) x := (hd g hg x hx).sub differentiableAt_id
  have hint (x : E) (hx : x ∈ B) : Integrable (F x) ν := by
    apply ContinuousOn.integrableOn_compact hK
    intro g hg
    exact (hc.continuousAt.smul ((hv g hg x (hsub hx)).comp
      (f := fun t => (t,x)) (continuousAt_id.prodMk continuousAt_const))).continuousWithinAt
  have hbound (g : L) (hg : g ∈ K) (x : E) (hx : x ∈ B) :
      ‖D x g‖ ≤ χ g * (1/4) := by
    have hh := cauchyBound hr (show 0 ≤ r/4 by positivity) hx (hv' g hg) (hb g hg)
    rw [show r/4/r = 1/4 by field_simp] at hh
    unfold D
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hn g)]
    exact mul_le_mul_of_nonneg_left hh (hn g)
  have hder (x : E) (hx : x ∈ B) :
      HasFDerivAt A (ContinuousLinearMap.id ℂ E + T x) x := by
    have hcont : ContinuousOn (D x) K :=
      hc.continuousOn.smul (continuousOn_family_fderiv hr hx hv hv')
    have hnb : B ∈ 𝓝 x := isOpen_ball.mem_nhds hx
    refine (hasFDerivAt_id x).add (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := ν) (F := F) (F' := D) (bound := fun g => χ g * (1/4)) hnb
      (eventually_of_mem hnb fun y hy => (hint y hy).aestronglyMeasurable) (hint x hx)
      (hcont.aestronglyMeasurable hK.measurableSet) (hKae.mono hbound) (hχ.mul_const _) ?_)
    filter_upwards [hKae] with g hg y hy
    exact (hv' g hg y (hsub hy)).hasFDerivAt.fun_const_smul (χ g)
  have hval (x : E) (hx : x ∈ B) : A x = ∫ g, χ g • u g x ∂μ := by
    have hconst : ∫ g, χ g • x ∂ν = x := by rw [integral_smul_const, hnχ, one_smul]
    change x + (∫ g, F x g ∂ν) = _
    conv_lhs => lhs; rw [← hconst]
    rw [← integral_add (hχ.smul_const x) (hint x hx)]
    have heq : (fun g => χ g • x + F x g) = fun g => χ g • u g x := by
      funext g
      simp [F, v, smul_sub]
    rw [heq]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun _ hg => by rw [image_eq_zero_of_notMem_tsupport hg, zero_smul])
  have h₀ : a ∈ B := mem_ball_self hr
  have hT : ‖T a‖ ≤ 1/4 := by
    have he := norm_integral_le_of_norm_le (f := D a) (hχ.mul_const (1/4))
      (hKae.mono fun g hg => hbound g hg a h₀)
    rwa [integral_mul_const, hnχ, one_mul] at he
  let M := ContinuousLinearMap.id ℂ E + T a
  have hinj : Injective M.toLinearMap := by
    intro x y hxy
    have hz : M (x-y) = 0 := (map_sub M x y).trans (sub_eq_zero.mpr hxy)
    have ht : T a (x-y) = -(x-y) := eq_neg_of_add_eq_zero_right hz
    have hle := ((T a).le_opNorm (x-y)).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    rw [ht, norm_neg] at hle
    apply sub_eq_zero.mp
    exact norm_le_zero_iff.mp (by linarith)
  let e : E ≃L[ℂ] E := ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj))
  have hdiff : DifferentiableOn ℂ A B := fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  have hA : ContDiffAt ℂ ∞ A a :=
    (holomorphic_contDiffOn isOpen_ball hdiff).contDiffAt (ball_mem_nhds a hr)
  have hA' : HasFDerivAt A (e : E →L[ℂ] E) a := hder a h₀
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hA.localInverse hA' hinfty, ?_, ?_⟩
  · rw [← hval a h₀]
    exact (hA.to_localInverse hA' hinfty).restrict_scalars ℝ
  · filter_upwards [ball_mem_nhds a hr,
      (hA.hasStrictFDerivAt hA' hinfty).eventually_left_inverse] with z hz hzi
    rw [← hval z hz]
    exact hzi

end Average

end HolomorphicExpanding
end
