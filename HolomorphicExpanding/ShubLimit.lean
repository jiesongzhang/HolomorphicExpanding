import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Shub's iteration for contracting inverse lifts

A comparison map with uniformly bounded one-step error determines a unique
semiconjugacy at bounded distance. No compactness of the covering spaces is
required. All distance estimates refer to the lifted spaces.
-/

open scoped NNReal Topology
open Filter Function

namespace HolomorphicExpanding
set_option autoImplicit false

variable {X Y : Type} [MetricSpace X] [MetricSpace Y]

omit [MetricSpace X] in
/-- Shub's limit with uniform convergence and an explicit error bound.
The initial map may be discontinuous. -/
theorem shubBoundedLimit [CompleteSpace Y]
    (f : X → X) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm) (u : X → Y)
    (B : ℝ) (hb : ∀ x, dist (g.symm (u (f x))) (u x) ≤ B) :
    ∃ H : X → Y, (∀ x, H (f x) = g (H x)) ∧
      (∀ x, dist (u x) (H x) ≤ B / (1 - (c : ℝ))) ∧
      TendstoUniformly (fun n : ℕ => fun x => g.symm^[n] (u (f^[n] x))) H atTop := by
  let U (n : ℕ) (x : X) : Y := g.symm^[n] (u (f^[n] x))
  have hlt : (c : ℝ) < 1 := hc.1
  have hstep (x : X) (n : ℕ) :
      dist (U n x) (U (n+1) x) ≤ B * (c : ℝ)^n := by
    unfold U
    rw [iterate_succ_apply, iterate_succ_apply' f, dist_comm, mul_comm]
    have h := (hc.toLipschitzWith.iterate n).dist_le_mul
      (g.symm (u (f (f^[n] x)))) (u (f^[n] x))
    rw [NNReal.coe_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hb _) (pow_nonneg c.coe_nonneg _))
  have hpoint (x : X) : ∃ y, Tendsto (fun n => U n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (c : ℝ) B hlt (hstep x))
  choose H hH using hpoint
  have ht : Tendsto (fun n : ℕ => B * (c : ℝ)^n / (1 - c)) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one c.coe_nonneg hlt
    simpa using (hpow.const_mul B).div_const (1 - (c : ℝ))
  have hunif : TendstoUniformly U H atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto (c : ℝ) B hlt (hstep x) (hH x) n).trans_lt hn
  refine ⟨H, ?_, fun x =>
    dist_le_of_le_geometric_of_tendsto₀ (c : ℝ) B hlt (hstep x) (hH x), hunif⟩
  · intro x
    have hshift := (hH x).comp (tendsto_add_atTop_nat 1)
    refine tendsto_nhds_unique (hH (f x)) ((g.continuous.tendsto _).comp hshift |>.congr ?_)
    intro n
    simp only [comp_apply,U,iterate_succ_apply' (g.symm : Y → Y),iterate_succ_apply f,
        g.apply_symm_apply]

/-- Shub's limit with uniform convergence and an explicit error bound. -/
theorem shubUniformLimit [CompleteSpace Y]
    (f : X → X) (hf : Continuous f) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm) (u : X → Y) (hu : Continuous u)
    (B : ℝ) (hb : ∀ x, dist (g.symm (u (f x))) (u x) ≤ B) :
    ∃ H : X → Y, Continuous H ∧ (∀ x, H (f x) = g (H x)) ∧
      (∀ x, dist (u x) (H x) ≤ B / (1 - (c : ℝ))) ∧
      TendstoUniformly (fun n : ℕ => fun x => g.symm^[n] (u (f^[n] x))) H atTop := by
  obtain ⟨H,he,hd,ht⟩ := shubBoundedLimit f g hc u B hb
  refine ⟨H, ht.continuous ?_, he, hd, ht⟩
  exact (Eventually.of_forall fun n =>
    (g.symm.continuous.iterate n).comp (hu.comp (hf.iterate n))).frequently

/-- Pointwise formulation of Shub's limit. -/
theorem shubLimit [CompleteSpace Y]
    (f : X → X) (hf : Continuous f) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm) (u : X → Y) (hu : Continuous u)
    (B : ℝ) (hb : ∀ x, dist (g.symm (u (f x))) (u x) ≤ B) :
    ∃ H : X → Y, Continuous H ∧ (∀ x, H (f x) = g (H x)) ∧
      (∀ x, Tendsto (fun n : ℕ => g.symm^[n] (u (f^[n] x))) atTop (𝓝 (H x))) := by
  obtain ⟨H,hH,he,_,ht⟩ := shubUniformLimit f hf g hc u hu B hb
  exact ⟨H,hH,he,ht.tendsto_at⟩

omit [MetricSpace X] in
/-- Bounded distance determines a semiconjugacy uniquely. -/
theorem shubUnique (f : X → X) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm) {H K : X → Y}
    (hH : ∀ x, H (f x) = g (H x)) (hK : ∀ x, K (f x) = g (K x))
    (B : ℝ) (hb : ∀ x, dist (H x) (K x) ≤ B) : H = K := by
  have hlt : (c : ℝ) < 1 := hc.1
  have ht : Tendsto (fun n : ℕ => (c : ℝ)^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c.coe_nonneg hlt).mul_const B
  have hbound (n : ℕ) (x : X) : dist (H x) (K x) ≤ (c : ℝ)^n * B := by
    induction n generalizing x with
    | zero => simpa using hb x
    | succ n ih =>
      have hh := hc.dist_le_mul (H (f x)) (K (f x))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (f x)) c.coe_nonneg |>.trans_eq ?_)
      · simpa only [hH, hK, g.symm_apply_apply] using hh
      · rw [pow_succ', mul_assoc]
  funext x
  exact dist_le_zero.mp (ge_of_tendsto ht (Eventually.of_forall fun n => hbound n x))

section Equivariance

variable {Γ : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

/-- Equivariant maps into an isometric action have bounded distance when the
source action has a compact set meeting each orbit. -/
theorem equivariantDistanceBound (isoY : ∀ γ : Γ, Isometry (fun y : Y => γ • y))
    (K : Set X) (hk : IsCompact K) (hcov : ∀ x : X, ∃ γ : Γ, ∃ y ∈ K, γ • y = x)
    {H J : X → Y} (hH : Continuous H) (hJ : Continuous J)
    (eH : ∀ (γ : Γ) x, H (γ • x) = γ • H x)
    (eJ : ∀ (γ : Γ) x, J (γ • x) = γ • J x) :
    ∃ B : ℝ, ∀ x, dist (H x) (J x) ≤ B := by
  obtain ⟨B,hB⟩ := hk.bddAbove_image (hH.dist hJ).continuousOn
  refine ⟨B,fun x => ?_⟩
  obtain ⟨γ,y,hy,rfl⟩ := hcov x
  rw [eH,eJ,(isoY γ).dist_eq]
  exact hB (Set.mem_image_of_mem _ hy)

/-- The equivariant case needs no externally supplied error bound. Each
finite-stage map is equivariant because the two lifts induce the same
endomorphism on the group. -/
theorem shubSemiconj [CompleteSpace Y]
    (f : X → X) (hf : Continuous f) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm) (isoY : ∀ γ : Γ, Isometry (fun y : Y => γ • y))
    (K : Set X) (hk : IsCompact K) (hcov : ∀ x : X, ∃ γ : Γ, ∃ y ∈ K, γ • y = x)
    (φ : Γ →* Γ) (ef : ∀ (γ : Γ) x, f (γ • x) = φ γ • f x)
    (eg : ∀ (γ : Γ) y, g (γ • y) = φ γ • g y)
    (u : X → Y) (hu : Continuous u) (eu : ∀ (γ : Γ) x, u (γ • x) = γ • u x) :
    ∃ H : X → Y, Continuous H ∧ (∀ x, H (f x) = g (H x)) ∧
      (∀ (γ : Γ) x, H (γ • x) = γ • H x) := by
  have eg' (γ : Γ) (y : Y) : g.symm (φ γ • y) = γ • g.symm y := by
    apply g.injective
    rw [g.apply_symm_apply,eg,g.apply_symm_apply]
  let U (n : ℕ) (x : X) : Y := g.symm^[n] (u (f^[n] x))
  have eU (n : ℕ) (γ : Γ) (x : X) : U n (γ • x) = γ • U n x := by
    induction n generalizing γ x with
    | zero => exact eu γ x
    | succ n ih =>
      have step (z : X) : U (n+1) z = g.symm (U n (f z)) := by
        unfold U
        rw [iterate_succ_apply' (g.symm : Y → Y),iterate_succ_apply f]
      rw [step,step,ef,ih,eg']
  have h₁ : Continuous (U 1) := g.symm.continuous.comp (hu.comp hf)
  obtain ⟨B,hB⟩ := equivariantDistanceBound isoY K hk hcov h₁ hu (eU 1) eu
  obtain ⟨H,hH,he,ht⟩ := shubLimit f hf g hc u hu B hB
  refine ⟨H,hH,he,fun γ x => ?_⟩
  exact tendsto_nhds_unique (ht (γ • x))
    (((isoY γ).continuous.tendsto _).comp (ht x) |>.congr fun n => (eU n γ x).symm)

/-- Equivariant semiconjugacies of the same two maps agree. -/
theorem shubUniqueEquivariant
    (f : X → X) (g : Y ≃ₜ Y) {c : ℝ≥0} (hc : ContractingWith c g.symm)
    (isoY : ∀ γ : Γ, Isometry (fun y : Y => γ • y)) (K : Set X) (hk : IsCompact K)
    (hcov : ∀ x : X, ∃ γ : Γ, ∃ y ∈ K, γ • y = x)
    {H J : X → Y} (hH : Continuous H) (hJ : Continuous J)
    (efH : ∀ x, H (f x) = g (H x)) (efJ : ∀ x, J (f x) = g (J x))
    (eH : ∀ (γ : Γ) x, H (γ • x) = γ • H x)
    (eJ : ∀ (γ : Γ) x, J (γ • x) = γ • J x) :
    H = J := by
  obtain ⟨B,hB⟩ := equivariantDistanceBound isoY K hk hcov hH hJ eH eJ
  exact shubUnique f g hc efH efJ B hB

end Equivariance
end HolomorphicExpanding
