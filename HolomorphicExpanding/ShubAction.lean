import HolomorphicExpanding.ShubLimit
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Data.Set.Finite.Lattice

/-!
# Equivariant semiconjugacy without an initial continuous map

Choose a translate of a compact fundamental set through each point. The
resulting map into a single orbit can be discontinuous. Proper discontinuity
controls the ambiguity of these choices, and contraction kills the error.
Continuity follows from the same estimate applied on small neighborhoods.
-/

open scoped NNReal Topology
open Filter Function Set

namespace HolomorphicExpanding
set_option autoImplicit false

variable {X Y : Type} [TopologicalSpace X] [MetricSpace Y]

/-- An intertwining map of uniformly bounded local oscillation is continuous
when the inverse of the target map contracts. -/
theorem shubContinuous (f : X → X) (hf : Continuous f) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm) {H : X → Y} (hH : ∀ x, H (f x) = g (H x))
    (B : ℝ) (hB : ∀ x, ∀ᶠ z in 𝓝 x, dist (H z) (H x) ≤ B) :
    Continuous H := by
  have hlt : (c : ℝ) < 1 := hc.1
  have ht : Tendsto (fun n : ℕ => (c : ℝ)^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c.coe_nonneg hlt).mul_const B
  have hbound (n : ℕ) (x : X) :
      ∀ᶠ z in 𝓝 x, dist (H z) (H x) ≤ (c : ℝ)^n * B := by
    induction n generalizing x with
    | zero => simpa using hB x
    | succ n ih =>
      filter_upwards [(hf.tendsto x).eventually (ih (f x))] with z hz
      have hh := hc.dist_le_mul (H (f z)) (H (f x))
      rw [pow_succ',mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hz c.coe_nonneg)
      simpa only [hH,g.symm_apply_apply] using hh
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hbound n x] with z hz using hz.trans_lt hn

variable {Γ : Type} [Group Γ] [MulAction Γ X] [MulAction Γ Y]

/-- A compact set of orbit representatives and proper discontinuity on the
source suffice for the construction. Neither a continuous comparison map nor
a continuous equivariant homotopy is an assumption. -/
theorem shubSemiconjOfAction [LocallyCompactSpace X] [CompleteSpace Y] [Nonempty Y]
    [ProperlyDiscontinuousSMul Γ X]
    (f : X → X) (hf : Continuous f) (g : Y ≃ₜ Y) {c : ℝ≥0}
    (hc : ContractingWith c g.symm)
    (contX : ∀ γ : Γ, Continuous (fun x : X => γ • x))
    (isoY : ∀ γ : Γ, Isometry (fun y : Y => γ • y))
    (K : Set X) (hk : IsCompact K) (hcov : ∀ x : X, ∃ γ : Γ, ∃ y ∈ K, γ • y = x)
    (φ : Γ →* Γ) (ef : ∀ (γ : Γ) x, f (γ • x) = φ γ • f x)
    (eg : ∀ (γ : Γ) y, g (γ • y) = φ γ • g y) :
    ∃ H : X → Y, Continuous H ∧ (∀ x, H (f x) = g (H x)) ∧
      (∀ (γ : Γ) x, H (γ • x) = γ • H x) := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  obtain ⟨L,hL,hKL,_⟩ :=
    exists_compact_between (hk.union (hk.image hf)) isOpen_univ (subset_univ _)
  choose σ hσ using hcov
  have hrep (x : X) : (σ x)⁻¹ • x ∈ K := by
    obtain ⟨z,hz,hxz⟩ := hσ x
    have h : (σ x)⁻¹ • x = z := (congrArg ((σ x)⁻¹ • ·) hxz.symm).trans (inv_smul_smul _ _)
    exact h.symm ▸ hz
  let u (x : X) := σ x • y₀
  -- Only finitely many choices are possible after translating back into L.
  let S := {γ : Γ | (((γ • ·) : X → X) '' K ∩ L).Nonempty}
  have hS : S.Finite := finite_disjoint_inter_image hk hL
  obtain ⟨D,hD⟩ := (hS.image (fun γ => dist (γ • y₀) y₀)).bddAbove
  have hbound (γ : Γ) (x : X) (hx : γ⁻¹ • x ∈ L) : dist (u x) (γ • y₀) ≤ D := by
    have hmem : γ⁻¹ * σ x ∈ S := by
      refine ⟨γ⁻¹ • x, ⟨(σ x)⁻¹ • x,hrep x,?_⟩,hx⟩
      simp only [mul_smul,smul_inv_smul]
    have hh := hD (mem_image_of_mem _ hmem)
    change dist ((γ⁻¹ * σ x) • y₀) y₀ ≤ D at hh
    rw [mul_smul] at hh
    rw [← (isoY γ⁻¹).dist_eq (u x) (γ • y₀),inv_smul_smul]
    exact hh
  let B := (c : ℝ) * (D + dist y₀ (g y₀))
  have hb (x : X) : dist (g.symm (u (f x))) (u x) ≤ B := by
    have hmem : (φ (σ x))⁻¹ • f x ∈ L := by
      apply interior_subset
      apply hKL
      right
      exact ⟨_,hrep x,by rw [ef,map_inv]⟩
    have hh := hbound (φ (σ x)) (f x) hmem
    have ht := dist_triangle (u (f x)) (φ (σ x) • y₀) (g (u x))
    have hcomp : dist (u (f x)) (g (u x)) ≤ D + dist y₀ (g y₀) := by
      refine ht.trans (add_le_add hh ?_)
      unfold u
      rw [eg,(isoY _).dist_eq]
    have hl := hc.dist_le_mul (u (f x)) (g (u x))
    rw [g.symm_apply_apply] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hcomp c.coe_nonneg)
  obtain ⟨H,he,hclose,_⟩ := shubBoundedLimit f g hc u B hb
  let C := B / (1 - (c : ℝ)) + D
  have hlocal (γ : Γ) (x : X) (hx : γ⁻¹ • x ∈ L) : dist (H x) (γ • y₀) ≤ C :=
    (dist_triangle (H x) (u x) _).trans
      (add_le_add ((dist_comm _ _).trans_le (hclose x)) (hbound γ x hx))
  have hsmall (x : X) : (σ x)⁻¹ • x ∈ interior L := hKL (Or.inl (hrep x))
  refine ⟨H,shubContinuous f hf g hc he (C+C) ?_,he,?_⟩
  · intro x
    filter_upwards [(contX (σ x)⁻¹).continuousAt
      (isOpen_interior.mem_nhds (hsmall x))] with z hz
    exact (dist_triangle_right (H z) (H x) (σ x • y₀)).trans
      (add_le_add (hlocal _ _ (interior_subset hz)) (hlocal _ _ (interior_subset (hsmall x))))
  · -- Compare the maps on Γ × X so the same uniqueness lemma handles the twist.
    let P (p : Γ × X) := (φ p.1,f p.2)
    let A (p : Γ × X) := H (p.1 • p.2)
    let J (p : Γ × X) := p.1 • H p.2
    have hA (p : Γ × X) : A (P p) = g (A p) := by simp only [A,P,← ef,he]
    have hJ (p : Γ × X) : J (P p) = g (J p) := by simp only [J,P,eg,he]
    have hAJ : A = J := by
      apply shubUnique P g hc hA hJ (C+C)
      rintro ⟨γ,x⟩
      change dist (H (γ • x)) (γ • H x) ≤ C+C
      apply (dist_triangle_right _ _ ((γ * σ x) • y₀)).trans
      refine add_le_add (hlocal _ _ ?_) ?_
      · rw [mul_inv_rev,mul_smul,inv_smul_smul]
        exact interior_subset (hsmall x)
      · rw [mul_smul,(isoY γ).dist_eq]
        exact hlocal _ _ (interior_subset (hsmall x))
    exact fun γ x => congrFun hAJ (γ,x)

end HolomorphicExpanding
