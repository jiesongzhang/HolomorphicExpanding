import HolomorphicExpanding.AffineData

/-!
# Injectivity before expansion of the affine model

Differences of points in the same fiber lie in a common compact set by finite
linear holonomy and properness. Thus their forward orbits are precompact.
A precompact affine orbit must project to the fixed point of the expanding
lift. Choosing any point in the fiber of this fixed point and translating
it by all powers of a difference forces the difference to be the identity.
-/

namespace HolomorphicExpanding.AffineData

open Function Set Filter
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X}
    {D : LiftGeometry f} (R : AffineData d D) {H : R.G → D.Y}

/-- Differences of points in the same fiber are uniformly confined to a
compact set, even though no metric on the affine group has been chosen. -/
theorem compact_fiber_differences (hc : Continuous H)
    (ha : ∀ (γ : D.Deck) x, H (γ • x) = γ • H x) (hp : IsProperMap H) :
    ∃ K : Set R.G, IsCompact K ∧ ∀ x y : R.G, H x = H y → x⁻¹ * y ∈ K := by
  have := R.topologicalGroup
  let S := range R.linear
  have : Finite S := R.finite
  choose rep hrep using fun b : S => (show ∃ a, R.linear a = b.val from b.property)
  let B := R.K ×ˢ (H ⁻¹' (H '' R.K))
  have hB : IsCompact B := R.compact.prod (hp.isCompact_preimage (R.compact.image hc))
  let diff (γ : D.Deck) (q : R.G × R.G) := (γ • q.1)⁻¹ * (γ • q.2)
  have hdiff (γ : D.Deck) : Continuous (diff γ) :=
    ((R.cont γ).comp continuous_fst).inv.mul ((R.cont γ).comp continuous_snd)
  have hlin (γ : D.Deck) (a b : R.G) :
      diff γ (a, b) = (R.linear γ a)⁻¹ * R.linear γ b := by
    change (γ • a)⁻¹ * (γ • b) = _
    rw [R.affine γ a, R.affine γ b, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  refine ⟨⋃ b : S, diff (rep b) '' B, isCompact_iUnion fun b => hB.image (hdiff _), ?_⟩
  intro x y hxy
  obtain ⟨γ, a, haK, rfl⟩ := R.cover x
  let b : S := ⟨R.linear γ, mem_range_self γ⟩
  have hb : R.linear (rep b) = R.linear γ := hrep b
  have hmem : (a, γ⁻¹ • y) ∈ B := by
    refine ⟨haK, a, haK, ?_⟩
    change H a = H (γ⁻¹ • y)
    rw [ha, ← hxy, ha, inv_smul_smul]
  refine mem_iUnion.mpr ⟨b, (a, γ⁻¹ • y), hmem, ?_⟩
  rw [hlin, hb, ← hlin]
  change (γ • a)⁻¹ * (γ • γ⁻¹ • y) = _
  rw [smul_inv_smul]

/-- The translation part of the affine lift cancels in relative coordinates. -/
theorem affine_iterate_mul (n : ℕ) (x z : R.G) :
    R.T^[n] (x * z) = R.T^[n] x * R.A^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply', ih]
    change R.t * R.A (R.T^[n] x * R.A^[n] z) = R.t * R.A (R.T^[n] x) * R.A (R.A^[n] z)
    rw [map_mul, mul_assoc]

/-- A precompact forward orbit of the affine map projects to the fixed point
of the expanding lift. -/
theorem fiber_of_compact_orbit (hc : Continuous H) (he : ∀ x, H (R.T x) = D.F (H x))
    {p : D.Y} (hfix : D.F p = p) {K : Set R.G} (hK : IsCompact K)
    {z : R.G} (hz : ∀ n : ℕ, R.T^[n] z ∈ K) :
    H z = p := by
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hc.dist (continuous_const (y := p))).continuousOn
  have ht : Tendsto (fun n : ℕ => (D.c : ℝ)^n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.c.coe_nonneg
      (show (D.c : ℝ) < 1 from D.contracting.1)).mul_const M
  have bound (n : ℕ) : dist (H z) p ≤ (D.c : ℝ)^n * M := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero, one_mul]
      exact hM ⟨z, hz 0, rfl⟩
    | succ n ih =>
      have hb := ih (z := R.T z) (fun k => hz (k+1))
      have hi := D.contracting.dist_le_mul (D.F (H z)) (D.F p)
      rw [D.F.symm_apply_apply, D.F.symm_apply_apply, ← he, hfix] at hi
      rw [pow_succ', mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_left hb D.c.coe_nonneg)
  exact dist_le_zero.mp (ge_of_tendsto ht (Eventually.of_forall bound))

/-- A nonidentity element cannot have a relatively compact forward orbit under
the linear part. All powers would lie in the same translate of a compact fiber. -/
theorem eq_one_of_compact_orbit (hc : Continuous H) (he : ∀ x, H (R.T x) = D.F (H x))
    (hp : IsProperMap H) (hs : Function.Surjective H) {K : Set R.G} (hK : IsCompact K)
    {z : R.G} (hz : ∀ n : ℕ, R.A^[n] z ∈ K) : z = 1 := by
  have := R.topologicalGroup
  let p := D.contracting.fixedPoint D.F.symm
  have hfix : D.F p = p := by
    have h : D.F.symm p = p := D.contracting.fixedPoint_isFixedPt
    exact (D.F.symm_apply_eq.mp h).symm
  obtain ⟨b, hb⟩ := hs p
  let B := H ⁻¹' {p}
  have hB : IsCompact B := hp.isCompact_preimage isCompact_singleton
  have hsem : Semiconj H R.T D.F := he
  have hiter (n : ℕ) : R.T^[n] b ∈ B := by
    change H (R.T^[n] b) = p
    rw [hsem.iterate_right n b, hb, iterate_fixed hfix]
  apply R.powers ((fun a : R.G => b⁻¹ * a) '' B) (hB.image (continuous_const.mul continuous_id)) z
  intro m
  refine ⟨b * z^m, ?_, inv_mul_cancel_left _ _⟩
  let P : R.G × R.G → R.G := fun q => q.1 * q.2 ^ m
  have hP : Continuous P := continuous_fst.mul (continuous_snd.pow m)
  change H (b * z^m) = p
  apply R.fiber_of_compact_orbit hc he hfix ((hB.prod hK).image hP)
  intro n
  refine ⟨(R.T^[n] b, R.A^[n] z), ⟨hiter n, hz n⟩, ?_⟩
  rw [R.affine_iterate_mul]
  change R.T^[n] b * (R.A^[n] z)^m = R.T^[n] b * R.A^[n] (z^m)
  apply congrArg (fun w => R.T^[n] b * w)
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ← map_pow, ih]

/-- A proper surjective equivariant semiconjugacy is injective without any
expansion or fixed-point assumption on the affine map. -/
theorem injectiveSemiconjugacy (hc : Continuous H)
    (he : ∀ x, H (R.T x) = D.F (H x))
    (ha : ∀ (γ : D.Deck) x, H (γ • x) = γ • H x)
    (hp : IsProperMap H) (hs : Function.Surjective H) : Function.Injective H := by
  obtain ⟨K, hK, hdiff⟩ := R.compact_fiber_differences hc ha hp
  intro x y hxy
  apply inv_mul_eq_one.mp
  apply R.eq_one_of_compact_orbit hc he hp hs hK
  intro n
  have hsem : Semiconj H R.T D.F := he
  have heq : H (R.T^[n] x) = H (R.T^[n] y) := by
    rw [hsem.iterate_right n x, hsem.iterate_right n y, hxy]
  have hmul := R.affine_iterate_mul n x (x⁻¹ * y)
  rw [mul_inv_cancel_left] at hmul
  have h := hdiff _ _ heq
  rwa [hmul, inv_mul_cancel_left] at h

end HolomorphicExpanding.AffineData
