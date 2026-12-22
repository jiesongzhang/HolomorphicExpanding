import HolomorphicExpanding.AffineData
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness and surjectivity of the equivariant semiconjugacy

The deck action on the target is properly discontinuous. A compact set
of orbit representatives in the domain therefore makes the map proper.
In the opposite direction, compact representatives in the target give a
uniform distance bound to the range. Pulling back by the inverse lift
improves this bound geometrically. The closed range is then all of the target.
-/

namespace HolomorphicExpanding.AffineData
open Function Set Metric Filter
open scoped Topology
set_option autoImplicit false

variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X}
    {D : LiftGeometry f} (R : AffineData d D)

/-- A continuous equivariant map from the cocompact domain is proper. -/
theorem properSemiconjugacy {H : R.G → D.Y} (hc : Continuous H)
    (ha : ∀ (γ : D.Deck) x, H (γ • x) = γ • H x) : IsProperMap H := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun L hL => ?_⟩
  let S := {γ : D.Deck | ((γ • ·) '' (H '' R.K) ∩ L).Nonempty}
  have hS : S.Finite := finite_disjoint_inter_image (R.compact.image hc) hL
  have hK : IsCompact (⋃ γ ∈ S, (γ • ·) '' R.K) :=
    hS.isCompact_biUnion fun γ _ => R.compact.image (R.cont γ)
  apply hK.of_isClosed_subset (hL.isClosed.preimage hc)
  intro x hx
  obtain ⟨γ, z, hz, rfl⟩ := R.cover x
  have hγ : γ ∈ S := ⟨H (γ • z), ⟨H z, mem_image_of_mem H hz, (ha γ z).symm⟩, hx⟩
  exact mem_iUnion₂.mpr ⟨γ, hγ, z, hz, rfl⟩

/-- Expansion of the target lift alone suffices for surjectivity. -/
theorem ontoSemiconjugacy {H : R.G → D.Y} (hc : Continuous H)
    (he : ∀ x, H (R.T x) = D.F (H x))
    (ha : ∀ (γ : D.Deck) x, H (γ • x) = γ • H x) : Surjective H := by
  obtain ⟨B, hB⟩ := D.compact.isBounded.subset_closedBall (H 1)
  have bound (n : ℕ) (y : D.Y) : ∃ x, dist y (H x) ≤ (D.c : ℝ)^n * B := by
    induction n generalizing y with
    | zero =>
      obtain ⟨γ, z, hz, rfl⟩ := D.cover y
      refine ⟨γ • (1 : R.G), ?_⟩
      rw [ha, (D.iso γ).dist_eq, pow_zero, one_mul]
      exact mem_closedBall.mp (hB hz)
    | succ n ih =>
      obtain ⟨x, hx⟩ := ih (D.F y)
      refine ⟨R.T.symm x, ?_⟩
      have hi : D.F.symm (H x) = H (R.T.symm x) := by
        apply D.F.injective
        rw [D.F.apply_symm_apply, ← he, R.T.apply_symm_apply]
      have hl := D.contracting.toLipschitzWith.dist_le_mul (D.F y) (H x)
      rw [D.F.symm_apply_apply, hi] at hl
      rw [pow_succ', mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_left hx D.c.coe_nonneg)
  have hlim : Tendsto (fun n : ℕ => (D.c : ℝ)^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.c.coe_nonneg
      (show (D.c : ℝ) < 1 from D.contracting.1)).mul_const B
  intro y
  change y ∈ range H
  rw [← (R.properSemiconjugacy hc ha).isClosed_range.closure_eq]
  refine Metric.mem_closure_range_iff.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨x, hx⟩ := bound n y
  exact ⟨x, hx.trans_lt hn⟩

end HolomorphicExpanding.AffineData
