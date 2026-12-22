import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Completeness and properness of the lifted metric

A compact set of orbit representatives gives a uniform radius of compactness
under isometries. A globally contracting inverse then pulls any bounded set
into a compact neighborhood of its fixed point.
-/

namespace HolomorphicExpanding
open Function Set Metric Filter
open scoped NNReal Topology
set_option autoImplicit false

/-- Every Cauchy filter contains a translate of a compact neighborhood of
the set of orbit representatives. -/
theorem complete_of_cocompact_isometries {G Y : Type*} [Group G] [MetricSpace Y]
    [LocallyCompactSpace Y] [MulAction G Y]
    (iso : ∀ g : G, Isometry (fun y : Y => g • y)) (K : Set Y) (hK : IsCompact K)
    (hcover : ∀ x : Y, ∃ g : G, ∃ y ∈ K, g • y = x) : CompleteSpace Y := by
  obtain ⟨δ, hδ, hcompact⟩ := hK.exists_isCompact_cthickening
  constructor
  intro f hf
  obtain ⟨s, hs, hsmall⟩ := (Metric.cauchy_iff.mp hf).2 δ hδ
  obtain ⟨x, hx⟩ := hf.1.nonempty_of_mem hs
  obtain ⟨g, y, hy, rfl⟩ := hcover x
  have hmem : (fun t : Y => g • t) '' cthickening δ K ∈ f := by
    refine mem_of_superset hs fun z hz => ⟨g⁻¹ • z, ?_, smul_inv_smul g z⟩
    apply mem_cthickening_of_dist_le _ y _ _ hy
    rw [← (iso g).dist_eq]
    simpa only [smul_inv_smul] using (hsmall z hz (g • y) hx).le
  obtain ⟨u, _, hu⟩ := (hcompact.image (iso g).continuous).isComplete f hf
    (le_principal_iff.mpr hmem)
  exact ⟨u, hu⟩

/-- In a complete locally compact metric space, contraction by the inverse
of a homeomorphism makes every closed ball compact. -/
theorem proper_of_inverse_contraction {Y : Type} [MetricSpace Y] [LocallyCompactSpace Y]
    [CompleteSpace Y] [Nonempty Y] (F : Y ≃ₜ Y) {c : ℝ≥0} (h : ContractingWith c F.symm) :
    ProperSpace Y := by
  let z := ContractingWith.fixedPoint F.symm h
  have hz : IsFixedPt F.symm z := h.fixedPoint_isFixedPt
  obtain ⟨K, hK, hk⟩ := exists_compact_mem_nhds z
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhds_iff.mp hk
  refine ProperSpace.of_seq_closedBall (x := z)
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop) (Eventually.of_forall fun R => ?_)
  have ht : Tendsto (fun n : ℕ => (c : ℝ)^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one c.coe_nonneg
      (show (c : ℝ) < 1 from h.1)).mul_const R
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  refine (hK.image (F.continuous.iterate n)).of_isClosed_subset isClosed_closedBall ?_
  intro x hx
  have hi : LeftInverse (F : Y → Y) F.symm := F.apply_symm_apply
  refine ⟨F.symm^[n] x, hδK ?_, hi.iterate n x⟩
  have hb := (h.toLipschitzWith.iterate n).dist_le_mul_of_le (mem_closedBall.mp hx)
  rw [NNReal.coe_pow, (hz.iterate n).eq] at hb
  exact mem_ball.mpr (hb.trans_lt hn)

end HolomorphicExpanding
