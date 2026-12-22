import HolomorphicExpanding.AffineData

/-!
# Contraction follows from the conjugacy

The automorphism of the model need only be a continuous group automorphism
with continuous inverse. Once it is conjugate to the lift, negative iterates
converge to the identity uniformly on compact sets.
-/
open Filter Metric
open scoped NNReal Topology
namespace HolomorphicExpanding.AffineData
set_option autoImplicit false
variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X}
  {D : LiftGeometry f} (R : AffineData d D)

theorem backwardsOfConjugacy (H : R.G ≃ₜ D.Y) (he : ∀ x, H (R.A x) = D.F (H x)) :
    ContractsBackwards R.A := by
  intro K hK V hV
  have h : H.symm ⁻¹' V ∈ 𝓝 (H 1) :=
    H.symm.continuous.continuousAt (by rwa [H.symm_apply_apply])
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨B,hB⟩ := (hK.image H.continuous).isBounded.subset_closedBall (H 1)
  have hlim : Tendsto (fun n : ℕ => (D.c : ℝ)^n * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one D.c.coe_nonneg
      (show (D.c : ℝ) < 1 from D.contracting.1)).mul_const B
  have hi (x : R.G) : D.F.symm (H x) = H (R.A.symm x) := by
    apply D.F.injective
    rw [D.F.apply_symm_apply,← he,R.A.apply_symm_apply]
  have h1 : D.F.symm (H 1) = H 1 := by rw [hi,map_one]
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  have hb : dist (H ((power R.A n).symm x)) (H 1) ≤ (D.c : ℝ)^n * B := by
    clear hn
    induction n with
    | zero =>
      rw [pow_zero,one_mul]
      exact mem_closedBall.mp (hB (Set.mem_image_of_mem H hx))
    | succ n ih =>
      have hl := D.contracting.toLipschitzWith.dist_le_mul (H ((power R.A n).symm x)) (H 1)
      rw [hi,h1] at hl
      rw [pow_succ',mul_assoc]
      exact hl.trans (mul_le_mul_of_nonneg_left ih D.c.coe_nonneg)
  have hv := hsub (mem_ball.mpr (hb.trans_lt hn))
  simpa only [Set.mem_preimage, H.symm_apply_apply] using hv

end HolomorphicExpanding.AffineData
