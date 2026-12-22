import HolomorphicExpanding.HallBasic

/-!
# Discreteness of the integral grid
-/

namespace HolomorphicExpanding.HallReal
open Function Topology
set_option autoImplicit false

/-- An integral coordinate chart gives an injective homomorphism with
discrete image in the real group. -/
theorem lattice_embedding {M G I : Type} [Group M] [Group G] [TopologicalSpace G]
    (e : M ≃ (I → ℤ)) (E : G ≃ₜ (I → ℝ)) (j : M →* G)
    (hj : ∀ x, E (j x) = icast (e x)) [Finite I] :
    Injective j ∧ DiscreteTopology j.range := by
  have hi : IsClosedEmbedding (icast (I := I)) :=
    IsClosedEmbedding.piMap (f := fun _ : I => (Int.cast : ℤ → ℝ))
      fun _ => Int.isClosedEmbedding_coe_real
  constructor
  · intro x y h
    apply e.injective
    apply hi.isEmbedding.injective
    rw [← hj, ← hj, h]
  · choose r hr using fun y : j.range => MonoidHom.mem_range.mp y.property
    refine DiscreteTopology.of_continuous_injective (f := fun y => e (r y)) ?_ ?_
    · apply hi.isEmbedding.continuous_iff.mpr
      exact (E.continuous.comp continuous_subtype_val).congr fun y =>
        (congrArg E (hr y).symm).trans (hj _)
    · intro x y h
      exact Subtype.ext ((hr x).symm.trans ((congrArg j (e.injective h)).trans (hr y)))

end HolomorphicExpanding.HallReal
