import HolomorphicExpanding.CoverGeometry
import HolomorphicExpanding.LiftGrowth
import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# Virtual nilpotence of the fundamental group

Monodromy identifies the fundamental group at a base point with the opposite
of the deck group. Inversion removes the opposite group before transporting
a finite-index nilpotent subgroup.
-/

noncomputable section
namespace HolomorphicExpanding
set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] {f : X → X}

/-- The given action realizes the covering as a quotient covering. -/
theorem LiftGeometry.quotientCover (D : LiftGeometry f) :
    IsQuotientCoveringMap D.p D.Deck := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).mpr
    ⟨D.covering,D.onto,⟨fun g => (D.iso g).continuous⟩,?_,?_⟩
  · exact { right_cancel' := fun _ _ _ he => D.deck_unique he }
  · intro x y
    exact eq_comm.trans (D.fibres y x)

/-- The identification depends on the chosen point above the base point. -/
def LiftGeometry.deckEquivPiOne (D : LiftGeometry f) {x : X} (z : D.p ⁻¹' {x}) :
    D.Deck ≃* FundamentalGroup X x :=
  (MulEquiv.inv' D.Deck).trans (D.quotientCover.fundamentalGroupEquiv z).symm

/-- The expanding lift forces virtual nilpotence of the fundamental group
with any base point. -/
theorem LiftGeometry.virtuallyNilpotent_pi1 (D : LiftGeometry f) (x : X) :
    Group.IsVirtuallyNilpotent (FundamentalGroup X x) := by
  obtain ⟨z,hz⟩ := D.onto x
  let e := D.deckEquivPiOne (x := x) ⟨z,hz⟩
  obtain ⟨N,hN,hI⟩ := D.virtuallyNilpotent
  refine ⟨N.map e.toMonoidHom, (Group.isNilpotent_congr (e.subgroupMap N)).mp hN, ?_⟩
  exact Subgroup.FiniteIndex.map_of_surjective N e.surjective

/-- Fundamental group formulation for the metric universal covering. -/
theorem CoverGeometry.virtuallyNilpotent_pi1 [T2Space X] [CompactSpace X]
    (C : CoverGeometry f) (x : X) : Group.IsVirtuallyNilpotent (FundamentalGroup X x) :=
  C.toLiftGeometry.virtuallyNilpotent_pi1 x

end HolomorphicExpanding
end
