import HolomorphicExpanding.DeckAlgebra
import HolomorphicExpanding.RiemannianLift
import HolomorphicExpanding.UniversalCover
import HolomorphicExpanding.TorsionInduction

/-!
# Unconditional conclusions for a real expanding map

The derivative inequality on a compact manifold yields a universal covering
with a globally contracting inverse lift. The group-theoretic conclusions
use the proof of polynomial growth, Gromov's theorem, and the finiteness of
conjugacy classes of torsion of fixed order.
-/

namespace HolomorphicExpanding
open Function
open scoped ContDiff Manifold
set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] {f : X → X}

namespace LiftGeometry

variable (D : LiftGeometry f)

theorem torsionFree : IsMulTorsionFree D.Deck := by
  have := D.finiteGeneration
  exact D.torsionFree_of_finite (finiteTorsionClasses D.virtuallyNilpotent)

include D in
theorem torsionFree_pi1 (x : X) : IsMulTorsionFree (FundamentalGroup X x) := by
  have := D.torsionFree
  obtain ⟨z,hz⟩ := D.onto x
  let e := (D.deckEquivPiOne (x := x) ⟨z,hz⟩).symm
  exact e.injective.isMulTorsionFree e.toMonoidHom

/-- Facts available to the algebraic realization step. -/
structure DeckFacts : Prop where
  fg : Group.FG D.Deck
  virtuallyNilpotent : Group.IsVirtuallyNilpotent D.Deck
  torsionFree : IsMulTorsionFree D.Deck
  injective : Injective D.φ
  finiteIndex : D.φ.range.FiniteIndex
  invariantCore : ∃ N : Subgroup D.Deck, N.Normal ∧ N.FiniteIndex ∧ Group.FG N ∧
    Group.IsNilpotent N ∧ ∀ ψ : D.Deck →* D.Deck, N ≤ N.comap ψ
  noPeriodicClass : ∀ g : D.Deck, g ≠ 1 → ∀ m n : ℕ, m ≠ n →
    ¬ IsConj (D.φ^[m] g) (D.φ^[n] g)

theorem deckFacts : D.DeckFacts :=
  ⟨D.finiteGeneration, D.virtuallyNilpotent, D.torsionFree, D.φ_injective,
   D.finiteIndex, D.invariantCore, fun _ hg _ _ hmn => D.not_isConj_iterates hg hmn⟩

end LiftGeometry

namespace Expanding

variable {d : ℕ} [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (Coord d) X] [IsManifold (RI d) ∞ X]

theorem coverGeometry (hf : Expanding d f) : Nonempty (CoverGeometry f) := by
  obtain ⟨Y,t,hsc,hlpc,ht3,p,hp,hs⟩ := existsUniversalCover (Coord d) X
  exact hf.onUniversalCover hp hs

theorem liftGeometry (hf : Expanding d f) : Nonempty (LiftGeometry f) := by
  obtain ⟨C⟩ := hf.coverGeometry
  exact ⟨C.toLiftGeometry⟩

/-- Every base point gives a torsion-free virtually nilpotent fundamental group. -/
theorem fundamentalGroup (hf : Expanding d f) (x : X) :
    Group.IsVirtuallyNilpotent (FundamentalGroup X x) ∧
    IsMulTorsionFree (FundamentalGroup X x) := by
  obtain ⟨D⟩ := hf.liftGeometry
  exact ⟨D.virtuallyNilpotent_pi1 x, D.torsionFree_pi1 x⟩

end Expanding
end HolomorphicExpanding
