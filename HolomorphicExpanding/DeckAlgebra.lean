import HolomorphicExpanding.DeckDisplacement
import HolomorphicExpanding.DeckPiOne
import HolomorphicExpanding.InvariantCore

/-!
# Algebra of an expanding covering

The deck endomorphism is injective with finite-index image. The group
is finitely generated and virtually nilpotent, and it has a fully invariant
nilpotent subgroup of finite index.
-/

namespace HolomorphicExpanding.LiftGeometry
open Function
set_option autoImplicit false
variable {X : Type} [TopologicalSpace X] {f : X → X} (D : LiftGeometry f)

theorem finiteGeneration : Group.FG D.Deck := deckFG D.iso D.K D.compact D.cover

theorem finiteIndex : D.φ.range.FiniteIndex := by
  obtain ⟨S,hS,hs⟩ := deckReps D.K D.compact D.cover D.φ D.F D.F.continuous D.F.surjective D.twist
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  have : Finite S := hS
  apply Finite.of_surjective (fun s : S => (↑(s.val⁻¹) : D.Deck ⧸ D.φ.range))
  intro z
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨h,s,hmem,he⟩ := hs g⁻¹
  refine ⟨⟨s,hmem⟩, QuotientGroup.eq.mpr ⟨h⁻¹,?_⟩⟩
  change D.φ h⁻¹ = (s⁻¹)⁻¹ * g
  have he' : g = s⁻¹ * (D.φ h)⁻¹ := by rw [← mul_inv_rev, ← he, inv_inv]
  rw [he',map_inv,inv_mul_cancel_left]

theorem invariantCore :
    ∃ N : Subgroup D.Deck, N.Normal ∧ N.FiniteIndex ∧ Group.FG N ∧
      Group.IsNilpotent N ∧ ∀ ψ : D.Deck →* D.Deck, N ≤ N.comap ψ := by
  have := D.finiteGeneration
  obtain ⟨N,h1,h2,h3,h4⟩ := existsInvariantCore D.virtuallyNilpotent
  exact ⟨N,h1,h2,inferInstance,h3,h4⟩

end HolomorphicExpanding.LiftGeometry
