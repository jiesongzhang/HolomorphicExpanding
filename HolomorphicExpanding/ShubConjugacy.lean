import HolomorphicExpanding.ShubAction
import HolomorphicExpanding.ProperSemiconjugacy
import HolomorphicExpanding.InjectiveSemiconjugacy
import HolomorphicExpanding.Backwards
import HolomorphicExpanding.Normalize

/-!
# Conjugacy and normalization from an affine realization

Construct a semiconjugacy from the Lie group to the universal cover.
Properness, compactness of the differences in its fibers and expansion
on the target make the map a homeomorphism. The fixed point is obtained
from the lift. Changing origin gives the linear model and proves its
backward contraction on compact sets.
-/
noncomputable section
open Function
namespace HolomorphicExpanding.AffineData
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X}
  {D : LiftGeometry f} (R : AffineData d D)

/-- The equivariant conjugacy is constructed before passing to the quotient. -/
theorem conjugacy :
    ∃ H : R.G ≃ₜ D.Y, (∀ z, H (R.T z) = D.F (H z)) ∧
      (∀ (γ : D.Deck) z, H (γ • z) = γ • H z) := by
  have : LocallyCompactSpace R.G := by
    obtain ⟨a,_⟩ := R.realLie
    exact ChartedSpace.locallyCompactSpace (Coord d) R.G
  have hT : ∀ (γ : D.Deck) z, R.T (γ • z) = D.φ γ • R.T z := R.twist
  obtain ⟨H,hH,he,ha⟩ := shubSemiconjOfAction R.T R.T.continuous D.F D.contracting
    R.cont D.iso R.K R.compact R.cover D.φ hT D.twist
  have hp := R.properSemiconjugacy hH ha
  have hs := R.ontoSemiconjugacy hH he ha
  have hb : Bijective H := ⟨R.injectiveSemiconjugacy hH he ha hp hs, hs⟩
  exact ⟨(Equiv.ofBijective H hb).toHomeomorphOfContinuousClosed hH hp.isClosedMap,he,ha⟩

theorem fixedPoint : ∃ b, R.T b = b := by
  obtain ⟨H,he,_⟩ := R.conjugacy
  let p := D.contracting.fixedPoint D.F.symm
  have hp : D.F.symm p = p := D.contracting.fixedPoint_isFixedPt
  refine ⟨H.symm p, H.injective ?_⟩
  rw [he,H.apply_symm_apply]
  exact (D.F.symm_apply_eq.mp hp).symm

theorem normalizedConjugacy (b : R.G) (hb : R.T b = b) :
    ∃ H : (R.recenter b hb).G ≃ₜ D.Y,
      (∀ x, H ((R.recenter b hb).A x) = D.F (H x)) ∧
      (∀ (γ : D.Deck) x, H (γ • x) = γ • H x) := by
  have := R.topologicalGroup
  obtain ⟨H,he,ha⟩ := R.conjugacy
  refine ⟨(Homeomorph.mulLeft b).trans H,?_,?_⟩
  · intro x
    change R.G at x
    change H (b * R.A x) = D.F (H (b * x))
    rw [← R.translate_fixed b hb]
    exact he _
  · intro γ x
    change R.G at x
    change H (b * (b⁻¹ * γ • (b * (x : R.G)))) = γ • H (b * (x : R.G))
    rw [mul_inv_cancel_left,ha]

/-- Backward contraction on the Lie group is a conclusion. -/
theorem contracts : ContractsBackwards R.A := by
  obtain ⟨b,hb⟩ := R.fixedPoint
  obtain ⟨H,he,_⟩ := R.normalizedConjugacy b hb
  exact (R.recenter b hb).backwardsOfConjugacy H he

/-- The model includes the lattice, covering map and backward contraction. -/
def model : TopModel d f := by
  let b := R.fixedPoint.choose
  have hb : R.T b = b := R.fixedPoint.choose_spec
  let C := R.normalizedConjugacy b hb
  exact (R.recenter b hb).toModel C.choose C.choose_spec.1 C.choose_spec.2 R.contracts

end HolomorphicExpanding.AffineData
end
