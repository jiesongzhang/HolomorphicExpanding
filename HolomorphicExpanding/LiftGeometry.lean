import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Metric covering data

This is input on the original space. There is no nilpotence or growth
hypothesis and no map into a Lie group in this definition.
-/

noncomputable section
open scoped NNReal Topology
open Function Set Metric
namespace HolomorphicExpanding
set_option autoImplicit false

/-- An expanding lift and its deck action. The fibers are the orbits.
Simple connectedness of the covering space is recorded for the subsequent
algebraic realization problem. -/
structure LiftGeometry {X : Type} [TopologicalSpace X] (f : X → X) where
  Y : Type
  [metric : MetricSpace Y]
  [connected : ConnectedSpace Y]
  [sc : SimplyConnectedSpace Y]
  [proper : ProperSpace Y]
  Deck : Type
  [gDeck : Group Deck]
  [act : MulAction Deck Y]
  [pd : ProperlyDiscontinuousSMul Deck Y]
  iso : ∀ γ : Deck, Isometry (fun x : Y => γ • x)
  K : Set Y
  compact : IsCompact K
  cover : ∀ x : Y, ∃ γ : Deck, ∃ y ∈ K, γ • y = x
  p : Y → X
  covering : IsCoveringMap p
  onto : Surjective p
  fibres : ∀ x y, p x = p y ↔ ∃ γ : Deck, γ • x = y
  free : ∀ γ : Deck, ∀ x : Y, γ • x = x → γ = 1
  F : Y ≃ₜ Y
  lift : ∀ x, p (F x) = f (p x)
  c : ℝ≥0
  contracting : ContractingWith c F.symm

attribute [instance] LiftGeometry.sc LiftGeometry.metric LiftGeometry.connected LiftGeometry.proper
  LiftGeometry.gDeck LiftGeometry.act LiftGeometry.pd


namespace LiftGeometry

variable {X : Type} [TopologicalSpace X] {f : X → X} (L : LiftGeometry f)

/-- A deck transformation is determined by its value at one point. -/
theorem deck_unique {g h : L.Deck} {x : L.Y} (he : g • x = h • x) : g = h := by
  apply inv_mul_eq_one.mp
  apply L.free _ x
  rw [mul_smul, ← he, inv_smul_smul]

/-- Conjugation by a lift preserves the deck group. -/
theorem deck_lift (g : L.Deck) :
    ∃ h : L.Deck, ∀ y : L.Y, L.F (g • y) = h • L.F y := by
  have hdeck (a : L.Deck) (y : L.Y) : L.p (a • y) = L.p y :=
    ((L.fibres y (a • y)).mpr ⟨a, rfl⟩).symm
  obtain ⟨x⟩ := (inferInstance : Nonempty L.Y)
  obtain ⟨h, hh⟩ := (L.fibres (L.F x) (L.F (g • x))).mp (by rw [L.lift, L.lift, hdeck])
  have hEq : (fun y : L.Y => L.F (g • y)) = (fun y => h • L.F y) := by
    apply L.covering.eq_of_comp_eq (L.F.continuous.comp (L.iso g).continuous)
      ((L.iso h).continuous.comp L.F.continuous) _ x hh.symm
    funext y
    change L.p (L.F (g • y)) = L.p (h • L.F y)
    rw [hdeck, L.lift, L.lift, hdeck]
  exact ⟨h, fun y => congrFun hEq y⟩

/-- The endomorphism of the deck group is determined by the lift. -/
def φ : L.Deck →* L.Deck where
  toFun g := (L.deck_lift g).choose
  map_one' := by
    obtain ⟨x⟩ := (inferInstance : Nonempty L.Y)
    apply L.deck_unique (x := L.F x)
    rw [← (L.deck_lift 1).choose_spec, one_smul, one_smul]
  map_mul' g h := by
    obtain ⟨x⟩ := (inferInstance : Nonempty L.Y)
    apply L.deck_unique (x := L.F x)
    rw [← (L.deck_lift (g * h)).choose_spec, mul_smul, mul_smul,
      (L.deck_lift g).choose_spec, (L.deck_lift h).choose_spec]

theorem twist (g : L.Deck) (x : L.Y) : L.F (g • x) = L.φ g • L.F x :=
  (L.deck_lift g).choose_spec x

theorem φ_injective : Function.Injective L.φ := by
  intro g h he
  obtain ⟨x⟩ := (inferInstance : Nonempty L.Y)
  apply L.deck_unique (x := x)
  apply L.F.injective
  rw [L.twist, L.twist, he]

end LiftGeometry

end HolomorphicExpanding
end
