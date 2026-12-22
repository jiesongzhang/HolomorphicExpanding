import HolomorphicExpanding.AffineData

/-!
# Moving the fixed point of an affine lift to the identity

A change of coordinates by left translation preserves all linear parts of
the deck action. If the affine lift fixes the translating element, its
translation part in the new coordinates is trivial.
-/

noncomputable section
namespace HolomorphicExpanding.AffineData

open Set Function
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X}
    {D : LiftGeometry f} (R : AffineData d D)

@[instance_reducible] private def shiftedAction (b : R.G) : MulAction D.Deck R.G where
  smul γ x := b⁻¹ * γ • (b * x)
  one_smul x := by
    change b⁻¹ * (1 : D.Deck) • (b * x) = x
    rw [one_smul, inv_mul_cancel_left]
  mul_smul γ δ x := by
    change b⁻¹ * (γ * δ) • (b * x) = b⁻¹ * γ • (b * (b⁻¹ * δ • (b * x)))
    rw [mul_smul, mul_inv_cancel_left]

/-- Translation by a fixed point conjugates the linear automorphism to the affine lift. -/
theorem translate_fixed (b : R.G) (hb : R.T b = b) (x : R.G) :
    R.t * R.A (b * x) = b * R.A x := by
  change R.t * R.A b = b at hb
  rw [map_mul, ← mul_assoc, hb]

/-- Use the fixed point as origin. The underlying Lie group and the linear
automorphism are unchanged. -/
def recenter (b : R.G) (hb : R.T b = b) : AffineData d D := by
  have := R.topologicalGroup
  have hleft (a : R.G) : Continuous (fun x : R.G => a * x) :=
    continuous_const.mul continuous_id
  refine {
    G := R.G
    realLie := R.realLie
    act := R.shiftedAction b
    pd := ?_
    cont := ?_
    K := (fun x : R.G => b⁻¹ * x) '' R.K
    compact := R.compact.image (hleft b⁻¹)
    cover := ?_
    linear := R.linear
    finite := R.finite
    affine := ?_
    A := R.A
    continuousA := R.continuousA
    continuousInv := R.continuousInv
    powers := R.powers
    t := 1
    twist := ?_ }
  · refine @ProperlyDiscontinuousSMul.mk _ _ _ (R.shiftedAction b).toSMul ?_
    intro K L hK hL
    refine (finite_disjoint_inter_image (Γ := D.Deck) (hK.image (hleft b))
      (hL.image (hleft b))).subset ?_
    rintro γ ⟨_, ⟨x, hx, rfl⟩, hy⟩
    refine ⟨γ • (b * x), ⟨b * x, mem_image_of_mem _ hx, rfl⟩,
      b⁻¹ * γ • (b * x), hy, mul_inv_cancel_left ..⟩
  · intro γ
    exact (hleft b⁻¹).comp ((R.cont γ).comp (hleft b))
  · intro z
    obtain ⟨γ, x, hx, he⟩ := R.cover (b * z)
    refine ⟨γ, b⁻¹ * x, mem_image_of_mem _ hx, ?_⟩
    change b⁻¹ * γ • (b * (b⁻¹ * x)) = z
    rw [mul_inv_cancel_left, he, inv_mul_cancel_left]
  · intro γ z
    change b⁻¹ * γ • (b * z) = b⁻¹ * γ • (b * 1) * R.linear γ z
    rw [mul_one, R.affine γ (b * z), R.affine γ b, map_mul, mul_assoc, mul_assoc]
  · intro γ z
    change 1 * R.A (b⁻¹ * γ • (b * z)) = b⁻¹ * D.φ γ • (b * (1 * R.A z))
    apply mul_left_cancel (a := b)
    rw [one_mul, one_mul, mul_inv_cancel_left, ← R.translate_fixed b hb,
      mul_inv_cancel_left, R.twist, R.translate_fixed b hb]

theorem recenter_t (b : R.G) (hb : R.T b = b) : (R.recenter b hb).t = 1 := rfl

theorem recenter_smul (b : R.G) (hb : R.T b = b) (γ : D.Deck)
    (x : R.G) :
    @SMul.smul D.Deck (R.recenter b hb).G (R.recenter b hb).act.toSMul γ x =
      b⁻¹ * γ • (b * x) := rfl

end HolomorphicExpanding.AffineData
end
