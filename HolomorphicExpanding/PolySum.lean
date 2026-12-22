import HolomorphicExpanding.HallBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomial discrete antiderivatives

Falling factorials have polynomial antiderivatives in the distinguished
coordinate. Multiplying a falling factorial by that coordinate yields a
linear combination of two consecutive falling factorials. This allows
induction on polynomial expressions with arbitrary parameters.
-/

noncomputable section
namespace HolomorphicExpanding
namespace Pol
set_option autoImplicit false

variable {I : Type}

private def fall : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, t => (t - n) * fall n t

private theorem fall_pol (n : ℕ) :
    Pol (fun u : Option I → ℝ => fall n (u none)) := by
  induction n with
  | zero => exact .const 1
  | succ n ih => exact ((Pol.coord none).sub (.const n)).mul ih

private theorem fall_diff (n : ℕ) (t : ℝ) :
    fall (n+1) (t+1) = fall (n+1) t + (n+1 : ℝ) * fall n t := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall, show fall (n+1+1) t = (t - ((n+1 : ℕ) : ℝ)) * fall (n+1) t from rfl, ih, fall, Nat.cast_succ]
    ring

private def HasSum (f : (Option I → ℝ) → ℝ) : Prop :=
  ∃ F, Pol F ∧ ∀ x : I → ℝ, F (stepArg 0 x) = 0 ∧ ∀ t : ℝ,
    F (stepArg (t+1) x) = F (stepArg t x) + f (stepArg t x)

private theorem HasSum.add {f g : (Option I → ℝ) → ℝ} (hf : HasSum f) (hg : HasSum g) :
    HasSum (fun u => f u + g u) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  exact ⟨_, hF.add hG, fun x => ⟨by simp [(hf x).1,(hg x).1],
    fun t => by rw [(hf x).2, (hg x).2]; ring⟩⟩

private theorem HasSum.scale {f g : (Option I → ℝ) → ℝ} (hf : HasSum f) (hg : Pol g)
    (h : ∀ t x, g (stepArg (t+1) x) = g (stepArg t x)) :
    HasSum (fun u => g u * f u) := by
  obtain ⟨F,hF,hf⟩ := hf
  exact ⟨_, hg.mul hF, fun x => ⟨by simp [(hf x).1],
    fun t => by rw [h, (hf x).2, mul_add]⟩⟩

private def SummableWithFall (g : (Option I → ℝ) → ℝ) :=
  ∀ n, HasSum (fun u => g u * fall n (u none))

private theorem mul_summable {f : (Option I → ℝ) → ℝ} (hf : Pol f) :
    ∀ g, SummableWithFall g → SummableWithFall (fun u => f u * g u) := by
  induction hf with
  | coord i =>
    intro g hg n
    cases i with
    | some i =>
      simp only [mul_assoc]
      exact (hg n).scale (.coord (some i)) (fun _ _ => rfl)
    | none =>
      convert (hg (n+1)).add ((hg n).scale (.const n) (fun _ _ => rfl)) using 1
      funext u
      rw [fall]
      ring
  | const c =>
    intro g hg n
    simp only [mul_assoc]
    exact (hg n).scale (.const c) (fun _ _ => rfl)
  | add _ _ ih ik =>
    intro g hg n
    simp only [add_mul]
    exact (ih g hg n).add (ik g hg n)
  | mul _ _ ih ik =>
    intro g hg
    simp only [mul_assoc]
    exact ih _ (ik g hg)

/-- Discrete antiderivative with zero initial value. -/
theorem primitive {f : (Option I → ℝ) → ℝ} (hf : Pol f) :
    ∃ F, Pol F ∧ ∀ x : I → ℝ, F (stepArg 0 x) = 0 ∧ ∀ t : ℝ,
      F (stepArg (t+1) x) = F (stepArg t x) + f (stepArg t x) := by
  have h : SummableWithFall (fun _ : Option I → ℝ => 1) := by
    intro n
    have nz : (n : ℝ) + 1 ≠ 0 := by positivity
    refine ⟨_, (Pol.const ((n : ℝ)+1)⁻¹).mul (fall_pol (n+1)), fun x => ⟨?_, fun t => ?_⟩⟩
    · have hz : fall (n+1) 0 = 0 := by
        clear nz
        induction n with
        | zero => simp [fall]
        | succ n ih => rw [fall, ih, mul_zero]
      simp [stepArg, hz]
    · simp only [stepArg, fall_diff, one_mul]
      field_simp
  change HasSum f
  simpa only [fall,mul_one] using mul_summable hf _ h 0
end Pol

/-- Integer families satisfying a polynomial additive recurrence are polynomial. -/
theorem IPol.accum {J : Type} (z y : (Option J → ℤ) → ℤ) (hy : IPol y)
    (h0 : ∀ x : J → ℤ, z (stepArg 0 x) = 0)
    (hs : ∀ (t : ℤ) x, z (stepArg (t+1) x) = z (stepArg t x) + y (stepArg t x)) :
    IPol z := by
  obtain ⟨f,hf,he⟩ := hy
  obtain ⟨F,hF,h⟩ := hf.primitive
  have hc (t : ℤ) (x : J → ℤ) : icast (stepArg t x) = stepArg (t : ℝ) (icast x) := by
    funext i
    cases i <;> rfl
  refine ⟨F,hF,fun u => ?_⟩
  let x (j : J) := u (some j)
  have hin (t : ℤ) : F (icast (stepArg t x)) = (z (stepArg t x) : ℝ) := by
    have hstep (s : ℤ) : F (icast (stepArg (s+1) x)) =
        F (icast (stepArg s x)) + (y (stepArg s x) : ℝ) := by
      rw [← he, hc, hc, Int.cast_add, Int.cast_one, (h (icast x)).2]
    induction t using Int.induction_on with
    | zero => rw [hc, Int.cast_zero, (h _).1, h0, Int.cast_zero]
    | succ t ih => rw [hstep, ih, hs, Int.cast_add]
    | pred t ih =>
      apply add_right_cancel (b := (y (stepArg (-(t : ℤ)-1) x) : ℝ))
      rw [← hstep, ← Int.cast_add, ← hs, sub_add_cancel, ih]
  have hx : stepArg (u none) x = u := by funext i; cases i <;> rfl
  simpa only [hx] using hin (u none)

end HolomorphicExpanding
end
