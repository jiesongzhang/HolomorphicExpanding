import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Polynomial functions of real coordinates

The inductive description is closed under substitution and makes smoothness
available without choosing a representation by a multivariate polynomial.
-/

noncomputable section
namespace HolomorphicExpanding
open scoped ContDiff
set_option autoImplicit false

inductive Pol {I : Type} : ((I → ℝ) → ℝ) → Prop
  | coord (i : I) : Pol (fun x => x i)
  | const (c : ℝ) : Pol (fun _ => c)
  | add {f g} : Pol f → Pol g → Pol (fun x => f x + g x)
  | mul {f g} : Pol f → Pol g → Pol (fun x => f x * g x)

def icast {I : Type} (x : I → ℤ) : I → ℝ := fun i => x i

namespace Pol
variable {I J : Type} {f g : (I → ℝ) → ℝ}

theorem neg (hf : Pol f) : Pol (fun x => -f x) := by
  simpa only [neg_one_mul] using (Pol.const (-1)).mul hf

theorem sub (hf : Pol f) (hg : Pol g) : Pol (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem comp (hf : Pol f) {u : (J → ℝ) → I → ℝ}
    (hu : ∀ i, Pol (fun x => u x i)) : Pol (fun x => f (u x)) := by
  induction hf with
  | coord i => exact hu i
  | const c => exact .const c
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

theorem smooth [Fintype I] (hf : Pol f) : ContDiff ℝ ∞ f := by
  induction hf with
  | coord i => exact contDiff_apply ℝ (fun _ => ℝ) i
  | const c => exact contDiff_const
  | add _ _ ih ig => exact ih.add ig
  | mul _ _ ih ig => exact ih.mul ig

end Pol
end HolomorphicExpanding
end
