import HolomorphicExpanding.PolyBasic
import Mathlib.GroupTheory.Nilpotent

noncomputable section
namespace HolomorphicExpanding
open Function
set_option autoImplicit false

def stepArg {J : Type} {R : Type} (t : R) (x : J → R) : Option J → R
  | none => t
  | some i => x i

def IPol {J : Type} (a : (J → ℤ) → ℤ) : Prop :=
  ∃ f : (J → ℝ) → ℝ, Pol f ∧ ∀ x : J → ℤ, f (icast x) = a x

def Family {J I M : Type} (e : M ≃ (I → ℤ)) (f : (J → ℤ) → M) : Prop :=
  ∀ i : I, IPol (fun x => e (f x) i)

structure Hall {M I : Type} [Group M] (e : M ≃ (I → ℤ)) : Prop where
  one : e 1 = 0
  mul : ∀ {J : Type} {u v : (J → ℤ) → M}, Family e u → Family e v → Family e (fun x => u x * v x)
  inv : ∀ {J : Type} {u : (J → ℤ) → M}, Family e u → Family e (fun x => (u x)⁻¹)
  accum : ∀ {J : Type} (z y : (Option J → ℤ) → M), Family e y →
    (∀ x : J → ℤ, z (stepArg 0 x) = 1) →
    (∀ (t : ℤ) x, z (stepArg (t+1) x) = z (stepArg t x) * y (stepArg t x)) →
    Family e z
  words : ∀ {J : Type} (P : ((J → ℤ) → M) → Prop), P (fun _ => 1) →
    (∀ (g : M) (a : (J → ℤ) → ℤ), IPol a → P (fun x => g ^ a x)) →
    (∀ u v, P u → P v → P (fun x => u x * v x)) →
    ∀ u, Family e u → P u
  triangular : ∃ r : I → ℕ, Injective r ∧ ∀ (i : I) (t : ℤ), ∃ a : M, ∀ b : M,
    e (a*b) i = t + e b i ∧ ∀ j, r j < r i → e (a*b) j = e b j
end HolomorphicExpanding
