import HolomorphicExpanding.PolyBasic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Identities and boundedness on the integer grid

Successively extending an identity in each coordinate uses only univariate
polynomials. A nonconstant univariate polynomial is unbounded on the naturals.
-/

noncomputable section
namespace HolomorphicExpanding.Pol
open Polynomial Filter
set_option autoImplicit false

variable {I : Type} {f g : (I → ℝ) → ℝ}

/-- Restriction along a polynomial curve gives a univariate polynomial. -/
theorem on_curve (hf : Pol f) {u : ℝ → I → ℝ}
    (hu : ∀ i, ∃ p : ℝ[X], ∀ t, u t i = p.eval t) :
    ∃ p : ℝ[X], ∀ t, f (u t) = p.eval t := by
  induction hf with
  | coord i => exact hu i
  | const c => exact ⟨C c, fun _ => (eval_C).symm⟩
  | add _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p + q, fun t => by simp only [eval_add, hp, hq]⟩
  | mul _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p * q, fun t => by simp only [eval_mul, hp, hq]⟩

/-- Agreement on integral points suffices for a polynomial identity. -/
theorem extInt [Finite I] (hf : Pol f) (hg : Pol g)
    (h : ∀ x : I → ℤ, f (icast x) = g (icast x)) : f = g := by
  classical
  let _ := Fintype.ofFinite I
  have step (s : Finset I) (x : I → ℝ)
      (hx : ∀ i ∉ s, ∃ z : ℤ, x i = (z : ℝ)) : f x = g x := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      choose z hz using fun i => hx i (Finset.notMem_empty i)
      have he : x = icast z := funext hz
      rw [he, h]
    | @insert i s _ ih =>
      let u (t : ℝ) := Function.update x i t
      have hu (j : I) : ∃ p : ℝ[X], ∀ t, u t j = p.eval t := by
        by_cases he : j = i
        · subst j
          exact ⟨X, fun t => by simp [u]⟩
        · exact ⟨C (x j), fun t => by simp [u,he]⟩
      obtain ⟨p,hp⟩ := hf.on_curve hu
      obtain ⟨q,hq⟩ := hg.on_curve hu
      have he : p = q := by
        apply eq_of_infinite_eval_eq
        refine (Set.infinite_range_of_injective (Int.cast_injective (α := ℝ))).mono ?_
        rintro _ ⟨z,rfl⟩
        change p.eval (z : ℝ) = q.eval (z : ℝ)
        rw [← hp, ← hq]
        apply ih
        intro j hj
        by_cases hij : j = i
        · subst j
          exact ⟨z, by simp [u]⟩
        · simpa only [u, Function.update_of_ne hij] using hx j (by simp [hij,hj])
      have hh : f (u (x i)) = g (u (x i)) := by rw [hp, hq, he]
      simpa [u] using hh
  exact funext fun x => step Finset.univ x (by simp)

theorem constant_of_bounded_int {f : (Unit → ℝ) → ℝ} (hf : Pol f)
    (h : ∃ B : ℝ, ∀ n : ℕ, |f (fun _ => (n : ℝ))| ≤ B) :
    f (fun _ => 1) = f (fun _ => 0) := by
  obtain ⟨p,hp⟩ := hf.on_curve (u := fun t _ => t) (fun _ => ⟨X, fun _ => eval_X.symm⟩)
  obtain ⟨B,hB⟩ := h
  have hd : p.degree ≤ 0 := by
    by_contra! hpos
    have ht : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := by
      simpa only [Real.norm_natCast] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    obtain ⟨n, hn⟩ := ((p.tendsto_norm_atTop hpos ht).eventually_gt_atTop B).exists
    exact (not_lt_of_ge (hB n)) (by simpa only [Real.norm_eq_abs, hp] using hn)
  rw [hp 1, hp 0, eq_C_of_degree_le_zero hd, eval_C, eval_C]

end HolomorphicExpanding.Pol
end
