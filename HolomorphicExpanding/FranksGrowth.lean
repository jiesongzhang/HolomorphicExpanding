import HolomorphicExpanding.GrowthDefs
import Mathlib.Data.Set.Finite.Lattice

/-!
# Franks' polynomial growth estimate

A proper displacement function for a deck action controls the word metric from
above on each finite generating alphabet. Expansion of a finite-index image
then bounds the cardinalities of displacement balls by a polynomial.
-/

namespace HolomorphicExpanding
open Set GromovPolynomialGrowth

set_option autoImplicit false

/-- If the endomorphism expands displacements by at least a factor of four,
each element of the displacement ball of integer radius n ≥ 2 can be encoded
by a coset representative and an element of the ball of radius ⌊n/2⌋. The
scale of the balls is chosen to bound the displacement of every generator
and coset representative. No lower comparison with the word metric is needed. -/
theorem franksGrowth {G : Type} [Group G] [Group.FG G] (l : G → ℝ)
    (hfin : ∀ R : ℝ, {g | l g ≤ R}.Finite)
    (hsub : ∀ g h, l (g*h) ≤ l g + l h)
    (hi : ∀ g, l g⁻¹ = l g) (h1 : l 1 = 0)
    (φ : G →* G) (hφ : ∀ g, 4*l g ≤ l (φ g))
    (D : Set G) (hD : D.Finite) (hd : ∀ g, ∃ h : G, ∃ s ∈ D, g = φ h * s) :
    HasPolynomialGrowth G := by
  obtain ⟨S,hgen,hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨M,hM⟩ := ((hS.union hD).image l).bddAbove
  let R := max M 0
  have hR : 0 ≤ R := le_max_right _ _
  have hle (s : G) (hs : s ∈ S ∪ D) : l s ≤ R :=
    (hM (mem_image_of_mem l hs)).trans (le_max_left _ _)
  let B (n : ℕ) := {g | l g ≤ (n : ℝ) * R}
  have hB (n : ℕ) : (B n).Finite := hfin _
  have hword (w : List G) (hw : ∀ s ∈ w, s ∈ S ∨ s⁻¹ ∈ S) :
      l w.prod ≤ (w.length : ℝ) * R := by
    induction w with
    | nil => simp [h1]
    | cons s w ih =>
      have hs : l s ≤ R := by
        rcases hw s (List.mem_cons_self ..) with hs|hs
        · exact hle s (Or.inl hs)
        · rw [← hi s]
          exact hle _ (Or.inl hs)
      have hw' := ih fun t ht => hw t (List.mem_cons_of_mem _ ht)
      rw [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact (hsub s w.prod).trans (add_le_add hs hw')
  have hinc (n : ℕ) : CayleyBall S n ⊆ B n := by
    rintro _ ⟨w,hw,hmem,rfl⟩
    exact (hword w hmem).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hw) hR)
  have hstep (n : ℕ) (hn : 2 ≤ n) : (B n).ncard ≤ (B (n/2)).ncard * D.ncard := by
    let F : G × G → G := fun p => φ p.1 * p.2
    have hs : B n ⊆ F '' (B (n/2) ×ˢ D) := by
      intro g hg
      obtain ⟨h,s,hs,he⟩ := hd g
      refine ⟨(h,s), ⟨?_,hs⟩, he.symm⟩
      change l h ≤ ((n/2 : ℕ) : ℝ) * R
      change l g ≤ (n : ℝ) * R at hg
      have hf : φ h = g * s⁻¹ := by rw [he, mul_inv_cancel_right]
      have h₁ := hφ h
      rw [hf] at h₁
      have h₂ := hsub g s⁻¹
      rw [hi] at h₂
      have h₃ : (n : ℝ) + 1 ≤ 4 * ((n/2 : ℕ) : ℝ) := by
        exact_mod_cast (show n+1 ≤ 4*(n/2) by omega)
      nlinarith only [h₁,h₂,hg,hle s (Or.inr hs),mul_le_mul_of_nonneg_right h₃ hR]
    have hfin' := (hB (n/2)).prod hD
    exact (ncard_le_ncard hs (hfin'.image F)).trans
      ((ncard_image_le hfin').trans_eq ncard_prod)
  let C := (B 1).ncard
  let d := D.ncard
  have hC : 0 < C := (ncard_pos (hB 1)).mpr ⟨1, by simpa [B,h1] using hR⟩
  have hcount (n : ℕ) (hn : 0 < n) : (B n).ncard ≤ C * n^d := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hone : n = 1
      · subst n
        simp [C]
      have hn' : 2 ≤ n := by omega
      calc
        _ ≤ (B (n/2)).ncard * d := hstep n hn'
        _ ≤ C * (n/2)^d * 2^d :=
          Nat.mul_le_mul (ih (n/2) (by omega) (by omega)) (show d < 2^d from Nat.lt_two_pow_self).le
        _ = C * ((n/2)*2)^d := by rw [mul_pow, mul_assoc]
        _ ≤ C * n^d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) _)
  refine ⟨S,hS,hgen,C,d,by exact_mod_cast hC,?_⟩
  intro n hn
  unfold GrowthFunction
  exact_mod_cast (ncard_le_ncard (hinc n) (hB n)).trans (hcount n hn)

end HolomorphicExpanding
