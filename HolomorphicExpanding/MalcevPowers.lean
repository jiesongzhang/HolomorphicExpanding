import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.RingTheory.Nilpotent.Defs

/-!
# Escape of powers in Malcev models

Two ways to supply the compact-set condition in `AffineData.powers`.
The first uses exponential coordinates of the first kind. The second uses
a faithful unipotent representation and needs no exponential map.
-/

namespace HolomorphicExpanding
set_option autoImplicit false

variable {G : Type*} [Monoid G] [TopologicalSpace G]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An observable that grows linearly on a relatively compact orbit has zero slope. -/
private theorem slope_eq_zero (K : Set G) (hK : IsCompact K)
    (x : G) (hx : ∀ n : ℕ, x ^ n ∈ K)
    (F : G → E) (hF : Continuous F) (v : E)
    (hv : ∀ n : ℕ, F (x ^ n) = (n : ℝ) • v) : v = 0 := by
  by_contra h
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ‖v‖)
  have hb := hB _ (hx n)
  rw [hv, norm_smul, Real.norm_natCast] at hb
  exact (not_lt_of_ge hb) ((div_lt_iff₀ (norm_pos_iff.mpr h)).mp hn)

/-- A continuous logarithm detecting the identity and linearizing powers
suffices. No additivity on products of distinct elements is required. -/
theorem powers_of_log (L : G → E) (hL : Continuous L)
    (hone : ∀ x : G, L x = 0 → x = 1)
    (hpow : ∀ (x : G) (n : ℕ), L (x ^ n) = (n : ℝ) • L x)
    (K : Set G) (hK : IsCompact K) (x : G) (hx : ∀ n : ℕ, x ^ n ∈ K) :
    x = 1 :=
  hone x (slope_eq_zero K hK x hx L hL (L x) (hpow x))

/-- For a unipotent element, right multiplication by a suitable power of
its nilpotent part isolates the linear term in every power. -/
private theorem unipotent_linear_term {R : Type*} [Ring R] (a : R)
    (k : ℕ) (hz : (a - 1) ^ (k + 2) = 0) (n : ℕ) :
    (a ^ n - 1) * (a - 1) ^ k = n • (a - 1) ^ (k + 1) := by
  have hfix : a * (a - 1) ^ (k + 1) = (a - 1) ^ (k + 1) := by
    rw [pow_succ' _ (k + 1), sub_mul, one_mul] at hz
    exact sub_eq_zero.mp hz
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : a ^ (n + 1) - 1 = a * (a ^ n - 1) + (a - 1) := by
      rw [pow_succ', mul_sub, mul_one, sub_add_sub_cancel]
    rw [hstep, add_mul, mul_assoc, ih, mul_smul_comm, hfix, succ_nsmul,
      ← pow_succ' (a - 1) k]

/-- A continuous faithful representation by unipotent elements of a real
normed ring, for example real unitriangular matrices, suffices. -/
theorem powers_of_unipotent {R : Type*} [NormedRing R] [NormedSpace ℝ R]
    (ρ : G →* R) (hρ : Continuous ρ) (hinj : Function.Injective ρ)
    (hun : ∀ x : G, IsNilpotent (ρ x - 1))
    (K : Set G) (hK : IsCompact K) (x : G) (hx : ∀ n : ℕ, x ^ n ∈ K) :
    x = 1 := by
  by_contra h
  have hne : ρ x - 1 ≠ 0 := fun he => h (hinj ((sub_eq_zero.mp he).trans ρ.map_one.symm))
  let : Nontrivial R := ⟨_, _, hne⟩
  have hpos := pos_nilpotencyClass_iff.mpr (hun x)
  have hnot : nilpotencyClass (ρ x - 1) ≠ 1 := mt nilpotencyClass_eq_one.mp hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, nilpotencyClass (ρ x - 1) = k + 2 :=
    ⟨nilpotencyClass (ρ x - 1) - 2, by omega⟩
  obtain ⟨hz, hnz⟩ := nilpotencyClass_eq_succ_iff.mp hk
  apply hnz
  refine slope_eq_zero K hK x hx (fun y => (ρ y - 1) * (ρ x - 1) ^ k)
    ((hρ.sub continuous_const).mul continuous_const) _ ?_
  intro n
  rw [map_pow, Nat.cast_smul_eq_nsmul]
  exact unipotent_linear_term (ρ x) k hz n

end HolomorphicExpanding
