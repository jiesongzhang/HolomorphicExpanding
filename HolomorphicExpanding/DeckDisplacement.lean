import HolomorphicExpanding.LiftGeometry

/-!
# Conjugacy classes under an expanding lift

A change of sheet followed by an iterate of the inverse lift gives a
contraction. If a deck element is conjugate to its forward iterate, an
appropriate contraction commutes with it. Its unique fixed point then
forces the deck element to be trivial. This argument uses no growth bound.
-/

namespace HolomorphicExpanding.LiftGeometry

open Function Set
open scoped NNReal
set_option autoImplicit false

variable {X : Type} [TopologicalSpace X] {f : X → X} (D : LiftGeometry f)

/-- The inverse lift intertwines iterated deck transformations on its image. -/
theorem inverse_iterate_twist (g : D.Deck) (n : ℕ) (x : D.Y) :
    D.F.symm^[n] ((D.φ^[n] g) • x) = g • D.F.symm^[n] x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have h (a : D.Deck) : D.F.symm (D.φ a • x) = a • D.F.symm x := by
      apply D.F.injective
      rw [D.F.apply_symm_apply, D.twist, D.F.apply_symm_apply]
    rw [iterate_succ_apply' D.φ, iterate_succ_apply D.F.symm, h, ih, iterate_succ_apply D.F.symm]

/-- A deck element with periodic conjugacy class is the identity. -/
theorem eq_one_of_isConj_iterate {g : D.Deck} {k : ℕ} (hk : 0 < k)
    (h : IsConj g (D.φ^[k] g)) : g = 1 := by
  obtain ⟨δ, hδ⟩ := isConj_iff.mp h
  let T : D.Y → D.Y := fun x => D.F.symm^[k] (δ • x)
  have hT : ContractingWith (D.c ^ k) T := by
    refine ⟨pow_lt_one₀ (show 0 ≤ D.c from bot_le) D.contracting.1 hk.ne', ?_⟩
    simpa only [mul_one, T, Function.comp_def] using
      (D.contracting.toLipschitzWith.iterate k).comp (D.iso δ).lipschitzWith
  have comm (x : D.Y) : T (g • x) = g • T x := by
    change D.F.symm^[k] (δ • g • x) = g • D.F.symm^[k] (δ • x)
    rw [← D.inverse_iterate_twist, ← hδ, mul_smul, inv_smul_smul, mul_smul]
  let x := hT.fixedPoint T
  have hx : T x = x := hT.fixedPoint_isFixedPt
  apply D.free g x
  apply hT.fixedPoint_unique
  exact (comm x).trans (congrArg (fun z => g • z) hx)

/-- Distinct iterates of a nontrivial element are pairwise nonconjugate. -/
theorem not_isConj_iterates {g : D.Deck} (hg : g ≠ 1) {m n : ℕ} (hmn : m ≠ n) :
    ¬ IsConj (D.φ^[m] g) (D.φ^[n] g) := by
  have aux {i j : ℕ} (hij : i < j) : ¬ IsConj (D.φ^[i] g) (D.φ^[j] g) := by
    intro hc
    have hj : j = j - i + i := (Nat.sub_add_cancel hij.le).symm
    rw [hj, iterate_add_apply] at hc
    have h1 := D.eq_one_of_isConj_iterate (Nat.sub_pos_of_lt hij) hc
    apply hg
    exact (D.φ_injective.iterate i) (h1.trans (iterate_fixed (map_one D.φ) i).symm)
  rcases lt_or_gt_of_ne hmn with h | h
  · exact aux h
  · exact fun hc => aux h hc.symm

theorem infinite_conjClasses_iterate {g : D.Deck} (hg : g ≠ 1) :
    (range fun n : ℕ => ConjClasses.mk (D.φ^[n] g)).Infinite := by
  apply infinite_range_of_injective
  intro m n he
  by_contra hne
  exact D.not_isConj_iterates hg hne (ConjClasses.mk_eq_mk_iff_isConj.mp he)

/-- Finitely many conjugacy classes of roots of unity of each order suffice.
The finiteness assumption does not require a uniform bound over the orders. -/
theorem torsionFree_of_finite
    (h : ∀ m : ℕ, 0 < m → (ConjClasses.mk '' {x : D.Deck | x^m = 1}).Finite) :
    IsMulTorsionFree D.Deck := by
  have trivial {g : D.Deck} {m : ℕ} (hm : 0 < m) (he : g^m = 1) : g = 1 := by
    by_contra hg
    apply D.infinite_conjClasses_iterate hg
    apply (h m hm).subset
    rintro _ ⟨n, rfl⟩
    refine ⟨D.φ^[n] g, ?_, rfl⟩
    change (D.φ^[n] g)^m = 1
    induction n with
    | zero => exact he
    | succ n ih => rw [iterate_succ_apply', ← map_pow, ih, map_one]
  constructor
  intro n hn a b hab he
  apply mul_inv_eq_one.mp
  apply trivial (Nat.pos_of_ne_zero hn)
  rw [hab.inv_right.mul_pow, inv_pow, he, mul_inv_cancel]

end HolomorphicExpanding.LiftGeometry
