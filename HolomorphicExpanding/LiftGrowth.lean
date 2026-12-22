import HolomorphicExpanding.LiftGeometry
import HolomorphicExpanding.FranksGrowth
import HolomorphicExpanding.DeckFinite
import HolomorphicExpanding.GromovGrowth

/-!
# From an expanding lift to virtual nilpotence

The lift has a fixed point. Based there, deck displacement is a proper
subadditive length, expanded by a sufficiently high iterate of the induced
endomorphism. Compactness gives finite generation and finitely many cosets.
-/
noncomputable section
open Metric Set Function GromovPolynomialGrowth
open scoped NNReal
namespace HolomorphicExpanding.LiftGeometry
set_option autoImplicit false
variable {X : Type} [TopologicalSpace X] {f : X → X} (D : LiftGeometry f)

theorem fixedPoint : ∃ p, D.F p = p := by
  let p := D.contracting.fixedPoint D.F.symm
  have h : D.F.symm p = p := D.contracting.fixedPoint_isFixedPt
  exact ⟨p, D.F.symm_apply_eq.mp h |>.symm⟩

/-- The polynomial bound concerns the actual Cayley balls used by Gromov's theorem. -/
theorem polynomialGrowth : HasPolynomialGrowth D.Deck := by
  have : Group.FG D.Deck := deckFG D.iso D.K D.compact D.cover
  obtain ⟨p,hp⟩ := D.fixedPoint
  let l : D.Deck → ℝ := fun g => dist (g • p) p
  have hfin (R : ℝ) : {g | l g ≤ R}.Finite := by
    refine (finite_disjoint_inter_image (Γ := D.Deck) (isCompact_singleton (x := p))
      (isCompact_closedBall p R)).subset ?_
    intro g h
    exact ⟨g • p, ⟨p,mem_singleton _,rfl⟩,mem_closedBall.mpr h⟩
  have hsub (g h : D.Deck) : l (g * h) ≤ l g + l h := by
    simp only [l, mul_smul]
    rw [add_comm, ← (D.iso g).dist_eq (h • p) p]
    exact dist_triangle _ _ _
  have hi (g : D.Deck) : l g⁻¹ = l g := by
    simp only [l, ← (D.iso g).dist_eq (g⁻¹ • p) p, smul_inv_smul, dist_comm p]
  have h1 : l 1 = 0 := by simp [l]
  have hstep (g : D.Deck) : l g ≤ (D.c : ℝ) * l (D.φ g) := by
    have h := D.contracting.toLipschitzWith.dist_le_mul (D.F (g • p)) (D.F p)
    rwa [D.F.symm_apply_apply,D.F.symm_apply_apply,D.twist,hp] at h
  let ψ : ℕ → (D.Deck →* D.Deck) := Nat.rec (MonoidHom.id D.Deck)
    (fun _ a => D.φ.comp a)
  have bound (n : ℕ) (g : D.Deck) : l g ≤ (D.c : ℝ)^n * l (ψ n g) := by
    induction n with
    | zero => rw [pow_zero,one_mul]; exact le_rfl
    | succ n ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep (ψ n g)) (pow_nonneg D.c.coe_nonneg n)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/4 by norm_num)
    (show (D.c : ℝ) < 1 from D.contracting.1)
  have hφ (g : D.Deck) : 4 * l g ≤ l (ψ n g) := by
    have h := (bound n g).trans (mul_le_mul_of_nonneg_right hn.le
      (show 0 ≤ l (ψ n g) from dist_nonneg))
    linarith
  have he (k : ℕ) (g : D.Deck) (x : D.Y) : D.F^[k] (g • x) = ψ k g • D.F^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih,D.twist]
      rfl
  obtain ⟨S,hS,hs⟩ := deckReps D.K D.compact D.cover (ψ n) (D.F^[n])
    (D.F.continuous.iterate n) (D.F.surjective.iterate n) (he n)
  exact franksGrowth l hfin hsub hi h1 _ hφ S hS hs

/-- Ali Uyar's proof is applied directly, with no appeal to the benchmark statement. -/
theorem virtuallyNilpotent : Group.IsVirtuallyNilpotent D.Deck := by
  have : Group.FG D.Deck := deckFG D.iso D.K D.compact D.cover
  exact (OMA.solution D.Deck).mp D.polynomialGrowth

end HolomorphicExpanding.LiftGeometry
end
