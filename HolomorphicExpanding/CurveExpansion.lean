import Mathlib.Topology.MetricSpace.Contracting
import HolomorphicExpanding.ExpandingCover
import HolomorphicExpanding.RiemannianDistance
import HolomorphicExpanding.CoverLift

/-!
# Expansion of projected curve lengths

The hypothesis is expressed using squared lengths of tangent vectors. The
factor on the length of curves is its square root. All derivatives in the
estimate are taken on the base.
-/
noncomputable section
open scoped Manifold ContDiff NNReal ENNReal Topology
open MeasureTheory Set Function
namespace HolomorphicExpanding
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Coord d) X]
  [IsManifold (RI d) ∞ X] {f : X → X}

theorem Expanding.lengthExpansion (hf : Expanding d f) :
    ∃ (m : SmoothMetric d X) (k : ℝ≥0), 1 < k ∧
      ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 γ →
        (k : ℝ≥0∞) * curveLength m γ ≤ curveLength m (f ∘ γ) := by
  obtain ⟨hf₁, m, c, hc, he⟩ := hf
  let k : ℝ≥0 := ⟨Real.sqrt c, Real.sqrt_nonneg _⟩
  have h₀ : 0 ≤ c := zero_le_one.trans hc.le
  have hk : 1 < k := by
    change (1 : ℝ) < Real.sqrt c
    simpa using Real.sqrt_lt_sqrt zero_le_one hc
  refine ⟨m,k,hk,fun γ hγ => ?_⟩
  unfold curveLength
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono
  intro t
  let v := mfderiv 𝓘(ℝ,ℝ) (RI d) γ t 1
  have h := Real.sqrt_le_sqrt (he (γ t) v)
  rw [Real.sqrt_mul h₀] at h
  dsimp only
  rw [ENNReal.coe_nnreal_eq, ← ENNReal.ofReal_mul k.coe_nonneg]
  apply ENNReal.ofReal_le_ofReal
  rw [mfderiv_comp t (hf₁.mdifferentiable one_ne_zero (γ t))
    (hγ.mdifferentiable one_ne_zero t)]
  exact h

/-- A convenient comparison principle for extended distances. -/
theorem edist_div_bound {a b : ℝ≥0∞} {k : ℝ≥0} (hk : 1 < k)
    (h : (k : ℝ≥0∞) * a ≤ b) : a ≤ (↑k⁻¹ : ℝ≥0∞) * b := by
  have hpos : 0 < k := zero_lt_one.trans hk
  refine le_trans ?_ (mul_le_mul_right h (↑k⁻¹ : ℝ≥0∞))
  rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hpos.ne', ENNReal.coe_one, one_mul]

/-- Metric characterization used below, stated entirely in base coordinates. -/
def MeasuresLiftedLengths {Y : Type} [MetricSpace Y] (p : Y → X)
    (m : SmoothMetric d X) : Prop :=
  ∀ (x y : Y) (r : ℝ≥0∞), edist x y < r ↔
    ∃ γ : ℝ → Y, γ 0 = x ∧ γ 1 = y ∧ Continuous γ ∧
      ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 (p ∘ γ) ∧ curveLength m (p ∘ γ) < r

variable {Y : Type} [MetricSpace Y] {p : Y → X} {m : SmoothMetric d X}

theorem MeasuresLiftedLengths.deck_isometry (h : MeasuresLiftedLengths p m)
    (g : Y ≃ₜ Y) (hg : p ∘ g = p) : Isometry g := by
  have noninc (a : Y ≃ₜ Y) (ha : p ∘ a = p) (x y : Y) :
      edist (a x) (a y) ≤ edist x y := by
    by_contra! hlt
    obtain ⟨γ,h₀,h₁,hγ,hs,hl⟩ := (h _ _ _).mp hlt
    have heq : p ∘ (a ∘ γ) = p ∘ γ := by rw [← comp_assoc,ha]
    exact lt_irrefl _ ((h _ _ _).mpr ⟨a ∘ γ,congrArg a h₀,congrArg a h₁,
      a.continuous.comp hγ, by rw [heq]; exact hs, by rw [heq]; exact hl⟩)
  intro x y
  refine le_antisymm (noninc g hg x y) ?_
  have hi : p ∘ g.symm = p := by
    funext z
    simpa only [comp_apply,g.apply_symm_apply] using (congrFun hg (g.symm z)).symm
  simpa using noninc g.symm hi (g x) (g y)

/-- A homeomorphic lift of a C¹ expanding map has a globally contracting inverse
in the pulled-back metric. -/
theorem MeasuresLiftedLengths.contracting (h : MeasuresLiftedLengths p m)
    (hp : Continuous p) (hf : Expanding d f)
    {k : ℝ≥0} (hk : 1 < k)
    (he : ∀ γ : ℝ → X, ContMDiff 𝓘(ℝ,ℝ) (RI d) 1 γ →
      (k : ℝ≥0∞) * curveLength m γ ≤ curveLength m (f ∘ γ))
    (F : Y ≃ₜ Y) (hF : ∀ z, p (F z) = f (p z)) :
    ContractingWith k⁻¹ F.symm := by
  refine ⟨inv_lt_one_of_one_lt₀ hk, fun x y => edist_div_bound hk ?_⟩
  by_contra! hlt
  obtain ⟨γ,h₀,h₁,hγ,hs,hl⟩ := (h _ _ _).mp hlt
  let η := F.symm ∘ γ
  have hη : Continuous η := F.symm.continuous.comp hγ
  have heq : f ∘ (p ∘ η) = p ∘ γ := by
    funext t
    simp only [η,comp_apply,← hF,F.apply_symm_apply]
  have hηs := hf.cancel_c1 (hp.comp hη) (by rw [heq]; exact hs)
  have hb : edist (F.symm x) (F.symm y) ≤ curveLength m (p ∘ η) := by
    by_contra! hne
    exact lt_irrefl _ ((h _ _ _).mpr ⟨η,congrArg F.symm h₀,congrArg F.symm h₁,hη,hηs,hne⟩)
  have hle := he (p ∘ η) hηs
  rw [heq] at hle
  exact (not_lt_of_ge ((mul_le_mul_right hb (k : ℝ≥0∞)).trans hle)) hl

end HolomorphicExpanding
end
