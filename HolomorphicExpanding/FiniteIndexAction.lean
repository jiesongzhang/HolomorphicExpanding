import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.Index

/-!
# Finite-index translation subgroups

A discrete translation subgroup of finite index suffices for proper
discontinuity. A finite-index image remains of finite index upon restriction
to an invariant finite-index subgroup.
-/
namespace HolomorphicExpanding
open Function Set Filter
set_option autoImplicit false

/-- An invariant finite-index subgroup inherits a finite-index endomorphism.
The kernel need not be trivial. -/
theorem finiteIndex_restricted {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.FiniteIndex]
    (φ : Γ →* Γ) (hN : N ≤ N.comap φ) (hfi : φ.range.FiniteIndex) :
    ((φ.comp N.subtype).codRestrict N (fun x => hN x.property)).range.FiniteIndex := by
  have : (N ⊔ φ.ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  have : (N.map φ).FiniteIndex :=
    ⟨by rw [Subgroup.index_map]
        exact mul_ne_zero (N ⊔ φ.ker).index_ne_zero hfi.index_ne_zero⟩
  apply Subgroup.finiteIndex_of_le (H := (N.map φ).subgroupOf N)
  rintro x ⟨y,hy,he⟩
  exact ⟨⟨y,hy⟩,Subtype.ext he⟩

/-- Each coset is controlled by the translates of two compact sets.
Only continuity of each individual action map is used. -/
theorem proper_of_finiteIndex_translations {Γ G : Type} [Group Γ] [Group G]
    [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [MulAction Γ G]
    (N : Subgroup Γ) [N.FiniteIndex] (j : N →* G)
    (hc : ∀ γ : Γ, Continuous (fun x : G => γ • x))
    (ht : ∀ n : N, ∀ x : G, n.val • x = j n * x)
    (hi : Injective j) (hd : DiscreteTopology j.range) :
    ProperlyDiscontinuousSMul Γ G := by
  have hco := tendsto_cofinite_cocompact_iff.mp
    (MonoidHom.tendsto_coe_cofinite_of_isDiscrete hi (isDiscrete_iff_discreteTopology.mpr hd))
  constructor
  intro K L hK hL
  choose r hr using (QuotientGroup.mk_surjective (s := N))
  let S (q : Γ ⧸ N) := j ⁻¹' ((fun z : G × G => z.1 / z.2) ''
    ((((r q)⁻¹ • ·) '' L) ×ˢ K))
  have hS (q : Γ ⧸ N) : (S q).Finite :=
    hco _ (((hL.image (hc (r q)⁻¹)).prod hK).image continuous_div')
  refine (finite_iUnion (fun q => (hS q).image (fun n : N => r q * n.val))).subset ?_
  rintro γ ⟨_,⟨x,hx,rfl⟩,hy⟩
  let q : Γ ⧸ N := QuotientGroup.mk γ
  let n : N := ⟨(r q)⁻¹ * γ, QuotientGroup.eq.mp (hr q)⟩
  refine mem_iUnion.mpr ⟨q,n,?_,mul_inv_cancel_left _ _⟩
  refine ⟨((r q)⁻¹ • γ • x,x),⟨⟨γ • x,hy,rfl⟩, hx⟩,?_⟩
  change ((r q)⁻¹ • γ • x) / x = j n
  rw [← mul_smul]
  change (n.val • x) / x = _
  rw [ht, mul_div_cancel_right]

end HolomorphicExpanding
