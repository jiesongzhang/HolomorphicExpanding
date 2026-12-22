import HolomorphicExpanding.GromovGrowth
import HolomorphicExpanding.NilpotentRoots
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Finitely generated subgroups and a central induction principle

Quotienting by an infinite central cyclic subgroup decreases the growth
degree. Every subgroup has a cyclic kernel in this quotient and a finitely
generated image by induction. This applies, in particular, to the center.
-/
namespace HolomorphicExpanding
open Function Subgroup GromovPolynomialGrowth
set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem fg_extension {A B : Type*} [Group A] [Group B] [Group.FG B]
    (f : A →* B) (hf : Surjective f) (hk : f.ker.FG) : Group.FG A := by
  classical
  obtain ⟨S,hS,hfS⟩ := Group.fg_iff.mp (inferInstance : Group.FG B)
  let H := Subgroup.closure (surjInv hf '' S)
  have hfg : H.FG := H.fg_iff.mpr ⟨_,rfl,hfS.image _⟩
  have him : H.map f = ⊤ := by
    unfold H
    rw [MonoidHom.map_closure, Set.image_image, show (fun a => f (surjInv hf a)) = id from
      funext (surjInv_eq hf), Set.image_id,hS]
  have he : H ⊔ f.ker = ⊤ := by rw [← Subgroup.comap_map_eq,him,comap_top]
  exact Group.fg_def.mpr (he ▸ (hfg.sup hk))

private theorem positive_degree {G : Type*} [Group G] [Group.FG G] [Infinite G] {d : ℕ}
    (hd : OMA.GrowthAtMost G d) : 0 < d := by
  by_contra! hz
  obtain rfl := Nat.eq_zero_of_le_zero hz
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨C, _, hb⟩ := hd S hf
  obtain ⟨n, hn, hn'⟩ := Filter.exists_lt_of_tendsto_atTop
    (tendsto_atTop_growthFunction_of_infinite hf hs) 1 ⌈C⌉₊
  have hu : (GrowthFunction S n : ℝ) ≤ C := by simpa using hb n (by omega)
  exact hn'.not_ge (by exact_mod_cast hu.trans (Nat.le_ceil C))

/-- Subgroups of finitely generated nilpotent groups are finitely generated. -/
theorem nilpotent_subgroup_fg {G : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    (H : Subgroup G) : Group.FG H := by
  obtain ⟨d,hd⟩ := OMA.exists_growth_degree (OMA.polynomial_of_nilpotent G inferInstance)
  induction d generalizing G with
  | zero =>
    cases finite_or_infinite G with
    | inl _ => infer_instance
    | inr _ => exact (Nat.lt_irrefl _ (positive_degree hd)).elim
  | succ d ih =>
    cases finite_or_infinite G with
    | inl _ => infer_instance
    | inr _ =>
      obtain ⟨z,hz,hz'⟩ := OMA.exists_infinite_order_center (G := G)
      have : (zpowers z).Normal := normal_of_le_center (zpowers_le_of_mem hz)
      let π := QuotientGroup.mk' (zpowers z)
      have hd' := OMA.quotient_degree_drop π (QuotientGroup.mk'_surjective _) z
        ((QuotientGroup.eq_one_iff _).mpr (mem_zpowers z)) hz' hd
      have := ih (H.map π) hd'
      let f := π.subgroupMap H
      refine fg_extension f (π.subgroupMap_surjective H) ?_
      let t : f.ker →* zpowers z := {
        toFun := fun x => ⟨x.val.val,(QuotientGroup.eq_one_iff _).mp
          (congrArg Subtype.val (MonoidHom.mem_ker.mp x.property))⟩
        map_one' := rfl
        map_mul' _ _ := rfl }
      have ht : Injective t := fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun a : zpowers z => a.val) he))
      have hcy : IsCyclic f.ker := isCyclic_of_injective t ht
      obtain ⟨a,ha⟩ := f.ker.isCyclic_iff_exists_zpowers_eq.mp hcy
      rw [← ha]
      exact (Group.fg_iff_subgroup_fg _).mp inferInstance

universe u
 
/-- A torsion-free nilpotent group can be built by central extensions with
finitely generated torsion-free abelian kernels. -/
theorem nilpotent_center_induction
    {P : ∀ (G : Type u) [Group G] [Group.FG G] [Group.IsNilpotent G] [IsMulTorsionFree G], Prop}
    (G : Type u) [Group G] [Group.FG G] [Group.IsNilpotent G] [IsMulTorsionFree G]
    (base : ∀ (A) [Group A] [Group.FG A] [Group.IsNilpotent A] [IsMulTorsionFree A]
      [Subsingleton A], P A)
    (step : ∀ (A) [Group A] [Group.FG A] [Group.IsNilpotent A] [IsMulTorsionFree A]
      [Group.FG (center A)] [IsMulTorsionFree (A ⧸ center A)], P (A ⧸ center A) → P A) :
    P G := by
  refine Group.nilpotent_center_quotient_ind
    (P := fun A _ _ => ∀ [Group.FG A] [IsMulTorsionFree A], P A) G ?_ ?_
  · intro A _ _ _ _
    exact base A
  · intro A _ _ ih _ _
    have := torsionFree_center_quotient A
    have := nilpotent_subgroup_fg (center A)
    exact step A ih

end HolomorphicExpanding
