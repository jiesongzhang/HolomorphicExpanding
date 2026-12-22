import HolomorphicExpanding.NilpotentFG

/-!
# Infinite cyclic quotients and induction along their kernels
-/

namespace HolomorphicExpanding
open Function Subgroup GromovPolynomialGrowth
set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Every nontrivial finitely generated torsion-free nilpotent group has an
infinite cyclic quotient. -/
theorem nilpotent_integer_quotient (M : Type) [Group M] [Group.FG M]
    [Group.IsNilpotent M] [IsMulTorsionFree M] :
    Nontrivial M → ∃ p : M →* Multiplicative ℤ, Surjective p := by
  refine nilpotent_center_induction (P := fun A _ _ _ _ => Nontrivial A →
    ∃ p : A →* Multiplicative ℤ, Surjective p) M ?_ ?_
  · intro A _ _ _ _ _ h
    exact (not_subsingleton A inferInstance).elim
  · intro A _ _ _ _ _ _ ih h
    cases subsingleton_or_nontrivial (A ⧸ center A) with
    | inl hs =>
      have hc : center A = ⊤ := eq_top_iff.mpr fun x _ =>
        (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
      let : CommGroup A := { ‹Group A› with
        mul_comm := fun x y => (mem_center_iff.mp (show y ∈ center A by simp [hc])) x }
      obtain ⟨a,ha⟩ := exists_ne (1 : A)
      have hi := Infinite.of_injective _ (IsMulTorsionFree.pow_right_injective ha)
      exact OMA.integer_quotient_of_abelian_image (MonoidHom.id A)
        (Infinite.of_injective (MonoidHom.id A).rangeRestrict
          (fun _ _ e => congrArg Subtype.val e))
    | inr hn =>
      obtain ⟨p,hp⟩ := ih hn
      exact ⟨p.comp (QuotientGroup.mk' _), hp.comp (QuotientGroup.mk'_surjective _)⟩

/-- Induction along split infinite cyclic quotients, terminating since every
kernel has strictly smaller polynomial growth degree. -/
theorem nilpotent_cyclic_induction
    {P : ∀ (M : Type) [Group M] [Group.FG M] [Group.IsNilpotent M] [IsMulTorsionFree M], Prop}
    (M : Type) [Group M] [Group.FG M] [Group.IsNilpotent M] [IsMulTorsionFree M]
    (base : ∀ (M : Type) [Group M] [Group.FG M] [Group.IsNilpotent M] [IsMulTorsionFree M]
      [Subsingleton M], P M)
    (step : ∀ (M : Type) [Group M] [Group.FG M] [Group.IsNilpotent M] [IsMulTorsionFree M]
      (p : M →* Multiplicative ℤ), Surjective p → ∀ g : M, p g = Multiplicative.ofAdd (1:ℤ) →
      ∀ [Group.FG p.ker], P p.ker → P M) : P M := by
  obtain ⟨d,hd⟩ := OMA.exists_growth_degree (OMA.polynomial_of_nilpotent M inferInstance)
  induction d generalizing M with
  | zero =>
    cases subsingleton_or_nontrivial M with
    | inl _ => exact base M
    | inr h =>
      obtain ⟨p,hp⟩ := nilpotent_integer_quotient M h
      have := Infinite.of_surjective p hp
      obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG M)
      obtain ⟨C, _, hb⟩ := hd S hf
      obtain ⟨n, hn, hn'⟩ := Filter.exists_lt_of_tendsto_atTop
        (tendsto_atTop_growthFunction_of_infinite hf hs) 1 ⌈C⌉₊
      have hu : (GrowthFunction S n : ℝ) ≤ C := by simpa using hb n (by omega)
      exact (hn'.not_ge (by exact_mod_cast hu.trans (Nat.le_ceil C))).elim
  | succ d ih =>
    cases subsingleton_or_nontrivial M with
    | inl _ => exact base M
    | inr h =>
      obtain ⟨p,hp⟩ := nilpotent_integer_quotient M h
      obtain ⟨g,hg⟩ := hp (Multiplicative.ofAdd (1:ℤ))
      have := OMA.kernel_fg hd p hp
      exact step M p hp g hg (ih p.ker (OMA.kernel_degree_drop p hp hd))

end HolomorphicExpanding
