import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Schreier

/-!
# Fully invariant subgroups of finite index

Intersect the kernels of all homomorphisms to the permutation group of the
coset space. The coset action is among them. Finite generation makes the
intersection finite, and precomposition gives invariance under every endomorphism.
-/

namespace HolomorphicExpanding
set_option autoImplicit false

variable {G : Type*} [Group G] [Group.FG G]

/-- Maps out of a finitely generated group are determined by finitely many values. -/
private theorem finiteHom (Q : Type*) [Group Q] [Finite Q] : Finite (G →* Q) := by
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have : Finite S := hf
  refine Finite.of_injective (fun φ : G →* Q => fun s : S => φ s) ?_
  intro φ ψ he
  exact MonoidHom.eq_of_eqOn_dense hS fun s hs => congrFun he ⟨s, hs⟩

/-- Every finite-index subgroup contains a fully invariant normal subgroup of finite index. -/
theorem existsInvariantSubgroup (H : Subgroup G) [H.FiniteIndex] :
    ∃ K : Subgroup G, K ≤ H ∧ K.Normal ∧ K.FiniteIndex ∧
      ∀ φ : G →* G, K ≤ K.comap φ := by
  let Q := Equiv.Perm (G ⧸ H)
  have : Finite (G →* Q) := finiteHom Q
  let K := ⨅ ρ : G →* Q, ρ.ker
  refine ⟨K, ?_, Subgroup.normal_iInf_normal fun _ => inferInstance,
    Subgroup.finiteIndex_iInf fun _ => inferInstance, ?_⟩
  · refine le_trans ?_ H.normalCore_le
    rw [H.normalCore_eq_ker]
    exact iInf_le (fun ρ : G →* Q => ρ.ker) (MulAction.toPermHom G (G ⧸ H))
  · intro φ x hx
    change φ x ∈ K
    exact Subgroup.mem_iInf.mpr fun ρ => Subgroup.mem_iInf.mp hx (ρ.comp φ)

/-- The nilpotent finite-index subgroup may be chosen once for all endomorphisms. -/
theorem existsInvariantCore (h : Group.IsVirtuallyNilpotent G) :
    ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ Group.IsNilpotent N ∧
      ∀ φ : G →* G, N ≤ N.comap φ := by
  obtain ⟨H, hnil, hfi⟩ := h
  obtain ⟨K, hle, hn, hi, hinv⟩ := existsInvariantSubgroup H
  exact ⟨K, hn, hi, (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hle)).mp
    inferInstance, hinv⟩

end HolomorphicExpanding
