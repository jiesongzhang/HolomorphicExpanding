import HolomorphicExpanding.HallStep
import HolomorphicExpanding.RealHall
import HolomorphicExpanding.HallLie
import HolomorphicExpanding.HallDiscrete
import HolomorphicExpanding.HallAutomorphism

/-!
# Real Mal'cev completion

The completion is a simply connected nilpotent real Lie group with a
discrete cocompact copy of the original group. We record the extension
and uniqueness statements needed to realize a finite extension of the lattice.
-/

noncomputable section
namespace HolomorphicExpanding
open Function
set_option autoImplicit false

structure Malcev (M : Type) [Group M] where
  G : Type
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [t2 : T2Space G]
  [countable : SecondCountableTopology G]
  [nilpotent : Group.IsNilpotent G]
  [sc : SimplyConnectedSpace G]
  realLie : HasAnyLieAtlas G
  j : M →* G
  inj : Injective j
  discrete : DiscreteTopology j.range
  compact : ∃ K : Set G, IsCompact K ∧ ∀ x : G, ∃ a : M, j a * x ∈ K
  roots : FiniteSplitting.Roots G
  powers : ∀ K : Set G, IsCompact K → ∀ x : G, (∀ n : ℕ, x ^ n ∈ K) → x = 1
  extend : ∀ φ : M →* M, Injective φ → φ.range.FiniteIndex →
    ∃ A : G ≃* G, Continuous A ∧ Continuous A.symm ∧ ∀ x, A (j x) = j (φ x)
  unique : ∀ A B : G ≃* G, Continuous A → Continuous B →
    (∀ x, A (j x) = B (j x)) → A = B

attribute [instance] Malcev.groupG Malcev.topG Malcev.t2 Malcev.countable
  Malcev.nilpotent Malcev.sc

/-- Construct a real completion by extending the Hall polynomial laws. -/
theorem malcev_completion (M : Type) [Group M] [Group.FG M]
    [Group.IsNilpotent M] [IsMulTorsionFree M] : Nonempty (Malcev M) := by
  obtain ⟨I, hI, e, h⟩ := exists_hall_coordinates M
  obtain ⟨G,grp,top,E,j,hj,hm,hv,hn,hK⟩ := h.realize
  obtain ⟨hl,ht,hc,hsc⟩ := HallReal.lie_atlas E hm hv
  obtain ⟨hi,hd⟩ := HallReal.lattice_embedding e E j hj
  have hf : Family e e.symm := fun i => ⟨_, .coord i, fun z => by simp [icast]⟩
  obtain ⟨hr,hp,ha,hu⟩ := hall_real_properties e h E j hj hm
    (h.zpow (hf.comp (u := fun z i => z (some i))
      (fun i => ⟨_,.coord (some i), fun _ => rfl⟩)) ⟨_,.coord none, fun _ => rfl⟩)
    (fun φ => h.map h φ hf)
  exact ⟨{
    G := G, realLie := hl, j := j, inj := hi, discrete := hd, compact := hK,
    roots := hr, powers := hp, extend := ha, unique := hu }⟩

end HolomorphicExpanding
end
