import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Finite generation from a compact set of orbit representatives

Enlarge a compact set of representatives to a compact neighborhood. The elements
moving this neighborhood into contact with itself form a finite generating set.
-/

namespace HolomorphicExpanding

open Set Filter Topology

set_option autoImplicit false

/-- The finite generation argument only uses local compactness and continuity of
each translation. No word metric or geodesic structure on the space is needed. -/
theorem fg_of_compact_representatives {G Y : Type*} [Group G] [TopologicalSpace Y]
    [ConnectedSpace Y] [LocallyCompactSpace Y] [MulAction G Y] [ProperlyDiscontinuousSMul G Y]
    (hcont : ∀ g : G, Continuous (fun x : Y => g • x))
    (K : Set Y) (hc : IsCompact K) (hcov : ∀ x : Y, ∃ g : G, ∃ y ∈ K, g • y = x) :
    Group.FG G := by
  obtain ⟨L, hL, hKL, _⟩ := exists_compact_between hc isOpen_univ (subset_univ K)
  let S := {g : G | (((g • ·) : Y → Y) '' L ∩ L).Nonempty}
  let H := Subgroup.closure S
  refine Group.fg_iff.mpr ⟨S, ?_, finite_disjoint_inter_image hL hL⟩
  let V := {x : Y | ∃ g ∈ H, g⁻¹ • x ∈ interior L}
  have hcover (x : Y) : ∃ g : G, g⁻¹ • x ∈ interior L := by
    obtain ⟨g, y, hy, rfl⟩ := hcov x
    exact ⟨g, by simpa only [inv_smul_smul] using hKL hy⟩
  -- Membership in V is constant on every translate of the interior.
  have hmem (x : Y) (g : G) (hg : g⁻¹ • x ∈ interior L) : x ∈ V ↔ g ∈ H := by
    refine ⟨?_, fun h => ⟨g, h, hg⟩⟩
    rintro ⟨h, hh, hy⟩
    have hrel : h⁻¹ * g ∈ S := by
      refine ⟨h⁻¹ • x, ⟨g⁻¹ • x, interior_subset hg, ?_⟩, interior_subset hy⟩
      simp only [mul_smul, smul_inv_smul]
    simpa only [mul_inv_cancel_left] using H.mul_mem hh (Subgroup.subset_closure hrel)
  have hloc (x : Y) : ∀ᶠ y in 𝓝 x, y ∈ V ↔ x ∈ V := by
    obtain ⟨g, hg⟩ := hcover x
    filter_upwards [(hcont g⁻¹).continuousAt (isOpen_interior.mem_nhds hg)] with y hy
    exact (hmem y g hy).trans (hmem x g hg).symm
  have hcl : IsClopen V := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      filter_upwards [hloc x] with y hy using fun h => hx (hy.mp h)
    · refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
      filter_upwards [hloc x] with y hy using hy.mpr hx
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨_, y, hy, _⟩ := hcov x
  have hV : V = univ := hcl.eq_univ ⟨y, 1, H.one_mem,
    by simpa only [inv_one, one_smul] using hKL hy⟩
  apply top_unique
  intro g _
  apply (hmem (g • y) g (by simpa only [inv_smul_smul] using hKL hy)).mp
  rw [hV]
  exact mem_univ _

/-- A properly discontinuous, cocompact isometric action on a connected proper
metric space gives a finitely generated group. -/
theorem deckFG {G Y : Type} [Group G] [MetricSpace Y] [ConnectedSpace Y] [ProperSpace Y]
    [MulAction G Y] [ProperlyDiscontinuousSMul G Y]
    (iso : ∀ g : G, Isometry (fun x : Y => g • x))
    (K : Set Y) (hc : IsCompact K) (hcov : ∀ x : Y, ∃ g : G, ∃ y ∈ K, g • y = x) :
    Group.FG G :=
  fg_of_compact_representatives (fun g => (iso g).continuous) K hc hcov

/-- Equivariance and surjectivity turn a compact set of orbit representatives into
a finite set of representatives for the right cosets of the image subgroup. -/
theorem deckReps {G Y : Type*} [Group G] [TopologicalSpace Y] [Nonempty Y]
    [MulAction G Y] [ProperlyDiscontinuousSMul G Y]
    (K : Set Y) (hc : IsCompact K) (hcov : ∀ x : Y, ∃ g : G, ∃ y ∈ K, g • y = x)
    (φ : G →* G) (A : Y → Y) (hA : Continuous A) (hs : Function.Surjective A)
    (he : ∀ g : G, ∀ x : Y, A (g • x) = φ g • A x) :
    ∃ D : Set G, D.Finite ∧ ∀ g : G, ∃ h : G, ∃ s ∈ D, g = φ h * s := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  let D := {s : G | (((s • ·) : Y → Y) '' {x} ∩ A '' K).Nonempty}
  refine ⟨D, finite_disjoint_inter_image isCompact_singleton (hc.image hA), ?_⟩
  intro g
  obtain ⟨z, hz⟩ := hs (g • x)
  obtain ⟨h, y, hy, rfl⟩ := hcov z
  rw [he] at hz
  refine ⟨h, (φ h)⁻¹ * g, ?_, (mul_inv_cancel_left _ _).symm⟩
  refine ⟨A y, ⟨x, mem_singleton _, ?_⟩, mem_image_of_mem A hy⟩
  change ((φ h)⁻¹ * g) • x = A y
  rw [mul_smul, ← hz, inv_smul_smul]

end HolomorphicExpanding
