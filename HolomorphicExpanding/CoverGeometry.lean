import HolomorphicExpanding.LiftGeometry
import HolomorphicExpanding.ContractingProper
import Mathlib.Topology.Covering.Deck
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The deck action of a metric universal cover

The action is the canonical action of Mathlib's deck group. Lifting the
projection in both directions gives transitivity on fibers. Compactness of
the base gives a compact set meeting every orbit. Deck isometries yield
completeness, and contraction of the inverse lift yields properness.
-/

noncomputable section
open scoped NNReal Topology
open Function Set Metric
namespace HolomorphicExpanding
set_option autoImplicit false

section Deck
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : Y → X}

/-- Uniqueness of lifts makes the deck action free. -/
theorem deck_eval_injective [PreconnectedSpace Y] (hp : IsCoveringMap p) (y : Y) :
    Injective (fun g : deck p => g • y) := by
  intro g h he
  have eq := hp.eq_of_comp_eq g.val.continuous h.val.continuous (g.property.trans h.property.symm) y he
  exact Subtype.ext (Homeomorph.ext (fun x => congrFun eq x))

/-- The deck transformations of a simply connected covering space act
transitively on every nonempty fiber. -/
theorem deck_orbits [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hp : IsCoveringMap p) (x y : Y) :
    p x = p y ↔ ∃ γ : deck p, γ • x = y := by
  constructor
  · intro h
    let q : C(Y, X) := ⟨p, hp.continuous⟩
    obtain ⟨u, ⟨hu, hpu⟩, _⟩ := hp.existsUnique_continuousMap_lifts q x y h.symm
    obtain ⟨v, ⟨hv, hpv⟩, _⟩ := hp.existsUnique_continuousMap_lifts q y x h
    have inv (a b : C(Y, Y)) (z : Y) (ha : p ∘ a = q) (hb : p ∘ b = q)
        (hz : b (a z) = z) : LeftInverse b a := by
      have hcomp : p ∘ (b ∘ a) = p ∘ id := by
        rw [← comp_assoc, hb]
        exact ha
      exact fun t => congrFun (hp.eq_of_comp_eq (b.continuous.comp a.continuous)
        continuous_id hcomp z hz) t
    let γ : Y ≃ₜ Y := {
      toFun := u
      invFun := v
      left_inv := inv u v x hpu hpv (by rw [hu, hv])
      right_inv := inv v u y hpv hpu (by rw [hv, hu])
      continuous_toFun := u.continuous
      continuous_invFun := v.continuous }
    exact ⟨⟨γ, hpu⟩, hu⟩
  · rintro ⟨γ, rfl⟩
    exact (deck.proj_smul γ x).symm

/-- A covering of a locally compact space is locally compact. -/
theorem locallyCompact_of_covering [LocallyCompactSpace X] (hp : IsCoveringMap p) :
    LocallyCompactSpace Y := by
  constructor
  intro y U hU
  obtain ⟨e, hy, _⟩ := hp.isLocalHomeomorph y
  have hm := Filter.inter_mem (e.open_target.mem_nhds (e.map_source hy)) (e.tendsto_symm hy hU)
  obtain ⟨K, hK, hsub, hcom⟩ := local_compact_nhds hm
  refine ⟨e.symm '' K, ?_, image_subset_iff.mpr (hsub.trans inter_subset_right),
    hcom.image_of_continuousOn (e.continuousOn_symm.mono (hsub.trans inter_subset_left))⟩
  simpa only [e.left_inv hy] using e.symm.image_mem_nhds (e.map_source hy) hK

end Deck

section MetricDeck
variable {X Y : Type*} [TopologicalSpace X] [MetricSpace Y] [ProperSpace Y] {p : Y → X}

/-- A deck transformation taking one compact set to meet another sends
a fixed point into a bounded subset of a discrete closed fiber. -/
theorem deck_proper [T2Space X] [ConnectedSpace Y] (hp : IsCoveringMap p)
    (iso : ∀ g : deck p, Isometry (fun y : Y => g • y)) :
    ProperlyDiscontinuousSMul (deck p) Y := by
  constructor
  intro K L hK hL
  obtain ⟨z⟩ := (inferInstance : Nonempty Y)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z
  obtain ⟨T, hT⟩ := hL.isBounded.subset_closedBall z
  have hd : IsDiscrete (p ⁻¹' {p z}) := ⟨(hp (p z)).1⟩
  have hf : (closedBall z (R + T) ∩ p ⁻¹' {p z}).Finite :=
    Metric.finite_isBounded_inter_isClosed hd isBounded_closedBall
      (isClosed_singleton.preimage hp.continuous)
  apply (hf.preimage (deck_eval_injective hp z).injOn).subset
  rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
  refine ⟨mem_closedBall.mpr ?_, deck.proj_smul g z⟩
  calc
    dist (g • z) z ≤ dist (g • z) (g • y) + dist (g • y) z := dist_triangle _ _ _
    _ = dist y z + dist (g • y) z := by rw [(iso g).dist_eq, dist_comm z y]
    _ ≤ R + T := add_le_add (mem_closedBall.mp (hR hy)) (mem_closedBall.mp (hT hgy))

end MetricDeck

/-- The projections of the interiors of compact neighborhoods form an open
cover of the base. Finitely many of these neighborhoods meet every orbit. -/
theorem deck_compact_representatives {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [LocallyCompactSpace Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {p : Y → X} (hp : IsCoveringMap p) (hs : Surjective p) :
    ∃ K : Set Y, IsCompact K ∧ ∀ x : Y, ∃ γ : deck p, ∃ y ∈ K, γ • y = x := by
  choose K hK hN using fun y : Y => exists_compact_mem_nhds y
  let U (y : Y) := p '' interior (K y)
  have hcov : (univ : Set X) ⊆ ⋃ y, U y := by
    intro x _
    obtain ⟨y, rfl⟩ := hs x
    exact mem_iUnion.mpr ⟨y, y, mem_interior_iff_mem_nhds.mpr (hN y), rfl⟩
  obtain ⟨s, h⟩ := isCompact_univ.elim_finite_subcover U
    (fun _ => hp.isOpenMap _ isOpen_interior) hcov
  refine ⟨⋃ y ∈ s, K y, s.finite_toSet.isCompact_biUnion (fun y _ => hK y), ?_⟩
  intro x
  obtain ⟨y, hy, z, hz, hzx⟩ := mem_iUnion₂.mp (h (mem_univ (p x)))
  obtain ⟨γ, he⟩ := (deck_orbits hp z x).mp hzx
  exact ⟨γ, z, mem_iUnion₂.mpr ⟨y, hy, interior_subset hz⟩, he⟩

/-- A metric universal cover with a homeomorphic lift having contracting
inverse. No presentation of its deck group or fundamental domain is given. -/
structure CoverGeometry {X : Type} [TopologicalSpace X] (f : X → X) where
  Y : Type
  [metric : MetricSpace Y]
  [sc : SimplyConnectedSpace Y]
  [lpc : LocallyPathConnectedSpace Y]
  p : Y → X
  covering : IsCoveringMap p
  onto : Surjective p
  iso : ∀ g : deck p, Isometry (fun y : Y => g • y)
  F : Y ≃ₜ Y
  lift : ∀ x, p (F x) = f (p x)
  c : ℝ≥0
  contracting : ContractingWith c F.symm

attribute [instance] CoverGeometry.metric CoverGeometry.sc CoverGeometry.lpc

/-- Compactness downstairs and contraction upstairs force properness
of the metric, with no completeness assumption. -/
theorem CoverGeometry.proper {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {f : X → X} (L : CoverGeometry f) : ProperSpace L.Y := by
  have : LocallyCompactSpace L.Y := locallyCompact_of_covering L.covering
  obtain ⟨K, hK, hcov⟩ := deck_compact_representatives L.covering L.onto
  have : CompleteSpace L.Y := complete_of_cocompact_isometries L.iso K hK hcov
  exact proper_of_inverse_contraction L.F L.contracting

/-- Recover the deck group, its geometric action and its compact
representatives from the universal covering data. -/
def CoverGeometry.toLiftGeometry {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {f : X → X} (L : CoverGeometry f) : LiftGeometry f :=
  letI := L.proper
  let h := deck_compact_representatives L.covering L.onto
  { Y := L.Y
    Deck := deck L.p
    pd := deck_proper L.covering L.iso
    iso := L.iso
    K := h.choose
    compact := h.choose_spec.1
    cover := h.choose_spec.2
    p := L.p
    covering := L.covering
    onto := L.onto
    fibres := deck_orbits L.covering
    free := fun γ x hx => deck_eval_injective L.covering x (show γ • x = (1 : deck L.p) • x by
      rw [one_smul, hx])
    F := L.F
    lift := L.lift
    c := L.c
    contracting := L.contracting }

end HolomorphicExpanding
end
