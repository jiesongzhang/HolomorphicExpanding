import HolomorphicExpanding.LiftGeometry
import HolomorphicExpanding.RigidityCore

/-!
# What must be supplied by the algebraic realization theorem

The action and the affine homeomorphism realize the specified deck
endomorphism. No conjugacy, comparison map, lattice, or projection onto the
original manifold is supplied. Affine maps are written with the translation
on the left. Expansion will follow from the dynamics on the universal cover.
-/
noncomputable section
open scoped NNReal ContDiff
open Set Function
namespace HolomorphicExpanding
set_option autoImplicit false
set_option maxHeartbeats 800000

structure AffineData (d : ℕ) {X : Type} [TopologicalSpace X]
    {f : X → X} (D : LiftGeometry f) where
  G : Type
  [groupG : Group G]
  [topG : TopologicalSpace G]
  [t2 : T2Space G]
  [countable : SecondCountableTopology G]
  [nilpotent : Group.IsNilpotent G]
  [sc : SimplyConnectedSpace G]
  realLie : HasLieAtlas d G
  [act : MulAction D.Deck G]
  [pd : ProperlyDiscontinuousSMul D.Deck G]
  cont : ∀ γ : D.Deck, Continuous (fun z : G => γ • z)
  K : Set G
  compact : IsCompact K
  cover : ∀ z : G, ∃ γ : D.Deck, ∃ y ∈ K, γ • y = z
  linear : D.Deck → (G ≃* G)
  finite : (range linear).Finite
  affine : ∀ (γ : D.Deck) (z : G), γ • z = γ • (1 : G) * linear γ z
  A : G ≃* G
  continuousA : Continuous A
  continuousInv : Continuous A.symm
  powers : ∀ K : Set G, IsCompact K → ∀ x : G, (∀ n : ℕ, x^n ∈ K) → x = 1
  t : G
  twist : ∀ (γ : D.Deck) z, t * A (γ • z) = D.φ γ • (t * A z)

attribute [instance] AffineData.groupG AffineData.topG AffineData.t2 AffineData.countable
  AffineData.nilpotent AffineData.sc
  AffineData.act AffineData.pd

namespace AffineData
variable {d : ℕ} {X : Type} [TopologicalSpace X] {f : X → X}
  {D : LiftGeometry f} (R : AffineData d D)

def homeo : R.G ≃ₜ R.G :=
  ⟨R.A.toEquiv, R.continuousA, R.continuousInv⟩

/-- The real atlas gives local compactness and continuity of the group operations. -/
theorem topologicalGroup : IsTopologicalGroup R.G := by
  obtain ⟨a,h⟩ := R.realLie
  exact topologicalGroup_of_lieGroup (RI d) ∞

/-- The affine map may have a nonzero translation part. -/
def T : R.G ≃ₜ R.G := by
  have := R.topologicalGroup
  exact R.homeo.trans (Homeomorph.mulLeft R.t)

theorem T_apply (z : R.G) : R.T z = R.t * R.A z := rfl

/-- The translations preserving a projection form a subgroup. -/
def latticeGroup (q : R.G → X) : Subgroup R.G where
  carrier := {g | ∀ x, q (g * x) = q x}
  one_mem' := fun x => by simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    simpa only [mul_inv_cancel_left] using (ha (a⁻¹ * x)).symm

theorem lattice (q : R.G → X) (hq : IsCoveringMap q)
    (hdeck : ∀ (γ : D.Deck) z, q (γ • z) = q z) :
    CocompactLattice (R.latticeGroup q) := by
  constructor
  · have : DiscreteTopology (q ⁻¹' {q 1}) := (hq (q 1)).1
    let inc : R.latticeGroup q → q ⁻¹' {q 1} := fun g =>
      ⟨g.val, show q g.val = q 1 by simpa only [mul_one] using g.property 1⟩
    exact DiscreteTopology.of_continuous_injective
      (f := inc) (continuous_subtype_val.subtype_mk _) (fun _ _ h => Subtype.ext (congrArg (fun z : q ⁻¹' {q 1} => z.val) h))
  · let S := range R.linear
    have : Finite S := R.finite
    choose rep hrep using fun b : S => (show ∃ a, R.linear a = b.val from b.property)
    let C := ⋃ b : S, (fun z : R.G => rep b • z) '' R.K
    have hC : IsCompact C := isCompact_iUnion fun b => R.compact.image (R.cont _)
    refine ⟨C,hC,?_⟩
    intro z
    obtain ⟨γ,y,hy,rfl⟩ := R.cover z
    let b : S := ⟨R.linear γ, mem_range_self γ⟩
    let δ := rep b
    have hd : R.linear δ = R.linear γ := hrep b
    let t := γ • (1 : R.G) * (δ • (1 : R.G))⁻¹
    have he (x : R.G) : t * (δ • x) = γ • x := by
      rw [R.affine δ x, R.affine γ x, hd]
      simp only [t,mul_assoc,inv_mul_cancel_left]
    refine ⟨t,?_,δ • y,mem_iUnion.mpr ⟨b,mem_image_of_mem _ hy⟩,(he y).symm⟩
    intro x
    have hh := congrArg q (he (δ⁻¹ • x))
    rw [smul_inv_smul,hdeck] at hh
    exact hh.trans (hdeck _ _)

/-- An equivariant conjugacy upstairs gives the precise normalized topological
model required by the complex-analytic part of the proof. -/
def toModel (H : R.G ≃ₜ D.Y)
    (hH : ∀ x, H (R.homeo x) = D.F (H x))
    (he : ∀ (γ : D.Deck) x, H (γ • x) = γ • H x)
    (hback : ContractsBackwards R.A) : TopModel d f := by
  have := R.topologicalGroup
  let q : R.G → X := D.p ∘ H
  have hq : IsCoveringMap q := D.covering.comp_homeomorph H
  have hd (γ : D.Deck) (z : R.G) : q (γ • z) = q z := by
    change D.p (H (γ • z)) = D.p (H z)
    rw [he]
    exact ((D.fibres _ _).mpr ⟨γ,rfl⟩).symm
  have hor (x y : R.G) (h : q x = q y) : ∃ γ : D.Deck, γ • x = y := by
    obtain ⟨γ,hγ⟩ := (D.fibres (H x) (H y)).mp h
    exact ⟨γ,H.injective ((he γ x).trans hγ)⟩
  let T (γ : D.Deck) : R.G ≃ₜ R.G :=
    { toFun := (γ • ·)
      invFun := (γ⁻¹ • ·)
      left_inv := inv_smul_smul γ
      right_inv := smul_inv_smul γ
      continuous_toFun := (R.cont γ)
      continuous_invFun := (R.cont γ⁻¹) }
  refine {
    G := R.G
    realLie := R.realLie
    q := q
    onto := D.onto.comp H.surjective
    covering := hq
    orbits := ?_
    finiteLinearParts := ?_
    Γ := R.latticeGroup q
    translations := fun _ => Iff.rfl
    lattice := R.lattice q hq hd
    A := R.A
    continuousA := R.continuousA
    continuousInv := R.homeo.symm.continuous
    contracts := hback
    equivariant := ?_ }
  · intro x y h
    obtain ⟨γ,hγ⟩ := hor x y h
    exact ⟨T γ,hd γ,hγ⟩
  · refine ⟨range R.linear,R.finite,?_⟩
    intro τ hτ
    obtain ⟨γ,hγ⟩ := hor 1 (τ 1) (hτ 1).symm
    have hEq : (fun z : R.G => γ • z) = τ :=
      hq.eq_of_comp_eq (R.cont γ) τ.continuous
        (funext fun z => (hd γ z).trans (hτ z).symm) 1 hγ
    refine ⟨R.linear γ,mem_range_self γ,?_⟩
    intro z
    exact (congrFun hEq z).symm.trans ((R.affine γ z).trans (by rw [hγ]))
  · intro x
    change D.p (H (R.homeo x)) = f (D.p (H x))
    rw [hH,D.lift]

end AffineData
end HolomorphicExpanding
end
