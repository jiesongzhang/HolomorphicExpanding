import HolomorphicExpanding.TorsionPower
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Torsion conjugacy classes over an abelian normal subgroup

In the coset of g, elements of order dividing m are parametrized by the
kernel K of the cyclic norm. Conjugacy classes are constant on cosets of
the m-th powers in K, a subgroup of finite index.
-/

namespace HolomorphicExpanding
open scoped IsMulCommutative
set_option autoImplicit false

private theorem fgSubgroupOfFgAbelian {A : Type} [CommGroup A] [Group.FG A]
    (K : Subgroup A) : Group.FG K := by
  have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  apply (Group.fg_iff_subgroup_fg K).mpr
  apply (Subgroup.fg_iff_add_fg K).mpr
  exact (Submodule.fg_iff_addSubgroup_fg K.toAddSubgroup.toIntSubmodule).mp
    (IsNoetherian.noetherian _)

/-- Within a fixed coset of a finitely generated abelian normal subgroup,
only finitely many conjugacy classes have order dividing a given positive m. -/
theorem torsionCoset {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] [Group.FG A] (m : ℕ) (hm : 0 < m) (g : G) (hg : g^m = 1) :
    (ConjClasses.mk '' {x : G | x^m = 1 ∧ x * g⁻¹ ∈ A}).Finite := by
  let ρ : MulAut A := MulAut.conjNormal g
  let N : ℕ → (A →* A) := Nat.rec 1
    (fun _ h => (MonoidHom.id A) * ρ.toMonoidHom.comp h)
  have he (x : A) : (ρ x : G) * g = g * x := by
    change g * (x:G) * g⁻¹ * g = _
    rw [inv_mul_cancel_right]
  have hN (a : A) (n : ℕ) : (N n a : G) * g^n = ((a:G)*g)^n := by
    induction n with
    | zero => simp [N]
    | succ n ih =>
      rw [pow_succ',pow_succ' _ n,← ih]
      change (a:G) * (ρ (N n a) : G) * (g * g ^ n) = _
      rw [← mul_assoc,mul_assoc (a:G),he,mul_assoc,mul_assoc,mul_assoc]
  let K : Subgroup A := (N m).ker
  have hK (a : A) : a ∈ K ↔ ((a:G)*g)^m = 1 := by
    rw [← hN a m,hg,mul_one]
    exact MonoidHom.mem_ker.trans Subtype.ext_iff
  have : Group.FG K := fgSubgroupOfFgAbelian K
  let P := (powMonoidHom (α := K) m).range
  have : P.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg K hm.ne'
  let rep (q : K ⧸ P) := ConjClasses.mk (((q.out : A) : G) * g)
  apply (Set.finite_range rep).subset
  rintro _ ⟨x, ⟨hx,ha⟩, rfl⟩
  let a : A := ⟨x * g⁻¹,ha⟩
  have hax : (a:G)*g = x := inv_mul_cancel_right _ _
  let b : K := ⟨a,(hK a).mpr (by rw [hax,hx])⟩
  refine ⟨QuotientGroup.mk b, ?_⟩
  obtain ⟨p,hp⟩ := QuotientGroup.mk_out_eq_mul P b
  obtain ⟨c,hc⟩ := p.property
  change c ^ m = (p:K) at hc
  unfold rep
  rw [hp,← hc]
  exact (torsionPower A m g a (c:A) hg ((hK _).mp c.property)).trans (congrArg _ hax)

end HolomorphicExpanding
