import HolomorphicExpanding.TorsionCoset
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.Data.Set.Finite.Lattice

/-!
# Conjugacy classes over an abelian normal subgroup

In a fixed conjugacy class downstairs, choose a representative with a lift
of order dividing m. Lift a conjugator to place any other such element
in the same coset. The abelian coset calculation gives finiteness.
-/
namespace HolomorphicExpanding
set_option autoImplicit false

theorem torsionQuotient {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] [Group.FG A] (m : ℕ) (hm : 0 < m)
    (h : (ConjClasses.mk '' {x : G ⧸ A | x^m = 1}).Finite) :
    (ConjClasses.mk '' {x : G | x^m = 1}).Finite := by
  let π := QuotientGroup.mk' A
  apply Set.Finite.of_finite_fibers (ConjClasses.map π)
  · apply h.subset
    rintro _ ⟨_, ⟨x,hx,rfl⟩,rfl⟩
    exact ⟨π x, (map_pow π x m).symm.trans ((congrArg π hx).trans (map_one π)), rfl⟩
  · rintro _ ⟨_, ⟨g,hg,rfl⟩,rfl⟩
    apply (torsionCoset A m hm g hg).subset
    rintro _ ⟨⟨x,hx,rfl⟩,hclass⟩
    change ConjClasses.mk (π x) = ConjClasses.mk (π g) at hclass
    obtain ⟨δ,hδ⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective A δ
    refine ⟨MulAut.conj b x, ⟨?_,?_⟩, ?_⟩
    · change x^m = 1 at hx
      rw [← map_pow,hx,map_one]
    · apply (QuotientGroup.eq_one_iff _).mp
      change π (MulAut.conj b x * g⁻¹) = 1
      rw [MulAut.conj_apply, map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one]
      exact hδ
    · exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨b, rfl⟩)).symm

end HolomorphicExpanding
