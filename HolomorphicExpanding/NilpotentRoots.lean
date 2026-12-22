import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group

/-!
# Roots in a torsion-free nilpotent group

Induction up the upper central series shows that roots of central
elements are central. It follows that the central quotient is torsion-free,
so induction on the nilpotency class gives uniqueness of roots.
-/

namespace HolomorphicExpanding
open Function Subgroup
open scoped commutatorElement
set_option autoImplicit false

variable {G : Type*} [Group G] [Group.IsNilpotent G] [IsMulTorsionFree G]

theorem central_of_pow_central {x : G} {m : ℕ} (hm : m ≠ 0) (hx : x^m ∈ center G) :
    x ∈ center G := by
  have step (n : ℕ) (y : G) (hy : y ∈ upperCentralSeries G n) : y * x = x * y := by
    induction n generalizing y with
    | zero =>
      have : y = 1 := hy
      rw [this,one_mul,mul_one]
    | succ n ih =>
      have hc := ih _ (mem_upperCentralSeries_succ_iff.mp hy x)
      have hcom : Commute (MulAut.conj y x) x := by
        change y * x * y⁻¹ * x = x * (y * x * y⁻¹)
        rw [commutatorElement_def] at hc
        have he := congrArg (fun g : G => g * x) hc
        simpa only [mul_assoc,inv_mul_cancel,mul_one] using he
      have h : MulAut.conj y x = x := eq_of_pow_eq_pow_of_commute hm hcom (by
        rw [← map_pow,MulAut.conj_apply,mem_center_iff.mp hx y,mul_inv_cancel_right])
      exact mul_inv_eq_iff_eq_mul.mp h
  refine mem_center_iff.mpr fun y => step (Group.nilpotencyClass G) y ?_
  rw [Subgroup.upperCentralSeries_nilpotencyClass]
  exact mem_top _

theorem torsionFree_center_quotient (G : Type*) [Group G] [Group.IsNilpotent G]
    [IsMulTorsionFree G] : IsMulTorsionFree (G ⧸ center G) := by
  let π := QuotientGroup.mk' (center G)
  constructor
  intro n hn a b hab he
  apply mul_inv_eq_one.mp
  have h : (a * b⁻¹)^n = 1 := by
    rw [hab.inv_right.mul_pow,inv_pow,he,mul_inv_cancel]
  generalize a * b⁻¹ = z at h ⊢
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (center G) z
  change (π x)^n = 1 at h
  rw [← map_pow] at h
  exact (QuotientGroup.eq_one_iff _).mpr (central_of_pow_central hn ((QuotientGroup.eq_one_iff _).mp h))

theorem nilpotent_uniqueRoots (G : Type*) [Group G] [Group.IsNilpotent G]
    [ht : IsMulTorsionFree G] : HasUniqueRoots G := by
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ =>
    IsMulTorsionFree G → HasUniqueRoots G) G ?_ ?_ ht
  · intro G _ _ _
    infer_instance
  · intro G _ _ ih _
    have := ih (torsionFree_center_quotient G)
    let π := QuotientGroup.mk' (center G)
    constructor
    intro n hn a b he
    change a ^ n = b ^ n at he
    have h : π a = π b := pow_left_injective hn (by
      change (π a)^n = (π b)^n
      rw [← map_pow,← map_pow,he])
    have hc : a⁻¹ * b ∈ center G := QuotientGroup.eq.mp h
    have hcom : Commute a b := by
      have h' := mem_center_iff.mp hc a
      calc
        a * b = a * (a * (a⁻¹ * b)) := by rw [mul_inv_cancel_left]
        _ = a * (a⁻¹ * b * a) := by rw [h']
        _ = b * a := by rw [← mul_assoc,mul_inv_cancel_left]
    exact eq_of_pow_eq_pow_of_commute hn hcom he

end HolomorphicExpanding
