import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Algebra.Group.Conj

/-!
# A cyclic averaging argument in an abelian normal subgroup

If two elements in a coset have order dividing m, the difference defines
a cyclic cocycle. Its m-th power is a coboundary. The product of the
successive partial cocycles gives an explicit conjugating element.
-/
namespace HolomorphicExpanding
set_option autoImplicit false

theorem torsionPower {G : Type} [Group G] (A : Subgroup G) [A.Normal]
    [IsMulCommutative A] (m : ℕ) (g : G) (a c : A) (hg : g^m = 1)
    (hc : ((c:G)*g)^m = 1) :
    ConjClasses.mk (((a * c^m : A) : G)*g) = ConjClasses.mk ((a:G)*g) := by
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => mul_comm' x y }
  let ρ : MulAut A := MulAut.conjNormal g
  let w : ℕ → A := Nat.rec 1 (fun _ x => c * ρ x)
  have he (x : A) : (ρ x : G) * g = g * x := by
    change g * (x:G) * g⁻¹ * g = _
    rw [inv_mul_cancel_right]
  have hw (n : ℕ) : (w n).val * g^n = ((c:G)*g)^n := by
    induction n with
    | zero => simp [w]
    | succ n ih =>
      rw [pow_succ', pow_succ' _ n, ← ih]
      change (c:G) * (ρ (w n) : G) * (g * g ^ n) = _
      rw [← mul_assoc, mul_assoc (c:G), he, mul_assoc, mul_assoc, mul_assoc]
  have hwm : w m = 1 := by
    apply Subtype.ext
    simpa only [hg,hc,mul_one,Subgroup.coe_one] using hw m
  let P : ℕ → A := Nat.rec 1 (fun n x => x * w n)
  have hP (n : ℕ) : c ^ n * ρ (P n) = P n * w n := by
    induction n with
    | zero => simp [P,w]
    | succ n ih =>
      change c ^ (n+1) * ρ (P n * w n) = P n * w n * (c * ρ (w n))
      rw [pow_succ,map_mul,← ih]
      ac_rfl
  have h : P m * a = (a * c ^ m) * ρ (P m) := by
    rw [mul_assoc, hP, hwm, mul_one, mul_comm]
  symm
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  refine isConj_iff.mpr ⟨(P m).val, ?_⟩
  apply mul_inv_eq_iff_eq_mul.mpr
  rw [← mul_assoc, ← Subgroup.coe_mul, h, Subgroup.coe_mul, mul_assoc, he, mul_assoc]
end HolomorphicExpanding
