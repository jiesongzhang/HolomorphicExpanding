import HolomorphicExpanding.HallBasic
import Mathlib.Tactic.Group

/-!
# Coordinates for extensions by the infinite cyclic group

With a choice of lift of the positive generator we use the unique expression
`x = u * g ^ k` for `u` in the kernel. This order makes the kernel component
of a right partial product evolve by right multiplication by a known family.
-/

noncomputable section
namespace HolomorphicExpanding.CyclicCoordinates

set_option autoImplicit false
variable {M I : Type} [Group M] (p : M →* Multiplicative ℤ) (g : M)

def head (x : M) : ℤ := (p x).toAdd

@[simp] theorem head_one : head p 1 = 0 := by simp [head]

theorem head_mul (x y : M) : head p (x*y) = head p x + head p y := by
  simp [head]

theorem head_inv (x : M) : head p x⁻¹ = -head p x := by simp [head]

@[simp] theorem head_ker (u : p.ker) : head p u = 0 := by
  simp [head, MonoidHom.mem_ker.mp u.property]

variable (hg : p g = Multiplicative.ofAdd 1)

include hg in
theorem head_pow (k : ℤ) : head p (g ^ k) = k := by
  simp [head, hg]

def tail (hg : p g = Multiplicative.ofAdd 1) (x : M) : p.ker :=
  ⟨x * (g ^ head p x)⁻¹, by
    apply MonoidHom.mem_ker.mpr
    apply Multiplicative.toAdd.injective
    change head p _ = 0
    rw [head_mul, head_inv, head_pow p g hg, add_neg_cancel]⟩

theorem join_split (x : M) : (tail p g hg x : M) * g ^ head p x = x := by
  simp [tail]

theorem tail_join (u : p.ker) (k : ℤ) : tail p g hg ((u : M) * g ^ k) = u := by
  apply Subtype.ext
  simp [tail, head_mul, head_pow p g hg]

@[simp] theorem tail_one : tail p g hg 1 = 1 := by
  apply Subtype.ext
  simp [tail]

@[simp] theorem tail_ker (u : p.ker) : tail p g hg (u : M) = u := by
  apply Subtype.ext
  simp [tail]

theorem tail_mul (x y : M) :
    tail p g hg (x*y) =
      tail p g hg x * MulAut.conjNormal (g ^ head p x) (tail p g hg y) := by
  apply Subtype.ext
  simp only [tail, Subgroup.coe_mul, MulAut.conjNormal_apply, head_mul, zpow_add]
  group

theorem tail_inv (x : M) :
    tail p g hg x⁻¹ =
      MulAut.conjNormal (g ^ (-head p x)) (tail p g hg x)⁻¹ := by
  apply Subtype.ext
  simp only [tail, Subgroup.coe_inv, MulAut.conjNormal_apply, head_inv, zpow_neg]
  group

def coord (e : p.ker ≃ (I → ℤ)) : M ≃ (Option I → ℤ) where
  toFun x := stepArg (head p x) (e (tail p g hg x))
  invFun a := (e.symm (fun i => a (some i)) : M) * g ^ (a none)
  left_inv x := by
    change (e.symm (e _) : M) * g ^ head p x = x
    rw [Equiv.symm_apply_apply, join_split]
  right_inv a := by
    funext i
    cases i with
    | none => simp [stepArg, head_mul, head_pow p g hg]
    | some i => simp [stepArg, tail_join]

variable (e : p.ker ≃ (I → ℤ))

@[simp] theorem coord_none (x : M) : coord p g hg e x none = head p x := rfl
@[simp] theorem coord_some (x : M) (i : I) :
    coord p g hg e x (some i) = e (tail p g hg x) i := rfl

theorem family_iff {J : Type} {u : (J → ℤ) → M} :
    Family (coord p g hg e) u ↔
      IPol (fun x => head p (u x)) ∧ Family e (fun x => tail p g hg (u x)) := by
  constructor
  · exact fun h => ⟨h none, fun i => h (some i)⟩
  · rintro ⟨h, h'⟩ (_ | i)
    · exact h
    · exact h' i

end HolomorphicExpanding.CyclicCoordinates
