import HolomorphicExpanding.HallBasic
import HolomorphicExpanding.PolyIdentity
import HolomorphicExpanding.FiniteSplitting
import Mathlib.GroupTheory.Index

/-!
# Polynomial maps in a global coordinate chart

The coordinate chart identifies the lattice with the integer grid. Polynomial
families admit a unique extension. Equality of two polynomial maps can be
checked in integer coordinates, even for noncommutative group operations.
-/

noncomputable section
namespace HolomorphicExpanding.HallReal
open Function
open scoped ContDiff
set_option autoImplicit false

variable {I J K M G : Type} [TopologicalSpace G] {E : G ≃ₜ (I → ℝ)}

def RP (E : G ≃ₜ (I → ℝ)) (u : (J → ℝ) → G) : Prop :=
  ∀ i, Pol (fun x => E (u x) i)

def PMul [Group G] (E : G ≃ₜ (I → ℝ)) : Prop :=
  ∀ i, Pol (fun x : I ⊕ I → ℝ => E (E.symm (fun k => x (.inl k)) *
    E.symm (fun k => x (.inr k))) i)

namespace RP
variable {u v : (J → ℝ) → G}

theorem const (g : G) : RP E (fun _ : J → ℝ => g) := fun i => .const (E g i)

theorem chart {a : (J → ℝ) → I → ℝ} (h : ∀ i, Pol (fun x => a x i)) :
    RP E (fun x => E.symm (a x)) := by
  intro i
  simpa only [Homeomorph.apply_symm_apply] using
    (show Pol (fun x => a x i) from h i)

theorem id : RP E E.symm :=
  chart (a := fun x => x) Pol.coord

theorem comp (hu : RP E u) {a : (K → ℝ) → J → ℝ} (h : ∀ i, Pol (fun x => a x i)) :
    RP E (fun x => u (a x)) := fun i => (hu i).comp h

theorem subst {F : G → G} (h : RP E (fun x => F (E.symm x))) (hu : RP E u) :
    RP E (fun x => F (u x)) := by
  simpa only [Homeomorph.symm_apply_apply] using h.comp (a := fun x => E (u x)) hu

theorem mul [Group G] (hm : PMul E) (hu : RP E u) (hv : RP E v) :
    RP E (fun x => u x * v x) := by
  intro i
  let a (x : J → ℝ) := Sum.elim (E (u x)) (E (v x))
  have ha : ∀ i, Pol (fun x => a x i) := by
    rintro (k | k)
    · exact hu k
    · exact hv k
  simpa only [a, Sum.elim_inl, Sum.elim_inr, Homeomorph.symm_apply_apply] using
    (hm i).comp ha

theorem smooth [Fintype I] [Fintype J] (hu : RP E u) :
    ContDiff ℝ ∞ (fun x => E (u x)) :=
  contDiff_pi.mpr (fun i => (hu i).smooth)

theorem continuous [Finite J] (hu : RP E u) : Continuous u := by
  let _ := Fintype.ofFinite J
  have h : Continuous (fun x => E (u x)) :=
    continuous_pi (fun i => (hu i).smooth.continuous)
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using E.symm.continuous.comp h

theorem ext [Finite J] (hu : RP E u) (hv : RP E v)
    (h : ∀ z : J → ℤ, u (icast z) = v (icast z)) : ∀ x, u x = v x := by
  intro x
  apply E.injective
  funext i
  exact congrFun ((hu i).extInt (hv i) (fun z => congrArg (fun g => E g i) (h z))) x

end RP

variable [Group M] [Group G] (e : M ≃ (I → ℤ)) (E : G ≃ₜ (I → ℝ)) (j : M →* G)
  (hj : ∀ x, E (j x) = icast (e x))

include hj in
theorem grid (x : I → ℤ) : E.symm (icast x) = j (e.symm x) := by
  apply E.injective
  rw [hj, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply]

include hj in
theorem extend {u : (J → ℤ) → M} (hu : Family e u) :
    ∃ v : (J → ℝ) → G, RP E v ∧ ∀ x, v (icast x) = j (u x) := by
  choose p hp hp' using hu
  refine ⟨fun x => E.symm (fun i => p i x), RP.chart hp, ?_⟩
  intro x
  apply E.injective
  rw [Homeomorph.apply_symm_apply,hj]
  exact funext fun i => hp' i x

variable [Finite I] (hm : PMul E)

include hj hm in
theorem endomorphism (φ : M →* M) (hφ : Family e (fun x => φ (e.symm x))) :
    ∃ F : G →* G, RP E (fun x => F (E.symm x)) ∧ ∀ x, F (j x) = j (φ x) := by
  obtain ⟨v,hv,hv'⟩ := extend e E j hj hφ
  let f (g : G) := v (E g)
  have hf : RP E (fun x => f (E.symm x)) := by
    simpa only [f, Homeomorph.apply_symm_apply] using hv
  have hfj (x : M) : f (j x) = j (φ x) := by
    simp only [f,hj,hv',Equiv.symm_apply_apply]
  have hf1 : f 1 = 1 := by simpa using hfj 1
  have hfm (x y : G) : f (x * y) = f x * f y := by
    let a (z : I ⊕ I → ℝ) := E.symm (fun i => z (.inl i))
    let b (z : I ⊕ I → ℝ) := E.symm (fun i => z (.inr i))
    have ha : RP E a := RP.chart (fun i => Pol.coord (Sum.inl i : I ⊕ I))
    have hb : RP E b := RP.chart (fun i => Pol.coord (Sum.inr i : I ⊕ I))
    have he := (hf.subst (ha.mul hm hb)).ext ((hf.subst ha).mul hm (hf.subst hb))
    have hz (z : I ⊕ I → ℤ) : f (a (icast z) * b (icast z)) =
        f (a (icast z)) * f (b (icast z)) := by
      have h1 : a (icast z) = j (e.symm (fun i => z (.inl i))) := grid e E j hj _
      have h2 : b (icast z) = j (e.symm (fun i => z (.inr i))) := grid e E j hj _
      rw [h1,h2,← map_mul,hfj,hfj,hfj,map_mul,map_mul]
    simpa only [a,b,Sum.elim_inl,Sum.elim_inr,Homeomorph.symm_apply_apply] using
      he hz (Sum.elim (E x) (E y))
  exact ⟨⟨⟨f,hf1⟩,hfm⟩, hf, hfj⟩

end HolomorphicExpanding.HallReal
end
