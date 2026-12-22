import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifting a self-covering to a homeomorphism

A lift of a self-covering to a simply connected covering space is invertible.
The inverse comes from lifting the projection twice, first through the base
self-covering, then through the original covering.
-/

namespace HolomorphicExpanding
open Function
set_option autoImplicit false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  {p : Y → X} {f : X → X}

/-- A continuous lift of a self-covering is automatically a homeomorphism. -/
theorem covering_lift_isHomeomorph (hp : IsCoveringMap p) (hf : IsCoveringMap f)
    {F : Y → Y} (hF : Continuous F) (he : ∀ x, p (F x) = f (p x)) :
    IsHomeomorph F := by
  obtain ⟨a⟩ := (inferInstance : Nonempty Y)
  let P : C(Y, X) := ⟨p, hp.continuous⟩
  obtain ⟨q, ⟨hq, hfq⟩, _⟩ := hf.existsUnique_continuousMap_lifts P (F a) (p a) (he a).symm
  obtain ⟨v, ⟨hv, hpv⟩, _⟩ := hp.existsUnique_continuousMap_lifts q (F a) a hq.symm
  have hqF : q ∘ F = p := by
    apply hf.eq_of_comp_eq (q.continuous.comp hF) hp.continuous _ a hq
    funext y
    exact (congrFun hfq (F y)).trans (he y)
  have hvF : (v : Y → Y) ∘ F = id := by
    apply hp.eq_of_comp_eq (v.continuous.comp hF) continuous_id _ a hv
    rw [← comp_assoc, hpv]
    exact hqF
  have hFv : F ∘ v = id := by
    apply hp.eq_of_comp_eq (hF.comp v.continuous) continuous_id _ (F a) (congrArg F hv)
    funext y
    exact (he (v y)).trans ((congrArg f (congrFun hpv y)).trans (congrFun hfq y))
  let e : Y ≃ₜ Y := {
    toFun := F
    invFun := v
    left_inv := fun y => congrFun hvF y
    right_inv := fun y => congrFun hFv y
    continuous_toFun := hF
    continuous_invFun := v.continuous }
  exact e.isHomeomorph

/-- A homeomorphic lift with a prescribed image for one point. -/
theorem covering_lift_homeomorph_at (hp : IsCoveringMap p) (hf : IsCoveringMap f)
    (x y : Y) (h : p y = f (p x)) :
    ∃ F : Y ≃ₜ Y, F x = y ∧ ∀ z, p (F z) = f (p z) := by
  let q : C(Y, X) := ⟨f ∘ p, hf.continuous.comp hp.continuous⟩
  obtain ⟨u, ⟨hu, hpu⟩, _⟩ := hp.existsUnique_continuousMap_lifts q x y h
  have H : IsHomeomorph (u : Y → Y) :=
    covering_lift_isHomeomorph hp hf u.continuous (fun z => congrFun hpu z)
  exact ⟨H.homeomorph, hu, fun z => congrFun hpu z⟩

/-- Every self-covering lifts to a homeomorphism of the universal cover. -/
theorem covering_lift_homeomorph (hp : IsCoveringMap p) (hs : Surjective p)
    (hf : IsCoveringMap f) : ∃ F : Y ≃ₜ Y, ∀ z, p (F z) = f (p z) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨y, hy⟩ := hs (f (p x))
  obtain ⟨F, _, hF⟩ := covering_lift_homeomorph_at hp hf x y hy
  exact ⟨F, hF⟩

end HolomorphicExpanding
