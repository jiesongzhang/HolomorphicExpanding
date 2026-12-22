import HolomorphicExpanding.HallBasic
import HolomorphicExpanding.PolyIdentity
import Mathlib.Topology.Order.Compact

/-!
# The real polynomial group associated to Hall coordinates

Group identities and vanishing iterated commutators extend from the integral
grid by polynomial identities. Triangular translations reduce each coordinate
into the unit interval while preserving all coordinates already reduced.
-/

noncomputable section
namespace HolomorphicExpanding
namespace Hall
open Subgroup
open scoped commutatorElement
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M I J : Type} [Group M] {e : M ≃ (I → ℤ)}

private def VPol (f : (J → ℝ) → I → ℝ) : Prop := ∀ i, Pol (fun x => f x i)

private theorem VPol.ident : VPol (fun x : I → ℝ => x) := fun i => Pol.coord i
private theorem VPol.const (c : I → ℝ) : VPol (fun _ : J → ℝ => c) := fun i => Pol.const (c i)

omit [Group M] in
/-- Every identity between polynomial maps holds as soon as it holds at all
lattice elements in the Hall coordinates. -/
private theorem vext [Finite I] (e : M ≃ (I → ℤ))
    {f g : (I → ℝ) → J → ℝ} (hf : VPol f) (hg : VPol g)
    (he : ∀ a, f (icast (e a)) = g (icast (e a))) (x : I → ℝ) : f x = g x := by
  funext i
  refine congrFun ((hf i).extInt (hg i) ?_) x
  intro z
  simpa only [e.apply_symm_apply] using congrFun (he (e.symm z)) i

private theorem operations (h : Hall e) :
    ∃ (m : (I → ℝ) → (I → ℝ) → I → ℝ) (v : (I → ℝ) → I → ℝ),
      (∀ {J : Type} {f g : (J → ℝ) → I → ℝ}, VPol f → VPol g →
        VPol (fun x => m (f x) (g x))) ∧
      (∀ {J : Type} {f : (J → ℝ) → I → ℝ}, VPol f → VPol (fun x => v (f x))) ∧
      (∀ a b, m (icast (e a)) (icast (e b)) = icast (e (a * b))) ∧
      ∀ a, v (icast (e a)) = icast (e a⁻¹) := by
  have fam {J : Type} (i : I → J) : Family e (fun x : J → ℤ => e.symm (fun k => x (i k))) :=
    fun k => ⟨_, .coord (i k), fun x => by simp [icast]⟩
  have hm := h.mul (fam (J := I ⊕ I) Sum.inl) (fam Sum.inr)
  have hv := h.inv (fam id)
  unfold Family IPol at hm hv
  choose m hm em using hm
  choose v hv ev using hv
  refine ⟨fun x y i => m i (Sum.elim x y), fun x i => v i x, ?_, ?_, ?_, ?_⟩
  · intro J f g hf hg i
    apply (hm i).comp (u := fun x => Sum.elim (f x) (g x))
    rintro (k | k)
    · exact hf k
    · exact hg k
  · intro J f hf i
    exact (hv i).comp (u := f) hf
  · intro a b
    funext i
    have hp : icast (Sum.elim (e a) (e b)) = Sum.elim (icast (e a)) (icast (e b)) := by
      funext j
      cases j <;> rfl
    simpa only [hp, Sum.elim_inl, Sum.elim_inr, e.symm_apply_apply] using!
      em i (Sum.elim (e a) (e b))
  · intro a
    funext i
    simpa only [id_eq, e.symm_apply_apply] using! ev i (e a)

@[instance_reducible] private def mkGroup {X : Type} (m : X → X → X) (v : X → X) (o : X)
    (ha : ∀ x y z, m (m x y) z = m x (m y z)) (hl : ∀ x, m o x = x)
    (hr : ∀ x, m x o = x) (hi : ∀ x, m (v x) x = o) : Group X where
  one := o
  mul := m
  inv := v
  mul_assoc := ha
  one_mul := hl
  mul_one := hr
  inv_mul_cancel := hi

private theorem model [Finite I] (h : Hall e) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (E : G ≃ₜ (I → ℝ)) (j : M →* G),
      (∀ x, E (j x) = icast (e x)) ∧
      (∀ {J : Type} {f g : (J → ℝ) → G}, VPol (fun x => E (f x)) → VPol (fun x => E (g x)) →
        VPol (fun x => E (f x * g x))) ∧
      (∀ {J : Type} {f : (J → ℝ) → G}, VPol (fun x => E (f x)) →
        VPol (fun x => E (f x)⁻¹)) := by
  obtain ⟨m,v,hm,hv,em,ev⟩ := operations h
  let j (a : M) := icast (e a)
  have assoc (x y z : I → ℝ) : m (m x y) z = m x (m y z) := by
    refine vext e (hm (hm .ident (.const y)) (.const z))
      (hm .ident (.const (m y z))) (fun a => ?_) x
    refine vext e (hm (hm (.const (j a)) .ident) (.const z))
      (hm (.const (j a)) (hm .ident (.const z))) (fun b => ?_) y
    refine vext e (hm (.const (m (j a) (j b))) .ident)
      (hm (.const (j a)) (hm (.const (j b)) .ident)) (fun c => ?_) z
    simp only [j, em, mul_assoc]
  have one_mul (x : I → ℝ) : m (j 1) x = x := by
    refine vext e (hm (.const (j 1)) .ident) .ident (fun a => ?_) x
    simp only [j, em, one_mul]
  have mul_one (x : I → ℝ) : m x (j 1) = x := by
    refine vext e (hm .ident (.const (j 1))) .ident (fun a => ?_) x
    simp only [j, em, mul_one]
  have inv_mul_cancel (x : I → ℝ) : m (v x) x = j 1 := by
    refine vext e (hm (hv .ident) .ident) (.const (j 1)) (fun a => ?_) x
    simp only [j, ev, em, inv_mul_cancel]
  let grp := mkGroup m v (j 1) assoc one_mul mul_one inv_mul_cancel
  refine ⟨I → ℝ, grp, inferInstance, Homeomorph.refl _, MonoidHom.mk' j
    (fun x y => (em x y).symm), fun _ => rfl, ?_, ?_⟩
  · intro J f g hf hg
    exact hm (f := f) (g := g) hf hg
  · intro J f hf
    exact hv (f := f) hf

variable [Finite I] {G : Type} [Group G] [TopologicalSpace G]
  (E : G ≃ₜ (I → ℝ)) (j : M →* G) (hj : ∀ x, E (j x) = icast (e x))
  (hm : ∀ {J : Type} {f g : (J → ℝ) → G}, VPol (fun x => E (f x)) →
    VPol (fun x => E (g x)) → VPol (fun x => E (f x * g x)))
  (hv : ∀ {J : Type} {f : (J → ℝ) → G}, VPol (fun x => E (f x)) →
    VPol (fun x => E (f x)⁻¹))

include hj hm hv in
private theorem nilpotent [Group.IsNilpotent M] : Group.IsNilpotent G := by
  have step (n : ℕ) : ∀ {J : Type} [Finite J] (f : (J → ℝ) → G) (u : (J → ℤ) → M),
      VPol (fun x => E (f x)) → (∀ a, f (icast a) = j (u a)) →
      (∀ a, u a ∈ upperCentralSeries M n) → ∀ x, f x ∈ upperCentralSeries G n := by
    induction n with
    | zero =>
      intro J _ f u hf he hu x
      simp only [upperCentralSeries_zero, mem_bot] at hu ⊢
      apply E.injective
      funext i
      refine congrFun ((hf i).extInt (.const (E 1 i)) ?_) x
      intro a
      simp only [he, hu, map_one]
    | succ n ih =>
      intro J _ f u hf he hu x
      apply mem_upperCentralSeries_succ_iff.mpr
      intro y
      let b (w : J ⊕ I → ℝ) := f (fun k => w (.inl k))
      let c (w : J ⊕ I → ℝ) := E.symm (fun k => w (.inr k))
      have hb : VPol (fun w => E (b w)) := fun i =>
        (hf i).comp (u := fun (w : J ⊕ I → ℝ) k => w (.inl k)) (fun k => .coord (Sum.inl k))
      have hc : VPol (fun w => E (c w)) := by
        intro i
        simp only [c, Homeomorph.apply_symm_apply]
        exact .coord (Sum.inr i)
      have hbc : VPol (fun w => E ⁅b w, c w⁆) := by
        simp only [commutatorElement_def]
        exact hm (hm (hm hb hc) (hv hb)) (hv hc)
      let a (w : J ⊕ I → ℤ) := e.symm (fun k => w (.inr k))
      have hwe (w : J ⊕ I → ℤ) :
          ⁅b (icast w),c (icast w)⁆ = j ⁅u (fun k => w (.inl k)), a w⁆ := by
        have hcw : c (icast w) = j (a w) := by
          apply E.injective
          rw [hj]
          simp only [a,c,E.apply_symm_apply,e.apply_symm_apply]
          rfl
        have hbw : b (icast w) = j (u (fun k => w (.inl k))) := he _
        rw [hcw, hbw, commutatorElement_def, commutatorElement_def, map_mul, map_mul,
          map_mul, map_inv, map_inv]
      simpa only [b, c, Sum.elim_inl, Sum.elim_inr, Homeomorph.symm_apply_apply] using
        ih (fun w => ⁅b w, c w⁆) (fun w => ⁅u (fun k => w (.inl k)), a w⁆)
          hbc hwe (fun w => mem_upperCentralSeries_succ_iff.mp (hu _) _) (Sum.elim x (E y))
  obtain ⟨n,hn⟩ := Group.IsNilpotent.nilpotent' (G := M)
  refine ⟨n, eq_top_iff.mpr (fun y _ => ?_)⟩
  have hE : VPol (fun w => E (E.symm w)) := by
    simp only [Homeomorph.apply_symm_apply]
    exact .ident
  have hF (a : I → ℤ) : E.symm (icast a) = j (e.symm a) := by
    apply E.injective
    rw [E.apply_symm_apply, hj, e.apply_symm_apply]
  simpa only [Homeomorph.symm_apply_apply] using
    step n E.symm e.symm hE hF (fun _ => by simp [hn]) (E y)

include hj hm in
private theorem compact (h : Hall e) :
    ∃ K : Set G, IsCompact K ∧ ∀ x : G, ∃ a : M, j a * x ∈ K := by
  obtain ⟨r,hr,htr⟩ := h.triangular
  have hE : VPol (fun w => E (E.symm w)) := by
    simp only [Homeomorph.apply_symm_apply]
    exact .ident
  have hv (a : M) : VPol (fun x => E (j a * E.symm x)) :=
    hm (f := fun _ => j a) (g := E.symm) (.const _) hE
  have hF (a : I → ℤ) : E.symm (icast a) = j (e.symm a) := by
    apply E.injective
    rw [E.apply_symm_apply, hj, e.apply_symm_apply]
  have shift (i : I) (t : ℤ) : ∃ a : M, ∀ y : G, E (j a * y) i = t + E y i ∧
      ∀ k, r k < r i → E (j a * y) k = E y k := by
    obtain ⟨a,ha⟩ := htr i t
    refine ⟨a,fun y => ⟨?_, fun k hk => ?_⟩⟩
    · have he := (hv a i).extInt ((Pol.const (t : ℝ)).add (.coord i)) (fun z => by
        simp only [hF, ← map_mul, hj, icast, (ha _).1, Int.cast_add, e.apply_symm_apply])
      simpa only [E.symm_apply_apply] using congrFun he (E y)
    · have he := (hv a k).extInt (.coord k) (fun z => by
        simp only [hF, ← map_mul, hj, icast, (ha _).2 k hk, e.apply_symm_apply])
      simpa only [E.symm_apply_apply] using congrFun he (E y)
  let K := Set.Icc (fun _ : I => (0:ℝ)) (fun _ => 1)
  have hK : IsCompact K := isCompact_Icc
  refine ⟨E.symm '' K,hK.image E.symm.continuous,fun x => ?_⟩
  have reduce (n : ℕ) : ∃ a : M, ∀ i, r i < n → E (j a * x) i ∈ Set.Icc (0:ℝ) 1 := by
    induction n with
    | zero => exact ⟨1,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      by_cases h : ∃ i, r i = n
      · obtain ⟨i,rfl⟩ := h
        let u := E (j a * x) i
        obtain ⟨b,hb⟩ := shift i (-⌊u⌋)
        refine ⟨b*a,fun k hk => ?_⟩
        rw [map_mul j,mul_assoc]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hl|he
        · rw [(hb _).2 k hl]
          exact ha _ hl
        · obtain rfl := hr he
          rw [(hb _).1, Int.cast_neg, neg_add_eq_sub]
          exact ⟨sub_nonneg.mpr (Int.floor_le _),
            (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩
      · exact ⟨a, fun i hi => ha i ((Nat.le_of_lt_succ hi).lt_of_ne (fun e => h ⟨i,e⟩))⟩
  obtain ⟨n,hn⟩ := (Set.finite_range r).bddAbove
  obtain ⟨a,ha⟩ := reduce (n+1)
  have hb (i : I) := ha i (Nat.lt_succ_of_le (hn (Set.mem_range_self i)))
  exact ⟨a, E (j a * x), ⟨fun i => (hb i).1,fun i => (hb i).2⟩, E.symm_apply_apply _⟩

/-- The polynomial real group of a nilpotent group with Hall coordinates,
including its compact set of representatives for the lattice action. -/
theorem realize [Group.IsNilpotent M] (h : Hall e) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (E : G ≃ₜ (I → ℝ)) (j : M →* G),
      (∀ x, E (j x) = icast (e x)) ∧
      (∀ i, Pol (fun x : I ⊕ I → ℝ =>
        E (E.symm (fun k => x (.inl k)) * E.symm (fun k => x (.inr k))) i)) ∧
      (∀ i, Pol (fun x : I → ℝ => E ((E.symm x)⁻¹) i)) ∧ Group.IsNilpotent G ∧
      (∃ K : Set G, IsCompact K ∧ ∀ x : G, ∃ a : M, j a * x ∈ K) := by
  obtain ⟨G,grp,top,E,j,hj,hm,hv⟩ := h.model
  refine ⟨G,grp,top,E,j,hj,?_,?_,nilpotent E j hj hm hv,compact E j hj hm h⟩
  · apply hm (f := fun x : I ⊕ I → ℝ => E.symm (fun k => x (.inl k)))
      (g := fun x : I ⊕ I → ℝ => E.symm (fun k => x (.inr k)))
    · simp only [VPol, E.apply_symm_apply]
      exact fun i => .coord (Sum.inl i)
    · simp only [VPol, E.apply_symm_apply]
      exact fun i => .coord (Sum.inr i)
  · apply hv (f := E.symm)
    simp only [E.apply_symm_apply]
    exact .ident

end Hall
end HolomorphicExpanding
end
