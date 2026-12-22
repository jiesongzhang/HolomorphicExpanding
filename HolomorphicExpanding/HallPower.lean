import HolomorphicExpanding.HallPoly

/-!
# Real powers in Hall coordinates

Interpolating the power word produces a real polynomial in the base point
and the exponent. The integer power identities hold on the whole grid and
hence extend to real exponents.
-/

noncomputable section
namespace HolomorphicExpanding.HallReal
open Function
set_option autoImplicit false

variable {I J M G : Type} [Group G] [TopologicalSpace G]

structure Power (E : G ≃ₜ (I → ℝ)) where
  P : G → ℝ → G
  poly : ∀ {J : Type} {u : (J → ℝ) → G} {t : (J → ℝ) → ℝ},
    RP E u → Pol t → RP E (fun x => P (u x) (t x))
  integer : ∀ x : G, ∀ n : ℤ, P x (n : ℝ) = x ^ n

section
variable [Group M] (e : M ≃ (I → ℤ)) (E : G ≃ₜ (I → ℝ)) (j : M →* G)
  (hj : ∀ x, E (j x) = icast (e x)) [Finite I] (hm : PMul E)

include hj hm in
theorem interpolate (hpow : Family e (fun x : Option I → ℤ =>
    (e.symm (fun i => x (some i))) ^ x none)) : Nonempty (Power E) := by
  obtain ⟨q,hq,hq'⟩ := extend e E j hj hpow
  let P (g : G) (t : ℝ) := q (stepArg t (E g))
  have hp {J : Type} {u : (J → ℝ) → G} {t : (J → ℝ) → ℝ}
      (hu : RP E u) (ht : Pol t) : RP E (fun x => P (u x) (t x)) := by
    apply hq.comp (a := fun x => stepArg (t x) (E (u x)))
    rintro (_ | i)
    · exact ht
    · exact hu i
  have hgrid (g : M) (n : ℤ) : P (j g) n = (j g) ^ n := by
    have hs : stepArg (n : ℝ) (E (j g)) = icast (stepArg n (e g)) := by
      rw [hj]
      funext i
      cases i <;> rfl
    unfold P
    rw [hs,hq']
    change j (e.symm (e g) ^ n) = _
    rw [Equiv.symm_apply_apply,map_zpow]
  have hzero (g : G) : P g (0 : ℝ) = 1 := by
    have hz := (hp RP.id (.const 0)).ext (.const 1)
    have he (z : I → ℤ) : P (E.symm (icast z)) 0 = 1 := by
      rw [grid e E j hj]
      simpa using hgrid (e.symm z) 0
    simpa using hz he (E g)
  have hstep (g : G) (n : ℤ) : P g ((n + 1 : ℤ) : ℝ) = P g n * g := by
    have hs := (hp RP.id (.const ((n + 1 : ℤ) : ℝ))).ext
      ((hp RP.id (.const (n : ℝ))).mul hm RP.id)
    have he (z : I → ℤ) : P (E.symm (icast z)) ((n + 1 : ℤ) : ℝ) =
        P (E.symm (icast z)) n * E.symm (icast z) := by
      rw [grid e E j hj, hgrid, hgrid, zpow_add, zpow_one]
    simpa using hs he (E g)
  refine ⟨P,hp,?_⟩
  intro g n
  induction n using Int.induction_on with
  | zero => simp [hzero]
  | succ n ih => rw [hstep,ih,zpow_add,zpow_one]
  | pred n ih =>
    apply mul_right_cancel (b := g)
    have h := hstep g (-(n : ℤ) - 1)
    rw [sub_add_cancel,ih] at h
    rw [← h,← zpow_add_one,sub_add_cancel]

end

namespace Power
variable {E : G ≃ₜ (I → ℝ)} (p : Power E)

theorem nat (x : G) (n : ℕ) : p.P x (n : ℝ) = x ^ n := by
  simpa using p.integer x (n : ℤ)

theorem one (x : G) : p.P x 1 = x := by simpa using p.nat x 1

theorem zero (x : G) : p.P x 0 = 1 := by simpa using p.nat x 0

theorem mul (x : G) (t s : ℝ) : p.P (p.P x t) s = p.P x (t * s) := by
  have ht := Pol.coord false
  have hs := Pol.coord true
  have he := (p.poly (p.poly (.const x) ht) hs).ext (p.poly (.const x) (ht.mul hs))
  have hz (z : Bool → ℤ) : p.P (p.P x (z false : ℝ)) (z true) =
      p.P x ((z false : ℝ) * z true) := by
    rw [← Int.cast_mul,p.integer,p.integer,p.integer,zpow_mul]
  exact he hz (fun b => if b then s else t)

include p in
theorem roots : FiniteSplitting.Roots G := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let f (x : G) := p.P x (n : ℝ)⁻¹
  have hl : LeftInverse f (fun x : G => x ^ n) := by
    intro x
    change p.P (x ^ n) _ = _
    rw [← p.nat,p.mul,mul_inv_cancel₀ hn',p.one]
  have hr : RightInverse f (fun x : G => x ^ n) := by
    intro x
    change (p.P x _) ^ n = _
    rw [← p.nat,p.mul,inv_mul_cancel₀ hn',p.one]
  exact ⟨hl.injective, hr.surjective⟩

include p in
theorem powers (K : Set G) (hK : IsCompact K) (x : G)
    (hx : ∀ n : ℕ, x ^ n ∈ K) : x = 1 := by
  apply E.injective
  funext i
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    (((continuous_apply i).comp E.continuous).continuousOn)
  have hp := (p.poly (.const x) (.coord ()) i)
  have hb : ∃ B : ℝ, ∀ n : ℕ, |E (p.P x (n : ℝ)) i| ≤ B := by
    exact ⟨B, fun n => by simpa [p.nat, Real.norm_eq_abs] using hB _ (hx n)⟩
  simpa only [p.one,p.zero] using hp.constant_of_bounded_int hb

end Power
end HolomorphicExpanding.HallReal
end
