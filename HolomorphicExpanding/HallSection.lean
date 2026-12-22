import HolomorphicExpanding.HallPower

/-!
# Polynomial sections for finite-index images

Continuous endomorphisms preserve rational powers by uniqueness of roots,
and hence preserve real powers by continuity. The Hall word description
then supplies both uniqueness on the lattice and a polynomial right inverse
for the extension of an endomorphism with finite-index image.
-/

noncomputable section
namespace HolomorphicExpanding.HallReal
open Function
set_option autoImplicit false

variable {I M G : Type} [Group G] [TopologicalSpace G]

namespace Power
variable {E : G ≃ₜ (I → ℝ)} (p : Power E)

theorem display (x : G) : Continuous (p.P x) := by
  have h := (p.poly (.const x) (.coord ())).continuous
  exact h.comp (continuous_pi fun _ => continuous_id)

theorem map (F : G →* G) (hF : Continuous F) (x : G) (t : ℝ) :
    F (p.P x t) = p.P (F x) t := by
  have : T2Space G := E.isEmbedding.t2Space
  apply congrFun (Rat.denseRange_cast.equalizer (hF.comp (p.display x)) (p.display (F x)) ?_) t
  funext q
  apply (p.roots q.den q.den_pos).1
  change F (p.P x (q : ℝ)) ^ q.den = p.P (F x) (q : ℝ) ^ q.den
  have hq : (q : ℝ) * q.den = q.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  rw [← map_pow, ← p.nat, ← p.nat, p.mul, p.mul, hq, p.integer, p.integer, map_zpow]

end Power

variable [Group M] [Finite I] (e : M ≃ (I → ℤ)) (h : Hall e) (E : G ≃ₜ (I → ℝ)) (j : M →* G)
  (hj : ∀ x, E (j x) = icast (e x)) (hm : PMul E) (p : Power E)

include h hj hm in
theorem generate (Q : ((I → ℝ) → G) → Prop)
    (h1 : Q (fun _ => 1))
    (hp : ∀ (g : M) (t : (I → ℝ) → ℝ), Pol t → Q (fun x => p.P (j g) (t x)))
    (hprod : ∀ u v, Q u → Q v → Q (fun x => u x * v x)) :
    Q E.symm := by
  let R (u : (I → ℤ) → M) :=
    ∃ v : (I → ℝ) → G, RP E v ∧ Q v ∧ ∀ z, v (icast z) = j (u z)
  have hR : R e.symm := by
    apply h.words R
    · exact ⟨fun _ => 1, RP.const 1, h1, fun _ => (map_one j).symm⟩
    · rintro g a ⟨t,ht,ht'⟩
      refine ⟨fun x => p.P (j g) (t x), p.poly (.const _) ht, hp g t ht, ?_⟩
      intro z
      simp only [ht',p.integer,map_zpow]
    · rintro u v ⟨a,ha,ha',ha''⟩ ⟨b,hb,hb',hb''⟩
      refine ⟨fun x => a x * b x, ha.mul hm hb, hprod _ _ ha' hb', ?_⟩
      intro z
      simp only [ha'',hb'',map_mul]
    · intro i
      exact ⟨fun x => x i, .coord i, fun z => by simp only [icast,Equiv.apply_symm_apply]⟩
  obtain ⟨v,hv,hQ,hv'⟩ := hR
  have he : v = E.symm := funext (hv.ext RP.id (fun z => (hv' z).trans (grid e E j hj z).symm))
  exact he ▸ hQ

include h hj hm p in
theorem unique (A B : G ≃* G) (hA : Continuous A) (hB : Continuous B)
    (he : ∀ x, A (j x) = B (j x)) : A = B := by
  have hu := generate e h E j hj hm p (fun u => ∀ x, A (u x) = B (u x))
    (fun _ => by rw [map_one, map_one])
    (fun g t _ x => by
      change A.toMonoidHom _ = B.toMonoidHom _
      rw [p.map _ hA, p.map _ hB]
      exact congrArg (fun a => p.P a (t x)) (he g))
    (fun u v hu hv x => by rw [map_mul, map_mul, hu x, hv x])
  exact MulEquiv.ext fun x => by simpa only [Homeomorph.symm_apply_apply] using hu (E x)

include h hj hm p in
theorem section_of_finiteIndex (φ : M →* M) (hφ : φ.range.FiniteIndex)
    (F : G →* G) (hF : Continuous F) (hFj : ∀ g, F (j g) = j (φ g)) :
    ∃ v : (I → ℝ) → G, RP E v ∧ ∀ x, F (v x) = E.symm x := by
  apply generate e h E j hj hm p (fun u => ∃ v, RP E v ∧ ∀ x, F (v x) = u x)
  · exact ⟨fun _ => 1, .const _, fun _ => map_one F⟩
  · intro g t ht
    obtain ⟨n,hn,_,a,ha⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hφ.index_ne_zero g
    obtain ⟨b,hb⟩ := (p.roots n hn).2 (j a)
    have hFb : F b = j g := by
      apply (p.roots n hn).1
      change (F b) ^ n = (j g) ^ n
      rw [← map_pow,show b ^ n = j a from hb,hFj,ha,map_pow]
    refine ⟨fun x => p.P b (t x), p.poly (.const b) ht, fun x => ?_⟩
    rw [p.map _ hF, hFb]
  · rintro u v ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    exact ⟨fun x => a x * b x, ha.mul hm hb, fun x => by rw [map_mul, ha', hb']⟩

end HolomorphicExpanding.HallReal
end
