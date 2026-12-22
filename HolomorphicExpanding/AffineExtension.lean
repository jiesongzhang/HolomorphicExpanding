import HolomorphicExpanding.FiniteSplitting

/-!
# Extending a lattice action across a finite quotient

Let N be a finite-index normal subgroup of Γ with a map j to a uniquely
divisible nilpotent group G. Suppose conjugation by Γ on N extends to
automorphisms of G, with elements of N acting by the corresponding inner
automorphisms. We construct an affine action of Γ with finite linear part.
-/
noncomputable section
namespace HolomorphicExpanding
open Function Subgroup
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {Γ G : Type*} [Group Γ] [Group G]
variable (N : Subgroup Γ) [N.Normal] [N.FiniteIndex]
    (j : N →* G) (θ : Γ →* MulAut G)
    (hj : ∀ (g : Γ) (n : N), θ g (j n) = j (MulAut.conjNormal g n))
    (hi : ∀ n : N, θ n.val = MulAut.conj (j n))

include hj hi in
theorem extendTranslation [Group.IsNilpotent G] (hr : FiniteSplitting.Roots G) :
    ∃ T : Γ → G, (∀ n : N, T n.val = j n) ∧
      ∀ g h, T (g*h) = θ g (T h) * T g := by
  let π := QuotientGroup.mk' N
  choose r hr' using QuotientGroup.mk'_surjective N
  change ∀ x, π (r x) = x at hr'
  let d (g : Γ) : N := ⟨g * (r (π g))⁻¹, (QuotientGroup.eq_one_iff _).mp
    (show π _ = 1 by rw [map_mul,map_inv,hr',mul_inv_cancel])⟩
  let c (x y : Γ ⧸ N) : N := ⟨r x * r y * (r (x*y))⁻¹, (QuotientGroup.eq_one_iff _).mp
    (show π _ = 1 by rw [map_mul,map_mul,map_inv,hr',hr',hr',mul_inv_cancel])⟩
  let ρ (x : Γ ⧸ N) := θ (r x)
  have hρ (x y : Γ ⧸ N) (z : G) :
      ρ x (ρ y z) * j (c x y) = j (c x y) * ρ (x*y) z := by
    have h : r x * r y = (c x y).val * r (x*y) := (inv_mul_cancel_right _ _).symm
    unfold ρ
    rw [← MulAut.mul_apply, ← map_mul, h, map_mul, hi, MulAut.mul_apply, MulAut.conj_apply,
      inv_mul_cancel_right]
  have hc (x y z : Γ ⧸ N) :
      j (c x y) * j (c (x*y) z) = ρ x (j (c y z)) * j (c x (y*z)) := by
    unfold ρ
    rw [hj, ← map_mul, ← map_mul]
    apply congrArg j
    apply Subtype.ext
    simp only [c,Subgroup.coe_mul,MulAut.conjNormal_apply,mul_assoc x y z]
    group
  obtain ⟨b,hb⟩ := FiniteSplitting.trivialize hr ρ (fun x y => j (c x y)) hρ hc
  let T (g : Γ) := j (d g) * (b (π g))⁻¹
  have hd (g h : Γ) :
      d (g*h) = d g * MulAut.conjNormal (r (π g)) (d h) * c (π g) (π h) := by
    apply Subtype.ext
    simp only [d,c,Subgroup.coe_mul,MulAut.conjNormal_apply,map_mul]
    group
  have hT (g h : Γ) : T (g*h) = θ g (T h) * T g := by
    have hg : θ g = MulAut.conj (j (d g)) * ρ (π g) := by
      unfold ρ
      rw [← hi,← map_mul]
      exact congrArg θ (inv_mul_cancel_right _ _).symm
    unfold T
    rw [hd, map_mul j, map_mul j, ← hj, map_mul π, ← hb, hg, MulAut.mul_apply,
      MulAut.conj_apply, map_mul, map_inv]
    change j (d g) * ρ (π g) (j (d h)) * j (c (π g) (π h)) * _ = _
    group
  have h1 : T 1 = 1 := by
    have h := hT 1 1
    rw [one_mul,map_one,MulAut.one_apply] at h
    exact mul_eq_left.mp h.symm
  refine ⟨T,?_,hT⟩
  intro n
  have hπ : π n.val = 1 := (QuotientGroup.eq_one_iff _).mpr n.property
  have hd' : d n.val = n * d 1 := by
    apply Subtype.ext
    simp only [d,Subgroup.coe_mul,hπ,map_one,one_mul]
  unfold T at h1 ⊢
  rw [hd', map_mul, hπ, mul_assoc, ← map_one π, h1, mul_one]

include hi in
private theorem linearPart (T : Γ → G) (hT : ∀ n : N, T n.val = j n)
    (hT' : ∀ g h, T (g*h) = θ g (T h) * T g) :
    ∃ L : Γ →* MulAut G, (Set.range L).Finite ∧
      (∀ g z, θ g z * T g = T g * L g z) ∧ N ≤ L.ker := by
  let l (g : Γ) := MulAut.conj ((T g)⁻¹) * θ g
  have h1 : T 1 = 1 := by
    have h := hT' 1 1
    rw [one_mul,map_one,MulAut.one_apply] at h
    exact mul_eq_left.mp h.symm
  have hl (g : Γ) (z : G) : l g z = (T g)⁻¹ * θ g z * T g := by
    simp only [l,MulAut.mul_apply,MulAut.conj_apply,inv_inv]
  have hom (g h : Γ) : l (g*h) = l g * l h := by
    apply MulEquiv.ext
    intro z
    rw [hl,MulAut.mul_apply _ (l g) (l h),hl,hl,hT', map_mul θ, MulAut.mul_apply, map_mul,map_mul,map_inv]
    group
  have e : l 1 = 1 := by simp [l,h1]
  let L : Γ →* MulAut G := ⟨⟨l,e⟩,hom⟩
  have hker : N ≤ L.ker := by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    change MulAut.conj ((T g)⁻¹) * θ g = 1
    rw [hT ⟨g,hg⟩,hi ⟨g,hg⟩,map_inv,inv_mul_cancel]
  refine ⟨L,?_,?_,hker⟩
  · apply (Set.finite_range (QuotientGroup.lift N L hker)).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨QuotientGroup.mk' N x,rfl⟩
  · intro g z
    change _ = T g * l g z
    rw [hl,← mul_assoc,mul_inv_cancel_left]

include hj hi in
/-- Given the extensions of conjugation and of the endomorphism on the
lattice, the whole group admits a compatible affine action. The formulas
use right translations to exhibit continuity directly. -/
theorem affineExtension [Group.IsNilpotent G] (hr : FiniteSplitting.Roots G)
    (φ : Γ →* Γ) (hφ : N ≤ N.comap φ)
    (A : G ≃* G) (hA : ∀ n : N, A (j n) = j ⟨φ n.val, hφ n.property⟩)
    (hθ : ∀ (g : Γ) z, A (θ g z) = θ (φ g) (A z)) :
    ∃ (T : Γ → G) (L : Γ →* MulAut G) (b : G),
      (∀ n : N, T n.val = j n) ∧
      (∀ g h, T (g*h) = θ g (T h) * T g) ∧
      (Set.range L).Finite ∧
      (∀ g z, θ g z * T g = T g * L g z) ∧
      (∀ g z, A (θ g z * T g) * b = θ (φ g) (A z * b) * T (φ g)) := by
  obtain ⟨T,hT,hT'⟩ := extendTranslation N j θ hj hi hr
  obtain ⟨L,hfin,hL,hker⟩ := linearPart N j θ hi T hT hT'
  let π := QuotientGroup.mk' N
  let σ := QuotientGroup.lift N (L.comp φ) (show N ≤ (L.comp φ).ker from fun _ hg =>
    hker (hφ hg))
  have hσ (g : Γ) : σ (π g) = L (φ g) := rfl
  let d (g : Γ) := (A (T g))⁻¹ * T (φ g)
  have hd (g h : Γ) : d (g*h) = d g * L (φ g) (d h) := by
    calc
      _ = (A (T g))⁻¹ * (θ (φ g) (d h) * T (φ g)) := by
        unfold d
        rw [hT',map_mul φ,hT',map_mul A,hθ,map_mul,map_inv]
        group
      _ = _ := by rw [hL,← mul_assoc]
  have hdn (n : N) : d n.val = 1 := by
    unfold d
    rw [hT,hA,hT ⟨φ n.val,hφ n.property⟩,inv_mul_cancel]
  choose r hr' using QuotientGroup.mk'_surjective N
  change ∀ q, π (r q) = q at hr'
  let u (q : Γ ⧸ N) := d (r q)
  have hu (g : Γ) : u (π g) = d g := by
    let n : N := ⟨g⁻¹ * r (π g), (QuotientGroup.eq_one_iff _).mp
      (show π _ = 1 by rw [map_mul,map_inv,hr',inv_mul_cancel])⟩
    have hn : r (π g) = g * n.val := (mul_inv_cancel_left _ _).symm
    unfold u
    rw [hn,hd,hdn,map_one,mul_one]
  have hu' (g h : Γ ⧸ N) : u (g*h) = u g * σ g (u h) := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective N h
    rw [← map_mul π,hu,hu,hu,hσ,hd]
  obtain ⟨b,hb⟩ := FiniteSplitting.oneCoboundary hr σ
    (by intro g h x; rw [map_mul,MulAut.mul_apply]) u hu'
  refine ⟨T,L,b,hT,hT',hfin,hL,fun g z => ?_⟩
  have h := hb (π g)
  rw [hu,hσ] at h
  have he : θ (φ g) b * T (φ g) = A (T g) * b := by
    rw [hL]
    apply (inv_mul_eq_iff_eq_mul).mp
    rw [← mul_assoc]
    exact h
  rw [map_mul A,hθ,map_mul, mul_assoc, mul_assoc, he]

end HolomorphicExpanding
end
