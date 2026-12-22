import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.Group

/-!
# Finite extensions with uniquely divisible nilpotent kernel

A homomorphism onto a finite group admits a section if its kernel is
uniquely divisible and nilpotent. Two lifts from a finite group with the
same projection are conjugate by an element of the kernel. The proofs
reduce modulo the center and average the remaining central defects.
-/
noncomputable section
namespace HolomorphicExpanding
open Function Subgroup
open scoped IsMulCommutative
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace FiniteSplitting
variable {N : Type*} [Group N]

/-- The power maps of this group are bijective in all positive degrees. -/
def Roots (N : Type*) [Group N] : Prop :=
  ∀ n : ℕ, 0 < n → Bijective (fun x : N => x ^ n)

private theorem root_central (hr : Roots N) (n : ℕ) (hn : 0 < n)
    (x : N) (hx : x^n ∈ center N) : x ∈ center N := by
  refine mem_center_iff.mpr fun g => ?_
  apply mul_inv_eq_iff_eq_mul.mp
  apply (hr n hn).1
  change (g * x * g⁻¹) ^ n = x ^ n
  change (MulAut.conj g x) ^ n = x ^ n
  rw [← map_pow,MulAut.conj_apply,mem_center_iff.mp hx g,mul_inv_cancel_right]

theorem roots_center (hr : Roots N) : Roots (center N) := by
  intro n hn
  constructor
  · intro x y he
    exact Subtype.ext ((hr n hn).1 (congrArg Subtype.val he))
  · intro x
    obtain ⟨y,hy⟩ := (hr n hn).2 x.val
    change y^n = x.val at hy
    exact ⟨⟨y,root_central hr n hn y (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩

theorem roots_quotient (hr : Roots N) : Roots (N ⧸ center N) := by
  intro n hn
  let π := QuotientGroup.mk' (center N)
  have hs := QuotientGroup.mk'_surjective (center N)
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := hs x
    obtain ⟨b,rfl⟩ := hs y
    change (π a) ^ n = (π b) ^ n at he
    rw [← map_pow,← map_pow] at he
    have hc : (a^n)⁻¹ * b^n ∈ center N := QuotientGroup.eq.mp he
    obtain ⟨z,hz⟩ := (hr n hn).2 ((a^n)⁻¹ * b^n)
    change z^n = _ at hz
    have hzc := root_central hr n hn z (hz.symm ▸ hc)
    have haz : a * z = b := by
      apply (hr n hn).1
      change (a * z)^n = b^n
      have hcom : Commute a z := mem_center_iff.mp hzc a
      rw [hcom.mul_pow,hz,mul_inv_cancel_left]
    rw [← haz,map_mul,show π z = 1 from (QuotientGroup.eq_one_iff _).mpr hzc,mul_one]
  · intro y
    obtain ⟨b,rfl⟩ := hs y
    obtain ⟨x,hx⟩ := (hr n hn).2 b
    exact ⟨π x, (map_pow π x n).symm.trans (congrArg π hx)⟩

private def modCenter (ρ : MulAut N) : MulAut (N ⧸ center N) :=
  QuotientGroup.congr _ _ ρ (Subgroup.map_center_eq ρ)

private theorem modCenter_apply (ρ : MulAut N) (x : N) :
    modCenter ρ (QuotientGroup.mk' (center N) x) = QuotientGroup.mk' (center N) (ρ x) :=
  QuotientGroup.congr_mk _ _ _ _ x

private def onCenter (ρ : MulAut N) : center N →* center N where
  toFun x := ⟨ρ x, by
    have h : ρ x ∈ (center N).map ρ.toMonoidHom := ⟨x,x.property,rfl⟩
    rwa [show (center N).map ρ.toMonoidHom = _ from Subgroup.map_center_eq ρ] at h⟩
  map_one' := Subtype.ext (map_one ρ)
  map_mul' x y := Subtype.ext (map_mul ρ x.val y.val)

variable {F : Type*} [Group F] [Finite F]

private theorem average_one (hr : Roots N) (ρ : F → MulAut N) (u : F → center N)
    (hu : ∀ g h, u (g*h) = u g * onCenter (ρ g) (u h)) :
    ∃ b : center N, ∀ g, u g * onCenter (ρ g) b = b := by
  let := Fintype.ofFinite F
  have he := roots_center hr (Fintype.card F) Fintype.card_pos
  obtain ⟨b,hb⟩ := he.2 (∏ x, u x)
  change b ^ Fintype.card F = _ at hb
  refine ⟨b, fun g => he.1 ?_⟩
  change (_ * _ : center N) ^ Fintype.card F = b ^ Fintype.card F
  rw [mul_pow,← map_pow,hb,map_prod]
  have hrp : (∏ _x : F, u g) = u g ^ Fintype.card F := by simp
  rw [← hrp,← Finset.prod_mul_distrib]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun x => (hu g x).symm

private theorem average_two (hr : Roots N) (ρ : F → MulAut N) (u : F → F → center N)
    (hu : ∀ g h k, u g h * u (g*h) k = onCenter (ρ g) (u h k) * u g (h*k)) :
    ∃ b : F → center N, ∀ g h, u g h * b (g*h) = onCenter (ρ g) (b h) * b g := by
  let := Fintype.ofFinite F
  have he := roots_center hr (Fintype.card F) Fintype.card_pos
  choose b hb using fun g => he.2 (∏ x, u g x)
  change ∀ g, b g ^ Fintype.card F = _ at hb
  refine ⟨b, fun g h => he.1 ?_⟩
  change (_ * _ : center N) ^ Fintype.card F = (_ * _ : center N) ^ Fintype.card F
  rw [mul_pow,mul_pow,← map_pow,hb,hb,hb,map_prod]
  have hrp : (∏ _x : F, u g h) = u g h ^ Fintype.card F := by simp
  have hperm : (∏ x, u g (h*x)) = ∏ x, u g x :=
    Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun _ => rfl
  rw [← hrp,← hperm,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ => hu g h x

/-- Every nonabelian one-cocycle of a finite group with coefficients in a
uniquely divisible nilpotent group is a coboundary. -/
theorem oneCoboundary [Group.IsNilpotent N] (hr : Roots N) (ρ : F → MulAut N)
    (hρ : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (z : F → N) (hz : ∀ g h, z (g*h) = z g * ρ g (z h)) :
    ∃ b : N, ∀ g, z g * ρ g b = b := by
  revert hr ρ z
  refine Group.nilpotent_center_quotient_ind
    (P := fun N _ _ => Roots N → ∀ ρ : F → MulAut N,
      (∀ g h x, ρ (g*h) x = ρ g (ρ h x)) →
      ∀ z : F → N, (∀ g h, z (g*h) = z g * ρ g (z h)) →
      ∃ b : N, ∀ g, z g * ρ g b = b) N ?_ ?_
  · intro N _ _ _ _ _ _ _
    exact ⟨1,fun _ => Subsingleton.elim _ _⟩
  · intro N _ _ ih hr ρ hρ z hz
    let π := QuotientGroup.mk' (center N)
    let σ (g : F) := modCenter (ρ g)
    have hσ (g : F) (x : N) : σ g (π x) = π (ρ g x) := modCenter_apply _ _
    have hσ' (g h : F) (x : N ⧸ center N) : σ (g*h) x = σ g (σ h x) := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (center N) x
      rw [hσ,hσ,hσ,hρ]
    obtain ⟨B,hB⟩ := ih (roots_quotient hr) σ hσ' (fun g => π (z g))
      (by intro g h; rw [hz,map_mul,hσ])
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (center N) B
    have cen (g : F) : b⁻¹ * (z g * ρ g b) ∈ center N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π _ = 1
      rw [map_mul, map_inv, map_mul, ← hσ, hB, inv_mul_cancel]
    let u : F → center N := fun g => ⟨_,cen g⟩
    have he (g : F) : b * (u g).val = z g * ρ g b := mul_inv_cancel_left _ _
    have hu (g h : F) : u (g*h) = u g * onCenter (ρ g) (u h) := by
      apply Subtype.ext
      apply mul_left_cancel (a := b)
      change b * (u (g*h)).val = b * ((u g).val * ρ g (u h).val)
      rw [he,← mul_assoc,he,hz,hρ,mul_assoc,mul_assoc,← map_mul,← map_mul,he]
    obtain ⟨w,hw⟩ := average_one hr ρ u hu
    refine ⟨b*w.val,fun g => ?_⟩
    rw [map_mul,← mul_assoc,← he,mul_assoc]
    exact congrArg (fun a : center N => b * a.val) (hw g)

omit [Finite F] in
private theorem twist_defect (ρ : F → MulAut N) (c : F → F → N)
    (hρ : ∀ g h x, ρ g (ρ h x) * c g h = c g h * ρ (g*h) x)
    (hc : ∀ g h k, c g h * c (g*h) k = ρ g (c h k) * c g (h*k))
    (b : F → N) (u : F → F → center N)
    (he : ∀ g h, (u g h).val = b g * ρ g (b h) * c g h * (b (g*h))⁻¹)
    (g h k : F) :
    u g h * u (g*h) k = onCenter (ρ g) (u h k) * u g (h*k) := by
  apply Subtype.ext
  change (u g h).val * (u (g*h) k).val = ρ g (u h k).val * (u g (h*k)).val
  have hz : ρ g (u h k).val * b g = b g * ρ g (u h k).val :=
    (mem_center_iff.mp (onCenter (ρ g) (u h k)).property _).symm
  calc
    _ = b g * ρ g (b h) * (c g h * ρ (g*h) (b k)) * c (g*h) k * (b (g*h*k))⁻¹ := by
      rw [he,he]
      group
    _ = b g * ρ g (b h) * ρ g (ρ h (b k)) * (c g h * c (g*h) k) * (b (g*h*k))⁻¹ := by
      rw [← hρ]
      simp only [mul_assoc]
    _ = b g * ρ g (u h k).val * ρ g (b (h*k)) * c g (h*k) * (b (g*(h*k)))⁻¹ := by
      rw [hc,he,map_mul,map_mul,map_mul,map_inv,mul_assoc g h k]
      group
    _ = _ := by
      rw [he g (h*k),← hz]
      simp only [mul_assoc]

/-- A twisted factor system with finite quotient and uniquely divisible
nilpotent kernel admits a change of section killing its factor set. -/
theorem trivialize [Group.IsNilpotent N] (hr : Roots N) (ρ : F → MulAut N) (c : F → F → N)
    (hρ : ∀ g h x, ρ g (ρ h x) * c g h = c g h * ρ (g*h) x)
    (hc : ∀ g h k, c g h * c (g*h) k = ρ g (c h k) * c g (h*k)) :
    ∃ b : F → N, ∀ g h, b g * ρ g (b h) * c g h = b (g*h) := by
  revert hr ρ c
  refine Group.nilpotent_center_quotient_ind
    (P := fun N _ _ => Roots N → ∀ (ρ : F → MulAut N) (c : F → F → N),
      (∀ g h x, ρ g (ρ h x) * c g h = c g h * ρ (g*h) x) →
      (∀ g h k, c g h * c (g*h) k = ρ g (c h k) * c g (h*k)) →
      ∃ b : F → N, ∀ g h, b g * ρ g (b h) * c g h = b (g*h)) N ?_ ?_
  · intro N _ _ _ _ _ _ _
    exact ⟨fun _ => 1,fun _ _ => Subsingleton.elim _ _⟩
  · intro N _ _ ih hr ρ c hρ hc
    let π := QuotientGroup.mk' (center N)
    let σ (g : F) := modCenter (ρ g)
    have hσ (g : F) (x : N) : σ g (π x) = π (ρ g x) := modCenter_apply _ _
    have hσ' (g h : F) (x : N ⧸ center N) :
        σ g (σ h x) * π (c g h) = π (c g h) * σ (g*h) x := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (center N) x
      rw [hσ,hσ,hσ,← map_mul,← map_mul,hρ]
    obtain ⟨B,hB⟩ := ih (roots_quotient hr) σ (fun g h => π (c g h)) hσ'
      (by intro g h k; rw [hσ,← map_mul,← map_mul,hc])
    choose b hb using fun g => QuotientGroup.mk'_surjective (center N) (B g)
    change ∀ g, π (b g) = B g at hb
    have cen (g h : F) : b g * ρ g (b h) * c g h * (b (g*h))⁻¹ ∈ center N := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π _ = 1
      rw [map_mul,map_mul,map_mul,map_inv,← hσ,hb,hb,hb,hB,mul_inv_cancel]
    let u : F → F → center N := fun g h => ⟨_,cen g h⟩
    have he (g h : F) : (u g h).val = b g * ρ g (b h) * c g h * (b (g*h))⁻¹ := rfl
    obtain ⟨v,hv⟩ := average_two hr ρ u (twist_defect ρ c hρ hc b u he)
    refine ⟨fun g => (v g).val⁻¹ * b g, fun g h => ?_⟩
    have hcomm : b g * ρ g (v h).val⁻¹ = ρ g (v h).val⁻¹ * b g :=
      mem_center_iff.mp (onCenter (ρ g) ((v h)⁻¹)).property _
    have hs : (v g).val⁻¹ * ρ g (v h).val⁻¹ * (u g h).val = (v (g*h)).val⁻¹ := by
      have h : (u g h).val * (v (g*h)).val = ρ g (v h).val * (v g).val :=
        congrArg Subtype.val (hv g h)
      rw [map_inv,← mul_inv_rev,← h]
      group
    rw [he] at hs
    dsimp only
    rw [map_mul,← hs,← mul_assoc, mul_assoc (v g).val⁻¹, hcomm]
    group

end FiniteSplitting

variable {E Q F : Type*} [Group E] [Group Q] [Group F]

/-- A finite quotient with uniquely divisible nilpotent kernel admits a homomorphic section. -/
theorem finiteSplitting [Finite Q] (p : E →* Q) (hp : Surjective p)
    [Group.IsNilpotent p.ker] (hr : ∀ n : ℕ, 0 < n → Bijective (fun x : p.ker => x ^ n)) :
    ∃ s : Q →* E, ∀ g, p (s g) = g := by
  choose t ht using hp
  let ρ : Q → MulAut p.ker := fun g => MulAut.conjNormal (t g)
  let c : Q → Q → p.ker := fun g h =>
    ⟨t g * t h * (t (g*h))⁻¹, MonoidHom.mem_ker.mpr (by rw [map_mul,map_mul,map_inv,ht,ht,ht,mul_inv_cancel])⟩
  have hρ (g h : Q) (x : p.ker) : ρ g (ρ h x) * c g h = c g h * ρ (g*h) x := by
    apply Subtype.ext
    simp only [c,ρ,Subgroup.coe_mul,MulAut.conjNormal_apply]
    group
  have hc (g h k : Q) : c g h * c (g*h) k = ρ g (c h k) * c g (h*k) := by
    apply Subtype.ext
    simp only [c,ρ,Subgroup.coe_mul,MulAut.conjNormal_apply,mul_assoc g h k]
    group
  obtain ⟨b,hb⟩ := FiniteSplitting.trivialize hr ρ c hρ hc
  let s := fun g => (b g).val * t g
  have hm (g h : Q) : s (g*h) = s g * s h := by
    unfold s
    rw [← hb]
    simp only [c,ρ,Subgroup.coe_mul,MulAut.conjNormal_apply]
    group
  have h1 : s 1 = 1 := by simpa only [one_mul,mul_eq_left] using (hm 1 1).symm
  refine ⟨⟨⟨s,h1⟩,hm⟩,fun g => ?_⟩
  change p ((b g).val * t g) = g
  rw [map_mul, MonoidHom.mem_ker.mp (b g).property, one_mul, ht]

/-- Two homomorphisms from a finite group to an extension with the same
projection are conjugate by a kernel element. Their common projection may
fail to be either injective or surjective. -/
theorem finiteLiftsConjugate [Finite F] (p : E →* Q) [Group.IsNilpotent p.ker]
    (hr : ∀ n : ℕ, 0 < n → Bijective (fun x : p.ker => x ^ n))
    (f g : F →* E) (he : ∀ x, p (f x) = p (g x)) :
    ∃ b : p.ker, ∀ x, f x = b.val * g x * b.val⁻¹ := by
  let ρ : F → MulAut p.ker := fun x => MulAut.conjNormal (g x)
  let z : F → p.ker := fun x =>
    ⟨f x * (g x)⁻¹,MonoidHom.mem_ker.mpr (by rw [map_mul,map_inv,he,mul_inv_cancel])⟩
  have hρ (x y : F) (a : p.ker) : ρ (x*y) a = ρ x (ρ y a) := by
    unfold ρ
    rw [map_mul,map_mul]
    rfl
  have hz (x y : F) : z (x*y) = z x * ρ x (z y) := by
    apply Subtype.ext
    simp only [z,ρ,Subgroup.coe_mul,MulAut.conjNormal_apply,map_mul]
    group
  obtain ⟨b,hb⟩ := FiniteSplitting.oneCoboundary hr ρ hρ z hz
  refine ⟨b,fun x => ?_⟩
  have h := congrArg Subtype.val (hb x)
  simp only [z,ρ,Subgroup.coe_mul,MulAut.conjNormal_apply] at h
  calc
    f x = (f x * (g x)⁻¹ * (g x * b.val * (g x)⁻¹)) * g x * b.val⁻¹ := by group
    _ = _ := by exact congrArg (fun a : E => a * g x * b.val⁻¹) h

end HolomorphicExpanding
end
