import HolomorphicExpanding.Malcev
import HolomorphicExpanding.AffineExtension
import HolomorphicExpanding.FiniteIndexAction
import HolomorphicExpanding.ExpandingGroup
import HolomorphicExpanding.AffineData

/-!
# Affine realization of the deck group

Conjugation on a normal lattice extends uniquely to its real completion.
The finite quotient can then be split, and its two affine realizations
compared by translation. The resulting affine map intertwines the action
with the specified deck endomorphism.
-/

noncomputable section
namespace HolomorphicExpanding
open Function
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Malcev
variable {Γ : Type} [Group Γ] (N : Subgroup Γ) [N.Normal] (R : Malcev N)

/-- Extend conjugation, including its compatibility with inner automorphisms. -/
theorem conjugation :
    ∃ θ : Γ →* MulAut R.G, (∀ g, Continuous (θ g)) ∧
      (∀ (g : Γ) (n : N), θ g (R.j n) = R.j (MulAut.conjNormal g n)) ∧
      ∀ n : N, θ n.val = MulAut.conj (R.j n) := by
  have := R.realLie.topological
  let c : Γ →* MulAut N := MulAut.conjNormal
  have he (g : Γ) : ∃ A : MulAut R.G, Continuous A ∧ ∀ n : N, A (R.j n) = R.j (c g n) := by
    have hi : (c g).toMonoidHom.range.FiniteIndex := by
      rw [MonoidHom.range_eq_top (f := (c g).toMonoidHom) |>.mpr (c g).surjective]
      infer_instance
    obtain ⟨A,hA,_,hj⟩ := R.extend _ (c g).injective hi
    exact ⟨A,hA,hj⟩
  choose a ha hj using he
  let θ : Γ →* MulAut R.G := {
    toFun := a
    map_one' := R.unique (a 1) 1 (ha 1) continuous_id (by
      intro n
      rw [hj, map_one, MulAut.one_apply]
      rfl)
    map_mul' := fun g k => R.unique (a (g*k)) (a g * a k) (ha _) ((ha g).comp (ha k)) (by
      intro n
      rw [hj, map_mul, MulAut.mul_apply, MulAut.mul_apply, hj, hj]) }
  refine ⟨θ,ha,hj,fun n => R.unique (a n.val) _ (ha _) ?_ ?_⟩
  · change Continuous
      (fun x => R.j n * x * (R.j n)⁻¹)
    fun_prop
  · intro x
    rw [hj,MulAut.conj_apply,← map_inv,← map_mul,← map_mul]
    rfl

/-- The lattice intertwining equation extends to every real point. -/
theorem intertwine [N.FiniteIndex] (φ : Γ →* Γ) (hi : Injective φ)
    (hf : φ.range.FiniteIndex) (hφ : N ≤ N.comap φ) (θ : Γ →* MulAut R.G)
    (hc : ∀ g, Continuous (θ g))
    (hj : ∀ (g : Γ) (n : N), θ g (R.j n) = R.j (MulAut.conjNormal g n)) :
    ∃ A : R.G ≃* R.G, Continuous A ∧ Continuous A.symm ∧
      (∀ n : N, A (R.j n) = R.j ⟨φ n.val, hφ n.property⟩) ∧
      ∀ (g : Γ) z, A (θ g z) = θ (φ g) (A z) := by
  let ψ := (φ.comp N.subtype).codRestrict N (fun x => hφ x.property)
  have hin : Injective ψ := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  obtain ⟨A,ha,hb,hA⟩ := R.extend ψ hin (finiteIndex_restricted N φ hφ hf)
  refine ⟨A,ha,hb,hA,fun g z => ?_⟩
  have he : (θ g).trans A = A.trans (θ (φ g)) := by
    refine R.unique _ _ (ha.comp (hc g)) ((hc _).comp ha) ?_
    intro n
    simp only [MulEquiv.trans_apply,hj,hA]
    apply congrArg R.j
    apply Subtype.ext
    change φ (g * n.val * g⁻¹) = φ g * φ n.val * (φ g)⁻¹
    rw [map_mul,map_mul,map_inv]
  exact DFunLike.congr_fun he z

end Malcev

variable {X : Type} [TopologicalSpace X] {f : X → X}

/-- Realize the deck endomorphism on the real completion of an invariant lattice. -/
theorem LiftGeometry.realize (D : LiftGeometry f) (h : D.DeckFacts) (d : ℕ) :
    Nonempty (AffineData d D) := by
  obtain ⟨N,hn,hf,hfg,hng,hcore⟩ := h.invariantCore
  have := h.torsionFree
  have : IsMulTorsionFree N := N.subtype_injective.isMulTorsionFree N.subtype
  obtain ⟨R⟩ := malcev_completion N
  have := R.realLie.topological
  have hφ := hcore D.φ
  obtain ⟨θ,hc,hj,hi⟩ := R.conjugation N
  obtain ⟨A,ha,hb,hA,hθ⟩ := R.intertwine N D.φ h.injective h.finiteIndex hφ θ hc hj
  obtain ⟨T,L,b,hT,hT',hfin,hL,htwist⟩ :=
    affineExtension N R.j θ hj hi R.roots D.φ hφ A hA hθ
  have h1 : T 1 = 1 := (hT 1).trans (map_one _)
  let act : MulAction D.Deck R.G := {
    smul := fun g z => θ g z * T g
    one_smul := by intro z; change θ 1 z * T 1 = z; rw [h1, map_one, MulAut.one_apply, mul_one]
    mul_smul := by
      intro g k z
      change θ (g*k) z * T (g*k) = θ g (θ k z * T k) * T g
      rw [hT',map_mul,map_mul,MulAut.mul_apply,mul_assoc] }
  have hcont (g : D.Deck) : Continuous (fun z : R.G => g • z) := (hc g).mul continuous_const
  have ht (n : N) (z : R.G) : n.val • z = R.j n * z := by
    change θ n.val z * T n.val = _
    rw [hi,hT,MulAut.conj_apply,inv_mul_cancel_right]
  have hpd := proper_of_finiteIndex_translations N R.j hcont ht R.inj R.discrete
  obtain ⟨K,hK,hcov⟩ := R.compact
  let B := A.trans (MulAut.conj b⁻¹)
  have hB (z : R.G) : b * B z = A z * b := by
    simp only [B,MulEquiv.trans_apply,MulAut.conj_apply,inv_inv,mul_assoc,mul_inv_cancel_left]
  refine ⟨{
    G := R.G
    realLie := R.realLie
    act := act
    pd := hpd
    cont := hcont
    K := K
    compact := hK
    cover := ?_
    linear := fun g => L g
    finite := hfin
    affine := ?_
    A := B
    continuousA := ?_
    continuousInv := ?_
    powers := R.powers
    t := b
    twist := ?_ }⟩
  · intro z
    obtain ⟨n,hn⟩ := hcov z
    exact ⟨n.val⁻¹,n.val • z,by rw [ht]; exact hn,inv_smul_smul _ _⟩
  · intro g z
    change θ g z * T g = θ g 1 * T g * L g z
    rw [map_one,one_mul,hL]
  · change Continuous (fun z => b⁻¹ * A z * (b⁻¹)⁻¹)
    exact (continuous_const.mul ha).mul continuous_const
  · change Continuous (fun z => A.symm ((b⁻¹)⁻¹ * z * b⁻¹))
    exact hb.comp ((continuous_const.mul continuous_id).mul continuous_const)
  · intro g z
    rw [hB,hB]
    exact htwist g z

end HolomorphicExpanding
end
