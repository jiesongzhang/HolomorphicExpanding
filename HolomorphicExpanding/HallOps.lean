import HolomorphicExpanding.HallBasic
import Mathlib.Tactic.Group

/-!
# Powers and conjugation in Hall coordinates

The discrete derivative of conjugation by successive powers of a fixed element
moves one step down the lower central series. Integration along this series
proves polynomiality without a collection formula.
-/

noncomputable section
namespace HolomorphicExpanding
open Function Subgroup
set_option autoImplicit false
variable {M I J K : Type} [Group M] {e : M ≃ (I → ℤ)}

theorem IPol.comp {a : (I → ℤ) → ℤ} (ha : IPol a)
    {u : (J → ℤ) → I → ℤ} (hu : ∀ i, IPol (fun x => u x i)) :
    IPol (fun x => a (u x)) := by
  obtain ⟨f,p,hf⟩ := ha
  unfold IPol at hu
  choose g pg hg using hu
  refine ⟨_,p.comp (u := fun x i => g i x) pg, fun x => ?_⟩
  rw [show (fun i => g i (icast x)) = icast (u x) from funext fun i => hg i x, hf]

omit [Group M] in
theorem Family.comp {v : (K → ℤ) → M} (hv : Family e v)
    {u : (J → ℤ) → K → ℤ} (hu : ∀ i, IPol (fun x => u x i)) :
    Family e (fun x => v (u x)) := fun i => (hv i).comp hu

omit [Group M] in
theorem Family.const (e : M ≃ (I → ℤ)) (g : M) :
    Family (J := J) e (fun _ => g) := fun _ => ⟨_,.const _,fun _ => rfl⟩

theorem IPol.step {a : (J → ℤ) → ℤ} (ha : IPol a) :
    ∀ i, IPol (fun x => stepArg (a x) x i) := by
  rintro (_|i)
  · exact ha
  · exact ⟨_,.coord i,fun _ => rfl⟩

theorem Hall.zpow (h : Hall e) {u : (J → ℤ) → M} {a : (J → ℤ) → ℤ}
    (hu : Family e u) (ha : IPol a) : Family e (fun x => u x ^ a x) := by
  let y (q : Option J → ℤ) := u (fun i => q (some i))
  let z (q : Option J → ℤ) := y q ^ q none
  have hy : Family e y := hu.comp (u := fun q i => q (some i))
    (fun i => ⟨_,Pol.coord (some i),fun _ => rfl⟩)
  have hz : Family e z := h.accum z y hy (by
    intro x
    change u x ^ (0:ℤ) = 1
    rw [zpow_zero]) (by
    intro t x
    change u x ^ (t+1) = u x ^ t * u x
    rw [zpow_add,zpow_one])
  exact hz.comp (u := fun x => stepArg (a x) x) ha.step

theorem Hall.map {L : Type} [Group L] {d : L ≃ (K → ℤ)}
    (h : Hall e) (h' : Hall d) (φ : M →* L) {u : (J → ℤ) → M}
    (hu : Family e u) : Family d (fun x => φ (u x)) := by
  refine h.words (fun v : (J → ℤ) → M => Family d (fun x => φ (v x)))
    (Family.const d (φ 1)) ?_ ?_ u hu
  · intro g a ha
    simp only [map_zpow]
    exact h'.zpow (Family.const d (φ g)) ha
  · intro a b ha hb
    simp only [map_mul]
    exact h'.mul ha hb

variable [Group.IsNilpotent M] (N : Subgroup M) [N.Normal] {d : N ≃ (I → ℤ)}

private theorem Hall.conjFixed (h : Hall d) (g : M) (k n : ℕ)
    (hn : n + k = Group.nilpotencyClass M) (v : N)
    (hv : (v : M) ∈ lowerCentralSeries ⊤ n) :
    ∀ {J : Type} {a : (J → ℤ) → ℤ}, IPol a →
      Family d (fun x => MulAut.conjNormal (g ^ a x) v) := by
  induction k generalizing n v with
  | zero =>
    rw [Nat.add_zero] at hn
    rw [hn, lowerCentralSeries_nilpotencyClass, mem_bot] at hv
    have he : v = 1 := Subtype.ext hv
    intro J a _
    simp only [he,map_one]
    exact Family.const d 1
  | succ k ih =>
    intro J a ha
    let w := v⁻¹ * MulAut.conjNormal g v
    have hw : (w : M) ∈ lowerCentralSeries ⊤ (n+1) := by
      rw [lowerCentralSeries_succ]
      have hc := commutator_mem_commutator ((lowerCentralSeries ⊤ n).inv_mem hv) (mem_top g)
      simpa only [w,coe_mul,coe_inv,MulAut.conjNormal_apply,commutatorElement_def,
        inv_inv,mul_assoc] using hc
    let y (q : Option J → ℤ) := MulAut.conjNormal (g ^ q none) w
    let z (q : Option J → ℤ) := v⁻¹ * MulAut.conjNormal (g ^ q none) v
    have hy : Family d y := ih (n+1) (by omega) w hw (a := fun q : Option J → ℤ => q none)
      ⟨_,Pol.coord none,fun _ => rfl⟩
    have hz : Family d z := h.accum z y hy (by
      intro x
      simp [z,stepArg]) (by
      intro t x
      simp only [z,y,w,stepArg,zpow_add,zpow_one,map_mul,MulAut.mul_apply,map_inv]
      group)
    have hu := h.mul (Family.const d v) (hz.comp (u := fun x => stepArg (a x) x) ha.step)
    simpa only [z,stepArg,mul_inv_cancel_left] using hu

theorem Hall.conjIterate [Fintype I] (h : Hall d) (g : M)
    {a : (J → ℤ) → ℤ} {u : (J → ℤ) → N} (ha : IPol a) (hu : Family d u) :
    Family d (fun x => MulAut.conjNormal (g ^ a x) (u x)) := by
  refine h.words (fun v : (J → ℤ) → N =>
    Family d (fun x => MulAut.conjNormal (g ^ a x) (v x))) ?_ ?_ ?_ u hu
  · simp only [map_one]
    exact Family.const d 1
  · intro v b hb
    simp only [map_zpow (G := N)]
    exact h.zpow (Hall.conjFixed N h g _ 0 (Nat.zero_add _) v (mem_top _) ha) hb
  · intro b c hb hc
    simp only [map_mul]
    exact h.mul hb hc

end HolomorphicExpanding
end
