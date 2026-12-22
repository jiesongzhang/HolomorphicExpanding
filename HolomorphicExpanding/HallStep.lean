import HolomorphicExpanding.HallCoordinates
import HolomorphicExpanding.HallOps
import HolomorphicExpanding.CyclicInduction
import HolomorphicExpanding.PolySum

/-!
# Hall coordinates along a series with infinite cyclic quotients

Kernel coordinates are appended to the cyclic coordinate. To integrate a
family of group elements, first integrate its cyclic coordinate, then integrate
the known conjugated kernel factors using the induction hypothesis.
-/

noncomputable section

namespace HolomorphicExpanding

open Function
set_option autoImplicit false

theorem IPol.coord {J : Type} (j : J) : IPol (fun x => x j) :=
  ⟨_, Pol.coord j, fun _ => rfl⟩

theorem IPol.const {J : Type} (t : ℤ) : IPol (J := J) (fun _ => t) :=
  ⟨_, Pol.const t, fun _ => rfl⟩

theorem IPol.add {J : Type} {a b : (J → ℤ) → ℤ} (ha : IPol a) (hb : IPol b) :
    IPol (fun x => a x + b x) := by
  obtain ⟨f,hf,ef⟩ := ha
  obtain ⟨g,hg,eg⟩ := hb
  exact ⟨_, hf.add hg, by intro x; simp [ef, eg]⟩

theorem IPol.neg {J : Type} {a : (J → ℤ) → ℤ} (ha : IPol a) :
    IPol (fun x => -a x) := by
  obtain ⟨f,hf,ef⟩ := ha
  exact ⟨_, hf.neg, by intro x; simp [ef]⟩

namespace CyclicCoordinates
variable {M I : Type} [Group M] (p : M →* Multiplicative ℤ) (g : M)
    (hg : p g = Multiplicative.ofAdd 1) (e : p.ker ≃ (I → ℤ))

theorem triangular (h : Hall e) :
    ∃ r : Option I → ℕ, Injective r ∧ ∀ (i : Option I) (t : ℤ), ∃ a : M, ∀ b : M,
      coord p g hg e (a*b) i = t + coord p g hg e b i ∧
        ∀ j, r j < r i → coord p g hg e (a*b) j = coord p g hg e b j := by
  obtain ⟨r, hr, ht⟩ := h.triangular
  refine ⟨stepArg 0 (fun i => Nat.succ (r i)), ?_, ?_⟩
  · rintro (_ | i) (_ | j) hij
    · rfl
    · simp [stepArg] at hij
    · simp [stepArg] at hij
    · exact congrArg some (hr (Nat.succ.inj hij))
  · rintro (_ | i) t
    · refine ⟨g ^ t, fun b => ⟨?_, fun _ hij => (Nat.not_lt_zero _ hij).elim⟩⟩
      rw [coord_none, coord_none, head_mul, head_pow p g hg]
    · obtain ⟨a, ha⟩ := ht i t
      refine ⟨(a : M), fun b => ?_⟩
      have hab : tail p g hg ((a : M) * b) = a * tail p g hg b := by
        simp [tail_mul]
      constructor
      · rw [coord_some, coord_some, hab]
        exact (ha _).1
      · rintro (_ | j) hij
        · simp [head_mul]
        · rw [coord_some, coord_some, hab]
          exact (ha _).2 _ (Nat.lt_of_succ_lt_succ hij)

theorem words (h : Hall e) {J : Type} (P : ((J → ℤ) → M) → Prop)
    (h1 : P (fun _ => 1))
    (hpow : ∀ (a : M) (n : (J → ℤ) → ℤ), IPol n → P (fun x => a ^ n x))
    (hmul : ∀ u v, P u → P v → P (fun x => u x * v x))
    (u : (J → ℤ) → M) (hu : Family (coord p g hg e) u) : P u := by
  obtain ⟨hu₀,hu'⟩ := (family_iff p g hg e).mp hu
  have ht : P (fun x => (tail p g hg (u x) : M)) := by
    refine h.words (fun v => P (fun x => (v x : M))) h1 ?_ ?_ _ hu'
    · intro a n hn
      simpa only [Subgroup.coe_zpow] using hpow a n hn
    · intro v w hv hw
      exact hmul _ _ hv hw
  simpa only [join_split] using hmul _ _ ht (hpow g _ hu₀)

theorem extend [Group.IsNilpotent M] [Fintype I] (h : Hall e) :
    Hall (coord p g hg e) where
  one := by
    funext i
    cases i <;> simp [h.one]
  mul := by
    intro J u v hu hv
    obtain ⟨hu₀,hu'⟩ := (family_iff p g hg e).mp hu
    obtain ⟨hv₀,hv'⟩ := (family_iff p g hg e).mp hv
    apply (family_iff p g hg e).mpr
    simp only [head_mul, tail_mul]
    exact ⟨hu₀.add hv₀, h.mul hu' (Hall.conjIterate p.ker h g hu₀ hv')⟩
  inv := by
    intro J u hu
    obtain ⟨hu₀,hu'⟩ := (family_iff p g hg e).mp hu
    apply (family_iff p g hg e).mpr
    simp only [head_inv, tail_inv]
    exact ⟨hu₀.neg, Hall.conjIterate p.ker h g hu₀.neg (h.inv hu')⟩
  accum := by
    intro J z y hy h0 hs
    obtain ⟨hy₀, hy'⟩ := (family_iff p g hg e).mp hy
    have hz₀ : IPol (fun x => head p (z x)) := by
      refine IPol.accum _ _ hy₀ ?_ ?_
      · intro x
        rw [h0, head_one]
      · intro t x
        rw [hs, head_mul]
    refine (family_iff p g hg e).mpr ⟨hz₀, h.accum _ _ (Hall.conjIterate p.ker h g hz₀ hy') ?_ ?_⟩
    · intro x
      rw [h0, tail_one]
    · intro t x
      rw [hs, tail_mul]
  words := words p g hg e h
  triangular := triangular p g hg e h

end CyclicCoordinates

theorem hall_trivial (M : Type) [Group M] [Subsingleton M] :
    ∃ (e : M ≃ (Empty → ℤ)), Hall e := by
  let e : M ≃ (Empty → ℤ) :=
    ⟨fun _ => 0, fun _ => 1, fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  refine ⟨e, ?_⟩
  exact {
    one := rfl
    mul := fun _ _ i => i.elim
    inv := fun _ i => i.elim
    accum := fun _ _ _ _ _ i => i.elim
    words := by
      intro J P h1 _ _ u _
      rw [Subsingleton.elim u (fun _ => 1)]
      exact h1
    triangular := ⟨Empty.elim, fun {i} => i.elim, fun i => i.elim⟩ }

/-- Hall coordinates with polynomial partial products and triangular translations. -/
theorem exists_hall_coordinates (M : Type) [Group M] [Group.FG M]
    [Group.IsNilpotent M] [IsMulTorsionFree M] :
    ∃ (I : Type) (_ : Fintype I) (e : M ≃ (I → ℤ)), Hall e := by
  refine nilpotent_cyclic_induction
    (P := fun A _ _ _ _ => ∃ (I : Type) (_ : Fintype I) (e : A ≃ (I → ℤ)), Hall e)
    M ?_ ?_
  · intro A _ _ _ _ _
    exact ⟨Empty, inferInstance, hall_trivial A⟩
  · intro A _ _ _ _ p _ g hg _ ih
    obtain ⟨I, hI, e, h⟩ := ih
    exact ⟨Option I, inferInstance, _, CyclicCoordinates.extend p g hg e h⟩

end HolomorphicExpanding
