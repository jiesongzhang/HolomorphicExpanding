# Holomorphic expanding maps

Lean 4 formalization of Theorem A in Jiesong Zhang’s *Holomorphic expanding maps*. The theorem asserts that a holomorphic expanding map of a compact connected complex manifold is biholomorphically conjugate to an affine expanding endomorphism of a complex infra-nilmanifold.

**Status** — The proof has one explicit mathematical input, `AffineRealization d`. The project proves the fundamental group results, constructs the conjugacy from an affine realization, and proves the complex rigidity argument. A general construction of the affine realization remains open in this project.

The strongest reduction is in [HolomorphicExpanding.lean](HolomorphicExpanding.lean).

```lean
theorem theoremA_of_realization (d : ℕ) (r : AffineRealization d) : TheoremA d
```

## Build and check

Use Lean **4.36.0** and the Mathlib revision in [lake-manifest.json](lake-manifest.json). From the directory containing this README, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first command fetches the Mathlib cache. The archive contains the project sources and the required third-party Lean sources. Lake fetches the pinned Mathlib dependencies. No separate checkout of Tau Ceti or the polynomial growth proof is required.

[Audit.lean](Audit.lean) checks the four main interfaces, prints the remaining input and its fields, and audits 57 declarations against the allowed axioms `propext`, `Classical.choice` and `Quot.sound`. It also follows the proof term of `theoremA_of_realization` and checks eight required dependencies, including `OMA.solution` and `regularOrbit`. The mathematical hypothesis is a function argument. Its presence is visible in the theorem type even when the axiom check passes. See [verification.txt](verification.txt) for the recorded output.

## What can be used independently

| Declaration in the HolomorphicExpanding namespace | Hypotheses and conclusion |
| --- | --- |
| [Expanding.fundamentalGroup](HolomorphicExpanding/ExpandingGroup.lean) | For a real expanding map of a compact connected manifold with the given charts, every fundamental group is torsion-free and virtually nilpotent. |
| [LiftGeometry.deckFacts](HolomorphicExpanding/ExpandingGroup.lean) | The deck group is finitely generated and has a fully invariant nilpotent subgroup of finite index. The induced endomorphism is injective with finite-index image. No nontrivial conjugacy class returns. |
| [AffineData.conjugacy](HolomorphicExpanding/ShubConjugacy.lean) | Given the deck action on a Lie group and an equivariant affine homeomorphism, construct the equivariant topological conjugacy upstairs. |
| [AffineData.contracts](HolomorphicExpanding/ShubConjugacy.lean) | Inverse powers of the linear part converge to the identity element uniformly on compact sets. |
| [regularOrbit](HolomorphicExpanding/OrbitRegularity.lean) | For the simply transitive holomorphic action in the proof, the orbit homeomorphism and its inverse are smooth as real maps. |
| [classification_of_model](HolomorphicExpanding/Classification.lean) | A normalized real topological model for a single holomorphic expanding map suffices for the full classification of that map. |
| [theoremA](HolomorphicExpanding/Classification.lean) | The original real Shub–Franks–Gromov input alone implies Theorem A. |
| [theoremA_of_realization](HolomorphicExpanding.lean) | The smaller affine realization input suffices to recover the real classification and Theorem A. |

The base charts are modeled on `Coord d`, with complex dimension $d$ and real dimension $2d$. [RigidityCore.lean](HolomorphicExpanding/RigidityCore.lean) gives the exact definitions of `Expanding`, `TopModel`, `Classification` and `TheoremA`. Expansion uses a smooth Riemannian metric and a uniform strict lower bound on squared tangent lengths. The output records the real Lie group with a left-invariant complex structure, the affine quotient model, the expanding quotient map and both holomorphic directions of the conjugacy.

## The remaining input

[AffineRealization](HolomorphicExpanding.lean) asks for [AffineData](HolomorphicExpanding/AffineData.lean) for the specific deck group and endomorphism of an expanding lift. Writing the deck group as Γ and the endomorphism as φ, one must construct the following data.

1. A Hausdorff, second-countable, simply connected nilpotent real Lie group G modeled on the real space underlying `Coord d`. This includes identifying the real dimension as 2d.
2. A properly discontinuous cocompact action of Γ by continuous affine transformations of G, with a finite set of linear parts.
3. An affine homeomorphism T of the form T(x) = t A(x), where A is a continuous group automorphism with continuous inverse, satisfying T(γ x) = φ(γ) T(x).
4. The property that an element whose nonnegative powers all lie in a compact set is the identity. [MalcevPowers.lean](HolomorphicExpanding/MalcevPowers.lean) proves this from logarithmic coordinates or a faithful continuous unipotent representation.

The relevant classical references are Corollary 4.3, Theorem 5.1 and Lemma 5.2 in Karel Dekimpe’s [A Users’ Guide to Infra-nilmanifolds and Almost-Bieberbach Groups](https://arxiv.org/abs/1603.07654). The group realization, the realization of its endomorphism and the dimension identification are substantial tasks. A proof must also supply the topology and power condition required by the Lean interface.

## Proof outline

**Geometry and growth.** A local inverse gives a covering. The universal covering carries the pulled-back Riemannian length metric. Deck transformations are isometries, and the inverse of the lifted homeomorphism is globally contracting. Compact orbit representatives give completeness and finite generation. An iterate of the induced endomorphism expands displacement at a fixed point by at least four. A finite coset decomposition bounds the Cayley balls by a polynomial. [LiftGrowth.lean](HolomorphicExpanding/LiftGrowth.lean) then applies Gromov’s theorem.

**Torsion.** If a deck transformation is conjugate to one of its positive iterates, a suitable inverse lift composed with a deck transformation is a contraction commuting with it. The unique fixed point and the free action force that element to be trivial. [TorsionInduction.lean](HolomorphicExpanding/TorsionInduction.lean) proves that a finitely generated virtually nilpotent group has finitely many conjugacy classes of elements of each fixed finite order. Combining the two results excludes torsion.

**Conjugacy.** Starting with arbitrary compact orbit representatives, the iterates of a comparison map converge uniformly to a continuous equivariant semiconjugacy. Cocompactness and proper discontinuity give properness. Expansion upstairs gives surjectivity. Finite linear holonomy bounds differences in each fiber in one compact set. Applying the same argument to powers forces those differences to be trivial. The resulting homeomorphism transfers a fixed point to the affine map. [Normalize.lean](HolomorphicExpanding/Normalize.lean) moves that point to the identity. The conjugacy gives inverse contraction on compact sets and the translation lattice is recovered from the projection.

**Complex structure.** Inverse iterates of the translation lattice give a dense family of biholomorphic translations. A locally uniform limit argument gives every left translation. In place of a general Bochner–Montgomery theorem, the proof averages local chart coordinates against a smooth Haar kernel. The complex derivative estimate gives a local inverse for the average, and convolution makes the orbit map smooth. A regular point and the action propagate smoothness of the inverse. The proof uses a real Lie group with holomorphic left translations.

## Sources and attribution

This is a Lean 4.36 port and extension of the [original Lean 4.24 project](https://github.com/jiesongzhang/HolomorphicExpanding/tree/db9f5fb22d42678f9aa23f76ae5a852fafca9ce1) for Jiesong Zhang’s paper. ChatGPT assisted with the Lean proofs, integration, verification scripts and documentation. The following sources retain their attributions and license notices.

- [GromovGrowth.lean](HolomorphicExpanding/GromovGrowth.lean) adapts [Ali Uyar’s proof](https://github.com/lefttosolve2/open-math-agents/blob/e3beab683ad87d250a9fe3b5f3fdf019253c1016/proofs/GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.lean) from [PR 45153](https://github.com/lefttosolve2/open-math-agents/pull/45153), including work credited to Pedro Bessa and Marcus Buffett. The port uses the proven declaration `OMA.solution`.
- [GrowthDefs.lean](HolomorphicExpanding/GrowthDefs.lean) adapts the [Formal Conjectures growth definitions](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjecturesForMathlib/Algebra/Group/GrowthFunction.lean).
- [TauCeti](TauCeti) contains the thirteen original source files needed for the universal covering construction by Kim Morrison and the Tau Ceti contributors, pinned at [d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
- [LICENSES](LICENSES) contains the Apache 2.0 license texts and the Left to Solve notice.
