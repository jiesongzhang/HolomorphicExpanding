# Holomorphic expanding maps

[中文说明](README.zh.md) · [Main theorem](HolomorphicExpanding.lean) · [Definitions](HolomorphicExpanding/RigidityCore.lean) · [Verification log](verification.txt)

This project formalizes **Theorem A** of Jiesong Zhang’s *Holomorphic expanding maps* in Lean 4.36. Every holomorphic expanding map on a compact connected complex manifold is biholomorphically conjugate to an affine expanding endomorphism of a complex infra-nilmanifold.

The proof constructs the affine realization and derives the topological model. Neither step requires a classification theorem as an additional hypothesis. The entry point is

```lean
import HolomorphicExpanding
open HolomorphicExpanding

example : ∀ d : ℕ, TheoremA d := theoremA
#print axioms HolomorphicExpanding.theoremA
```

The [direct formulation](HolomorphicExpanding.lean) `classification` takes holomorphicity and expansion on the given manifold. It derives real smoothness of the underlying atlas from the complex charts. The formalization covers Theorem A. The examples in Section 3 are outside its scope.

## Build and check

Use Lean **4.36.0** and the Mathlib revision pinned in [lake-manifest.json](lake-manifest.json). Run the following from the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) checks the type against a direct formulation, prints the definitions of the hypotheses and conclusion, and checks the axiom dependencies of 91 declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. It also traverses the proof of `theoremA` to verify that it uses 24 specified results, including the construction of the affine action. [verification.txt](verification.txt) records the output. The project includes the required third-party source files and their licenses.

## What the statement means

The charts use `Coord d = Fin d → ℂ`. The predicate `Expanding` requires a real C¹ map and a smooth Riemannian metric with a uniform lower bound $c>1$ on the ratio of squared tangent lengths for nonzero vectors. In the notation of the paper, $c=λ^2$.

The output `Classification d f` includes the quotient map, the holomorphic expanding endomorphism, a homeomorphism holomorphic in both directions, and the conjugacy equation. The quotient is described by a covering with deck orbits as fibers. The deck transformations are affine with finite linear holonomy and the translation subgroup is a discrete cocompact lattice. The covering group has a real Lie structure and a left-invariant complex manifold atlas. Left translations and deck transformations are holomorphic. Joint complex analyticity of multiplication is not required.

## Proof outline

1. **Geometry and growth.** [Expanding.liftGeometry](HolomorphicExpanding/ExpandingGroup.lean) constructs the universal cover with a metric in which the inverse lift contracts. [FranksGrowth](HolomorphicExpanding/FranksGrowth.lean) bounds the growth of the deck group. Gromov’s theorem gives virtual nilpotence. The contraction excludes periodic nontrivial conjugacy classes. [TorsionInduction](HolomorphicExpanding/TorsionInduction.lean) proves finiteness of the conjugacy classes of elements of each fixed finite order, hence the deck group is torsion-free.
2. **Integral coordinates.** Pass to a fully invariant nilpotent subgroup of finite index. [CyclicInduction](HolomorphicExpanding/CyclicInduction.lean) reduces a finitely generated torsion-free nilpotent group along infinite cyclic quotients. [HallStep](HolomorphicExpanding/HallStep.lean) constructs coordinates on an integer grid. [HallOps](HolomorphicExpanding/HallOps.lean) uses the lower central series to control conjugation by powers. Polynomial discrete summation controls partial products.
3. **Real completion.** Polynomial identities on the integer grid extend to the real coordinate space. [RealHall](HolomorphicExpanding/RealHall.lean) constructs the group law and compact orbit representatives. [HallPower](HolomorphicExpanding/HallPower.lean) gives unique roots and escape of powers. [HallAutomorphism](HolomorphicExpanding/HallAutomorphism.lean) extends a lattice endomorphism of finite-index image to a continuous automorphism. [malcev_completion](HolomorphicExpanding/Malcev.lean) packages these conclusions.
4. **Affine action.** [FiniteSplitting](HolomorphicExpanding/FiniteSplitting.lean) uses averaging on successive centers to trivialize the factor set and to compare the splittings. [MalcevAction](HolomorphicExpanding/MalcevAction.lean) extends the lattice action to the full deck group and constructs an affine homeomorphism intertwining the given deck endomorphism.
5. **Conjugacy.** [ShubConjugacy](HolomorphicExpanding/ShubConjugacy.lean) constructs an equivariant semiconjugacy. Properness and expansion give surjectivity. Finite linear holonomy and escape of powers yield injectivity. Recentring at a fixed point produces a group automorphism whose inverse powers contract uniformly on compact sets.
6. **Complex structure.** Inverse iterates of the translation lattice give a dense family of holomorphic translations. A locally uniform limit argument gives all left translations. [OrbitRegularity](HolomorphicExpanding/OrbitRegularity.lean) proves the needed orbit regularity by averaging and the constant rank theorem. The auxiliary real Lie atlas may have any finite dimension. The final Lie atlas uses the real space underlying the complex charts, of real dimension $2d$.

## Reusable declarations

| Declaration | Result |
| --- | --- |
| [Expanding.fundamentalGroup](HolomorphicExpanding/ExpandingGroup.lean) | Torsion-free virtually nilpotent fundamental group at every base point. |
| [exists_hall_coordinates](HolomorphicExpanding/HallStep.lean) | Polynomial coordinates for every finitely generated torsion-free nilpotent group. |
| [malcev_completion](HolomorphicExpanding/Malcev.lean) | Real completion with a cocompact lattice and uniqueness of continuous automorphism extensions. |
| [affineRealization](HolomorphicExpanding.lean) | An affine realization of the deck endomorphism. |
| [shubFranksGromov](HolomorphicExpanding.lean) | The normalized real topological classification used here, in the real charts underlying `Coord d`. |
| [classification_of_model](HolomorphicExpanding/Classification.lean) | The complex rigidity argument for a supplied topological model. |
| [theoremA](HolomorphicExpanding.lean) | The complete Theorem A, for every complex dimension. |

For the classical affine realization results, see Corollary 4.3, Theorem 5.1 and Lemma 5.2 of Karel Dekimpe’s [A Users’ Guide to Infra-nilmanifolds and Almost-Bieberbach Groups](https://arxiv.org/abs/1603.07654).

## Sources and attribution

This is a Lean 4.36 port and extension of the [original Lean 4.24 project](https://github.com/jiesongzhang/HolomorphicExpanding/tree/db9f5fb22d42678f9aa23f76ae5a852fafca9ce1) for Jiesong Zhang’s paper. ChatGPT assisted with the Lean proofs, integration, verification scripts and documentation. The following sources retain their attributions and license notices.

- [GromovGrowth.lean](HolomorphicExpanding/GromovGrowth.lean) adapts [Ali Uyar’s proof](https://github.com/lefttosolve2/open-math-agents/blob/e3beab683ad87d250a9fe3b5f3fdf019253c1016/proofs/GromovPolynomialGrowth.GromovPolynomialGrowthTheorem.lean) from [PR 45153](https://github.com/lefttosolve2/open-math-agents/pull/45153), including work credited to Pedro Bessa and Marcus Buffett. The port uses the proven declaration `OMA.solution`.
- [GrowthDefs.lean](HolomorphicExpanding/GrowthDefs.lean) adapts the [Formal Conjectures growth definitions](https://github.com/google-deepmind/formal-conjectures/blob/d4399c9755950c03b62b547218037120d8d73865/FormalConjecturesForMathlib/Algebra/Group/GrowthFunction.lean).
- [TauCeti](TauCeti) contains 25 source files for the universal cover and the constant rank theorem by Kim Morrison and the Tau Ceti contributors, pinned at [d91980bd](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0).
- [LICENSES](LICENSES) contains the Apache 2.0 license texts and the Left to Solve notice.
