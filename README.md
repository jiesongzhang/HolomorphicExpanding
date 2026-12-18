# Holomorphic expanding maps

A Lean 4 formalization of the rigidity argument in Jiesong Zhang's *Holomorphic expanding maps*, Theorem A.

**Theorem A.** Let $f$ be a holomorphic expanding map on a compact connected complex manifold $X$. There exist a complex infra-nilmanifold $N$, a holomorphic affine expanding endomorphism $\alpha$ of $N$, and a biholomorphism $h\colon X \to N$ such that

$$
h \circ f = \alpha \circ h.
$$

**Scope.** The [main Lean theorem](HolomorphicExpanding.lean#L1253-L1257) proves Theorem A conditional on two classical results. The project states both hypotheses explicitly and leaves their proofs external.

```lean
theorem theoremA (d : ℕ) (sfg : ShubFranksGromov d) (bm : BochnerMontgomery d) :
    TheoremA d
```

Here `d` is the complex dimension. The conclusion [`Classification d f`](HolomorphicExpanding.lean#L1180-L1201) records the affine model, expansion, holomorphicity of both directions of the conjugacy, and the conjugacy equation.

## The key step

Start with a topological affine model and pull back the complex charts of $X$ along its covering projection $q\colon G \to X$. Let $A$ be the normalized lift of $f$ and let $\Gamma$ be the translation lattice. For every $\gamma \in \Gamma$, left translation by $\gamma$ is a deck transformation. The identity

$$
L_{A^{-n}(\gamma)} = A^{-n} \circ L_{\gamma} \circ A^n
$$

gives biholomorphic translations by a dense subgroup. Local uniform convergence then gives all left translations. Applying the argument to the inverse element gives a holomorphic inverse.

[`TopModel.upgrade`](HolomorphicExpanding.lean#L611-L642) proves this step from the given model and the hypotheses on $f$. It uses neither external theorem. The resulting complex structure is left invariant on the real Lie group $G$. The argument does not require $G$ to be a complex Lie group.

## External inputs

| Lean proposition | Mathematical content assumed |
| --- | --- |
| [`ShubFranksGromov d`](HolomorphicExpanding.lean#L1075-L1078) | An expanding map admits a [normalized topological affine model](HolomorphicExpanding.lean#L514-L537). This includes finite linear holonomy, a cocompact translation lattice, and uniform contraction of inverse powers of the lift on compact sets. |
| [`BochnerMontgomery d`](HolomorphicExpanding.lean#L1083-L1092) | A continuous effective action of a real Lie group by biholomorphisms is jointly smooth over the reals in the dimensions used here. |

The proof of [`classification_of_model`](HolomorphicExpanding.lean#L1213-L1250) starts with the model already supplied and takes only the second external result as an additional input.

## Reproduce the checks

Install [Git](https://git-scm.com/downloads) and [elan](https://github.com/leanprover/elan). Open a terminal in the directory containing `lakefile.toml` and run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The first run downloads the toolchain and dependencies. The project pins Lean 4.24.0 in [`lean-toolchain`](lean-toolchain) and Mathlib v4.24.0 with its transitive dependencies in [`lake-manifest.json`](lake-manifest.json). Use the committed manifest to reproduce this version.

[`Audit.lean`](Audit.lean) checks the type of the main theorem and derives the biholomorphic translation statement separately. It also examines the transitive axiom dependencies of nine declarations. The last line of a successful audit reads

```text
Axiom audit passed for 9 declarations.
```

The audit allows only `propext`, `Classical.choice`, and `Quot.sound`. An unexpected axiom, including `sorryAx`, fails the check. The two mathematical inputs remain ordinary arguments of the theorem, so they do not appear in the axiom list.

[GitHub Actions](.github/workflows/lean.yml) runs the build and audit on pushes and pull requests. The workflow can also be started manually.

## Guide to the proof

| Step | Lean declaration |
| --- | --- |
| Expansion in a smooth Riemannian metric | [`Expanding`](HolomorphicExpanding.lean#L320-L327) |
| Holomorphic inverse branches | [`Expanding.holomorphic_inverse`](HolomorphicExpanding.lean#L344) |
| Limits of holomorphic maps in a continuous family | [`holomorphic_limit`](HolomorphicExpanding.lean#L154) |
| Density of the inverse images of the lattice | [`dense_gammaInfinity`](HolomorphicExpanding.lean#L452) |
| Holomorphicity of every left translation | [`all_translations`](HolomorphicExpanding.lean#L485) |
| Expansion in the transported metric | [`Expanding.transport`](HolomorphicExpanding.lean#L917) |
| Descent to the orbit space | [`TopModel.onQuotient`](HolomorphicExpanding.lean#L976) |
| Smoothness of the orbit map and its inverse | [`smooth_orbit`](HolomorphicExpanding.lean#L1096) |
| Full statement of the target proposition | [`TheoremA`](HolomorphicExpanding.lean#L1205-L1209) |

## Attribution

The mathematical argument is due to Jiesong Zhang. ChatGPT (OpenAI) generated the Lean formalization from the manuscript and helped prepare the verification code and documentation.
