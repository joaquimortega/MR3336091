# Formalization of Gröchenig, Ortega-Cerdà and Romero, *Deformation of Gabor systems* (2015)

A Lean 4 / Mathlib formalization of

> K. Gröchenig, J. Ortega-Cerdà, J. L. Romero, *Deformation of Gabor systems*, Adv. Math. **277** (2015), 388–425. [doi:10.1016/j.aim.2015.01.019](https://doi.org/10.1016/j.aim.2015.01.019). MR3336091.

Page numbers are those of the journal. The formalization was directed by one of the authors.

For a window `g ∈ M¹(ℝ^d)` and a set `Λ ⊆ ℝ^{2d}` the Gabor system `G(g,Λ)` consists of the functions `π(λ)g(t) = e^{2πiξ·t}g(t-x)`, `λ = (x,ξ) ∈ Λ`. The paper introduces a general notion of deformation of `Λ`, nonlinear and only locally controlled, and proves that
a frame stays a frame and a Riesz sequence stays a Riesz sequence under small deformations. The proof characterizes frames and Riesz sequences without inequalities, by the weak limits of the translates of `Λ`, as Beurling did for sets of sampling.

## What is proved

All the theorems, propositions, corollaries and lemmas of the paper, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The results that the paper quotes are proved too:
the density theorem for Gabor frames and Riesz sequences, the existence of Wilson bases and the isomorphisms `M^p ≅ ℓ^p` that they give, the duality of the modulation spaces, and Morrey's inequality for weak derivatives.

| Paper | Lean (namespace `GaborDeformation`) | File |
|---|---|---|
| Theorem 1.1: differentiable maps `T_n` with `DT_n → I` uniformly | `theorem1_1a`, `theorem1_1b` | `Main.lean` |
| Corollary 1.2: Balian–Low theorem for non-uniform systems | `corollary1_2a`, `corollary1_2b` | `Main.lean` |
| Theorem 1.3 | `theorem1_3`; `theorem1_3_counterexample` | `Frames.lean` |
| Lemma 2.1 | `lemma2_1a`; `lemma2_1b`, `lemma2_1c` | `TimeFrequency/Feichtinger.lean`, `TimeFrequency/WeakStar.lean` |
| Lemma 2.2 | `lemma2_2a`, `lemma2_2b` | `Geometry.lean` |
| Remark 3.1, Theorem 3.2, Corollary 3.3: stability of molecules in `p`; uniform constants (Remark A.4) | `isMolecules_gabor`, `theorem3_2a`, `theorem3_2b`, `corollary3_3a`, `corollary3_3b`; `theorem3_2a_uniform`, `theorem3_2b_uniform` | `Molecules.lean` |
| Lemmas 4.1, 4.2: weak convergence of sets | `lemma4_1`, `lemma4_2` | `Sets.lean` |
| Lemmas 4.3–4.6: measures in `W(M,L^∞)` | `lemma4_3`, `lemma4_4`, `lemma4_5a`, `lemma4_5b`, `lemma4_5c`, `lemma4_6` | `Measures.lean` |
| Theorem 5.1: characterization of frames | `theorem5_1` | `Frames.lean` |
| Remark 5.2, Corollary 5.3; the modulus (20) | `remark5_2`, `corollary5_3`; `two_le_printedModulusM1` | `Frames.lean`; `TimeFrequency/Feichtinger.lean` |
| Theorem 5.4, Lemma 5.6: characterization of Riesz sequences | `theorem5_4`, `lemma5_6` | `Riesz.lean` |
| Section 6: Lipschitz deformations | `example6_2`, `example6_3`, `lemma6_4`, `remark6_5`, `remark6_6`, `lemma6_7a`–`lemma6_7c`, `lemma6_8a`, `lemma6_8b` | `Deformation.lean` |
| Theorems 7.1, 7.2, Remark 7.3, Example 7.4 | `theorem7_1`, `theorem7_2`, `remark7_3`, `example7_4` | `Main.lean` |
| Proposition A.1, Remark A.2: Sjöstrand's Wiener type lemma, with symmetries | `propositionA_1`, `propositionA_1_uniform` | `Sjostrand.lean` |
| Density theorem (quoted) | `one_le_lowerDensity`, `upperDensity_le_one` | `Density.lean` |
| Wilson bases (quoted, A.2) | `exists_isWilsonBasis`, `IsWilsonBasis.exists_norm_equiv` | `Wilson/` |

## Statements

- The definitions are in [`GaborDeformation/Defs.lean`](GaborDeformation/Defs.lean) (`annularMap`, of Example 7.4, is in `Main.lean`); they use Mathlib only.
- The elements of `M^p(ℝ^d)` are tempered distributions `f` with `V_φ f ∈ L^p(ℝ^{2d})`. The Schwartz window `φ ≠ 0` is a parameter of the statements; the space does not depend on it. The windows `g ∈ M¹` are functions in `L²` with `V_g g ∈ L¹`.
- **In Theorem 1.3 `Λ` is relatively separated.** Without this hypothesis, which is missing in the introduction of the paper, the theorem is false for `Λ = ℝ^{2d}` (NOTEBOOK 1).
- **The modulus of continuity in Corollary 5.3 is `ω_δ(g) = sup_{|u| ≤ δ}‖π(u)g - g‖_{M¹}`.** The modulus printed in (20) does not tend to `0`, because of the phase factors (NOTEBOOK 2).
- Corollary 1.2 needs `d ≥ 1`. The densities are written with `liminf` and `limsup`, which is equivalent to the printed definition.
- In Proposition A.1 the norm of the envelope is taken with suprema, not with essential suprema (NOTEBOOK 8).
- Frames and Riesz sequences in `L²` are stated with both bounds. The `p`-frame and `p`-Riesz properties, and (14) and (15), are stated as lower bounds; the upper bounds hold for all molecules and are proved (`exists_lpNorm_modPairing_le`, `exists_modNorm_synthesis_le`).
- What is not formalized (some comments of the paper that no proof uses) is listed in the NOTEBOOK.

## Repository

| Path | Content |
|---|---|
| `GaborDeformation/` | the formalization |
| `GaborChallenge.lean`, `GaborSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | proof documents, one for each group of files, and the report of the quality pass (`QUALITY_PASS.md`) |
| `reviews/` | independent reviews of the definitions, statements and proof documents |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build GaborDeformation`: no `sorry`, no warning with the Mathlib standard linter set. `#lint`: 0 errors in 881 declarations.
- The 42 main theorems use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 42 theorems ([`comparator/last_run.log`](comparator/last_run.log)): their statements are those of [`GaborChallenge.lean`](GaborChallenge.lean), which imports only Mathlib, and the kernel accepts the proofs.
- The definitions, the statements and the proof documents were reviewed by three independent agents before the implementation, and the final statements and texts by a fourth one ([`reviews/`](reviews)). The entry numbers of the NOTEBOOK changed after the last review: its correction 5 was wrong and was removed.

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author: without access to it the project cannot be built as it is, but `GaborChallenge.lean` needs only Mathlib. The files `GaborDeformation/Localization/` are adapted from the formalization of MR4019089 (`Localization/VENDORED.md`).

```sh
lake exe cache get
lake build GaborDeformation
```
