# Referee 3: `Molecules`, `Frames`, `Riesz`, `Density`, `Main`, `Defs`, `comparator/challenge.json`

Read: the five modules, `Defs`, `Operators`, the statement files they use (`Sjostrand`, `ClosedRange`, `Geometry`, `Pairing`, `WeakStar`, `Wilson/*`, `Sets`, `Measures`, `Deformation`), documents E ("Molecules"), F, H. Paper: `pdf.txt` for Sections 1–3, 4, 5, 7, A.2, A.3; the PDF pages 391, 392, 397, 403, 405, 424 as images. Section 6 and A.1 of the paper only where my modules use them.

Lean experiments: `scratch/rv3/Exp.lean` (elaborates against the built scaffold; the only `sorry` of its own is the linearity step (v) ⇒ (vi)). No numerics were run; the checks below are by hand unless marked "Lean".

## Verdicts

| Module | Verdict |
|---|---|
| `Defs` | accept. No false or unfaithful definition found |
| `Molecules` | accept |
| `Frames` | accept; minor additions to the written proof (4, 5, 7) |
| `Riesz` | statements accept; document F must be corrected (1) |
| `Density` | accept; the written proof needs the operator constructions (6) |
| `Main` | accept; one missing interface for Remark 7.3 (3) |
| `challenge.json` | incomplete: Lemma 2.1 (b), (c) (2) |

Blockers: none. Majors: 1, 2.

## Majors

**1. F_characterizations.md, Lemma 5.6: the claimed error of the paper does not exist.** The document says "NOTEBOOK: modulus missing in the paper" for `|c^n_{a_n}| ≥ 1/2`. The printed page 405 has `|c^n_{λ_n}| ≥ 1/2` with the bars (`scratch/rv3/c18a-18.png`), and `literature/def.tex` has `\abs{c^n_{\lambda_n}} \geq 1/2` (lines 1161 and 1193). The bars were lost by `pdftotext`. As it stands a false accusation goes to the notebook.
Fix: delete "(NOTEBOOK: modulus missing in the paper)".

**2. `comparator/challenge.json`, `config.json`: Lemma 2.1 (b) and (c) are not in the list and no reason is given.** They are numbered statements, they are stated in `TimeFrequency/WeakStar.lean` (`lemma2_1b`, `lemma2_1c`), and `MemModZero` and `distPairing` are in `Defs` only for (c).
Fix: move `TendstoWeakStar` and `TendstoWeakStarOne` from `WeakStar.lean` to `Defs.lean` (after `distPairing`; they use only definitions of `Defs`); add `GaborDeformation.lemma2_1b`, `GaborDeformation.lemma2_1c` after `lemma2_1a` in both json files; regenerate `GaborChallenge.lean`.

## Minors

**3. `exists_isLocalizedFamily_gabor` (`Operators`) is only for sets; Remark 7.3 needs families with multiplicity.** `H` uses that `(π(τ_n(a))g)_{a∈Λ}` is a localized family with `y = τ_n`, which need not be one-to-one (`Λ` is only relatively separated). It can be proved again inside `remark7_3`, but the general form costs nothing. Replace the conclusion by (Lean: this form is proved in `Exp.lean` from `lemma2_1a`, `norm_stft_tfShift`):
```lean
    ∃ Φ : Phase d → ℝ≥0∞, Loc.amalgamNorm Φ < ∞ ∧ ∀ {J : Type} (y : J → Phase d) (N : ℕ),
      Loc.IsRelSep N y →
      IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) fun j ↦ tfShift (y j) g
```
and keep the version for sets as a corollary (`rel Λ ≤ N` gives `Loc.IsRelSep N ((↑) : Λ → Phase d)`).

**4. `distShift z (distShift (-z) f)` is not `f`.** It is `e^{2πi ξ·x} f` (Lean, on the transforms, in `Exp.lean`). F uses `f = C*_{g,Λ+z_n}c^n` in 5.1 (iv) ⇒ (v) after shifting back, and `V_g h_n(λ_n) = 1` in 5.4 (iv) ⇒ (v), without the phase. A literal implementer will try to prove a false identity. Fix: add to F "`π(z)π(-z) = e^{2πi ξ·x}`; multiply `c^n` (respectively `h_n`) by the unimodular constant", and add to `Pairing.lean`
```lean
theorem distShift_distShift_neg (z : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    distShift z (distShift (-z) f) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.freq, z.pos⟫ : ℝ)) • f
```

**5. Small lemmas that the proofs use and no module states.**
 (a) `synthesis F (t • c) = t • synthesis F c` for bounded `c` (normalization in 5.4 (vi) ⇒ (iii) and in 7.2); only `synthesis_sub` exists. Add `IsLocalizedFamily.synthesis_smul`.
 (b) A lattice is relatively separated: `remark5_2` has no such hypothesis and Theorem 5.1 needs it. Add to `Sets` `isRelativelySeparated_lattice (L) [DiscreteTopology L] [IsZLattice ℝ L] : IsRelativelySeparated (L : Set E)`.
 (c) `∃ φ : 𝓢(Rd d, ℂ), φ ≠ 0` (every statement without `φ`: `corollary5_3`, `remark7_3`, `theorem7_1`, …) and a normalized one for `Density`. Add `exists_schwartz_eLpNorm_two_eq_one : ∃ φ : 𝓢(Rd d, ℂ), eLpNorm φ 2 = 1` to `SchwartzWindow`.
 (d) Invariance under translations, used in Theorem 1.1: `IsGaborFrame g ((fun a ↦ a + z) '' Λ) ↔ IsGaborFrame g Λ`, and the same for `IsGaborRieszSequence`. Add to `Geometry`.

**6. H, `Density`: the operators are asserted, not constructed.** For implementers add: *frames*: `C : L² → ℓ²(Λ)`, `Cu = (⟨u,g_λ⟩)`, `S = C*C`, `A‖u‖² ≤ ⟨Su,u⟩`, so `S` is invertible (Lax–Milgram, or self-adjoint and bounded below); `∑|⟨u,e_λ⟩|² = ‖CS⁻¹u‖² = ⟨S⁻¹u,u⟩ ≤ ‖u‖²/A`; `‖e_λ‖ ≤ A^{-1/2}` follows with `u = e_λ`. *Riesz*: `T : ℓ²(Λ) → L²`, `Tc = ∑c_λg_λ`, `‖Tc‖² ≥ A‖c‖²`, `T*T` invertible, `e_λ = T(T*T)⁻¹δ_λ`, `P = T(T*T)⁻¹T*`. In the core lemma define `ε(R)` as a supremum over `w`. The counting bound of (3), `#(Λ ∩ S)|B₁| ≤ N|S + B₁|`, should have a name (it is also the proof of `isRelativelySeparated_iff_upperDensity`).

**7. F, (iii) ⇔ (iv) for Riesz sequences: the bound of the columns is not given.** For `A_{aγ} = ⟨w_γ,π(a)g⟩` one needs `sup_γ ∑_a|A_{aγ}| ≤ C rel(Λ) sup_γ‖w_γ‖_{M¹} < ∞`: `exists_lpNorm_analysisOp_le` with `p = 1`, and `‖w_γ‖_{M¹} ≤ 2^d‖Φ_W‖₁` from `IsWilsonBasis.exists_isLocalizedFamily`. Also `IsGaborPFrame`/`IsGaborPRiesz` allow `A = ⊤` and `ClosedRange` takes `δ : ℝ≥0`: use `(min A 1).toNNReal` (said in E, not in F).

**8. Corrections of the paper without the NOTEBOOK tag.** Theorem 1.3 (hypothesis `Λ` relatively separated, F) and Corollary 1.2 (`d ≥ 1`, H) are changes of printed statements. Both are right (below); tag them. Add also (13): "a.e. `z ∈ ℝ^d`" is printed, it must be `ℝ^{2d}`.

**9. Optional entries for the challenge**, already stated in Lean: `isMolecules_gabor` (Remark 3.1), `remark5_2`, `example6_2`, `example6_3`, `remark6_5`, `theorem3_2a_uniform` and `theorem3_2b_uniform` (Remark A.4), `propositionA_1_uniform` (Remark A.2). They are remarks and examples, so absence is acceptable; one line in H or README should say so.

**10. `isGaborPRiesz_of_mem_weakLimits`**: `IsSeparated Λ` can be weakened to `IsRelativelySeparated Λ`; the proof uses nothing else.

**11. Indices of `List.TFAE.out` start at 1 in this Mathlib**: Theorem 1.3 is `(theorem5_1 hφ hg hΛ).out 1 7` (Lean). Useful for GUIDE_impl.

## What was checked and found correct

**Definitions.** `rel`, `sep`, `hole`, (16), `W(Λ)`, Definition 6.1, densities, frames, Riesz sequences, `M^p`, `M⁰`, duality, `C_{g,Λ}`, `C*_{g,Λ}`, (13), (20) agree with the paper.
- Weak limits need not be closed in general, but if `Λ` is relatively separated all of them are relatively separated (Lemma 4.5 (c), `rel_le_of_mem_weakLimits`), so closed. No problem in 5.1, 5.4, 5.3.
- `hole ∅ = ⊤`, `sep` of a set with one point is `⊤`: harmless. In `lemma5_6` the infimum of `sep` can be `⊤`; the bump radius must be a finite `δ' ≤ δ/2`, as written.
- `A = ⊤` in the lower bounds: `⊤ * 0 = 0`, and a bound with `⊤` implies the bound with `1`. Harmless.
- `amalgamENorm Φ` for a `Φ` that is not measurable: `x ↦ ess sup_{B₁(x)}|Φ|` is lower semicontinuous, so `exists_envelope` holds.
- `synthesis` has the value `0` only if the series diverges, which does not happen for localized families and bounded `c`.
- (14), (15) are printed with `≍`; the upper bounds are automatic for molecules (Section 2.5), so lower bounds are enough.
- `liminf`/`limsup` give the strongest form of Corollary 1.2.

**Degenerate cases.** `d = 0`: 1.1, 1.3, 3.2, 5.1, 5.3, 5.4, 7.1, 7.2 and the density theorem hold; Corollary 1.2, Example 7.4 and the counterexample to Theorem 1.3 fail (`Λ` a point), and they have `1 ≤ d`. `g = 0`: all the conditions of 5.1 are false; those of 5.4 hold exactly for `Λ = ∅`. `Λ = ∅`: `W(∅) = {∅}`; 5.4 and 7.2 are trivially true, 5.1 is false for every condition. Lemma 5.6 without `g ≠ 0` is true.

**Theorem 3.2, uniform.** The matrices are right: `A_{jγ} = ⟨w_γ,F_j⟩`, `B_{γj} = ⟨F_j,w_γ⟩`; envelope `Θ(u) = ∫Φ_W(v)Φ(v-u)dv`; `y_j-σγ = -σ(γ-σy_j)`. The constant is chosen before `J, y, F, p, q`, which `propositionA_1_uniform` and `IsWilsonBasis.exists_norm_equiv` allow. Theorem 3.2 (a) follows from the uniform version and `exists_envelope` (Lean).

**Section 5.** The transposes in the two applications of `ClosedRange` are right, with the conjugations as written. (iv) ⇒ (v), (vi) ⇒ (iii) of 5.1 are right (up to 4). The TFAE follows from the lemmas of the file (Lean, up to linearity). The shorter (iv) ⇒ (v) of 5.4 is right: `⟨C*_{g,Γ}c,h⟩ = c_λ` with `‖h‖_{M¹} ≤ C` independent of `λ`; the separation of `λ` from the other points of `Γ` is enough and `g ≠ 0` follows from `V_gh_n(λ_n) = 1`. Corollary 5.3: `|⟨f,π(z)(g-π(u)g)⟩| ≤ M ω` with `M < ∞`, strict inequality from the choice of `z`; `hδ` is used for `ofReal δ = δ`.

**Density.** Signs, Moyal and the three estimates of the core lemma are right, uniformly in `w`; `0 ≤ s_λ ≤ 1` for frames and `s_λ = 1`, integrand in `[0,1]` for Riesz sequences. The dilation formulas are right, also for value `⊤` and dimension `0`.

**Main.** Order of quantifiers in `exists_uniform_lowerFrameBound` and `remark7_3` is that of the paper (`A, B` before `n`). Theorem 7.1 follows from the uniform bound, Lemma 6.7 (b) and Theorem 5.1 (Lean); the supremum over `τ_n(Λ)` and over `Λ` agree. Theorem 7.2: Lemma 6.8 (a) applies with points of the subsequence. Corollary 1.2: `α_n > 1` for (a), `α_n < 1` for (b). Example 7.4: the image avoids the odd annuli, whose width tends to `∞`; true for every `Λ`.

**Claimed errors of the paper** (against the PDF):
| Claim | Result |
|---|---|
| Lemma 5.6, modulus missing | **wrong**, see 1 |
| (20) does not tend to 0; Corollary 5.3 vacuous as printed (`d ≥ 1`) | right (p. 403) |
| Corollary 1.2 (b): `α_n > 1`, `D⁺(α_nΛ) = α_n^{2d}` | right (p. 391); the density is `α_n^{-2d}` |
| Theorem 1.3 without "relatively separated" | right: p. 392 has only `Λ ⊆ ℝ^{2d}`, and `Λ = ℝ^{2d}` is a counterexample |
| Corollary 1.2 needs `d ≥ 1` | right (implicit in the paper) |
| A.3 (b), order of the entries of `B` | right (p. 424): `C_W S*` has the entries `⟨f_λ,g_γ⟩`; no effect on the proof |
| Lemma 2.2 (b), phase factor | right (p. 397) |
| (12), prefactors | right by computation: `C_{g,Λ}π(-z) = κ(-z)C_{g,Λ+z}` (text only, page not viewed) |
