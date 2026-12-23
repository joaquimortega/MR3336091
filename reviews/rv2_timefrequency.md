# Referee 2: time–frequency analysis, operators, geometry, Wilson bases

Scope: time–frequency and modulation-space part of `Defs.lean`; `TimeFrequency/*`; `Geometry`; `Wilson/*`; documents B, C, D.
"Lean" = checked in `scratch/rv2/t1.lean`, `t2.lean` (elaborate without errors; they use the sorried lemmas of the project and, where said, a local `sorry`). "Num" = `scratch/rv2/num.py`. The rest was checked by hand.

## Verdicts

| Module | Verdict |
|---|---|
| `Defs` (Sections 2.4, 2.5, A) | accept |
| `Shift` | accept |
| `SchwartzWindow` | accept |
| `Feichtinger` | accept |
| `Reproducing` | accept |
| `Pairing` | accept after majors 1, 2 (unused hypotheses) |
| `WeakStar` | accept |
| `Operators` | accept after major 3 (unused hypotheses); minors 4, 7–9 |
| `Geometry` | accept |
| `Wilson/Line`, `Space`, `Isomorphism` | accept |

**No blocker. I found no false statement.** The three majors are true statements with hypotheses that the documented proof never uses. `GUIDE_impl` tells an implementer to stop on that.

## Majors

1. `enorm_modStft_mul_le` (Pairing). `hg : IsFeichtinger g` is unused: the proof is `‖∫‖ₑ ≤ ∫⁻‖·‖ₑ`, `norm_stft_tfShift`, `norm_stft_swap`, all without hypotheses; for `φ = 0` the left side is `0`. Lean: proved without `hg`. **Fix:**
   ```lean
   theorem enorm_modStft_mul_le (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z : Phase d) : … (conclusion unchanged)
   ```
2. `modStft_distShift` (Pairing). `hφ`, `hf`, `hg` are all unused: translation of the integral, `integral_const_mul` and (7) need no integrability. Lean: proved without them. **Fix:**
   ```lean
   theorem modStft_distShift (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z w : Phase d) : … (conclusion unchanged)
   ```
3. `modStft_distShift_neg` (Operators). Special case of 2. **Fix:**
   ```lean
   theorem modStft_distShift_neg (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z a : Phase d) : … (conclusion unchanged)
   ```

## Minors

4. `distShift_synthesisOp`: the conclusion does not contain `φ`, so `(hφ : φ ≠ 0)` only says that a nonzero Schwartz function exists. **Fix:** delete `hφ`; in the proof take any nonzero `φ`. (By hand: `hg`, `hΛ`, `hc` are not necessary either, since both series converge or diverge together, but the documented proof uses them. Keep them.)
5. `IsRepresentedBy.modPairing_eq`: only `h ∈ L²` is used (Moyal). **Fix:** `(hh : MemLp h 2)`. Lean: proved in this form (`‖φ‖² ≠ 0` left as a local `sorry`).
6. `enorm_modPairing_mul_le`: true for every `h`, because `eLpNorm` is now `∞` for functions that are not a.e. strongly measurable. Lean: proved without `hh`. **Fix:** `(hh : MemLp h 2)`, which keeps the proof short, or delete `hh`.
7. `exists_lpNorm_analysisOp_le`, `exists_modNorm_synthesisOp_le`: the paper has the explicit factor `‖g‖_{M¹}`; here `C` depends on `g` in an unspecified way. The stronger form is true (`‖φ‖²|V_φ g| ≤ |V_φ g| * |V_φ φ|` gives `‖V_φ g‖_W ≤ C_φ ‖V_φ g‖₁`). **Fix:** quantify `∃ C : ℝ≥0, ∀ g …, IsFeichtinger g → …` with bound `C * rel Λ * eLpNorm (stft φ g) 1 * modNorm φ p f`, and the same with `lpNorm p c`. The analysis statement elaborates. No later proof needs it, so the alternative is to record the difference in document C.
8. Missing shared lemmas. `Frames` (iv ⇒ v) needs `π(z)π(-z)f = phase · f` and must move the phase into the coefficients; only `synthesis_sub` exists. **Fix:** add to `Pairing`
   ```lean
   theorem distShift_distShift (z w : Phase d) (f : 𝓢'(Rd d, ℂ)) : distShift z (distShift w f) =
     Complex.exp (-(2 * Real.pi * Complex.I * (⟪w.freq, z.pos⟫ : ℝ))) • distShift (z + w) f
   ```
   (Lean: proved from `exists_distShift` and `eq_of_distStft_eq`, with the existence of a nonzero Schwartz function as a local `sorry`), and to `Operators` `synthesis F (a • c) = a • synthesis F c` for localized families and bounded `c`.
9. `IsLocalizedFamily` with `S` empty. The statements stay true (all `F j = 0` a.e.), but `J` need not be countable, and the Schur lemmas `Loc.eLpNorm_tsum_mul_le`, `Loc.lpE_lintegral_mul_le` need `[Countable J]`, which comes from `IsRelSep` for some `s`. **Fix:** one line in document C ("if `S` is empty all `F_j = 0` a.e.; otherwise `J` is countable by `Loc.IsRelSep.countable`"), or add `[Nonempty S]` (both uses, `Unit` and `Fin d → ℤˣ`, are nonempty).
10. `exists_distShift`, second clause: `MemLp h 2 →` is not needed (substitution in `∫ h ψ`). **Fix:** delete it.
11. Names in the documents:
    * B, `Shift`: `EuclideanSpace.volume_preserving_measurableEquiv` does not exist. Use `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp` or `PiLp.volume_preserving_ofLp`; for products `WithLp.volume_preserving_ofLp`.
    * C: `eLpNorm_tsum_mul_le`, `lpE_lintegral_mul_le` are in `Localization/Amalgam`, not `Series`. `Series` has the ready-made `Loc.exists_schur_sup1`.
    * B: Young's inequality is `MeasureTheory.eLpNorm_lconvolution_le` in `TauCeti.Analysis.Convolution.Young` (compiled; must be imported).
    * B, `Reproducing`: `integral_smul_weightedJetCLM_…` is private in Tau Ceti: a model only, as the text says.
    * The other quoted names that I looked up exist: `integral_inner_stft`, `continuous_shift`, `partialFourierSnd`, `prodSMulCLM`, `continuous_compSubConstCLM`, `piHilbertBasis`, `adjoint_analysis_analysis`, `Lp.toTemperedDistribution`, `tsum_sq_fourierCoeffOn`, `integral_fintype_prod_eq_prod`, `Finset.prod_univ_sum`, `Real.smoothTransition`, and the `Loc` lemmas. `prodSMulCLM` is on `D × E` and `partialFourierSnd` on `WithLp 2 (E × D)`: a linear equivalence is needed in between.
12. Add to `GUIDE_impl` or document B: in this Mathlib `eLpNorm f p = ∞` if `f` is not a.e. strongly measurable, and `eLpNorm_mono*` asks for measurability of the smaller function. This does not make any statement of my modules false: the transforms involved are continuous.

## What was checked

* **Phases** (hand and Num, errors ≤ 1e-15): `tfShift_tfShift`, `stft_tfShift`, `norm_stft_tfShift_left`, `norm_stft_swap`, `modStft_distShift_neg`. By hand: `twist`, `distShift_synthesisOp`, `exists_distShift`.
* **Conjugations** (hand and Num, errors ≤ 1e-12): `integral_stft_mul_conj_stft`, `integral_stft_mul_stft`, `apply_mul_eq_integral`. By hand: `distStft_mul_eq_integral`, `exists_dist_of_eLpNorm_lt_top`, (19), `modPairing_conj_schwartz`, `modStft_schwartz`, `hasSum_modPairing`, `hasSum_modStft_synthesisOp`, and the arguments `z - w` in all convolution estimates.
* **Degenerate cases**: `d = 0` (one point of mass 1, `cocompact = ⊥`), `g = 0`, `φ = 0` where allowed, `Λ = ∅`, `rel Λ = 0`, `p = ∞`, `modNorm = ∞` (all the constants can be taken `> 0`, so `0 * ∞` does not occur), non-measurable `Φ` and `G`, a lower bound `A = ∞`.
* **Definitions by choice**: `synthesis` is unique (`HasSum.unique`) and is `0` for `Λ = ∅`; `distShift` is determined by its first clause for one `φ ≠ 0`. `modPairing`, `IsWilsonBasis` (including `d = 0`) and `IsLocalizedFamily` (see 9) are right and usable.
* **Wilson basis of the line** (Num): Gram matrix of 59 functions equal to the identity up to 1e-15; Parseval 1.1550364197 against 1.1550364198; with the opposite parity rule the Gram error is 0.84, so the rule (cosine for `l + n` even) is the right one. The proof of Parseval (reflection, `L_{n+1} = U_n`, telescoping) and the coefficients of (51) are correct.

## NOTEBOOK claims, against the PDF

* **(20) and `two_le_printedModulusM1`: confirmed.** The supremum in (20) is over all `z, w ∈ ℝ^{2d}` with `|z-w| ≤ δ`. With `x·η = 1/2`, `π(z+u) = -π(z)π(u)`, and `‖V_g g‖₁ ≥ 1` if `‖g‖₂ = 1`. For the Gaussian, `d = 1`, `|u| = 0.01`: printed 4.000, corrected 0.044. So `lim ω_δ = 0` is false as printed and the hypothesis of Corollary 5.3 is never satisfied for `d ≥ 1`. The corrected modulus suffices for the proof.
* **Second identity of (12): confirmed.** The PDF has `e^{2πixξ} C_{g,Λ} π(-z) = e^{-2πixξ} κ(-z) C_{g,Λ+z}`. The definitions give `C_{g,Λ} π(-z) = κ(-z) C_{g,Λ+z}`, so the prefactors must be equal (Num: the printed identity fails). Probable origin: `π(z)* = e^{-2πixξ} π(-z)` and `κ(z)* = e^{-2πixξ} κ(-z)`, that is, a wrong sign on the left.
* **Lemma 2.2 (b): confirmed.** `|λ_n-γ_n| → 0` does not imply `‖π(λ_n)g - π(γ_n)g‖ → 0`: with `λ_n = (x_n,0)`, `γ_n = (x_n,η_n)`, `x_n·η_n = 1/2`, `η_n → 0`, the norm tends to `2‖g‖`. The lemma is true, and the repair with a unimodular factor in document C is correct and complete.
