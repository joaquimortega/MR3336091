# Referee 1: sets, measures, deformation, Sjöstrand, closed range

Read: `Defs` (sets, measures, densities), `Sets`, `Measures`, `Deformation`, `Sjostrand`, `ClosedRange`, documents A, G and the two parts of E, against the PDF (pages 393, 400, 408, 409, 416 looked at as images, the rest in `pdf.txt`).
Experiments in `scratch/rv1/` (`t1.lean` prints the statements with parentheses, `t2.lean` proves the claims of M1 and M2 from the quantified forms, `num.py` tests the partition of unity).

## Verdicts

| Module | Verdict |
|---|---|
| `Defs` (sets, measures, densities) | accept |
| `Sets` | accept |
| `Measures` | accept after M1 |
| `Deformation` | accept after M2 |
| `Sjostrand` | accept (minor points in the text) |
| `ClosedRange` | accept |
| quotes from `Localization` | exist with the content claimed, except m5 and m6 |

No blocker. No statement was found to be false.

## Major

**M1. `weakConv_iff_tendsto_shah`: the hypothesis `hΓ : IsClosed Γ` is redundant.** In (⇒), `Loc.WeakConv.le_dist` gives that `Γ` is separated, whether or not it is closed, so it is relatively separated and closed. In (⇐), `IsRelativelySeparated Γ` is given and implies closed. Checked in Lean (`t_closed`, from `weakConv_iff`). A direct proof does not use `hΓ`, the linter reports it, and `GUIDE_impl` then tells the implementer to stop.
*Fix*: delete `(hΓ : IsClosed Γ)`:
```lean
theorem weakConv_iff_tendsto_shah {Λ : ℕ → Set E} {Γ : Set E} (hΛ : 0 < ⨅ n, sep (Λ n)) :
    WeakConv Λ Γ ↔ IsRelativelySeparated Γ ∧ TendstoAmalgamPos (fun n ↦ shah (Λ n)) (shah Γ)
```
In A, replace "for closed `Γ`" by "`Γ` is closed because it is relatively separated".

**M2. `lemma6_7c`, `lemma6_8a`, `lemma6_8b`: the hypothesis `hΛ : IsRelativelySeparated Λ` is not used.** The proofs that document G prescribes (`Loc.IsLipschitzDeformation.exists_dist_lt`, `isWeakLimitSet`, `isWeakLimitSet_of_isRelativelyDense`) do not need it. The three statements without `hΛ` are proved in `t2.lean` from the quantified forms, and `t_unused` shows that the linter reports the hypothesis. The paper uses it only to have closed sets.
*Fix*: delete `(hΛ : IsRelativelySeparated Λ)` in the three theorems, and add to the docstrings "The paper assumes that `Λ` is relatively separated; this is not needed." Regenerate `GaborChallenge.lean` (it contains the three statements).

## Minor

**m1. A, `exists_subseq_tendsto_discrete`: `r_b` when `Γ = {b}`.** `Metric.infDist b ∅ = 0` in Mathlib, so `r_b = min(1/2, dist(b, Γ\{b})/3)` is `0` and the ball is empty. *Fix*: "choose `r_b ∈ (0, 1/2]` with `Γ ∩ B_{3r_b}(b) = {b}`; it exists because `Γ ∩ B_2(b)` is finite". The balls `B_{r_b}(b)` are then disjoint. In the main part take `η < min(1, min_F r_b)`, so that `F = ∅` is covered.

**m2. A, `weakConv_iff_tendsto_shah`: order in the file.** The text uses Lemma 4.5 (a) and the proof of `exists_subseq_tendsto_discrete`, both stated later. *Fix*: (⇐) use Lemma 4.4 directly (each `Ш_{Λ_n}` is natural-valued with finite norm and support `Λ_n`). (⇒) put before it a private lemma: if `Λ_n → Γ`, `rel Λ_n ≤ N`, `|c^n| ≤ M` and `m_n(b) → c₀(b)` for all `b ∈ Γ`, then the sums converge. Both theorems use it. Add that for large `n` all the points of `Λ_n ∩ B_{r_b}(b)` are at distance `< δ/2` from `b`, so there is exactly one (`r_b` can be larger than `δ/2`).

**m3. A, two facts used everywhere and not written.** (i) A continuous function with compact support satisfies `IsAmalgamTest`. (ii) If `IsAmalgamTest f` and `sup_x μ(B₁(x)) < ∞`, then `f` is integrable for `μ` and `∫|f|dμ ≤ |B₁|⁻¹ sup_x μ(B₁(x)) ‖f‖_W` (Tonelli). Without (ii) the Bochner integrals in Lemmas 4.3 to 4.5 could be the junk value `0`. *Fix*: add both as helper lemmas at the start of the part on Section 4.2.

**m4. A, Lemma 4.3.** Name the library result for "if all vanish, `h = 0` a.e.": `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` (any `μ`, `LocallyIntegrableOn`), and `Measure.measure_compl_support` for `|μ_n|(B_r(x)) = 0`.

**m5. G, Lemma 6.7 (b) with multiplicities.** The alternative "`Loc…exists_encard_le`" bounds the image *set* and does not give `exists_isRelSep`. *Fix*: say "repeat its proof: (L2) with `R = 2` and `Loc.IsRelativelySeparated.exists_encard_inter_closedBall_le`". The other route (finite union, injectivity from (a), (4)) is correct.

**m6. E, `Sjostrand`: places of the quoted lemmas.** Schur's test `lpE_tsum_mul_le` is in `Localization/Amalgam`, not in `Tools` or `Series`. `lpE_lt_top_of_finite_support`, `lpE_lt_top_of_le` and `isRelSep_coe`, needed in Step 2 and for `propositionA_1`, are in `Series`, which `Sjostrand.lean` does not import. *Fix*: `public import GaborDeformation.Localization.Series` in `Sjostrand.lean`, and correct the reference.

**m7. E, Step 2.** `‖∑_j …‖_p ≤ ∑_j ‖…‖_p` is an infinite sum over `ℕ^ι`; `lpE_add_le` is for two terms. *Fix*: quote `Loc.lpE_lintegral_le` with `ν = Measure.count` on `ι → ℕ`.

**m8. E, Step 7, `n = 0`.** The open ball of radius `√n/ε` is empty when `ι` is empty, but there can be `N` points. *Fix*: radius `(√n + 1)/ε`. Also take `N' ≥ 1`.

**m9. E, Steps 3 to 5, sums over `b`.** `Loc.exists_tsum_le` and `exists_tsum_indicator_le` are for `Θ(y_j - z)`. For `∑_b Θ(x_a - σy_b)` apply them to `u ↦ Θ(-u)` and `-S` with `amalgamNorm_comp_neg`. Say so.

**m10. G, Morrey.** `TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt` has `p : ℝ≥0`, so `p = ∞` is not covered. *Fix*: for `p = ∞` use the exponent `n + 1` and Hölder on `B₂(x)`. Quote `TauCeti.eLpNorm_normed_convolution_restrict_le` (`MeasureTheory/Function/Lp/ApproximateIdentity/Basic`, compiled, `1 ≤ p < ∞`) for `‖D*ρ_ε‖_{L^p(B_{3/2})} ≤ ‖D‖_{L^p(B₂)}`. Treat `n = 0` first, since there `p < 1` is possible.

**m11. A, `weakLimits_lattice`.** Add that `L` is separated, because it is a discrete subgroup; this is what makes `Γ` relatively separated and closed. The bounded domain is `ZSpan.fundamentalDomain` (`ZSpan.fundamentalDomain_isBounded`).

**m12. A, `exists_rel_le_sep`.** `E` has no measure in this section. Say that the volumes are for `Measure.addHaar` with the Borel σ-algebra introduced inside the proof.

**m13. Docstrings.** `remark6_6`: "uniformly on the balls of a given radius" but the hypothesis is for every `R > 0` (as in the paper); write "of every radius". `exists_lower_bound_of_surjective`: "and the preimages can be chosen with a uniform bound" is not in the statement; delete it.

**m14. NOTEBOOK tags missing.** These errors of the paper were checked and are real, but the documents do not tag them:
* (4) is false for large separation: `Λ = {0, Re₁}` has `rel = 1` and `sep^{-d} = R^{-d} → 0`.
* Proposition A.1 with `L^∞` norms is false: `d = 1`, `Θ = 2·1_ℤ` has norm `0` and allows any matrix on `ℤ × ℤ` with entries at most `2`. Let the columns have disjoint supports, the column `m` with `m` entries `1/m`: then `‖Ac‖₁ = ‖c‖₁` but `‖Ae_m‖₂ = m^{-1/2}`. The suprema of `amalgamSupNorm` are necessary.
* Appendix A.1, page 416: `σ^{-1} = (-σ₁, …, -σ_d)` is wrong, `σ^{-1} = σ`.
* Section 2.3: the elements of `W(M, L^∞)` are not measures `B(ℝ^d) → ℂ`, only locally finite.
* Remarks 6.5 and 6.6: `ℝ^{2d}` should be `ℝ^d` (misprint).

## What was checked and is correct

* **Parsing.** `⨆ n, rel (Λ n) < ⊤ ∧ …` in `lemma4_5a` is `((⨆ n, rel (Λ n)) < ⊤) ∧ …`; the power in `exists_rel_le_sep` applies to `max 1 (sep Λ)⁻¹`.
* **Degenerate cases.** `E` of dimension `0` (empty spheres: `hausdorffEDist ∅ {0} = ⊤` agrees with the ball form); `Λ = ∅` (`hole = ⊤`, `D⁻ = 0`, `sep = ⊤`); `rel = ⊤` with `‖f‖_W = 0` in (6) (`f = 0`, both sides `0`); `sep = 0` and `sep = ⊤` in (4); empty `I`, `J`, `ι`; `δ⁻¹ * 0`.
* **`eLpNorm`** is `∞` in this Mathlib for functions that are not a.e. strongly measurable. This is harmless here: the functions are continuous or locally integrable.
* **Densities**: both equivalences, with the constants written.
* **Lemmas 4.1, 4.2**: correct; the closures are in the PDF.
* **Lemma 4.4**: both parts correct. In (i) the cover gives `2ε`; the finiteness hypotheses are needed because of the Bochner integral.
* **`isNaturalValued_of_tendsto`**: correct (null spheres, integer limits, stabilization, Lindelöf; an infinite sum of positive integers is `∞`).
* **Lemma 4.5 (a)**: the gliding hump works, also if the `n_k` repeat. **Lemma 4.6**: correct.
* **`exists_subseq_tendsto_discrete`**: statement and proof correct after m1; `Γ` need not be assumed closed.
* **Proposition A.1**, line by line: the functions `φ_k` agree with the ones of the paper for `ψ = ∏ hat`; `∑φ_k = 1`, `Φ ≥ 2^{-n}`, (35) for every `σ` (numerical test for `n = 2`); the commutator and (36); `‖Θ_ε‖_W → 0` by dominated convergence with `sup₁Θ`; the boxes (`< 2`, thickening `< 3` for `ε ≤ 1`, multiplicity `6^n`, `ε|u|_∞ > 1`); the absorption, legitimate because `‖X‖_q < ∞`. `ε` depends on `Θ/C₀, N, n`, and `N'` on `ε, N, n`; so `C` depends only on `Θ, N, C₀` (and `n`), and not on `p, q, A, I, J`. The quantifiers of `propositionA_1_uniform` say this. The changes with respect to the paper have a reason in the text.
* **Closed range**: both statements are true for arbitrary index types; `(5/4)(4/3) = 5/3 ≤ 2`.
* **Deformation**: Examples 6.2 and 6.3, the chain argument (`|x-y| ≤ 2R+1`), Remarks 6.5 and 6.6, Lemmas 6.4, 6.7 and 6.8 are true as stated; Morrey is true also for `n = 0`, `p = ∞` and infinite right side (`C > 0`). The restriction to relatively separated `Λ` in Examples 6.2, 6.3 and Lemma 6.4 is not needed.
* Not formalized: the norm of `W(L^∞, L¹)` as a sum over cubes and the duality `W(C₀, L¹)* = W(M, L^∞)` (Section 2.3). They are not used in the documents of this part.
