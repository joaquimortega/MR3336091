# Notebook: corrections, clarifications and simplifications

Paper: K. Gröchenig, J. Ortega-Cerdà, J. L. Romero, *Deformation of Gabor systems*, Adv. Math. 277 (2015) 388–425.
Page numbers are those of the journal. The main results are correct. One statement needs an additional hypothesis (Theorem 1.3), and one definition has to be changed (the modulus of continuity (20), for Corollary 5.3).

## Corrections

**1. Theorem 1.3 (p. 392): `Λ` must be relatively separated.** For `Λ = ℝ^{2d}`, `d ≥ 1`, every weak limit is dense in `ℝ^{2d}` and `V_g f` is continuous, so all the maps `f ↦ (⟨f, π(γ)g⟩)_{γ ∈ Γ}` are one-to-one; but `G(g, ℝ^{2d})` is not a frame. The hypothesis is present in Theorem 5.1, from which Theorem 1.3 follows. Formalized: `theorem1_3`, `theorem1_3_counterexample`.

**2. Formula (20) and Corollary 5.3 (pp. 403–404): the modulus of continuity.** With the printed definition `ω_δ(g) = sup_{|z-w| ≤ δ} ‖π(z)g - π(w)g‖_{M¹}` it is not true that `ω_δ(g) → 0`. By (7), `π(z+u) = e^{2πi x·η}π(z)π(u)` for `z = (x,ξ)`, `u = (0,η)`, and the phase takes the value `-1` for suitable `x`, however small `η` is.
So `‖π(z+u)g - π(z)g‖_{M¹} = ‖π(u)g + g‖_{M¹}`, which is close to `2‖g‖_{M¹} ≥ 2`. Thus `ω_δ(g) ≥ 2` for all `δ > 0` if `‖g‖₂ = 1`, and the hypothesis `ω_δ(g) < 1` of Corollary 5.3 is never satisfied. The correct definition is `ω_δ(g) = sup_{|u| ≤ δ} ‖π(u)g - g‖_{M¹}`.
The proof of the corollary needs one change: `|⟨f, π(z)g⟩| = |⟨f, π(z)g - θπ(γ)g⟩|` for every `θ`, and `θ` is chosen so that `θπ(γ) = π(z)π(γ-z)`. Formalized: `corollary5_3`, `two_le_printedModulusM1`.

**3. Lemma 2.2 (b), proof (p. 397).** For the same reason `‖π(λ_n)g - π(γ_n)g‖₂` need not tend to 0 when `|λ_n - γ_n| → 0`. One has to use `δ_{λ_n} - θ_nδ_{γ_n}` with unimodular `θ_n` such that `θ_nπ(γ_n) = π(λ_n)π(γ_n-λ_n)`. The lemma is correct.

**4. Corollary 1.2 (b), proof (p. 391).** `D⁺(αΛ) = α^{-2d}D⁺(Λ)`, not `α^{2d}D⁺(Λ)`. So one takes `α_n < 1`, `α_n → 1` (and `α_n > 1` in part (a)). The corollary needs `d ≥ 1`.

**5. Beurling densities (p. 391).** The minimum need not be attained, and for a general set the limit is a lower limit: `D⁻(Λ) = liminf_{R→∞} inf_z #(Λ ∩ B_R(z))/|B_R|`, `D⁺(Λ) = limsup_{R→∞} sup_z #(Λ ∩ B_R(z))/|B_R|`.

**6. Formula (4) (p. 393).** `rel(Λ) ≲ sep(Λ)^{-d}` fails for large `sep(Λ)`, because `rel(Λ) ≥ 1` if `Λ ≠ ∅`. The correct estimate is `rel(Λ) ≲ max(1, sep(Λ)^{-d})`, and this is what is used. Example: `Λ = {0, Re₁}` has `rel(Λ) = 1` for `R ≥ 2`, and `sep(Λ)^{-d} = R^{-d} → 0`.

**7. Formula (12) (p. 396).** The second identity must be `C_{g,Λ}π(-z) = κ(-z)C_{g,Λ+z}`, without the factors `e^{±2πixξ}`.

**8. Formula (13) (p. 397).** "a.e. `z ∈ ℝ^d`" must be "a.e. `z ∈ ℝ^{2d}`".

**9. Proposition A.1 (p. 416): suprema.** The values `Θ(λ - σγ)` at given points are used, so the norm of the envelope must be `∫ sup_{B₁(x)}|Θ| dx`, with suprema and not essential suprema (an envelope that is `0` almost everywhere can have any value at the points `λ - σγ`). With essential suprema the proposition is false: for `d = 1`, `Θ = 2·1_ℤ` has norm `0` and is an envelope for every matrix on `ℤ × ℤ` with entries at most `2`. Take columns with disjoint supports, the column `m ≥ 1` with `m` entries equal to `1/m` (and the others with one entry `1`): then `‖Ac‖₁ = ‖c‖₁`, but `‖Ae_m‖₂ = m^{-1/2}`. In the application `Θ` is continuous and both norms are equal.

**10. Appendix A.1 (p. 416).** The inverse of `σ ∈ {-1,1}^d` is `σ`, not `-σ`.

**11. Proof of Theorem 3.2 (pp. 423–424).** In (a), "bounded below on `ℓ^p(Λ)`" must be `ℓ^p(Γ)`. In (b), `B_{γ,λ} = ⟨f_λ, g_γ⟩`, and `Θ*(σx) = Θ*(x)`.

**12. The space `W(M,L^∞)` (p. 394).** Its elements are not complex measures `μ : B(ℝ^d) → ℂ`: they are finite only on bounded sets (for example `Ш_Λ`).

**13. Misprints.** End of the proof of Theorem 5.1 (iv) ⇒ (v), p. 402: `M^∞(∞)` must be `M^∞(ℝ^d)`. Remarks 6.5 and 6.6: `z ∈ ℝ^{2d}`, `y ∈ ℝ^{2d}` must be `ℝ^d`.

## Clarifications

- **Modulation spaces.** The elements of `M^p(ℝ^d)` are tempered distributions with `V_φ f ∈ L^p`; the Schwartz window `φ ≠ 0` is a parameter of the statements, and the independence of `φ` is proved. The windows `g ∈ M¹(ℝ^d)` are functions with the condition of the introduction, `g ∈ L²`, `V_g g ∈ L¹`; the equivalence with (11) is proved (`memMod_one_iff`).
- **Duality.** `(M¹)* = M^∞` and `(M⁰)* = M¹` are proved (`existsUnique_modPairing_eq`, `existsUnique_distPairing_eq`). So "one-to-one on `(M¹)*`" in Theorem 1.3 is "one-to-one on `M^∞`".
- **Constants.** The constants in Theorem 3.2 and Proposition A.1 do not depend on `p`, and depend only on the envelope, on the relative separation and on the given lower bound (Remarks A.2 and A.4): `propositionA_1_uniform`, `theorem3_2a_uniform`, `theorem3_2b_uniform`.
- **Remark 7.3.** The sum is over `λ ∈ Λ`, so it counts the points of `Λ_n` with multiplicity; the maps `τ_n` need not be one-to-one if `Λ` is only relatively separated.
- **Lemma 6.4.** The hypotheses on `T_n` are: `T_n` continuous, with a weak derivative that is locally integrable. `Λ` can be any set. Remark 6.6 is proved with its weaker hypothesis, and Lemma 6.4 is a special case.
- **Theorem 1.1.** The maps `T_n` are differentiable, with no continuity of the derivative.
- **Lemmas 6.7 (c) and 6.8** hold for every set `Λ`, relatively separated or not.
- **Example 7.4** holds for every set `Λ`.
- **Empty sets and `d = 0`.** The statements are true in these cases, except where `d ≥ 1` is written.

## Results that the paper quotes or leaves to the reader, proved here

- Lemmas 4.4 and 4.5, whose proofs are omitted in the paper; the equivalence between weak convergence and convergence of `Ш_{Λ_n}` for uniformly separated sets.
- The density theorem of Ramanathan and Steger and its version for Riesz sequences, for all windows in `L²` (`one_le_lowerDensity`, `upperDensity_le_one`).
- The existence of Wilson bases with a window in the Schwartz class, and that they give isomorphisms `M^p ≅ ℓ^p`.
- Lemmas 2.1 and 2.2 (a), the bounds of the analysis and synthesis operators, the independence of the window of the modulation spaces, and the duality of the modulation spaces.
- Morrey's inequality for weak derivatives (from the case of `C¹` functions in Tau Ceti), and the closed range theorem for operators on `ℓ¹`.

## Simplifications and deviations

- **Proposition A.1, step 1.** Lipschitz functions are enough: `φ_k(x) = ∏ᵢ hat(ε|x_i| - k_i)`, `k ∈ ℕ^d`, `hat(s) = max(0, 1-|s|)`. The invariance under `G` and (35) are then immediate.
- **Proposition A.1, steps 4 and 5.** The sums over `s ∈ G·j - G·k` are replaced by integrals of the local supremum of `Θ`; the sum over `j` with `|j-k| ≥ 4` is bounded by `C∫_{|u| > 1/ε} sup_{B₁(u)}Θ`.
- **Theorem 5.4, (iv) ⇒ (v).** The interpolating functions give the lower bound directly: `c_λ = ⟨C*_{g,Γ}c, h_λ⟩`, so `|c_λ| ≤ ‖h_λ‖_{M¹}‖C*_{g,Γ}c‖_{M^∞}`. It is not necessary to prove that `C_{g,Γ}` is onto.
- **Closed range theorem.** It is applied to matrices between `ℓ¹` spaces, through the coefficients of a Wilson basis.
- **Compactness of measures.** In Theorem 5.1 and Lemma 5.6 the measures are discrete, on sets that converge weakly; the compactness follows from that of a countable product of discs.
- **Lemma 6.7 (c).** The proof is for a finite-dimensional normed space, without coordinates; the idea (move towards `z` with steps of controlled length) is that of the paper.
- **Density theorem.** One lemma gives both inequalities: the integral over a ball of `∑_λ⟨π(z)φ, π(λ)g⟩⟨e_λ, π(z)φ⟩` is `∑_{λ ∈ B_R}⟨e_λ, π(λ)g⟩ + o(R^{2d})`, for the canonical dual frame or the biorthogonal system `(e_λ)`.
