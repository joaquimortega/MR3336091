# F. Characterizations (`Frames`, `Riesz`) — Section 5

`(w_γ)` is a Wilson basis with index set `Γ_W`.

**Constants.** `IsGaborPFrame`, `IsGaborPRiesz` give `A : ℝ≥0∞`, possibly `⊤`; `ClosedRange` takes `δ : ℝ≥0`: use `(min A 1).toNNReal`.
**Phase.** `π(z)π(-z) = e^{2πi ξ·x}` for `z = (x,ξ)`, not the identity (`distShift_distShift_neg`). When something is shifted by `-z` and back, multiply the coefficients (or the function) by this unimodular constant; norms do not change.
**TFAE.** The indices of `List.TFAE.out` start at `1`: Theorem 1.3 is `(theorem5_1 hφ hg hΛ).out 1 7`.

## `Frames`
* **(iii) ⇔ (iv).** `A_{γa} = ⟨π(a)g,w_γ⟩`, `γ ∈ Γ_W`, `a ∈ Λ`; the columns are bounded in `ℓ¹` (analysis bound with `p = 1`). `C_W C*_{g,Λ}c = Ac`, so (iv) says that `A : ℓ¹(Λ) → ℓ¹(Γ_W)` is onto. For `b ∈ ℓ^∞(Γ_W)` and `u = ∑conj(b_γ)w_γ ∈ M^∞`, `conj⟨u,π(a)g⟩ = ∑_γA_{γa}b_γ`. So (iii) says that the transpose is bounded below. Use `ClosedRange`.
* **(iv) ⇒ (v).** Let `Λ + z_n → Γ`, `f ∈ M¹`. Apply (iv) with bounds to `π(-z_n)f`, shift with (12) and correct the phase: `f = C*_{g,Λ+z_n}c^n`, `‖c^n‖₁ ≤ C‖f‖_{M¹}`. By `exists_subseq_tendsto_discrete` (`M = S = C‖f‖`) a subsequence converges to `c ∈ ℓ¹(Γ)`. For each `z` the function `a ↦ ⟨π(a)g,π(z)g⟩ = conj V_g(π(z)g)(a)` is a test function (Lemma 2.1 (a)). So `⟨f,π(z)g⟩ = ∑_{Λ+z_n}c^n_a⟨π(a)g,π(z)g⟩ → ∑_Γc_b⟨π(b)g,π(z)g⟩ = ⟨C*_{g,Γ}c,π(z)g⟩`. `g ≠ 0` because (iii) holds and `M^∞ ≠ 0`. Hence `f = C*_{g,Γ}c`: (iv) for `Γ`, and so (iii) for `Γ`. (`Γ` is relatively separated.)
* **(v) ⇒ (vi)**: linearity.
* **(vi) ⇒ (iii).** If (iii) fails there are `f_n` with `‖f_n‖_{M^∞} = 1` (norm of the window `φ`) and `sup_Λ|V_gf_n| ≤ 1/(n+1)`. Choose `z_n` with `|V_φf_n(z_n)| ≥ 1/2`; `h_n = π(-z_n)f_n`. Subsequences: `h_n → h` weak-star, `Λ-z_n → Γ ∈ W(Λ)`. `|V_φh(0)| ≥ 1/2`, so `h ≠ 0`. For `γ ∈ Γ`, `λ_n-z_n → γ`: `|V_gh(γ)| = lim|V_gh_n(λ_n-z_n)| = lim|V_gf_n(λ_n)| = 0` (last statement of Lemma 2.1). Contradiction with (vi) for `h` and `0`.
* **Theorem 5.1**: (i) ⇔ (ii with `p = 2`) is `isGaborFrame_iff_two`; Corollary 3.3.
* **Theorem 1.3**: from it (NOTEBOOK: the hypothesis that `Λ` is relatively separated is missing in the paper). **Counterexample**: for `Λ = ℝ^{2d}` all weak limits are dense and `V_gf` is continuous; the system is not a frame by Lemma 2.2 (a).
* **Remark 5.2**: `isRelativelySeparated_lattice`, `weakLimits_lattice` and `modStft_distShift`.
* **Corollary 5.3** (modulus corrected). If `G(g,Λ)` is not a frame there are `Γ ∈ W(Λ)` and `f ≠ 0` in `M^∞` with `V_gf = 0` on `Γ`. `hole Γ ≤ δ` and `Γ` is closed, so each `z` has `γ ∈ Γ` with `|z-γ| ≤ δ`. `M = ‖V_gf‖_∞ ∈ (0,∞)`; choose `z` with `|V_gf(z)| > ωM` (`ω < 1`). `u = γ-z`, `π(z)π(u) = θπ(γ)`: `|V_gf(z)| = |⟨f,π(z)(g-π(u)g)⟩| ≤ M‖V_g(π(z)(g-π(u)g))‖₁ ≤ Mω` by (19) and (10).

## `Riesz`
* **Lemma 5.6.** `rel Λ_n ≤ N` by (4). Choose `a_n ∈ Λ_n` with `|c^n_{a_n}| ≥ 1/2`. `c̃^n = twist(-a_n)c^n` on `Λ_n - a_n`, `C*_{g,Λ_n-a_n}c̃^n = π(-a_n)C*_{g,Λ_n}c^n`. Lemma 4.5 (b): `Λ_n-a_n → Γ` for a subsequence, `sep Γ ≥ δ`. `exists_subseq_tendsto_discrete`: `c̃^n → c₀`. With a bump supported in `B_{δ'}(0)`, `δ' ≤ δ/2`, equal to `1` at `0`: `∑c̃^n_aϕ(a) = c̃^n_0`, of modulus `≥ 1/2`, so `c₀ ≠ 0`. For each `z`, `⟨C*_{g,Γ}c₀,π(z)g⟩ = lim⟨C*_{g,Λ_n-a_n}c̃^n,π(z)g⟩ = 0`, bounded by `C‖C*_{g,Λ_n}c^n‖_{M^∞}‖g‖_{M¹}`. If `g ≠ 0` this gives `C*_{g,Γ}c₀ = 0`; if `g = 0` it is trivial.
* **(iii) ⇔ (iv).** `A_{aγ} = ⟨w_γ,π(a)g⟩`: `C_{g,Λ}f = A C_Wf`, so (iv) says that `A : ℓ¹(Γ_W) → ℓ¹(Λ)` is onto; its columns are bounded, `∑_a|A_{aγ}| ≤ C rel(Λ)‖w_γ‖_{M¹}` (`exists_lpNorm_analysisOp_le`, `p = 1`) and `‖w_γ‖_{M¹} ≤ 2^d‖Φ_W‖₁` (`IsWilsonBasis.exists_isLocalizedFamily`); the transpose applied to `c` is the conjugate of `C_WC*_{g,Λ}(conj c)`.
* **(iv) ⇒ (v)** (shorter than the paper: the lower bound comes directly from the interpolating functions). Let `Λ+z_n → Γ`, `λ ∈ Γ`, `λ_n ∈ Λ+z_n`, `λ_n → λ`. By (iv) with bounds, (12) and a correction of the phase there are `h_n ∈ M¹`, `‖h_n‖_{M¹} ≤ C`, `V_gh_n(λ_n) = 1`, `V_gh_n = 0` on `(Λ+z_n)\{λ_n}`. A subsequence converges in `σ(M¹,M⁰)` to `h`, `‖h‖_{M¹} ≤ C`, `V_gh_n → V_gh` uniformly on compact sets. So `V_gh(λ) = 1`, and `V_gh(γ) = 0` for `γ ∈ Γ\{λ}` (points `γ_n → γ` are different from `λ_n` for large `n`). For `c ∈ ℓ^∞(Γ)`, `⟨C*_{g,Γ}c,h⟩ = ∑_γc_γconj V_gh(γ) = c_λ`, thus `|c_λ| ≤ C'‖C*_{g,Γ}c‖_{M^∞}` with `C'` independent of `λ`.
* **(vi) ⇒ (iii)**: Lemma 5.6 with `Λ_n = Λ`, after normalization of a sequence that contradicts (iii) (`IsLocalizedFamily.synthesis_smul`).

## Implementation notes

See "Implementation notes" in the docstrings of the modules.
