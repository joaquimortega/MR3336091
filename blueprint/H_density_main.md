# H. Density theorem and main results (`Density`, `Main`) — Sections 1 and 7

## `Density`
The density theorem is quoted in the paper ([31], [5]); it is proved here for all windows of `L²`.
* Dilations: `#(rΛ ∩ B_R(z)) = #(Λ ∩ B_{R/r}(z/r))`, `|B_R| = r^n|B_{R/r}|`.
* **Core lemma.** Let `Λ` be relatively separated, `g_λ = π(λ)g`, `e_λ ∈ L²` with `‖e_λ‖ ≤ C` and `∑|⟨u,e_λ⟩|² ≤ C²‖u‖²`; `s_λ = ⟨e_λ,g_λ⟩`; `φ` a Gaussian with `‖φ‖ = 1`, `u_z = π(z)φ`. Then `|∫_{B_R(w)}∑_λ⟨u_z,g_λ⟩⟨e_λ,u_z⟩dz - ∑_{λ∈Λ∩B_R(w)}s_λ| ≤ ε(R)|B_R|`, with `ε(R) → 0` independent of `w`.
  Proof. By Moyal `∫⟨u_z,g_λ⟩⟨e_λ,u_z⟩dz = s_λ`. The difference is `∑_{λ∉B_R}∫_{z∈B_R} - ∑_{λ∈B_R}∫_{z∉B_R}`. Fix `r > 0`.
  (1) Pairs with `|z-λ| ≥ r`, `z ∈ B_R`: Cauchy–Schwarz in `λ`: `≤ ∫_{B_R}(∑_{|z-λ|≥r}|V_φg(z-λ)|²)^{1/2}C dz ≤ C η(r)|B_R|`, `η(r)² = C'N∫_{|u|≥r-1}sup₁|V_φg|² → 0` (`lintegral_iSup_stft_sq_lt_top`).
  (2) Pairs with `|z-λ| ≥ r`, `λ ∈ B_R`: Cauchy–Schwarz in `z`: `≤ #(Λ∩B_R)·‖V_φg 1_{|u|≥r}‖₂·C ≤ C''|B_R|ζ(r)`, `R ≥ 1`.
  (3) Pairs with `|z-λ| < r`, one in `B_R(w)` and the other not: `λ` is in the annulus `R-r ≤ |λ-w| < R+r`, with at most `C N|B_{R+r+1}\B_{R-r-1}| = o(|B_R|)` points, and each integral is `≤ ‖V_φg_λ‖₂‖V_φe_λ‖₂ ≤ C‖g‖`.
  Let `R → ∞` and then `r → ∞`. In Lean `ε(R)` is a supremum over `w`. The bound `#(Λ ∩ S)|B₁| ≤ N|S + B₁|` used in (3) is `encard_mul_volume_ball_le` in `Sets`; the normalized `φ` is `exists_schwartz_eLpNorm_two_eq_one`.
* **Frames.** `Λ` is relatively separated (2.2 (a)). Construction: `C : L² → ℓ²(Λ)`, `Cu = (⟨u,g_λ⟩)`, `S = C*C`, `⟨Su,u⟩ ≥ A‖u‖²`, so `S` is invertible (Lax–Milgram); `∑|⟨u,e_λ⟩|² = ‖CS^{-1}u‖² = ⟨S^{-1}u,u⟩ ≤ ‖u‖²/A`, and `‖e_λ‖ ≤ A^{-1/2}` with `u = e_λ`. `S = ∑⟨·,g_λ⟩g_λ` is positive and invertible, `e_λ = S^{-1}g_λ`: `u = ∑⟨u,g_λ⟩e_λ`, Bessel bound `1/A`, and `0 ≤ s_λ ≤ 1`: with `u = e_λ`, `s_λ = ⟨e_λ,g_λ⟩ = ⟨S e_λ,e_λ⟩ = ∑_μ|⟨e_λ,g_μ⟩|² ≥ |⟨e_λ,g_λ⟩|² = s_λ²`. The integrand is `‖u_z‖² = 1`. So `|B_R| ≤ #(Λ∩B_R(w)) + ε(R)|B_R|`: `D⁻ ≥ 1`.
* **Riesz sequences.** `Λ` is separated (2.2 (b)). Construction: `T : ℓ²(Λ) → L²`, `Tc = ∑c_λg_λ`, `‖Tc‖² ≥ A‖c‖²`, `T*T` invertible, `e_λ = T(T*T)^{-1}δ_λ`, `P = T(T*T)^{-1}T*`. In the closed span `V` of the `g_λ` there is a biorthogonal system `e_λ ∈ V`, `⟨e_λ,g_μ⟩ = δ_{λμ}`, with Bessel bound `1/A`; `P u = ∑⟨u,e_λ⟩g_λ` is the orthogonal projection on `V`; the integrand is `conj ⟨Pu_z,u_z⟩ = ‖Pu_z‖² ∈ [0,1]` and `s_λ = 1`. So `#(Λ∩B_R(w)) ≤ |B_R|(1+ε(R))`: `D⁺ ≤ 1`.

## `Main`
* **`exists_uniform_lowerFrameBound`** (proof of Theorem 7.1). `Λ` is relatively separated and relatively dense (Lemma 2.2). If the statement is false, for each `m` there are infinitely many `n`; choose `n_m` strictly increasing and `f_m ∈ M^∞`, `‖f_m‖ = 1`, `sup_{a∈Λ}|V_gf_m(τ_{n_m}(a))| ≤ 1/(m+1)`. As in (vi) ⇒ (iii): `|V_φf_m(z_m)| ≥ 1/2`, `h_m = π(-z_m)f_m → h ≠ 0`, `Λ_{n_m}-z_m → Γ` (Lemmas 6.7 (b), 4.5 (b)), `Γ ∈ W(Λ)` by Lemma 6.8 (b), `V_gh = 0` on `Γ`. Contradiction with (vi) of Theorem 5.1.
* **Remark 7.3**: for `n ≥ n₀` the families `(π(τ_n(a))g)_{a∈Λ}`, possibly with repetitions, are localized families with the same envelope and the same `N` (`exists_isRelSep`, `exists_isLocalizedFamily_gabor`). `theorem3_2a_uniform` from `p = ∞` to `p = 2`; upper bound: `exists_lpNorm_modPairing_le`; `M² = L²`.
* **Theorem 7.1**: the supremum over the set `τ_n(Λ)` is the supremum over `a ∈ Λ`, so `G(g,τ_n(Λ))` is an `∞`-frame; `rel(τ_nΛ) < ⊤`; Theorem 5.1.
* **Theorem 7.2** as in the paper. `Λ` is separated. If the conclusion fails, for a subsequence `G(g,Λ_n)` is not a Riesz sequence and `inf sep Λ_n > 0` (6.7 (a)); by Theorem 5.4 (iii) there are `c^n`, `‖c^n‖_∞ = 1`, `‖C*_{g,Λ_n}c^n‖_{M^∞} ≤ 1/n`; Lemma 5.6 and Lemma 6.8 (a) give `Γ ∈ W(Λ)` and `c ≠ 0` with `C*_{g,Γ}c = 0`; contradiction with (vi).
* **Theorem 1.1**: `S_n = T_n-T_n(0)` satisfies Remark 6.5. The frame and Riesz properties do not change if `Λ` is translated (`isGaborFrame_translate_iff`, `isGaborRieszSequence_translate_iff` in `Geometry`: `norm_stft_tfShift`; for Riesz sequences `π(z)` is unitary and changes the coefficients by unimodular factors).
* **Corollary 1.2.** NOTEBOOK: `d ≥ 1` is needed. (a) If `D⁻(Λ) ≤ 1`, let `α_n = 1+1/(n+1)`, `T_nz = α_nz`: for large `n` `G(g,α_nΛ)` is a frame, but `D⁻(α_nΛ) = α_n^{-2d}D⁻(Λ) < 1` (`d ≥ 1`). (b) If `D⁺(Λ) ≥ 1`, let `α_n = 1-1/(n+2)`: `D⁺(α_nΛ) = α_n^{-2d}D⁺(Λ) > 1`. NOTEBOOK: the paper takes `α_n > 1` and writes `D⁺(α_nΛ) = α_n^{2d}`.
* **Example 7.4.** `q = 1+1/(n+1)`. The image does not meet the annuli `q^{2l+1} ≤ |z| < q^{2l+2}`: points of them go to `[q^{2l+2},q^{2l+3})`, the others do not move. The width `q^{2l+1}(q-1) → ∞`, so (`d ≥ 1`) there are balls of any radius without points. `isRelativelyDense_iff_lowerDensity`, Lemma 2.2 (a).

## Implementation notes

See "Implementation notes" in the docstrings of the modules.
