# B. Time–frequency analysis (`TimeFrequency/{Shift,SchwartzWindow,Feichtinger,Reproducing,Pairing,WeakStar}`) — Section 2.4

`φ, φ'` are Schwartz functions; `*` is the convolution in `ℝ^{2d}` of functions with values in `[0,∞]`; `sup₁ F(x) = sup_{B₁(x)} F`; `W` is the amalgam norm with suprema. In this Mathlib `eLpNorm f p = ∞` if `f` is not a.e. strongly measurable, and `eLpNorm_mono*` asks for the measurability of the smaller function. Young's inequality is `MeasureTheory.eLpNorm_lconvolution_le` in `TauCeti.Analysis.Convolution.Young` (import it).

## `Shift`
Coordinates of the phase space; `toProd` is measure preserving (`EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`, `PiLp.volume_preserving_ofLp`, `WithLp.volume_preserving_ofLp`, `measurePreserving_sumPiEquivProdPi`). The transform is the one of `TauCeti.Analysis.Fourier.STFT.Basic` (`shift`, `stft`, window first, `⟪shift z g, f⟫`): prove `stft_eq_tauCeti` first and transfer continuity, `|V_g f| ≤ ‖g‖‖f‖`, Moyal (`integral_inner_stft`), strong continuity (`continuous_shift`).
* (7): `π(z)π(w)f(t) = e^{2πi ξ_z·t} e^{2πi ξ_w·(t - x_z)} f(t - x_z - x_w)`.
* `stft_tfShift`: `⟨π(z)f, π(w)g⟩`, substitution `t ↦ t + x_z` in the integral (no integrability needed).
* `norm_stft_swap`: `⟨f, π(z)g⟩ = conj ⟨π(z) g, f⟩ = conj(phase · ⟨g, π(-z) f⟩)`.
* `eLpNorm_stft`: Moyal with `k = g`, `h = f`.
* `integral_stft_mul_stft`: Moyal for the pairs `(g,f)` and `(k, π(z)h)`, with `V_h(π(w)k)(z) = ⟨π(w)k, π(z)h⟩ = conj V_k(π(z)h)(w)`.
* `ae_eq_zero_of_stft_eq_zero`: `eLpNorm_stft`.

## `SchwartzWindow`
* `conjShift_apply`: `smulLeftCLM_apply` with temperate growth of `t ↦ e^{-2πi ξ·t}`.
* `exists_stftCLM`: `V_φ ψ(x,ξ) = ∫ ψ(t) conj φ(t-x) e^{-2πi ξ·t} dt`. The function `(x,t) ↦ ψ(t) conj φ(t-x)` is the tensor product `(s,t) ↦ conj φ(s) ψ(t)` (`prodSMulCLM`) composed with the linear automorphism `(x,t) ↦ (t-x,t)`; then the partial Fourier transform in `t` (`partialFourierSnd`, on `WithLp 2 (E × D)`, while `prodSMulCLM` is on `D × E`: a linear equivalence is needed in between), then the linear isometry of `Phase d` with `WithLp 2 (Rd × Rd)`.
* `exists_synthesisCLM`: `SΨ(t) = ∫ G(x,t) dx`, `G(x,t) = (𝓕₂Ψ)(x,t) conj φ(t-x)`; `𝓕₂` the partial Fourier transform in `ξ`; the factor `conj φ(t-x)` has temperate growth in `(x,t)`; `∫ G(x,t) dx` is the partial Fourier transform in `x` at the frequency `0`, that is the composition with the affine embedding `t ↦ (0,t)`.

## `Feichtinger`
* `enorm_stft_mul_le`: `integral_stft_mul_stft` and `|V_h(π(w)k)(z)| = |V_h k(z-w)|`.
* `lintegral_iSup_lconvolution_le`: `sup_{y ∈ B₁(x)} ∫ F(w)G(y-w)dw ≤ ∫ F(w) sup₁G(x-w) dw`, Tonelli (`sup₁ G` is lower semicontinuous, `Loc.measurable_sup1`).
* `isFeichtinger_schwartz`: `V_φ φ` is a Schwartz function.
* `isFeichtinger_iff`. (⇒) `g ≠ 0` a.e. There is `k ∈ 𝓢` with `⟨k,g⟩ ≠ 0` (density). `|⟨k,g⟩||V_φ g| ≤ |V_g g| * |V_φ k| ∈ L¹ * L¹`. (⇐) `‖φ‖² |V_g g| ≤ |V_φ g| * |V_g φ|` and `|V_g φ(z)| = |V_φ g(-z)|`.
* Sums, multiples, shifts: from `isFeichtinger_iff` with a fixed `φ` (Gaussian).
* **Lemma 2.1 (a).** `‖φ‖²|V_φ f| ≤ |V_φ f| * |V_φ φ|` with `V_φ f ∈ L¹`, `V_φ φ ∈ 𝓢 ⊆ W`, so `V_φ f ∈ W`. Then `‖φ‖²|V_g f| ≤ |V_φ f| * |V_g φ|` with `V_g φ ∈ L¹` and `V_φ f ∈ W`. Continuity: `continuous_stft`.
* `lintegral_iSup_stft_sq_lt_top`: `sup₁|V_g f| ‖φ‖² ≤ |V_φ f| * sup₁|V_g φ|`, `L² * L¹ ⊆ L²` (Young, `TauCeti` `eLpNorm_lconvolution_le`).
* `tendsto_eLpNorm_stft_tfShift_sub`: the integrand tends to `0` for each `v` (strong continuity in `L²`) and is bounded by `sup₁|V_h g|(v-z) + |V_h g(v-z)|` for `|w-z| < 1`; dominated convergence. `tendsto_modulusM1`: `z = 0`.
* **`two_le_printedModulusM1`** (NOTEBOOK: (20) is wrong as printed). Let `u = (0,η)`, `0 < |η| ≤ δ`, `z = (x,0)` with `x = η/(2|η|²)`. By (7), `π(z+u) = e^{2πi η·x} π(z)π(u) = -π(z)π(u)`, so `π(z+u)g - π(z)g = -π(z)(π(u)g + g)` and its norm is `‖V_g(π(u)g + g)‖₁ ≥ 2‖V_g g‖₁ - ‖V_g(π(u)g - g)‖₁ → 2‖V_g g‖₁` as `η → 0`. Finally `1 = ‖V_g g‖₂² ≤ ‖V_g g‖_∞ ‖V_g g‖₁ ≤ ‖V_g g‖₁`.

## `Reproducing`
* Continuity and growth of `z ↦ f(conjShift z φ)`: `z ↦ conjShift z φ` is continuous into `𝓢` (`continuous_compSubConstCLM` of Tau Ceti for translations; seminorm estimate for modulations), and each seminorm of `conjShift z φ` is `≤ C(1+|z|)^N`.
* **`apply_integral_conjShift`**: `f` is bounded by finitely many seminorms. Embed `𝓢` in a Banach space of weighted jets for these seminorms, extend `f` by Hahn–Banach, and use that Bochner integrals commute with continuous linear maps. The model is `integral_smul_weightedJetCLM_…` in `TauCeti/Analysis/Distribution/TemperedDistribution/Regularization`.
* **`apply_mul_eq_integral`**. For `h ∈ 𝓢`: `‖φ‖² h(t) = ∫ V_φ h(z) π(z)φ(t) dz`: the right side is a Schwartz function by `exists_synthesisCLM` (for the conjugate window) and both sides have the same inner products with every `k ∈ 𝓢` by Fubini and Moyal. Take `h = conj ψ`, conjugate: `‖φ‖²ψ = ∫ conj V_φ(conj ψ)(z) conjShift z φ dz`, and apply the previous lemma with `Ψ = conj V_φ(conj ψ) ∈ 𝓢`.
* `eq_of_distStft_eq`: from it.
* `exists_isRepresentedBy`: `Lp.toTemperedDistribution`.
* **`exists_dist_of_eLpNorm_lt_top`**: `conj V_φ(conj ψ)(z) = ∫ ψ π(z)φ = V_{conj φ}ψ(x,-ξ)` is a continuous linear map of `ψ` into `𝓢(ℝ^{2d})`; compose with the tempered distribution of `F ∈ L^p`. With `ψ = conjShift z φ` this gives the formula of `V_φ f`; `|V_φ f| ≤ |F| * |V_φ φ|` and Young give `f ∈ M^p`.
* `distStft_mul_eq_integral`, `enorm_distStft_mul_le`: `apply_mul_eq_integral` with `ψ = conjShift z φ'`.
* `exists_modNorm_le`: Young with `V_{φ'}φ ∈ L¹`. `exists_modNorm_le_of_le`: Hölder gives `‖V_φ f‖_∞ ‖φ‖² ≤ ‖V_φ f‖_p ‖V_φ φ‖_{p'}`, and `‖V_φφ‖_{p'} ≤ max(‖·‖₁,‖·‖_∞)`; then `‖F‖_q ≤ ‖F‖_p^{p/q}‖F‖_∞^{1-p/q}`.
* `memMod_two_iff`: (⇐) `eLpNorm_stft`. (⇒) `F = V_φ f ∈ L²`, `h` = weak integral `‖φ‖^{-2}∫ F(z)π(z)φ dz` (Riesz representation, or `adjoint` in Tau Ceti `adjoint_analysis`), compare with `apply_mul_eq_integral`.
* `memMod_one_iff`: `M¹ ⊆ M² = L²` and `isFeichtinger_iff`.
* `memModZero_iff`: (⇐) `V_φψ ∈ 𝓢 ⊆ C₀` and uniform limits. (⇒) `F = V_φ f ∈ C₀`; choose `Ψ ∈ C_c^∞(ℝ^{2d})` with `‖F - Ψ‖_∞ ≤ ε`; `ψ = ‖φ‖^{-2}∫ Ψ(z)π(z)φ dz ∈ 𝓢`, and `‖V_φ(f - ψ)‖_∞ ≤ ‖φ‖^{-2} ε ‖V_φφ‖₁`.

## `Pairing`
* The estimate: Hölder. Bilinearity: integrability by Hölder.
* `modPairing_conj_schwartz`: `apply_mul_eq_integral`. `modPairing_eq`: Moyal.
* `modStft_schwartz`: the previous with `ψ = conjShift z φ'`.
* `enorm_modStft_mul_le`: `|V_φ(π(z)g)(w)| = |V_φ g(w-z)| = |V_g φ(z-w)|`. `continuous_modStft`: `tendsto_eLpNorm_stft_tfShift_sub` and the estimate.
* **(19)**: `‖φ‖²∫ V_g f(z) conj V_g h(z) dz = ∫∫ V_φ f(w) conj V_φ(π(z)g)(w) conj V_g h(z) dw dz`; Fubini (`V_φ f` bounded, `|V_φ g(w-z)||V_g h(z)|` integrable); the inner integral `∫ V_g h(z) V_φ(π(z)g)(w) dz = ‖g‖² V_φ h(w)` by `integral_stft_mul_stft`.
* `modPairing_eq_of_ne_zero`: (19) with `g = φ'`, and `modStft_schwartz`.
* `enorm_distStft_le_modStft`: (19) with `h = π(z)φ`. `exists_eLpNorm_modStft_equiv`: Young with the two pointwise estimates. `eq_zero_of_modStft_eq_zero`: from it.
* **`exists_distShift`**: `f'(ψ) = f(s ↦ e^{2πi ξ·(s+x)} ψ(s+x))`, a continuous linear map of `𝓢` composed with `f`.
* `distShift_distShift`, `distShift_distShift_neg`: compare the transforms (`eq_of_distStft_eq`).
* `modStft_distShift`: insert `V_φ(π(z)f)(v) = phase · V_φ f(v-z)` in the integral of the pairing, substitute, and use (7), as in `stft_tfShift`.

## `WeakStar`
* **Lemma 2.1 (b).** (⇒) `h = π(z)g` gives pointwise convergence. `|V_g f(z) - V_g f(w)| ≤ C‖f‖_{M^∞}‖π(z)g - π(w)g‖_{M¹}` gives equicontinuity of the bounded sequence, so the convergence is uniform on compact sets. (⇐) (19) and dominated convergence with the majorant `C|V_g h| ∈ L¹`.
* **Lemma 2.1 (c).** `M¹ ⊆ M^∞` with bounded inclusion. (⇒) `π(z)g ∈ M¹ ⊆ M⁰`; as in (b). (⇐) by (b), `V_φ f_n → V_φ f` uniformly on compact sets; `∫ V_φ f_n conj V_φ h`, `h ∈ M⁰`: outside a large ball `|V_φ h| ≤ ε` and `‖V_φ f_n‖₁ ≤ M`.
* **Compactness.** `V_φ f_n` is uniformly bounded (`M^p ⊆ M^∞`) and equicontinuous (as above). Arzelà–Ascoli and a diagonal argument (`TauCeti.Topology.ContinuousMap.Ascoli`, used in `Loc`): `V_φ f_{k(n)} → F` uniformly on compact sets, `‖F‖_p ≤ M` by Fatou (`p < ∞`) or pointwise. `f` = the distribution of `‖φ‖^{-2}F` (`exists_dist_of_eLpNorm_lt_top` with `p = ∞`); by dominated convergence in `distStft_mul_eq_integral`, `V_φ f = F`.
* **`(M¹)* = M^∞`**: `f(ψ) = l(conj ψ)`; continuous because `ψ ↦ V_φ(conj ψ) ∈ L¹` is continuous on `𝓢`; `|V_φ f(z)| = |l(π(z)φ)| ≤ C‖V_φφ‖₁`. `l = ⟨f,·⟩` on `𝓢` by `modPairing_conj_schwartz`, and on `M¹` by density: for `h ∈ M¹` choose `Ψ ∈ C_c^∞` near `V_φ h` in `L¹`, `ψ = ‖φ‖^{-2}∫Ψ π(z)φ ∈ 𝓢`, `‖V_φ(h-ψ)‖₁ ≤ C‖V_φ h - Ψ‖₁`. Uniqueness: test with `π(z)φ`.
* **`(M⁰)* = M¹`**: define `f` in the same way from the values on `𝓢`. For `G ∈ C_c^∞(ℝ^{2d})`, `h_G = ∫ G π(z)φ ∈ 𝓢`, `|∫ V_φ f conj G| = |l(h_G)| ≤ C‖V_φφ‖₁‖G‖_∞`, so `V_φ f ∈ L¹`. Equality on `M⁰` by density (`memModZero_iff`).

## Implementation notes

See "Implementation notes" in the docstrings of the modules.
