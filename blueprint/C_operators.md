# C. Operators and geometry (`TimeFrequency/Operators`, `Geometry`) — Section 2.5

## `Operators`
`Φ_s,j(z) = Φ(z - y s j)`; the majorant `K(j,z) = ∑_s Φ(z - y s j)`. By `Loc.exists_tsum_le` `sup_z ∑_j K(j,z) ≤ |S| C N ‖Φ‖_W` (the arguments are `z - y`, use the reflected envelope, `Loc.amalgamNorm_comp_neg`), and `sup_j ∫ K(j,z) dz ≤ |S| ‖Φ‖_W`. For measurability replace `Φ` by `sup₁ Φ`. Schur's test for `ℓ^p`–`L^p` is in `Localization/Amalgam` (`eLpNorm_tsum_mul_le`, `lpE_lintegral_mul_le`; `Series` has the ready-made `Loc.exists_schur_sup1`, see `IsLocFamily`). If `S` is empty all the `F_j` are `0` a.e.; otherwise `J` is countable (`Loc.IsRelSep.countable`).
* `isFeichtinger`: `V_φ F_j ∈ L¹`, `isFeichtinger_iff`.
* Analysis: `‖φ‖²|⟨f,F_j⟩| ≤ ∫|V_φ f| K(j,·)`, Schur. The constant depends on `|S|, N, Φ, φ` only.
* Synthesis: `|∫ F_j ψ| ‖φ‖² = |∫ V_φ F_j conj V_φ(conj ψ)| ≤ ∫ K(j,z)|V_φ(conj ψ)(z)|dz`, so `∑_j |c_j||∫F_jψ| ≤ C‖c‖_∞‖V_φ(conj ψ)‖₁`, a continuous seminorm of `ψ` (`exists_stftCLM`). This defines `f ∈ 𝓢'`.
* `hasSum_distStft`: `ψ = conjShift z φ`. Bound of the norm: Schur.
* `hasSum_modPairing`: `⟨f,h⟩ = ‖φ‖^{-2}∫∑_j c_j V_φF_j conj V_φ h`, exchange (majorant `‖c‖_∞ K |V_φ h|`), Moyal for each `j`.
* `exists_synthesis_eq_lp`: for finite sums `‖∑ c_jF_j‖₂ ≤ C‖c‖₂` (`modNorm_two` and the bound with `p = 2`), so the net of finite sums is Cauchy in `L²`; its limit represents the synthesis.
* Gabor: `Φ = ‖V_φ g‖ₑ`, `|V_φ(π(a)g)(z)| = |V_φ g(z-a)|`, Lemma 2.1 (a).
* The bounds with `rel Λ`: the Schur constants are `C rel Λ` and `C`; if `Λ ≠ ∅` then `rel Λ ≥ 1`, so both are `≤ C rel Λ`; if `Λ = ∅` both sides are `0`. The factor `‖g‖_{M¹}`: `‖φ‖²|V_φ g| ≤ |V_φ g| * |V_φ φ|` gives `‖V_φ g‖_W ≤ C_φ‖V_φ g‖₁` (`lintegral_iSup_lconvolution_le`).
* (12): `π(z)π(a)g = e^{-2πi a₂·x}π(a+z)g` by (7); both sides are determined by their transforms, `hasSum_distStft` (reindex by `a ↦ a + z`). The second identity is `modStft_distShift` with `-z`. For `distShift_synthesisOp` take any `φ ≠ 0` (`exists_schwartz_eLpNorm_two_eq_one`). NOTEBOOK: the printed prefactors `e^{±2πi xξ}` of the second identity do not agree.

## `Geometry`
* **Lemma 2.2 (a).** The frame inequality for some `f ≠ 0` gives `g ≠ 0`. *Relatively separated*: `V_g g` is continuous and `V_g g(0) = ‖g‖² > 0`, so `|V_g g| ≥ c > 0` on `B_r(0)`; with `f = π(z)g`, `c² #(Λ ∩ B_r(z)) ≤ ∑|V_g g(λ-z)|² ≤ B‖g‖²`; cover `B₁` by finitely many balls of radius `r`. *Relatively dense*: if not, for each `n` there is `z_n` with `Λ ∩ B_n(z_n) = ∅`. Let `φ` be a Gaussian, `f = π(z_n)φ`: `A‖φ‖² ≤ ∑_{|λ-z_n| ≥ n}|V_g φ(λ-z_n)|² ≤ C N ∫_{|u| ≥ n-1} sup₁|V_g φ|² → 0`, because `|V_g φ(u)| = |V_φ g(-u)|` and `lintegral_iSup_stft_sq_lt_top` (`Loc.exists_tsum_indicator_le` with `Θ = |V_gφ|²`).
* **Lemma 2.2 (b).** NOTEBOOK: `‖π(λ_n)g - π(γ_n)g‖ → 0` in the paper is not justified and false in general, because of the phase in (7): it needs a unimodular factor. For `λ ≠ γ`, `u = γ - λ`, `π(λ)π(u) = θ π(γ)`, `|θ| = 1`. With `c = θδ_γ - δ_λ`: `2A ≤ ‖θπ(γ)g - π(λ)g‖² = ‖π(u)g - g‖²`. By strong continuity there is `δ > 0` with `‖π(u)g - g‖² < 2A` for `|u| < δ`; so `|λ - γ| ≥ δ`.
* Translations: `|V_g f(a+z)| = |V_g(π(-z)f)(a)|` up to a unimodular factor and `‖π(-z)f‖₂ = ‖f‖₂`; for Riesz sequences `π(z)` is unitary and changes the coefficients by unimodular factors.
* `isGaborFrame_iff_two`: `f ∈ M²` is a function `h ∈ L²`, `modNorm φ 2 f = ‖φ‖₂‖h‖₂`, `modStft φ g f a = V_g h(a)`; the upper bound is the bound of the analysis operator.
* `isGaborRieszSequence_iff_two`: (⇐) finite sequences are in `ℓ²`, upper bound of the synthesis. (⇒) density of finite sequences: `exists_synthesis_eq_lp`.

## Implementation notes

See "Implementation notes" in the docstrings of the modules.
