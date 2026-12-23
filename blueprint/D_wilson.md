# D. Wilson bases (`Wilson/{Line,Space,Isomorphism}`) — Appendix A.2 (quoted in the paper from [14], proved here)

## `Line`
`g(x) = √2 cos(π/2 ν(2|x|))`, `ν = Real.smoothTransition` (`0` for `x ≤ 0`, `1` for `x ≥ 1`, `ν(x)+ν(1-x) = 1`).
* `g` is even, `0` for `|x| ≥ 1/2`. Smooth: near `0` the function `ν(2|x|)` — it is smooth because `ν` vanishes to infinite order at `0`: write `ν(2|x|) = ν(2x) + ν(-2x)` (one of the terms is `0`).
* `x ∈ [0,1/2]`: `g(x)² + g(x-1/2)² = 2cos²(π/2 ν(2x)) + 2cos²(π/2 ν(1-2x)) = 2` since `ν(1-s) = 1-ν(s)`.
* **Norm.** `l = 0`: `∫g² = ∫_0^{1/2}(g(x)²+g(x-1/2)²)dx = 1`. `l ≥ 1`: `2cos² = 1 + cos(4πlx)`, `2 sin² = 1 - cos(4πlx)`, and `∫ g(x-n/2)² cos(4πlx) dx = ∫ g(y)² cos(4πly)dy = ∫_0^{1/2} 2 cos(4πly) dy = 0`.
* **Parseval.** Let `F_n(x) = f(x) g(x-n/2)`, supported in an interval of length `1` with centre `n/2`; `F̂_n(k) = ∫F_n(x) e^{-2πikx}dx`. For `l ≥ 1` the coefficient has modulus squared `½|F̂_n(l) + (-1)^{l+n}F̂_n(-l)|²`, for `l = 0`, `n` even, `|F̂_n(0)|²`. So for fixed `n` the sum over `l` is
  `S_n = ¼ ∑_{k∈ℤ} |F̂_n(k) + (-1)^{k+n}F̂_n(-k)|²` (the term `k = 0` is `0` for odd `n`).
  `(-1)^k F̂_n(-k)` is the Fourier coefficient of the reflection `RF(x) = F(½ - x)` of the 1-periodic extension. By Parseval on the circle (`tsum_sq_fourierCoeffOn` or `tsum_sq_fourierCoeff`), `S_n = ¼‖F_n + (-1)^n RF_n‖² = ½‖F_n‖² + ½(-1)^n Re⟨F_n,RF_n⟩`.
  On the period interval `[n/2-1/2, n/2+1/2]` the reflection maps the upper half to itself by `x ↦ n+½-x` and the lower half to itself by `x ↦ n-½-x`. So `⟨F_n,RF_n⟩ = U_n + L_n`, with `U_n = ∫_{n/2}^{n/2+1/2} f(x) conj f(n+½-x) g(x-n/2) g(n/2+½-x) dx` and `L_{n+1} = ∫_{n/2}^{n/2+1/2} f(x) conj f(n+½-x) g(x-n/2-½) g(n/2-x)dx = U_n` (`g` even). Thus `∑_n (-1)^n(U_n+L_n) = 0` (absolutely convergent: `|U_n| ≤ ‖F_n‖²`), and `∑_n S_n = ½∑‖F_n‖² = ½∫|f|²∑_n g(x-n/2)² = ‖f‖²`.
* **Orthonormality**: Parseval with `f = e_r`: `1 = ‖e_r‖² = ∑_q |⟨e_r,e_q⟩|² ≥ 1 + |⟨e_r,e_q⟩|²` for `q ≠ r`.

## `Space`
`Γ = {γ : pos_i = n_i/2, freq_i = l_i ∈ ℕ, l_i ≥ 1 or n_i even}`; it is in bijection with `Fin d → Index`. `w_γ(t) = ∏_i lineFun(n_i,l_i)(t_i)`, `g(t) = ∏ window(t_i)`, smooth with compact support.
* (51): `lineFun(n,l)(x) = ∑_{σ=±1} a_σ e^{2πiσlx} window(x-n/2)` with `a_σ = 1/2` (`l = 0`), `√2/2` (cosine), `∓ i√2/2` (sine). Expand the product (`Finset.prod_univ_sum`); `|α| ≤ 1`.
* Orthonormality: `integral_fintype_prod_eq_prod` after `volume_preserving` to `Fin d → ℝ`.
* Parseval by induction on `d`, for `f ∈ L²(Fin d → ℝ)`: write `ℝ^{d+1} = ℝ × ℝ^d`; `f_q(t') = ∫ f(s,t') e_q(s) ds` is in `L²(ℝ^d)`; `∑_{q,q'}|∫ f_q e_{q'}|² = ∑_q ‖f_q‖² = ∫∑_q|f_q(t')|²dt' = ∫∫|f|²` (Tonelli). Alternative: `piHilbertBasis` of `TauCeti.Analysis.InnerProductSpace.L2.Pi`.

## `Isomorphism`
* `Γ ⊆ (½ℤ)^d × ℤ^d` is separated (distance `≥ 1/2`).
* Localized family: `|V_φ w_γ(z)| ≤ C∑_σ |V_φ g(z - (γ₁,σγ₂))|`, `Φ = C‖V_φ g‖ₑ ∈ W`; `z ↦ reflectFreq σ z` is an isometry, so the reflected points are separated with the same constants.
* `coeff_synthesis`: `hasSum_modPairing` with `h = w_γ` and orthonormality.
* `synthesis_coeff`: let `ψ ∈ 𝓢`, `h = conj ψ`, `a_γ = ⟨h,w_γ⟩ ∈ ℓ¹` (bound of the analysis operator with `p = 1`). `h = ∑ a_γ w_γ` in `L²` (Parseval), and the series converges absolutely in `M¹` because `‖V_φ w_γ‖₁ ≤ C`. So `⟨f,h⟩ = ∑ conj(a_γ)⟨f,w_γ⟩`, where `conj a_γ = ∫ w_γ ψ`: this is `f(ψ) = ∑⟨f,w_γ⟩∫w_γψ`.
* Norm equivalence: bounds of `Operators` and `synthesis_coeff`.

## Implementation notes

See "Implementation notes" in the docstrings of the modules.
