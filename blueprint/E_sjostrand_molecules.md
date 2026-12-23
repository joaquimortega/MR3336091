# E. Sjöstrand's lemma, closed range, molecules (`Sjostrand`, `ClosedRange`, `Molecules`) — Appendix A, Section 3

## `Sjostrand` (Proposition A.1, steps 1–8 of the paper)
`G = {±1}^ι`, `n = |ι|`. All sums are over the index types `I` (points `x_i`) and `J` (points `y_j`). `C` denotes constants that depend on `n, N, Θ, C₀` only. Work with `Loc.lpE` and `‖·‖ₑ`. Replace `Θ` by `sup₁ Θ` when measurability is needed.

**Step 1. Partition of unity** (simplification: Lipschitz functions are enough). `hat(s) = max(0, 1-|s|)`. For `ε > 0`, `k ∈ ℕ^ι`: `φ_k(x) = ∏_i hat(ε|x_i| - k_i)`. This is the function `∑_{j∈G·k}ψ(εx-j)` of the paper for `ψ = ∏ hat`. Then: `0 ≤ φ_k ≤ 1`; `φ_k(σx) = φ_k(x)`; `∑_{k∈ℕ^ι}φ_k = 1` (`∑_{m∈ℕ}hat(s-m) = 1` for `s ≥ 0`); at most `2^n` of the `φ_k(x)` are not `0`, so `Φ = ∑φ_k² ≥ 2^{-n}` (Cauchy–Schwarz) and `max_k φ_k(x) ≥ 2^{-n}`; `|φ_k(x)-φ_k(y)| ≤ ε∑_i|x_i-y_i|`, hence (35): `|φ_k(x)-φ_k(y)| ≤ min(1, nε|x-σy|)` for **every** `σ ∈ G`. If `φ_k(x) ≠ 0` then `|ε|x_i| - k_i| < 1` for all `i`.

**Step 2. Commutators.** After multiplying `A` we may take `C₀ = 1`. `c ∈ ℓ^q ⊆ ℓ^∞`. `φ_k c` (values `φ_k(y_j)c_j`) has finite support, so it is in `ℓ^p`. With `c = ∑_jφ_j·(φ_jc)/Φ`,
`‖φ_kc‖_p ≤ ‖Aφ_kc‖_p ≤ ‖φ_kAc‖_p + ∑_j‖[A,φ_k]φ_jΦ^{-1}(φ_jc)‖_p ≤ ‖φ_kAc‖_p + 2^n∑_jV_{jk}‖φ_jc‖_p`, (36)
`V_{jk}` = Schur norm (sum of the two suprema) of the matrix with entries `‖A_{ab}‖φ_j(y_b)|φ_k(x_a)-φ_k(y_b)|`. Schur's test is `lpE_tsum_mul_le` in `Localization/Amalgam`; for the infinite sum over `j` in the triangle inequality use `Loc.lpE_lintegral_le` with the counting measure on `ι → ℕ`; `lpE_lt_top_of_finite_support`, `lpE_lt_top_of_le`, `isRelSep_coe` are in `Series`.

**Sums over `b`.** `Loc.exists_tsum_le` and `Loc.exists_tsum_indicator_le` bound `∑Θ(y_j-z)`; for `∑_bΘ(x_a-σy_b)` apply them to `u ↦ Θ(-u)` and `-S` (`Loc.amalgamNorm_comp_neg`).

**Step 3.** By (35) the entries are `≤ ∑_σΘ_ε(x_a-σy_b)`, `Θ_ε(u) = Θ(u)min(1,nε|u|)`. So `V_{jk} ≤ C‖Θ_ε‖_W` (`Loc.exists_tsum_le`; `(σy_b)_b` is relatively separated with the same `N`; `|x-σy| = |σx-y|`), and `‖Θ_ε‖_W → 0` as `ε → 0` by dominated convergence.

**Steps 4, 5. Off-diagonal terms** (simplification: integrals instead of the sums `ε(s)`). Let `|j-k|_∞ ≥ 4`. Then `φ_jφ_k = 0`, and the entries are `‖A_{ab}‖φ_j(y_b)φ_k(x_a)`. If it is not `0`, then `ε|(y_b)_i| ∈ (j_i-1,j_i+1)`, `ε|(x_a)_i| ∈ (k_i-1,k_i+1)`; so for every `σ` there are `τ,τ' ∈ G` with `|ε(x_a-σy_b) - (τk-τ'j)|_∞ < 2`. Hence, for `ε ≤ 1`,
`∑_b(…) ≤ ∑_σ∑_{τ,τ'}∑_bΘ(x_a-σy_b)1[|ε(x_a-σy_b)-(τk-τ'j)|_∞<2] ≤ C∑_{τ,τ'}∫_{|εu-(τk-τ'j)|_∞<3}sup₁Θ(u)du`
(`Loc.exists_tsum_indicator_le`), a bound that does not depend on `a`; the same for `∑_a`. For fixed `k,τ,τ'` each `u` belongs to at most `6^n` of the sets as `j` varies, and since `|τk-τ'j|_∞ ≥ |k-j|_∞ ≥ 4` they are contained in `{ε|u|_∞ > 1}`. So `∑_{j:|j-k|_∞≥4}V_{jk} ≤ C∫_{|u|_∞>1/ε}sup₁Θ → 0`, uniformly in `k`. The bound is symmetric in `j,k`. The terms `|j-k|_∞ < 4` are at most `7^n`. Together `‖V‖_{Schur} → 0` as `ε → 0`.

**Step 6.** Fix `ε` with `2^n‖V‖_{Schur} ≤ 1/2`; `ε` does not depend on `p, q, A`. With `X_k = ‖φ_kc‖_p`, `(X_k) ∈ ℓ^q` by step 7, so `‖X‖_q ≤ 2‖(‖φ_kAc‖_p)_k‖_q`.

**Step 7.** The number of points `y_b` (or `x_a`) with `φ_k ≠ 0` is `≤ N'`: they are in `2^n` balls of radius `(√n+1)/ε`; take `N' ≥ 1`. So `N'^{-1}‖φ_ka‖_q ≤ ‖φ_ka‖_p ≤ N'‖φ_ka‖_q` for all `p,q`. And `2^{-n}‖a‖_q ≤ ‖(‖φ_ka‖_q)_k‖_q ≤ ‖a‖_q` for `q < ∞` (`2^{-nq} ≤ ∑_kφ_k^q ≤ 1`, Tonelli) and for `q = ∞`.

**Step 8.** `‖c‖_q ≤ 2^nN'‖X‖_q ≤ 2^{n+1}N'‖(‖φ_kAc‖_p)‖_q ≤ 2^{n+1}N'^2‖Ac‖_q`.

NOTEBOOK: the norm of the envelope needs suprema (with essential suprema the proposition is false), and `σ^{-1} = σ`, not `-σ`.

`propositionA_1`: `Θ ↦ ‖Θ‖ₑ`, inclusion maps of `Λ`, `Γ`, `N` = the larger `rel`.

## `ClosedRange`
`T : ℓ¹(J) → ℓ¹(I)` (`lp (fun _ ↦ ℂ) 1`), `(Tc)_i = ∑_jA_{ij}c_j`, `‖T‖ ≤ M`. Functionals of `ℓ¹(I)`: `l(b) = ∑a_ib_i` with `a_i = l(e_i)`, `‖l‖ = ‖a‖_∞`, `(l∘T)(c) = ∑_j(∑_iA_{ij}a_i)c_j`.
* `exists_preimage_of_lower_bound`. Claim: every `b` with `‖b‖ < δ` is in `K = closure T(closedBall 0 1)`. `K` is closed, convex and balanced. If `b ∉ K`, Hahn–Banach gives `l` and `u` with `Re l ≤ u < Re l(b)` on `K`; as `K` is balanced `|l(Tc)| ≤ u` for `‖c‖ ≤ 1`, so `δ‖l‖ ≤ ‖l∘T‖ ≤ u < ‖l‖‖b‖`: contradiction. Then for `b ≠ 0` there is `c₁`, `‖c₁‖ ≤ (5/4)δ^{-1}‖b‖`, `‖b-Tc₁‖ ≤ ‖b‖/4`; iterate: `c = ∑c_m`, `‖c‖ ≤ (5/4)(4/3)δ^{-1}‖b‖ ≤ 2δ^{-1}‖b‖`.
* `exists_lower_bound_of_surjective`: open mapping (`ContinuousLinearMap.exists_preimage_norm_le`): `e_i = Tc`, `‖c‖ ≤ C`; `a_i = l(Tc) = ∑_j(Aᵗa)_jc_j`, so `|a_i| ≤ C‖Aᵗa‖_∞`.

## `Molecules`
Fix a Wilson basis `(w_γ)`, with envelope `Φ_W`, and `C_W` its norm equivalence constant.
* **Theorem 3.2 (a), uniform.** `A_{jγ} = ⟨w_γ,F_j⟩`. For `c ∈ ℓ^p(Γ)`, `f = ∑c_γw_γ ∈ M^p`, `⟨f,F_j⟩ = ∑_γA_{jγ}c_γ` (`hasSum_modPairing`), `‖f‖_{M^p} ≈ ‖c‖_p`. So the lower bound for `F` on `M^p` and the one for `A` on `ℓ^p` are equivalent, with constants that do not depend on `p`. Envelope: `‖φ‖²|A_{jγ}| ≤ ∑_σ∫Φ_W(z-σγ)Φ(z-y_j)dz = ∑_σΘ(y_j-σγ)`, `Θ(u) = ∫Φ_W(v)Φ(v-u)dv`, in `W` (`Loc.amalgamNorm_lconv_sup1_lt_top`, reflection). Here `σγ = (γ₁,σγ₂)`, and the sum over `{±1}^d` is at most the sum over `{±1}^{2d}`. Proposition A.1 with `x_j = y_j`, `y_γ = γ`.
* **(b), uniform.** `B_{γj} = ⟨F_j,w_γ⟩` (NOTEBOOK: the paper writes the entries in the other order). `C_W(∑c_jF_j) = Bc`. `|B_{γj}| ≤ ∑_σΘ(y_j-σγ)`; since `σ² = 1`, `y_j-σγ = -σ(γ-σy_j)`, so with `Θ♯(x) = ∑_{τ∈G}Θ(τx)`, `|B_{γj}| ≤ ∑_σΘ♯(γ-σy_j)`; `-σ ∈ G`.
* `exists_envelope`: let `g₀, Φ` be as in (13). `Φ̃(u) = ess sup_{B₁(u)}|Φ|` is measurable, integrable, and `|V_{g₀}F_a(w)| ≤ Φ̃(w-a)` for all `w` by continuity. `‖g₀‖²|V_gF_a(z)| ≤ ∫Φ̃(w-a)|V_gg₀(z-w)|dw`, and `V_gg₀ ∈ W`.
* `isMolecules_gabor`: `Φ = |V_gg|`; if `g = 0` use a Gaussian window and `Φ = 0`.
* Theorem 3.2: with `g = φ` in `exists_envelope` the family is localized; replace `A` by `min(A,1)`. Corollary 3.3: special case.

## Implementation notes

See "Implementation notes" in the docstrings of the modules.
