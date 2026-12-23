# G. Lipschitz deformations (`Deformation`) — Section 6

* `weakConv`. `Λ = ∅` trivial. Fix `b ∈ Λ`. Given `R, ε`: (a) points `a ∈ Λ ∩ B_R(0)`: `|a-b| ≤ R+|b|`, so by (L1) and `τ_n(b) → b`, `|τ_n(a)-a| ≤ ε` for `n ≥ n₀`, uniformly in `a`. (b) points `τ_n(a) ∈ B_R(0)`: `|τ_n(a)-τ_n(b)| ≤ R+|b|+1`, by (L2) `|a-b| ≤ R'`, then the same.
* Example 6.2: `|(τ_na-τ_nb)-(a-b)| ≤ 2 sup|τ_n-id|`; (L2) with `R' = R+1`.
* Example 6.3: `‖A_nA₀^{-1}-I‖ → 0`; use the next lemma with `ε_n = ‖A_nA₀^{-1}-I‖`.
* `isLipschitzDeformation_of_enorm_sub_le`: `S_n = T_n-id`. Divide `[x,y]` in `m = ⌈|x-y|⌉` parts of length `≤ 1`: `|S_nx-S_ny| ≤ (|x-y|+1)ε_n`. Convergence: `y = 0`. (L1) clear. (L2): when `ε_n ≤ 1/2`, `|x-y| ≤ |T_nx-T_ny|+½|x-y|+½`, so `|x-y| ≤ 2R+1` (this is (24)).
* **Morrey.** For `C¹` functions: `TauCeti.Analysis.Sobolev.Morrey.Basic` on balls (`p : ℝ≥0`, `n < p`). For `p = ∞` use the exponent `n+1` and Hölder on `B₂(x)`. Treat `n = 0` first (there `p < 1` is possible). If `D ∉ L^p(B₂(x))` nothing to prove (`C > 0`). Otherwise mollify: `T_ε = T*ρ_ε`, `ε < 1/2`, is `C^∞`, with derivative `D*ρ_ε` (definition of weak derivative with the test function `ρ_ε(x-·)`), and `‖D*ρ_ε‖_{L^p(B_{3/2}(x))} ≤ ‖D‖_{L^p(B₂(x))}` (`TauCeti.eLpNorm_normed_convolution_restrict_le`, `MeasureTheory/Function/Lp/ApproximateIdentity/Basic`). `T_ε → T` pointwise because `T` is continuous. NOTEBOOK: in Remarks 6.5 and 6.6 `ℝ^{2d}` is a misprint for `ℝ^d`.
* **Remark 6.6**: `T_k-id` has the weak derivative `D_k-I`; Morrey with `ε_k = C sup_y‖D_k-I‖_{L^p(B₂(y))}`; previous lemma. **Lemma 6.4**: `‖·‖_{L^p(B)} ≤ ‖·‖_{L^p}`. **Remark 6.5**: mean value inequality for `T_n-id` (`Convex.norm_image_sub_le_of_norm_fderiv_le`).
* **Lemma 6.7 (a)** as in the paper: `δ = min(sep Λ,1)`, (L2) with `R = δ/2` gives `R'`, (L1) for `R'` with error `< δ/2`; if `|τ_na-τ_nb| < δ/2` with `a ≠ b` then `|a-b| < δ`. So `sep(τ_nΛ) ≥ δ/2`, and `τ_n` is one-to-one on `Λ`.
* **(b)** and the version with multiplicities: `Λ` is a finite union of separated sets (`exists_finite_union`), (a), and (4). Alternative for the version with multiplicities: (L2) with `R = 2` and `Loc.IsRelativelySeparated.exists_encard_inter_closedBall_le`.
* **(c)**: the paper uses cubes and coordinates; in a normed space: `Loc.IsLipschitzDeformation.exists_dist_lt`. Idea: walk from `τ_n(λ)` towards `z` with steps of controlled length; (L1) says that a step in `Λ` in the direction of `z` of length about `4r` decreases the distance to `z` by at least a fixed amount while it is larger than a constant.
* **Lemma 6.8**: as in the paper, `Loc.IsLipschitzDeformation.{weakConv_iff,isWeakLimitSet,isWeakLimitSet_of_isRelativelyDense}` and `mem_weakLimits_iff`.

## Implementation notes
* `weakConv`, `lemma6_7a`, `eventually_injOn` go through the equivalences of `Sets.lean` and the lemmas of `Loc.WeakSets`; `lemma6_7a` uses `Loc.IsLipschitzDeformation.exists_le_dist` (same argument, constant `min 1 (δ/2)`).
* `lemma6_7b` uses `Loc.IsLipschitzDeformation.exists_encard_le` (the (L2) argument) instead of the finite union of separated sets; `exists_isRelSep` is the alternative written above.
* In Morrey the finite exponent is `n+1` for `p = ∞` and `p` itself otherwise; the balls are `B_{3/2}(x)` and `B₂(x)`.
