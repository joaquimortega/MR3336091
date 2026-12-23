# Quality pass (Tau Ceti filters)

Four passes by agents that had not written the code (`GUIDE_quality.md`), and a final one on the whole project.

**Results**
* `#lint in GaborDeformation`: 0 errors in 881 declarations with 14 linters. The build has no warning with the Mathlib standard linter set. No linter is suppressed.
* No proof is longer than 100 lines and no file longer than 1500. Every declaration has a docstring.
* 42 main theorems, axioms `propext`, `Classical.choice`, `Quot.sound` only.

**Duplicates removed.** The files were written at the same time, so some facts were proved more than once. Now there is one public copy: `enorm_le_eLpNorm_top_of_continuous`, `inner_toLp_eq_integral_mul_conj`, `integral_mul_conj_self`, `enorm_stft_tfShift`, `Phase.continuous_pos`, `Phase.continuous_freq` (`Shift`),
`integral_norm_sq_pos_of_ne_zero`, `not_ae_eq_zero_of_ne_zero` (`SchwartzWindow`), `amalgamNorm_stft_lt_top`, `lintegral_lintegral_mul_sub` (`Feichtinger`), `eLpNorm_le_of_enorm_mul_le` (`Reproducing`), `lpNorm_top_eq_iSup`, `lpNorm_one_eq_tsum` (`Sets`), `lpNorm_two_sq` (`Operators`), `Loc.lpE_const_mul_le` (`Localization/Tools`),
and the part common to Theorems 3.2, 5.1 and 5.4 (`WilsonMatrix`).

**Replaced by library results.** `Function.hasTemperateGrowth_exp_inner_mul_I` (Tau Ceti), `Finsupp.indicator`, `ENNReal.pow_rpow_inv_natCast`, `ENNReal.lt_iff_exists_nnreal_btwn`. The libraries were searched by name and keyword, and with `exact?` for some of the short lemmas only.

**Hypotheses removed.** Unused instances in several lemmas of `Sets`, `Measures`, `Deformation`; `φ ≠ 0` in `exists_lpNorm_modPairing_le`; `Fintype` in the definition `reflect`.

**Left as they are.** `Sjostrand.tent` on `ℝ` is a case of `Loc.hat` on a normed space. `exists_half_lt_enorm_distStft` (`Main`) is proved again inside a proof of `Frames`. Two hypotheses are not logically necessary but the proofs use them: `φ ≠ 0` in `modPairing_mul_eq_integral` and `f ∈ M^∞` in `TendstoWeakStar.tendsto_modStft`.
