/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Tools

/-!
# Series of localized functions and `ℓ^p` norms

Auxiliary results for `StrictDensity.Abstract.Frame`: facts on `lpE`, Schur bounds for
envelopes that need not be measurable, and series `∑ j, c j * φ j` of functions `φ j` localized at
a relatively separated family of points, with bounded coefficients.

Copied from MR4019089, `StrictDensity/Abstract/Frame/Series.lean` (see `VENDORED.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace GaborDeformation.Loc

/-! ## The norms `lpE` -/

section LpE

variable {I J : Type*}

/-- `ℓ^p ⊆ ℓ^q` for `p ≤ q`. -/
theorem lpE_lt_top_of_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {g : J → ℝ≥0∞}
    (h : lpE p g < ∞) : lpE q g < ∞ := by
  have hM : ∀ i, g i ≤ lpE p g := le_lpE hp g
  by_cases hq : q = ∞
  · rw [lpE, ite_eq_left hq]
    exact (iSup_le hM).trans_lt h
  have hp' : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.2 hq)).ne
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp'
  have hrs : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
  have hs : 0 < q.toReal := hr.trans_le hrs
  have hsum : ∑' i, g i ^ p.toReal < ∞ := by
    rw [lpE, ite_eq_right hp'] at h
    exact (ENNReal.rpow_lt_top_iff_of_pos (by positivity)).1 h
  rw [lpE, ite_eq_right hq]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  have hle : ∀ i, g i ^ q.toReal ≤ lpE p g ^ (q.toReal - p.toReal) * g i ^ p.toReal := by
    intro i
    calc g i ^ q.toReal = g i ^ (q.toReal - p.toReal) * g i ^ p.toReal := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hrs) hr.le, sub_add_cancel]
      _ ≤ _ := mul_le_mul' (ENNReal.rpow_le_rpow (hM i) (sub_nonneg.2 hrs)) le_rfl
  refine (tsum_le_tsum hle).trans_lt ?_
  rw [ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hrs) h.ne) hsum

/-- Restricting to a subfamily does not increase the `ℓ^p` norm. -/
theorem lpE_comp_le {p : ℝ≥0∞} {f : I → J} (hf : Function.Injective f) (g : J → ℝ≥0∞) :
    lpE p (fun i ↦ g (f i)) ≤ lpE p g := by
  unfold lpE
  split_ifs
  · exact iSup_comp_le g f
  · exact ENNReal.rpow_le_rpow
      (tsum_comp_le_tsum_of_injective hf fun j ↦ g j ^ p.toReal) (by positivity)

/-- A finitely supported family with finite values has finite `ℓ^p` norm. -/
theorem lpE_lt_top_of_finite_support {p : ℝ≥0∞} (hp : 1 ≤ p) {g : J → ℝ≥0∞}
    (hs : (Function.support g).Finite) (hg : ∀ i, g i ≠ ∞) : lpE p g < ∞ := by
  have h1 : lpE 1 g < ∞ := by
    have h : ∑' i, g i < ∞ := by
      rw [tsum_eq_sum (s := hs.toFinset) fun i hi ↦ by simpa using hi]
      exact ENNReal.sum_lt_top.2 fun i _ ↦ (hg i).lt_top
    simpa [lpE] using h
  exact lpE_lt_top_of_le le_rfl hp h1

end LpE

/-- Associativity of the product of a row, a matrix and a column, under absolute convergence. -/
theorem tsum_mul_tsum_assoc {I J : Type*} (a : I → ℂ) (B : I → J → ℂ) (d : J → ℂ)
    (h : ∑' i, ‖a i‖ₑ * ∑' j, ‖B i j‖ₑ * ‖d j‖ₑ ≠ ∞) :
    ∑' i, a i * ∑' j, B i j * d j = ∑' j, (∑' i, a i * B i j) * d j := by
  have hs : Summable (Function.uncurry fun i j ↦ a i * (B i j * d j)) := by
    refine Summable.of_eNorm (ne_top_of_le_ne_top h (le_of_eq ?_))
    rw [tsum_prod']
    refine tsum_congr fun i ↦ ?_
    simp only [Function.uncurry_apply_pair, eNorm_mul]
    exact ENNReal.tsum_mul_left
  calc ∑' i, a i * ∑' j, B i j * d j = ∑' i, ∑' j, a i * (B i j * d j) :=
        tsum_congr fun i ↦ tsum_mul_left.symm
    _ = ∑' j, ∑' i, a i * (B i j * d j) := (Summable.tsum_comm hs).symm
    _ = ∑' j, (∑' i, a i * B i j) * d j := by
        refine tsum_congr fun j ↦ ?_
        simp only [← mul_assoc]
        exact tsum_mul_right

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A set with at most `N` points in every unit ball is a relatively separated family. -/
theorem isRelSep_coe {Λ : Set E} {N : ℕ} (h : ∀ x, (Λ ∩ ball x 1).encard ≤ N) :
    IsRelSep N ((↑) : Λ → E) := fun z ↦ by
  rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
  exact h z

/-- The reflection of the local supremum of an envelope is an envelope. -/
theorem amalgamNorm_neg_lt_top {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    amalgamNorm (fun x ↦ Θ (-x)) < ∞ := by
  rwa [amalgamNorm_comp_neg]

/-- The local supremum of an envelope is an envelope. -/
theorem amalgamNorm_sup1_lt_top {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    amalgamNorm (sup1 Θ) < ∞ := by
  obtain ⟨C, hC⟩ := exists_amalgamNorm_sup1_le E
  exact (hC Θ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hΘ)

/-! ## Schur bounds for envelopes -/

/-- Row and column bounds for the kernel `sup1 Φ (x - y j)`. -/
theorem exists_sup1_bounds {Φ : E → ℝ≥0∞} (hΦ : amalgamNorm Φ < ∞) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {J : Type*} (y : J → E), IsRelSep N y →
      (∀ x, ∑' j, sup1 Φ (x - y j) ≤ C) ∧ ∀ j, ∫⁻ x, sup1 Φ (x - y j) ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_tsum_le E
  have h1 : C₁ * N * amalgamNorm (fun t ↦ sup1 Φ (-t)) + amalgamNorm Φ ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)) ?_, hΦ.ne⟩
    exact (amalgamNorm_neg_lt_top (amalgamNorm_sup1_lt_top hΦ)).ne
  refine ⟨(C₁ * N * amalgamNorm (fun t ↦ sup1 Φ (-t)) + amalgamNorm Φ).toNNReal,
    fun y hy ↦ ⟨fun x ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [ENNReal.coe_toNNReal h1]
    refine le_trans ?_ le_self_add
    have := hC₁ (fun t ↦ sup1 Φ (-t)) N y hy x
    simpa only [neg_sub] using this
  · rw [ENNReal.coe_toNNReal h1]
    refine le_trans ?_ le_add_self
    rw [lintegral_sub_right_eq_self (sup1 Φ) (y j), amalgamNorm_eq]

/-- Row and column bounds for the matrix `W (x i - y j)`. -/
theorem exists_tsum_sub_bounds {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {I J : Type*} (x : I → E) (y : J → E), IsRelSep N x → IsRelSep N y →
      (∀ i, ∑' j, W (x i - y j) ≤ C) ∧ ∀ j, ∑' i, W (x i - y j) ≤ C := by
  obtain ⟨C₁, hC₁⟩ := exists_sup1_bounds hW N
  obtain ⟨C₂, hC₂⟩ := exists_sup1_bounds (amalgamNorm_neg_lt_top hW) N
  refine ⟨max C₁ C₂, fun x y hx hy ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · refine (tsum_le_tsum fun j ↦ le_sup1 W (x i - y j)).trans ?_
    exact ((hC₁ y hy).1 (x i)).trans (by exact_mod_cast le_max_left _ _)
  · refine le_trans (tsum_le_tsum fun i ↦ ?_)
      (((hC₂ x hx).1 (y j)).trans (by exact_mod_cast le_max_right _ _))
    simpa only [neg_sub] using le_sup1 (fun t ↦ W (-t)) (y j - x i)

/-- Schur's test for the matrix `W (x i - y j)`. -/
theorem exists_lpE_tsum_sub_le {W : E → ℝ≥0∞} (hW : amalgamNorm W < ∞) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {I J : Type*} (x : I → E) (y : J → E), IsRelSep N x → IsRelSep N y →
      ∀ p : ℝ≥0∞, 1 ≤ p → ∀ g : J → ℝ≥0∞,
        lpE p (fun i ↦ ∑' j, W (x i - y j) * g j) ≤ C * lpE p g := by
  obtain ⟨C, hC⟩ := exists_tsum_sub_bounds hW N
  refine ⟨C, fun x y hx hy p hp g ↦ ?_⟩
  have := hx.countable
  have := hy.countable
  exact lpE_tsum_mul_le (hC x y hx hy).1 (hC x y hx hy).2 hp g

/-- Boundedness of the synthesis operator and of the analysis operator of a localized family. -/
theorem exists_schur_sup1 {Φ : E → ℝ≥0∞} (hΦ : amalgamNorm Φ < ∞) (N : ℕ) :
    ∃ C : ℝ≥0, ∀ {J : Type*} (y : J → E), IsRelSep N y → ∀ p : ℝ≥0∞, 1 ≤ p →
      (∀ g : J → ℝ≥0∞,
        eLpNorm (fun x ↦ ∑' j, sup1 Φ (x - y j) * g j) p volume ≤ C * lpE p g) ∧
      ∀ f : E → ℝ≥0∞, AEMeasurable f volume →
        lpE p (fun j ↦ ∫⁻ x, sup1 Φ (x - y j) * f x) ≤ C * eLpNorm f p volume := by
  obtain ⟨C, hC⟩ := exists_sup1_bounds hΦ N
  refine ⟨C, fun y hy p hp ↦ ?_⟩
  have := hy.countable
  have hm : ∀ j, Measurable fun x ↦ sup1 Φ (x - y j) := fun j ↦
    (measurable_sup1 Φ).comp (measurable_sub_const (y j))
  exact ⟨fun g ↦ eLpNorm_tsum_mul_le hm (hC y hy).1 (hC y hy).2 hp g,
    fun f hf ↦ lpE_lintegral_mul_le hm (hC y hy).1 (hC y hy).2 hp hf⟩

/-! ## Series of localized functions -/

/-- The functions `φ j` are localized at the points `y j` with the envelope `Φ`, and the points
are relatively separated. -/
structure IsLocFamily {J : Type*} (N : ℕ) (y : J → E) (Φ : E → ℝ≥0∞) (φ : J → E → ℂ) : Prop where
  relSep : IsRelSep N y
  norm_lt_top : amalgamNorm Φ < ∞
  le : ∀ j x, ‖φ j x‖ₑ ≤ Φ (x - y j)

namespace IsLocFamily

variable {J : Type*} {N : ℕ} {y : J → E} {Φ : E → ℝ≥0∞} {φ : J → E → ℂ} {c : J → ℂ} {M : ℝ≥0}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The functions of a localized family are bounded by the local supremum of the envelope. -/
theorem le_sup1' (h : IsLocFamily N y Φ φ) (j : J) (x : E) : ‖φ j x‖ₑ ≤ sup1 Φ (x - y j) :=
  (h.le j x).trans (le_sup1 _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The conjugates of a localized family are localized. -/
theorem conj_family (h : IsLocFamily N y Φ φ) : IsLocFamily N y Φ fun j x ↦ conj (φ j x) :=
  ⟨h.relSep, h.norm_lt_top, fun j x ↦ by rw [RCLike.eNorm_conj]; exact h.le j x⟩

/-- A series with bounded coefficients converges absolutely. -/
theorem tsum_enorm_ne_top (h : IsLocFamily N y Φ φ) (hc : ∀ j, ‖c j‖ₑ ≤ M) (x : E) :
    ∑' j, ‖c j * φ j x‖ₑ ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_sup1_bounds h.norm_lt_top N
  refine ne_top_of_le_ne_top (b := (M : ℝ≥0∞) * C)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) ?_
  calc ∑' j, ‖c j * φ j x‖ₑ ≤ ∑' j, (M : ℝ≥0∞) * sup1 Φ (x - y j) :=
        tsum_le_tsum fun j ↦ by
          rw [eNorm_mul]
          exact mul_le_mul' (hc j) (h.le_sup1' j x)
    _ ≤ M * C := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl ((hC y h.relSep).1 x)

/-- A series with bounded coefficients is summable. -/
theorem summable (h : IsLocFamily N y Φ φ) (hc : ∀ j, ‖c j‖ₑ ≤ M) (x : E) :
    Summable fun j ↦ c j * φ j x :=
  Summable.of_eNorm (h.tsum_enorm_ne_top hc x)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The pointwise bound of a series of localized functions by the envelope. -/
theorem enorm_tsum_le (h : IsLocFamily N y Φ φ) (c : J → ℂ) (x : E) :
    ‖∑' j, c j * φ j x‖ₑ ≤ ∑' j, sup1 Φ (x - y j) * ‖c j‖ₑ := by
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun j ↦ ?_)
  rw [eNorm_mul, mul_comm]
  exact mul_le_mul' ((h.le j x).trans (le_sup1 _ _)) le_rfl

/-- On a unit ball the functions have a summable majorant. -/
theorem exists_majorant (h : IsLocFamily N y Φ φ) (x₀ : E) :
    ∃ m : J → ℝ, Summable m ∧ ∀ j, ∀ x ∈ ball x₀ 1, ‖φ j x‖ ≤ m j := by
  obtain ⟨C, hC⟩ := exists_sup1_bounds h.norm_lt_top N
  have hfin : ∑' j, sup1 Φ (x₀ - y j) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top ((hC y h.relSep).1 x₀)
  refine ⟨fun j ↦ (sup1 Φ (x₀ - y j)).toReal, ENNReal.summable_toReal hfin, fun j x hx ↦ ?_⟩
  have h1 : ‖φ j x‖ₑ ≤ sup1 Φ (x₀ - y j) := by
    refine (h.le j x).trans (le_sup1_of_mem_ball Φ ?_)
    rwa [mem_ball, dist_sub_right]
  have h2 := ENNReal.toReal_mono (ne_top_of_tsum_ne_top hfin j) h1
  rwa [toReal_eNorm] at h2

/-- A series of continuous localized functions with bounded coefficients is continuous. -/
theorem continuous_tsum (h : IsLocFamily N y Φ φ) (hφ : ∀ j, Continuous (φ j))
    (hc : ∀ j, ‖c j‖ₑ ≤ M) : Continuous fun x ↦ ∑' j, c j * φ j x := by
  rw [continuous_iff_continuousAt]
  intro x₀
  obtain ⟨m, hm, hle⟩ := h.exists_majorant x₀
  have hcM : ∀ j, ‖c j‖ ≤ M := fun j ↦ by
    have := ENNReal.toReal_mono ENNReal.coe_ne_top (hc j)
    rwa [toReal_eNorm] at this
  refine (continuousOn_tsum (s := ball x₀ 1) (u := fun j ↦ M * m j)
    (fun j ↦ (continuous_const.mul (hφ j)).continuousOn) (hm.mul_left _) fun j x hx ↦ ?_)
    |>.continuousAt (ball_mem_nhds x₀ one_pos)
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hcM j) (hle j x hx) (norm_nonneg _) M.coe_nonneg

/-- If the coefficients converge and are uniformly bounded, the series converge locally
uniformly. -/
theorem tendstoLocallyUniformly_tsum (h : IsLocFamily N y Φ φ) {d : ℕ → J → ℂ} {d₀ : J → ℂ}
    (hd : ∀ n j, ‖d n j‖ ≤ M) (hd₀ : ∀ j, ‖d₀ j‖ ≤ M)
    (hlim : ∀ j, Tendsto (fun n ↦ d n j) atTop (𝓝 (d₀ j))) :
    TendstoLocallyUniformly (fun n x ↦ ∑' j, d n j * φ j x) (fun x ↦ ∑' j, d₀ j * φ j x)
      atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε x₀
  obtain ⟨m, hm, hle⟩ := h.exists_majorant x₀
  have hm0 : ∀ j, 0 ≤ m j := fun j ↦ (norm_nonneg _).trans (hle j x₀ (mem_ball_self one_pos))
  have hbd : ∀ n j, ‖d n j - d₀ j‖ ≤ 2 * M := fun n j ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hd n j) (hd₀ j)
  have hsum : ∀ n, Summable fun j ↦ ‖d n j - d₀ j‖ * m j := fun n ↦
    (hm.mul_left (2 * (M : ℝ))).of_nonneg_of_le (fun j ↦ mul_nonneg (norm_nonneg _) (hm0 j))
      fun j ↦ mul_le_mul_of_nonneg_right (hbd n j) (hm0 j)
  have htend : Tendsto (fun n ↦ ∑' j, ‖d n j - d₀ j‖ * m j) atTop (𝓝 (∑' _ : J, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j ↦ 2 * (M : ℝ) * m j)
      (hm.mul_left _) (fun j ↦ ?_) (Eventually.of_forall fun n j ↦ ?_)
    · simpa using ((hlim j).sub_const (d₀ j)).norm.mul_const (m j)
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hm0 j))]
      exact mul_le_mul_of_nonneg_right (hbd n j) (hm0 j)
  rw [tsum_zero] at htend
  refine ⟨ball x₀ 1, ball_mem_nhds x₀ one_pos, ?_⟩
  filter_upwards [htend.eventually_lt_const hε] with n hn x hx
  have hs : ∀ e : J → ℂ, (∀ j, ‖e j‖ ≤ M) → Summable fun j ↦ e j * φ j x := fun e he ↦
    h.summable (M := M) (fun j ↦ by
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (he j)) x
  rw [dist_comm, dist_eq_norm, ← (hs _ (hd n)).tsum_sub (hs _ hd₀)]
  refine lt_of_le_of_lt (tsum_of_norm_bounded (hsum n).hasSum fun j ↦ ?_) hn
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hle j x hx) (norm_nonneg _)

/-- A series with bounded coefficients can be integrated term by term against an integrable
function. -/
theorem integral_mul_tsum (h : IsLocFamily N y Φ φ) (hφ : ∀ j, Continuous (φ j))
    (hc : ∀ j, ‖c j‖ₑ ≤ M) {g : E → ℂ} (hg : Integrable g) :
    ∫ x, g x * ∑' j, c j * φ j x = ∑' j, c j * ∫ x, g x * φ j x := by
  have := h.relSep.countable
  obtain ⟨C, hC⟩ := exists_sup1_bounds h.norm_lt_top N
  have hm : ∀ j, AEStronglyMeasurable (fun x ↦ g x * (c j * φ j x)) volume := fun j ↦
    hg.1.mul (continuous_const.mul (hφ j)).aestronglyMeasurable
  have hfin : ∑' j, ∫⁻ x, ‖g x * (c j * φ j x)‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum fun j ↦ (hm j).eNorm]
    refine ne_top_of_le_ne_top (b := ∫⁻ x, (M : ℝ≥0∞) * C * ‖g x‖ₑ) ?_ (lintegral_mono fun x ↦ ?_)
    · rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
        hg.2.ne
    · calc ∑' j, ‖g x * (c j * φ j x)‖ₑ
          ≤ ∑' j, (M : ℝ≥0∞) * ‖g x‖ₑ * sup1 Φ (x - y j) :=
            tsum_le_tsum fun j ↦ by
              rw [eNorm_mul, eNorm_mul, mul_comm (M : ℝ≥0∞), mul_assoc]
              exact mul_le_mul' le_rfl (mul_le_mul' (hc j) (h.le_sup1' j x))
        _ ≤ M * ‖g x‖ₑ * C := by
            rw [ENNReal.tsum_mul_left]
            exact mul_le_mul' le_rfl ((hC y h.relSep).1 x)
        _ = M * C * ‖g x‖ₑ := mul_right_comm _ _ _
  calc ∫ x, g x * ∑' j, c j * φ j x = ∫ x, ∑' j, g x * (c j * φ j x) := by
        exact integral_congr_ae (ae_of_all _ fun x ↦ tsum_mul_left.symm)
    _ = ∑' j, ∫ x, g x * (c j * φ j x) := integral_tsum hm hfin
    _ = ∑' j, c j * ∫ x, g x * φ j x := by
        refine tsum_congr fun j ↦ ?_
        rw [← integral_const_mul]
        exact integral_congr_ae (ae_of_all _ fun x ↦ mul_left_comm _ _ _)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A localized function is integrable. -/
theorem integrable (h : IsLocFamily N y Φ φ) (hφ : ∀ j, Continuous (φ j)) (j : J) :
    Integrable (φ j) := by
  refine ⟨(hφ j).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono (h.le_sup1' j)).trans_lt ?_
  rw [lintegral_sub_right_eq_self (sup1 Φ) (y j), ← amalgamNorm_eq]
  exact h.norm_lt_top

/-- A continuous localized function belongs to every `L^p`, `p ≥ 1`. -/
theorem memLp (h : IsLocFamily N y Φ φ) (hφ : ∀ j, Continuous (φ j)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (j : J) : MemLp (φ j) p volume := by
  classical
  obtain ⟨C, hC⟩ := exists_schur_sup1 h.norm_lt_top N
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne']
  have h1 : ∀ x, ‖φ j x‖ₑ ≤ ‖∑' i, sup1 Φ (x - y i) * (if i = j then 1 else 0)‖ₑ := fun x ↦ by
    rw [eNorm_eq_self]
    refine le_trans ?_ (le_tsum (f := fun i ↦ sup1 Φ (x - y i) * if i = j then 1 else 0) j)
    simpa using h.le_sup1' j x
  refine (eLpNorm_mono_eNorm (hφ j).aestronglyMeasurable h1).trans_lt
    (((hC y h.relSep p hp).1 _).trans_lt ?_)
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top (lpE_lt_top_of_finite_support hp ?_ ?_)
  · exact (finite_singleton j).subset fun i hi ↦ by
      by_contra h'
      exact hi (ite_eq_right h')
  · intro i
    split_ifs <;> simp

end IsLocFamily

end GaborDeformation.Loc
