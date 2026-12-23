/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Sets

/-!
# Amalgam spaces, measures and compactness (Sections 2.3 and 4.2)

Formulas (6) and (18), Lemmas 4.3 to 4.6, and the compactness of bounded sequences of discrete
measures.

## Implementation notes

* Every test of the measures is made with continuous functions with compact support, except in the
  boundedness part of Lemma 4.5 (a) and in the compactness theorem, where the tails of a test
  function are estimated.
* The paper omits the proof of Lemma 4.4.
* `isNaturalValued_of_tendsto`: instead of balls whose spheres are null sets, the mass of a point
  `x` is approximated by the values `μ_n(B_r(x))`, so it is a natural number; a point with mass `0`
  has a neighbourhood of measure `0`. Hence `μ` is the sum of its atoms.
* `weakConv_iff_tendsto_shah` and `exists_subseq_tendsto_discrete` use the same convergence
  statement for sums (`tendsto_tsum_mul`).
* NOTEBOOK: the elements of `W(M, L^∞)` are only locally finite, they are not measures
  `B(ℝ^d) → ℂ`. The integrability of the test functions is needed in Lemmas 4.3 to 4.5.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-! ## Section 2.3 -/

/-- For continuous functions the essential suprema in the amalgam norm are suprema. -/
theorem amalgamENorm_eq_amalgamSupNorm {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) : amalgamENorm f = amalgamSupNorm f := by
  refine lintegral_congr fun x ↦ ?_
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  refine le_antisymm (essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_ball
    fun y hy ↦ le_iSup₂ (f := fun y (_ : y ∈ ball x 1) ↦ ‖f y‖ₑ) y hy))
    (iSup₂_le fun y hy ↦ ?_)
  by_contra! h
  set S := essSup (fun y ↦ ‖f y‖ₑ) (volume.restrict (ball x 1))
  have hopen : IsOpen ({z | S < ‖f z‖ₑ} ∩ ball x 1) :=
    (isOpen_lt continuous_const hf.eNorm).inter isOpen_ball
  refine (hopen.measure_pos volume ⟨y, h, hy⟩).ne' ?_
  have h0 : volume.restrict (ball x 1) {z | S < ‖f z‖ₑ} = 0 := by
    have := ae_iff.1 (ENNReal.ae_le_essSup (μ := volume.restrict (ball x 1)) fun y ↦ ‖f y‖ₑ)
    simpa only [not_le] using this
  rwa [Measure.restrict_apply' measurableSet_ball] at h0

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A value of `f` is controlled by the norm of `W(L^∞, L¹)` with suprema. -/
private theorem enorm_mul_volume_le_amalgamSupNorm {F : Type*} [NormedAddCommGroup F] (f : E → F)
    (y : E) : ‖f y‖ₑ * volume (ball (0 : E) 1) ≤ amalgamSupNorm f := by
  rw [← Measure.addHaar_ball_center volume y 1, ← setLIntegral_const]
  refine (setLIntegral_mono (Loc.measurable_sup1 fun z ↦ ‖f z‖ₑ) fun x hx ↦ ?_).trans
    (setLIntegral_le_lintegral _ _)
  exact Loc.le_sup1_of_mem_ball (fun z ↦ ‖f z‖ₑ) (mem_ball_comm.1 hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A bound `rel Λ ≤ N` as a bound on the inclusion of `Λ`. -/
private theorem isRelSep_of_rel_le {Λ : Set E} {N : ℕ} (h : rel Λ ≤ N) :
    Loc.IsRelSep N ((↑) : Λ → E) := by
  intro z
  have : (Λ ∩ ball z 1).encard = (((↑) : Λ → E) ⁻¹' ball z 1).encard := by
    rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
  rw [← this]
  exact (le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) z).trans h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A relatively separated set has a natural bound. -/
private theorem exists_rel_le_natCast {Λ : Set E} (h : IsRelativelySeparated Λ) :
    ∃ N : ℕ, rel Λ ≤ N := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt h)
  exact ⟨N, hN.ge⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A set with a natural bound is relatively separated. -/
private theorem isRelativelySeparated_of_rel_le {Λ : Set E} {N : ℕ} (h : rel Λ ≤ N) :
    IsRelativelySeparated Λ :=
  h.trans_lt (ENat.natCast_lt_top N)

variable (E) in
/-- **Formula (6)**, the sampling inequality in `W(C₀, L¹)`. -/
theorem exists_tsum_le_amalgamENorm : ∃ C : ℝ≥0, ∀ (f : E → ℂ) (Λ : Set E), Continuous f →
    ∑' a : Λ, ‖f a‖ₑ ≤ C * rel Λ * amalgamENorm f := by
  obtain ⟨C, hC⟩ := Loc.exists_tsum_le E
  refine ⟨C + 1, fun f Λ hf ↦ ?_⟩
  rw [amalgamENorm_eq_amalgamSupNorm hf]
  by_cases hΛ : IsRelativelySeparated Λ
  · obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hΛ)
    have := hC (fun x ↦ ‖f x‖ₑ) N ((↑) : Λ → E) (isRelSep_of_rel_le hN.ge) 0
    simp only [sub_zero] at this
    refine this.trans ?_
    rw [← hN, ENat.toENNReal_coe]
    gcongr
    · exact le_self_add
    · exact le_rfl
  by_cases h0 : amalgamSupNorm f = 0
  · have hf0 : ∀ y, ‖f y‖ₑ = 0 := fun y ↦ by
      have := enorm_mul_volume_le_amalgamSupNorm f y
      rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at this
      exact this.resolve_right (measure_ball_pos volume _ one_pos).ne'
    simp only [hf0, tsum_zero, zero_le]
  have htop : rel Λ = ⊤ := top_le_iff.1 (not_lt.1 hΛ)
  have hC0 : ((C + 1 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp
  rw [htop, ENat.toENNReal_top, ENNReal.mul_top hC0, ENNReal.top_mul h0]
  exact le_top

/-! ## Section 4.2 -/

/-- A continuous function with compact support is a test function. -/
theorem isAmalgamTest_of_hasCompactSupport {f : E → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) : IsAmalgamTest f := by
  refine ⟨hf, ?_⟩
  rw [amalgamENorm_eq_amalgamSupNorm hf]
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  have h : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal M * (ball (0 : E) R).indicator 1 x := by
    intro x
    by_cases hx : f x = 0
    · simp [hx]
    rw [indicator_of_mem (hR (subset_tsupport f hx)), Pi.one_apply, mul_one, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hM x)
  refine (Loc.amalgamNorm_mono h).trans_lt ?_
  rw [Loc.amalgamNorm_const_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Loc.amalgamNorm_indicator_one_ball_lt_top R)

omit [NormedSpace ℝ E] [(volume : Measure E).IsAddHaarMeasure] [BorelSpace E] in
/-- A measure with `sup_x μ(B₁(x)) < ∞` is locally finite. -/
private theorem isLocallyFiniteMeasure_of_iSup_ball {μ : Measure E}
    (hμ : ⨆ x, μ (ball x 1) < ∞) : IsLocallyFiniteMeasure μ :=
  ⟨fun x ↦ ⟨ball x 1, ball_mem_nhds x one_pos, (le_iSup (fun x ↦ μ (ball x 1)) x).trans_lt hμ⟩⟩

/-- The integral for a measure is bounded by the integral of the local suprema (Tonelli). -/
private theorem lintegral_mul_volume_le {μ : Measure E} [SFinite μ] {Θ : E → ℝ≥0∞}
    (hΘ : Measurable Θ) :
    (∫⁻ y, Θ y ∂μ) * volume (ball (0 : E) 1) ≤ (⨆ x, μ (ball x 1)) * Loc.amalgamNorm Θ := by
  have hm : Measurable (Function.uncurry fun y x : E ↦ (ball y 1).indicator (fun _ ↦ Θ y) x) := by
    have : (Function.uncurry fun y x : E ↦ (ball y 1).indicator (fun _ ↦ Θ y) x) =
        {p : E × E | dist p.2 p.1 < 1}.indicator fun p ↦ Θ p.1 := rfl
    rw [this]
    exact (hΘ.comp measurable_fst).indicator
      (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
  have h1 : ∀ y : E, Θ y * volume (ball (0 : E) 1) =
      ∫⁻ x, (ball y 1).indicator (fun _ ↦ Θ y) x := fun y ↦ by
    rw [lintegral_indicator_const measurableSet_ball, Measure.addHaar_ball_center volume y]
  rw [← lintegral_mul_const _ hΘ]
  simp only [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable, Loc.amalgamNorm_eq,
    ← lintegral_const_mul _ (Loc.measurable_sup1 Θ)]
  refine lintegral_mono fun x ↦ ?_
  have h2 : ∀ y, (ball y 1).indicator (fun _ ↦ Θ y) x = (ball x 1).indicator Θ y := fun y ↦ by
    classical
    simp only [Set.indicator_apply]
    exact if_congr mem_ball_comm rfl rfl
  simp only [h2]
  rw [lintegral_indicator measurableSet_ball]
  refine (setLIntegral_mono measurable_const fun y hy ↦ Loc.le_sup1_of_mem_ball Θ hy).trans ?_
  rw [setLIntegral_const, mul_comm]
  exact mul_le_mul' (le_iSup (fun x ↦ μ (ball x 1)) x) le_rfl

/-- A test function is integrable for the positive measures with `sup_x μ(B₁(x)) < ∞`. -/
theorem IsAmalgamTest.integrable {f : E → ℂ} (hf : IsAmalgamTest f) {μ : Measure E}
    (hμ : ⨆ x, μ (ball x 1) < ∞) : Integrable f μ := by
  have := isLocallyFiniteMeasure_of_iSup_ball hμ
  refine ⟨hf.1.aestronglyMeasurable, ?_⟩
  have h := lintegral_mul_volume_le (μ := μ) hf.1.eNorm.measurable
  have hfin : Loc.amalgamNorm (fun y ↦ ‖f y‖ₑ) < ∞ :=
    (amalgamENorm_eq_amalgamSupNorm hf.1).symm.trans_lt hf.2
  have := h.trans_lt (ENNReal.mul_lt_top hμ hfin)
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.top_mul (measure_ball_pos volume _ one_pos).ne'] at this
  exact lt_irrefl _ this

/-- **Lemma 4.3.** -/
theorem lemma4_3 {μs : ℕ → AmalgamMeasure E} {μ : AmalgamMeasure E} (h : TendstoAmalgam μs μ)
    {Λ : ℕ → Set E} {Γ : Set E} (hsupp : ∀ n, (μs n).support ⊆ Λ n) (hΛ : WeakConv Λ Γ) :
    μ.support ⊆ closure Γ := by
  intro x hx
  by_contra hcl
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ b ∈ Γ, ε ≤ dist x b := by
    simpa only [Metric.mem_closure_iff, not_forall, not_exists, not_and, not_lt, exists_prop]
      using hcl
  set r := ε / 2 with hr
  have hr0 : 0 < r := half_pos hε
  have := isLocallyFiniteMeasure_of_iSup_ball μ.bounded
  have hph : LocallyIntegrable μ.phase μ.variation :=
    (locallyIntegrable_const (1 : ℝ)).mono μ.measurable_phase.aestronglyMeasurable
      (ae_of_all _ fun y ↦ by rw [μ.norm_phase, norm_one])
  obtain ⟨g, hg, hgc, hgs, hne⟩ : ∃ g : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      HasCompactSupport g ∧ tsupport g ⊆ ball x r ∧ ∫ y, g y • μ.phase y ∂μ.variation ≠ 0 := by
    by_contra! h
    have h0 := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ.variation)
      (hph.locallyIntegrableOn (ball x r)) h
    refine ((Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x hr0)).ne' ?_
    refine measure_eq_zero_iff_ae_notMem.2 (h0.mono fun y hy hyB ↦ ?_)
    have := μ.norm_phase y
    rw [hy hyB, norm_zero] at this
    exact zero_ne_one this
  set f : E → ℂ := fun y ↦ (g y : ℂ) with hf
  have htest : IsAmalgamTest f := isAmalgamTest_of_hasCompactSupport
    (Complex.continuous_ofReal.comp hg.continuous) (hgc.comp_left Complex.ofReal_zero)
  have hlim := h f htest
  have hμf : μ.integral f = ∫ y, g y • μ.phase y ∂μ.variation := by
    simp only [AmalgamMeasure.integral, hf, Complex.real_smul]
  have h0 : ∀ᶠ n in atTop, (μs n).integral f = 0 := by
    obtain ⟨n₀, hn₀⟩ := lemma4_1.1 hΛ (‖x‖ + r) r (by positivity) hr0
    filter_upwards [eventually_ge_atTop n₀] with n hn
    have hnull : (μs n).variation (ball x r) = 0 := by
      refine measure_mono_null (t := (μs n).variation.supportᶜ)
        (fun y hy (hys : y ∈ (μs n).support) ↦ ?_)
        (Measure.measure_compl_support (μ := (μs n).variation))
      have hyR : y ∈ ball (0 : E) (‖x‖ + r) := by
        rw [mem_ball_zero_iff]
        have := norm_le_norm_add_norm_sub' y x
        rw [← dist_eq_norm] at this
        exact this.trans_lt (by simpa using mem_ball.1 hy)
      obtain ⟨b, hb, hyb⟩ := mem_thickening_iff.1 ((hn₀ n hn).2 ⟨hsupp n hys, hyR⟩)
      have h1 := hfar b hb
      have h2 := dist_triangle_left x b y
      have h3 := mem_ball.1 hy
      linarith
    refine integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 hnull).mono fun y hy ↦ ?_)
    have : g y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hgs h)
    simp [hf, this]
  refine hne (hμf ▸ tendsto_nhds_unique hlim ?_)
  exact tendsto_const_nhds.congr' (h0.mono fun n hn ↦ hn.symm)

/-- Convergence of the measures, tested on real continuous functions with compact support. -/
private theorem tendsto_integral_real {μs : ℕ → Measure E} {μ : Measure E}
    (h : TendstoAmalgamPos μs μ) {g : E → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) :
    Tendsto (fun n ↦ ∫ y, g y ∂μs n) atTop (𝓝 (∫ y, g y ∂μ)) := by
  have := h (fun y ↦ (g y : ℂ)) (isAmalgamTest_of_hasCompactSupport
    (Complex.continuous_ofReal.comp hg) (hgc.comp_left Complex.ofReal_zero))
  simp only [integral_complex_ofReal] at this
  exact Complex.isometry_ofReal.isEmbedding.tendsto_nhds_iff.2 this

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- The integral of a bump function lies between the measures of its two balls. -/
private theorem measureReal_le_integral_bump {μ : Measure E} [IsLocallyFiniteMeasure μ] {c : E}
    (g : ContDiffBump c) :
    μ.real (closedBall c g.rIn) ≤ ∫ y, g y ∂μ ∧ ∫ y, g y ∂μ ≤ μ.real (ball c g.rOut) := by
  have hg : Integrable g μ := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hfin : ∀ r, μ (closedBall c r) ≠ ∞ := fun r ↦ (isCompact_closedBall c r).measure_lt_top.ne
  constructor
  · rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_mono ?_ hg fun y ↦ ?_
    · exact (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const (hfin _))
    · by_cases hy : y ∈ closedBall c g.rIn
      · simp [hy, g.one_of_mem_closedBall hy]
      · simp [hy, g.nonneg]
  · rw [← integral_indicator_one measurableSet_ball]
    refine integral_mono hg ?_ fun y ↦ ?_
    · exact (integrable_indicator_iff measurableSet_ball).2 (integrableOn_const
        (measure_ne_top_of_subset ball_subset_closedBall (hfin _)))
    · by_cases hy : y ∈ ball c g.rOut
      · simp [hy, g.le_one]
      · have : g y = 0 := by rwa [← Function.notMem_support, g.support_eq]
        simp [hy, this]

/-- **Lemma 4.4.** -/
theorem lemma4_4 {μs : ℕ → Measure E} {μ : Measure E} (hμs : ∀ n, ⨆ x, μs n (ball x 1) < ∞)
    (hμ : ⨆ x, μ (ball x 1) < ∞) (hnat : ∀ n, IsNaturalValued (μs n))
    (h : TendstoAmalgamPos μs μ) : WeakConv (fun n ↦ (μs n).support) μ.support := by
  have := isLocallyFiniteMeasure_of_iSup_ball hμ
  have hloc := fun n ↦ isLocallyFiniteMeasure_of_iSup_ball (hμs n)
  refine lemma4_1.2 fun R ε _ hε ↦ ?_
  have h1 : ∀ᶠ n in atTop, μ.support ∩ ball 0 R ⊆ thickening ε (μs n).support := by
    obtain ⟨t, ht, htf, hcov⟩ := ((isCompact_closedBall (0 : E) R).inter_left
      μ.isClosed_support).finite_cover_balls (half_pos hε)
    have hpt : ∀ c ∈ t, ∀ᶠ n in atTop, ((μs n).support ∩ ball c (ε / 2)).Nonempty := by
      intro c hc
      let g : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
      have hpos : 0 < ∫ y, g y ∂μ := by
        refine lt_of_lt_of_le (ENNReal.toReal_pos ?_ ?_) (measureReal_le_integral_bump g).1
        · exact ((Measure.mem_support_iff_forall c).1 (ht hc).1 _
            (closedBall_mem_nhds c g.rIn_pos)).ne'
        · exact (isCompact_closedBall _ _).measure_lt_top.ne
      filter_upwards [(tendsto_integral_real h g.continuous g.hasCompactSupport).eventually_const_lt
        hpos] with n hn
      rw [inter_comm]
      refine Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 fun h0 ↦ ?_)
      have := hn.trans_le (measureReal_le_integral_bump g).2
      rw [measureReal_def, h0] at this
      exact lt_irrefl _ this
    filter_upwards [htf.eventually_all.2 hpt] with n hn x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov ⟨hx.1, ball_subset_closedBall hx.2⟩)
    obtain ⟨a, ha, hac⟩ := hn c hc
    refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
    linarith [mem_ball.1 hxc, mem_ball.1 hac, dist_triangle_right x a c]
  have h2 : ∀ᶠ n in atTop, (μs n).support ∩ ball 0 R ⊆ thickening ε μ.support := by
    obtain ⟨t, ht, htf, hcov⟩ := ((isCompact_closedBall (0 : E) R).diff
      (isOpen_thickening (δ := ε) (E := μ.support))).finite_cover_balls
      (show 0 < ε / 4 by positivity)
    have hpt : ∀ c ∈ t, ∀ᶠ n in atTop, μs n (ball c (ε / 4)) = 0 := by
      intro c hc
      let g : ContDiffBump c := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
      have h0 : μ (ball c (ε / 2)) = 0 := by
        refine measure_mono_null (t := μ.supportᶜ)
          (fun y hy (hys : y ∈ μ.support) ↦ (ht hc).2 ?_) Measure.measure_compl_support
        refine mem_thickening_iff.2 ⟨y, hys, ?_⟩
        rw [dist_comm]
        exact (mem_ball.1 hy).trans (by linarith)
      have hz : ∫ y, g y ∂μ < 1 := by
        refine (measureReal_le_integral_bump g).2.trans_lt ?_
        rw [measureReal_def, show g.rOut = ε / 2 from rfl, h0]
        exact zero_lt_one
      filter_upwards [(tendsto_integral_real h g.continuous g.hasCompactSupport).eventually_lt_const
        hz] with n hn
      rcases hnat n (ball c (ε / 4)) measurableSet_ball with htop | ⟨m, hm⟩
      · exact absurd htop (measure_ne_top_of_subset ball_subset_closedBall
          (isCompact_closedBall _ _).measure_lt_top.ne)
      have hle : (μs n).real (ball c (ε / 4)) < 1 :=
        ((measureReal_mono ball_subset_closedBall
          (isCompact_closedBall _ _).measure_lt_top.ne).trans
          (measureReal_le_integral_bump g).1).trans_lt hn
      rw [measureReal_def, hm, ENNReal.toReal_natCast, Nat.cast_lt_one] at hle
      rw [hm, hle, Nat.cast_zero]
    filter_upwards [htf.eventually_all.2 hpt] with n hn x hx
    by_contra hxt
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov ⟨ball_subset_closedBall hx.2, hxt⟩)
    exact ((Measure.mem_support_iff_forall x).1 hx.1 _ (isOpen_ball.mem_nhds hxc)).ne' (hn c hc)
  exact eventually_atTop.1 (h1.and h2)

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- A natural-valued measure has a finite natural value on a ball of a locally finite measure. -/
private theorem exists_measureReal_ball_eq_natCast {μ : Measure E} [IsLocallyFiniteMeasure μ]
    (hμ : IsNaturalValued μ) (c : E) (r : ℝ) : ∃ m : ℕ, μ.real (ball c r) = m := by
  rcases hμ (ball c r) measurableSet_ball with htop | ⟨m, hm⟩
  · exact absurd htop (measure_ne_top_of_subset ball_subset_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne)
  exact ⟨m, by rw [measureReal_def, hm, ENNReal.toReal_natCast]⟩

/-- For a limit of natural-valued measures, the mass of a small ball around `x` is, for large `n`,
close to the mass of the point `x`. -/
private theorem exists_ball_approx {μs : ℕ → Measure E} {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [∀ n, IsLocallyFiniteMeasure (μs n)]
    (h : TendstoAmalgamPos μs μ) (x : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∀ᶠ n in atTop, μ.real {x} - δ < (μs n).real (ball x r) ∧
      (μs n).real (ball x r) < μ.real {x} + δ := by
  have hfin : ∀ r, μ (closedBall x r) ≠ ∞ := fun r ↦ (isCompact_closedBall x r).measure_lt_top.ne
  have hlim : Tendsto (fun r ↦ μ (closedBall x r)) (𝓝[>] 0) (𝓝 (μ {x})) := by
    have := tendsto_measure_biInter_gt (μ := μ) (s := fun r ↦ closedBall x r) (a := (0 : ℝ))
      (fun r _ ↦ measurableSet_closedBall.nullMeasurableSet)
      (fun i j _ hij ↦ closedBall_subset_closedBall hij) ⟨1, one_pos, hfin 1⟩
    have h0 : (⋂ r > (0 : ℝ), closedBall x r) = {x} := by
      ext y
      simp only [mem_iInter, mem_closedBall, mem_singleton_iff]
      refine ⟨fun h ↦ dist_le_zero.1 (le_of_forall_gt_imp_ge_of_dense h), fun h r hr ↦ ?_⟩
      rw [h, dist_self]
      exact hr.le
    rwa [h0] at this
  have hx : μ {x} ≠ ∞ := measure_ne_top_of_subset (by simp) (hfin 1)
  have hlim' := (ENNReal.tendsto_toReal hx).comp hlim
  obtain ⟨s, hs, hs0 : (0 : ℝ) < s⟩ := ((hlim'.eventually_lt_const
    (show μ.real {x} < μ.real {x} + δ from lt_add_of_pos_right _ hδ)).and
      self_mem_nhdsWithin).exists
  replace hs : μ.real (closedBall x s) < μ.real {x} + δ := hs
  let g₁ : ContDiffBump x := ⟨s / 4, s / 2, by positivity, by linarith⟩
  let g₂ : ContDiffBump x := ⟨s / 2, s, by positivity, by linarith⟩
  have h1 : μ.real {x} ≤ ∫ y, g₁ y ∂μ :=
    (measureReal_mono (singleton_subset_iff.2 (mem_closedBall_self g₁.rIn_pos.le))
      (hfin _)).trans (measureReal_le_integral_bump g₁).1
  have h2 : ∫ y, g₂ y ∂μ < μ.real {x} + δ :=
    ((measureReal_le_integral_bump g₂).2.trans
      (measureReal_mono ball_subset_closedBall (hfin _))).trans_lt hs
  refine ⟨s / 2, half_pos hs0, ?_⟩
  filter_upwards [(tendsto_integral_real h g₁.continuous g₁.hasCompactSupport).eventually_const_lt
    (show μ.real {x} - δ < ∫ y, g₁ y ∂μ by linarith),
    (tendsto_integral_real h g₂.continuous g₂.hasCompactSupport).eventually_lt_const h2]
    with n hn₁ hn₂
  refine ⟨hn₁.trans_le (measureReal_le_integral_bump g₁).2, lt_of_le_of_lt ?_ hn₂⟩
  exact (measureReal_mono ball_subset_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne).trans (measureReal_le_integral_bump g₂).1

/-- The masses of the points for a limit of natural-valued measures are natural numbers. -/
private theorem exists_measureReal_singleton_eq {μs : ℕ → Measure E} {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [∀ n, IsLocallyFiniteMeasure (μs n)]
    (hnat : ∀ n, IsNaturalValued (μs n)) (h : TendstoAmalgamPos μs μ) (x : E) :
    ∃ m : ℕ, μ.real {x} = m := by
  have hcl : IsClosed (range (Nat.cast : ℕ → ℝ)) := Nat.isClosedEmbedding_coe_real.isClosed_range
  have : μ.real {x} ∈ closure (range (Nat.cast : ℕ → ℝ)) := by
    refine Metric.mem_closure_iff.2 fun δ hδ ↦ ?_
    obtain ⟨r, -, hr⟩ := exists_ball_approx h x hδ
    obtain ⟨n, hn⟩ := hr.exists
    obtain ⟨m, hm⟩ := exists_measureReal_ball_eq_natCast (hnat n) x r
    refine ⟨m, mem_range_self m, ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff, ← hm]
    constructor <;> linarith [hn.1, hn.2]
  rw [hcl.closure_eq] at this
  obtain ⟨m, hm⟩ := this
  exact ⟨m, hm.symm⟩

/-- For a limit of natural-valued measures, the points of the support are atoms. -/
private theorem measure_singleton_ne_zero_of_mem_support {μs : ℕ → Measure E} {μ : Measure E}
    [IsLocallyFiniteMeasure μ] [∀ n, IsLocallyFiniteMeasure (μs n)]
    (hnat : ∀ n, IsNaturalValued (μs n)) (h : TendstoAmalgamPos μs μ) {x : E}
    (hx : x ∈ μ.support) : μ {x} ≠ 0 := by
  intro h0
  obtain ⟨r, hr0, hr⟩ := exists_ball_approx h x one_pos
  have hzero : ∀ᶠ n in atTop, (μs n).real (ball x r) = 0 := by
    filter_upwards [hr] with n hn
    obtain ⟨m, hm⟩ := exists_measureReal_ball_eq_natCast (hnat n) x r
    have h1 := hn.2
    rw [measureReal_def μ, h0, ENNReal.toReal_zero, zero_add, hm, Nat.cast_lt_one] at h1
    rw [hm, h1, Nat.cast_zero]
  let g : ContDiffBump x := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  have hg : ∫ y, g y ∂μ = 0 := by
    refine tendsto_nhds_unique (tendsto_integral_real h g.continuous g.hasCompactSupport)
      (tendsto_const_nhds.congr' (hzero.mono fun n hn ↦ ?_))
    refine le_antisymm (integral_nonneg fun _ ↦ g.nonneg) ?_
    exact (measureReal_le_integral_bump g).2.trans hn.le
  have h1 := (measureReal_le_integral_bump (μ := μ) g).1
  rw [hg] at h1
  have h2 : μ (closedBall x g.rIn) = 0 :=
    (measureReal_eq_zero_iff (isCompact_closedBall _ _).measure_lt_top.ne).1
      (le_antisymm h1 measureReal_nonneg)
  exact ((Measure.mem_support_iff_forall x).1 hx _ (closedBall_mem_nhds x g.rIn_pos)).ne' h2

/-- A sum in `[0, ∞]` of natural numbers is a natural number or infinity. -/
private theorem tsum_eq_top_or_natCast {ι : Type*} {f : ι → ℝ≥0∞} (hf : ∀ i, ∃ m : ℕ, f i = m) :
    ∑' i, f i = ∞ ∨ ∃ n : ℕ, ∑' i, f i = n := by
  refine or_iff_not_imp_left.2 fun htop ↦ ?_
  choose m hm using hf
  have hsum : ∀ s : Finset ι, ∑ i ∈ s, f i = (∑ i ∈ s, m i : ℕ) := fun s ↦ by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hm i
  obtain ⟨B, hB⟩ := ENNReal.exists_nat_gt htop
  have hbdd : BddAbove (range fun s : Finset ι ↦ ∑ i ∈ s, m i) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, rfl⟩
    have := (sum_le_tsum s).trans_lt hB
    rw [hsum, Nat.cast_lt] at this
    exact this.le
  obtain ⟨s, hs⟩ := Nat.sSup_mem (range_nonempty _) hbdd
  refine ⟨∑ i ∈ s, m i, le_antisymm ?_ ?_⟩
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun t ↦ ?_
    rw [hsum, Nat.cast_le]
    exact (le_csSup hbdd (mem_range_self t)).trans hs.ge
  · rw [← hsum]
    exact sum_le_tsum s

/-- The limit of natural-valued measures is natural-valued. -/
theorem isNaturalValued_of_tendsto {μs : ℕ → Measure E} {μ : Measure E}
    (hμs : ∀ n, ⨆ x, μs n (ball x 1) < ∞) (hμ : ⨆ x, μ (ball x 1) < ∞)
    (hnat : ∀ n, IsNaturalValued (μs n)) (h : TendstoAmalgamPos μs μ) : IsNaturalValued μ := by
  have := isLocallyFiniteMeasure_of_iSup_ball hμ
  have := fun n ↦ isLocallyFiniteMeasure_of_iSup_ball (hμs n)
  intro A _
  set P : Set E := {y | 0 < μ {y}}
  have hPc : P.Countable := Measure.countable_meas_pos_of_disjoint_iUnion
    (fun y : E ↦ measurableSet_singleton y) fun a b hab ↦ disjoint_singleton.2 hab
  have hPm : μ Pᶜ = 0 := by
    refine measure_mono_null (t := μ.supportᶜ) (fun y hy (hys : y ∈ μ.support) ↦ hy ?_)
      Measure.measure_compl_support
    exact pos_iff_ne_zero.2 (measure_singleton_ne_zero_of_mem_support hnat h hys)
  have hA' : μ A = ∑' a : (A ∩ P : Set E), μ {(a : E)} := by
    have hc : (A ∩ P).Countable := hPc.mono inter_subset_right
    rw [← measure_inter_conull hPm, ← measure_biUnion hc
      (fun a _ b _ hab ↦ disjoint_singleton.2 hab) fun a _ ↦ measurableSet_singleton a,
      biUnion_of_singleton]
  rw [hA']
  refine tsum_eq_top_or_natCast fun a ↦ ?_
  obtain ⟨m, hm⟩ := exists_measureReal_singleton_eq hnat h (a : E)
  refine ⟨m, ?_⟩
  rw [← ENNReal.ofReal_natCast, ← hm, ofReal_measureReal isCompact_singleton.measure_lt_top.ne]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup E] [BorelSpace E] in
/-- `Ш_Λ` counts the points of `Λ`. -/
private theorem shah_apply (Λ : Set E) {A : Set E} (hA : MeasurableSet A) :
    shah Λ A = (Λ ∩ A).encard := by
  rw [shah, Measure.sum_apply _ hA]
  simp only [Measure.dirac_apply' _ hA]
  rw [tsum_subtype Λ (A.indicator (1 : E → ℝ≥0∞)), indicator_indicator, ← tsum_subtype]
  exact ENNReal.tsum_set_one (Λ ∩ A)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **Formula (18)**: `‖Ш_Λ‖ = rel(Λ)`. In particular `Λ` is relatively separated if and only if
`Ш_Λ ∈ W(M, L^∞)`. -/
theorem iSup_shah_ball (Λ : Set E) : ⨆ x, shah Λ (ball x 1) = rel Λ := by
  simp only [shah_apply Λ measurableSet_ball]
  rw [rel, ENat.toENNReal_iSup]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- `Ш_Λ` is natural-valued. -/
private theorem isNaturalValued_shah (Λ : Set E) : IsNaturalValued (shah Λ) := by
  intro A hA
  rw [shah_apply Λ hA]
  rcases eq_or_ne (Λ ∩ A).encard ⊤ with h | h
  · exact Or.inl (by rw [h, ENat.toENNReal_top])
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  exact Or.inr ⟨n, by rw [← hn, ENat.toENNReal_coe]⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- For a relatively separated set, `Ш_Λ` has finite norm. -/
private theorem iSup_shah_ball_lt_top {Λ : Set E} (h : IsRelativelySeparated Λ) :
    ⨆ x, shah Λ (ball x 1) < ∞ := by
  simp only [shah_apply Λ measurableSet_ball, ← ENat.toENNReal_iSup]
  rw [← ENat.toENNReal_top, ENat.toENNReal_lt]
  exact h

omit [(volume : Measure E).IsAddHaarMeasure] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The support of `Ш_Λ` is `Λ`. -/
private theorem support_shah {Λ : Set E} (h : IsRelativelySeparated Λ) : (shah Λ).support = Λ := by
  have hcl : IsClosed Λ := IsRelativelySeparated.isClosed h
  refine Subset.antisymm (Measure.support_subset_of_isClosed hcl ?_) fun a ha ↦ ?_
  · rw [mem_ae_iff, shah_apply Λ hcl.measurableSet.compl, inter_compl_self, encard_empty,
      ENat.toENNReal_zero]
  refine (Measure.mem_support_iff_forall a).2 fun U hU ↦ ?_
  refine lt_of_lt_of_le zero_lt_one (le_trans ?_ (Measure.le_sum _ ⟨a, ha⟩ U))
  rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]

/-- The integral of a test function for `Ш_Λ` is the sum of its values on `Λ`. -/
private theorem hasSum_integral_shah {Λ : Set E} (h : IsRelativelySeparated Λ) {f : E → ℂ}
    (hf : IsAmalgamTest f) : HasSum (fun a : Λ ↦ f a) (∫ x, f x ∂shah Λ) := by
  have := hasSum_integral_measure (hf.integrable (iSup_shah_ball_lt_top h))
  simpa only [integral_dirac, shah] using this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- Around each point of a relatively separated set there is a ball with no other point. -/
private theorem exists_radius {Γ : Set E} (h : IsRelativelySeparated Γ) :
    ∃ r : E → ℝ, (∀ b, 0 < r b ∧ r b ≤ 1 / 4) ∧ ∀ b, Γ ∩ ball b (3 * r b) ⊆ {b} := by
  obtain ⟨N, hN⟩ := exists_rel_le_natCast h
  have key : ∀ b : E, ∃ r : ℝ, (0 < r ∧ r ≤ 1 / 4) ∧ Γ ∩ ball b (3 * r) ⊆ {b} := by
    intro b
    have hfin : (Γ ∩ ball b 1).Finite :=
      finite_of_encard_le_coe ((le_iSup (fun x ↦ (Γ ∩ ball x 1).encard) b).trans hN)
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1
      ((hfin.sdiff (t := {b})).isClosed.compl_mem_nhds (by simp : b ∉ (Γ ∩ ball b 1) \ {b}))
    have h3 : 3 * min (ε / 3) (1 / 4) ≤ min ε 1 := by
      refine le_min ?_ ?_
      · linarith [min_le_left (ε / 3) (1 / 4)]
      · linarith [min_le_right (ε / 3) (1 / 4)]
    refine ⟨min (ε / 3) (1 / 4), ⟨lt_min (by positivity) (by norm_num), min_le_right _ _⟩,
      fun a ha ↦ by_contra fun hab ↦ ?_⟩
    have haε : a ∈ ball b ε := ball_subset_ball (h3.trans (min_le_left _ _)) ha.2
    have ha1 : a ∈ ball b 1 := ball_subset_ball (h3.trans (min_le_right _ _)) ha.2
    exact hsub haε ⟨⟨ha.1, ha1⟩, hab⟩
  choose r hr h3 using key
  exact ⟨r, hr, h3⟩

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A relatively separated set has finitely many points in each ball. -/
private theorem finite_inter_ball {Λ : Set E} (h : IsRelativelySeparated Λ) (x : E) (R : ℝ) :
    (Λ ∩ ball x R).Finite := by
  obtain ⟨N, hN⟩ := Loc.IsRelativelySeparated.exists_encard_inter_closedBall_le
    (isRelativelySeparated_iff.1 h) R
  exact (finite_of_encard_le_coe (hN x)).subset (inter_subset_inter_right _ ball_subset_closedBall)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The bound of the relative separation passes to the weak limit. -/
private theorem rel_le_of_weakConv {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ᶠ n in atTop, rel (Λ n) ≤ N) : rel Γ ≤ N := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hN
  refine iSup_le fun x ↦ Loc.WeakConv.encard_le
    ((weakConv_iff.1 h).subseq (k := fun n ↦ n + n₀) fun a b hab ↦ by dsimp only; omega)
    (fun n y ↦ ?_) x
  exact (le_iSup (fun x ↦ (Λ (n + n₀) ∩ ball x 1).encard) y).trans (hn₀ _ (by omega))

/-- Tail estimate for the sums of a test function over relatively separated sets. -/
private theorem exists_tail_le {f : E → ℂ} (hf : IsAmalgamTest f) (N : ℕ) {ε : ℝ≥0∞}
    (hε : 0 < ε) : ∃ R : ℝ, 0 < R ∧ ∀ Λ : Set E, rel Λ ≤ N →
      ∑' a : Λ, {u : E | R < ‖u‖}.indicator (fun u ↦ ‖f u‖ₑ) a ≤ ε := by
  obtain ⟨C, hC⟩ := Loc.exists_tsum_indicator_le E
  set Θ : E → ℝ≥0∞ := fun u ↦ ‖f u‖ₑ
  have hfin : ∫⁻ u, Loc.sup1 Θ u ≠ ∞ :=
    ((amalgamENorm_eq_amalgamSupNorm hf.1).symm.trans_lt hf.2).ne
  have hlim := ENNReal.Tendsto.const_mul
    (Loc.tendsto_setLIntegral_norm_gt (Loc.measurable_sup1 Θ) hfin)
    (a := (C : ℝ≥0∞) * N)
    (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)))
  rw [mul_zero] at hlim
  obtain ⟨ρ, hρ, hρ0⟩ := ((hlim.eventually_lt_const hε).and (eventually_gt_atTop 0)).exists
  refine ⟨ρ + 1, by positivity, fun Λ hΛ ↦ ?_⟩
  have h := hC Θ N ((↑) : Λ → E) (isRelSep_of_rel_le hΛ) {u | ρ + 1 < ‖u‖} 0
  simp only [sub_zero] at h
  refine h.trans (le_trans (mul_le_mul' le_rfl (lintegral_mono_set fun u hu ↦ ?_)) hρ.le)
  obtain ⟨z, hz, huz⟩ := mem_thickening_iff.1 hu
  have h1 := norm_le_norm_add_norm_sub u z
  rw [← dist_eq_norm] at h1
  simp only [mem_ofPred_eq] at hz ⊢
  linarith

/-- Cutting off a test function changes the sums over relatively separated sets little. -/
private theorem exists_cutoff {f : E → ℂ} (hf : IsAmalgamTest f) (N : ℕ) {K ε : ℝ} (hK : 0 ≤ K)
    (hε : 0 < ε) : ∃ (φ : E → ℂ) (R : ℝ), 0 < R ∧ Continuous φ ∧ HasCompactSupport φ ∧
      (∀ y, φ y ≠ 0 → ‖y‖ < R) ∧ ∀ (Λ : Set E) (d : E → ℂ), rel Λ ≤ N → (∀ x, ‖d x‖ ≤ K) →
        (∀ x ∉ Λ, d x = 0) → dist (∑' x, d x * f x) (∑' x, d x * φ x) ≤ ε := by
  obtain ⟨R, hR0, hR⟩ := exists_tail_le hf N
    (ε := ENNReal.ofReal (ε / (K + 1))) (ENNReal.ofReal_pos.2 (by positivity))
  let χ : ContDiffBump (0 : E) := ⟨R, R + 1, hR0, lt_add_one R⟩
  set φ : E → ℂ := fun y ↦ (χ y : ℂ) * f y with hφ
  have hχ0 : ∀ y, φ y ≠ 0 → ‖y‖ < R + 1 := fun y hy ↦ by
    have : y ∈ Function.support χ := fun h0 ↦ hy (by simp [hφ, h0])
    rw [χ.support_eq, mem_ball_zero_iff] at this
    exact this
  have hφc : HasCompactSupport φ :=
    (χ.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  refine ⟨φ, R + 1, by positivity, (Complex.continuous_ofReal.comp χ.continuous).mul hf.1, hφc,
    hχ0, fun Λ d hΛ hd hd0 ↦ ?_⟩
  have hsupp : ∀ g : E → ℂ, Function.support (fun x ↦ d x * g x) ⊆ Λ := fun g x hx ↦
    by_contra fun h ↦ hx (by simp [hd0 x h])
  rw [← tsum_subtype_eq_of_support_subset (hsupp f),
    ← tsum_subtype_eq_of_support_subset (hsupp φ)]
  have hsum : ∑' a : Λ, ‖f a‖ₑ < ∞ := by
    obtain ⟨C, hC⟩ := exists_tsum_le_amalgamENorm E
    refine (hC f Λ hf.1).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) hf.2)
    rw [← ENat.toENNReal_top, ENat.toENNReal_lt]
    exact isRelativelySeparated_of_rel_le hΛ
  have hsf : Summable fun a : Λ ↦ ‖f a‖ := by
    have := ENNReal.summable_toReal hsum.ne
    simpa only [toReal_eNorm] using this
  have hχ1 : ∀ y, ‖(χ y : ℂ)‖ ≤ 1 := fun y ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
  have hs1 : Summable fun a : Λ ↦ d a * f a :=
    Summable.of_norm_bounded (hsf.mul_left K) fun a ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)
  have hs2 : Summable fun a : Λ ↦ d a * φ a :=
    Summable.of_norm_bounded (hsf.mul_left K) fun a ↦ by
      rw [norm_mul]
      refine mul_le_mul (hd _) ?_ (norm_nonneg _) hK
      rw [hφ, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)
  rw [dist_eq_norm, ← hs1.tsum_sub hs2, ← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_norm]
  refine (eNorm_tsum_le_tsum_eNorm).trans ?_
  have hpt : ∀ a : Λ, ‖d a * f a - d a * φ a‖ₑ ≤
      ENNReal.ofReal K * {u : E | R < ‖u‖}.indicator (fun u ↦ ‖f u‖ₑ) a := by
    intro a
    have h1 : d a * f a - d a * φ a = d a * ((1 - χ a : ℝ) * f a) := by
      simp only [hφ, Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [h1, eNorm_mul]
    refine mul_le_mul' (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hd _)) ?_
    by_cases ha : R < ‖(a : E)‖
    · rw [indicator_of_mem (s := {u : E | R < ‖u‖}) ha, eNorm_mul]
      refine mul_le_of_le_one_left' ?_
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]
      exact sub_le_self _ χ.nonneg
    · have : χ (a : E) = 1 :=
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (not_lt.1 ha))
      simp [this]
  refine (tsum_le_tsum hpt).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl (hR Λ hΛ)).trans ?_
  rw [← ENNReal.ofReal_mul hK]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- For large `n`, the points of `Λ_n` near a point `b` of the limit, in the ball given by
`exists_radius`, are arbitrarily close to `b`. -/
private theorem eventually_dist_lt {Λ : ℕ → Set E} {Γ : Set E} (hΛ : WeakConv Λ Γ) {b : E}
    (hb : b ∈ Γ) {r : ℝ} (hr : r ≤ 1 / 4) (h3 : Γ ∩ ball b (3 * r) ⊆ {b}) {η : ℝ} (hη : 0 < η)
    (hηr : η ≤ r) : ∀ᶠ n in atTop, (∀ a ∈ Λ n ∩ ball b r, dist a b < η) ∧
      (Λ n ∩ ball b η).Nonempty := by
  obtain ⟨n₀, hn₀⟩ := lemma4_1.1 hΛ (‖b‖ + 1) η (by positivity) hη
  filter_upwards [eventually_ge_atTop n₀] with n hn
  constructor
  · intro a ha
    have har := mem_ball.1 ha.2
    have haR : a ∈ ball (0 : E) (‖b‖ + 1) := by
      rw [mem_ball_zero_iff]
      have := norm_le_norm_add_norm_sub' a b
      rw [← dist_eq_norm] at this
      linarith
    obtain ⟨b', hb', hab⟩ := mem_thickening_iff.1 ((hn₀ n hn).2 ⟨ha.1, haR⟩)
    have : b' = b := h3 ⟨hb', by
      rw [mem_ball]
      linarith [dist_triangle_left b' b a]⟩
    rwa [this] at hab
  · obtain ⟨a, ha, hba⟩ := mem_thickening_iff.1 ((hn₀ n hn).1 ⟨hb, by
      rw [mem_ball_zero_iff]; exact lt_add_one _⟩)
    exact ⟨a, ha, by rwa [mem_ball, dist_comm]⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A sum of bounded terms over the points of `Λ` in a ball of radius at most `1`. -/
private theorem norm_sum_indicator_mul_le {Λ : Set E} {N : ℕ} (hN : rel Λ ≤ N) (T : Finset E)
    (hT : ∀ x ∈ T, x ∈ Λ) {b : E} {r : ℝ} (hr : r ≤ 1) {d g : E → ℂ} {M δ : ℝ}
    (hd : ∀ x, ‖d x‖ ≤ M) (hδ : 0 ≤ δ) (hg : ∀ x ∈ T, x ∈ ball b r → ‖g x‖ ≤ δ) :
    ‖∑ x ∈ T, (ball b r).indicator d x * g x‖ ≤ N * M * δ := by
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans (hd b)
  have hsub : ∑ x ∈ T, (ball b r).indicator d x * g x =
      ∑ x ∈ T with x ∈ ball b r, d x * g x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Set.indicator_apply]
    split_ifs <;> simp
  have hcard : (T.filter fun x ↦ x ∈ ball b r).card ≤ N := by
    have : ((T.filter fun x ↦ x ∈ ball b r) : Set E).encard ≤ N := by
      refine (encard_le_encard fun x hx ↦ ?_).trans
        ((le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) b).trans hN)
      rw [Finset.coe_filter] at hx
      exact ⟨hT x hx.1, ball_subset_ball hr hx.2⟩
    rwa [encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast] at this
  rw [hsub]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ M * δ) fun x hx ↦ ?_).trans ?_
  · rw [Finset.mem_filter] at hx
    rw [norm_mul]
    exact mul_le_mul (hd x) (hg x hx.1 hx.2) (norm_nonneg _) hM
  · rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (mul_nonneg hM hδ)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The sums over `Λ_n` of a function with compact support are close to the sums over the points
of the limit, weighted by the masses of the coefficients near these points. -/
private theorem tendsto_tsum_sub_sum {Λ : ℕ → Set E} {Γ : Set E} (hΛ : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ n, rel (Λ n) ≤ N) {c : ℕ → E → ℂ} {M : ℝ≥0} (hc : ∀ n x, ‖c n x‖ ≤ M)
    (hcΛ : ∀ n, ∀ x ∉ Λ n, c n x = 0) {r : E → ℝ} (hr : ∀ b, 0 < r b ∧ r b ≤ 1 / 4)
    (h3 : ∀ b, Γ ∩ ball b (3 * r b) ⊆ {b}) {φ : E → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {R : ℝ} (hR : 0 < R) (hφR : ∀ y, φ y ≠ 0 → ‖y‖ < R)
    (F : Finset E) (hF : ∀ b, b ∈ F ↔ b ∈ Γ ∧ ‖b‖ < R + 1) :
    Tendsto (fun n ↦ (∑' x, c n x * φ x) -
      ∑ b ∈ F, (∑' x, (ball b (r b)).indicator (c n) x) * φ b) atTop (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  set K : ℝ := F.card * N * M + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuous_iff.1
    (hφc.uniformContinuous_of_continuous hφ) (ε / K) (by positivity)
  obtain ⟨η, hη, hηη, hηF, hη1⟩ : ∃ η > 0, η ≤ η₁ ∧ (∀ b ∈ F, η ≤ r b) ∧ η ≤ 1 / 4 := by
    have : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ η₁ ∧ (∀ b ∈ F, η ≤ r b) ∧ η ≤ 1 / 4 := by
      refine nhdsWithin_le_nhds (((eventually_le_nhds hη₁).and
        ((F.eventually_all.2 fun b _ ↦ eventually_le_nhds (hr b).1).and
          (eventually_le_nhds (by norm_num)))))
    obtain ⟨η, h, h0⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨η, h0, h⟩
  have hnear : ∀ᶠ n in atTop, ∀ b ∈ F, ∀ a ∈ Λ n ∩ ball b (r b), dist a b < η := by
    refine (F.eventually_all.2 fun b hb ↦ ?_)
    exact (eventually_dist_lt hΛ ((hF b).1 hb).1 (hr b).2 (h3 b) hη (hηF b hb)).mono fun _ h ↦ h.1
  obtain ⟨n₀, hn₀⟩ := lemma4_1.1 hΛ (R + 1) η (by positivity) hη
  filter_upwards [hnear, eventually_ge_atTop n₀] with n hn hnn
  have hfin : (Λ n ∩ ball (0 : E) (R + 2)).Finite :=
    finite_inter_ball (isRelativelySeparated_of_rel_le (hN n)) _ _
  set T := hfin.toFinset with hT
  have hTmem : ∀ x, x ∈ T ↔ x ∈ Λ n ∧ ‖x‖ < R + 2 := fun x ↦ by
    rw [hT, Finite.mem_toFinset, mem_inter_iff, mem_ball_zero_iff]
  have hBT : ∀ b ∈ F, ∀ x ∉ T, (ball b (r b)).indicator (c n) x = 0 := by
    intro b hb x hx
    refine indicator_apply_eq_zero.2 fun hxb ↦ hcΛ n x fun hxΛ ↦ hx ((hTmem x).2 ⟨hxΛ, ?_⟩)
    have := norm_le_norm_add_norm_sub' x b
    rw [← dist_eq_norm] at this
    linarith [((hF b).1 hb).2, mem_ball.1 hxb, (hr b).2]
  have h1 : ∑' x, c n x * φ x = ∑ x ∈ T, c n x * φ x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    by_contra h
    exact hx ((hTmem x).2 ⟨by_contra fun h' ↦ left_ne_zero_of_mul h (hcΛ n x h'),
      (hφR x (right_ne_zero_of_mul h)).trans (by linarith)⟩)
  have h2 : ∀ b ∈ F, ∑' x, (ball b (r b)).indicator (c n) x =
      ∑ x ∈ T, (ball b (r b)).indicator (c n) x := fun b hb ↦ tsum_eq_sum (hBT b hb)
  have h3' : ∑ x ∈ T, c n x * φ x =
      ∑ b ∈ F, ∑ x ∈ T, (ball b (r b)).indicator (c n) x * φ x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases h0 : c n x * φ x = 0
    · rw [h0, Finset.sum_eq_zero fun b _ ↦ ?_]
      rw [Set.indicator_apply]
      split_ifs <;> simp [h0]
    have hxΛ := ((hTmem x).1 hx).1
    have hxR := hφR x (right_ne_zero_of_mul h0)
    obtain ⟨b, hb, hxb⟩ := mem_thickening_iff.1 ((hn₀ n hnn).2
      ⟨hxΛ, mem_ball_zero_iff.2 (hxR.trans (lt_add_one R))⟩)
    have hbF : b ∈ F := by
      refine (hF b).2 ⟨hb, ?_⟩
      have := norm_le_norm_add_norm_sub x b
      rw [← dist_eq_norm] at this
      linarith
    have hxbr : x ∈ ball b (r b) := mem_ball.2 (hxb.trans_le (hηF b hbF))
    rw [Finset.sum_eq_single_of_mem b hbF, indicator_of_mem hxbr]
    intro b' hb' hne
    rw [indicator_of_notMem, zero_mul]
    intro hxb'
    have := (hn b' hb' x ⟨hxΛ, hxb'⟩)
    refine hne (h3 b ⟨((hF b').1 hb').1, mem_ball.2 ?_⟩)
    linarith [dist_triangle_left b' b x, hηF b hbF, (hr b).1]
  have hterm : ∀ b ∈ F, ‖∑ x ∈ T, (ball b (r b)).indicator (c n) x * (φ x - φ b)‖ ≤
      N * M * (ε / K) := by
    intro b hb
    refine norm_sum_indicator_mul_le (hN n) T (fun x hx ↦ ((hTmem x).1 hx).1)
      (by linarith [(hr b).2]) (hc n) (by positivity) fun x hx hxb ↦ ?_
    rw [← dist_eq_norm]
    exact (huc ((hn b hb x ⟨((hTmem x).1 hx).1, hxb⟩).trans_le hηη)).le
  have hdiff : (∑' x, c n x * φ x) -
      ∑ b ∈ F, (∑' x, (ball b (r b)).indicator (c n) x) * φ b =
      ∑ b ∈ F, ∑ x ∈ T, (ball b (r b)).indicator (c n) x * (φ x - φ b) := by
    rw [h1, h3', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [h2 b hb, Finset.sum_mul, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  rw [dist_zero_right, hdiff]
  refine (norm_sum_le_of_le _ hterm).trans_lt ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_assoc', mul_div_assoc', div_lt_iff₀ hK0, hK]
  nlinarith

/-- **Convergence of the sums.** If `Λ_n → Γ` weakly, the coefficients are bounded and their
masses near each point `b` of `Γ` converge to `c₀ b`, then the sums against test functions
converge. -/
private theorem tendsto_tsum_mul {Λ : ℕ → Set E} {Γ : Set E} (hΛ : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ n, rel (Λ n) ≤ N) {c : ℕ → E → ℂ} {M : ℝ≥0} (hc : ∀ n x, ‖c n x‖ ≤ M)
    (hcΛ : ∀ n, ∀ x ∉ Λ n, c n x = 0) {c₀ : E → ℂ} {K : ℝ} (hc₀ : ∀ x, ‖c₀ x‖ ≤ K)
    (hc₀Γ : ∀ x ∉ Γ, c₀ x = 0) {r : E → ℝ} (hr : ∀ b, 0 < r b ∧ r b ≤ 1 / 4)
    (h3 : ∀ b, Γ ∩ ball b (3 * r b) ⊆ {b})
    (hm : ∀ b ∈ Γ, Tendsto (fun n ↦ ∑' x, (ball b (r b)).indicator (c n) x) atTop (𝓝 (c₀ b)))
    {f : E → ℂ} (hf : IsAmalgamTest f) :
    Tendsto (fun n ↦ ∑' x, c n x * f x) atTop (𝓝 (∑' x, c₀ x * f x)) := by
  have hΓN : rel Γ ≤ N := rel_le_of_weakConv hΛ (Eventually.of_forall hN)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hK : 0 ≤ max K M := le_max_of_le_right M.coe_nonneg
  obtain ⟨φ, R, hR, hφ, hφc, hφR, happ⟩ :=
    exists_cutoff hf N hK (show 0 < ε / 3 by positivity)
  have hfin : (Γ ∩ ball (0 : E) (R + 1)).Finite :=
    finite_inter_ball (isRelativelySeparated_of_rel_le hΓN) _ _
  set F := hfin.toFinset with hFdef
  have hF : ∀ b, b ∈ F ↔ b ∈ Γ ∧ ‖b‖ < R + 1 := fun b ↦ by
    rw [hFdef, Finite.mem_toFinset, mem_inter_iff, mem_ball_zero_iff]
  have h0 : ∑' x, c₀ x * φ x = ∑ b ∈ F, c₀ b * φ b := by
    refine tsum_eq_sum fun x hx ↦ ?_
    by_contra h
    exact hx ((hF x).2 ⟨by_contra fun h' ↦ left_ne_zero_of_mul h (hc₀Γ x h'),
      (hφR x (right_ne_zero_of_mul h)).trans (lt_add_one R)⟩)
  have hsum : Tendsto (fun n ↦ ∑ b ∈ F, (∑' x, (ball b (r b)).indicator (c n) x) * φ b) atTop
      (𝓝 (∑ b ∈ F, c₀ b * φ b)) :=
    tendsto_finsetSum _ fun b hb ↦ (hm b ((hF b).1 hb).1).mul_const _
  have hlim := (tendsto_tsum_sub_sum hΛ hN hc hcΛ hr h3 hφ hφc hR hφR F hF).add hsum
  simp only [sub_add_cancel, zero_add, ← h0] at hlim
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 3) (by positivity)] with n hn
  have h1 := happ (Λ n) (c n) (hN n) (fun x ↦ (hc n x).trans (le_max_right _ _)) (hcΛ n)
  have h2 := happ Γ c₀ hΓN (fun x ↦ (hc₀ x).trans (le_max_left _ _)) hc₀Γ
  have h4 := dist_triangle4_right (∑' x, c n x * f x) (∑' x, c₀ x * f x)
    (∑' x, c n x * φ x) (∑' x, c₀ x * φ x)
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] [NormedAddCommGroup E] in
/-- The sum over a set, written with the indicator function of the set. -/
private theorem tsum_indicator_one_mul (Λ : Set E) (f : E → ℂ) :
    ∑' x, Λ.indicator 1 x * f x = ∑' a : Λ, f a := by
  rw [tsum_subtype Λ f]
  refine tsum_congr fun x ↦ ?_
  by_cases h : x ∈ Λ <;> simp [h]

/-- For uniformly separated sets, weak convergence of the sets is convergence of the measures; the
limit set is then relatively separated, and so closed. -/
theorem weakConv_iff_tendsto_shah {Λ : ℕ → Set E} {Γ : Set E} (hΛ : 0 < ⨅ n, sep (Λ n)) :
    WeakConv Λ Γ ↔ IsRelativelySeparated Γ ∧ TendstoAmalgamPos (fun n ↦ shah (Λ n)) (shah Γ) := by
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ n, ∀ a ∈ Λ n, ∀ b ∈ Λ n, a ≠ b → δ ≤ dist a b := by
    obtain ⟨t, ht0, ht⟩ := exists_between hΛ
    have httop : t ≠ ∞ := ne_top_of_lt ht
    refine ⟨t.toReal, ENNReal.toReal_pos ht0.ne' httop, fun n a ha b hb hab ↦ ?_⟩
    have h1 : t ≤ edist a b := by
      refine ht.le.trans ((iInf_le _ n).trans ?_)
      exact iInf₂_le_of_le a ha (iInf₂_le_of_le b hb (iInf_le _ hab))
    have := ENNReal.toReal_mono (edist_ne_top a b) h1
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at this
  obtain ⟨N, hN⟩ := Loc.exists_encard_le_of_le_dist (E := E) hδ
  have hrel : ∀ n, rel (Λ n) ≤ N := fun n ↦ iSup_le (hN (Λ n) (hsep n))
  have hrs := fun n ↦ isRelativelySeparated_of_rel_le (hrel n)
  constructor
  swap
  · rintro ⟨hΓ, h⟩
    have := lemma4_4 (fun n ↦ iSup_shah_ball_lt_top (hrs n)) (iSup_shah_ball_lt_top hΓ)
      (fun n ↦ isNaturalValued_shah (Λ n)) h
    simpa only [support_shah (hrs _), support_shah hΓ] using this
  intro h
  have hΓN : rel Γ ≤ N := rel_le_of_weakConv h (Eventually.of_forall hrel)
  have hΓ := isRelativelySeparated_of_rel_le hΓN
  refine ⟨hΓ, fun f hf ↦ ?_⟩
  obtain ⟨r, hr, h3⟩ := exists_radius hΓ
  have h1 : ∀ n, ∫ x, f x ∂shah (Λ n) = ∑' x, (Λ n).indicator 1 x * f x := fun n ↦ by
    rw [tsum_indicator_one_mul, (hasSum_integral_shah (hrs n) hf).tsum_eq]
  have h2 : ∫ x, f x ∂shah Γ = ∑' x, Γ.indicator 1 x * f x := by
    rw [tsum_indicator_one_mul, (hasSum_integral_shah hΓ hf).tsum_eq]
  simp only [h1, h2]
  have hle : ∀ (S : Set E) (x : E), ‖S.indicator (1 : E → ℂ) x‖ ≤ (1 : ℝ≥0) := fun S x ↦ by
    by_cases h : x ∈ S <;> simp [h]
  refine tendsto_tsum_mul h hrel (M := 1) (fun n x ↦ hle _ x)
    (fun n x hx ↦ indicator_of_notMem hx _) (fun x ↦ hle _ x)
    (fun x hx ↦ indicator_of_notMem hx _) hr h3 (fun b hb ↦ ?_) hf
  refine tendsto_const_nhds.congr' (EventuallyEq.symm ?_)
  have hη : 0 < min (r b) (δ / 2) := lt_min (hr b).1 (half_pos hδ)
  filter_upwards [eventually_dist_lt h hb (hr b).2 (h3 b) hη (min_le_left _ _)] with n hn
  obtain ⟨a, ha, hab⟩ := hn.2
  have habr : a ∈ ball b (r b) := ball_subset_ball (min_le_left _ _) hab
  rw [tsum_eq_single a, indicator_of_mem habr, indicator_of_mem ha, indicator_of_mem hb,
    Pi.one_apply, Pi.one_apply]
  intro x hx
  refine indicator_apply_eq_zero.2 fun hxb ↦ indicator_of_notMem (fun hxΛ ↦ hx ?_) _
  by_contra hne
  have h4 := (hn.1 x ⟨hxΛ, hxb⟩).trans_le (min_le_right _ _)
  have h5 := (hn.1 a ⟨ha, habr⟩).trans_le (min_le_right _ _)
  linarith [hsep n x hxΛ a ha hne, dist_triangle_right x a b]

/-- A series of translated bumps with summable coefficients is a test function. -/
private theorem isAmalgamTest_tsum_translate {h : E → ℝ} (hh : Continuous h)
    (hhc : HasCompactSupport h) (h0 : ∀ y, 0 ≤ h y) (h1 : ∀ y, h y ≤ 1) {a : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hs : Summable a) (x : ℕ → E) :
    Continuous (fun y ↦ ∑' k, a k * h (y - x k)) ∧
      IsAmalgamTest (fun y ↦ ((∑' k, a k * h (y - x k) : ℝ) : ℂ)) := by
  have hbd : ∀ k y, ‖a k * h (y - x k)‖ ≤ a k := fun k y ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (ha k) (h0 _))]
    exact mul_le_of_le_one_right (ha k) (h1 _)
  have hcont : Continuous fun y ↦ ∑' k, a k * h (y - x k) :=
    continuous_tsum (fun k ↦ continuous_const.mul (hh.comp (continuous_sub_right _))) hs hbd
  have hc : Continuous fun y ↦ ((∑' k, a k * h (y - x k) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hcont
  refine ⟨hcont, hc, ?_⟩
  set H : E → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (h y)
  have hHfin : Loc.amalgamNorm H < ∞ := by
    have htest := isAmalgamTest_of_hasCompactSupport (Complex.continuous_ofReal.comp hh)
      (hhc.comp_left Complex.ofReal_zero)
    have h2 := htest.2
    rw [amalgamENorm_eq_amalgamSupNorm htest.1] at h2
    have h3 : (fun y ↦ ‖((h y : ℝ) : ℂ)‖ₑ) = H := funext fun y ↦ by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (h0 y)]
    rw [← h3]
    exact h2
  have hpt : ∀ y, ‖((∑' k, a k * h (y - x k) : ℝ) : ℂ)‖ₑ ≤
      ∑' k, ENNReal.ofReal (a k) * H (y - x k) := by
    intro y
    have hsy : Summable fun k ↦ a k * h (y - x k) := Summable.of_norm_bounded hs fun k ↦ hbd k y
    have hn : ∀ k, 0 ≤ a k * h (y - x k) := fun k ↦ mul_nonneg (ha k) (h0 _)
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hn),
      ENNReal.ofReal_tsum_of_nonneg hn hsy]
    exact (tsum_congr fun k ↦ ENNReal.ofReal_mul (ha k)).le
  have htr : ∀ k z, Loc.sup1 (fun y ↦ H (y - x k)) z ≤ Loc.sup1 H (z - x k) := fun k z ↦
    iSup₂_le fun y hy ↦ Loc.le_sup1_of_mem_ball H (by rwa [mem_ball, dist_sub_right])
  have hsup : ∀ z, Loc.sup1 (fun y ↦ ∑' k, ENNReal.ofReal (a k) * H (y - x k)) z ≤
      ∑' k, ENNReal.ofReal (a k) * Loc.sup1 H (z - x k) := fun z ↦
    iSup₂_le fun y hy ↦ tsum_le_tsum fun k ↦ mul_le_mul' le_rfl
      ((Loc.le_sup1_of_mem_ball (fun y ↦ H (y - x k)) hy).trans (htr k z))
  rw [amalgamENorm_eq_amalgamSupNorm hc]
  refine (Loc.amalgamNorm_mono hpt).trans_lt ((lintegral_mono hsup).trans_lt ?_)
  have hm : ∀ k, Measurable fun z ↦ Loc.sup1 H (z - x k) := fun k ↦
    (Loc.measurable_sup1 H).comp (measurable_sub_const _)
  rw [lintegral_tsum fun k ↦ ((hm k).const_mul _).aemeasurable]
  have hint : ∀ k, ∫⁻ z, ENNReal.ofReal (a k) * Loc.sup1 H (z - x k) =
      ENNReal.ofReal (a k) * Loc.amalgamNorm H := fun k ↦ by
    rw [lintegral_const_mul _ (hm k), lintegral_sub_right_eq_self (Loc.sup1 H) (x k),
      Loc.amalgamNorm_eq]
  simp only [hint]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hs.tsum_ofReal_ne_top) hHfin

/-- If the measures `Ш_{Λ_n}` converge, then the sets are uniformly relatively separated. -/
private theorem iSup_rel_lt_top_of_tendsto {Λ : ℕ → Set E}
    (hΛ : ∀ n, IsRelativelySeparated (Λ n)) {μ : Measure E}
    (h : TendstoAmalgamPos (fun n ↦ shah (Λ n)) μ) : ⨆ n, rel (Λ n) < ⊤ := by
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  have hpick : ∀ k : ℕ, ∃ n x, ((4 ^ k : ℕ) : ℕ∞) ≤ (Λ n ∩ ball x 1).encard := by
    intro k
    obtain ⟨n, hn⟩ := iSup_eq_top.1 htop _ (ENat.natCast_lt_top (4 ^ k))
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 hn
    exact ⟨n, x, hx.le⟩
  choose n x hx using hpick
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  set g : E → ℝ := fun y ↦ ∑' k, (1 / 2 : ℝ) ^ k * b (y - x k)
  have htest := isAmalgamTest_tsum_translate b.continuous b.hasCompactSupport
    (fun _ ↦ b.nonneg) (fun _ ↦ b.le_one) (a := fun k ↦ (1 / 2 : ℝ) ^ k)
    (fun _ ↦ by positivity) summable_geometric_two x
  obtain ⟨B, hB⟩ := (h _ htest.2).norm.bddAbove_range
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (one_lt_two (α := ℝ))
  set m := n k
  have hmu := iSup_shah_ball_lt_top (hΛ m)
  have := isLocallyFiniteMeasure_of_iSup_ball hmu
  have hgi : Integrable g (shah (Λ m)) := by
    exact (htest.2.integrable hmu).re
  have hfin : shah (Λ m) (ball (x k) 1) ≠ ∞ :=
    ((le_iSup (fun x ↦ shah (Λ m) (ball x 1)) (x k)).trans_lt hmu).ne
  have hcount : (4 : ℝ) ^ k ≤ (shah (Λ m)).real (ball (x k) 1) := by
    have h4 : ((4 ^ k : ℕ) : ℝ≥0∞) ≤ shah (Λ m) (ball (x k) 1) := by
      rw [shah_apply _ measurableSet_ball, ← ENat.toENNReal_coe, ENat.toENNReal_le]
      exact hx k
    have := ENNReal.toReal_mono hfin h4
    rw [measureReal_def]
    simpa using this
  have hle : (1 / 2 : ℝ) ^ k * (shah (Λ m)).real (ball (x k) 1) ≤ ∫ y, g y ∂shah (Λ m) := by
    rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_ball]
    refine integral_mono ((integrable_indicator_iff measurableSet_ball).2
      (integrableOn_const hfin)) hgi fun y ↦ ?_
    have hn : ∀ j, 0 ≤ (1 / 2 : ℝ) ^ j * b (y - x j) := fun j ↦
      mul_nonneg (by positivity) b.nonneg
    by_cases hy : y ∈ ball (x k) 1
    swap
    · rw [indicator_of_notMem hy]
      exact tsum_nonneg hn
    rw [indicator_of_mem hy]
    have hb : b (y - x k) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]; exact (mem_ball.1 hy).le)
    have hsy : Summable fun j ↦ (1 / 2 : ℝ) ^ j * b (y - x j) :=
      Summable.of_nonneg_of_le hn (fun j ↦ mul_le_of_le_one_right (by positivity) b.le_one)
        summable_geometric_two
    refine le_trans ?_ (hsy.le_tsum k fun j _ ↦ hn j)
    rw [hb, mul_one]
  have hBm : ‖∫ y, ((g y : ℝ) : ℂ) ∂shah (Λ m)‖ ≤ B := hB ⟨m, rfl⟩
  rw [integral_complex_ofReal, Complex.norm_real] at hBm
  have h2k : (2 : ℝ) ^ k = (1 / 2) ^ k * 4 ^ k := by
    rw [← mul_pow]; norm_num
  have := (mul_le_mul_of_nonneg_left hcount (by positivity)).trans hle
  rw [← h2k] at this
  exact absurd ((this.trans (Real.le_norm_self _)).trans hBm) (not_le.2 hk)

/-- **Lemma 4.5 (a).** -/
theorem lemma4_5a {Λ : ℕ → Set E} (hΛ : ∀ n, IsRelativelySeparated (Λ n)) {μ : Measure E}
    (hμ : ⨆ x, μ (ball x 1) < ∞) (h : TendstoAmalgamPos (fun n ↦ shah (Λ n)) μ) :
    ⨆ n, rel (Λ n) < ⊤ ∧ WeakConv Λ μ.support := by
  have hsup := iSup_rel_lt_top_of_tendsto hΛ h
  refine ⟨hsup, ?_⟩
  have := lemma4_4 (fun n ↦ iSup_shah_ball_lt_top (hΛ n)) hμ
    (fun n ↦ isNaturalValued_shah (Λ n)) h
  simpa only [support_shah (hΛ _)] using this

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A finite limit superior of `rel` gives an eventual natural bound. -/
private theorem exists_eventually_rel_le {Λ : ℕ → Set E}
    (h : limsup (fun n ↦ rel (Λ n)) atTop < ⊤) : ∃ N : ℕ, ∀ᶠ n in atTop, rel (Λ n) ≤ N := by
  obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.1 h.ne
  have : limsup (fun n ↦ rel (Λ n)) atTop < ((L + 1 : ℕ) : ℕ∞) := by
    rw [← hL, ENat.natCast_lt_natCast]
    exact Nat.lt_succ_self L
  exact ⟨L + 1, (eventually_lt_of_limsup_lt this).mono fun _ h ↦ h.le⟩

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **Lemma 4.5 (b).** -/
theorem lemma4_5b {Λ : ℕ → Set E} (h : limsup (fun n ↦ rel (Λ n)) atTop < ⊤) :
    ∃ (k : ℕ → ℕ) (Γ : Set E), StrictMono k ∧ IsRelativelySeparated Γ ∧
      WeakConv (fun n ↦ Λ (k n)) Γ := by
  obtain ⟨N, hN⟩ := exists_eventually_rel_le h
  obtain ⟨k, Γ, hk, -, hw⟩ := Loc.exists_subseq_weakConv Λ
  have hw' : WeakConv (fun n ↦ Λ (k n)) Γ := weakConv_iff.2 hw
  refine ⟨k, Γ, hk, isRelativelySeparated_of_rel_le (N := N) (rel_le_of_weakConv hw' ?_), hw'⟩
  exact hk.tendsto_atTop.eventually hN

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- **Lemma 4.5 (c).** In the paper the limit is relatively separated and in particular closed. -/
theorem lemma4_5c {Λ : ℕ → Set E} (h : limsup (fun n ↦ rel (Λ n)) atTop < ⊤) {Γ : Set E}
    (hΓ : WeakConv Λ Γ) : IsRelativelySeparated Γ ∧ IsClosed Γ := by
  obtain ⟨N, hN⟩ := exists_eventually_rel_le h
  have := isRelativelySeparated_of_rel_le (N := N) (rel_le_of_weakConv hΓ hN)
  exact ⟨this, IsRelativelySeparated.isClosed this⟩

/-- The norm of `ℓ^∞`. -/
private theorem lpNorm_top {ι : Type*} (c : ι → ℂ) : lpNorm ∞ c = ⨆ i, ‖c i‖ₑ := ite_eq_left rfl

/-- The norm of `ℓ^1`. -/
private theorem lpNorm_one {ι : Type*} (c : ι → ℂ) : lpNorm 1 c = ∑' i, ‖c i‖ₑ := by
  simp [lpNorm]

/-- **Lemma 4.6.** The measure `μ = ∑_{a ∈ Λ} c_a δ_a` for a relatively separated set `Λ` and a
bounded sequence `c`: its total variation is `‖c‖₁`, and its norm in `W(M, L^∞)` is comparable with
`‖c‖_∞`. -/
theorem lemma4_6 {Λ : Set E} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞) :
    ∃ μ : AmalgamMeasure E, μ.support ⊆ Λ ∧
      (∀ f : E → ℂ, IsAmalgamTest f → HasSum (fun a : Λ ↦ c a * f a) (μ.integral f)) ∧
      μ.variation univ = lpNorm 1 c ∧ lpNorm ∞ c ≤ μ.norm ∧ μ.norm ≤ rel Λ * lpNorm ∞ c := by
  classical
  obtain ⟨N, hN⟩ := exists_rel_le_natCast hΛ
  have hcount : Countable Λ := (isRelSep_of_rel_le hN).countable
  have hcl : IsClosed Λ := IsRelativelySeparated.isClosed hΛ
  set ν : Measure E := Measure.sum fun a : Λ ↦ ‖c a‖ₑ • Measure.dirac (a : E) with hν
  set h : E → ℂ := fun x ↦
    if hx : x ∈ Λ then (if c ⟨x, hx⟩ = 0 then 1 else c ⟨x, hx⟩ / (‖c ⟨x, hx⟩‖ : ℂ)) else 1 with hh
  have hhm : Measurable h := by
    refine (measurable_const (a := (1 : ℂ))).measurable_of_countable_ne
      ((countable_coe_iff.1 hcount).mono fun x hx ↦ by_contra fun hxΛ ↦ hx ?_)
    simp [hh, hxΛ]
  have hhn : ∀ x, ‖h x‖ = 1 := by
    intro x
    simp only [hh]
    split_ifs with hx h0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
    · exact norm_one
  have happ : ∀ A, MeasurableSet A → ν A = ∑' a : Λ, ‖c a‖ₑ * A.indicator 1 (a : E) := by
    intro A hA
    rw [hν, Measure.sum_apply _ hA]
    simp only [smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  have hle : ∀ A, MeasurableSet A → ν A ≤ lpNorm ∞ c * shah Λ A := by
    intro A hA
    rw [happ A hA, shah, Measure.sum_apply _ hA, ← ENNReal.tsum_mul_left, lpNorm_top]
    refine tsum_le_tsum fun a ↦ ?_
    rw [Measure.dirac_apply' _ hA]
    exact mul_le_mul' (le_iSup (fun a ↦ ‖c a‖ₑ) a) le_rfl
  have hnorm : ⨆ x, ν (ball x 1) ≤ rel Λ * lpNorm ∞ c := by
    refine iSup_le fun x ↦ (hle _ measurableSet_ball).trans ?_
    rw [mul_comm, ← iSup_shah_ball Λ]
    exact mul_le_mul' (le_iSup (fun x ↦ shah Λ (ball x 1)) x) le_rfl
  have hfin : ⨆ x, ν (ball x 1) < ∞ := by
    refine hnorm.trans_lt (ENNReal.mul_lt_top ?_ hc)
    rw [← ENat.toENNReal_top, ENat.toENNReal_lt]
    exact hΛ
  let μ : AmalgamMeasure E := ⟨ν, h, hhm, hhn, hfin⟩
  have hsupp : μ.support ⊆ Λ := by
    refine Measure.support_subset_of_isClosed hcl (mem_ae_iff.2 ?_)
    rw [show μ.variation = ν from rfl, happ _ hcl.measurableSet.compl]
    simp
  refine ⟨μ, hsupp, fun f hf ↦ ?_, ?_, ?_, hnorm⟩
  · have hi : Integrable (fun x ↦ f x * h x) ν :=
      (hf.integrable hfin).mul_bdd hhm.aestronglyMeasurable (ae_of_all _ fun x ↦ (hhn x).le)
    have hs := hasSum_integral_measure hi
    have hterm : ∀ a : Λ, ∫ x, f x * h x ∂(‖c a‖ₑ • Measure.dirac (a : E)) = c a * f a := by
      intro a
      rw [integral_smul_measure, integral_dirac, toReal_eNorm, Complex.real_smul]
      have : (‖c a‖ : ℂ) * h a = c a := by
        simp only [hh, a.property, dite_eq_left, Subtype.coe_eta]
        split_ifs with h0
        · simp [h0]
        · rw [mul_div_cancel₀]
          exact_mod_cast norm_ne_zero_iff.2 h0
      rw [mul_left_comm, this, mul_comm]
    simp only [hterm] at hs
    exact hs
  · change ν univ = _
    rw [happ _ MeasurableSet.univ, lpNorm_one]
    simp
  · rw [lpNorm_top]
    refine iSup_le fun a ↦ le_trans ?_ (le_iSup (fun x ↦ ν (ball x 1)) (a : E))
    rw [happ _ measurableSet_ball]
    refine le_trans ?_ (le_tsum _ a)
    rw [indicator_of_mem (mem_ball_self one_pos), Pi.one_apply, mul_one]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The mass of bounded coefficients on `Λ` in a ball of radius at most `1`. -/
private theorem norm_tsum_indicator_le {Λ : Set E} {N : ℕ} (hN : rel Λ ≤ N) {d : E → ℂ} {M : ℝ≥0}
    (hd : ∀ x, ‖d x‖ ≤ M) (hdΛ : ∀ x ∉ Λ, d x = 0) (b : E) {r : ℝ} (hr : r ≤ 1) :
    ‖∑' x, (ball b r).indicator d x‖ ≤ N * M := by
  classical
  have hb : (Λ ∩ ball b 1).encard ≤ N := (le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) b).trans hN
  have hfin : (Λ ∩ ball b 1).Finite := finite_of_encard_le_coe hb
  have hcard : hfin.toFinset.card ≤ N := by
    rwa [hfin.encard_eq_coe_toFinset_card, ENat.natCast_le_natCast] at hb
  rw [tsum_eq_sum (s := hfin.toFinset) fun x hx ↦ indicator_apply_eq_zero.2 fun hxb ↦
    hdΛ x fun hxΛ ↦ hx (hfin.mem_toFinset.2 ⟨hxΛ, ball_subset_ball hr hxb⟩)]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ (M : ℝ)) fun x _ ↦
    (norm_indicator_le_norm_self _ _).trans (hd x)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) M.coe_nonneg

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The masses of coefficients in disjoint balls add up to at most their `ℓ¹` norm. -/
private theorem sum_enorm_tsum_indicator_le (d : E → ℂ) {r : E → ℝ} (F : Finset E)
    (hF : (F : Set E).PairwiseDisjoint fun b ↦ ball b (r b)) :
    ∑ b ∈ F, ‖∑' x, (ball b (r b)).indicator d x‖ₑ ≤ ∑' x, ‖d x‖ₑ := by
  have h1 : ∀ b, ‖∑' x, (ball b (r b)).indicator d x‖ₑ ≤
      ∑' x, (ball b (r b)).indicator (fun x ↦ ‖d x‖ₑ) x := fun b ↦
    eNorm_tsum_le_tsum_eNorm.trans_eq (tsum_congr fun x ↦
      eNorm_indicator_eq_indicator_eNorm d x)
  refine (Finset.sum_le_sum fun b _ ↦ h1 b).trans ?_
  rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine tsum_le_tsum fun x ↦ ?_
  rw [← Finset.indicator_biUnion_apply F _ hF]
  exact indicator_le_self _ _ x

/-- Compactness of bounded sequences of discrete measures: if `Λ_n → Γ` weakly, the sets are
uniformly relatively separated and the coefficients `c^n` on `Λ_n` are uniformly bounded, then a
subsequence of the measures `∑ c^n_a δ_a` converges to a measure `∑_{b ∈ Γ} c_b δ_b`. The norms in
`ℓ¹` do not increase. -/
theorem exists_subseq_tendsto_discrete {Λ : ℕ → Set E} {Γ : Set E} (hΛ : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ n, rel (Λ n) ≤ N) {c : (n : ℕ) → Λ n → ℂ} {M : ℝ≥0}
    (hc : ∀ n, lpNorm ∞ (c n) ≤ M) :
    ∃ (k : ℕ → ℕ) (c₀ : Γ → ℂ), StrictMono k ∧ lpNorm ∞ c₀ < ∞ ∧
      (∀ f : E → ℂ, IsAmalgamTest f →
        Tendsto (fun n ↦ ∑' a : Λ (k n), c (k n) a * f a) atTop (𝓝 (∑' b : Γ, c₀ b * f b))) ∧
      ∀ S : ℝ≥0, (∀ n, lpNorm 1 (c n) ≤ S) → lpNorm 1 c₀ ≤ S := by
  classical
  have hΓN : rel Γ ≤ N := rel_le_of_weakConv hΛ (Eventually.of_forall hN)
  have hΓrs := isRelativelySeparated_of_rel_le hΓN
  have hΓc : Countable Γ := (isRelSep_of_rel_le hΓN).countable
  obtain ⟨r, hr, h3⟩ := exists_radius hΓrs
  set d : ℕ → E → ℂ := fun n x ↦ if h : x ∈ Λ n then c n ⟨x, h⟩ else 0 with hd
  have hdc : ∀ n (a : Λ n), d n a = c n a := fun n a ↦ by simp [hd, a.property]
  have hd0 : ∀ n, ∀ x ∉ Λ n, d n x = 0 := fun n x hx ↦ dite_eq_right hx
  have hdM : ∀ n x, ‖d n x‖ ≤ M := by
    intro n x
    by_cases hx : x ∈ Λ n
    swap
    · simp [hd0 n x hx]
    have h1 := (le_iSup (fun a ↦ ‖c n a‖ₑ) ⟨x, hx⟩).trans ((lpNorm_top (c n)).symm.le.trans (hc n))
    rw [hdc n ⟨x, hx⟩]
    exact_mod_cast h1
  set m : ℕ → Γ → ℂ := fun n b ↦ ∑' x, (ball (b : E) (r b)).indicator (d n) x
  have hmle : ∀ n, m n ∈ univ.pi fun _ : Γ ↦ closedBall (0 : ℂ) (N * M) := fun n b _ ↦
    mem_closedBall_zero_iff.2 (norm_tsum_indicator_le (hN n) (hdM n) (hd0 n) _
      (by linarith [(hr b).2]))
  obtain ⟨c₀, hc₀, k, hk, hlim⟩ :=
    (isCompact_univ_pi fun _ : Γ ↦ isCompact_closedBall (0 : ℂ) (N * M)).tendsto_subseq hmle
  have hc₀le : ∀ b, ‖c₀ b‖ ≤ N * M := fun b ↦ mem_closedBall_zero_iff.1 (hc₀ b (mem_univ _))
  set d₀ : E → ℂ := fun x ↦ if h : x ∈ Γ then c₀ ⟨x, h⟩ else 0 with hd₀
  have hd₀c : ∀ b : Γ, d₀ b = c₀ b := fun b ↦ by simp [hd₀, b.property]
  have hd₀0 : ∀ x ∉ Γ, d₀ x = 0 := fun x hx ↦ dite_eq_right hx
  have hlimb : ∀ b : Γ, Tendsto (fun n ↦ m (k n) b) atTop (𝓝 (c₀ b)) := fun b ↦
    tendsto_pi_nhds.1 hlim b
  refine ⟨k, c₀, hk, ?_, fun f hf ↦ ?_, fun S hS ↦ ?_⟩
  · rw [lpNorm_top]
    refine (iSup_le fun b ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := N * M))
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hc₀le b)
  · have hsub : ∀ (A : Set E) (e : E → ℂ), (∀ x ∉ A, e x = 0) →
        ∑' a : A, e a * f a = ∑' x, e x * f x := fun A e he ↦
      tsum_subtype_eq_of_support_subset (f := fun x ↦ e x * f x) fun x hx ↦
        by_contra fun h ↦ hx (by simp [he x h])
    have h1 : ∀ n, ∑' a : Λ n, c n a * f a = ∑' x, d n x * f x := fun n ↦ by
      simp only [← hdc]
      exact hsub _ _ (hd0 n)
    have h2 : ∑' b : Γ, c₀ b * f b = ∑' x, d₀ x * f x := by
      simp only [← hd₀c]
      exact hsub _ _ hd₀0
    simp only [h1, h2]
    have hk' : WeakConv (fun n ↦ Λ (k n)) Γ := hΛ.subseq hk
    refine tendsto_tsum_mul hk' (fun n ↦ hN (k n)) (fun n ↦ hdM (k n)) (fun n ↦ hd0 (k n))
      (K := N * M) (fun x ↦ ?_) hd₀0 hr h3 (fun b hb ↦ ?_) hf
    · by_cases hx : x ∈ Γ
      · rw [hd₀c ⟨x, hx⟩]
        exact hc₀le _
      · rw [hd₀0 x hx, norm_zero]
        positivity
    · rw [hd₀c ⟨b, hb⟩]
      exact hlimb ⟨b, hb⟩
  · rw [lpNorm_one]
    refine CompleteLattice.summable.tsum_le_of_sum_le fun F ↦ ?_
    have hdisj : ((F.map (Function.Embedding.subtype _) : Finset E) : Set E).PairwiseDisjoint
        fun b ↦ ball b (r b) := by
      intro a ha b hb hab
      simp only [Finset.coe_map, Function.Embedding.subtype_apply] at ha hb
      obtain ⟨⟨a, haΓ⟩, -, rfl⟩ := ha
      obtain ⟨⟨b, hbΓ⟩, -, rfl⟩ := hb
      refine disjoint_left.2 fun z hza hzb ↦ hab ?_
      simp only [Function.Embedding.subtype_apply] at hza hzb ⊢
      have h4 := dist_triangle_left a b z
      rw [mem_ball] at hza hzb
      rcases le_total (r a) (r b) with h | h
      · exact (h3 b ⟨haΓ, mem_ball.2 (by linarith [(hr b).1])⟩ :)
      · exact (h3 a ⟨hbΓ, mem_ball.2 (by rw [dist_comm]; linarith [(hr a).1])⟩ :).symm
    have hbound : ∀ n, ∑ b ∈ F, ‖m n b‖ₑ ≤ S := by
      intro n
      have h4 := sum_enorm_tsum_indicator_le (d n) _ hdisj
      rw [Finset.sum_map] at h4
      refine h4.trans (le_trans (le_of_eq ?_) ((lpNorm_one (c n)).symm.le.trans (hS n)))
      simp only [← hdc]
      exact (tsum_subtype_eq_of_support_subset (f := fun x ↦ ‖d n x‖ₑ) fun x hx ↦
        by_contra fun h ↦ hx (by simp [hd0 n x h])).symm
    exact le_of_tendsto' (tendsto_finsetSum F fun b _ ↦ (hlimb b).eNorm) fun n ↦ hbound (k n)

end GaborDeformation
