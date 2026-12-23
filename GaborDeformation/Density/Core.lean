/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Geometry

/-!
# The core estimate of the density theorem

Let `Λ` be relatively separated, `g ∈ L²`, `φ` a Schwartz window of norm `1`, and `(e_λ)` a family
of `L²` with bounded norms and `∑ |⟨π(z) φ, e_λ⟩|² ≤ K²`. Then the integral over a large ball of
`z ↦ ∑_λ ⟨π(z) φ, π(λ) g⟩ ⟨e_λ, π(z) φ⟩` is the sum of `⟨e_λ, π(λ) g⟩` over the points of `Λ` in
the ball, up to `o` of the volume of the ball, uniformly in the centre
(`exists_eventually_enorm_integral_sub_sum_le`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

public section

namespace GaborDeformation

variable {d : ℕ}

/-- The Cauchy–Schwarz inequality for functions with values in `[0, ∞]`. -/
private lemma lintegral_mul_le_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hh : AEMeasurable h μ) {X Y : ℝ≥0∞}
    (hX : ∫⁻ x, f x ^ 2 ∂μ ≤ X ^ 2) (hY : ∫⁻ x, h x ^ 2 ∂μ ≤ Y ^ 2) :
    ∫⁻ x, f x * h x ∂μ ≤ X * Y := by
  have key : ∀ (k : α → ℝ≥0∞) (Z : ℝ≥0∞), ∫⁻ x, k x ^ 2 ∂μ ≤ Z ^ 2 →
      (∫⁻ x, k x ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) ≤ Z := by
    intro k Z hZ
    simp only [ENNReal.rpow_two]
    refine (ENNReal.rpow_le_rpow hZ (by norm_num)).trans_eq ?_
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hh).trans
    (mul_le_mul' (key f X hX) (key h Y hY))

/-- The Cauchy–Schwarz inequality for series with terms in `[0, ∞]`. -/
private lemma tsum_mul_le_of_sq_le {ι : Type*} [Countable ι] (f h : ι → ℝ≥0∞) {X Y : ℝ≥0∞}
    (hX : ∑' i, f i ^ 2 ≤ X ^ 2) (hY : ∑' i, h i ^ 2 ≤ Y ^ 2) :
    ∑' i, f i * h i ≤ X * Y := by
  let : MeasurableSpace ι := ⊤
  rw [← lintegral_count] at hX hY ⊢
  exact lintegral_mul_le_of_sq_le (measurable_from_top).aemeasurable
    (measurable_from_top).aemeasurable hX hY

private lemma lintegral_enorm_sq_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℂ)
    (hf : AEStronglyMeasurable f μ) : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ = eLpNorm f 2 μ ^ 2 := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) two_ne_zero hf
  simp only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_two] at h
  exact h.symm

/-- The integral of `φ conj φ` for a normalized window. -/
private lemma integral_mul_conj_self_eq_one {f : Rd d → ℂ} (hf : MemLp f 2)
    (h1 : eLpNorm f 2 = 1) : ∫ t, f t * conj (f t) = 1 := by
  have h : inner ℂ (hf.toLp f) (hf.toLp f) = ∫ t, f t * conj (f t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply]
  have hn : ‖hf.toLp f‖ = 1 := by
    rw [Lp.norm_toLp, h1, ENNReal.toReal_one]
  rw [← h, inner_self_eq_norm_sq_to_K, hn]
  simp

/-- The number of points of a relatively separated set in a ball of radius `R ≥ 1`. -/
private lemma card_le_of_subset_ball {Λ : Set (Phase d)} {N : ℕ} (hN : rel Λ ≤ N) {w : Phase d}
    {R : ℝ} (hR : 1 ≤ R) (T : Finset Λ) (hT : ∀ a ∈ T, (a : Phase d) ∈ ball w R) :
    (T.card : ℝ≥0∞) ≤ N * 2 ^ Module.finrank ℝ (Phase d) *
      ENNReal.ofReal (R ^ Module.finrank ℝ (Phase d)) := by
  set n := Module.finrank ℝ (Phase d)
  set V := volume (ball (0 : Phase d) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have h1 := encard_mul_volume_ball_le hN (ball w R)
  have h2 : (T.card : ℕ∞) ≤ (Λ ∩ ball w R).encard := by
    rw [← encard_coe_eq_coe_finsetCard, ← Subtype.val_injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.property, hT a ha⟩
  have h3 : volume (thickening 1 (ball w R)) ≤ ENNReal.ofReal ((2 * R) ^ n) * V := by
    rw [hV, ← Measure.addHaar_ball_of_pos volume w (show 0 < 2 * R by positivity)]
    refine measure_mono fun y hy ↦ ?_
    obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.1 hy
    exact mem_ball.2 (by linarith [dist_triangle y x w, mem_ball.1 hx])
  have h4 : (T.card : ℝ≥0∞) * V ≤ N * (ENNReal.ofReal ((2 * R) ^ n) * V) := by
    refine (mul_le_mul' ?_ le_rfl).trans (h1.trans (mul_le_mul' le_rfl h3))
    exact_mod_cast ENat.toENNReal_le.2 h2
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, ← mul_assoc, ← mul_assoc] at h4
  exact (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h4

/-- The number of points of a relatively separated set in an annulus. -/
private lemma card_le_of_subset_annulus {Λ : Set (Phase d)} {N : ℕ} (hN : rel Λ ≤ N)
    {w : Phase d} {R r : ℝ} (hr : 0 ≤ r) (hR : r + 1 < R) (T : Finset Λ)
    (hT : ∀ a ∈ T, (a : Phase d) ∈ ball w (R + r) \ ball w (R - r)) :
    (T.card : ℝ≥0∞) ≤ N * ENNReal.ofReal ((R + (r + 1)) ^ Module.finrank ℝ (Phase d) -
      (R - (r + 1)) ^ Module.finrank ℝ (Phase d)) := by
  set n := Module.finrank ℝ (Phase d)
  set V := volume (ball (0 : Phase d) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set S := ball w (R + r) \ ball w (R - r)
  have h1 := encard_mul_volume_ball_le hN S
  have h2 : (T.card : ℕ∞) ≤ (Λ ∩ S).encard := by
    rw [← encard_coe_eq_coe_finsetCard, ← Subtype.val_injective.encard_image]
    refine encard_le_encard ?_
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a.property, hT a ha⟩
  have h3 : volume (thickening 1 S) ≤
      ENNReal.ofReal ((R + (r + 1)) ^ n - (R - (r + 1)) ^ n) * V := by
    have hsub : thickening 1 S ⊆ ball w (R + (r + 1)) \ ball w (R - (r + 1)) := by
      intro y hy
      obtain ⟨x, ⟨hx, hx'⟩, hyx⟩ := mem_thickening_iff.1 hy
      rw [mem_ball] at hx
      rw [mem_ball, not_lt] at hx'
      refine ⟨mem_ball.2 (by linarith [dist_triangle y x w]), fun h ↦ ?_⟩
      rw [mem_ball] at h
      linarith [dist_triangle_left x w y]
    refine (measure_mono hsub).trans_eq ?_
    rw [measure_sdiff (ball_subset_ball (by linarith)) measurableSet_ball.nullMeasurableSet
        measure_ball_lt_top.ne,
      Measure.addHaar_ball_of_pos volume w (show 0 < R + (r + 1) by linarith),
      Measure.addHaar_ball_of_pos volume w (show 0 < R - (r + 1) by linarith),
      ENNReal.ofReal_sub _ (pow_nonneg (by linarith) _),
      ENNReal.sub_mul fun _ _ ↦ hVt]
  have h4 : (T.card : ℝ≥0∞) * V ≤
      N * ENNReal.ofReal ((R + (r + 1)) ^ n - (R - (r + 1)) ^ n) * V := by
    rw [mul_assoc]
    refine (mul_le_mul' ?_ le_rfl).trans (h1.trans (mul_le_mul' le_rfl h3))
    exact_mod_cast ENat.toENNReal_le.2 h2
  exact (ENNReal.mul_le_mul_iff_left hV0 hVt).1 h4

/-- The annuli of fixed width are small compared with the balls. -/
private lemma tendsto_annulus (n : ℕ) (s : ℝ) :
    Tendsto (fun R : ℝ ↦ ((R + s) ^ n - (R - s) ^ n) / R ^ n) atTop (𝓝 0) := by
  have h : Tendsto (fun R : ℝ ↦ (1 + s / R) ^ n - (1 - s / R) ^ n) atTop
      (𝓝 ((1 + 0) ^ n - (1 - 0) ^ n)) := by
    have h0 : Tendsto (fun R : ℝ ↦ s / R) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact ((tendsto_const_nhds.add h0).pow n).sub ((tendsto_const_nhds.sub h0).pow n)
  simp only [add_zero, sub_zero, one_pow, sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [sub_div, ← div_pow, ← div_pow, add_div, sub_div, div_self hR.ne']

/-- The tails of the transform of `g` with respect to a Schwartz window: in `L²` and summed over
the points of a relatively separated set they are small far from the origin. -/
private lemma exists_forall_tail_le {g : Rd d → ℂ} (hg : MemLp g 2) (φ : 𝓢(Rd d, ℂ)) (N : ℕ)
    {X : ℝ≥0∞} (hX : X ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (∫⁻ u in {u : Phase d | r ≤ ‖u‖}, ‖stft φ g u‖ₑ ^ 2) ≤ X ∧
      ∀ {Λ : Set (Phase d)}, Loc.IsRelSep N ((↑) : Λ → Phase d) → ∀ z : Phase d,
        ∑' a : Λ, {u : Phase d | r ≤ ‖z - u‖}.indicator
          (fun u ↦ ‖stft φ g (z - u)‖ₑ ^ 2) a ≤ X := by
  set G : Phase d → ℝ≥0∞ := fun u ↦ ‖stft φ g u‖ₑ ^ 2 with hG
  have hGm : Measurable G :=
    ((continuous_stft (φ.memLp 2 two_ne_zero) hg).measurable.eNorm).pow_const 2
  have hsup : ∫⁻ x, Loc.sup1 G x ≠ ∞ :=
    (lintegral_iSup_stft_sq_lt_top (isFeichtinger_schwartz φ) hg).ne
  have hGint : ∫⁻ x, G x ≠ ∞ :=
    ne_top_of_le_ne_top hsup (lintegral_mono fun x ↦ Loc.le_sup1 G x)
  set Θ : Phase d → ℝ≥0∞ := fun u ↦ G (-u) with hΘ
  have hΘint : ∫⁻ x, Loc.sup1 Θ x ≠ ∞ := by
    rw [← Loc.amalgamNorm_eq, hΘ, Loc.amalgamNorm_comp_neg, Loc.amalgamNorm_eq]
    exact hsup
  obtain ⟨C, hC⟩ := Loc.exists_tsum_indicator_le (E := Phase d)
  have h1 := Loc.tendsto_setLIntegral_norm_gt hGm hGint
  have h2 := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * N)
    (Loc.tendsto_setLIntegral_norm_gt (Loc.measurable_sup1 Θ) hΘint)
    (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)))
  rw [mul_zero] at h2
  have hX' : 0 < X := pos_iff_ne_zero.2 hX
  have h3 := (h1.eventually (eventually_le_nhds hX')).and (h2.eventually (eventually_le_nhds hX'))
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ := (h3.and (eventually_ge_atTop (0 : ℝ))).exists
  refine ⟨ρ + 2, by linarith, ?_, fun {Λ} hΛ z ↦ ?_⟩
  · refine (lintegral_mono_set fun u hu ↦ ?_).trans hρ1
    simp only [mem_ofPred_eq] at hu ⊢
    linarith
  set S : Set (Phase d) := {u | ρ + 2 ≤ ‖u‖}
  have h4 : ∀ a : Λ, {u : Phase d | ρ + 2 ≤ ‖z - u‖}.indicator
      (fun u ↦ ‖stft φ g (z - u)‖ₑ ^ 2) a = S.indicator Θ ((a : Phase d) - z) := by
    intro a
    have he : (a : Phase d) ∈ {u : Phase d | ρ + 2 ≤ ‖z - u‖} ↔ (a : Phase d) - z ∈ S := by
      simp only [S, mem_ofPred_eq, norm_sub_rev]
    classical
    simp only [indicator_apply, he, hΘ, hG, neg_sub]
  rw [tsum_congr h4]
  refine (hC Θ N _ hΛ S z).trans ((mul_le_mul' le_rfl (lintegral_mono_set fun y hy ↦ ?_)).trans hρ2)
  obtain ⟨x, hx, hyx⟩ := mem_thickening_iff.1 hy
  simp only [S, mem_ofPred_eq] at hx ⊢
  rw [dist_eq_norm, norm_sub_rev] at hyx
  linarith [norm_le_insert' x y]

/-- The estimate of the three kinds of pairs, for abstract sets: `B` is the ball, `near` the
relation `|z - λ| < r`, `T` the points in the ball and `A` the points in the annulus. -/
private lemma enorm_integral_sub_sum_le {α ι : Type*} [MeasurableSpace α] [Countable ι]
    {μ : Measure α} {F : ι → α → ℂ} (hF : ∀ i, Integrable (F i) μ) {B : Set α}
    (hB : MeasurableSet B) (hfin : ∑' i, ∫⁻ x in B, ‖F i x‖ₑ ∂μ ≠ ∞)
    (T A : Finset ι) (far : ι → α → ℝ≥0∞) (hfar : ∀ i, AEMeasurable (far i) μ)
    (hout : ∀ i ∉ T, ∀ x ∈ B, i ∉ A → ‖F i x‖ₑ ≤ far i x)
    (hin : ∀ i ∈ T, ∀ x ∉ B, i ∉ A → ‖F i x‖ₑ ≤ far i x) :
    ‖(∫ x in B, ∑' i, F i x ∂μ) - ∑ i ∈ T, ∫ x, F i x ∂μ‖ₑ ≤
      (∫⁻ x in B, ∑' i, far i x ∂μ) + ∑ i ∈ T, ∫⁻ x, far i x ∂μ +
        ∑ i ∈ A, ∫⁻ x, ‖F i x‖ₑ ∂μ := by
  classical
  have hsum : Summable fun i ↦ ∫ x in B, F i x ∂μ :=
    .of_eNorm (ne_top_of_le_ne_top hfin
      (tsum_le_tsum fun i ↦ eNorm_integral_le_lintegral_eNorm _))
  rw [integral_tsum (fun i ↦ (hF i).aestronglyMeasurable.restrict) hfin]
  set P : ι → ℂ := fun i ↦ ∫ x in B, F i x ∂μ
  set Q : ι → ℂ := fun i ↦ if i ∈ T then ∫ x, F i x ∂μ else 0
  have hQ : HasSum Q (∑ i ∈ T, ∫ x, F i x ∂μ) := by
    rw [Finset.sum_congr rfl fun i hi ↦ (ite_eq_left hi : Q i = _).symm]
    exact hasSum_sum_of_ne_finset_zero fun i hi ↦ ite_eq_right hi
  rw [← (hsum.hasSum.sub hQ).tsum_eq]
  set a : ι → ℝ≥0∞ := fun i ↦ ∫⁻ x in B, far i x ∂μ
  set b : ι → ℝ≥0∞ := fun i ↦ if i ∈ T then ∫⁻ x, far i x ∂μ else 0
  set c : ι → ℝ≥0∞ := fun i ↦ if i ∈ A then ∫⁻ x, ‖F i x‖ₑ ∂μ else 0
  have hle : ∀ i, ‖P i - Q i‖ₑ ≤ a i + b i + c i := by
    intro i
    by_cases hiT : i ∈ T
    · have h : P i - Q i = -∫ x in Bᶜ, F i x ∂μ := by
        simp only [P, Q, ite_eq_left hiT, ← integral_add_compl hB (hF i)]
        ring
      rw [h, eNorm_neg]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      by_cases hiA : i ∈ A
      · exact (setLIntegral_le_lintegral _ _).trans (le_add_self.trans_eq' (ite_eq_left hiA))
      · refine le_trans ?_ (le_add_right (le_add_left (le_of_eq (ite_eq_left hiT).symm)))
        exact (setLIntegral_mono' hB.compl fun x hx ↦ hin i hiT x hx hiA).trans
          (setLIntegral_le_lintegral _ _)
    · have h : P i - Q i = P i := by simp only [Q, ite_eq_right hiT, sub_zero]
      rw [h]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      by_cases hiA : i ∈ A
      · exact (setLIntegral_le_lintegral _ _).trans (le_add_self.trans_eq' (ite_eq_left hiA))
      · exact le_add_right (le_add_right
          (setLIntegral_mono' hB fun x hx ↦ hout i hiT x hx hiA))
  refine (eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum hle)).trans_eq ?_
  rw [tsum_add, tsum_add]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact (lintegral_tsum fun i ↦ (hfar i).restrict).symm
  · rw [tsum_eq_sum fun i hi ↦ (ite_eq_right hi : b i = 0)]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi
  · rw [tsum_eq_sum fun i hi ↦ (ite_eq_right hi : c i = 0)]
    exact Finset.sum_congr rfl fun i hi ↦ ite_eq_left hi

/-- The sum of the squares of the transform over the points of a relatively separated set is
uniformly bounded. -/
private lemma exists_forall_tsum_sq_le {g : Rd d → ℂ} (hg : MemLp g 2) {φ : 𝓢(Rd d, ℂ)}
    (hφ : eLpNorm φ 2 = 1) (N : ℕ) : ∃ M : ℝ≥0, ∀ {Λ : Set (Phase d)},
      Loc.IsRelSep N ((↑) : Λ → Phase d) → ∀ z : Phase d,
        ∑' a : Λ, ‖stft φ g (z - a)‖ₑ ^ 2 ≤ (M : ℝ≥0∞) ^ 2 := by
  obtain ⟨r₀, -, -, h⟩ := exists_forall_tail_le hg φ N (X := 1) one_ne_zero
  obtain ⟨N', hN'⟩ := Loc.IsRelSep.exists_encard_le (E := Phase d) N r₀
  set Mg := eLpNorm g 2
  have hGle : ∀ u, ‖stft φ g u‖ₑ ≤ Mg := fun u ↦ by
    refine (enorm_stft_le (φ.memLp 2 two_ne_zero) hg u).trans_eq ?_
    rw [hφ, one_mul]
  have hfin : (N' : ℝ≥0∞) * Mg ^ 2 + 1 ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.pow_ne_top hg.eLpNorm_ne_top),
      ENNReal.one_ne_top⟩
  refine ⟨((N' : ℝ≥0∞) * Mg ^ 2 + 1).toNNReal, fun {Λ} hN z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfin]
  refine le_trans ?_ (le_self_pow₀ le_add_self two_ne_zero)
  have hsplit : ∀ a : Λ, ‖stft φ g (z - a)‖ₑ ^ 2 ≤
      (((↑) : Λ → Phase d) ⁻¹' ball z r₀).indicator (fun _ ↦ Mg ^ 2) a +
        {u : Phase d | r₀ ≤ ‖z - u‖}.indicator (fun u ↦ ‖stft φ g (z - u)‖ₑ ^ 2) a := by
    intro a
    by_cases ha : r₀ ≤ ‖z - a‖
    · exact le_add_left (by
        rw [indicator_of_mem (s := {u : Phase d | r₀ ≤ ‖z - u‖}) ha])
    · refine le_add_right ?_
      have ha' : a ∈ ((↑) : Λ → Phase d) ⁻¹' ball z r₀ := by
        rw [mem_preimage, mem_ball', dist_eq_norm]
        exact not_le.1 ha
      rw [indicator_of_mem ha']
      exact pow_le_pow_left (hGle _) 2
  refine (tsum_le_tsum hsplit).trans ?_
  rw [tsum_add]
  refine add_le_add ?_ (h hN z)
  rw [← tsum_subtype, ENNReal.tsum_set_const]
  exact mul_le_mul' (by exact_mod_cast ENat.toENNReal_le.2 (hN' hN z)) le_rfl

/-- The contribution of the annulus is negligible. -/
private lemma eventually_annulus_le (N : ℕ) (r : ℝ) {M η : ℝ≥0∞} (hM : M ≠ ∞) (hη : η ≠ 0) :
    ∀ᶠ R : ℝ in atTop, (N : ℝ≥0∞) *
      ENNReal.ofReal ((R + (r + 1)) ^ Module.finrank ℝ (Phase d) -
        (R - (r + 1)) ^ Module.finrank ℝ (Phase d)) * M ≤
        η * (ENNReal.ofReal (R ^ Module.finrank ℝ (Phase d)) * volume (ball (0 : Phase d) 1)) := by
  set n := Module.finrank ℝ (Phase d)
  set V := volume (ball (0 : Phase d) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have h0 := ENNReal.tendsto_ofReal (tendsto_annulus n (r + 1))
  rw [ENNReal.ofReal_zero] at h0
  have h1 := ENNReal.Tendsto.const_mul (a := (N : ℝ≥0∞) * M) h0
    (Or.inr (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hM))
  rw [mul_zero] at h1
  have hpos : 0 < η * V := pos_iff_ne_zero.2 (mul_ne_zero hη hV0)
  filter_upwards [h1.eventually (eventually_le_nhds hpos), eventually_gt_atTop (0 : ℝ)]
    with R hR hR0
  have hRn : 0 < R ^ n := pow_pos hR0 n
  have h2 := mul_le_mul' hR (le_refl (ENNReal.ofReal (R ^ n)))
  rw [ENNReal.ofReal_div_of_pos hRn, mul_assoc, ENNReal.div_mul_cancel
    (ENNReal.ofReal_pos.2 hRn).ne' ENNReal.ofReal_ne_top] at h2
  rw [mul_right_comm]
  exact h2.trans_eq (by ring)

/-- A point near `z` such that exactly one of the point and `z` is in the ball lies in an
annulus. -/
private lemma mem_annulus {a z w : Phase d} {R r : ℝ} (h1 : ¬ r ≤ ‖z - a‖)
    (h2 : z ∈ ball w R ↔ a ∉ ball w R) : a ∈ ball w (R + r) \ ball w (R - r) := by
  rw [not_le, ← dist_eq_norm, dist_comm] at h1
  have t1 := dist_triangle a z w
  have t2 := dist_triangle_left z w a
  simp only [mem_ball] at h2
  simp only [Set.mem_sdiff, mem_ball, not_lt]
  by_cases hz : dist z w < R
  · have := not_lt.1 (h2.1 hz)
    exact ⟨by linarith, by linarith⟩
  · have : dist a w < R := not_not.1 fun h ↦ hz (h2.2 h)
    exact ⟨by linarith, by linarith [not_lt.1 hz]⟩

/-- The estimate of the core lemma for a fixed ball: the three kinds of pairs. -/
private lemma enorm_integral_sub_sum_stft_le {g : Rd d → ℂ} (hg : MemLp g 2)
    {Λ : Set (Phase d)} [Countable Λ] {φ : 𝓢(Rd d, ℂ)} (hφ : eLpNorm φ 2 = 1)
    (e : Λ → Rd d → ℂ) (he : ∀ a, MemLp (e a) 2) (K : ℝ≥0) (heK : ∀ a, eLpNorm (e a) 2 ≤ K)
    (hbes : ∀ z, ∑' a, ‖stft φ (e a) z‖ₑ ^ 2 ≤ (K : ℝ≥0∞) ^ 2) {r : ℝ} {X M : ℝ≥0}
    (htail2 : (∫⁻ u in {u : Phase d | r ≤ ‖u‖}, ‖stft φ g u‖ₑ ^ 2) ≤ (X : ℝ≥0∞) ^ 2)
    (htail1 : ∀ z : Phase d, ∑' a : Λ, {u : Phase d | r ≤ ‖z - u‖}.indicator
      (fun u ↦ ‖stft φ g (z - u)‖ₑ ^ 2) a ≤ (X : ℝ≥0∞) ^ 2)
    (hM : ∀ z : Phase d, ∑' a : Λ, ‖stft φ g (z - a)‖ₑ ^ 2 ≤ (M : ℝ≥0∞) ^ 2)
    {w : Phase d} {R : ℝ} (T A : Finset Λ) (hT : ∀ a : Λ, a ∈ T ↔ (a : Phase d) ∈ ball w R)
    (hA : ∀ a : Λ, (a : Phase d) ∈ ball w (R + r) \ ball w (R - r) → a ∈ A) :
    ‖(∫ z in ball w R, ∑' a : Λ, stft φ (e a) z * conj (stft φ (tfShift (a : Phase d) g) z)) -
        ∑ a ∈ T, ∫ t, e a t * conj (tfShift (a : Phase d) g t)‖ₑ ≤
      X * K * volume (ball w R) + T.card * (X * K) + A.card * (eLpNorm g 2 * K) := by
  set B := ball w R
  set F : Λ → Phase d → ℂ := fun a z ↦
    stft φ (e a) z * conj (stft φ (tfShift (a : Phase d) g) z)
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  have hga : ∀ a : Λ, MemLp (tfShift (a : Phase d) g) 2 := fun a ↦ memLp_tfShift hg _
  have hFint : ∀ a, Integrable (F a) := fun a ↦
    (memLp_stft hφ2 (he a)).integrable_mul (memLp_stft hφ2 (hga a)).star
  have hMoyal : ∀ a : Λ, ∫ z, F a z = ∫ t, e a t * conj (tfShift (a : Phase d) g t) := by
    intro a
    rw [integral_stft_mul_conj_stft hφ2 (he a) hφ2 (hga a),
      integral_mul_conj_self_eq_one hφ2 hφ, mul_one]
  set G : Phase d → ℝ≥0∞ := fun u ↦ ‖stft φ g u‖ₑ with hG
  have hGc : Continuous (stft φ g) := continuous_stft hφ2 hg
  have hGm : Measurable G := hGc.measurable.eNorm
  set b : Λ → Phase d → ℝ≥0∞ := fun a z ↦ ‖stft φ (e a) z‖ₑ
  have hbm : ∀ a, Measurable (b a) := fun a ↦ (continuous_stft hφ2 (he a)).measurable.eNorm
  have hFe : ∀ a z, ‖F a z‖ₑ = G (z - a) * b a z := by
    intro a z
    have h : ‖stft φ (tfShift (a : Phase d) g) z‖ₑ = G (z - a) := by
      rw [hG, ← ofReal_norm, norm_stft_tfShift, ofReal_norm]
    rw [eNorm_mul, RCLike.eNorm_conj, h, mul_comm]
  have hGL2 : ∫⁻ u, G u ^ 2 = eLpNorm g 2 ^ 2 := by
    rw [lintegral_enorm_sq_eq _ hGc.aestronglyMeasurable, eLpNorm_stft hφ2 hg, hφ, one_mul]
  have hbL2 : ∀ a, ∫⁻ z, b a z ^ 2 ≤ (K : ℝ≥0∞) ^ 2 := by
    intro a
    rw [lintegral_enorm_sq_eq _ (continuous_stft hφ2 (he a)).aestronglyMeasurable,
      eLpNorm_stft hφ2 (he a), hφ, one_mul]
    exact pow_le_pow_left (heK a) 2
  set gf : Λ → Phase d → ℝ≥0∞ := fun a z ↦
    {z : Phase d | r ≤ ‖z - a‖}.indicator (fun z ↦ G (z - a)) z
  have hgfm : ∀ a, Measurable (gf a) := fun a ↦
    (hGm.comp (measurable_sub_const _)).indicator
      (measurableSet_le measurable_const (measurable_sub_const (a : Phase d)).norm)
  have hfarF : ∀ (a : Λ) (z : Phase d), r ≤ ‖z - a‖ → ‖F a z‖ₑ ≤ gf a z * b a z := by
    intro a z h
    rw [hFe]
    exact le_of_eq (congrArg (· * b a z)
      (indicator_of_mem (s := {z : Phase d | r ≤ ‖z - a‖}) h fun z ↦ G (z - a)).symm)
  have hsumF : ∑' a, ∫⁻ z in B, ‖F a z‖ₑ ≠ ∞ := by
    rw [← lintegral_tsum (f := fun a z ↦ ‖F a z‖ₑ)
      fun a ↦ (hFint a).aestronglyMeasurable.eNorm.restrict]
    refine ne_top_of_le_ne_top (b := (M : ℝ≥0∞) * K * volume B)
      (ENNReal.mul_ne_top (by finiteness) measure_ball_lt_top.ne) ?_
    rw [← setLIntegral_const]
    refine lintegral_mono fun z ↦ ?_
    simp only [hFe]
    exact tsum_mul_le_of_sq_le _ _ (hM z) (hbes z)
  have key := enorm_integral_sub_sum_le hFint (B := B) measurableSet_ball hsumF T A
    (fun a z ↦ gf a z * b a z) (fun a ↦ ((hgfm a).mul (hbm a)).aemeasurable)
    (fun a haT z hz haA ↦ hfarF a z (not_not.1 fun h ↦
      haA (hA a (mem_annulus h ⟨fun _ h' ↦ haT ((hT a).2 h'), fun _ ↦ hz⟩))))
    (fun a haT z hz haA ↦ hfarF a z (not_not.1 fun h ↦
      haA (hA a (mem_annulus h ⟨fun h' ↦ absurd h' hz, fun h' ↦ absurd ((hT a).1 haT) h'⟩))))
  rw [Finset.sum_congr rfl fun a _ ↦ hMoyal a] at key
  refine key.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · rw [← setLIntegral_const]
    refine lintegral_mono fun z ↦
      tsum_mul_le_of_sq_le (fun a ↦ gf a z) (fun a ↦ b a z) ?_ (hbes z)
    refine le_of_eq_of_le (tsum_congr fun a ↦ ?_) (htail1 z)
    have he : z ∈ {z : Phase d | r ≤ ‖z - a‖} ↔
        (a : Phase d) ∈ {u : Phase d | r ≤ ‖z - u‖} := Iff.rfl
    classical
    simp only [gf, indicator_apply, he, hG]
    split <;> simp
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_
    refine lintegral_mul_le_of_sq_le (hgfm a).aemeasurable (hbm a).aemeasurable ?_ (hbL2 a)
    have h : (fun z ↦ gf a z ^ 2) =
        fun z ↦ {u : Phase d | r ≤ ‖u‖}.indicator (fun u ↦ G u ^ 2) (z - a) := by
      funext z
      have he : z ∈ {z : Phase d | r ≤ ‖z - a‖} ↔ z - a ∈ {u : Phase d | r ≤ ‖u‖} := Iff.rfl
      classical
      simp only [gf, indicator_apply, he]
      split <;> simp
    rw [h, lintegral_sub_right_eq_self, lintegral_indicator
      (measurableSet_le measurable_const measurable_norm)]
    exact htail2
  · rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_
    simp only [hFe]
    refine lintegral_mul_le_of_sq_le (hGm.comp (measurable_sub_const _)).aemeasurable
      (hbm a).aemeasurable ?_ (hbL2 a)
    exact (lintegral_sub_right_eq_self (fun u ↦ G u ^ 2) (a : Phase d)).trans_le hGL2.le

/-- **The core lemma** of the density theorem. -/
theorem exists_eventually_enorm_integral_sub_sum_le {g : Rd d → ℂ} (hg : MemLp g 2)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {φ : 𝓢(Rd d, ℂ)}
    (hφ : eLpNorm φ 2 = 1) (e : Λ → Rd d → ℂ) (he : ∀ a, MemLp (e a) 2) (K : ℝ≥0)
    (heK : ∀ a, eLpNorm (e a) 2 ≤ K) (hbes : ∀ z, ∑' a, ‖stft φ (e a) z‖ₑ ^ 2 ≤ (K : ℝ≥0∞) ^ 2)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ (w : Phase d) (T : Finset Λ),
      (∀ a : Λ, a ∈ T ↔ (a : Phase d) ∈ ball w R) →
        ‖(∫ z in ball w R, ∑' a : Λ, stft φ (e a) z * conj (stft φ (tfShift (a : Phase d) g) z)) -
            ∑ a ∈ T, ∫ t, e a t * conj (tfShift (a : Phase d) g t)‖ₑ ≤
          η * volume (ball (0 : Phase d) R) := by
  obtain ⟨N, hNe⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
  have hrel : rel Λ ≤ N := hNe.ge
  have hN : Loc.IsRelSep N ((↑) : Λ → Phase d) := fun x ↦ by
    rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
    exact (le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) x).trans hrel
  have := hN.countable
  set n := Module.finrank ℝ (Phase d)
  set V := volume (ball (0 : Phase d) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  set c : ℝ≥0∞ := N * 2 ^ n * V⁻¹ with hc
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) (ENNReal.inv_ne_top.2 hV0)
  have hη2 : η / 2 ≠ 0 := (ENNReal.half_pos hη).ne'
  obtain ⟨X, hX0, hXlt⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := (K : ℝ≥0∞) * (1 + c))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hct⟩)) hη2
  obtain ⟨r, hr, htail2, htail1⟩ := exists_forall_tail_le hg φ N
    (X := (X : ℝ≥0∞) ^ 2) (pow_ne_zero 2 (ENNReal.coe_ne_zero.2 hX0.ne'))
  obtain ⟨M, hM⟩ := exists_forall_tsum_sq_le hg hφ N
  filter_upwards [eventually_annulus_le (d := d) N r (M := eLpNorm g 2 * K)
      (ENNReal.mul_ne_top hg.eLpNorm_ne_top ENNReal.coe_ne_top) hη2,
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (r + 1)] with R hR hR1 hRr w T hT
  have hR0 : 0 < R := one_pos.trans_le hR1
  have hBvol : volume (ball w R) = ENNReal.ofReal (R ^ n) * V :=
    Measure.addHaar_ball_of_pos volume w hR0
  have hvol0 : volume (ball (0 : Phase d) R) = ENNReal.ofReal (R ^ n) * V :=
    Measure.addHaar_ball_of_pos volume 0 hR0
  have hAfin : (((↑) : Λ → Phase d) ⁻¹' (ball w (R + r) \ ball w (R - r))).Finite := by
    obtain ⟨N', hN'⟩ := Loc.IsRelSep.exists_encard_le (E := Phase d) N (R + r)
    exact (finite_of_encard_le_coe (hN' hN w)).subset (preimage_mono sdiff_subset)
  refine (enorm_integral_sub_sum_stft_le hg hφ e he K heK hbes htail2 (htail1 hN) (hM hN) T
    hAfin.toFinset hT fun a ha ↦ hAfin.mem_toFinset.2 ha).trans ?_
  have hTc : (T.card : ℝ≥0∞) ≤ c * volume (ball w R) := by
    refine (card_le_of_subset_ball hrel hR1 T fun a ha ↦ (hT a).1 ha).trans_eq ?_
    rw [hBvol, hc]
    calc (N : ℝ≥0∞) * 2 ^ n * ENNReal.ofReal (R ^ n)
        = N * 2 ^ n * ENNReal.ofReal (R ^ n) * (V⁻¹ * V) := by
          rw [ENNReal.inv_mul_cancel hV0 hVt, mul_one]
      _ = N * 2 ^ n * V⁻¹ * (ENNReal.ofReal (R ^ n) * V) := by ring
  have hAc := card_le_of_subset_annulus hrel hr hRr hAfin.toFinset
    fun a ha ↦ hAfin.mem_toFinset.1 ha
  have E12 : (X : ℝ≥0∞) * K * volume (ball w R) + T.card * (X * K) ≤
      η / 2 * volume (ball w R) := by
    refine (add_le_add le_rfl (mul_le_mul' hTc le_rfl)).trans ?_
    calc (X : ℝ≥0∞) * K * volume (ball w R) + c * volume (ball w R) * (X * K)
        = X * (K * (1 + c)) * volume (ball w R) := by ring
      _ ≤ η / 2 * volume (ball w R) := mul_le_mul' hXlt.le le_rfl
  refine (add_le_add E12 ((mul_le_mul' hAc le_rfl).trans
    (hR.trans_eq (by rw [← hBvol])))).trans_eq ?_
  rw [← add_mul, ENNReal.add_halves, hvol0, hBvol]

end GaborDeformation
