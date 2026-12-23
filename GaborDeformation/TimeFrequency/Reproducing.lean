/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Feichtinger
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.Translation
import TauCeti.Analysis.Distribution.SchwartzSpace.WeightedJet
import TauCeti.Analysis.Distribution.TemperedDistribution.Seminorm
import TauCeti.Analysis.Normed.Operator.Extend

/-!
# The short-time Fourier transform of tempered distributions (Section 2.4)

The inversion formula, the independence of the modulation spaces of the window, their inclusions,
and the descriptions of `M¹`, `M²` and `M⁰`.

## Implementation notes

* The continuity and the growth of `z ↦ conjShift z φ` in `𝓢` come from the estimates for
  translations: the modulations are the translations on the Fourier side.
* As in `TauCeti.Analysis.Distribution.TemperedDistribution.Regularization`, a distribution passes
  under an integral of Schwartz functions by factoring it through a weighted jet (Hahn–Banach).
  The derivatives of the integral are computed by differentiating under the integral sign.
-/

open MeasureTheory Metric Set Filter Topology LineDeriv FourierTransform SchwartzMap
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-! ## The shifts of a Schwartz function depend continuously on the point -/

/-- The seminorms of `g z` grow at most polynomially in `z`. -/
private def PolyBdd (g : Phase d → 𝓢(Rd d, ℂ)) : Prop :=
  ∀ k n : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ z, SchwartzMap.seminorm ℂ k n (g z) ≤ C * (1 + ‖z‖) ^ N

private lemma seminorm_compSubConstCLM_le (g : 𝓢(Rd d, ℂ)) (a : Rd d) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (g.compSubConstCLM ℂ a) ≤
      2 ^ k * (SchwartzMap.seminorm ℂ k n g + ‖a‖ ^ k * SchwartzMap.seminorm ℂ 0 n g) := by
  refine seminorm_le_bound ℂ k n _ (by positivity) fun y ↦ ?_
  have hD : iteratedFDeriv ℝ n (g.compSubConstCLM ℂ a) y = iteratedFDeriv ℝ n g (y - a) :=
    iteratedFDeriv_comp_sub n a y
  have hy : ‖y‖ ^ k ≤ 2 ^ k * (‖y - a‖ ^ k + ‖a‖ ^ k) := by
    have h₁ : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := norm_le_norm_sub_add y a
    calc ‖y‖ ^ k ≤ (‖y - a‖ + ‖a‖) ^ k := by gcongr
      _ ≤ 2 ^ (k - 1) * (‖y - a‖ ^ k + ‖a‖ ^ k) := add_pow_le (norm_nonneg _) (norm_nonneg _) k
      _ ≤ 2 ^ k * (‖y - a‖ ^ k + ‖a‖ ^ k) := by
        gcongr
        · norm_num
        · omega
  rw [hD]
  calc ‖y‖ ^ k * ‖iteratedFDeriv ℝ n g (y - a)‖
      ≤ 2 ^ k * (‖y - a‖ ^ k + ‖a‖ ^ k) * ‖iteratedFDeriv ℝ n g (y - a)‖ := by gcongr
    _ = 2 ^ k * (‖y - a‖ ^ k * ‖iteratedFDeriv ℝ n g (y - a)‖ +
          ‖a‖ ^ k * ‖iteratedFDeriv ℝ n g (y - a)‖) := by ring
    _ ≤ _ := by
        gcongr
        · exact le_seminorm ℂ k n g (y - a)
        · exact norm_iteratedFDeriv_le_seminorm ℂ g n (y - a)

private lemma continuous_compSubConstCLM_comp {g : Phase d → 𝓢(Rd d, ℂ)} (hg : Continuous g)
    {a : Phase d → Rd d} (ha : Continuous a) :
    Continuous fun z ↦ (g z).compSubConstCLM ℂ (a z) := by
  refine continuous_iff_continuousAt.2 fun z₀ ↦ ?_
  have h1 : Tendsto (fun z ↦ (g z₀).compSubConstCLM ℂ (a z)) (𝓝 z₀)
      (𝓝 ((g z₀).compSubConstCLM ℂ (a z₀))) :=
    ((continuous_compSubConstCLM (g z₀)).comp ha).tendsto z₀
  have h2 : Tendsto (fun z ↦ (g z - g z₀).compSubConstCLM ℂ (a z)) (𝓝 z₀) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℂ (Rd d) ℂ).tendsto_nhds _ 0]
    rintro ⟨k, n⟩ ε hε
    have hp (k n : ℕ) : Tendsto (fun z ↦ SchwartzMap.seminorm ℂ k n (g z - g z₀)) (𝓝 z₀)
        (𝓝 0) := by
      have hc : Continuous fun z ↦ SchwartzMap.seminorm ℂ k n (g z - g z₀) :=
        ((schwartz_withSeminorms ℂ (Rd d) ℂ).continuous_seminorm (k, n)).comp
          (hg.sub continuous_const)
      simpa using hc.tendsto z₀
    have hb := ((hp k n).add (((ha.tendsto z₀).norm.pow k).mul (hp 0 n))).const_mul (2 ^ k : ℝ)
    rw [mul_zero, add_zero, mul_zero] at hb
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with z hz
    rw [schwartzSeminormFamily_apply, sub_zero]
    exact (seminorm_compSubConstCLM_le _ _ _ _).trans_lt hz
  have h3 := h2.add h1
  rw [zero_add] at h3
  exact h3.congr fun z ↦ by rw [map_sub, sub_add_cancel]

private lemma PolyBdd.clm {g : Phase d → 𝓢(Rd d, ℂ)} (hg : PolyBdd g)
    (T : 𝓢(Rd d, ℂ) →L[ℂ] 𝓢(Rd d, ℂ)) : PolyBdd fun z ↦ T (g z) := by
  intro k n
  have hq : Continuous ((SchwartzMap.seminorm ℂ k n).comp
      (T : 𝓢(Rd d, ℂ) →ₗ[ℂ] 𝓢(Rd d, ℂ))) :=
    ((schwartz_withSeminorms ℂ (Rd d) ℂ).continuous_seminorm (k, n)).comp T.continuous
  obtain ⟨S, c, -, hc⟩ :=
    Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ (Rd d) ℂ) _ hq
  choose C N hC0 hC using fun i : ℕ × ℕ ↦ hg i.1 i.2
  refine ⟨c * ∑ i ∈ S, C i, S.sup N, mul_nonneg c.property (Finset.sum_nonneg fun i _ ↦ hC0 i),
    fun z ↦ ?_⟩
  have h := hc (g z)
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, smul_apply,
    NNReal.smul_def, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply] at h
  refine h.trans ?_
  rw [mul_assoc, Finset.sum_mul]
  gcongr with i hi
  refine (hC i z).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (Finset.le_sup (f := N) hi)) (hC0 i)

private lemma PolyBdd.compSubConst {g : Phase d → 𝓢(Rd d, ℂ)} (hg : PolyBdd g)
    {a : Phase d → Rd d} (ha : ∀ z, ‖a z‖ ≤ ‖z‖) :
    PolyBdd fun z ↦ (g z).compSubConstCLM ℂ (a z) := by
  intro k n
  obtain ⟨C, N, hC0, hC⟩ := hg k n
  obtain ⟨C', N', hC0', hC'⟩ := hg 0 n
  refine ⟨2 ^ k * (C + C'), max N (k + N'), by positivity, fun z ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ := by simp
  refine (seminorm_compSubConstCLM_le _ _ _ _).trans ?_
  rw [mul_assoc, add_mul C]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact (hC z).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left _ _)) hC0)
  · calc ‖a z‖ ^ k * SchwartzMap.seminorm ℂ 0 n (g z)
        ≤ (1 + ‖z‖) ^ k * (C' * (1 + ‖z‖) ^ N') := by
          gcongr
          · exact (ha z).trans (by simp)
          · exact hC' z
      _ = C' * (1 + ‖z‖) ^ (k + N') := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right _ _)) hC0'

/-- The modulation by `-ξ` is the translation by `-ξ` on the Fourier side. -/
private lemma smulLeftCLM_exp_eq (ξ : Rd d) (g : 𝓢(Rd d, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ
        (fun t : Rd d ↦ Complex.exp (-(2 * Real.pi * Complex.I * (⟪ξ, t⟫ : ℝ)))) g =
      𝓕⁻ ((𝓕 g).compSubConstCLM ℂ (-ξ)) := by
  have htg : (fun t : Rd d ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪ξ, t⟫ : ℝ)))).HasTemperateGrowth := by
    have h : (fun t : Rd d ↦ Complex.exp (-(2 * Real.pi * Complex.I * (⟪ξ, t⟫ : ℝ)))) =
        (fun x : ℝ ↦ Complex.exp (x * Complex.I)) ∘
          fun t ↦ -(2 * Real.pi) * innerSL ℝ ξ t := by
      funext t
      rw [Function.comp_apply, innerSL_apply_apply]
      congr 1
      push_cast
      ring
    rw [h]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  ext t
  have hg : g t = ∫ v : Rd d, Real.fourierChar ⟪v, t⟫ • (𝓕 g) v := by
    have h : (𝓕⁻ (𝓕 g : 𝓢(Rd d, ℂ)) : 𝓢(Rd d, ℂ)) = g := FourierTransform.fourierInv_fourier_eq g
    calc g t = (𝓕⁻ (𝓕 g)) t := by rw [h]
      _ = _ := by rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, SchwartzMap.fourierInv_coe, Real.fourierInv_eq, hg,
    smul_eq_mul, ← integral_const_mul]
  trans ∫ v : Rd d, Real.fourierChar ⟪v - ξ, t⟫ • (𝓕 g) v
  · refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp only [Circle.smul_def, Real.fourierChar_apply, inner_sub_left, smul_eq_mul]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · rw [← integral_add_right_eq_self _ ξ]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    simp [add_sub_cancel_right]

private lemma conjShift_eq (z : Phase d) (φ : 𝓢(Rd d, ℂ)) :
    conjShift z φ = 𝓕⁻ ((𝓕 ((SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      φ).compSubConstCLM ℂ z.pos)).compSubConstCLM ℂ (-z.freq)) := by
  rw [conjShift, smulLeftCLM_exp_eq]
  rfl

private lemma norm_pos_le (z : Phase d) : ‖z.pos‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [Phase.norm_sq z]; exact le_add_of_nonneg_right (sq_nonneg _))
    (norm_nonneg _)

private lemma norm_freq_le (z : Phase d) : ‖z.freq‖ ≤ ‖z‖ :=
  le_of_sq_le_sq (by rw [Phase.norm_sq z]; exact le_add_of_nonneg_left (sq_nonneg _))
    (norm_nonneg _)

private lemma continuous_pos : Continuous fun z : Phase d ↦ z.pos :=
  (Phase.toProd d).continuous.fst

private lemma continuous_freq : Continuous fun z : Phase d ↦ z.freq :=
  (Phase.toProd d).continuous.snd

private lemma continuous_conjShift (φ : 𝓢(Rd d, ℂ)) : Continuous fun z ↦ conjShift z φ := by
  simp only [conjShift_eq]
  refine (FourierTransform.fourierInvCLM ℂ 𝓢(Rd d, ℂ)).continuous.comp
    (continuous_compSubConstCLM_comp ?_ continuous_freq.neg)
  exact (FourierTransform.fourierCLM ℂ 𝓢(Rd d, ℂ)).continuous.comp
    (continuous_compSubConstCLM_comp continuous_const continuous_pos)

private lemma polyBdd_conjShift (φ : 𝓢(Rd d, ℂ)) : PolyBdd fun z ↦ conjShift z φ := by
  simp only [conjShift_eq]
  have h0 : PolyBdd fun _ : Phase d ↦
      SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ :=
    fun k n ↦ ⟨_, 0, apply_nonneg (SchwartzMap.seminorm ℂ k n) _, fun _ ↦ by
      rw [pow_zero, mul_one]⟩
  exact (((h0.compSubConst norm_pos_le).clm (FourierTransform.fourierCLM ℂ _)).compSubConst
    (a := fun z ↦ -z.freq) fun z ↦ by rw [norm_neg]; exact norm_freq_le z).clm
      (FourierTransform.fourierInvCLM ℂ _)

/-! ## The transform of a tempered distribution -/

theorem continuous_distStft (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) : Continuous (distStft φ f) := by
  exact (f : 𝓢(Rd d, ℂ) →L[ℂ] ℂ).continuous.comp (continuous_conjShift φ)

/-- The transform of a tempered distribution has polynomial growth. -/
theorem exists_norm_distStft_le (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) :
    ∃ (C : ℝ) (N : ℕ), ∀ z, ‖distStft φ f z‖ ≤ C * (1 + ‖z‖) ^ N := by
  obtain ⟨S, c, hc, hf⟩ := f.exists_norm_le_sum_seminorm
  choose C N hC0 hC using fun i : ℕ × ℕ ↦ polyBdd_conjShift φ i.1 i.2
  refine ⟨c * ∑ i ∈ S, C i, S.sup N, fun z ↦ (hf _).trans ?_⟩
  rw [mul_assoc, Finset.sum_mul]
  gcongr with i hi
  refine (hC i z).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) (Finset.le_sup (f := N) hi)) (hC0 i)

theorem distStft_add (φ : 𝓢(Rd d, ℂ)) (f h : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    distStft φ (f + h) z = distStft φ f z + distStft φ h z := by
  rfl

theorem distStft_smul (φ : 𝓢(Rd d, ℂ)) (c : ℂ) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    distStft φ (c • f) z = c * distStft φ f z := by
  rfl

/-- A Schwartz function times a continuous function of polynomial growth is integrable. -/
private lemma integrable_smul_of_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Ψ : 𝓢(Phase d, ℂ)) {g : Phase d → V} (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C) {N : ℕ}
    (h : ∀ z, ‖g z‖ ≤ C * (1 + ‖z‖) ^ N) : Integrable fun z ↦ Ψ z • g z := by
  refine Integrable.mono' (g := fun z ↦ C * 2 ^ N * (‖Ψ z‖ + ‖z‖ ^ N * ‖Ψ z‖))
    ((Ψ.integrable.norm.add (Ψ.integrable_pow_mul volume N)).const_mul _)
    (Ψ.continuous.smul hg).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have h2 : (1 + ‖z‖) ^ N ≤ 2 ^ N * (1 + ‖z‖ ^ N) := by
    refine (add_pow_le zero_le_one (norm_nonneg z) N).trans ?_
    rw [one_pow]
    gcongr
    · norm_num
    · omega
  rw [norm_smul]
  calc ‖Ψ z‖ * ‖g z‖ ≤ ‖Ψ z‖ * (C * (2 ^ N * (1 + ‖z‖ ^ N))) := by
        gcongr
        exact (h z).trans (by gcongr)
    _ = _ := by ring

/-- Differentiation of an integral of shifts under the integral sign. -/
private lemma iteratedLineDerivOp_integral_conjShift (φ : 𝓢(Rd d, ℂ)) (Ψ : 𝓢(Phase d, ℂ))
    (ψ : 𝓢(Rd d, ℂ)) (hψ : ∀ t, ψ t = ∫ z, Ψ z * conjShift z φ t) {n : ℕ} (m : Fin n → Rd d)
    (y : Rd d) : (∂^{m} ψ) y = ∫ z, Ψ z * (∂^{m} (conjShift z φ)) y := by
  induction n generalizing y with
  | zero => simpa using hψ y
  | succ n ih =>
    have hcont {n : ℕ} (m : Fin n → Rd d) (y : Rd d) :
        Continuous fun z ↦ (∂^{m} (conjShift z φ)) y :=
      ((BoundedContinuousFunction.evalCLM ℂ y).comp
        (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Rd d) ℂ)).continuous.comp
        ((iteratedLineDerivOpCLM ℂ 𝓢(Rd d, ℂ) m).continuous.comp (continuous_conjShift φ))
    have hbound {n : ℕ} (m : Fin n → Rd d) :
        ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ z y, ‖(∂^{m} (conjShift z φ)) y‖ ≤ C * (1 + ‖z‖) ^ N := by
      obtain ⟨C, N, hC0, hC⟩ := polyBdd_conjShift φ 0 n
      refine ⟨(∏ i, ‖m i‖) * C, N, by positivity, fun z y ↦ ?_⟩
      refine (norm_le_seminorm ℂ _ y).trans ?_
      refine (seminorm_iteratedLineDerivOp_le m _ 0 0).trans ?_
      rw [zero_add, mul_assoc]
      gcongr
      exact hC z
    have hint {n : ℕ} (m : Fin n → Rd d) (y : Rd d) :
        Integrable fun z ↦ Ψ z * (∂^{m} (conjShift z φ)) y := by
      obtain ⟨C, N, hC0, hC⟩ := hbound m
      exact integrable_smul_of_le Ψ (hcont m y) hC0 fun z ↦ hC z y
    set v := m 0
    set m' := Fin.tail m
    have hderiv (g : 𝓢(Rd d, ℂ)) (s : ℝ) :
        HasDerivAt (fun s : ℝ ↦ (∂^{m'} g) (y + s • v)) ((∂^{m} g) (y + s • v)) s := by
      have h1 : HasDerivAt (fun s : ℝ ↦ y + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add y
      have h2 := ((∂^{m'} g).differentiableAt (x := y + s • v)).hasFDerivAt.comp_hasDerivAt s h1
      rwa [← SchwartzMap.lineDerivOp_apply_eq_fderiv, ← iteratedLineDerivOp_succ_left] at h2
    obtain ⟨C, N, hC0, hC⟩ := hbound m
    have hB : Integrable fun z ↦ ‖Ψ z‖ * (C * (1 + ‖z‖) ^ N) := by
      have hc : Continuous fun z : Phase d ↦ ((C * (1 + ‖z‖) ^ N : ℝ) : ℂ) := by fun_prop
      refine (integrable_smul_of_le Ψ hc hC0 (N := N) fun z ↦ ?_).norm.congr
        (ae_of_all _ fun z ↦ ?_)
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      · simp only [norm_smul, Complex.norm_real]
        rw [Real.norm_of_nonneg (show 0 ≤ C * (1 + ‖z‖) ^ N by positivity)]
    have key := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (s : ℝ) z ↦ Ψ z * (∂^{m'} (conjShift z φ)) (y + s • v))
      (F' := fun (s : ℝ) z ↦ Ψ z * (∂^{m} (conjShift z φ)) (y + s • v))
      (x₀ := 0) (s := univ) univ_mem
      (Eventually.of_forall fun s ↦ (hint m' _).aestronglyMeasurable)
      (hint m' _) (hint m _).aestronglyMeasurable
      (ae_of_all _ fun z s _ ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hC z _) (norm_nonneg _))
      hB (ae_of_all _ fun z s _ ↦ (hderiv _ s).const_mul _)).2
    have hfun : (fun s : ℝ ↦ ∫ z, Ψ z * (∂^{m'} (conjShift z φ)) (y + s • v)) =
        fun s : ℝ ↦ (∂^{m'} ψ) (y + s • v) := funext fun s ↦ (ih m' _).symm
    rw [hfun] at key
    simpa using (hderiv ψ 0).unique key

/-- A distribution commutes with the integral of the shifts of a Schwartz function against a
Schwartz function. -/
theorem apply_integral_conjShift (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (Ψ : 𝓢(Phase d, ℂ))
    (ψ : 𝓢(Rd d, ℂ)) (hψ : ∀ t, ψ t = ∫ z, Ψ z * conjShift z φ t) :
    f ψ = ∫ z, Ψ z * distStft φ f z := by
  obtain ⟨S, c, hc, hf⟩ := f.exists_norm_le_sum_seminorm
  set C := c * ∑ i ∈ S, (Fintype.card (Fin i.2 → Fin (Module.finrank ℝ (Rd d))) : ℝ)
  set J := weightedJetCLM ℂ (Rd d) ℂ S
  have hJ (g : 𝓢(Rd d, ℂ)) : ‖f g‖ ≤ C * ‖J g‖ := by
    refine (hf g).trans ?_
    rw [mul_assoc, Finset.sum_mul]
    gcongr with i hi
    exact seminorm_le_mul_norm_weightedJetCLM hi g
  have hint : Integrable fun z ↦ Ψ z • J (conjShift z φ) := by
    choose C' N hC0 hC using fun i : ℕ × ℕ ↦ polyBdd_conjShift φ i.1 i.2
    refine integrable_smul_of_le Ψ (J.continuous.comp (continuous_conjShift φ))
      (C := ∑ i ∈ S, C' i) (N := S.sup N) (Finset.sum_nonneg fun i _ ↦ hC0 i) fun z ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hC0 i)
      (by positivity))).2 fun ι ↦ ?_
    refine (norm_weightedJetCLM_apply_le _ _ _).trans ((hC _ z).trans ?_)
    exact mul_le_mul (Finset.single_le_sum (fun i _ ↦ hC0 i) ι.fst.property)
      (pow_le_pow_right₀ (by simp) (Finset.le_sup (f := N) ι.fst.property)) (by positivity)
      (Finset.sum_nonneg fun i _ ↦ hC0 i)
  have hJψ : ∫ z, Ψ z • J (conjShift z φ) = J ψ := by
    funext ι
    ext y : 1
    have hi := hint.eval
    have hL := (BoundedContinuousFunction.evalCLM ℂ y).integral_comp_comm (hi ι)
    simp only [BoundedContinuousFunction.evalCLM_apply] at hL
    rw [eval_integral hi, ← hL]
    simp only [J, Pi.smul_apply, FunLike.coe_smul, weightedJetCLM_apply,
      normPowSMulToBCFCLM_apply]
    rw [iteratedLineDerivOp_integral_conjShift φ Ψ ψ hψ, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [smul_eq_mul, mul_smul_comm])
  obtain ⟨L, hL, -⟩ := LinearMap.exists_comp_eq_of_norm_le
    (f : 𝓢(Rd d, ℂ) →L[ℂ] ℂ).toLinearMap J.toLinearMap (C := C) (by positivity) hJ
  have hLf (g : 𝓢(Rd d, ℂ)) : L (J g) = f g := LinearMap.congr_fun hL g
  rw [← hLf, ← hJψ, ← L.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [map_smul, hLf, smul_eq_mul, distStft]

private lemma integral_sq_pos {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) : 0 < ∫ t, ‖φ t‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by
    by_contra h
    exact hφ (SchwartzMap.ext fun t ↦ by simpa using not_not.1 fun h' ↦ h ⟨t, h'⟩)
  have hint : Integrable fun t ↦ ‖φ t‖ ^ 2 := 
    (φ.memLp 2 two_ne_zero volume).integrable_norm_pow (by simp)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := t) (φ.continuous.norm.pow 2) hint
    (fun _ ↦ sq_nonneg _) (by positivity)

private lemma conj_conjShift (z : Phase d) (φ : 𝓢(Rd d, ℂ)) (t : Rd d) :
    conj (conjShift z φ t) = tfShift z φ t := by
  rw [conjShift_apply, Complex.conj_conj]

/-- Fubini for the integral of the shifts of `φ`. -/
private lemma integral_integral_conjShift_mul (φ k : 𝓢(Rd d, ℂ)) (Ψ : 𝓢(Phase d, ℂ)) :
    ∫ t, (∫ z, Ψ z * conjShift z φ t) * k t = ∫ z, Ψ z * stft φ k z := by
  have hcont : Continuous fun p : Rd d × Phase d ↦ Ψ p.2 * conjShift p.2 φ p.1 * k p.1 := by
    have h1 := continuous_pos (d := d)
    have h2 := continuous_freq (d := d)
    have h3 : Continuous fun p : Rd d × Phase d ↦ conjShift p.2 φ p.1 := by
      simp only [conjShift_apply, tfShift]
      fun_prop
    exact ((Ψ.continuous.comp continuous_snd).mul h3).mul (k.continuous.comp continuous_fst)
  have hint : Integrable (Function.uncurry fun t z ↦ Ψ z * conjShift z φ t * k t)
      (volume.prod volume) := by
    refine Integrable.mono' (g := fun p : Rd d × Phase d ↦
      (SchwartzMap.seminorm ℂ 0 0 φ * ‖k p.1‖) * ‖Ψ p.2‖)
      ((k.integrable.norm.const_mul _).mul_prod Ψ.integrable.norm)
      hcont.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    simp only [Function.uncurry, norm_mul, conjShift_apply, RCLike.norm_conj, norm_tfShift_apply]
    calc ‖Ψ p.2‖ * ‖φ (p.1 - p.2.pos)‖ * ‖k p.1‖
        ≤ ‖Ψ p.2‖ * SchwartzMap.seminorm ℂ 0 0 φ * ‖k p.1‖ := by
          gcongr
          exact norm_le_seminorm ℂ φ _
      _ = _ := by ring
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [stft]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [conjShift_apply]
  ring

/-- **The inversion formula** for tempered distributions:
`⟨f, h⟩ ‖φ‖₂² = ∫ V_φ f(z) conj (V_φ h(z)) dz` for `h ∈ 𝓢`. Here `f ψ = ⟨f, conj ψ⟩`. -/
theorem apply_mul_eq_integral (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (ψ : 𝓢(Rd d, ℂ)) :
    f ψ * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, distStft φ f z * conj (stft φ (fun t ↦ conj (ψ t)) z) := by
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  obtain ⟨Sy, hSy⟩ := exists_synthesisCLM φ
  set cb : 𝓢(Rd d, ℂ) →L[ℝ] 𝓢(Rd d, ℂ) :=
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  set Ψ : 𝓢(Phase d, ℂ) :=
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) (V (cb ψ))
  have hΨ (z) : Ψ z = conj (stft φ (fun t ↦ conj (ψ t)) z) := by
    change conj (V (cb ψ) z) = _
    rw [hV]
    rfl
  set c : ℝ := ∫ t, ‖φ t‖ ^ 2 with hc
  have hφφ : ∫ t, φ t * conj (φ t) = (c : ℂ) := by
    simp_rw [Complex.mul_conj']
    rw [hc, ← integral_complex_ofReal]
    simp
  have hχ (k : 𝓢(Rd d, ℂ)) : ∫ t, Sy Ψ t * k t = (c : ℂ) * ∫ t, ψ t * k t := by
    simp_rw [hSy]
    rw [integral_integral_conjShift_mul]
    have hm := integral_stft_mul_conj_stft (φ.memLp 2 two_ne_zero volume)
      (k.memLp 2 two_ne_zero volume)
      (φ.memLp 2 two_ne_zero volume) ((cb ψ).memLp 2 two_ne_zero volume)
    have hcb : ⇑(cb ψ) = fun t ↦ conj (ψ t) := rfl
    rw [hφφ, hcb] at hm
    simp only [Complex.conj_conj] at hm
    simp_rw [hΨ, mul_comm (conj _)]
    rw [hm, mul_comm]
    simp_rw [mul_comm (k _)]
  have hχψ : Sy Ψ = (c : ℂ) • ψ := by
    set D := Sy Ψ - (c : ℂ) • ψ with hD
    have hint (a b : 𝓢(Rd d, ℂ)) : Integrable fun t ↦ a t * b t :=
      a.integrable.mul_bdd b.continuous.aestronglyMeasurable
        (ae_of_all _ fun t ↦ norm_le_seminorm ℂ b t)
    have h0 : ∫ t, D t * cb D t = 0 := by
      have : (fun t ↦ D t * cb D t) =
          fun t ↦ Sy Ψ t * cb D t - (c : ℂ) * (ψ t * cb D t) := by
        funext t
        conv_lhs => arg 1; rw [hD]
        simp only [sub_apply, smul_apply, smul_eq_mul]
        ring
      rw [this, integral_sub (hint _ _) ((hint _ _).const_mul _), integral_const_mul, hχ, sub_self]
    have h1 : ∫ t, ‖D t‖ ^ 2 = 0 := by
      have : (fun t ↦ D t * cb D t) = fun t ↦ ((‖D t‖ ^ 2 : ℝ) : ℂ) := by
        funext t
        change D t * conj (D t) = _
        rw [Complex.mul_conj']
        norm_cast
      rw [this, integral_complex_ofReal] at h0
      exact_mod_cast h0
    have h2 : D = 0 := by
      by_contra h
      exact (integral_sq_pos h).ne' h1
    exact sub_eq_zero.1 h2
  have h := apply_integral_conjShift φ f Ψ (Sy Ψ) (hSy Ψ)
  rw [hχψ, map_smul, smul_eq_mul, mul_comm] at h
  rw [h]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [hΨ, mul_comm]

/-- A tempered distribution is determined by its transform. -/
theorem eq_of_distStft_eq {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) {f h : 𝓢'(Rd d, ℂ)}
    (hfh : ∀ z, distStft φ f z = distStft φ h z) : f = h := by
  ext ψ
  have h1 := apply_mul_eq_integral φ f ψ
  have h2 := apply_mul_eq_integral φ h ψ
  simp_rw [hfh] at h1
  refine mul_right_cancel₀ ?_ (h1.trans h2.symm)
  exact_mod_cast (integral_sq_pos hφ).ne'

theorem IsRepresentedBy.distStft_eq {φ : 𝓢(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {h : Rd d → ℂ}
    (hf : IsRepresentedBy f h) (z : Phase d) : distStft φ f z = stft φ h z := by
  rw [distStft, hf]
  simp only [stft, conjShift_apply]

theorem exists_isRepresentedBy {h : Rd d → ℂ} (hh : MemLp h 2) :
    ∃ f : 𝓢'(Rd d, ℂ), IsRepresentedBy f h := by
  refine ⟨(hh.toLp h : 𝓢'(Rd d, ℂ)), fun ψ ↦ ?_⟩
  rw [Lp.toTemperedDistribution_apply]
  refine integral_congr_ae (hh.coeFn_toLp.mono fun t ht ↦ ?_)
  simp only [ht, smul_eq_mul, mul_comm]

private lemma conj_stft_conj_conjShift (φ φ' : 𝓢(Rd d, ℂ)) (z w : Phase d) :
    conj (stft φ (fun t ↦ conj (conjShift z φ' t)) w) = stft φ' (tfShift w φ) z := by
  simp only [conj_conjShift, stft]
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp only [map_mul, Complex.conj_conj, mul_comm]

private lemma continuous_stft_window (φ φ' : 𝓢(Rd d, ℂ)) (z : Phase d) :
    Continuous fun w ↦ stft φ' (tfShift w φ) z := by
  simp_rw [← conj_stft_conj_conjShift]
  refine Complex.continuous_conj.comp (continuous_stft (φ.memLp 2 two_ne_zero volume) ?_)
  simp_rw [conj_conjShift]
  obtain ⟨χ, hχ⟩ := exists_schwartz_eq_tfShift z φ'
  exact hχ ▸ χ.memLp 2 two_ne_zero volume

private lemma memLp_stft_schwartz (φ ψ : 𝓢(Rd d, ℂ)) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (stft φ ψ) p := by
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  exact hV ψ ▸ (V ψ).memLp p hp

/-- Young's inequality for the convolutions of the changes of window. -/
private lemma eLpNorm_window_le {D V : Phase d → ℂ} (hD : AEStronglyMeasurable D)
    (hV : AEStronglyMeasurable V) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun z ↦ ∫⁻ w, ‖D w‖ₑ * ‖V (z - w)‖ₑ) p ≤ eLpNorm V 1 * eLpNorm D p := by
  have h : (fun z ↦ ∫⁻ w, ‖D w‖ₑ * ‖V (z - w)‖ₑ) =
      fun z ↦ ∫⁻ t, ‖V t‖ₑ * ‖D (z - t)‖ₑ := by
    funext z
    rw [← lintegral_sub_left_eq_self (fun w ↦ ‖D w‖ₑ * ‖V (z - w)‖ₑ) z]
    simp only [sub_sub_cancel, mul_comm]
  rw [h]
  exact eLpNorm_lintegral_convolution_le hV hD hp

/-- Synthesis of a function of `L^p(ℝ^{2d})`: `f = ∫ F(z) π(z) φ dz` is in `M^p`, and `V_φ f` is
the twisted convolution of `F` with `V_φ φ`. -/
theorem exists_dist_of_eLpNorm_lt_top {φ : 𝓢(Rd d, ℂ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : Phase d → ℂ} (hF : MemLp F p) :
    ∃ f : 𝓢'(Rd d, ℂ), MemMod φ p f ∧
      (∀ ψ : 𝓢(Rd d, ℂ), f ψ = ∫ z, F z * conj (stft φ (fun t ↦ conj (ψ t)) z)) ∧
      ∀ z, distStft φ f z = ∫ w, F w * stft φ (tfShift w φ) z := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  set cb : 𝓢(Rd d, ℂ) →L[ℝ] 𝓢(Rd d, ℂ) :=
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  set cb' : 𝓢(Phase d, ℂ) →L[ℝ] 𝓢(Phase d, ℂ) :=
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  set T₀ := cb'.comp ((V.restrictScalars ℝ).comp cb)
  let T : 𝓢(Rd d, ℂ) →L[ℂ] 𝓢(Phase d, ℂ) :=
    { toFun := T₀
      map_add' := map_add T₀
      map_smul' := fun a ψ ↦ by
        have h1 : cb (a • ψ) = conj a • cb ψ := by
          ext t
          exact map_mul (starRingEnd ℂ) a (ψ t)
        ext z
        change conj (V (cb (a • ψ)) z) = a * conj (V (cb ψ) z)
        rw [h1, map_smul, smul_apply, smul_eq_mul, map_mul, Complex.conj_conj]
      cont := T₀.continuous }
  have hT (ψ : 𝓢(Rd d, ℂ)) (z) : T ψ z = conj (stft φ (fun t ↦ conj (ψ t)) z) := by
    change conj (V (cb ψ) z) = _
    rw [hV]
    rfl
  set L : 𝓢(Phase d, ℂ) →L[ℂ] ℂ := (hF.toLp F : 𝓢'(Phase d, ℂ))
  set f : 𝓢'(Rd d, ℂ) :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(Rd d, ℂ) ℂ (L.comp T)
  have hf (ψ : 𝓢(Rd d, ℂ)) : f ψ = ∫ z, F z * conj (stft φ (fun t ↦ conj (ψ t)) z) := by
    change (hF.toLp F : 𝓢'(Phase d, ℂ)) (T ψ) = _
    rw [Lp.toTemperedDistribution_apply]
    refine integral_congr_ae (hF.coeFn_toLp.mono fun z hz ↦ ?_)
    simp only [hz, hT, smul_eq_mul, mul_comm]
  have hD (z) : distStft φ f z = ∫ w, F w * stft φ (tfShift w φ) z := by
    simp only [distStft, hf, conj_stft_conj_conjShift]
  refine ⟨f, ?_, hf, hD⟩
  have hV' := memLp_stft_schwartz φ φ 1 one_ne_zero
  have hle (z) : ‖distStft φ f z‖ₑ ≤ ‖∫⁻ w, ‖F w‖ₑ * ‖stft φ φ (z - w)‖ₑ‖ₑ := by
    rw [hD, eNorm_eq_self]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
    rw [eNorm_mul, ← ofReal_norm (stft _ (tfShift w _) z), norm_stft_tfShift, ofReal_norm]
  refine (eLpNorm_mono_eNorm (continuous_distStft φ f).aestronglyMeasurable hle).trans_lt ?_
  exact (eLpNorm_window_le hF.aestronglyMeasurable hV'.aestronglyMeasurable hp).trans_lt
    (ENNReal.mul_lt_top hV'.eLpNorm_lt_top hF.eLpNorm_lt_top)

/-- The reproducing formula for `V_φ f`. -/
theorem distStft_mul_eq_integral (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    distStft φ f z * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) =
      ∫ w, distStft φ f w * stft φ (tfShift w φ) z := by
  rw [distStft, apply_mul_eq_integral φ f]
  simp only [conj_stft_conj_conjShift]

/-- The pointwise estimate for the change of windows. -/
theorem enorm_distStft_mul_le (φ φ' : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    ‖distStft φ' f z‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      ∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft φ' φ (z - w)‖ₑ := by
  have h : distStft φ' f z * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) =
      ∫ w, distStft φ f w * stft φ' (tfShift w φ) z := by
    rw [distStft, apply_mul_eq_integral φ f]
    simp only [conj_stft_conj_conjShift]
  have hc : 0 ≤ ∫ t, ‖φ t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have he : ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) = ‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)‖ₑ := by
    rw [← ofReal_norm, Complex.norm_of_nonneg hc]
  rw [he, ← eNorm_mul, h]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w ↦ ?_)
  rw [eNorm_mul, ← ofReal_norm (stft _ (tfShift w _) z), norm_stft_tfShift, ofReal_norm]

/-- **Different windows give the same modulation spaces**, with equivalent norms, uniformly
in `p`. -/
theorem exists_modNorm_le {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (φ' : 𝓢(Rd d, ℂ)) :
    ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), modNorm φ' p f ≤ C * modNorm φ p f := by
  set c := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (integral_sq_pos hφ)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hV := memLp_stft_schwartz φ' φ 1 one_ne_zero
  set M := eLpNorm (stft φ' φ) 1
  have hM : c⁻¹ * M ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hc0) hV.eLpNorm_lt_top.ne
  refine ⟨(c⁻¹ * M).toNNReal, fun p hp f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM, mul_assoc]
  have hle (z) : ‖distStft φ' f z‖ₑ ≤
      c⁻¹ * ‖∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft φ' φ (z - w)‖ₑ‖ₑ := by
    rw [eNorm_eq_self, mul_comm, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hct)]
    exact enorm_distStft_mul_le φ φ' f z
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p
    (continuous_distStft φ' f).aestronglyMeasurable (ae_of_all _ hle)).trans ?_
  gcongr
  exact eLpNorm_window_le (continuous_distStft φ f).aestronglyMeasurable
    hV.aestronglyMeasurable hp

theorem memMod_iff_of_ne_zero {φ φ' : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (hφ' : φ' ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f : 𝓢'(Rd d, ℂ)) : MemMod φ p f ↔ MemMod φ' p f := by
  obtain ⟨C, hC⟩ := exists_modNorm_le hφ φ'
  obtain ⟨C', hC'⟩ := exists_modNorm_le hφ' φ
  exact ⟨fun h ↦ (hC p hp f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h),
    fun h ↦ (hC' p hp f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h)⟩

/-- A bound for the norms of `L^p` and `L^∞` is a bound for the norms in between. -/
private lemma eLpNorm_le_of_le_of_top_le {F : Phase d → ℂ} (hF : AEStronglyMeasurable F)
    {p q M : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) (h1 : eLpNorm F p ≤ M) (h2 : eLpNorm F ∞ ≤ M) :
    eLpNorm F q ≤ M := by
  rcases eq_or_ne q ∞ with rfl | hq
  · exact h2
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hq hpq
  have hq0 : q ≠ 0 := (pos_iff_ne_zero.2 hp |>.trans_le hpq).ne'
  set a := p.toReal
  set b := q.toReal
  have ha : 0 < a := ENNReal.toReal_pos hp hpt
  have hab : a ≤ b := ENNReal.toReal_mono hq hpq
  have hb : 0 < b := ha.trans_le hab
  have hsup : ∀ᵐ z, ‖F z‖ₑ ≤ M := by
    rw [eLpNorm_exponent_top hF] at h2
    exact (eNorm_ae_le_eLpNormEssSup F volume).mono fun z hz ↦ hz.trans h2
  have hint : ∫⁻ z, ‖F z‖ₑ ^ a ≤ M ^ a := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hpt hF, one_div] at h1
    exact (ENNReal.rpow_inv_le_iff ha).1 h1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq hF, one_div, ENNReal.rpow_inv_le_iff hb]
  calc ∫⁻ z, ‖F z‖ₑ ^ b ≤ ∫⁻ z, M ^ (b - a) * ‖F z‖ₑ ^ a := by
        refine lintegral_mono_ae (hsup.mono fun z hz ↦ ?_)
        conv_lhs => rw [← sub_add_cancel b a, ENNReal.rpow_add_of_nonneg _ _ (by linarith) ha.le]
        gcongr
    _ = M ^ (b - a) * ∫⁻ z, ‖F z‖ₑ ^ a :=
        lintegral_const_mul'' _ (hF.eNorm.pow_const _)
    _ ≤ M ^ (b - a) * M ^ a := by gcongr
    _ = M ^ b := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) ha.le, sub_add_cancel]

/-- Hölder's inequality for the lower integral of the product of two norms. -/
private lemma lintegral_enorm_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F G : α → ℂ} (hF : AEStronglyMeasurable F μ) (hG : AEStronglyMeasurable G μ) (p q : ℝ≥0∞)
    [ENNReal.HolderTriple p q 1] :
    ∫⁻ x, ‖F x‖ₑ * ‖G x‖ₑ ∂μ ≤ eLpNorm F p μ * eLpNorm G q μ := by
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) (μ := μ) hF.norm hG.norm
  rw [eLpNorm_norm _ hF, eLpNorm_norm _ hG,
    eLpNorm_one_eq_lintegral_eNorm (hF.norm.smul hG.norm)] at h
  simpa only [Pi.smul_apply', smul_eq_mul, eNorm_mul, eNorm_norm] using h

/-- The inclusions `M^p ⊆ M^q` for `p ≤ q`. -/
theorem exists_modNorm_le_of_le {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) :
    ∃ C : ℝ≥0, ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : 𝓢'(Rd d, ℂ),
      modNorm φ q f ≤ C * modNorm φ p f := by
  set c := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.2 (integral_sq_pos hφ)).ne'
  have hct : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hV1 := memLp_stft_schwartz φ φ 1 one_ne_zero
  have hVt := memLp_stft_schwartz φ φ ∞ ENNReal.top_ne_zero
  set M := max (eLpNorm (stft φ φ) 1) (eLpNorm (stft φ φ) ∞)
  have hM : M ≠ ∞ := (max_lt hV1.eLpNorm_lt_top hVt.eLpNorm_lt_top).ne
  set K := max 1 (M / c)
  have hK : K ≠ ∞ := (max_lt ENNReal.one_lt_top (ENNReal.div_lt_top hM hc0)).ne
  refine ⟨K.toNNReal, fun p q hp hpq f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  have hD := (continuous_distStft φ f).aestronglyMeasurable (μ := volume)
  set A := modNorm φ p f with hA
  have hAK : A ≤ K * A := le_mul_of_one_le_left' (le_max_left _ _)
  have htop : eLpNorm (distStft φ f) ∞ ≤ K * A := by
    have hpt (z) : ‖distStft φ f z‖ₑ ≤ M / c * A := by
      rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (.inl hc0) (.inl hct),
        mul_comm M]
      refine (enorm_distStft_mul_le φ φ f z).trans ?_
      have : ENNReal.HolderConjugate p p.conjExponent := .conjExponent hp
      have hsub := Measure.measurePreserving_sub_left (volume : Measure (Phase d)) z
      have hVs := hV1.aestronglyMeasurable.comp_measurePreserving hsub
      refine (lintegral_enorm_mul_le hD hVs p p.conjExponent).trans ?_
      rw [eLpNorm_comp_measurePreserving hV1.aestronglyMeasurable hsub]
      refine mul_le_mul' le_rfl ?_
      exact eLpNorm_le_of_le_of_top_le hV1.aestronglyMeasurable one_ne_zero
        (ENNReal.HolderConjugate.one_le p.conjExponent p) (le_max_left _ _) (le_max_right _ _)
    rw [eLpNorm_exponent_top hD]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun z ↦ (hpt z).trans ?_)
    gcongr
    exact le_max_right _ _
  exact eLpNorm_le_of_le_of_top_le hD (one_pos.trans_le hp).ne' hpq (hA ▸ hAK) htop

/-- The norm of `M²` is a multiple of the norm of `L²`. -/
theorem IsRepresentedBy.modNorm_two {φ : 𝓢(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {h : Rd d → ℂ}
    (hh : MemLp h 2) (hf : IsRepresentedBy f h) : modNorm φ 2 f = eLpNorm φ 2 * eLpNorm h 2 := by
  rw [modNorm, show distStft φ f = stft φ h from funext hf.distStft_eq,
    eLpNorm_stft (φ.memLp 2 two_ne_zero volume) hh]

/-- `M² = L²`. -/
theorem memMod_two_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    MemMod φ 2 f ↔ ∃ h : Rd d → ℂ, MemLp h 2 ∧ IsRepresentedBy f h := by
  constructor
  swap
  · rintro ⟨h, hh, hf⟩
    rw [MemMod, hf.modNorm_two hh]
    exact ENNReal.mul_lt_top (φ.memLp 2 two_ne_zero volume).eLpNorm_lt_top hh.eLpNorm_lt_top
  intro hf
  set c := ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (integral_sq_pos hφ).ne'
  set K := eLpNorm (distStft φ f) 2 * eLpNorm φ 2 / ‖c‖ₑ
  have hK : K ≠ ∞ := (ENNReal.div_lt_top (ENNReal.mul_lt_top hf
    (φ.memLp 2 two_ne_zero volume).eLpNorm_lt_top).ne (eNorm_ne_zero.2 hc0)).ne
  have hb (ψ : 𝓢(Rd d, ℂ)) : ‖f ψ‖ ≤ K.toReal * ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume ψ‖ := by
    have hψ : MemLp (fun t ↦ conj (ψ t)) 2 :=
      (SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ).memLp 2 two_ne_zero volume
    have hψn : eLpNorm (fun t ↦ conj (ψ t)) 2 = eLpNorm ψ 2 :=
      eLpNorm_congr_norm_ae hψ.aestronglyMeasurable ψ.continuous.aestronglyMeasurable
        (ae_of_all _ fun t ↦ RCLike.norm_conj _)
    have h1 : ‖f ψ‖ₑ ≤ K * eLpNorm ψ 2 := by
      have h2 : ‖f ψ‖ₑ * ‖c‖ₑ ≤ eLpNorm (distStft φ f) 2 * eLpNorm φ 2 * eLpNorm ψ 2 := by
        rw [← eNorm_mul, hc, apply_mul_eq_integral φ f ψ]
        refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
        simp_rw [eNorm_mul, RCLike.eNorm_conj]
        refine (lintegral_enorm_mul_le (continuous_distStft φ f).aestronglyMeasurable
          (continuous_stft (φ.memLp 2 two_ne_zero volume) hψ).aestronglyMeasurable 2 2).trans_eq ?_
        rw [eLpNorm_stft (φ.memLp 2 two_ne_zero volume) hψ, hψn, mul_assoc]
      rw [← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le
        (.inl (eNorm_ne_zero.2 hc0)) (.inl eNorm_ne_top)]
      exact h2
    have h3 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hK (ψ.memLp 2 two_ne_zero volume).eLpNorm_lt_top.ne) h1
    rwa [toReal_eNorm, ENNReal.toReal_mul, ← SchwartzMap.norm_toLp] at h3
  set e := (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Rd d))).toLinearMap
  set T := (f : 𝓢(Rd d, ℂ) →L[ℂ] ℂ).toLinearMap
  have he : DenseRange e := SchwartzMap.denseRange_toLpCLM (E := Rd d) (F := ℂ) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top
  set w := (InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure (Rd d)))).symm
    (T.extendOfNorm e)
  refine ⟨fun t ↦ conj (w t), (Lp.memLp w).star, fun ψ ↦ ?_⟩
  have h1 : inner ℂ w (e ψ) = f ψ := by
    rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq he ⟨_, hb⟩ ψ
  rw [← h1, L2.inner_def]
  refine integral_congr_ae ((ψ.coeFn_toLp (p := 2) two_ne_zero volume).mono fun t ht ↦ ?_)
  have ht' : (e ψ) t = ψ t := ht
  simp only [ht', RCLike.inner_apply, mul_comm]

/-- **The characterization of `M¹`**: a distribution is in `M¹` if and only if it is a function
`h ∈ L²` with `V_h h ∈ L¹`. -/
theorem memMod_one_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    MemMod φ 1 f ↔ ∃ h : Rd d → ℂ, IsFeichtinger h ∧ IsRepresentedBy f h := by
  constructor
  · intro hf
    obtain ⟨C, hC⟩ := exists_modNorm_le_of_le hφ
    have h2 : MemMod φ 2 f :=
      (hC 1 2 le_rfl one_le_two f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
    obtain ⟨h, hh, hr⟩ := (memMod_two_iff hφ f).1 h2
    refine ⟨h, (isFeichtinger_iff hφ hh).2 ?_, hr⟩
    rw [← show distStft φ f = stft φ h from funext hr.distStft_eq]
    exact memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hf)
  · rintro ⟨h, hh, hr⟩
    rw [MemMod, modNorm, show distStft φ f = stft φ h from funext hr.distStft_eq]
    exact (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hh.1).1 hh)).eLpNorm_lt_top

private lemma enorm_le_eLpNorm_top {G : Phase d → ℂ} (hG : Continuous G) (z : Phase d) :
    ‖G z‖ₑ ≤ eLpNorm G ∞ := by
  have h : ∀ᵐ x, ‖G x‖ₑ ≤ eLpNorm G ∞ := by
    rw [eLpNorm_exponent_top hG.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup G volume
  have hcl : IsClosed {x | ‖G x‖ₑ ≤ eLpNorm G ∞} := isClosed_le hG.eNorm continuous_const
  have hd := Measure.dense_of_ae h
  rw [dense_iff_closure_eq, hcl.closure_eq] at hd
  exact eq_univ_iff_forall.1 hd z

/-- A continuous function that vanishes at infinity is uniformly approximated by smooth compactly
supported functions. -/
private lemma exists_schwartz_norm_sub_le {D : Phase d → ℂ} (hD : Continuous D)
    (h0 : Tendsto D (cocompact (Phase d)) (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∃ Ψ : 𝓢(Phase d, ℂ), ∀ z, ‖D z - Ψ z‖ ≤ η := by
  have hu : UniformContinuous D := hD.uniformContinuous_of_tendsto_cocompact h0
  obtain ⟨g, hg, hgD⟩ := hu.exists_contDiff_dist_le (half_pos hη)
  obtain ⟨K, hK, hKD⟩ := mem_cocompact.1 (h0 (ball_mem_nhds (0 : ℂ) (half_pos hη)))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Phase d)
  let χ : ContDiffBump (0 : Phase d) :=
    ⟨max R 1, max R 1 + 1, lt_max_of_lt_right one_pos, lt_add_one _⟩
  have hΨs : HasCompactSupport fun z ↦ χ z • g z := χ.hasCompactSupport.smul_right
  refine ⟨hΨs.toSchwartzMap (χ.contDiff.smul hg), fun z ↦ ?_⟩
  change ‖D z - χ z • g z‖ ≤ η
  have h1 : ‖(1 - χ z) • D z‖ ≤ η / 2 := by
    by_cases hz : z ∈ closedBall (0 : Phase d) (max R 1)
    · rw [χ.one_of_mem_closedBall hz, sub_self, zero_smul, norm_zero]
      exact (half_pos hη).le
    · have hzK : z ∉ K := fun h ↦ hz (closedBall_subset_closedBall (le_max_left _ _) (hR h))
      have h2 : ‖D z‖ < η / 2 := by simpa using hKD hzK
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 χ.le_one)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [χ.nonneg' z])).trans h2.le
  have h2 : ‖χ z • (D z - g z)‖ ≤ η / 2 := by
    rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
    refine (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ?_
    rw [← dist_eq_norm, dist_comm]
    exact (hgD z).le
  calc ‖D z - χ z • g z‖ = ‖(1 - χ z) • D z + χ z • (D z - g z)‖ := by
        rw [sub_smul, one_smul, smul_sub, sub_add_sub_cancel]
    _ ≤ η / 2 + η / 2 := (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = η := add_halves η

/-- The distribution with transform `‖φ‖⁻² ∫ Ψ(w) V_φ (π(w) φ) dw` is a Schwartz function. -/
private lemma exists_isRepresentedBy_synthesis (φ : 𝓢(Rd d, ℂ)) (Ψ : 𝓢(Phase d, ℂ)) :
    ∃ (ψ : 𝓢(Rd d, ℂ)) (h : 𝓢'(Rd d, ℂ)), IsRepresentedBy h ψ ∧
      ∀ z, distStft φ h z =
        ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹ * ∫ w, Ψ w * stft φ (tfShift w φ) z := by
  set c := ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)
  obtain ⟨Sy, hSy⟩ := exists_synthesisCLM φ
  obtain ⟨h₀, -, hh₀, hD⟩ := exists_dist_of_eLpNorm_lt_top (φ := φ) (p := ∞) le_top
    (Ψ.memLp ∞ ENNReal.top_ne_zero volume)
  set cbP : 𝓢(Phase d, ℂ) →L[ℝ] 𝓢(Phase d, ℂ) :=
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  set χ : 𝓢(Rd d, ℂ) := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) (Sy (cbP Ψ))
  refine ⟨c⁻¹ • χ, c⁻¹ • h₀, fun ψ ↦ ?_, fun z ↦ ?_⟩
  swap
  · rw [distStft_smul, hD]
  set ψc : 𝓢(Rd d, ℂ) := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ
  have h1 : ∫ t, χ t * ψ t = ∫ z, Ψ z * conj (stft φ (fun t ↦ conj (ψ t)) z) := by
    have h2 := integral_integral_conjShift_mul φ ψc (cbP Ψ)
    simp_rw [← hSy] at h2
    have h3 := congrArg (starRingEnd ℂ) h2
    rw [← integral_conj, ← integral_conj] at h3
    refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans
      (h3.trans (integral_congr_ae (ae_of_all _ fun z ↦ ?_)))
    · change conj (Sy (cbP Ψ) t) * ψ t = conj (Sy (cbP Ψ) t * conj (ψ t))
      rw [map_mul, Complex.conj_conj]
    · change conj (conj (Ψ z) * stft φ ψc z) = Ψ z * conj (stft φ ψc z)
      rw [map_mul, Complex.conj_conj]
  change c⁻¹ * h₀ ψ = ∫ t, c⁻¹ * χ t * ψ t
  simp_rw [mul_assoc]
  rw [integral_const_mul, h1, hh₀]

private lemma integrable_mul_stft_window (φ : 𝓢(Rd d, ℂ)) {G : Phase d → ℂ} (hG : Continuous G)
    {C : ℝ} (hC : ∀ w, ‖G w‖ ≤ C) (z : Phase d) :
    Integrable fun w ↦ G w * stft φ (tfShift w φ) z := by
  have hV : Integrable (stft φ φ) :=
    memLp_one_iff_integrable.1 (memLp_stft_schwartz φ φ 1 one_ne_zero)
  have hW : Integrable fun w ↦ stft φ (tfShift w φ) z := by
    refine (hV.comp_sub_left z).norm.mono' (continuous_stft_window φ φ z).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [norm_stft_tfShift]
  exact hW.bdd_mul hG.aestronglyMeasurable (ae_of_all _ hC)

/-- `V_φ f ∈ C₀` implies that `f` is approximated by Schwartz functions in `M^∞`. -/
private lemma exists_schwartz_modNorm_sub_le {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)}
    (h0 : Tendsto (distStft φ f) (cocompact (Phase d)) (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (ψ : 𝓢(Rd d, ℂ)) (h : 𝓢'(Rd d, ℂ)), IsRepresentedBy h ψ ∧ modNorm φ ∞ (f - h) ≤ ε := by
  set c := ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact_mod_cast (integral_sq_pos hφ).ne'
  have hV := memLp_stft_schwartz φ φ 1 one_ne_zero
  set K := ‖c⁻¹‖ₑ * eLpNorm (stft φ φ) 1
  have hK : K ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top hV.eLpNorm_lt_top.ne
  obtain ⟨η, hηK, hη⟩ : ∃ η : ℝ, ENNReal.ofReal η * K < ε ∧ 0 < η := by
    have h1 : Tendsto (fun η : ℝ ↦ ENNReal.ofReal η * K) (𝓝 0) (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const (b := K)
        (ENNReal.tendsto_ofReal (tendsto_id (x := 𝓝 (0 : ℝ)))) (.inr hK)
      simpa using this
    exact ((h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hε)
      |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  obtain ⟨Ψ, hΨ⟩ := exists_schwartz_norm_sub_le (continuous_distStft φ f) h0 hη
  obtain ⟨ψ, h, hr, hh⟩ := exists_isRepresentedBy_synthesis φ Ψ
  refine ⟨ψ, h, hr, ?_⟩
  have hcont := continuous_distStft φ (f - h)
  rw [modNorm, eLpNorm_exponent_top hcont.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun z ↦ le_trans ?_ hηK.le)
  have hΨi := integrable_mul_stft_window φ Ψ.continuous (norm_le_seminorm ℂ Ψ) z
  have hDi := integrable_mul_stft_window φ (continuous_distStft φ f)
    (C := SchwartzMap.seminorm ℂ 0 0 Ψ + η) (fun w ↦ by
      refine (norm_le_norm_add_norm_sub' _ (Ψ w)).trans ?_
      exact add_le_add (norm_le_seminorm ℂ Ψ w) (hΨ w)) z
  have h1 : distStft φ (f - h) z =
      c⁻¹ * ∫ w, (distStft φ f w - Ψ w) * stft φ (tfShift w φ) z := by
    have h2 : distStft φ f z = c⁻¹ * ∫ w, distStft φ f w * stft φ (tfShift w φ) z := by
      rw [← distStft_mul_eq_integral, mul_comm (distStft φ f z), inv_mul_cancel_left₀ hc0]
    simp_rw [sub_mul]
    rw [integral_sub hDi hΨi, mul_sub, ← h2, ← hh]
    rfl
  have h3 : ∫⁻ w, ‖(distStft φ f w - Ψ w) * stft φ (tfShift w φ) z‖ₑ ≤
      ENNReal.ofReal η * eLpNorm (stft φ φ) 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hV.aestronglyMeasurable,
      ← lintegral_sub_left_eq_self (fun x ↦ ‖stft φ φ x‖ₑ) z,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w ↦ ?_
    rw [eNorm_mul, ← ofReal_norm (stft _ (tfShift w _) z), norm_stft_tfShift, ofReal_norm,
      ← ofReal_norm (_ - _)]
    gcongr
    exact hΨ w
  rw [h1, eNorm_mul, show ENNReal.ofReal η * K =
    ‖c⁻¹‖ₑ * (ENNReal.ofReal η * eLpNorm (stft φ φ) 1) from mul_left_comm _ _ _]
  gcongr
  exact (eNorm_integral_le_lintegral_eNorm _).trans h3

/-- **The characterization of `M⁰`**: `f ∈ M^∞` satisfies `V_φ f ∈ C₀` if and only if it is in the
closure of the Schwartz class. -/
theorem memModZero_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    MemModZero φ f ↔ MemMod φ ∞ f ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ (ψ : 𝓢(Rd d, ℂ)) (h : 𝓢'(Rd d, ℂ)),
      IsRepresentedBy h ψ ∧ modNorm φ ∞ (f - h) ≤ ε := by
  refine ⟨fun ⟨hm, h0⟩ ↦ ⟨hm, fun ε hε ↦ exists_schwartz_modNorm_sub_le hφ h0 hε⟩,
    fun ⟨hm, happ⟩ ↦ ⟨hm, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩⟩
  obtain ⟨ψ, h, hr, hle⟩ := happ (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε))
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  have h1 : Tendsto (V ψ) (cocompact (Phase d)) (𝓝 0) := (V ψ).toZeroAtInfty.zero_at_infty'
  filter_upwards [Metric.tendsto_nhds.1 h1 _ (half_pos hε)] with z hz
  rw [dist_zero_right] at hz ⊢
  have h2 : distStft φ h z = V ψ z := by rw [hr.distStft_eq, hV]
  have h3 : ‖distStft φ (f - h) z‖ ≤ ε / 2 := by
    have := (enorm_le_eLpNorm_top (continuous_distStft φ (f - h)) z).trans hle
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at this
  have h4 : distStft φ f z = distStft φ (f - h) z + V ψ z := by
    rw [← h2, ← distStft_add, sub_add_cancel]
  rw [h4]
  exact (norm_add_le _ _).trans_lt (by linarith)

end GaborDeformation
