/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Reproducing
import TauCeti.Analysis.Convolution.Young

/-!
# The duality of `M^∞` and `M¹` (Section 2.4)

The pairing `⟨f, h⟩` does not depend on the auxiliary window; formula (19); the transform `V_g f`
of `f ∈ M^∞` with a window `g ∈ M¹`.

## Implementation notes

* The hypothesis `φ ≠ 0` of `modPairing_mul_eq_integral` is not needed logically (for `φ = 0` both
  sides vanish); it is used to get `V_φ g ∈ L¹` from `g ∈ M¹`.
* Formula (19) is proved as in the paper, by the reproducing formula and Fubini. The distributional
  shift `π(z) f` is defined by duality, `⟨π(z) f, ψ⟩ = ⟨f, e^{2πi ξ·(·+x)} ψ(·+x)⟩`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-! ## Auxiliary estimates -/

/-- The `L²` norm of a nonzero Schwartz window is positive. -/
theorem integral_norm_sq_pos_of_ne_zero (hφ : φ ≠ 0) : 0 < ∫ t, ‖φ t‖ ^ 2 := by
  have hi : Integrable (fun t ↦ ‖φ t‖ ^ 2) :=
    (φ.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ sq_nonneg _) hi]
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by
    by_contra h
    exact hφ (SchwartzMap.ext fun t ↦ by simpa using not_not.1 (not_exists.1 h t))
  refine IsOpen.measure_pos volume ?_ ⟨t, by simpa using ht⟩
  exact ((φ.continuous.norm).pow 2).isOpen_support

private theorem eLpNorm_two_sq_eq {g : Rd d → ℂ} (hg : MemLp g 2) :
    eLpNorm g 2 ^ 2 = ENNReal.ofReal (∫ t, ‖g t‖ ^ 2) := by
  have h0 : 0 ≤ ∫ t, ‖g t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_mul_natCast h0]
  norm_num

/-- The bound `|V_φ f| ≤ ‖f‖_{M^∞}` holds at every point. -/
theorem enorm_distStft_le_modNorm_top (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    ‖distStft φ f z‖ₑ ≤ modNorm φ ∞ f := by
  have hc := continuous_distStft φ f
  have hae : ∀ᵐ w, ‖distStft φ f w‖ₑ ≤ modNorm φ ∞ f := by
    rw [modNorm, eLpNorm_exponent_top hc.aestronglyMeasurable]
    exact ae_le_eLpNormEssSup
  have ho : IsOpen {w | modNorm φ ∞ f < ‖distStft φ f w‖ₑ} :=
    isOpen_lt continuous_const hc.eNorm
  have h0 : volume {w | modNorm φ ∞ f < ‖distStft φ f w‖ₑ} = 0 := by
    simpa only [ae_iff, not_le] using hae
  have he := ho.eq_empty_of_measure_zero h0
  exact not_lt.1 fun h ↦ (Set.eq_empty_iff_forall_notMem.1 he) z h

/-- The estimate of the pairing by the integral of the absolute values. -/
private theorem enorm_modPairing_mul_le_lintegral (f : 𝓢'(Rd d, ℂ)) (h : Rd d → ℂ) :
    ‖modPairing φ f h‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      ∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft φ h w‖ₑ := by
  have h0 : 0 ≤ ∫ t, ‖φ t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have key : ‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤ 1 := by
    rw [← ofReal_norm, norm_inv, Complex.norm_of_nonneg h0, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.2 (inv_mul_le_one (a := ∫ t, ‖φ t‖ ^ 2))
  rw [modPairing, eNorm_mul, mul_right_comm]
  refine (mul_le_of_le_one_left zero_le key).trans ?_
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  simp only [eNorm_mul, RCLike.eNorm_conj]

private theorem integrable_pairing {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {h : Rd d → ℂ}
    (hi : Integrable (stft φ h)) :
    Integrable (fun z ↦ distStft φ f z * conj (stft φ h z)) := by
  have hi' : Integrable (fun z ↦ conj (stft φ h z)) :=
    memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 hi).star
  refine hi'.bdd_mul (c := (modNorm φ ∞ f).toReal)
    (continuous_distStft φ f).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hf.ne (enorm_distStft_le_modNorm_top f z)

/-- `|⟨f, h⟩| ‖φ‖₂² ≤ ‖f‖_{M^∞} ‖h‖_{M¹}`. -/
theorem enorm_modPairing_mul_le (f : 𝓢'(Rd d, ℂ)) {h : Rd d → ℂ} (hh : MemLp h 2) :
    ‖modPairing φ f h‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      modNorm φ ∞ f * eLpNorm (stft φ h) 1 := by
  refine (enorm_modPairing_mul_le_lintegral f h).trans ?_
  have hc : Continuous (stft φ h) := continuous_stft (φ.memLp 2 two_ne_zero) hh
  rw [eLpNorm_one_eq_lintegral_eNorm hc.aestronglyMeasurable,
    ← lintegral_const_mul _ hc.measurable.eNorm]
  exact lintegral_mono fun z ↦ mul_le_mul_left (enorm_distStft_le_modNorm_top f z) _

/-- The pairing depends only on the class of the function. -/
theorem modPairing_congr (f : 𝓢'(Rd d, ℂ)) {h h' : Rd d → ℂ} (hh : h =ᵐ[volume] h') :
    modPairing φ f h = modPairing φ f h' := by
  simp only [modPairing, stft_congr (ae_eq_refl (⇑φ)) hh]

/-- The pairing is additive in the function. -/
theorem modPairing_add_right {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {h h' : Rd d → ℂ}
    (hh : IsFeichtinger h) (hh' : IsFeichtinger h') :
    modPairing φ f (h + h') = modPairing φ f h + modPairing φ f h' := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp [modPairing]
  have hi := integrable_pairing hf ((isFeichtinger_iff hφ hh.1).1 hh)
  have hi' := integrable_pairing hf ((isFeichtinger_iff hφ hh'.1).1 hh')
  simp only [modPairing, stft_add_right (φ.memLp 2 two_ne_zero) hh.1 hh'.1, map_add, mul_add]
  rw [integral_add hi hi', mul_add]

/-- The pairing is conjugate homogeneous in the function. -/
theorem modPairing_smul_right (f : 𝓢'(Rd d, ℂ)) (c : ℂ) (h : Rd d → ℂ) :
    modPairing φ f (c • h) = conj c * modPairing φ f h := by
  simp only [modPairing, stft_smul_right, map_mul, mul_left_comm _ (conj c)]
  rw [integral_const_mul, mul_left_comm]

/-- The pairing of a difference of functions. -/
theorem modPairing_sub_right {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {h h' : Rd d → ℂ}
    (hh : IsFeichtinger h) (hh' : IsFeichtinger h') :
    modPairing φ f (h - h') = modPairing φ f h - modPairing φ f h' := by
  have e : h - h' = h + (-1 : ℂ) • h' := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, modPairing_add_right hf hh (hh'.const_smul _), modPairing_smul_right]
  simp [sub_eq_add_neg]

/-- The pairing is additive in the distribution. -/
theorem modPairing_add_left {f f' : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) (hf' : MemMod φ ∞ f')
    {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    modPairing φ (f + f') h = modPairing φ f h + modPairing φ f' h := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp [modPairing]
  have hi := (isFeichtinger_iff hφ hh.1).1 hh
  simp only [modPairing, distStft_add, add_mul]
  rw [integral_add (integrable_pairing hf hi) (integrable_pairing hf' hi), mul_add]

/-- The pairing is homogeneous in the distribution. -/
theorem modPairing_smul_left (c : ℂ) (f : 𝓢'(Rd d, ℂ)) (h : Rd d → ℂ) :
    modPairing φ (c • f) h = c * modPairing φ f h := by
  simp only [modPairing, distStft_smul, mul_assoc]
  rw [integral_const_mul, mul_left_comm]

/-- For `h ∈ 𝓢` the pairing is the action of the distribution: `⟨f, conj ψ⟩ = f ψ`. -/
theorem modPairing_conj_schwartz (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) (ψ : 𝓢(Rd d, ℂ)) :
    modPairing φ f (fun t ↦ conj (ψ t)) = f ψ := by
  have hN : ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (integral_norm_sq_pos_of_ne_zero hφ).ne'
  rw [modPairing, ← apply_mul_eq_integral, mul_comm (f ψ), inv_mul_cancel_left₀ hN]

/-- For `f ∈ L²` the pairing is the inner product of `L²`. -/
theorem IsRepresentedBy.modPairing_eq (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} {k h : Rd d → ℂ}
    (hf : IsRepresentedBy f k) (hk : MemLp k 2) (hh : MemLp h 2) :
    modPairing φ f h = ∫ t, k t * conj (h t) := by
  have hN : ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (integral_norm_sq_pos_of_ne_zero hφ).ne'
  have hφ2 : ∫ t, φ t * conj (φ t) = ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have key := integral_stft_mul_conj_stft (φ.memLp 2 two_ne_zero) hk (φ.memLp 2 two_ne_zero) hh
  simp only [modPairing, hf.distStft_eq]
  rw [key, hφ2, mul_comm (∫ t, k t * conj (h t)), inv_mul_cancel_left₀ hN]

/-- For a Schwartz window the two definitions of the transform agree. -/
theorem modStft_schwartz (hφ : φ ≠ 0) (φ' : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    modStft φ φ' f z = distStft φ' f z := by
  have e : tfShift z φ' = fun t ↦ conj (conjShift z φ' t) := by
    funext t
    rw [conjShift_apply, Complex.conj_conj]
  rw [modStft, e, modPairing_conj_schwartz hφ]
  rfl

/-- A `M¹`-bound for the increments of `V_g f`. -/
theorem enorm_modStft_sub_mul_le {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) (z w : Phase d) :
    ‖modStft φ g f w - modStft φ g f z‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      modNorm φ ∞ f * eLpNorm (stft φ (tfShift w g - tfShift z g)) 1 := by
  rw [modStft, modStft, ← modPairing_sub_right hf (hg.tfShift w) (hg.tfShift z)]
  exact enorm_modPairing_mul_le f ((hg.tfShift w).1.sub (hg.tfShift z).1)

/-- The increments of `V_g f` are small, uniformly for `f` in a bounded set of `M^∞`. -/
theorem exists_forall_enorm_modStft_sub_le (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (M : ℝ≥0) (z : Phase d) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 z, ∀ f : 𝓢'(Rd d, ℂ), modNorm φ ∞ f ≤ M →
      ‖modStft φ g f w - modStft φ g f z‖ₑ ≤ ε := by
  set N := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (integral_norm_sq_pos_of_ne_zero hφ)).ne'
  have hNt : N ≠ ∞ := ENNReal.ofReal_ne_top
  have h := tendsto_eLpNorm_stft_tfShift_sub (isFeichtinger_schwartz φ) hg z
  have h' := ENNReal.Tendsto.const_mul (a := (M : ℝ≥0∞)) h (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at h'
  have hpos : 0 < ε * N := ENNReal.mul_pos hε.ne' hN0
  filter_upwards [h'.eventually_le_const hpos] with w hw f hf
  have hf' : MemMod φ ∞ f := hf.trans_lt ENNReal.coe_lt_top
  refine (ENNReal.mul_le_mul_iff_left hN0 hNt).1 ?_
  exact ((enorm_modStft_sub_mul_le hf' hg z w).trans (mul_le_mul_left hf _)).trans hw

/-- `V_g f` is continuous for `f ∈ M^∞` and `g ∈ M¹`. -/
theorem continuous_modStft {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) : Continuous (modStft φ g f) := by
  rcases eq_or_ne φ 0 with rfl | hφ
  · have : modStft (0 : 𝓢(Rd d, ℂ)) g f = fun _ ↦ 0 := by
      funext z
      simp [modStft, modPairing]
    rw [this]
    exact continuous_const
  refine continuous_iff_continuousAt.2 fun z ↦ EMetric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ0, hδ⟩ := exists_between hε
  filter_upwards [exists_forall_enorm_modStft_sub_le hφ hg (modNorm φ ∞ f).toNNReal z hδ0]
    with w hw
  rw [eDist_eq_eNorm_sub]
  exact (hw f (ENNReal.coe_toNNReal hf.ne).ge).trans_lt hδ

/-- The pointwise estimate of `V_g f` by `V_φ f`. -/
theorem enorm_modStft_mul_le (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z : Phase d) :
    ‖modStft φ g f z‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      ∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft g φ (z - w)‖ₑ := by
  refine (enorm_modPairing_mul_le_lintegral f (tfShift z g)).trans (le_of_eq ?_)
  refine lintegral_congr fun w ↦ ?_
  rw [← ofReal_norm (stft φ (tfShift z g) w), ← ofReal_norm (stft g φ (z - w)),
    norm_stft_tfShift, norm_stft_swap, neg_sub]

/-! ## Formula (19) -/

/-- `V_g h ∈ L¹` for `g, h ∈ M¹`. -/
theorem IsFeichtinger.integrable_stft {g h : Rd d → ℂ} (hg : IsFeichtinger g)
    (hh : IsFeichtinger h) : Integrable (stft g h) := by
  obtain ⟨ψ, hψ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hN0 : ‖∫ t, ψ t * conj (ψ t)‖ₑ ≠ 0 := by
    have e : ∫ t, ψ t * conj (ψ t) = ((∫ t, ‖ψ t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [Complex.mul_conj', Complex.ofReal_pow]
    rw [e, eNorm_ne_zero, Complex.ofReal_ne_zero]
    exact (integral_norm_sq_pos_of_ne_zero hψ).ne'
  have hψ2 := ψ.memLp 2 two_ne_zero
  have h₁ : Integrable (stft ψ h) := (isFeichtinger_iff hψ hh.1).1 hh
  have h₂ : Integrable (stft g ψ) := by
    have hi : Integrable (stft ψ g) := (isFeichtinger_iff hψ hg.1).1 hg
    refine (hi.comp_neg).congr' (continuous_stft hg.1 hψ2).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [norm_stft_swap g]
  have hc := continuous_stft hg.1 hh.1
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  have hF : AEMeasurable (fun w ↦ ‖stft ψ h w‖ₑ) volume := h₁.1.eNorm
  have hG : AEMeasurable (fun w ↦ ‖stft g ψ w‖ₑ) volume := h₂.1.eNorm
  have key : (∫⁻ z, ‖stft g h z‖ₑ) * ‖∫ t, ψ t * conj (ψ t)‖ₑ ≤
      (∫⁻ w, ‖stft ψ h w‖ₑ) * ∫⁻ w, ‖stft g ψ w‖ₑ := by
    rw [← lintegral_mul_const _ hc.measurable.eNorm]
    have hY := eLpNorm_lconvolution_le (μ := volume) (p := 1) (q := 1) (r := 1) le_rfl le_rfl
      (by simp) hF hG
    have hcm := (aemeasurable_lconvolution (μ := volume) hF hG).aestronglyMeasurable
    simp only [eLpNorm_one_eq_lintegral_eNorm hcm,
      eLpNorm_one_eq_lintegral_eNorm hF.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hG.aestronglyMeasurable, eNorm_eq_self] at hY
    refine le_trans (lintegral_mono fun z ↦ ?_) hY
    rw [lconvolution_def]
    refine (enorm_stft_mul_le hψ2 hh.1 hψ2 hg.1 z).trans_eq (lintegral_congr fun w ↦ ?_)
    rw [neg_add_eq_sub]
  have hfin := key.trans_lt (ENNReal.mul_lt_top h₁.2 h₂.2)
  exact lt_top_iff_ne_top.2 fun htop ↦ by
    rw [htop, ENNReal.top_mul hN0] at hfin
    exact lt_irrefl _ hfin

private theorem continuous_phase_pos : Continuous (Phase.pos (d := d)) :=
  continuous_fst.comp (Phase.toProd d).continuous

private theorem continuous_phase_freq : Continuous (Phase.freq (d := d)) :=
  continuous_snd.comp (Phase.toProd d).continuous

/-- The integrability on `ℝ^{2d} × ℝ^{2d}` needed for formula (19). -/
private theorem integrable_prod_pairing (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    {g h : Rd d → ℂ} (hg : IsFeichtinger g) (hh : IsFeichtinger h) :
    Integrable (Function.uncurry fun z w : Phase d ↦
      distStft φ f w * conj (stft φ (tfShift z g) w) * conj (stft g h z))
      (volume.prod volume) := by
  have hφ2 := φ.memLp 2 two_ne_zero
  have h₁ : Integrable (stft φ g) := (isFeichtinger_iff hφ hg.1).1 hg
  have h₂ : Integrable (stft g h) := hg.integrable_stft hh
  have hcφ : Continuous (stft φ g) := continuous_stft hφ2 hg.1
  have hcg : Continuous (stft g h) := continuous_stft hg.1 hh.1
  have hb := h₂.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) h₁.norm
  have hb' := (hb.swap.const_mul (modNorm φ ∞ f).toReal)
  have hcont : Continuous (fun p : Phase d × Phase d ↦ stft φ (tfShift p.1 g) p.2) := by
    simp only [stft_tfShift]
    have hp := continuous_phase_pos (d := d)
    have hq := continuous_phase_freq (d := d)
    fun_prop
  have hD := continuous_distStft φ f
  refine hb'.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun p ↦ ?_)
  · exact ((hD.comp continuous_snd).mul (Complex.continuous_conj.comp hcont)).mul
      (Complex.continuous_conj.comp (hcg.comp continuous_fst))
  · obtain ⟨z, w⟩ := p
    have hM : ‖distStft φ f w‖ ≤ (modNorm φ ∞ f).toReal := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hf.ne (enorm_distStft_le_modNorm_top f w)
    simp only [Function.uncurry_apply_pair, norm_mul, RCLike.norm_conj, norm_stft_tfShift,
      ContinuousLinearMap.mul_apply']
    rw [mul_assoc, mul_comm ‖stft φ g (w - z)‖]
    exact mul_le_mul_of_nonneg_right hM (by positivity)

/-- **Formula (19)**: for `g ∈ M¹`, `f ∈ M^∞` and `h ∈ M¹`,
`⟨f, h⟩ ‖g‖₂² = ∫ V_g f(z) conj (V_g h(z)) dz`. -/
theorem modPairing_mul_eq_integral (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    {g h : Rd d → ℂ} (hg : IsFeichtinger g) (hh : IsFeichtinger h) :
    modPairing φ f h * ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, modStft φ g f z * conj (stft g h z) := by
  have hF := integrable_prod_pairing hφ hf hg hh
  have hφ2 := φ.memLp 2 two_ne_zero
  have hg2 : ∫ t, g t * conj (g t) = ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have h₁ (z : Phase d) : modStft φ g f z * conj (stft g h z) =
      ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        ∫ w, distStft φ f w * conj (stft φ (tfShift z g) w) * conj (stft g h z) := by
    rw [modStft, modPairing, mul_assoc, integral_mul_const]
  have h₂ (w : Phase d) : ∫ z, distStft φ f w * conj (stft φ (tfShift z g) w) * conj (stft g h z) =
      distStft φ f w * conj (stft φ h w) * ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
    have key := integral_stft_mul_stft hg.1 hh.1 hg.1 hφ2 w
    rw [hg2] at key
    have e : ∫ z, conj (stft φ (tfShift z g) w) * conj (stft g h z) =
        conj (stft φ h w) * ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.conj_ofReal, ← map_mul, ← key, ← integral_conj]
      exact integral_congr_ae (.of_forall fun z ↦ by simp only [map_mul, mul_comm])
    simp only [mul_assoc]
    rw [integral_const_mul, e]
  simp only [h₁]
  rw [integral_const_mul, integral_integral_swap hF]
  simp only [h₂]
  rw [integral_mul_const, modPairing, mul_assoc]

/-- The pairing does not depend on the auxiliary window. -/
theorem modPairing_eq_of_ne_zero (hφ : φ ≠ 0) {φ' : 𝓢(Rd d, ℂ)} (hφ' : φ' ≠ 0)
    {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    modPairing φ f h = modPairing φ' f h := by
  have key := modPairing_mul_eq_integral hφ hf (isFeichtinger_schwartz φ') hh
  have hN : ((∫ t, ‖φ' t‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (integral_norm_sq_pos_of_ne_zero hφ').ne'
  simp only [modStft_schwartz hφ] at key
  rw [modPairing.eq_def φ', ← key, mul_comm (modPairing φ f h), inv_mul_cancel_left₀ hN]

/-- The pointwise estimate of `V_φ f` by `V_g f`. -/
theorem enorm_distStft_le_modStft (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    {g : Rd d → ℂ} (hg : IsFeichtinger g) (z : Phase d) :
    ‖distStft φ f z‖ₑ * eLpNorm g 2 ^ 2 ≤
      ∫⁻ w, ‖modStft φ g f w‖ₑ * ‖stft φ g (z - w)‖ₑ := by
  have hφg : IsFeichtinger (tfShift z φ) := (isFeichtinger_schwartz φ).tfShift z
  have key := modPairing_mul_eq_integral hφ hf hg hφg
  have e : modPairing φ f (tfShift z φ) = distStft φ f z := modStft_schwartz hφ φ f z
  rw [e] at key
  have h0 : 0 ≤ ∫ t, ‖g t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have e₂ : ‖((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (∫ t, ‖g t‖ ^ 2) := by
    rw [← ofReal_norm, Complex.norm_of_nonneg h0]
  rw [eLpNorm_two_sq_eq hg.1, ← e₂, ← eNorm_mul, key]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun w ↦ ?_))
  rw [eNorm_mul, RCLike.eNorm_conj, ← ofReal_norm (stft g (tfShift z φ) w),
    ← ofReal_norm (stft φ g (z - w)), norm_stft_tfShift, norm_stft_swap, neg_sub]

/-- For a nonzero window `g ∈ M¹` the norms of `V_g f` and `V_φ f` are equivalent, uniformly
in `p`. -/
theorem exists_eLpNorm_modStft_equiv (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
      eLpNorm (modStft φ g f) p ≤ C * modNorm φ p f ∧
        modNorm φ p f ≤ C * eLpNorm (modStft φ g f) p := by
  have hg1 : Integrable (stft g φ) := hg.integrable_stft (isFeichtinger_schwartz φ)
  have hg2 : Integrable (stft φ g) := (isFeichtinger_schwartz φ).integrable_stft hg
  set N := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (integral_norm_sq_pos_of_ne_zero hφ)).ne'
  have hNt : N ≠ ∞ := ENNReal.ofReal_ne_top
  set G := eLpNorm g 2 ^ 2
  have hG0 : G ≠ 0 := pow_ne_zero _ fun h ↦ hg0 <| (eLpNorm_eq_zero_iff two_ne_zero).1 h
  have hGt : G ≠ ∞ := ENNReal.pow_ne_top hg.1.eLpNorm_lt_top.ne
  set C₁ := (∫⁻ w, ‖stft g φ w‖ₑ) / N with hC₁
  set C₂ := (∫⁻ w, ‖stft φ g w‖ₑ) / G with hC₂
  have h₁t : C₁ ≠ ∞ := ENNReal.div_ne_top hg1.2.ne hN0
  have h₂t : C₂ ≠ ∞ := ENNReal.div_ne_top hg2.2.ne hG0
  set C := C₁.toNNReal + C₂.toNNReal + 1 with hCdef
  have hC : (C : ℝ≥0∞) = C₁ + C₂ + 1 := by
    rw [hCdef]
    push_cast
    rw [ENNReal.coe_toNNReal h₁t, ENNReal.coe_toNNReal h₂t]
  refine ⟨C, by positivity, fun p hp f hf ↦ ?_⟩
  have young : ∀ (F K : Phase d → ℂ), AEStronglyMeasurable F → AEStronglyMeasurable K →
      ∀ (H : Phase d → ℂ), AEStronglyMeasurable H → ∀ c : ℝ≥0∞, c ≠ 0 → c ≠ ∞ →
      (∀ z, ‖H z‖ₑ * c ≤ ∫⁻ w, ‖F w‖ₑ * ‖K (z - w)‖ₑ) →
      eLpNorm H p ≤ (∫⁻ w, ‖K w‖ₑ) / c * eLpNorm F p := by
    intro F K hF hK H hH c hc0 hct hle
    set K' : Phase d → ℝ≥0∞ := fun w ↦ c⁻¹ * ‖K w‖ₑ with hK'
    have hKm : AEMeasurable K' volume := hK.eNorm.const_mul _
    have hle' : eLpNorm H p ≤ eLpNorm ((fun w ↦ ‖F w‖ₑ) ⋆ₗ[volume] K') p := by
      refine eLpNorm_mono_eNorm hH fun z ↦ ?_
      have e : ((fun w ↦ ‖F w‖ₑ) ⋆ₗ[volume] K') z =
          c⁻¹ * ∫⁻ w, ‖F w‖ₑ * ‖K (z - w)‖ₑ := by
        rw [lconvolution_def, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)]
        exact lintegral_congr fun w ↦ by simp only [hK', neg_add_eq_sub, mul_left_comm]
      rw [eNorm_eq_self, e, mul_comm c⁻¹, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct)]
      exact hle z
    have hY := eLpNorm_lconvolution_le (μ := volume) (p := p) (q := p) (r := 1) hp le_rfl
      (by rw [inv_one, add_comm]) hF.eNorm hKm
    have hK1 : eLpNorm K' 1 volume = (∫⁻ w, ‖K w‖ₑ) / c := by
      rw [eLpNorm_one_eq_lintegral_eNorm hKm.aestronglyMeasurable, div_eq_mul_inv, mul_comm]
      simp only [eNorm_eq_self, hK']
      exact lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0)
    rw [eLpNorm_eNorm _ hF, hK1, mul_comm (eLpNorm F p volume)] at hY
    exact hle'.trans hY
  have hcV := (continuous_modStft hf hg).aestronglyMeasurable (μ := volume)
  have hcD := (continuous_distStft φ f).aestronglyMeasurable (μ := volume)
  constructor
  · refine (young _ _ hcD hg1.1 _ hcV N hN0 hNt (enorm_modStft_mul_le f g)).trans ?_
    refine mul_le_mul_left ?_ _
    rw [hC, ← hC₁]
    exact le_self_add.trans le_self_add
  · refine (young _ _ hcV hg2.1 _ hcD G hG0 hGt
      (enorm_distStft_le_modStft hφ hf hg)).trans ?_
    refine mul_le_mul_left ?_ _
    rw [hC, ← hC₂]
    exact le_add_self.trans le_self_add

/-- A distribution of `M^∞` with `V_g f = 0` is `0`. -/
theorem eq_zero_of_modStft_eq_zero (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    (h : ∀ z, modStft φ g f z = 0) : f = 0 := by
  refine eq_of_distStft_eq hφ fun z ↦ ?_
  have h0 : distStft φ (0 : 𝓢'(Rd d, ℂ)) z = 0 := rfl
  have key := enorm_distStft_le_modStft hφ hf hg z
  simp only [h, eNorm_zero, zero_mul, lintegral_zero, nonpos_iff_eq_zero, mul_eq_zero,
    eNorm_eq_zero] at key
  rw [h0]
  refine key.resolve_right fun hg2 ↦ hg0 ?_
  exact (eLpNorm_eq_zero_iff two_ne_zero).1 (eq_zero_of_pow_eq_zero hg2)

/-! ## Shifts of distributions -/

/-- The time–frequency shift `π(z) f` of a tempered distribution. -/
theorem exists_distShift (z : Phase d) (f : 𝓢'(Rd d, ℂ)) : ∃ f' : 𝓢'(Rd d, ℂ),
    (∀ φ : 𝓢(Rd d, ℂ), ∀ w, distStft φ f' w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        distStft φ f (w - z)) ∧
    ∀ h : Rd d → ℂ, IsRepresentedBy f h → IsRepresentedBy f' (tfShift z h) := by
  set e : Rd d → ℂ := fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪z.freq, t⟫ : ℝ)) with he
  have het : e.HasTemperateGrowth := by
    have h₁ : (fun t : Rd d ↦ Complex.exp (((2 * Real.pi * ⟪z.freq, t⟫ : ℝ)) * Complex.I)) = e := by
      funext t
      rw [he]
      push_cast
      ring_nf
    rw [← h₁]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)
  let T : 𝓢(Rd d, ℂ) →L[ℂ] 𝓢(Rd d, ℂ) :=
    (SchwartzMap.compSubConstCLM ℂ (-z.pos)).comp (SchwartzMap.smulLeftCLM ℂ e)
  have hT (ψ : 𝓢(Rd d, ℂ)) (s : Rd d) : T ψ s = e (s + z.pos) * ψ (s + z.pos) := by
    simp [T, SchwartzMap.smulLeftCLM_apply_apply het]
  refine ⟨PointwiseConvergenceCLM.precomp ℂ T f, fun φ w ↦ ?_, fun h hfh ψ ↦ ?_⟩
  · have key : T (conjShift w φ) =
        Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) •
          conjShift (w - z) φ := by
      ext s
      have h₁ : s + z.pos - w.pos = s - (w - z).pos := by
        rw [Phase.pos_sub]
        abel
      simp only [hT, he, smul_apply, smul_eq_mul, conjShift_apply, tfShift, h₁,
        map_mul, ← Complex.exp_conj]
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Phase.freq_sub, inner_add_right,
        inner_sub_left]
      push_cast
      ring
    change f (T (conjShift w φ)) = _
    rw [key, map_smul, smul_eq_mul]
    rfl
  · change f (T ψ) = _
    rw [hfh, ← integral_sub_right_eq_self (fun s ↦ h s * T ψ s) z.pos]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hT, sub_add_cancel, tfShift, he]
    ring

/-- The time–frequency shift `π(z) f` of a tempered distribution. -/
def distShift (z : Phase d) (f : 𝓢'(Rd d, ℂ)) : 𝓢'(Rd d, ℂ) := (exists_distShift z f).choose

private theorem distStft_distShift (ψ : 𝓢(Rd d, ℂ)) (z w : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    distStft ψ (distShift z f) w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        distStft ψ f (w - z) :=
  (exists_distShift z f).choose_spec.1 ψ w

/-- The shifts are isometries of the modulation spaces. -/
theorem modNorm_distShift (p : ℝ≥0∞) (z : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    modNorm φ p (distShift z f) = modNorm φ p f := by
  have hm := (continuous_distStft φ f).aestronglyMeasurable.comp_measurePreserving
    (measurePreserving_sub_right volume z)
  rw [modNorm, modNorm, eLpNorm_congr_norm_ae
      (continuous_distStft φ (distShift z f)).aestronglyMeasurable hm (.of_forall fun w ↦ ?_),
    eLpNorm_comp_measurePreserving (continuous_distStft φ f).aestronglyMeasurable
      (measurePreserving_sub_right volume z)]
  rw [distStft_distShift, Function.comp_apply, norm_mul]
  simp [Complex.norm_exp]

/-- The commutation rule (7) for distributions. -/
theorem distShift_distShift (z w : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    distShift z (distShift w f) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪w.freq, z.pos⟫ : ℝ))) • distShift (z + w) f := by
  obtain ⟨ψ, hψ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  refine eq_of_distStft_eq hψ fun v ↦ ?_
  have e : v - z - w = v - (z + w) := by abel
  simp only [distStft_smul, distStft_distShift, e]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [Phase.freq_sub, Phase.freq_add, Phase.pos_add, inner_sub_left, inner_add_left,
    inner_add_right]
  push_cast
  ring

private theorem distShift_zero (f : 𝓢'(Rd d, ℂ)) : distShift 0 f = f := by
  obtain ⟨ψ, hψ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  refine eq_of_distStft_eq hψ fun v ↦ ?_
  have h0 : (0 : Phase d).pos = 0 := rfl
  simp [distStft_distShift, h0]

/-- `π(z) π(-z)` is multiplication by a unimodular constant, not the identity. -/
theorem distShift_distShift_neg (z : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    distShift z (distShift (-z) f) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.freq, z.pos⟫ : ℝ)) • f := by
  rw [distShift_distShift, add_neg_cancel, distShift_zero, Phase.freq_neg, inner_neg_left]
  congr 2
  push_cast
  ring

/-- The covariance property for distributions and general windows. -/
theorem modStft_distShift (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z w : Phase d) :
    modStft φ g (distShift z f) w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        modStft φ g f (w - z) := by
  have h₁ : modStft φ g (distShift z f) w =
      ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹ * ∫ u, distStft φ (distShift z f) (u + z) *
        conj (stft φ (tfShift w g) (u + z)) := by
    rw [modStft, modPairing, integral_add_right_eq_self
      (fun v ↦ distStft φ (distShift z f) v * conj (stft φ (tfShift w g) v)) z]
  rw [h₁, modStft, modPairing, mul_left_comm, ← integral_const_mul (μ := volume)
    (Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))))]
  congr 1
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  have e : u - (w - z) = u + z - w := by abel
  simp only [distStft_distShift, stft_tfShift, add_sub_cancel_right, e, map_mul,
    ← Complex.exp_conj]
  have key : Complex.exp (-(2 * Real.pi * Complex.I * (⟪u.freq, z.pos⟫ : ℝ))) *
        Complex.exp (conj (-(2 * Real.pi * Complex.I * (⟪(u + z - w).freq, w.pos⟫ : ℝ)))) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        Complex.exp (conj (-(2 * Real.pi * Complex.I *
          (⟪(u + z - w).freq, (w - z).pos⟫ : ℝ)))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Phase.freq_sub,
      Phase.freq_add, Phase.pos_sub, inner_sub_left, inner_add_left, inner_sub_right]
    push_cast
    ring
  linear_combination (distStft φ f u * conj (stft φ g (u + z - w))) * key

end GaborDeformation
