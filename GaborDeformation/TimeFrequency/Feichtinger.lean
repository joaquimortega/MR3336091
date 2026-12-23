/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Shift
public import GaborDeformation.TimeFrequency.SchwartzWindow
public import GaborDeformation.Measures
import GaborDeformation.Localization.Amalgam
import TauCeti.Analysis.Convolution.Young

/-!
# The Feichtinger algebra (Section 2.4)

For windows of `M¹(ℝ^d)` the short-time Fourier transforms belong to `W(C₀, L¹)`, Lemma 2.1 (a), and
the condition `V_g g ∈ L¹` is equivalent to `V_φ g ∈ L¹` for every Schwartz window `φ ≠ 0`.

## Implementation notes

* Where a fixed window `φ` is needed, any nonzero Schwartz function is used, not a Gaussian.
* The amalgam estimates are first proved for suprema (`Loc.amalgamNorm`), and Lemma 2.1 (a), which
  has essential suprema, follows.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-- Tonelli's theorem for the integral of a convolution. -/
private theorem lintegral_lintegral_mul_sub {a b : Phase d → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable b) :
    ∫⁻ z, ∫⁻ w, a w * b (z - w) = (∫⁻ w, a w) * ∫⁻ z, b z := by
  have hm : Measurable fun q : Phase d × Phase d ↦ a q.2 * b (q.1 - q.2) :=
    (ha.comp measurable_snd).mul (hb.comp (measurable_fst.sub measurable_snd))
  rw [lintegral_lintegral_swap hm.aemeasurable]
  have h (w : Phase d) : ∫⁻ z, a w * b (z - w) = a w * ∫⁻ z, b z := by
    rw [lintegral_const_mul _ (show Measurable fun z ↦ b (z - w) from
      hb.comp (measurable_sub_const w)), lintegral_sub_right_eq_self b w]
  simp only [h]
  exact lintegral_mul_const _ ha

/-- The pointwise estimate for the change of windows, a consequence of the orthogonality
relations. -/
theorem enorm_stft_mul_le {g f k h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hk : MemLp k 2) (hh : MemLp h 2) (z : Phase d) :
    ‖stft h f z‖ₑ * ‖∫ t, k t * conj (g t)‖ₑ ≤ ∫⁻ w, ‖stft g f w‖ₑ * ‖stft h k (z - w)‖ₑ := by
  rw [← eNorm_mul, ← integral_stft_mul_stft hg hf hk hh z]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun w ↦ ?_)
  rw [eNorm_mul, ← ofReal_norm (stft h (tfShift w k) z), norm_stft_tfShift, ofReal_norm]

/-- The convolution of a function of `L¹` with one of `W(L^∞, L¹)` is in `W(L^∞, L¹)`, for
suprema. -/
theorem lintegral_iSup_lconvolution_le {F G : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ⨆ y ∈ ball x 1, ∫⁻ w, F w * G (y - w) ≤ (∫⁻ w, F w) * ∫⁻ x, ⨆ y ∈ ball x 1, G y := by
  have h₁ (x : Phase d) : ⨆ y ∈ ball x 1, ∫⁻ w, F w * G (y - w) ≤
      ∫⁻ w, F w * Loc.sup1 G (x - w) :=
    iSup₂_le fun y hy ↦ lintegral_mono fun w ↦ mul_le_mul' le_rfl
      (Loc.le_sup1_of_mem_ball G (by rwa [mem_ball, dist_sub_right]))
  refine (lintegral_mono h₁).trans_eq ?_
  exact lintegral_lintegral_mul_sub hF (Loc.measurable_sup1 G)

theorem isFeichtinger_schwartz (φ : 𝓢(Rd d, ℂ)) : IsFeichtinger φ := by
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  exact ⟨φ.memLp 2 two_ne_zero, hV φ ▸ (V φ).integrable⟩

private theorem integrable_stft_schwartz (φ ψ : 𝓢(Rd d, ℂ)) : Integrable (stft φ ψ) := by
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  exact hV ψ ▸ (V ψ).integrable

private theorem not_ae_eq_zero {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) : ¬ ⇑φ =ᵐ[volume] 0 :=
  fun h ↦ hφ (DFunLike.coe_injective
    ((Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).1 h))

/-- A function of `L²` that is not `0` has a nonzero product with its conjugate. -/
private theorem integral_mul_conj_ne_zero {g : Rd d → ℂ} (hg : MemLp g 2)
    (h0 : ¬ g =ᵐ[volume] 0) : ∫ t, g t * conj (g t) ≠ 0 := by
  intro h
  have h₁ : inner ℂ (hg.toLp g) (hg.toLp g) = ∫ t, g t * conj (g t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with t ht
    rw [ht, RCLike.inner_apply]
  rw [h, inner_self_eq_zero] at h₁
  refine h0 (hg.coeFn_toLp.symm.trans ?_)
  rw [h₁]
  exact Lp.coeFn_zero _ _ _

/-- A function of `L²` that is orthogonal to all Schwartz functions vanishes. -/
private theorem exists_schwartz_integral_ne_zero {g : Rd d → ℂ} (hg : MemLp g 2)
    (h0 : ¬ g =ᵐ[volume] 0) : ∃ k : 𝓢(Rd d, ℂ), ∫ t, k t * conj (g t) ≠ 0 := by
  by_contra! h
  set G := hg.toLp g
  have hd := SchwartzMap.denseRange_toLpCLM (F := ℂ) (E := Rd d) (p := 2)
    (μ := volume) ENNReal.ofNat_ne_top
  have h₁ : (fun y : Lp ℂ 2 (volume : Measure (Rd d)) ↦ inner ℂ G y) = fun _ ↦ 0 := by
    refine hd.equalizer (continuous_const.inner continuous_id) continuous_const (funext fun k ↦ ?_)
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    rw [L2.inner_def, ← h k]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, k.coeFn_toLp two_ne_zero volume] with t h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply]
  have h₂ : G = 0 := inner_self_eq_zero.1 (congrFun h₁ G)
  refine h0 (hg.coeFn_toLp.symm.trans ?_)
  change ⇑G =ᵐ[volume] 0
  rw [h₂]
  exact Lp.coeFn_zero _ _ _

/-- A function that is bounded by a convolution of two functions of `L¹` is in `L¹`. -/
private theorem integrable_of_enorm_mul_le {u a b : Phase d → ℂ} (hu : Continuous u)
    (ha : Continuous a) (hb : Continuous b) (hai : Integrable a) (hbi : Integrable b)
    {c : ℝ≥0∞} (hc : c ≠ 0) (h : ∀ z, ‖u z‖ₑ * c ≤ ∫⁻ w, ‖a w‖ₑ * ‖b (z - w)‖ₑ) :
    Integrable u := by
  refine ⟨hu.aestronglyMeasurable, ?_⟩
  have h₁ : (∫⁻ z, ‖u z‖ₑ) * c ≤ (∫⁻ w, ‖a w‖ₑ) * ∫⁻ z, ‖b z‖ₑ := by
    rw [← lintegral_mul_const _ hu.eNorm.measurable,
      ← lintegral_lintegral_mul_sub ha.eNorm.measurable hb.eNorm.measurable]
    exact lintegral_mono h
  have h₂ : (∫⁻ z, ‖u z‖ₑ) * c < ∞ := h₁.trans_lt (ENNReal.mul_lt_top hai.2 hbi.2)
  exact ENNReal.lt_top_of_mul_ne_top_left h₂.ne hc

private theorem integrable_stft_swap {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (h : Integrable (stft g f)) : Integrable (stft f g) :=
  h.comp_neg.congr' (continuous_stft hf hg).aestronglyMeasurable
    (.of_forall fun z ↦ by rw [norm_stft_swap f g z])

/-- `M¹` in terms of a Schwartz window, formula (11) with `p = 1`. -/
theorem isFeichtinger_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : MemLp g 2) :
    IsFeichtinger g ↔ Integrable (stft φ g) := by
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  constructor
  · rintro ⟨-, hgg⟩
    by_cases h0 : g =ᵐ[volume] 0
    · have h : stft φ g = 0 := by
        rw [stft_congr (.refl _ _) h0]
        funext z
        simp [stft]
      rw [h]
      exact integrable_zero _ _ _
    obtain ⟨k, hk⟩ := exists_schwartz_integral_ne_zero hg h0
    have hk2 : MemLp k 2 := k.memLp 2 two_ne_zero
    exact integrable_of_enorm_mul_le (continuous_stft hφ2 hg) (continuous_stft hg hg)
      (continuous_stft hφ2 hk2) hgg (integrable_stft_schwartz φ k) (eNorm_ne_zero.2 hk)
      (enorm_stft_mul_le hg hg hk2 hφ2)
  · intro h
    refine ⟨hg, integrable_of_enorm_mul_le (continuous_stft hg hg) (continuous_stft hφ2 hg)
      (continuous_stft hg hφ2) h (integrable_stft_swap hφ2 hg h)
      (eNorm_ne_zero.2 (integral_mul_conj_ne_zero hφ2 (not_ae_eq_zero hφ)))
      (enorm_stft_mul_le hφ2 hg hφ2 hg)⟩

theorem IsFeichtinger.congr {g h : Rd d → ℂ} (hg : IsFeichtinger g) (h' : g =ᵐ[volume] h) :
    IsFeichtinger h := by
  refine ⟨hg.1.ae_eq h', ?_⟩
  rw [← stft_congr h' h']
  exact hg.2

theorem IsFeichtinger.tfShift {g : Rd d → ℂ} (hg : IsFeichtinger g) (z : Phase d) :
    IsFeichtinger (tfShift z g) := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hz := memLp_tfShift hg.1 z
  rw [isFeichtinger_iff hφ hz]
  refine (((isFeichtinger_iff hφ hg.1).1 hg).comp_sub_right z).congr'
    (continuous_stft (φ.memLp 2 two_ne_zero) hz).aestronglyMeasurable (.of_forall fun w ↦ ?_)
  rw [norm_stft_tfShift]

theorem IsFeichtinger.add {g h : Rd d → ℂ} (hg : IsFeichtinger g) (hh : IsFeichtinger h) :
    IsFeichtinger (g + h) := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  rw [isFeichtinger_iff hφ (hg.1.add hh.1)]
  have e : stft φ (g + h) = stft φ g + stft φ h := funext (stft_add_right hφ2 hg.1 hh.1)
  rw [e]
  exact ((isFeichtinger_iff hφ hg.1).1 hg).add ((isFeichtinger_iff hφ hh.1).1 hh)

theorem IsFeichtinger.const_smul {g : Rd d → ℂ} (hg : IsFeichtinger g) (c : ℂ) :
    IsFeichtinger (c • g) := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  rw [isFeichtinger_iff hφ (hg.1.const_smul c)]
  have e : stft φ (c • g) = fun z ↦ c * stft φ g z := funext (stft_smul_right _ c g)
  rw [e]
  exact ((isFeichtinger_iff hφ hg.1).1 hg).const_mul c

/-- A Schwartz function on the phase space has integrable local suprema. -/
private theorem amalgamNorm_schwartz_lt_top (Ψ : 𝓢(Phase d, ℂ)) :
    Loc.amalgamNorm (fun z ↦ ‖Ψ z‖ₑ) < ∞ := by
  set k := Module.finrank ℝ (Phase d) + 1 with hk
  set C : ℝ := 2 ^ k * ((Finset.Iic (k, 0)).sup fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) Ψ
  have : 0 ≤ C := by positivity
  have h (x : Phase d) : Loc.sup1 (fun z ↦ ‖Ψ z‖ₑ) x ≤
      ENNReal.ofReal (2 ^ k * C) * ENNReal.ofReal ((1 + ‖x‖) ^ (-(k : ℝ))) := by
    refine iSup₂_le fun y hy ↦ ?_
    change ‖Ψ y‖ₑ ≤ _
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ : (1 + ‖y‖) ^ k * ‖Ψ y‖ ≤ C := by
      have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) le_rfl le_rfl Ψ y
      rwa [norm_iteratedFDeriv_zero] at this
    have h₂ : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by
      have h₃ : ‖x - y‖ < 1 := by
        rw [← dist_eq_norm, dist_comm]
        exact mem_ball.1 hy
      linarith [norm_le_norm_add_norm_sub' x y, norm_nonneg y]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    calc ‖Ψ y‖ * (1 + ‖x‖) ^ k ≤ ‖Ψ y‖ * (2 * (1 + ‖y‖)) ^ k := by gcongr
      _ = 2 ^ k * ((1 + ‖y‖) ^ k * ‖Ψ y‖) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * C := by gcongr
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (Integrable.lintegral_lt_top (integrable_one_add_norm ?_))
  rw [hk]
  exact_mod_cast Nat.lt_succ_self _

/-- A function that is bounded by the convolution of a function of `L¹` with one of
`W(L^∞, L¹)` is in `W(L^∞, L¹)`. -/
private theorem amalgamNorm_lt_top_of_mul_le {u F G : Phase d → ℝ≥0∞} (hF : Measurable F)
    (hFi : ∫⁻ w, F w < ∞) (hG : Loc.amalgamNorm G < ∞) {c : ℝ≥0∞} (hc : c ≠ 0)
    (h : ∀ z, u z * c ≤ ∫⁻ w, F w * G (z - w)) : Loc.amalgamNorm u < ∞ := by
  have h₁ : Loc.amalgamNorm (fun z ↦ c * u z) < ∞ := by
    refine (Loc.amalgamNorm_mono fun z ↦ (mul_comm c (u z)).trans_le (h z)).trans_lt ?_
    exact (lintegral_iSup_lconvolution_le hF).trans_lt (ENNReal.mul_lt_top hFi hG)
  rw [Loc.amalgamNorm_const_mul] at h₁
  exact ENNReal.lt_top_of_mul_ne_top_right h₁.ne hc

/-- The local suprema of the transform of two functions of `M¹` are integrable. -/
private theorem amalgamNorm_stft_lt_top {g f : Rd d → ℂ} (hg : IsFeichtinger g)
    (hf : IsFeichtinger f) : Loc.amalgamNorm (fun z ↦ ‖stft g f z‖ₑ) < ∞ := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  have hc : ‖∫ t, φ t * conj (φ t)‖ₑ ≠ 0 :=
    eNorm_ne_zero.2 (integral_mul_conj_ne_zero hφ2 (not_ae_eq_zero hφ))
  have hff := (isFeichtinger_iff hφ hf.1).1 hf
  have hgs := integrable_stft_swap hφ2 hg.1 ((isFeichtinger_iff hφ hg.1).1 hg)
  have h₁ : Loc.amalgamNorm (fun z ↦ ‖stft φ f z‖ₑ) < ∞ := by
    refine amalgamNorm_lt_top_of_mul_le (continuous_stft hφ2 hf.1).eNorm.measurable hff.2
      (G := fun w ↦ ‖stft φ φ w‖ₑ) ?_ hc (enorm_stft_mul_le hφ2 hf.1 hφ2 hφ2)
    obtain ⟨V, hV⟩ := exists_stftCLM φ
    rw [← hV φ]
    exact amalgamNorm_schwartz_lt_top _
  refine amalgamNorm_lt_top_of_mul_le (continuous_stft hg.1 hφ2).eNorm.measurable hgs.2
    h₁ hc fun z ↦ (enorm_stft_mul_le hφ2 hf.1 hφ2 hg.1 z).trans_eq ?_
  rw [← lintegral_sub_left_eq_self _ z]
  simp only [sub_sub_cancel, mul_comm]

/-- **Lemma 2.1 (a).** If `g, f ∈ M¹(ℝ^d)`, then `V_g f ∈ W(C₀, L¹)(ℝ^{2d})`. -/
theorem lemma2_1a {g f : Rd d → ℂ} (hg : IsFeichtinger g) (hf : IsFeichtinger f) :
    IsAmalgamTest (stft g f) := by
  refine ⟨continuous_stft hg.1 hf.1, ?_⟩
  refine (lintegral_mono fun x ↦ ?_).trans_lt (amalgamNorm_stft_lt_top hg hf)
  rw [eLpNorm_exponent_top (continuous_stft hg.1 hf.1).aestronglyMeasurable]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact le_iSup₂ (f := fun y (_ : y ∈ ball x 1) ↦ ‖stft g f y‖ₑ) y hy

/-- For a window in `M¹` and a function in `L²`, the local suprema of the transform are square
integrable. -/
theorem lintegral_iSup_stft_sq_lt_top {g f : Rd d → ℂ} (hg : IsFeichtinger g) (hf : MemLp f 2) :
    ∫⁻ x, ⨆ y ∈ ball x 1, ‖stft g f y‖ₑ ^ 2 < ∞ := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  set c := ‖∫ t, φ t * conj (φ t)‖ₑ
  have hc : c ≠ 0 :=
    eNorm_ne_zero.2 (integral_mul_conj_ne_zero hφ2 (not_ae_eq_zero hφ))
  set F : Phase d → ℝ≥0∞ := fun w ↦ ‖stft φ f w‖ₑ with hF_def
  set G := Loc.sup1 fun w ↦ ‖stft g φ w‖ₑ
  set u := Loc.sup1 fun w ↦ ‖stft g f w‖ₑ
  have hF : Measurable F := (continuous_stft hφ2 hf).eNorm.measurable
  have h (x : Phase d) : c * u x ≤ (F ⋆ₗ[volume] G) x := by
    simp only [u, Loc.sup1, ENNReal.mul_iSup]
    refine iSup₂_le fun y hy ↦ ?_
    rw [mul_comm, lconvolution_def]
    refine (enorm_stft_mul_le hφ2 hf hφ2 hg.1 y).trans (lintegral_mono fun w ↦ ?_)
    refine mul_le_mul' le_rfl (Loc.le_sup1_of_mem_ball (fun w ↦ ‖stft g φ w‖ₑ) ?_)
    rwa [neg_add_eq_sub, mem_ball, dist_sub_right]
  have hF2 : eLpNorm F 2 < ∞ := by
    rw [hF_def, eLpNorm_eNorm _ (continuous_stft hφ2 hf).aestronglyMeasurable]
    exact (memLp_stft hφ2 hf).eLpNorm_lt_top
  have hG1 : eLpNorm G 1 < ∞ := by
    rw [eLpNorm_one_eq_lintegral_eNorm (Loc.measurable_sup1 _).aestronglyMeasurable]
    exact amalgamNorm_stft_lt_top hg (isFeichtinger_schwartz φ)
  have h₂ : eLpNorm (fun x ↦ c * u x) 2 < ∞ := by
    refine (eLpNorm_mono_eNorm (g := F ⋆ₗ[volume] G)
      ((Loc.measurable_sup1 _).const_mul c).aestronglyMeasurable fun x ↦ ?_).trans_lt ?_
    · simpa only [eNorm_eq_self] using h x
    refine (MeasureTheory.eLpNorm_lconvolution_le (p := 2) (r := 1) (q := 2) one_le_two le_rfl
      (by rw [inv_one, add_comm]) hF.aemeasurable
      (Loc.measurable_sup1 _).aemeasurable).trans_lt (ENNReal.mul_lt_top hF2 hG1)
  have h₃ : ∫⁻ x, (c * u x) ^ 2 < ∞ := by
    have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      ((Loc.measurable_sup1 _).const_mul c).aestronglyMeasurable).1 h₂
    simpa only [eNorm_eq_self, ENNReal.toReal_ofNat, ENNReal.rpow_two] using this
  have h₄ : ∫⁻ x, u x ^ 2 < ∞ := by
    simp only [mul_pow] at h₃
    have hm : Measurable fun x ↦ u x ^ 2 := (Loc.measurable_sup1 _).pow_const 2
    rw [lintegral_const_mul _ hm] at h₃
    exact ENNReal.lt_top_of_mul_ne_top_right h₃.ne (pow_ne_zero 2 hc)
  refine (lintegral_mono fun x ↦ iSup₂_le fun y hy ↦ ?_).trans_lt h₄
  exact pow_le_pow_left (Loc.le_sup1_of_mem_ball (fun w ↦ ‖stft g f w‖ₑ) hy) 2

private theorem stft_sub_right {g f h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hh : MemLp h 2) (z : Phase d) : stft g (f - h) z = stft g f z - stft g h z := by
  rw [sub_eq_add_neg f, ← neg_one_smul ℂ h, stft_add_right hg hf (hh.const_smul _),
    stft_smul_right, neg_one_mul, ← sub_eq_add_neg]

/-- Time–frequency shifts are strongly continuous on `M¹`. -/
theorem tendsto_eLpNorm_stft_tfShift_sub {h g : Rd d → ℂ} (hh : IsFeichtinger h)
    (hg : IsFeichtinger g) (z : Phase d) :
    Tendsto (fun w : Phase d ↦ eLpNorm (stft h (tfShift w g - tfShift z g)) 1) (𝓝 z) (𝓝 0) := by
  have hm (w : Phase d) : MemLp (tfShift w g - tfShift z g) 2 :=
    (memLp_tfShift hg.1 w).sub (memLp_tfShift hg.1 z)
  have e (w : Phase d) : eLpNorm (stft h (tfShift w g - tfShift z g)) 1 =
      ∫⁻ v, ‖stft h (tfShift w g - tfShift z g) v‖ₑ :=
    eLpNorm_one_eq_lintegral_eNorm (continuous_stft hh.1 (hm w)).aestronglyMeasurable
  simp only [e]
  set S := Loc.sup1 fun v ↦ ‖stft h g v‖ₑ
  have hS : ∫⁻ v, S v < ∞ := amalgamNorm_stft_lt_top hh hg
  have hSm : Measurable S := Loc.measurable_sup1 _
  rw [← lintegral_zero (α := Phase d) (μ := volume)]
  refine tendsto_lintegral_filter_of_dominated_convergence
    (fun v ↦ S (v - z) + ‖stft h g (v - z)‖ₑ)
    (.of_forall fun w ↦ (continuous_stft hh.1 (hm w)).eNorm.measurable) ?_ ?_
    (.of_forall fun v ↦ ?_)
  · filter_upwards [ball_mem_nhds z one_pos] with w hw
    refine .of_forall fun v ↦ ?_
    rw [stft_sub_right hh.1 (memLp_tfShift hg.1 w) (memLp_tfShift hg.1 z)]
    refine (eNorm_sub_le).trans ?_
    rw [← ofReal_norm (stft h (tfShift w g) v), ← ofReal_norm (stft h (tfShift z g) v),
      norm_stft_tfShift, norm_stft_tfShift, ofReal_norm, ofReal_norm]
    refine add_le_add (Loc.le_sup1_of_mem_ball (fun v ↦ ‖stft h g v‖ₑ) ?_) le_rfl
    rwa [mem_ball, dist_sub_left]
  · have h₁ : ∫⁻ v, S (v - z) + ‖stft h g (v - z)‖ₑ =
        (∫⁻ v, S v) + ∫⁻ v, ‖stft h g v‖ₑ := by
      rw [lintegral_add_left (show Measurable fun v ↦ S (v - z) from
        hSm.comp (measurable_sub_const z)), lintegral_sub_right_eq_self S z,
        lintegral_sub_right_eq_self (fun v ↦ ‖stft h g v‖ₑ) z]
    rw [h₁]
    exact ENNReal.add_ne_top.2 ⟨hS.ne, ((lintegral_mono (Loc.le_sup1 _)).trans_lt hS).ne⟩
  · have h₁ : Tendsto (fun w ↦ eLpNorm h 2 * eLpNorm (tfShift w g - tfShift z g) 2)
        (𝓝 z) (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul
        (tendsto_eLpNorm_tfShift_sub hg.1 z) (Or.inr hh.1.eLpNorm_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ ↦ zero_le)
      fun w ↦ enorm_stft_le hh.1 (hm w) v

/-- The modulus of continuity (20), corrected, tends to `0`. -/
theorem tendsto_modulusM1 {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    Tendsto (modulusM1 g) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_eLpNorm_stft_tfShift_sub hg hg (0 : Phase d)
  simp only [tfShift_zero] at h
  rw [ENNReal.tendsto_nhds_zero] at h ⊢
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h ε hε)
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ
  exact iSup₂_le fun u hu ↦ hball (by rw [dist_zero_right]; exact hu.trans_lt hδ.2)

/-- The norm of `M¹` is at least `1` for a window of norm `1` in `L²`. -/
private theorem one_le_eLpNorm_stft_self {g : Rd d → ℂ} (hg : MemLp g 2)
    (hg2 : eLpNorm g 2 = 1) : 1 ≤ eLpNorm (stft g g) 1 := by
  have hm := (continuous_stft hg hg).aestronglyMeasurable (μ := volume)
  have h₁ : eLpNorm (stft g g) 2 = 1 := by rw [eLpNorm_stft hg hg, hg2, one_mul]
  have h₂ : ∫⁻ z, ‖stft g g z‖ₑ ^ (2 : ℝ) = 1 := by
    have := lintegral_rpow_eNorm_eq_rpow_eLpNorm' (μ := volume) (f := stft g g) (q := 2) two_pos
    rw [this, ← ENNReal.toReal_ofNat,
      ← eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hm, h₁, ENNReal.one_rpow]
  rw [eLpNorm_one_eq_lintegral_eNorm hm, ← h₂]
  refine lintegral_mono fun z ↦ ?_
  have h₃ : ‖stft g g z‖ₑ ≤ 1 := by simpa only [hg2, one_mul] using enorm_stft_le hg hg z
  rw [ENNReal.rpow_two, sq]
  exact (mul_le_mul' h₃ le_rfl).trans_eq (one_mul _)

private theorem Phase.norm_mk_zero (η : Rd d) : ‖Phase.mk 0 η‖ = ‖η‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Phase.norm_sq, Phase.pos_mk, Phase.freq_mk, norm_zero]
  ring

/-- A shift in the frequency and a shift in the position for which the phase of (7) is `-1`. -/
private theorem eLpNorm_stft_add_le_printedModulusM1 {g : Rd d → ℂ} (hg : MemLp g 2) {δ : ℝ}
    {η x : Rd d} (hη : ‖η‖ ≤ δ) (hx : ⟪η, x⟫ = 1 / 2) :
    eLpNorm (stft g (tfShift (Phase.mk 0 η) g + g)) 1 ≤ printedModulusM1 g δ := by
  set u : Phase d := Phase.mk 0 η with hu
  set z : Phase d := Phase.mk x 0 with hz
  have hphase : Complex.exp (-(2 * Real.pi * Complex.I * (⟪u.freq, z.pos⟫ : ℝ))) = -1 := by
    rw [hu, hz, Phase.freq_mk, Phase.pos_mk, hx, Complex.exp_neg,
      show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I, inv_neg_one]
  have h₇ : tfShift (z + u) g = -tfShift z (tfShift u g) := by
    rw [tfShift_tfShift, hphase, neg_one_smul, neg_neg]
  have h₁ : tfShift (z + u) g - tfShift z g =
      (-1 : ℂ) • tfShift z (tfShift u g + g) := by
    rw [h₇]
    funext t
    simp only [tfShift, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hm : MemLp (tfShift u g + g) 2 := (memLp_tfShift hg u).add hg
  have h₂ : eLpNorm (stft g (tfShift (z + u) g - tfShift z g)) 1 =
      eLpNorm (stft g (tfShift u g + g)) 1 := by
    have hc := (continuous_stft hg hm).aestronglyMeasurable (μ := volume)
    have hc' : Continuous (stft g (tfShift (z + u) g - tfShift z g)) :=
      continuous_stft hg ((memLp_tfShift hg _).sub (memLp_tfShift hg _))
    rw [← eLpNorm_comp_measurePreserving hc (measurePreserving_sub_right volume z)]
    refine eLpNorm_congr_norm_ae hc'.aestronglyMeasurable
      (hc.comp_measurePreserving (measurePreserving_sub_right volume z)) (.of_forall fun v ↦ ?_)
    rw [h₁, stft_smul_right, neg_one_mul, norm_neg, norm_stft_tfShift, Function.comp_apply]
  have hδ : ‖z + u - z‖ ≤ δ := by
    rwa [add_sub_cancel_left, hu, Phase.norm_mk_zero]
  rw [← h₂]
  exact le_iSup_of_le (z + u) (le_iSup₂_of_le z hδ le_rfl)

/-- The modulus of continuity (20) as printed is at least `2` for every `δ > 0`. Therefore it does
not tend to `0`, and the hypothesis `ω_δ(g)_{M¹} < 1` of the printed Corollary 5.3 never holds. -/
theorem two_le_printedModulusM1 (hd : 1 ≤ d) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg2 : eLpNorm g 2 = 1) {δ : ℝ} (hδ : 0 < δ) : 2 ≤ printedModulusM1 g δ := by
  have hA1 : (2 : ℝ≥0∞) ≤ 2 * eLpNorm (stft g g) 1 := by
    simpa using mul_le_mul' (le_refl (2 : ℝ≥0∞)) (one_le_eLpNorm_stft_self hg.1 hg2)
  refine hA1.trans ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hmod := ENNReal.tendsto_nhds_zero.1 (tendsto_modulusM1 hg) ε (ENNReal.coe_pos.2 hε)
  obtain ⟨t, ht, htm, htδ⟩ : ∃ t : ℝ, 0 < t ∧ modulusM1 g t ≤ ε ∧ t ≤ δ := by
    obtain ⟨t, h₁, h₂⟩ := (hmod.and (Ioc_mem_nhdsGT hδ)).exists
    exact ⟨t, h₂.1, h₁, h₂.2⟩
  obtain ⟨e, hen⟩ : ∃ e : Rd d, ‖e‖ = 1 :=
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, by rw [PiLp.norm_single, norm_one]⟩
  have hηn : ‖t • e‖ = t := by rw [norm_smul, hen, mul_one, Real.norm_of_nonneg ht.le]
  have hx : ⟪t • e, (2 * t)⁻¹ • e⟫ = 1 / 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hen]
    field_simp
  obtain ⟨u, hu⟩ : ∃ u : Phase d, u = Phase.mk 0 (t • e) := ⟨_, rfl⟩
  have hun : ‖u‖ ≤ t := by rw [hu, Phase.norm_mk_zero, hηn]
  have hu2 := memLp_tfShift hg.1 u
  have hsub : eLpNorm (stft g (tfShift u g - g)) 1 ≤ ε := by
    simp only [modulusM1, iSup_le_iff] at htm
    exact htm u hun
  have hadd := eLpNorm_stft_add_le_printedModulusM1 hg.1 (hηn.trans_le htδ) hx
  rw [← hu] at hadd
  have hsplit : (2 : ℂ) • stft g g =
      stft g (tfShift u g + g) - stft g (tfShift u g - g) := by
    funext v
    rw [Pi.smul_apply, Pi.sub_apply, stft_add_right hg.1 hu2 hg.1,
      stft_sub_right hg.1 hu2 hg.1, smul_eq_mul]
    ring
  have h2 : 2 * eLpNorm (stft g g) 1 = eLpNorm ((2 : ℂ) • stft g g) 1 := by
    rw [eLpNorm_const_smul, ← ofReal_norm, RCLike.norm_ofNat, ENNReal.ofReal_ofNat]
  rw [h2, hsplit]
  refine (eLpNorm_sub_le le_rfl).trans (add_le_add hadd hsub)

end GaborDeformation
