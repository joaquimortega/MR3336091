/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Shift
public import GaborDeformation.TimeFrequency.SchwartzWindow
public import GaborDeformation.Measures

/-!
# The Feichtinger algebra (Section 2.4)

For windows of `M¹(ℝ^d)` the short-time Fourier transforms belong to `W(C₀, L¹)`, Lemma 2.1 (a), and
the condition `V_g g ∈ L¹` is equivalent to `V_φ g ∈ L¹` for every Schwartz window `φ ≠ 0`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-- The pointwise estimate for the change of windows, a consequence of the orthogonality
relations. -/
theorem enorm_stft_mul_le {g f k h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hk : MemLp k 2) (hh : MemLp h 2) (z : Phase d) :
    ‖stft h f z‖ₑ * ‖∫ t, k t * conj (g t)‖ₑ ≤ ∫⁻ w, ‖stft g f w‖ₑ * ‖stft h k (z - w)‖ₑ := by
  sorry

/-- The convolution of a function of `L¹` with one of `W(L^∞, L¹)` is in `W(L^∞, L¹)`, for
suprema. -/
theorem lintegral_iSup_lconvolution_le {F G : Phase d → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, ⨆ y ∈ ball x 1, ∫⁻ w, F w * G (y - w) ≤ (∫⁻ w, F w) * ∫⁻ x, ⨆ y ∈ ball x 1, G y := by
  sorry

theorem isFeichtinger_schwartz (φ : 𝓢(Rd d, ℂ)) : IsFeichtinger φ := by
  sorry

/-- `M¹` in terms of a Schwartz window, formula (11) with `p = 1`. -/
theorem isFeichtinger_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : MemLp g 2) :
    IsFeichtinger g ↔ Integrable (stft φ g) := by
  sorry

theorem IsFeichtinger.congr {g h : Rd d → ℂ} (hg : IsFeichtinger g) (h' : g =ᵐ[volume] h) :
    IsFeichtinger h := by
  sorry

theorem IsFeichtinger.tfShift {g : Rd d → ℂ} (hg : IsFeichtinger g) (z : Phase d) :
    IsFeichtinger (tfShift z g) := by
  sorry

theorem IsFeichtinger.add {g h : Rd d → ℂ} (hg : IsFeichtinger g) (hh : IsFeichtinger h) :
    IsFeichtinger (g + h) := by
  sorry

theorem IsFeichtinger.const_smul {g : Rd d → ℂ} (hg : IsFeichtinger g) (c : ℂ) :
    IsFeichtinger (c • g) := by
  sorry

/-- **Lemma 2.1 (a).** If `g, f ∈ M¹(ℝ^d)`, then `V_g f ∈ W(C₀, L¹)(ℝ^{2d})`. -/
theorem lemma2_1a {g f : Rd d → ℂ} (hg : IsFeichtinger g) (hf : IsFeichtinger f) :
    IsAmalgamTest (stft g f) := by
  sorry

/-- For a window in `M¹` and a function in `L²`, the local suprema of the transform are square
integrable. -/
theorem lintegral_iSup_stft_sq_lt_top {g f : Rd d → ℂ} (hg : IsFeichtinger g) (hf : MemLp f 2) :
    ∫⁻ x, ⨆ y ∈ ball x 1, ‖stft g f y‖ₑ ^ 2 < ∞ := by
  sorry

/-- Time–frequency shifts are strongly continuous on `M¹`. -/
theorem tendsto_eLpNorm_stft_tfShift_sub {h g : Rd d → ℂ} (hh : IsFeichtinger h)
    (hg : IsFeichtinger g) (z : Phase d) :
    Tendsto (fun w : Phase d ↦ eLpNorm (stft h (tfShift w g - tfShift z g)) 1) (𝓝 z) (𝓝 0) := by
  sorry

/-- The modulus of continuity (20), corrected, tends to `0`. -/
theorem tendsto_modulusM1 {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    Tendsto (modulusM1 g) (𝓝[>] 0) (𝓝 0) := by
  sorry

/-- The modulus of continuity (20) as printed is at least `2` for every `δ > 0`. Therefore it does
not tend to `0`, and the hypothesis `ω_δ(g)_{M¹} < 1` of the printed Corollary 5.3 never holds. -/
theorem two_le_printedModulusM1 (hd : 1 ≤ d) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg2 : eLpNorm g 2 = 1) {δ : ℝ} (hδ : 0 < δ) : 2 ≤ printedModulusM1 g δ := by
  sorry

end GaborDeformation
