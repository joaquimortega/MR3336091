/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Feichtinger

/-!
# The short-time Fourier transform of tempered distributions (Section 2.4)

The inversion formula, the independence of the modulation spaces of the window, their inclusions, and
the descriptions of `M¹`, `M²` and `M⁰`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

theorem continuous_distStft (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) : Continuous (distStft φ f) := by
  sorry

/-- The transform of a tempered distribution has polynomial growth. -/
theorem exists_norm_distStft_le (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) :
    ∃ (C : ℝ) (N : ℕ), ∀ z, ‖distStft φ f z‖ ≤ C * (1 + ‖z‖) ^ N := by
  sorry

theorem distStft_add (φ : 𝓢(Rd d, ℂ)) (f h : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    distStft φ (f + h) z = distStft φ f z + distStft φ h z := by
  sorry

theorem distStft_smul (φ : 𝓢(Rd d, ℂ)) (c : ℂ) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    distStft φ (c • f) z = c * distStft φ f z := by
  sorry

/-- A distribution commutes with the integral of the shifts of a Schwartz function against a
Schwartz function. -/
theorem apply_integral_conjShift (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (Ψ : 𝓢(Phase d, ℂ))
    (ψ : 𝓢(Rd d, ℂ)) (hψ : ∀ t, ψ t = ∫ z, Ψ z * conjShift z φ t) :
    f ψ = ∫ z, Ψ z * distStft φ f z := by
  sorry

/-- **The inversion formula** for tempered distributions:
`⟨f, h⟩ ‖φ‖₂² = ∫ V_φ f(z) conj (V_φ h(z)) dz` for `h ∈ 𝓢`. Here `f ψ = ⟨f, conj ψ⟩`. -/
theorem apply_mul_eq_integral (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (ψ : 𝓢(Rd d, ℂ)) :
    f ψ * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, distStft φ f z * conj (stft φ (fun t ↦ conj (ψ t)) z) := by
  sorry

/-- A tempered distribution is determined by its transform. -/
theorem eq_of_distStft_eq {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) {f h : 𝓢'(Rd d, ℂ)}
    (hfh : ∀ z, distStft φ f z = distStft φ h z) : f = h := by
  sorry

theorem IsRepresentedBy.distStft_eq {φ : 𝓢(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {h : Rd d → ℂ}
    (hf : IsRepresentedBy f h) (z : Phase d) : distStft φ f z = stft φ h z := by
  sorry

theorem exists_isRepresentedBy {h : Rd d → ℂ} (hh : MemLp h 2) :
    ∃ f : 𝓢'(Rd d, ℂ), IsRepresentedBy f h := by
  sorry

/-- Synthesis of a function of `L^p(ℝ^{2d})`: `f = ∫ F(z) π(z) φ dz` is in `M^p`, and `V_φ f` is
the twisted convolution of `F` with `V_φ φ`. -/
theorem exists_dist_of_eLpNorm_lt_top {φ : 𝓢(Rd d, ℂ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {F : Phase d → ℂ} (hF : MemLp F p) :
    ∃ f : 𝓢'(Rd d, ℂ), MemMod φ p f ∧
      (∀ ψ : 𝓢(Rd d, ℂ), f ψ = ∫ z, F z * conj (stft φ (fun t ↦ conj (ψ t)) z)) ∧
      ∀ z, distStft φ f z = ∫ w, F w * stft φ (tfShift w φ) z := by
  sorry

/-- The reproducing formula for `V_φ f`. -/
theorem distStft_mul_eq_integral (φ : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    distStft φ f z * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) =
      ∫ w, distStft φ f w * stft φ (tfShift w φ) z := by
  sorry

/-- The pointwise estimate for the change of windows. -/
theorem enorm_distStft_mul_le (φ φ' : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    ‖distStft φ' f z‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      ∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft φ' φ (z - w)‖ₑ := by
  sorry

/-- **Different windows give the same modulation spaces**, with equivalent norms, uniformly
in `p`. -/
theorem exists_modNorm_le {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (φ' : 𝓢(Rd d, ℂ)) :
    ∃ C : ℝ≥0, ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), modNorm φ' p f ≤ C * modNorm φ p f := by
  sorry

theorem memMod_iff_of_ne_zero {φ φ' : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (hφ' : φ' ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (f : 𝓢'(Rd d, ℂ)) : MemMod φ p f ↔ MemMod φ' p f := by
  sorry

/-- The inclusions `M^p ⊆ M^q` for `p ≤ q`. -/
theorem exists_modNorm_le_of_le {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) :
    ∃ C : ℝ≥0, ∀ p q : ℝ≥0∞, 1 ≤ p → p ≤ q → ∀ f : 𝓢'(Rd d, ℂ),
      modNorm φ q f ≤ C * modNorm φ p f := by
  sorry

/-- `M² = L²`. -/
theorem memMod_two_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    MemMod φ 2 f ↔ ∃ h : Rd d → ℂ, MemLp h 2 ∧ IsRepresentedBy f h := by
  sorry

/-- The norm of `M²` is a multiple of the norm of `L²`. -/
theorem IsRepresentedBy.modNorm_two {φ : 𝓢(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {h : Rd d → ℂ}
    (hh : MemLp h 2) (hf : IsRepresentedBy f h) : modNorm φ 2 f = eLpNorm φ 2 * eLpNorm h 2 := by
  sorry

/-- **The characterization of `M¹`**: a distribution is in `M¹` if and only if it is a function
`h ∈ L²` with `V_h h ∈ L¹`. -/
theorem memMod_one_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    MemMod φ 1 f ↔ ∃ h : Rd d → ℂ, IsFeichtinger h ∧ IsRepresentedBy f h := by
  sorry

/-- **The characterization of `M⁰`**: `f ∈ M^∞` satisfies `V_φ f ∈ C₀` if and only if it is in the
closure of the Schwartz class. -/
theorem memModZero_iff {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    MemModZero φ f ↔ MemMod φ ∞ f ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ (ψ : 𝓢(Rd d, ℂ)) (h : 𝓢'(Rd d, ℂ)),
      IsRepresentedBy h ψ ∧ modNorm φ ∞ (f - h) ≤ ε := by
  sorry

end GaborDeformation
