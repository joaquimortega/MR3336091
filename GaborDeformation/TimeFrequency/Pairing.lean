/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Reproducing

/-!
# The duality of `M^∞` and `M¹` (Section 2.4)

The pairing `⟨f, h⟩` does not depend on the auxiliary window; formula (19); the transform `V_g f`
of `f ∈ M^∞` with a window `g ∈ M¹`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- `|⟨f, h⟩| ‖φ‖₂² ≤ ‖f‖_{M^∞} ‖h‖_{M¹}`. -/
theorem enorm_modPairing_mul_le (f : 𝓢'(Rd d, ℂ)) {h : Rd d → ℂ} (hh : MemLp h 2) :
    ‖modPairing φ f h‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      modNorm φ ∞ f * eLpNorm (stft φ h) 1 := by
  sorry

theorem modPairing_congr (f : 𝓢'(Rd d, ℂ)) {h h' : Rd d → ℂ} (hh : h =ᵐ[volume] h') :
    modPairing φ f h = modPairing φ f h' := by
  sorry

theorem modPairing_add_right {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {h h' : Rd d → ℂ}
    (hh : IsFeichtinger h) (hh' : IsFeichtinger h') :
    modPairing φ f (h + h') = modPairing φ f h + modPairing φ f h' := by
  sorry

theorem modPairing_smul_right (f : 𝓢'(Rd d, ℂ)) (c : ℂ) (h : Rd d → ℂ) :
    modPairing φ f (c • h) = conj c * modPairing φ f h := by
  sorry

theorem modPairing_add_left {f f' : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) (hf' : MemMod φ ∞ f')
    {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    modPairing φ (f + f') h = modPairing φ f h + modPairing φ f' h := by
  sorry

theorem modPairing_smul_left (c : ℂ) (f : 𝓢'(Rd d, ℂ)) (h : Rd d → ℂ) :
    modPairing φ (c • f) h = c * modPairing φ f h := by
  sorry

/-- For `h ∈ 𝓢` the pairing is the action of the distribution: `⟨f, conj ψ⟩ = f ψ`. -/
theorem modPairing_conj_schwartz (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) (ψ : 𝓢(Rd d, ℂ)) :
    modPairing φ f (fun t ↦ conj (ψ t)) = f ψ := by
  sorry

/-- For `f ∈ L²` the pairing is the inner product of `L²`. -/
theorem IsRepresentedBy.modPairing_eq (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} {k h : Rd d → ℂ}
    (hf : IsRepresentedBy f k) (hk : MemLp k 2) (hh : MemLp h 2) :
    modPairing φ f h = ∫ t, k t * conj (h t) := by
  sorry

/-- For a Schwartz window the two definitions of the transform agree. -/
theorem modStft_schwartz (hφ : φ ≠ 0) (φ' : 𝓢(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) (z : Phase d) :
    modStft φ φ' f z = distStft φ' f z := by
  sorry

theorem continuous_modStft {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) : Continuous (modStft φ g f) := by
  sorry

/-- The pointwise estimate of `V_g f` by `V_φ f`. -/
theorem enorm_modStft_mul_le (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z : Phase d) :
    ‖modStft φ g f z‖ₑ * ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≤
      ∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft g φ (z - w)‖ₑ := by
  sorry

/-- The pointwise estimate of `V_φ f` by `V_g f`. -/
theorem enorm_distStft_le_modStft (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    {g : Rd d → ℂ} (hg : IsFeichtinger g) (z : Phase d) :
    ‖distStft φ f z‖ₑ * eLpNorm g 2 ^ 2 ≤
      ∫⁻ w, ‖modStft φ g f w‖ₑ * ‖stft φ g (z - w)‖ₑ := by
  sorry

/-- **Formula (19)**: for `g ∈ M¹`, `f ∈ M^∞` and `h ∈ M¹`,
`⟨f, h⟩ ‖g‖₂² = ∫ V_g f(z) conj (V_g h(z)) dz`. -/
theorem modPairing_mul_eq_integral (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    {g h : Rd d → ℂ} (hg : IsFeichtinger g) (hh : IsFeichtinger h) :
    modPairing φ f h * ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, modStft φ g f z * conj (stft g h z) := by
  sorry

/-- The pairing does not depend on the auxiliary window. -/
theorem modPairing_eq_of_ne_zero (hφ : φ ≠ 0) {φ' : 𝓢(Rd d, ℂ)} (hφ' : φ' ≠ 0)
    {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    modPairing φ f h = modPairing φ' f h := by
  sorry

/-- For a nonzero window `g ∈ M¹` the norms of `V_g f` and `V_φ f` are equivalent, uniformly
in `p`. -/
theorem exists_eLpNorm_modStft_equiv (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
      eLpNorm (modStft φ g f) p ≤ C * modNorm φ p f ∧
        modNorm φ p f ≤ C * eLpNorm (modStft φ g f) p := by
  sorry

/-- A distribution of `M^∞` with `V_g f = 0` is `0`. -/
theorem eq_zero_of_modStft_eq_zero (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f)
    (h : ∀ z, modStft φ g f z = 0) : f = 0 := by
  sorry

/-! ## Shifts of distributions -/

/-- The time–frequency shift `π(z) f` of a tempered distribution. -/
theorem exists_distShift (z : Phase d) (f : 𝓢'(Rd d, ℂ)) : ∃ f' : 𝓢'(Rd d, ℂ),
    (∀ φ : 𝓢(Rd d, ℂ), ∀ w, distStft φ f' w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        distStft φ f (w - z)) ∧
    ∀ h : Rd d → ℂ, IsRepresentedBy f h → IsRepresentedBy f' (tfShift z h) := by
  sorry

/-- The time–frequency shift `π(z) f` of a tempered distribution. -/
def distShift (z : Phase d) (f : 𝓢'(Rd d, ℂ)) : 𝓢'(Rd d, ℂ) := (exists_distShift z f).choose

theorem modNorm_distShift (p : ℝ≥0∞) (z : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    modNorm φ p (distShift z f) = modNorm φ p f := by
  sorry

/-- The commutation rule (7) for distributions. -/
theorem distShift_distShift (z w : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    distShift z (distShift w f) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪w.freq, z.pos⟫ : ℝ))) • distShift (z + w) f := by
  sorry

/-- `π(z) π(-z)` is multiplication by a unimodular constant, not the identity. -/
theorem distShift_distShift_neg (z : Phase d) (f : 𝓢'(Rd d, ℂ)) :
    distShift z (distShift (-z) f) =
      Complex.exp (2 * Real.pi * Complex.I * (⟪z.freq, z.pos⟫ : ℝ)) • f := by
  sorry

/-- The covariance property for distributions and general windows. -/
theorem modStft_distShift (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z w : Phase d) :
    modStft φ g (distShift z f) w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        modStft φ g f (w - z) := by
  sorry

end GaborDeformation
