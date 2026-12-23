/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Shift
public import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod

/-!
# The short-time Fourier transform of Schwartz functions

For a Schwartz window the transform is a continuous linear map from `𝓢(ℝ^d)` to `𝓢(ℝ^{2d})`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

theorem conjShift_apply (z : Phase d) (φ : 𝓢(Rd d, ℂ)) (t : Rd d) :
    conjShift z φ t = conj (tfShift z φ t) := by
  sorry

/-- The shift `π(z) φ` of a Schwartz function is a Schwartz function. -/
theorem exists_schwartz_eq_tfShift (z : Phase d) (φ : 𝓢(Rd d, ℂ)) :
    ∃ ψ : 𝓢(Rd d, ℂ), ⇑ψ = tfShift z φ := by
  sorry

/-- There is a Schwartz function of norm `1` in `L²`; in particular it is not `0`. -/
theorem exists_schwartz_eLpNorm_two_eq_one (d : ℕ) :
    ∃ φ : 𝓢(Rd d, ℂ), φ ≠ 0 ∧ eLpNorm φ 2 = 1 := by
  sorry

/-- For a Schwartz window `φ` the map `ψ ↦ V_φ ψ` is a continuous linear map from `𝓢(ℝ^d)` to
`𝓢(ℝ^{2d})`. -/
theorem exists_stftCLM (φ : 𝓢(Rd d, ℂ)) :
    ∃ V : 𝓢(Rd d, ℂ) →L[ℂ] 𝓢(Phase d, ℂ), ∀ ψ : 𝓢(Rd d, ℂ), ⇑(V ψ) = stft φ ψ := by
  sorry

/-- The integral of a Schwartz function on the phase space against the conjugate shifts of `φ` is a
continuous linear map from `𝓢(ℝ^{2d})` to `𝓢(ℝ^d)`. -/
theorem exists_synthesisCLM (φ : 𝓢(Rd d, ℂ)) :
    ∃ S : 𝓢(Phase d, ℂ) →L[ℂ] 𝓢(Rd d, ℂ), ∀ (Ψ : 𝓢(Phase d, ℂ)) (t : Rd d),
      S Ψ t = ∫ z, Ψ z * conjShift z φ t := by
  sorry

end GaborDeformation
