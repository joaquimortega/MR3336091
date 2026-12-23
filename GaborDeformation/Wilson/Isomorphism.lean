/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Wilson.Space
public import GaborDeformation.TimeFrequency.Operators

/-!
# Wilson bases and modulation spaces (Appendix A.2)

The coefficient operator of a Wilson basis is an isomorphism from `M^p(ℝ^d)` onto `ℓ^p(Γ)` for every
`p ∈ [1, ∞]`, with bounds that do not depend on `p`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)} {g : 𝓢(Rd d, ℂ)} {Γ : Set (Phase d)} {w : Γ → Rd d → ℂ}

/-- The reflection `(x, ξ) ↦ (x, σ ξ)` of the phase space. -/
def reflectFreq (σ : Fin d → ℤˣ) (z : Phase d) : Phase d := Phase.mk z.pos (reflect σ z.freq)

theorem IsWilsonBasis.isRelativelySeparated (hw : IsWilsonBasis g Γ w) :
    IsRelativelySeparated Γ := by
  sorry

/-- A Wilson basis is a localized family. -/
theorem IsWilsonBasis.exists_isLocalizedFamily (φ : 𝓢(Rd d, ℂ)) (hw : IsWilsonBasis g Γ w) :
    ∃ (Φ : Phase d → ℝ≥0∞) (N : ℕ), IsLocalizedFamily φ Φ N
      (fun (σ : Fin d → ℤˣ) (γ : Γ) ↦ reflectFreq σ (γ : Phase d)) w := by
  sorry

/-- The synthesis of the Wilson coefficients of `f ∈ M^∞` is `f`. -/
theorem IsWilsonBasis.synthesis_coeff (hφ : φ ≠ 0) (hw : IsWilsonBasis g Γ w) {f : 𝓢'(Rd d, ℂ)}
    (hf : MemMod φ ∞ f) : synthesis w (fun γ ↦ modPairing φ f (w γ)) = f := by
  sorry

/-- The Wilson coefficients of the synthesis of a bounded sequence are the sequence. -/
theorem IsWilsonBasis.coeff_synthesis (hφ : φ ≠ 0) (hw : IsWilsonBasis g Γ w) {c : Γ → ℂ}
    (hc : lpNorm ∞ c < ∞) (γ : Γ) : modPairing φ (synthesis w c) (w γ) = c γ := by
  sorry

/-- **The coefficient operator is an isomorphism** from `M^p` onto `ℓ^p`, uniformly in `p`. -/
theorem IsWilsonBasis.exists_norm_equiv (hφ : φ ≠ 0) (hw : IsWilsonBasis g Γ w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
      lpNorm p (fun γ ↦ modPairing φ f (w γ)) ≤ C * modNorm φ p f ∧
        modNorm φ p f ≤ C * lpNorm p fun γ ↦ modPairing φ f (w γ) := by
  sorry

end GaborDeformation
