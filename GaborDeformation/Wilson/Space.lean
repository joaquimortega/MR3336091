/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Wilson.Line
public import GaborDeformation.TimeFrequency.SchwartzWindow

/-!
# Wilson bases of `L²(ℝ^d)` (Appendix A.2)

The tensor products of the functions of the line form an orthonormal basis of `L²(ℝ^d)` of the form
(51).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

/-- **A Wilson basis** of `L²(ℝ^d)`, formula (51): an orthonormal basis of functions
`w_γ = ∑_σ α_{γ,σ} π(γ₁, σ γ₂) g`, `γ ∈ Γ ⊆ ½ℤ^d × ℕ^d`, with bounded coefficients. -/
structure IsWilsonBasis {d : ℕ} (g : Rd d → ℂ) (Γ : Set (Phase d)) (w : Γ → Rd d → ℂ) : Prop where
  subset : ∀ γ ∈ Γ, ∀ i, (∃ n : ℤ, γ.pos i = n / 2) ∧ ∃ l : ℕ, γ.freq i = l
  exists_coeff : ∃ (α : Γ → (Fin d → ℤˣ) → ℂ) (C : ℝ), (∀ γ σ, ‖α γ σ‖ ≤ C) ∧
    ∀ γ, w γ = ∑ σ : Fin d → ℤˣ,
      α γ σ • tfShift (Phase.mk (γ : Phase d).pos (reflect σ (γ : Phase d).freq)) g
  integral_sq : ∀ γ, ∫ t, w γ t * conj (w γ t) = 1
  integral_eq_zero : ∀ γ γ', γ ≠ γ' → ∫ t, w γ t * conj (w γ' t) = 0
  parseval : ∀ f : Rd d → ℂ, MemLp f 2 →
    ∑' γ, ‖∫ t, f t * conj (w γ t)‖ₑ ^ 2 = eLpNorm f 2 ^ 2

/-- **Existence of Wilson bases** with a window in the Schwartz class. -/
theorem exists_isWilsonBasis (d : ℕ) : ∃ (g : 𝓢(Rd d, ℂ)) (Γ : Set (Phase d)) (w : Γ → Rd d → ℂ),
    IsWilsonBasis g Γ w := by
  sorry

end GaborDeformation
