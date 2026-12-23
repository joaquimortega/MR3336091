/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Tools

/-!
# The closed range theorem for operators on `ℓ¹`

A matrix `A` with bounded columns defines an operator from `ℓ¹(J)` to `ℓ¹(I)`. It is onto if and
only if its transpose is bounded below from `ℓ^∞(I)` to `ℓ^∞(J)`. This is the closed range theorem
that is used in the proofs of Theorems 5.1 and 5.4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {I J : Type*}

/-- If the transpose is bounded below by `δ`, every `b ∈ ℓ¹(I)` has a preimage of norm at most
`2 δ⁻¹ ‖b‖₁`. -/
theorem exists_preimage_of_lower_bound {A : I → J → ℂ} {M : ℝ≥0} (hA : ∀ j, ∑' i, ‖A i j‖ₑ ≤ M)
    {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ a : I → ℂ, lpNorm ∞ a < ∞ → δ * lpNorm ∞ a ≤ lpNorm ∞ fun j ↦ ∑' i, A i j * a i)
    {b : I → ℂ} (hb : lpNorm 1 b < ∞) :
    ∃ c : J → ℂ, lpNorm 1 c ≤ 2 * (δ : ℝ≥0∞)⁻¹ * lpNorm 1 b ∧ ∀ i, ∑' j, A i j * c j = b i := by
  sorry

/-- If the operator is onto `ℓ¹(I)`, the transpose is bounded below and the preimages can be chosen
with a uniform bound. -/
theorem exists_lower_bound_of_surjective {A : I → J → ℂ} {M : ℝ≥0}
    (hA : ∀ j, ∑' i, ‖A i j‖ₑ ≤ M)
    (h : ∀ b : I → ℂ, lpNorm 1 b < ∞ →
      ∃ c : J → ℂ, lpNorm 1 c < ∞ ∧ ∀ i, ∑' j, A i j * c j = b i) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ a : I → ℂ, lpNorm ∞ a < ∞ → δ * lpNorm ∞ a ≤ lpNorm ∞ fun j ↦ ∑' i, A i j * a i := by
  sorry

end GaborDeformation
