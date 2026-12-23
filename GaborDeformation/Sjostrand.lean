/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Series

/-!
# A variation of Sjöstrand's Wiener-type lemma (Appendix A.1)

Proposition A.1 with the uniformity of Remark A.2: the constant depends only on the envelope, on the
lower bound for the given value of `p`, and on a bound of the relative separation of the index sets.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Proposition A.1** with Remark A.2. The index sets are given by relatively separated families
of points `x` and `y`. -/
theorem propositionA_1_uniform {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} (hΘ : Loc.amalgamNorm Θ < ∞) (N : ℕ)
    {C₀ : ℝ≥0} (hC₀ : 0 < C₀) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {I J : Type} {x : I → EuclideanSpace ℝ ι} {y : J → EuclideanSpace ℝ ι},
      Loc.IsRelSep N x → Loc.IsRelSep N y → ∀ A : I → J → ℂ,
        (∀ i j, ‖A i j‖ₑ ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) →
        ∀ p : ℝ≥0∞, 1 ≤ p →
          (∀ c : J → ℂ, lpNorm p c < ∞ → C₀ * lpNorm p c ≤ lpNorm p fun i ↦ ∑' j, A i j * c j) →
          ∀ q : ℝ≥0∞, 1 ≤ q → ∀ c : J → ℂ, lpNorm q c < ∞ →
            C * lpNorm q c ≤ lpNorm q fun i ↦ ∑' j, A i j * c j := by
  sorry

/-- **Proposition A.1** as in the paper, for subsets of `ℝ^d` and a real envelope. The norm of the
envelope has suprema and not essential suprema. -/
theorem propositionA_1 {Λ Γ : Set (EuclideanSpace ℝ ι)} (hΛ : IsRelativelySeparated Λ)
    (hΓ : IsRelativelySeparated Γ) {Θ : EuclideanSpace ℝ ι → ℝ} (hΘ : amalgamSupNorm Θ < ∞)
    {A : Λ → Γ → ℂ} (hA : ∀ a b, ‖A a b‖ ≤ ∑ σ : ι → ℤˣ, Θ (a - reflect σ (b : EuclideanSpace ℝ ι)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C₀ : ℝ≥0} (hC₀ : 0 < C₀)
    (h : ∀ c : Γ → ℂ, lpNorm p c < ∞ → C₀ * lpNorm p c ≤ lpNorm p fun a ↦ ∑' b, A a b * c b) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ q : ℝ≥0∞, 1 ≤ q → ∀ c : Γ → ℂ, lpNorm q c < ∞ →
      C * lpNorm q c ≤ lpNorm q fun a ↦ ∑' b, A a b * c b := by
  sorry

end GaborDeformation
