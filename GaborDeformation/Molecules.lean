/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Sjostrand
public import GaborDeformation.Wilson.Isomorphism

/-!
# Stability of time–frequency molecules (Section 3 and Appendix A.3)

Theorem 3.2 with the uniform bounds of Remark A.4, and Corollary 3.3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- **Theorem 3.2 (a)**, uniform version (Remark A.4): the lower bound for `M^q` depends only on the
envelope, the relative separation and the lower bound for `M^p`. -/
theorem theorem3_2a_uniform (hφ : φ ≠ 0) {Φ : Phase d → ℝ≥0∞} (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ)
    {A₀ : ℝ≥0} (hA₀ : 0 < A₀) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ {J : Type} {y : J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) F → ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
        IsLowerFrameBound φ p F A₀ → IsLowerFrameBound φ q F A := by
  sorry

/-- **Theorem 3.2 (b)**, uniform version (Remark A.4). -/
theorem theorem3_2b_uniform (hφ : φ ≠ 0) {Φ : Phase d → ℝ≥0∞} (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ)
    {A₀ : ℝ≥0} (hA₀ : 0 < A₀) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ {J : Type} {y : J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) F → ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
        IsLowerRieszBound φ p F A₀ → IsLowerRieszBound φ q F A := by
  sorry

/-- If (13) holds for some nonzero window of `M¹`, it holds for all windows of `M¹`. -/
theorem IsMolecules.exists_envelope {Λ : Set (Phase d)} {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F)
    {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    ∃ Φ : Phase d → ℝ, amalgamSupNorm Φ < ∞ ∧ ∀ a z, ‖stft g (F a) z‖ ≤ Φ (z - a) := by
  sorry

/-- **Remark 3.1.** -/
theorem isMolecules_gabor {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) : IsMolecules Λ fun a ↦ tfShift (a : Phase d) g := by
  sorry

/-- **Theorem 3.2 (a).** -/
theorem theorem3_2a (hφ : φ ≠ 0) {Λ : Set (Phase d)} {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∃ A : ℝ≥0∞, 0 < A ∧ IsLowerFrameBound φ p F A) :
    ∃ A : ℝ≥0∞, 0 < A ∧ ∀ q : ℝ≥0∞, 1 ≤ q → IsLowerFrameBound φ q F A := by
  sorry

/-- **Theorem 3.2 (b).** -/
theorem theorem3_2b (hφ : φ ≠ 0) {Λ : Set (Phase d)} {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∃ A : ℝ≥0∞, 0 < A ∧ IsLowerRieszBound φ p F A) :
    ∃ A : ℝ≥0∞, 0 < A ∧ ∀ q : ℝ≥0∞, 1 ≤ q → IsLowerRieszBound φ q F A := by
  sorry

/-- **Corollary 3.3 (a).** -/
theorem corollary3_3a (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : IsGaborPFrame φ p g Λ) : IsGaborPFrame φ q g Λ := by
  sorry

/-- **Corollary 3.3 (b).** -/
theorem corollary3_3b (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : IsGaborPRiesz φ p g Λ) : IsGaborPRiesz φ q g Λ := by
  sorry

end GaborDeformation
