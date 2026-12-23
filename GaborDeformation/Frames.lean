/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Molecules
public import GaborDeformation.Geometry
public import GaborDeformation.ClosedRange
public import GaborDeformation.TimeFrequency.WeakStar

/-!
# Characterization of Gabor frames without inequalities (Section 5.1)

Theorem 5.1, Remark 5.2, Corollary 5.3 with the corrected modulus of continuity, and Theorem 1.3.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- (iii) ⇒ (iv) of Theorem 5.1. -/
theorem surjective_synthesisOp_of_isGaborPFrame (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPFrame φ ∞ g Λ) :
    ∃ C : ℝ≥0, ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f →
      ∃ c : Λ → ℂ, lpNorm 1 c ≤ C * modNorm φ 1 f ∧ synthesisOp g Λ c = f := by
  sorry

/-- (iv) ⇒ (iii) of Theorem 5.1. -/
theorem isGaborPFrame_of_surjective_synthesisOp (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f → ∃ c : Λ → ℂ, lpNorm 1 c < ∞ ∧ synthesisOp g Λ c = f) :
    IsGaborPFrame φ ∞ g Λ := by
  sorry

/-- (iv) ⇒ (v) of Theorem 5.1. -/
theorem isGaborPFrame_of_mem_weakLimits (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPFrame φ ∞ g Λ)
    {Γ : Set (Phase d)} (hΓ : Γ ∈ weakLimits Λ) : IsGaborPFrame φ ∞ g Γ := by
  sorry

/-- (vi) ⇒ (iii) of Theorem 5.1. -/
theorem isGaborPFrame_of_injOn (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f}) :
    IsGaborPFrame φ ∞ g Λ := by
  sorry

/-- **Theorem 5.1.** Condition (ii) is stated twice, for some `p` and for all `p`. -/
theorem theorem5_1 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) :
    List.TFAE [
      IsGaborFrame g Λ,
      ∃ p : ℝ≥0∞, 1 ≤ p ∧ IsGaborPFrame φ p g Λ,
      ∀ p : ℝ≥0∞, 1 ≤ p → IsGaborPFrame φ p g Λ,
      IsGaborPFrame φ ∞ g Λ,
      ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f → ∃ c : Λ → ℂ, lpNorm 1 c < ∞ ∧ synthesisOp g Λ c = f,
      ∀ Γ ∈ weakLimits Λ, IsGaborPFrame φ ∞ g Γ,
      ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f}] := by
  sorry

/-- **Theorem 1.3**, with the hypothesis that `Λ` is relatively separated. -/
theorem theorem1_3 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) :
    IsGaborFrame g Λ ↔ ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f} := by
  sorry

/-- The hypothesis that `Λ` is relatively separated is necessary in Theorem 1.3: for `Λ = ℝ^{2d}`
the analysis operators of all the weak limits are one-to-one, but `G(g, Λ)` is not a frame. -/
theorem theorem1_3_counterexample (hd : 1 ≤ d) (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) :
    (∀ Γ ∈ weakLimits (univ : Set (Phase d)), InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f}) ∧
      ¬ IsGaborFrame g univ := by
  sorry

/-- **Remark 5.2.** For a lattice the condition concerns only the lattice itself. -/
theorem remark5_2 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsGaborFrame g (L : Set (Phase d)) ↔
      InjOn (analysisOp φ g (L : Set (Phase d))) {f | MemMod φ ∞ f} := by
  sorry

/-- **Corollary 5.3**, with the corrected modulus of continuity. -/
theorem corollary5_3 {g : Rd d → ℂ} (hg : IsFeichtinger g) (hg2 : eLpNorm g 2 = 1) {δ : ℝ}
    (hδ : 0 < δ) (hω : modulusM1 g δ < 1) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (hρ : hole Λ ≤ ENNReal.ofReal δ) : IsGaborFrame g Λ := by
  sorry

end GaborDeformation
