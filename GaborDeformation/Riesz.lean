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
# Characterization of Gabor Riesz sequences without inequalities (Section 5.2)

Lemma 5.6 and Theorem 5.4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- **Lemma 5.6.** -/
theorem lemma5_6 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : ℕ → Set (Phase d)}
    (hΛ : 0 < ⨅ n, sep (Λ n)) {c : (n : ℕ) → Λ n → ℂ} (hc : ∀ n, lpNorm ∞ (c n) = 1)
    (h : Tendsto (fun n ↦ modNorm φ ∞ (synthesisOp g (Λ n) (c n))) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (a : (j : ℕ) → Λ (k j)) (Γ : Set (Phase d)) (c₀ : Γ → ℂ), StrictMono k ∧
      IsSeparated Γ ∧ WeakConv (fun j ↦ (fun b ↦ b - (a j : Phase d)) '' Λ (k j)) Γ ∧
      c₀ ≠ 0 ∧ lpNorm ∞ c₀ < ∞ ∧ synthesisOp g Γ c₀ = 0 := by
  sorry

/-- (iii) ⇒ (iv) of Theorem 5.4. -/
theorem surjective_analysisOp_of_isGaborPRiesz (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPRiesz φ ∞ g Λ) :
    ∃ C : ℝ≥0, ∀ c : Λ → ℂ, lpNorm 1 c < ∞ →
      ∃ f : 𝓢'(Rd d, ℂ), modNorm φ 1 f ≤ C * lpNorm 1 c ∧ analysisOp φ g Λ f = c := by
  sorry

/-- (iv) ⇒ (iii) of Theorem 5.4. -/
theorem isGaborPRiesz_of_surjective_analysisOp (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ∀ c : Λ → ℂ, lpNorm 1 c < ∞ →
      ∃ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f ∧ analysisOp φ g Λ f = c) : IsGaborPRiesz φ ∞ g Λ := by
  sorry

/-- (iv) ⇒ (v) of Theorem 5.4. -/
theorem isGaborPRiesz_of_mem_weakLimits (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPRiesz φ ∞ g Λ)
    {Γ : Set (Phase d)} (hΓ : Γ ∈ weakLimits Λ) : IsGaborPRiesz φ ∞ g Γ := by
  sorry

/-- (vi) ⇒ (iii) of Theorem 5.4. -/
theorem isGaborPRiesz_of_injOn (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsSeparated Λ)
    (h : ∀ Γ ∈ weakLimits Λ, InjOn (synthesisOp g Γ) {c | lpNorm ∞ c < ∞}) :
    IsGaborPRiesz φ ∞ g Λ := by
  sorry

/-- **Theorem 5.4.** Condition (ii) is stated twice, for some `p` and for all `p`. -/
theorem theorem5_4 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsSeparated Λ) :
    List.TFAE [
      IsGaborRieszSequence g Λ,
      ∃ p : ℝ≥0∞, 1 ≤ p ∧ IsGaborPRiesz φ p g Λ,
      ∀ p : ℝ≥0∞, 1 ≤ p → IsGaborPRiesz φ p g Λ,
      IsGaborPRiesz φ ∞ g Λ,
      ∀ c : Λ → ℂ, lpNorm 1 c < ∞ → ∃ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f ∧ analysisOp φ g Λ f = c,
      ∀ Γ ∈ weakLimits Λ, IsGaborPRiesz φ ∞ g Γ,
      ∀ Γ ∈ weakLimits Λ, InjOn (synthesisOp g Γ) {c | lpNorm ∞ c < ∞}] := by
  sorry

end GaborDeformation
