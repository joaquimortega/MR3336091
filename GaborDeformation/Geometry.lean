/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Operators

/-!
# Lemma 2.2 and the analysis operator on `L²`
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- **Lemma 2.2 (a).** -/
theorem lemma2_2a {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)} (h : IsGaborFrame g Λ) :
    IsRelativelySeparated Λ ∧ IsRelativelyDense Λ := by
  sorry

/-- **Lemma 2.2 (b).** -/
theorem lemma2_2b {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborRieszSequence g Λ) : IsSeparated Λ := by
  sorry

/-- The frame property does not change if the set is translated. -/
theorem isGaborFrame_translate_iff (g : Rd d → ℂ) (Λ : Set (Phase d)) (z : Phase d) :
    IsGaborFrame g ((fun a ↦ a + z) '' Λ) ↔ IsGaborFrame g Λ := by
  sorry

/-- The Riesz property does not change if the set is translated. -/
theorem isGaborRieszSequence_translate_iff {g : Rd d → ℂ} (hg : MemLp g 2) (Λ : Set (Phase d))
    (z : Phase d) :
    IsGaborRieszSequence g ((fun a ↦ a + z) '' Λ) ↔ IsGaborRieszSequence g Λ := by
  sorry

/-- For `g ∈ M¹` and a relatively separated set, `G(g, Λ)` is a frame for `L²` if and only if it is
a `2`-frame for `M²`. -/
theorem isGaborFrame_iff_two (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    IsGaborFrame g Λ ↔ IsGaborPFrame φ 2 g Λ := by
  sorry

/-- For `g ∈ M¹` and a relatively separated set, `G(g, Λ)` is a Riesz sequence in `L²` if and only
if it is a `2`-Riesz sequence in `M²`. -/
theorem isGaborRieszSequence_iff_two (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    IsGaborRieszSequence g Λ ↔ IsGaborPRiesz φ 2 g Λ := by
  sorry

end GaborDeformation
