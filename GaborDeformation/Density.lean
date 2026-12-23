/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Geometry

/-!
# The density theorem for Gabor systems

The theorem of Ramanathan and Steger with its counterpart for Riesz sequences, quoted in Section 1:
if `G(g, Λ)` is a frame then `D⁻(Λ) ≥ 1`, and if it is a Riesz sequence then `D⁺(Λ) ≤ 1`. The window
is any function of `L²`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-- The density of a dilated set. -/
theorem lowerDensity_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (Λ : Set E) {r : ℝ} (hr : 0 < r) : lowerDensity ((fun x ↦ r • x) '' Λ) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ * lowerDensity Λ := by
  sorry

/-- The density of a dilated set. -/
theorem upperDensity_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (Λ : Set E) {r : ℝ} (hr : 0 < r) : upperDensity ((fun x ↦ r • x) '' Λ) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ * upperDensity Λ := by
  sorry

/-- **The density theorem for Gabor frames** (Ramanathan–Steger). -/
theorem one_le_lowerDensity {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborFrame g Λ) : 1 ≤ lowerDensity Λ := by
  sorry

/-- **The density theorem for Gabor Riesz sequences.** -/
theorem upperDensity_le_one {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborRieszSequence g Λ) : upperDensity Λ ≤ 1 := by
  sorry

end GaborDeformation
