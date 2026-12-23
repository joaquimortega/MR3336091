/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.WeakSets
public import GaborDeformation.Localization.Amalgam

/-!
# Sets of points and weak convergence (Sections 2.2 and 4.1)

Lemmas 4.1 and 4.2, the elementary facts of Section 2.2, and the properties of the weak limits of
translates that are used in Section 5.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Quantified forms of the definitions -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isRelativelySeparated_iff {Λ : Set E} :
    IsRelativelySeparated Λ ↔ Loc.IsRelativelySeparated Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isSeparated_iff {Λ : Set E} : IsSeparated Λ ↔ Loc.IsSeparated Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isRelativelyDense_iff {Λ : Set E} : IsRelativelyDense Λ ↔ Loc.IsRelativelyDense Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isLipschitzDeformation_iff {τ : ℕ → E → E} {Λ : Set E} :
    IsLipschitzDeformation τ Λ ↔ Loc.IsLipschitzDeformation τ Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rel_image_add_right (Λ : Set E) (z : E) : rel ((fun a ↦ a + z) '' Λ) = rel Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem sep_image_add_right (Λ : Set E) (z : E) : sep ((fun a ↦ a + z) '' Λ) = sep Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A relatively separated set is closed. -/
theorem IsRelativelySeparated.isClosed {Λ : Set E} (h : IsRelativelySeparated Λ) :
    IsClosed Λ := by
  sorry

/-! ## Section 2.2 -/

variable (E) in
/-- Formula (4), corrected: `rel(Λ) ≤ C max(1, sep(Λ)^{-n})`. -/
theorem exists_rel_le_sep : ∃ C : ℝ≥0, ∀ Λ : Set E,
    (rel Λ : ℝ≥0∞) ≤ C * max 1 (sep Λ)⁻¹ ^ Module.finrank ℝ E := by
  sorry

/-- A separated set is relatively separated. -/
theorem IsSeparated.isRelativelySeparated {Λ : Set E} (h : IsSeparated Λ) :
    IsRelativelySeparated Λ := by
  sorry

/-- A relatively separated set is a finite union of separated sets. -/
theorem IsRelativelySeparated.exists_finite_union {Λ : Set E} (h : IsRelativelySeparated Λ) :
    ∃ (n : ℕ) (Λ' : Fin n → Set E), (∀ i, IsSeparated (Λ' i)) ∧ Λ = ⋃ i, Λ' i := by
  sorry

section Densities

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- A set `Λ` with at most `N` points in each unit ball has at most `N |S + B₁| / |B₁|` points
in `S`. -/
theorem encard_mul_volume_ball_le {Λ : Set E} {N : ℕ} (hN : rel Λ ≤ N) (S : Set E) :
    ((Λ ∩ S).encard : ℝ≥0∞) * volume (ball (0 : E) 1) ≤ N * volume (thickening 1 S) := by
  sorry

/-- `Λ` is relatively separated if and only if `D⁺(Λ) < ∞`. -/
theorem isRelativelySeparated_iff_upperDensity {Λ : Set E} :
    IsRelativelySeparated Λ ↔ upperDensity Λ < ∞ := by
  sorry

/-- `Λ` is relatively dense if and only if `D⁻(Λ) > 0`. -/
theorem isRelativelyDense_iff_lowerDensity {Λ : Set E} :
    IsRelativelyDense Λ ↔ 0 < lowerDensity Λ := by
  sorry

end Densities

/-! ## Weak convergence of sets (Section 4.1) -/

/-- **Lemma 4.1.** -/
theorem lemma4_1 {Λ : ℕ → Set E} {Γ : Set E} :
    WeakConv Λ Γ ↔ ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Γ ∩ ball 0 R ⊆ thickening ε (Λ n) ∧ Λ n ∩ ball 0 R ⊆ thickening ε Γ := by
  sorry

theorem weakConv_iff {Λ : ℕ → Set E} {Γ : Set E} : WeakConv Λ Γ ↔ Loc.WeakConv Λ Γ := by
  sorry

theorem mem_weakLimits_iff {Λ Γ : Set E} : Γ ∈ weakLimits Λ ↔ Loc.IsWeakLimitSet Λ Γ := by
  sorry

/-- **Lemma 4.2.** -/
theorem lemma4_2 {Λ Γ : ℕ → Set E} {Λ₀ Γ₀ : Set E} (hΛ : WeakConv Λ Λ₀) (hΓ : WeakConv Γ Γ₀)
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Λ n ∩ ball 0 R ⊆ thickening ε (Γ n)) :
    closure Λ₀ ⊆ closure Γ₀ := by
  sorry

theorem WeakConv.subseq {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {k : ℕ → ℕ}
    (hk : StrictMono k) : WeakConv (fun n ↦ Λ (k n)) Γ := by
  sorry

/-- A point of the weak limit is a limit of points of the sets. -/
theorem WeakConv.exists_tendsto {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {a : E}
    (ha : a ∈ Γ) : ∃ x : ℕ → E, (∀ᶠ n in atTop, x n ∈ Λ n) ∧ Tendsto x atTop (𝓝 a) := by
  sorry

/-! ## Weak limits of translates (Section 5) -/

/-- The weak limits of translates of a relatively separated set are relatively separated. -/
theorem rel_le_of_mem_weakLimits {Λ Γ : Set E} (hΓ : Γ ∈ weakLimits Λ) : rel Γ ≤ rel Λ := by
  sorry

theorem sep_le_of_mem_weakLimits {Λ Γ : Set E} (hΓ : Γ ∈ weakLimits Λ) : sep Λ ≤ sep Γ := by
  sorry

theorem hole_le_of_mem_weakLimits {Λ Γ : Set E} (hΓ : Γ ∈ weakLimits Λ) : hole Γ ≤ hole Λ := by
  sorry

/-- `Λ` is a weak limit of its translates. -/
theorem self_mem_weakLimits (Λ : Set E) : Λ ∈ weakLimits Λ := by
  sorry

/-- Every sequence of translates of a relatively separated set has a subsequence that converges
weakly to a relatively separated set. -/
theorem exists_subseq_weakConv_translate {Λ : Set E} (hΛ : IsRelativelySeparated Λ) (z : ℕ → E) :
    ∃ (k : ℕ → ℕ) (Γ : Set E), StrictMono k ∧ IsRelativelySeparated Γ ∧
      WeakConv (fun n ↦ (fun a ↦ a - z (k n)) '' Λ) Γ ∧ Γ ∈ weakLimits Λ := by
  sorry

/-- A lattice is separated. -/
theorem isSeparated_lattice (L : Submodule ℤ E) [DiscreteTopology L] :
    IsSeparated (L : Set E) := by
  sorry

/-- The weak limits of the translates of a lattice are its translates. -/
theorem weakLimits_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    weakLimits (L : Set E) = {Γ | ∃ z : E, Γ = (fun a ↦ a + z) '' (L : Set E)} := by
  sorry

end GaborDeformation
