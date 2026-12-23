/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Sets

/-!
# Amalgam spaces, measures and compactness (Sections 2.3 and 4.2)

Formulas (6) and (18), Lemmas 4.3 to 4.6, and the compactness of bounded sequences of discrete
measures.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-! ## Section 2.3 -/

/-- For continuous functions the essential suprema in the amalgam norm are suprema. -/
theorem amalgamENorm_eq_amalgamSupNorm {F : Type*} [NormedAddCommGroup F] {f : E → F}
    (hf : Continuous f) : amalgamENorm f = amalgamSupNorm f := by
  sorry

variable (E) in
/-- **Formula (6)**, the sampling inequality in `W(C₀, L¹)`. -/
theorem exists_tsum_le_amalgamENorm : ∃ C : ℝ≥0, ∀ (f : E → ℂ) (Λ : Set E), Continuous f →
    ∑' a : Λ, ‖f a‖ₑ ≤ C * rel Λ * amalgamENorm f := by
  sorry

/-! ## Section 4.2 -/

/-- A continuous function with compact support is a test function. -/
theorem isAmalgamTest_of_hasCompactSupport {f : E → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) : IsAmalgamTest f := by
  sorry

/-- A test function is integrable for the positive measures with `sup_x μ(B₁(x)) < ∞`. -/
theorem IsAmalgamTest.integrable {f : E → ℂ} (hf : IsAmalgamTest f) {μ : Measure E}
    (hμ : ⨆ x, μ (ball x 1) < ∞) : Integrable f μ := by
  sorry

/-- **Lemma 4.3.** -/
theorem lemma4_3 {μs : ℕ → AmalgamMeasure E} {μ : AmalgamMeasure E} (h : TendstoAmalgam μs μ)
    {Λ : ℕ → Set E} {Γ : Set E} (hsupp : ∀ n, (μs n).support ⊆ Λ n) (hΛ : WeakConv Λ Γ) :
    μ.support ⊆ closure Γ := by
  sorry

/-- **Lemma 4.4.** -/
theorem lemma4_4 {μs : ℕ → Measure E} {μ : Measure E} (hμs : ∀ n, ⨆ x, μs n (ball x 1) < ∞)
    (hμ : ⨆ x, μ (ball x 1) < ∞) (hnat : ∀ n, IsNaturalValued (μs n))
    (h : TendstoAmalgamPos μs μ) : WeakConv (fun n ↦ (μs n).support) μ.support := by
  sorry

/-- The limit of natural-valued measures is natural-valued. -/
theorem isNaturalValued_of_tendsto {μs : ℕ → Measure E} {μ : Measure E}
    (hμs : ∀ n, ⨆ x, μs n (ball x 1) < ∞) (hμ : ⨆ x, μ (ball x 1) < ∞)
    (hnat : ∀ n, IsNaturalValued (μs n)) (h : TendstoAmalgamPos μs μ) : IsNaturalValued μ := by
  sorry

/-- **Formula (18)**: `‖Ш_Λ‖ = rel(Λ)`. In particular `Λ` is relatively separated if and only if
`Ш_Λ ∈ W(M, L^∞)`. -/
theorem iSup_shah_ball (Λ : Set E) : ⨆ x, shah Λ (ball x 1) = rel Λ := by
  sorry

/-- For uniformly separated sets, weak convergence of the sets is convergence of the measures; the
limit set is then relatively separated, and so closed. -/
theorem weakConv_iff_tendsto_shah {Λ : ℕ → Set E} {Γ : Set E} (hΛ : 0 < ⨅ n, sep (Λ n)) :
    WeakConv Λ Γ ↔ IsRelativelySeparated Γ ∧ TendstoAmalgamPos (fun n ↦ shah (Λ n)) (shah Γ) := by
  sorry

/-- **Lemma 4.5 (a).** -/
theorem lemma4_5a {Λ : ℕ → Set E} (hΛ : ∀ n, IsRelativelySeparated (Λ n)) {μ : Measure E}
    (hμ : ⨆ x, μ (ball x 1) < ∞) (h : TendstoAmalgamPos (fun n ↦ shah (Λ n)) μ) :
    ⨆ n, rel (Λ n) < ⊤ ∧ WeakConv Λ μ.support := by
  sorry

/-- **Lemma 4.5 (b).** -/
theorem lemma4_5b {Λ : ℕ → Set E} (h : limsup (fun n ↦ rel (Λ n)) atTop < ⊤) :
    ∃ (k : ℕ → ℕ) (Γ : Set E), StrictMono k ∧ IsRelativelySeparated Γ ∧
      WeakConv (fun n ↦ Λ (k n)) Γ := by
  sorry

/-- **Lemma 4.5 (c).** In the paper the limit is relatively separated and in particular closed. -/
theorem lemma4_5c {Λ : ℕ → Set E} (h : limsup (fun n ↦ rel (Λ n)) atTop < ⊤) {Γ : Set E}
    (hΓ : WeakConv Λ Γ) : IsRelativelySeparated Γ ∧ IsClosed Γ := by
  sorry

/-- **Lemma 4.6.** The measure `μ = ∑_{a ∈ Λ} c_a δ_a` for a relatively separated set `Λ` and a
bounded sequence `c`: its total variation is `‖c‖₁`, and its norm in `W(M, L^∞)` is comparable with
`‖c‖_∞`. -/
theorem lemma4_6 {Λ : Set E} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞) :
    ∃ μ : AmalgamMeasure E, μ.support ⊆ Λ ∧
      (∀ f : E → ℂ, IsAmalgamTest f → HasSum (fun a : Λ ↦ c a * f a) (μ.integral f)) ∧
      μ.variation univ = lpNorm 1 c ∧ lpNorm ∞ c ≤ μ.norm ∧ μ.norm ≤ rel Λ * lpNorm ∞ c := by
  sorry

/-- Compactness of bounded sequences of discrete measures: if `Λ_n → Γ` weakly, the sets are
uniformly relatively separated and the coefficients `c^n` on `Λ_n` are uniformly bounded, then a
subsequence of the measures `∑ c^n_a δ_a` converges to a measure `∑_{b ∈ Γ} c_b δ_b`. The norms in
`ℓ¹` do not increase. -/
theorem exists_subseq_tendsto_discrete {Λ : ℕ → Set E} {Γ : Set E} (hΛ : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ n, rel (Λ n) ≤ N) {c : (n : ℕ) → Λ n → ℂ} {M : ℝ≥0}
    (hc : ∀ n, lpNorm ∞ (c n) ≤ M) :
    ∃ (k : ℕ → ℕ) (c₀ : Γ → ℂ), StrictMono k ∧ lpNorm ∞ c₀ < ∞ ∧
      (∀ f : E → ℂ, IsAmalgamTest f →
        Tendsto (fun n ↦ ∑' a : Λ (k n), c (k n) a * f a) atTop (𝓝 (∑' b : Γ, c₀ b * f b))) ∧
      ∀ S : ℝ≥0, (∀ n, lpNorm 1 (c n) ≤ S) → lpNorm 1 c₀ ≤ S := by
  sorry

end GaborDeformation
