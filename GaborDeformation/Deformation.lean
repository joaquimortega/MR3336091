/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Measures

/-!
# Lipschitz deformations of sets (Section 6)

Examples 6.2 and 6.3, Lemma 6.4 with Remarks 6.5 and 6.6, Lemmas 6.7 and 6.8.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Elementary facts and examples -/

/-- Lipschitz convergence implies weak convergence. -/
theorem IsLipschitzDeformation.weakConv {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) : WeakConv (fun n ↦ τ n '' Λ) Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem IsLipschitzDeformation.subseq {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) {k : ℕ → ℕ} (hk : StrictMono k) :
    IsLipschitzDeformation (fun n ↦ τ (k n)) Λ := by
  sorry

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Example 6.2** (jitter error). -/
theorem example6_2 {τ : ℕ → E → E} {Λ : Set E}
    (h : Tendsto (fun n ↦ ⨆ a ∈ Λ, ‖τ n a - a‖ₑ) atTop (𝓝 0)) : IsLipschitzDeformation τ Λ := by
  sorry

/-- **Example 6.3** (linear deformations): if `A_n → A` are invertible, then the maps `A_n A⁻¹`
define a Lipschitz deformation of every set. -/
theorem example6_3 {A : ℕ → E ≃L[ℝ] E} {A₀ : E ≃L[ℝ] E}
    (h : Tendsto (fun n ↦ (A n : E →L[ℝ] E)) atTop (𝓝 (A₀ : E →L[ℝ] E))) (Λ : Set E) :
    IsLipschitzDeformation (fun n x ↦ A n (A₀.symm x)) Λ := by
  sorry

/-- A sequence of maps with `T_n(0) = 0` that satisfies (23) for `|x - y| ≤ 1` is a Lipschitz
deformation of every set. -/
theorem isLipschitzDeformation_of_enorm_sub_le {T : ℕ → E → E} (h0 : ∀ n, T n 0 = 0)
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n x y, ‖x - y‖ ≤ 1 → ‖(T n x - T n y) - (x - y)‖ₑ ≤ ε n) (Λ : Set E) :
    IsLipschitzDeformation T Λ := by
  sorry

/-! ## Differentiable deformations -/

/-- **Morrey's inequality** for weak derivatives, on balls of radius `1`. -/
theorem exists_enorm_sub_le_of_hasWeakDeriv {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, ∀ (T : Rd n → Rd n) (D : Rd n → Rd n →L[ℝ] Rd n), Continuous T →
      HasWeakDeriv T D → ∀ x y : Rd n, ‖x - y‖ ≤ 1 →
        ‖T x - T y‖ₑ ≤ C * eLpNorm D p (volume.restrict (ball x 2)) := by
  sorry

/-- **Lemma 6.4** under the weaker hypothesis of **Remark 6.6**: the derivatives converge to the
identity in `L^p`, uniformly on the balls of radius `R`, for every `R`. -/
theorem remark6_6 {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) {T : ℕ → Rd n → Rd n}
    {D : ℕ → Rd n → Rd n →L[ℝ] Rd n} (hT : ∀ k, Continuous (T k))
    (hD : ∀ k, HasWeakDeriv (T k) (D k)) (h0 : ∀ k, T k 0 = 0)
    (h : ∀ R : ℝ, 0 < R → Tendsto (fun k ↦ ⨆ y : Rd n,
      eLpNorm (fun x ↦ D k x - ContinuousLinearMap.id ℝ (Rd n)) p (volume.restrict (ball y R)))
        atTop (𝓝 0)) (Λ : Set (Rd n)) :
    IsLipschitzDeformation T Λ := by
  sorry

/-- **Lemma 6.4.** -/
theorem lemma6_4 {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) {T : ℕ → Rd n → Rd n}
    {D : ℕ → Rd n → Rd n →L[ℝ] Rd n} (hT : ∀ k, Continuous (T k))
    (hD : ∀ k, HasWeakDeriv (T k) (D k)) (h0 : ∀ k, T k 0 = 0)
    (h : Tendsto (fun k ↦ eLpNorm (fun x ↦ D k x - ContinuousLinearMap.id ℝ (Rd n)) p) atTop
      (𝓝 0)) (Λ : Set (Rd n)) :
    IsLipschitzDeformation T Λ := by
  sorry

/-- **Remark 6.5.** -/
theorem remark6_5 {T : ℕ → E → E} (hT : ∀ n, Differentiable ℝ (T n)) (h0 : ∀ n, T n 0 = 0)
    (h : Tendsto (fun n ↦ ⨆ z : E, ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ E‖ₑ) atTop
      (𝓝 0)) (Λ : Set E) :
    IsLipschitzDeformation T Λ := by
  sorry

/-! ## Properties of Lipschitz deformations -/

/-- **Lemma 6.7 (a).** -/
theorem lemma6_7a {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hΛ : IsSeparated Λ) : 0 < liminf (fun n ↦ sep (τ n '' Λ)) atTop := by
  sorry

/-- For a separated set the maps `τ_n` are one-to-one on `Λ` for large `n`. -/
theorem IsLipschitzDeformation.eventually_injOn {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) (hΛ : IsSeparated Λ) : ∀ᶠ n in atTop, InjOn (τ n) Λ := by
  sorry

/-- **Lemma 6.7 (b).** -/
theorem lemma6_7b {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hΛ : IsRelativelySeparated Λ) : limsup (fun n ↦ rel (τ n '' Λ)) atTop < ⊤ := by
  sorry

/-- Lemma 6.7 (b) with multiplicities: the families `(τ_n(a))_{a ∈ Λ}` are uniformly relatively
separated. -/
theorem IsLipschitzDeformation.exists_isRelSep {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) (hΛ : IsRelativelySeparated Λ) :
    ∃ N : ℕ, ∀ᶠ n in atTop, Loc.IsRelSep N fun a : Λ ↦ τ n a := by
  sorry

/-- **Lemma 6.7 (c).** The paper assumes that `Λ` is relatively
separated; this is not needed. -/
theorem lemma6_7c {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hρ : IsRelativelyDense Λ) :
    limsup (fun n ↦ hole (τ n '' Λ)) atTop < ∞ := by
  sorry

/-- **Lemma 6.8 (a).** The paper assumes that `Λ` is relatively
separated; this is not needed. -/
theorem lemma6_8a {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    {Γ : Set E} {a : ℕ → E} (ha : ∀ n, a n ∈ Λ)
    (hΓ : WeakConv (fun n ↦ (fun b ↦ b - τ n (a n)) '' (τ n '' Λ)) Γ) : Γ ∈ weakLimits Λ := by
  sorry

/-- **Lemma 6.8 (b).** The paper assumes that `Λ` is relatively
separated; this is not needed. -/
theorem lemma6_8b {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hρ : IsRelativelyDense Λ) {Γ : Set E} {z : ℕ → E}
    (hΓ : WeakConv (fun n ↦ (fun b ↦ b - z n) '' (τ n '' Λ)) Γ) : Γ ∈ weakLimits Λ := by
  sorry

end GaborDeformation
