/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Deformation
public import GaborDeformation.Frames
public import GaborDeformation.Riesz
public import GaborDeformation.Density

/-!
# Deformation of Gabor systems (Sections 1 and 7)

Theorems 7.1 and 7.2, the uniform bounds of Remark 7.3, Example 7.4, Theorem 1.1 and the non-uniform
Balian–Low theorem, Corollary 1.2.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- The uniform lower bound on `M^∞` of Remark 7.3. -/
theorem exists_uniform_lowerFrameBound (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsGaborFrame g Λ) {τ : ℕ → Phase d → Phase d}
    (hτ : IsLipschitzDeformation τ Λ) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ᶠ n in atTop, ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
      A * modNorm φ ∞ f ≤ ⨆ a : Λ, ‖modStft φ g f (τ n a)‖ₑ := by
  sorry

/-- **Remark 7.3**: the frame bounds of the deformed systems are uniform for large `n`. -/
theorem remark7_3 {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborFrame g Λ) {τ : ℕ → Phase d → Phase d} (hτ : IsLipschitzDeformation τ Λ) :
    ∃ A B : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ f : Rd d → ℂ, MemLp f 2 →
      ENNReal.ofReal A * eLpNorm f 2 ^ 2 ≤ ∑' a : Λ, ‖stft g f (τ n a)‖ₑ ^ 2 ∧
        ∑' a : Λ, ‖stft g f (τ n a)‖ₑ ^ 2 ≤ ENNReal.ofReal B * eLpNorm f 2 ^ 2 := by
  sorry

/-- **Theorem 7.1.** -/
theorem theorem7_1 {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborFrame g Λ) {τ : ℕ → Phase d → Phase d} (hτ : IsLipschitzDeformation τ Λ) :
    ∀ᶠ n in atTop, IsGaborFrame g (τ n '' Λ) := by
  sorry

/-- **Theorem 7.2.** -/
theorem theorem7_2 {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborRieszSequence g Λ) {τ : ℕ → Phase d → Phase d}
    (hτ : IsLipschitzDeformation τ Λ) :
    ∀ᶠ n in atTop, IsGaborRieszSequence g (τ n '' Λ) := by
  sorry

/-- **Theorem 1.1 (a).** -/
theorem theorem1_1a {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    {T : ℕ → Phase d → Phase d} (hT : ∀ n, Differentiable ℝ (T n))
    (hDT : Tendsto (fun n ↦ ⨆ z : Phase d,
      ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop (𝓝 0))
    (hΛ : IsGaborFrame g Λ) : ∀ᶠ n in atTop, IsGaborFrame g (T n '' Λ) := by
  sorry

/-- **Theorem 1.1 (b).** -/
theorem theorem1_1b {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    {T : ℕ → Phase d → Phase d} (hT : ∀ n, Differentiable ℝ (T n))
    (hDT : Tendsto (fun n ↦ ⨆ z : Phase d,
      ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop (𝓝 0))
    (hΛ : IsGaborRieszSequence g Λ) : ∀ᶠ n in atTop, IsGaborRieszSequence g (T n '' Λ) := by
  sorry

/-- **Corollary 1.2 (a)**, the Balian–Low theorem for non-uniform Gabor frames. -/
theorem corollary1_2a (hd : 1 ≤ d) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborFrame g Λ) : 1 < lowerDensity Λ := by
  sorry

/-- **Corollary 1.2 (b)**, the Balian–Low theorem for non-uniform Gabor Riesz sequences. -/
theorem corollary1_2b (hd : 1 ≤ d) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborRieszSequence g Λ) : upperDensity Λ < 1 := by
  sorry

/-! ## Example 7.4 -/

/-- The deformation of Example 7.4: the points of the annuli
`(1 + 1/n)^{2l+1} ≤ |z| < (1 + 1/n)^{2l+2}` are dilated by `1 + 1/n`, the others do not move. The
index is shifted, so that `n + 1` replaces `n`. -/
def annularMap (n : ℕ) (z : Phase d) : Phase d :=
  open scoped Classical in
  if ∃ l : ℕ, (1 + 1 / ((n : ℝ) + 1)) ^ (2 * l + 1) ≤ ‖z‖ ∧
      ‖z‖ < (1 + 1 / ((n : ℝ) + 1)) ^ (2 * l + 2) then
    (1 + 1 / ((n : ℝ) + 1)) • z
  else z

/-- **Example 7.4.** Each point moves less than under the dilation by `1 + 1/n`, but the deformed
set has arbitrarily large holes, its lower density is `0`, and it does not give a frame. -/
theorem example7_4 (hd : 1 ≤ d) (n : ℕ) (Λ : Set (Phase d)) :
    (∀ z : Phase d, ‖annularMap n z - z‖ ≤ ‖(1 + 1 / ((n : ℝ) + 1)) • z - z‖) ∧
      hole (annularMap n '' Λ) = ∞ ∧ lowerDensity (annularMap n '' Λ) = 0 ∧
      ∀ g : Rd d → ℂ, MemLp g 2 → ¬ IsGaborFrame g (annularMap n '' Λ) := by
  sorry

end GaborDeformation
