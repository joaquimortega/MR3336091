/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Pairing
public import GaborDeformation.Localization.Series

/-!
# Analysis and synthesis operators (Section 2.5)

The bounds of the analysis and synthesis operators are proved for families of functions whose
transforms are localized near finitely many relatively separated families of points
(`IsLocalizedFamily`). This includes Gabor systems, time–frequency molecules and Wilson bases. The
constants depend only on the envelope and on the relative separation.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- The transforms of the functions `F j` are bounded by a sum of shifts of the envelope `Φ` to the
points `y s j`, `s ∈ S`, and each family `y s` is relatively separated. -/
structure IsLocalizedFamily (φ : 𝓢(Rd d, ℂ)) (Φ : Phase d → ℝ≥0∞) (N : ℕ) {S J : Type}
    [Fintype S] (y : S → J → Phase d) (F : J → Rd d → ℂ) : Prop where
  memLp : ∀ j, MemLp (F j) 2
  relSep : ∀ s, Loc.IsRelSep N (y s)
  norm_lt_top : Loc.amalgamNorm Φ < ∞
  le : ∀ j z, ‖stft φ (F j) z‖ₑ ≤ ∑ s, Φ (z - y s j)

section Localized

variable {Φ : Phase d → ℝ≥0∞} {N : ℕ} {S J : Type} [Fintype S] {y : S → J → Phase d}
  {F : J → Rd d → ℂ}

theorem IsLocalizedFamily.isFeichtinger (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F) (j : J) :
    IsFeichtinger (F j) := by
  sorry

/-- The analysis operator of a localized family is bounded from `M^p` to `ℓ^p`. -/
theorem exists_lpNorm_modPairing_le (hφ : φ ≠ 0) (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ) (S : Type)
    [Fintype S] : ∃ C : ℝ≥0, ∀ {J : Type} {y : S → J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N y F → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ),
        lpNorm p (fun j ↦ modPairing φ f (F j)) ≤ C * modNorm φ p f := by
  sorry

/-- The synthesis with bounded coefficients converges. -/
theorem IsLocalizedFamily.exists_isSynthesis (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) : ∃ f : 𝓢'(Rd d, ℂ), IsSynthesis F c f := by
  sorry

theorem IsSynthesis.eq_synthesis {F : J → Rd d → ℂ} {c : J → ℂ} {f : 𝓢'(Rd d, ℂ)}
    (hf : IsSynthesis F c f) : synthesis F c = f := by
  sorry

theorem IsLocalizedFamily.isSynthesis (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) : IsSynthesis F c (synthesis F c) := by
  sorry

/-- The transform of a synthesis, for a Schwartz window. -/
theorem IsLocalizedFamily.hasSum_distStft (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) (z : Phase d) :
    HasSum (fun j ↦ c j * stft φ (F j) z) (distStft φ (synthesis F c) z) := by
  sorry

/-- The synthesis operator of a localized family is bounded from `ℓ^p` to `M^p`. -/
theorem exists_modNorm_synthesis_le (hφ : φ ≠ 0) (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ) (S : Type)
    [Fintype S] : ∃ C : ℝ≥0, ∀ {J : Type} {y : S → J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N y F → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : J → ℂ,
        lpNorm p c < ∞ → modNorm φ p (synthesis F c) ≤ C * lpNorm p c := by
  sorry

/-- The synthesis operator is the adjoint of the analysis operator:
`⟨∑ c_j F_j, h⟩ = ∑ c_j ⟨F_j, h⟩` for `h ∈ M¹`. -/
theorem IsLocalizedFamily.hasSum_modPairing (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    HasSum (fun j ↦ c j * ∫ t, F j t * conj (h t)) (modPairing φ (synthesis F c) h) := by
  sorry

/-- The synthesis operator is additive on bounded sequences. -/
theorem IsLocalizedFamily.synthesis_sub (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c c' : J → ℂ} (hc : lpNorm ∞ c < ∞) (hc' : lpNorm ∞ c' < ∞) :
    synthesis F (c - c') = synthesis F c - synthesis F c' := by
  sorry

/-- The synthesis operator is homogeneous on bounded sequences. -/
theorem IsLocalizedFamily.synthesis_smul (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F) (a : ℂ)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) : synthesis F (a • c) = a • synthesis F c := by
  sorry

/-- For `c ∈ ℓ²` the synthesis is the limit in `L²` of the finite sums. -/
theorem IsLocalizedFamily.exists_synthesis_eq_lp (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm 2 c < ∞) :
    ∃ h : Rd d → ℂ, MemLp h 2 ∧ IsRepresentedBy (synthesis F c) h ∧
      Tendsto (fun s : Finset J ↦ eLpNorm (fun t ↦ h t - ∑ j ∈ s, c j * F j t) 2) atTop
        (𝓝 0) := by
  sorry

end Localized

/-! ## Gabor systems -/

/-- **Remark 3.1.** A Gabor system with a window in `M¹` and a relatively separated family of
points, possibly with repetitions, is a localized family, with an envelope that depends only on the
window. -/
theorem exists_isLocalizedFamily_gabor (φ : 𝓢(Rd d, ℂ)) {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    ∃ Φ : Phase d → ℝ≥0∞, Loc.amalgamNorm Φ < ∞ ∧ ∀ {J : Type} (y : J → Phase d) (N : ℕ),
      Loc.IsRelSep N y →
        IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) fun j ↦ tfShift (y j) g := by
  sorry

/-- The bound of the analysis operator, uniform in `p`, with the norm of the window in `M¹`. -/
theorem exists_lpNorm_analysisOp_le (hφ : φ ≠ 0) :
    ∃ C : ℝ≥0, ∀ (g : Rd d → ℂ) (p : ℝ≥0∞) (Λ : Set (Phase d)) (f : 𝓢'(Rd d, ℂ)),
      IsFeichtinger g → 1 ≤ p → IsRelativelySeparated Λ →
        lpNorm p (analysisOp φ g Λ f) ≤ C * rel Λ * eLpNorm (stft φ g) 1 * modNorm φ p f := by
  sorry

/-- The bound of the synthesis operator, uniform in `p`, with the norm of the window in `M¹`. -/
theorem exists_modNorm_synthesisOp_le (hφ : φ ≠ 0) :
    ∃ C : ℝ≥0, ∀ (g : Rd d → ℂ) (p : ℝ≥0∞) (Λ : Set (Phase d)) (c : Λ → ℂ),
      IsFeichtinger g → 1 ≤ p → IsRelativelySeparated Λ → lpNorm p c < ∞ →
        modNorm φ p (synthesisOp g Λ c) ≤ C * rel Λ * eLpNorm (stft φ g) 1 * lpNorm p c := by
  sorry

/-- The transform of a synthesis: `V_g (∑ c_λ π(λ) g)(z) = ∑ c_λ V_g g`-shifts. -/
theorem hasSum_modStft_synthesisOp (hφ : φ ≠ 0) {g h : Rd d → ℂ} (hg : IsFeichtinger g)
    (hh : IsFeichtinger h) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ}
    (hc : lpNorm ∞ c < ∞) (z : Phase d) :
    HasSum (fun a : Λ ↦ c a * stft h (tfShift (a : Phase d) g) z)
      (modStft φ h (synthesisOp g Λ c) z) := by
  sorry

/-- The twisted shift `κ(z) : ℓ^∞(Λ) → ℓ^∞(Λ + z)`,
`(κ(z) c)_{λ + z} = e^{-2πi x·λ_2} c_λ`. -/
def twist (z : Phase d) {Λ : Set (Phase d)} (c : Λ → ℂ) : ((fun a ↦ a + z) '' Λ) → ℂ := fun b ↦
  Complex.exp (-(2 * Real.pi * Complex.I * (⟪((b : Phase d) - z).freq, z.pos⟫ : ℝ))) *
    c ⟨b - z, by obtain ⟨-, a, ha, rfl⟩ := b; simpa using ha⟩

/-- **The covariance property (12)** of the synthesis operator. -/
theorem distShift_synthesisOp {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞)
    (z : Phase d) :
    distShift z (synthesisOp g Λ c) = synthesisOp g ((fun a ↦ a + z) '' Λ) (twist z c) := by
  sorry

theorem lpNorm_twist (p : ℝ≥0∞) (z : Phase d) {Λ : Set (Phase d)} (c : Λ → ℂ) :
    lpNorm p (twist z c) = lpNorm p c := by
  sorry

/-- **The covariance property (12)** of the analysis operator, corrected:
`C_{g,Λ} π(-z) = κ(-z) C_{g,Λ+z}`. -/
theorem modStft_distShift_neg (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z a : Phase d) :
    modStft φ g (distShift (-z) f) a =
      Complex.exp (2 * Real.pi * Complex.I * (⟪(a + z).freq, z.pos⟫ : ℝ)) *
        modStft φ g f (a + z) := by
  sorry

end GaborDeformation
