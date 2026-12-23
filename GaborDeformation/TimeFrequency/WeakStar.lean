/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Pairing

/-!
# Weak-star convergence and duality of modulation spaces (Section 2.4)

Lemma 2.1 (b) and (c), the weak-star compactness of bounded sequences, and the dualities
`(M¹)* = M^∞` and `(M⁰)* = M¹`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- Convergence in the topology `σ(M^∞, M¹)`. -/
def TendstoWeakStar (φ : 𝓢(Rd d, ℂ)) (fs : ℕ → 𝓢'(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) : Prop :=
  ∀ h : Rd d → ℂ, IsFeichtinger h →
    Tendsto (fun n ↦ modPairing φ (fs n) h) atTop (𝓝 (modPairing φ f h))

/-- Convergence in the topology `σ(M¹, M⁰)`. -/
def TendstoWeakStarOne (φ : 𝓢(Rd d, ℂ)) (fs : ℕ → 𝓢'(Rd d, ℂ)) (f : 𝓢'(Rd d, ℂ)) : Prop :=
  ∀ h : 𝓢'(Rd d, ℂ), MemModZero φ h →
    Tendsto (fun n ↦ distPairing φ (fs n) h) atTop (𝓝 (distPairing φ f h))

/-- **Lemma 2.1 (b).** -/
theorem lemma2_1b (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) (hg0 : ¬ g =ᵐ[volume] 0)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M)
    (hf : MemMod φ ∞ f) :
    TendstoWeakStar φ fs f ↔ ∀ K : Set (Phase d), IsCompact K →
      TendstoUniformlyOn (fun n ↦ modStft φ g (fs n)) (modStft φ g f) atTop K := by
  sorry

/-- **Lemma 2.1 (c).** -/
theorem lemma2_1c (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) (hg0 : ¬ g =ᵐ[volume] 0)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ 1 (fs n) ≤ M)
    (hf : MemMod φ 1 f) :
    TendstoWeakStarOne φ fs f ↔ ∀ K : Set (Phase d), IsCompact K →
      TendstoUniformlyOn (fun n ↦ modStft φ g (fs n)) (modStft φ g f) atTop K := by
  sorry

/-- The last statement of Lemma 2.1: if `f_n → f` in `σ(M^∞, M¹)` and `z_n → z`, then
`V_g f_n(z_n) → V_g f(z)`. -/
theorem TendstoWeakStar.tendsto_modStft (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M)
    (hf : MemMod φ ∞ f) (h : TendstoWeakStar φ fs f) {zs : ℕ → Phase d} {z : Phase d}
    (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun n ↦ modStft φ g (fs n) (zs n)) atTop (𝓝 (modStft φ g f z)) := by
  sorry

/-- Weak-star compactness: a sequence that is bounded in `M^p` has a subsequence whose transforms
converge uniformly on compact sets to the transform of a distribution with the same bound. -/
theorem exists_subseq_tendstoUniformlyOn (hφ : φ ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ p (fs n) ≤ M) :
    ∃ (k : ℕ → ℕ) (f : 𝓢'(Rd d, ℂ)), StrictMono k ∧ modNorm φ p f ≤ M ∧
      ∀ K : Set (Phase d), IsCompact K →
        TendstoUniformlyOn (fun n ↦ distStft φ (fs (k n))) (distStft φ f) atTop K := by
  sorry

/-- A bounded sequence of `M^∞` has a subsequence that converges in `σ(M^∞, M¹)`. -/
theorem exists_subseq_tendstoWeakStar (hφ : φ ≠ 0) {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0}
    (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M) :
    ∃ (k : ℕ → ℕ) (f : 𝓢'(Rd d, ℂ)), StrictMono k ∧ modNorm φ ∞ f ≤ M ∧
      TendstoWeakStar φ (fun n ↦ fs (k n)) f := by
  sorry

/-- A bounded sequence of `M¹` has a subsequence that converges in `σ(M¹, M⁰)`. -/
theorem exists_subseq_tendstoWeakStarOne (hφ : φ ≠ 0) {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0}
    (hfs : ∀ n, modNorm φ 1 (fs n) ≤ M) :
    ∃ (k : ℕ → ℕ) (f : 𝓢'(Rd d, ℂ)), StrictMono k ∧ modNorm φ 1 f ≤ M ∧
      TendstoWeakStarOne φ (fun n ↦ fs (k n)) f := by
  sorry

/-- **The duality `(M¹)* = M^∞`**: the bounded conjugate-linear functionals on `M¹` are the maps
`h ↦ ⟨f, h⟩` for a unique `f ∈ M^∞`. -/
theorem existsUnique_modPairing_eq (hφ : φ ≠ 0) (l : (Rd d → ℂ) → ℂ)
    (hadd : ∀ h k, IsFeichtinger h → IsFeichtinger k → l (h + k) = l h + l k)
    (hsmul : ∀ (c : ℂ) (h), IsFeichtinger h → l (c • h) = conj c * l h)
    {C : ℝ≥0} (hC : ∀ h, IsFeichtinger h → ‖l h‖ₑ ≤ C * eLpNorm (stft φ h) 1) :
    ∃! f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f ∧ ∀ h, IsFeichtinger h → l h = modPairing φ f h := by
  sorry

/-- **The duality `(M⁰)* = M¹`**: the bounded conjugate-linear functionals on `M⁰` are the maps
`h ↦ ⟨f, h⟩` for a unique `f ∈ M¹`. -/
theorem existsUnique_distPairing_eq (hφ : φ ≠ 0) (l : 𝓢'(Rd d, ℂ) → ℂ)
    (hadd : ∀ h k, MemModZero φ h → MemModZero φ k → l (h + k) = l h + l k)
    (hsmul : ∀ (c : ℂ) (h), MemModZero φ h → l (c • h) = conj c * l h)
    {C : ℝ≥0} (hC : ∀ h, MemModZero φ h → ‖l h‖ₑ ≤ C * modNorm φ ∞ h) :
    ∃! f : 𝓢'(Rd d, ℂ), MemMod φ 1 f ∧ ∀ h, MemModZero φ h → l h = distPairing φ f h := by
  sorry

end GaborDeformation
