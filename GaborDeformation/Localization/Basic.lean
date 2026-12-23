/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Defs

/-!
# Localization theory: definitions in the form of MR4019089

The folder `Localization` is copied, with changes of names only, from the formalization of
K. Gröchenig, A. Haimi, J. Ortega-Cerdà, J. L. Romero, *Strict density inequalities for sampling and
interpolation in weighted spaces of holomorphic functions* (MR4019089, repository
`joaquimortega/MR4019089`, folder `StrictDensity/Abstract`); see `VENDORED.md`. The definitions of
this file are quantified forms of those of `GaborDeformation.Defs`; `GaborDeformation.Sets` relates
them.
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace GaborDeformation.Loc

section Sets

variable {E : Type*} [NormedAddCommGroup E]

/-- `Λ` is relatively separated: `rel(Λ) = sup_x #(Λ ∩ B₁(x)) < ∞`. -/
def IsRelativelySeparated (Λ : Set E) : Prop :=
  ∃ N : ℕ, ∀ x : E, (Λ ∩ ball x 1).encard ≤ N

/-- `Λ` is separated: the distances between different points have a positive lower bound. -/
def IsSeparated (Λ : Set E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b

/-- `Λ` is relatively dense: the balls of some radius `R` centred at `Λ` cover the space. -/
def IsRelativelyDense (Λ : Set E) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ x : E, ∃ a ∈ Λ, dist x a < R

/-- Weak convergence `Λ_j → Γ` of sets. -/
def WeakConv (Λ : ℕ → Set E) (Γ : Set E) : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop,
    Γ ∩ ball 0 R ⊆ thickening ε (Λ j) ∧ Λ j ∩ ball 0 R ⊆ thickening ε Γ

/-- `Γ ∈ W(Λ)`: `Γ` is a weak limit of translates of `Λ`. -/
def IsWeakLimitSet (Λ Γ : Set E) : Prop :=
  ∃ x : ℕ → E, WeakConv (fun j ↦ (fun a ↦ a + x j) '' Λ) Γ

/-- The maps `τ_j` define a Lipschitz deformation `Λ_j = τ_j(Λ)` of `Λ`. -/
structure IsLipschitzDeformation (τ : ℕ → E → E) (Λ : Set E) : Prop where
  tendsto : ∀ a ∈ Λ, Tendsto (fun j ↦ τ j a) atTop (𝓝 a)
  local_isometry : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ,
    ‖a - b‖ ≤ R → ‖(τ j a - τ j b) - (a - b)‖ ≤ ε
  proper : ∀ R : ℝ, 0 < R → ∃ R' : ℝ, 0 < R' ∧ ∀ᶠ j in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ,
    ‖τ j a - τ j b‖ ≤ R → ‖a - b‖ ≤ R'

end Sets

section Amalgam

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- The norm `∫ sup_{B₁(x)} Θ dx` of the amalgam space `W(L^∞, L¹)`. -/
def amalgamNorm (Θ : E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, ⨆ y ∈ ball x 1, Θ y

end Amalgam

end GaborDeformation.Loc
