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

## Implementation notes

* The row and column bounds of the Schur test are linear in the amalgam norm of the envelope; this
  gives the factor `‖g‖_{M¹}` in the bounds for Gabor systems.
* `exists_synthesis_eq_lp` shows that the family `(c_j F_j)_j` is summable in `L²`.
* NOTEBOOK: in the second identity of (12) the printed prefactors `e^{±2πi x ξ}` do not agree;
  see `modStft_distShift_neg`.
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

section Helpers

/-! ### Auxiliary bounds -/

/-- Row and column bounds for the local suprema of an envelope at a relatively separated family,
linear in the amalgam norm of the envelope. -/
private lemma exists_sup1_le_norm (d : ℕ) : ∃ A : ℝ≥0, ∀ (Φ : Phase d → ℝ≥0∞) (N : ℕ)
    {J : Type} (y : J → Phase d), Loc.IsRelSep N y →
    (∀ x, ∑' j, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ) ∧
      ∀ j, ∫⁻ x, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ := by
  obtain ⟨C₁, hC₁⟩ := Loc.exists_tsum_le (Phase d)
  obtain ⟨C₂, hC₂⟩ := Loc.exists_amalgamNorm_sup1_le (Phase d)
  refine ⟨C₁ * C₂, fun Φ N J y hy ↦ ⟨fun x ↦ ?_, fun j ↦ ?_⟩⟩
  · have h := hC₁ (fun t ↦ Loc.sup1 Φ (-t)) N y hy x
    simp only [neg_sub] at h
    rw [Loc.amalgamNorm_comp_neg] at h
    refine h.trans ((mul_le_mul' le_rfl (hC₂ Φ)).trans ?_)
    calc (C₁ : ℝ≥0∞) * N * (C₂ * Loc.amalgamNorm Φ)
        = ((C₁ * C₂ : ℝ≥0) * N) * Loc.amalgamNorm Φ := by push_cast; ring
      _ ≤ _ := mul_le_mul' le_self_add le_rfl
  · rw [lintegral_sub_right_eq_self (Loc.sup1 Φ) (y j), ← Loc.amalgamNorm_eq]
    exact le_mul_of_one_le_left' le_add_self

/-- The `ℓ^p` norm of the zero sequence. -/
private lemma lpE_zero {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) :
    Loc.lpE p (fun _ : ι ↦ 0) = 0 := by
  unfold Loc.lpE
  split_ifs with h
  · simp
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' h
    simp [hq]

/-- A constant factor goes out of the `ℓ^p` norm. -/
private lemma lpE_const_mul_le {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℝ≥0∞)
    (g : ι → ℝ≥0∞) : Loc.lpE p (fun i ↦ a * g i) ≤ a * Loc.lpE p g := by
  unfold Loc.lpE
  split_ifs with h
  · rw [ENNReal.mul_iSup]
  · have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' h
    simp only [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

/-- The triangle inequality in `ℓ^p` for a finite sum. -/
private lemma lpE_sum_le {ι κ : Type*} [Countable ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset κ)
    (g : κ → ι → ℝ≥0∞) : Loc.lpE p (fun i ↦ ∑ k ∈ s, g k i) ≤ ∑ k ∈ s, Loc.lpE p (g k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lpE_zero hp]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (Loc.lpE_add_le hp _ _).trans (add_le_add le_rfl ih)

/-- A nonzero Schwartz function has a nonzero norm in `L²`. -/
theorem eLpNorm_two_schwartz_ne_zero (hφ : φ ≠ 0) : eLpNorm φ 2 ≠ 0 := fun h ↦ by
  have h0 := (eLpNorm_eq_zero_iff two_ne_zero).1 h
  exact hφ (DFunLike.coe_injective
    ((Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).1 h0))

/-- The square of the norm of `ℓ²`. -/
theorem lpNorm_two_sq {ι : Type*} (c : ι → ℂ) : lpNorm 2 c ^ 2 = ∑' i, ‖c i‖ₑ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [lpNorm, ite_eq_right ENNReal.ofNat_ne_top, h2, one_div,
    ENNReal.rpow_inv_natCast_pow two_ne_zero]
  simp only [ENNReal.rpow_natCast]

/-- The norm of `ℓ²` is the square root of the sum of the squares. -/
theorem lpNorm_two {ι : Type*} (c : ι → ℂ) :
    lpNorm 2 c = (∑' i, ‖c i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← lpNorm_two_sq, one_div]
  exact (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm

/-- A term of a sequence is bounded by the norm of `ℓ^∞`. -/
private lemma eNorm_le_lpNorm_top {ι : Type*} (c : ι → ℂ) (i : ι) : ‖c i‖ₑ ≤ lpNorm ∞ c :=
  (Loc.le_lpE le_top _ i).trans_eq (Loc.lpNorm_eq_lpE _ _).symm

/-- Moyal's identity for the window `φ` in both factors. -/
private lemma integral_stft_window {F h : Rd d → ℂ} (hF : MemLp F 2) (hh : MemLp h 2) :
    ∫ z, stft φ F z * conj (stft φ h z) =
      (∫ t, F t * conj (h t)) * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) := by
  have hφ2 := φ.memLp 2 two_ne_zero volume
  rw [integral_stft_mul_conj_stft hφ2 hF hφ2 hh, integral_mul_conj_self (⇑φ)]

end Helpers

section Localized

variable {Φ : Phase d → ℝ≥0∞} {N : ℕ} {S J : Type} [Fintype S] {y : S → J → Phase d}
  {F : J → Rd d → ℂ}

/-- The majorant of the transforms of a localized family, with local suprema to make it
measurable. -/
private def kern (Φ : Phase d → ℝ≥0∞) (y : S → J → Phase d) (j : J) (z : Phase d) : ℝ≥0∞ :=
  ∑ s, Loc.sup1 Φ (z - y s j)

/-- The majorant is measurable. -/
private lemma measurable_kern (j : J) : Measurable (kern Φ y j) :=
  Finset.measurable_sum _ fun s _ ↦ (Loc.measurable_sup1 Φ).comp (measurable_sub_const (y s j))

/-- The transforms are bounded by the majorant. -/
private lemma IsLocalizedFamily.le_kern (hF : IsLocalizedFamily φ Φ N y F) (j : J)
    (z : Phase d) : ‖stft φ (F j) z‖ₑ ≤ kern Φ y j z :=
  (hF.le j z).trans (Finset.sum_le_sum fun _ _ ↦ Loc.le_sup1 _ _)

/-- The transforms of a localized family are continuous. -/
private lemma IsLocalizedFamily.continuous_stft (hF : IsLocalizedFamily φ Φ N y F) (j : J) :
    Continuous (stft φ (F j)) :=
  GaborDeformation.continuous_stft (φ.memLp 2 two_ne_zero volume) (hF.memLp j)

/-- The index set is countable, unless the sum of envelopes is empty. -/
private lemma IsLocalizedFamily.countable_or (hF : IsLocalizedFamily φ Φ N y F) :
    Countable J ∨ IsEmpty S := by
  rcases isEmpty_or_nonempty S with h | ⟨⟨s⟩⟩
  · exact Or.inr h
  · exact Or.inl (hF.relSep s).countable

/-- The sum of the majorants over the family is bounded, uniformly in the point. -/
private lemma tsum_kern_le {A : ℝ≥0}
    (hA : ∀ (N : ℕ) {J : Type} (y : J → Phase d), Loc.IsRelSep N y →
      ∀ x, ∑' j, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ)
    (hy : ∀ s, Loc.IsRelSep N (y s)) (z : Phase d) :
    ∑' j, kern Φ y j z ≤ Fintype.card S * ((A * N + 1) * Loc.amalgamNorm Φ) := by
  unfold kern
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine (Finset.sum_le_sum fun s _ ↦ hA N (y s) (hy s) z).trans_eq ?_
  simp

/-- The constant of the bounds of Schur type is finite. -/
private lemma schurConst_ne_top {Φ : Phase d → ℝ≥0∞} (hΦ : Loc.amalgamNorm Φ < ∞)
    (S : Type) [Fintype S] (A : ℝ≥0) (N : ℕ) :
    (Fintype.card S : ℝ≥0∞) * ((A * N + 1) * Loc.amalgamNorm Φ) ≠ ∞ := by
  have := hΦ.ne
  finiteness

/-- The integrals of the majorant against a function add up to a multiple of its integral. -/
private lemma IsLocalizedFamily.exists_tsum_lintegral_le (hF : IsLocalizedFamily φ Φ N y F) :
    ∃ B : ℝ≥0∞, B ≠ ∞ ∧ ∀ D : Phase d → ℝ≥0∞, Measurable D →
      ∑' j, ∫⁻ z, kern Φ y j z * D z ≤ B * ∫⁻ z, D z := by
  obtain ⟨A, hA⟩ := exists_sup1_le_norm d
  refine ⟨_, schurConst_ne_top hF.norm_lt_top S A N, fun D hD ↦ ?_⟩
  rcases hF.countable_or with hJ | hS
  swap
  · simp [kern]
  rw [← lintegral_tsum fun j ↦ show AEMeasurable (fun z ↦ kern Φ y j z * D z) from
    ((measurable_kern j).mul hD).aemeasurable, ← lintegral_const_mul _ hD]
  refine lintegral_mono fun z ↦ ?_
  dsimp only
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' (tsum_kern_le (fun N J y h ↦ (hA Φ N y h).1) hF.relSep z) le_rfl

/-- The bound of the analysis operator of a localized family, with an explicit constant. -/
private lemma IsLocalizedFamily.lpNorm_modPairing_le {A : ℝ≥0}
    (hA : ∀ (N : ℕ) {J : Type} (y : J → Phase d), Loc.IsRelSep N y →
      (∀ x, ∑' j, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ) ∧
        ∀ j, ∫⁻ x, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ)
    (hF : IsLocalizedFamily φ Φ N y F) {p : ℝ≥0∞} (hp : 1 ≤ p) (f : 𝓢'(Rd d, ℂ)) :
    lpNorm p (fun j ↦ modPairing φ f (F j)) ≤
      ‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹‖ₑ *
        (Fintype.card S * ((A * N + 1) * Loc.amalgamNorm Φ)) * modNorm φ p f := by
  set κ := ‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹‖ₑ
  set D : Phase d → ℝ≥0∞ := fun z ↦ ‖distStft φ f z‖ₑ with hDdef
  have hD : Measurable D := (continuous_distStft φ f).eNorm.measurable
  have hle (j : J) : ‖modPairing φ f (F j)‖ₑ ≤
      κ * ∑ s, ∫⁻ z, Loc.sup1 Φ (z - y s j) * D z := by
    rw [modPairing, eNorm_mul]
    refine mul_le_mul' le_rfl ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
    rw [← lintegral_finsetSum _ fun s _ ↦ show Measurable
      (fun z ↦ Loc.sup1 Φ (z - y s j) * D z) from
      ((Loc.measurable_sup1 Φ).comp (measurable_sub_const (y s j))).mul hD]
    refine lintegral_mono fun z ↦ ?_
    dsimp only
    rw [eNorm_mul, RCLike.eNorm_conj, mul_comm, ← Finset.sum_mul]
    exact mul_le_mul' (hF.le_kern j z) le_rfl
  rw [Loc.lpNorm_eq_lpE]
  rcases hF.countable_or with hJ | hS
  swap
  · refine (Loc.lpE_mono (g' := fun _ ↦ 0) fun j ↦ (hle j).trans (by simp)).trans ?_
    simp [lpE_zero hp]
  refine (Loc.lpE_mono hle).trans ?_
  refine (lpE_const_mul_le hp κ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((lpE_sum_le hp _ _).trans ?_)
  have hs (s : S) : Loc.lpE p (fun j ↦ ∫⁻ z, Loc.sup1 Φ (z - y s j) * D z) ≤
      (A * N + 1) * Loc.amalgamNorm Φ * modNorm φ p f := by
    have h := Loc.lpE_lintegral_mul_le (k := fun z j ↦ Loc.sup1 Φ (z - y s j))
      (fun j ↦ (Loc.measurable_sup1 Φ).comp (measurable_sub_const (y s j)))
      (hA N (y s) (hF.relSep s)).1 (hA N (y s) (hF.relSep s)).2 hp hD.aemeasurable
    rwa [hDdef, eLpNorm_eNorm (distStft φ f) (continuous_distStft φ f).aestronglyMeasurable] at h
  refine (Finset.sum_le_sum fun s _ ↦ hs s).trans_eq ?_
  simp [mul_assoc]

/-- The members of a localized family belong to `M¹`. -/
theorem IsLocalizedFamily.isFeichtinger (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F) (j : J) :
    IsFeichtinger (F j) := by
  rw [isFeichtinger_iff hφ (hF.memLp j)]
  refine ⟨(hF.continuous_stft j).aestronglyMeasurable, ?_⟩
  refine (lintegral_mono (hF.le_kern j)).trans_lt ?_
  unfold kern
  rw [lintegral_finsetSum _ fun s _ ↦ show Measurable (fun z ↦ Loc.sup1 Φ (z - y s j)) from
    (Loc.measurable_sup1 Φ).comp (measurable_sub_const (y s j))]
  refine ENNReal.sum_lt_top.2 fun s _ ↦ ?_
  rw [lintegral_sub_right_eq_self (Loc.sup1 Φ) (y s j), ← Loc.amalgamNorm_eq]
  exact hF.norm_lt_top

/-- The analysis operator of a localized family is bounded from `M^p` to `ℓ^p`. -/
theorem exists_lpNorm_modPairing_le (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ) (S : Type)
    [Fintype S] : ∃ C : ℝ≥0, ∀ {J : Type} {y : S → J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N y F → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ),
        lpNorm p (fun j ↦ modPairing φ f (F j)) ≤ C * modNorm φ p f := by
  obtain ⟨A, hA⟩ := exists_sup1_le_norm d
  have hC : ‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹‖ₑ *
      (Fintype.card S * ((A * N + 1) * Loc.amalgamNorm Φ)) ≠ ∞ :=
    ENNReal.mul_ne_top eNorm_ne_top (schurConst_ne_top hΦ S A N)
  refine ⟨(‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹‖ₑ *
    (Fintype.card S * ((A * N + 1) * Loc.amalgamNorm Φ))).toNNReal, fun {J y F} hF p hp f ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hC]
  exact hF.lpNorm_modPairing_le (hA Φ) hp f

/-- The synthesis with bounded coefficients converges. -/
theorem IsLocalizedFamily.exists_isSynthesis (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) : ∃ f : 𝓢'(Rd d, ℂ), IsSynthesis F c f := by
  have hc2 := integral_norm_sq_pos_of_ne_zero hφ
  set c2 : ℝ := ∫ t, ‖φ t‖ ^ 2 with hc2def
  have hc20 : (c2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc2.ne'
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  set cj : 𝓢(Rd d, ℂ) →L[ℝ] 𝓢(Rd d, ℂ) :=
    SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ)
  have hcj (ψ : 𝓢(Rd d, ℂ)) : MemLp (fun t ↦ conj (ψ t)) 2 := (ψ.memLp 2 two_ne_zero volume).star
  have hVc (ψ : 𝓢(Rd d, ℂ)) : ⇑(V (cj ψ)) = stft φ (fun t ↦ conj (ψ t)) := hV (cj ψ)
  set q : 𝓢(Rd d, ℂ) → ℝ := fun ψ ↦ ‖SchwartzMap.toLpCLM ℂ ℂ 1 volume (V (cj ψ))‖
  have hq : Continuous q :=
    ((SchwartzMap.toLpCLM ℂ ℂ 1 volume).continuous.comp (V.continuous.comp cj.continuous)).norm
  have hq0 : q 0 = 0 := by simp only [q, map_zero, norm_zero]
  have hqD (ψ : 𝓢(Rd d, ℂ)) : ∫⁻ z, ‖stft φ (fun t ↦ conj (ψ t)) z‖ₑ = ENNReal.ofReal (q ψ) := by
    rw [← hVc, ← eLpNorm_one_eq_lintegral_eNorm (V (cj ψ)).continuous.aestronglyMeasurable,
      ofReal_norm, SchwartzMap.toLpCLM_apply, Lp.eNorm_def]
    exact (eLpNorm_congr_ae ((V (cj ψ)).coeFn_toLp one_ne_zero volume)).symm
  obtain ⟨B, hB, hBle⟩ := hF.exists_tsum_lintegral_le
  set M : ℝ≥0∞ := lpNorm ∞ c
  have hcM (j : J) : ‖c j‖ₑ ≤ M := eNorm_le_lpNorm_top c j
  set κ : ℝ≥0∞ := ‖(c2 : ℂ)⁻¹‖ₑ
  have hK : κ * M * B ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top hc.ne) hB
  have hbound (ψ : 𝓢(Rd d, ℂ)) :
      ∑' j, ‖c j * ∫ t, F j t * ψ t‖ₑ ≤ κ * M * B * ENNReal.ofReal (q ψ) := by
    set D : Phase d → ℝ≥0∞ := fun z ↦ ‖stft φ (fun t ↦ conj (ψ t)) z‖ₑ
    have hD : Measurable D :=
      (GaborDeformation.continuous_stft (φ.memLp 2 two_ne_zero volume) (hcj ψ)).eNorm.measurable
    have hj (j : J) : ‖c j * ∫ t, F j t * ψ t‖ₑ ≤ κ * M * ∫⁻ z, kern Φ y j z * D z := by
      have h : ∫ t, F j t * ψ t =
          (c2 : ℂ)⁻¹ * ∫ z, stft φ (F j) z * conj (stft φ (fun t ↦ conj (ψ t)) z) := by
        rw [integral_stft_window (hF.memLp j) (hcj ψ), ← hc2def]
        simp only [RCLike.conj_conj]
        rw [mul_comm, mul_inv_cancel_right₀ hc20]
      rw [h, eNorm_mul, eNorm_mul, mul_comm κ M, mul_assoc]
      refine mul_le_mul' (hcM j) (mul_le_mul' le_rfl
        ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun z ↦ ?_)))
      rw [eNorm_mul, RCLike.eNorm_conj]
      exact mul_le_mul' (hF.le_kern j z) le_rfl
    refine (tsum_le_tsum hj).trans ?_
    rw [ENNReal.tsum_mul_left, mul_assoc (κ * M), ← hqD]
    exact mul_le_mul' le_rfl (hBle D hD)
  have hsum (ψ : 𝓢(Rd d, ℂ)) : Summable fun j ↦ c j * ∫ t, F j t * ψ t :=
    Summable.of_eNorm (ne_top_of_le_ne_top (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
      (hbound ψ))
  have hint (j : J) (ψ : 𝓢(Rd d, ℂ)) : Integrable (fun t ↦ F j t * ψ t) :=
    (hF.memLp j).integrable_mul (ψ.memLp 2 two_ne_zero volume)
  let L : 𝓢(Rd d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ ∑' j, c j * ∫ t, F j t * ψ t
      map_add' := fun ψ χ ↦ by
        rw [← (hsum ψ).tsum_add (hsum χ)]
        refine tsum_congr fun j ↦ ?_
        rw [← mul_add, ← integral_add (hint j ψ) (hint j χ)]
        simp only [add_apply, mul_add]
      map_smul' := fun a ψ ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        rw [mul_left_comm, ← integral_const_mul a]
        simp only [smul_apply, smul_eq_mul, mul_left_comm] }
  have hL (ψ : 𝓢(Rd d, ℂ)) : ‖L ψ‖ ≤ (κ * M * B).toReal * q ψ := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hK ENNReal.ofReal_ne_top)
      (eNorm_tsum_le_tsum_eNorm.trans (hbound ψ))
    rwa [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have hLc : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm hL ?_
    simpa [hq0] using (hq.tendsto 0).const_mul (κ * M * B).toReal
  exact ⟨(⟨L, hLc⟩ : 𝓢(Rd d, ℂ) →L[ℂ] ℂ).toPointwiseConvergenceCLM _ _ _ _,
    fun ψ ↦ (hsum ψ).hasSum⟩

/-- A distribution that is a synthesis of `(F_j)` with coefficients `c` equals `synthesis F c`. -/
theorem IsSynthesis.eq_synthesis {F : J → Rd d → ℂ} {c : J → ℂ} {f : 𝓢'(Rd d, ℂ)}
    (hf : IsSynthesis F c f) : synthesis F c = f := by
  have h : ∃ f, IsSynthesis F c f := ⟨f, hf⟩
  rw [synthesis, dite_eq_left h]
  exact DFunLike.ext _ _ fun ψ ↦ (h.choose_spec ψ).unique (hf ψ)

/-- For bounded coefficients the synthesis series of a localized family converges to
`synthesis F c`. -/
theorem IsLocalizedFamily.isSynthesis (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) : IsSynthesis F c (synthesis F c) := by
  obtain ⟨f, hf⟩ := hF.exists_isSynthesis hφ hc
  rwa [hf.eq_synthesis]

/-- The transform of a synthesis, for a Schwartz window. -/
theorem IsLocalizedFamily.hasSum_distStft (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) (z : Phase d) :
    HasSum (fun j ↦ c j * stft φ (F j) z) (distStft φ (synthesis F c) z) := by
  have h (j : J) : ∫ t, F j t * conjShift z φ t = stft φ (F j) z := by
    simp only [conjShift_apply, stft]
  simp only [← h]
  exact hF.isSynthesis hφ hc (conjShift z φ)

/-- The bound of the synthesis operator of a localized family, with an explicit constant. -/
private lemma IsLocalizedFamily.modNorm_synthesis_le_schur (hφ : φ ≠ 0) {A : ℝ≥0}
    (hA : ∀ (N : ℕ) {J : Type} (y : J → Phase d), Loc.IsRelSep N y →
      (∀ x, ∑' j, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ) ∧
        ∀ j, ∫⁻ x, Loc.sup1 Φ (x - y j) ≤ (A * N + 1) * Loc.amalgamNorm Φ)
    (hF : IsLocalizedFamily φ Φ N y F) {p : ℝ≥0∞} (hp : 1 ≤ p) {c : J → ℂ}
    (hc : lpNorm ∞ c < ∞) :
    modNorm φ p (synthesis F c) ≤
      Fintype.card S * ((A * N + 1) * Loc.amalgamNorm Φ) * lpNorm p c := by
  set g : S → Phase d → ℝ≥0∞ := fun s x ↦ ∑' j, Loc.sup1 Φ (x - y s j) * ‖c j‖ₑ
  have hle (z : Phase d) : ‖distStft φ (synthesis F c) z‖ₑ ≤ ‖∑ s, g s z‖ₑ := by
    rw [eNorm_eq_self, ← (hF.hasSum_distStft hφ hc z).tsum_eq]
    refine eNorm_tsum_le_tsum_eNorm.trans ?_
    simp only [g]
    rw [← Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine tsum_le_tsum fun j ↦ ?_
    rw [eNorm_mul, mul_comm, ← Finset.sum_mul]
    exact mul_le_mul' (hF.le_kern j z) le_rfl
  refine (eLpNorm_mono_eNorm (continuous_distStft φ _).aestronglyMeasurable hle).trans ?_
  rcases hF.countable_or with hJ | hS
  swap
  · simp
  have hs (s : S) : eLpNorm (g s) p volume ≤
      (A * N + 1) * Loc.amalgamNorm Φ * lpNorm p c :=
    Loc.eLpNorm_tsum_mul_le (k := fun x j ↦ Loc.sup1 Φ (x - y s j))
      (fun j ↦ (Loc.measurable_sup1 Φ).comp (measurable_sub_const (y s j)))
      (hA N (y s) (hF.relSep s)).1 (hA N (y s) (hF.relSep s)).2 hp _
  have hsum : (fun z ↦ ∑ s, g s z) = ∑ s, g s := by
    funext z
    rw [Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_le hp).trans ?_
  refine (Finset.sum_le_sum fun s _ ↦ hs s).trans_eq ?_
  simp [mul_assoc]

/-- The synthesis operator of a localized family is bounded from `ℓ^p` to `M^p`. -/
theorem exists_modNorm_synthesis_le (hφ : φ ≠ 0) (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ) (S : Type)
    [Fintype S] : ∃ C : ℝ≥0, ∀ {J : Type} {y : S → J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N y F → ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : J → ℂ,
        lpNorm p c < ∞ → modNorm φ p (synthesis F c) ≤ C * lpNorm p c := by
  obtain ⟨A, hA⟩ := exists_sup1_le_norm d
  refine ⟨((Fintype.card S : ℝ≥0∞) * ((A * N + 1) * Loc.amalgamNorm Φ)).toNNReal,
    fun {J y F} hF p hp c hc ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (schurConst_ne_top hΦ S A N)]
  exact hF.modNorm_synthesis_le_schur hφ (hA Φ) hp (Loc.lpE_lt_top_of_le hp le_top hc)

/-- The synthesis operator is the adjoint of the analysis operator:
`⟨∑ c_j F_j, h⟩ = ∑ c_j ⟨F_j, h⟩` for `h ∈ M¹`. -/
theorem IsLocalizedFamily.hasSum_modPairing (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    HasSum (fun j ↦ c j * ∫ t, F j t * conj (h t)) (modPairing φ (synthesis F c) h) := by
  have hc2 := integral_norm_sq_pos_of_ne_zero hφ
  have hc20 : ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc2.ne'
  have hVh : Integrable (stft φ h) := (isFeichtinger_iff hφ hh.1).1 hh
  set G : J → Phase d → ℂ := fun j z ↦ c j * stft φ (F j) z * conj (stft φ h z)
  have hGm (j : J) : AEStronglyMeasurable (G j) volume :=
    (aestronglyMeasurable_const.mul (hF.continuous_stft j).aestronglyMeasurable).mul
      (RCLike.continuous_conj.comp_aestronglyMeasurable hVh.1)
  have hGint (j : J) : ∫ z, G j z =
      c j * (∫ t, F j t * conj (h t)) * ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) := by
    simp only [G, mul_assoc]
    rw [integral_const_mul, integral_stft_window (hF.memLp j) hh.1]
  obtain ⟨B, hB, hBle⟩ := hF.exists_tsum_lintegral_le
  set M : ℝ≥0∞ := lpNorm ∞ c
  have hcM (j : J) : ‖c j‖ₑ ≤ M := eNorm_le_lpNorm_top c j
  have hfin : ∑' j, ∫⁻ z, ‖G j z‖ₑ ≠ ∞ := by
    set D : Phase d → ℝ≥0∞ := fun z ↦ ‖hVh.1.mk (stft φ h) z‖ₑ
    have hD : Measurable D := hVh.1.stronglyMeasurable_mk.eNorm
    have hDae : D =ᵐ[volume] fun z ↦ ‖stft φ h z‖ₑ :=
      hVh.1.ae_eq_mk.mono fun z hz ↦ by simp only [D, ← hz]
    have hj (j : J) : ∫⁻ z, ‖G j z‖ₑ ≤ M * ∫⁻ z, kern Φ y j z * D z := by
      rw [← lintegral_const_mul M (show Measurable (fun z ↦ kern Φ y j z * D z) from
        (measurable_kern j).mul hD)]
      refine lintegral_mono_ae (hDae.mono fun z hz ↦ ?_)
      simp only [G, eNorm_mul, RCLike.eNorm_conj, hz, mul_assoc]
      exact mul_le_mul' (hcM j) (mul_le_mul' (hF.le_kern j z) le_rfl)
    refine ne_top_of_le_ne_top (b := M * (B * ∫⁻ z, D z))
      (ENNReal.mul_ne_top hc.ne (ENNReal.mul_ne_top hB ?_)) ?_
    · rw [lintegral_congr_ae hDae]
      exact hVh.2.ne
    refine (tsum_le_tsum hj).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (hBle D hD)
  have key : modPairing φ (synthesis F c) h =
      ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹ * ∫ z, ∑' j, G j z := by
    rw [modPairing]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [G]
    rw [tsum_mul_right, (hF.hasSum_distStft hφ hc z).tsum_eq]
  have hsum : HasSum (fun j ↦ ∫ z, G j z) (∫ z, ∑' j, G j z) := by
    rcases hF.countable_or with hJ | hS
    · rw [integral_tsum hGm hfin]
      refine (Summable.of_eNorm (ne_top_of_le_ne_top hfin ?_)).hasSum
      exact tsum_le_tsum fun j ↦ eNorm_integral_le_lintegral_eNorm _
    · have h0 (j : J) (z : Phase d) : G j z = 0 := by
        have : stft φ (F j) z = 0 := by
          rw [← eNorm_eq_zero]
          exact nonpos_iff_eq_zero.1 ((hF.le j z).trans (by simp))
        simp [G, this]
      simp [h0, hasSum_zero]
  rw [key]
  refine (hsum.mul_left _).congr_fun fun j ↦ ?_
  rw [hGint, mul_comm _ ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ), inv_mul_cancel_left₀ hc20]

/-- The synthesis operator is additive on bounded sequences. -/
theorem IsLocalizedFamily.synthesis_sub (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c c' : J → ℂ} (hc : lpNorm ∞ c < ∞) (hc' : lpNorm ∞ c' < ∞) :
    synthesis F (c - c') = synthesis F c - synthesis F c' := by
  refine IsSynthesis.eq_synthesis fun ψ ↦ ?_
  refine ((hF.isSynthesis hφ hc ψ).sub (hF.isSynthesis hφ hc' ψ)).congr_fun fun j ↦ ?_
  rw [Pi.sub_apply, sub_mul]

/-- The synthesis operator is homogeneous on bounded sequences. -/
theorem IsLocalizedFamily.synthesis_smul (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F) (a : ℂ)
    {c : J → ℂ} (hc : lpNorm ∞ c < ∞) : synthesis F (a • c) = a • synthesis F c := by
  refine IsSynthesis.eq_synthesis fun ψ ↦ ?_
  refine ((hF.isSynthesis hφ hc ψ).const_smul a).congr_fun fun j ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- The synthesis of a finitely supported sequence is the finite sum. -/
theorem isRepresentedBy_synthesis_of_support {I : Type} {G : I → Rd d → ℂ}
    (hG : ∀ j, MemLp (G j) 2) {a : I → ℂ} (s : Finset I) (ha : ∀ j ∉ s, a j = 0) :
    IsRepresentedBy (synthesis G a) fun t ↦ ∑ j ∈ s, a j * G j t := by
  have hm : MemLp (fun t ↦ ∑ j ∈ s, a j * G j t) 2 :=
    memLp_finsetSum s fun j _ ↦ (hG j).const_mul (a j)
  obtain ⟨f, hf⟩ := exists_isRepresentedBy hm
  have hsyn : IsSynthesis G a f := by
    intro ψ
    have h : f ψ = ∑ j ∈ s, a j * ∫ t, G j t * ψ t := by
      rw [hf ψ]
      simp only [Finset.sum_mul, mul_assoc]
      rw [integral_finsetSum]
      · simp only [integral_const_mul]
      · exact fun j _ ↦ ((hG j).integrable_mul (ψ.memLp 2 two_ne_zero volume)).const_mul (a j)
    rw [h]
    exact hasSum_sum_of_ne_finset_zero fun j hj ↦ by rw [ha j hj, zero_mul]
  rwa [hsyn.eq_synthesis]

/-- The `L²` norm of the finite sums of a synthesis. -/
private lemma IsLocalizedFamily.exists_eLpNorm_finsetSum_le (hφ : φ ≠ 0)
    (hF : IsLocalizedFamily φ Φ N y F) {c : J → ℂ} (hcinf : lpNorm ∞ c < ∞) :
    ∃ K' : ℝ≥0∞, K' ≠ ∞ ∧ ∀ s : Finset J, eLpNorm (fun t ↦ ∑ j ∈ s, c j * F j t) 2 ≤
      K' * (∑ j ∈ s, ‖c j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  have hφ2 := eLpNorm_two_schwartz_ne_zero hφ
  have hφtop : eLpNorm φ 2 ≠ ∞ := (φ.memLp 2 two_ne_zero volume).eLpNorm_ne_top
  obtain ⟨A, hA⟩ := exists_sup1_le_norm d
  set K : ℝ≥0∞ := Fintype.card S * ((A * N + 1) * Loc.amalgamNorm Φ) with hKdef
  have hK : K ≠ ∞ := schurConst_ne_top hF.norm_lt_top S A N
  set K' : ℝ≥0∞ := (eLpNorm φ 2)⁻¹ * K
  have hK' : K' ≠ ∞ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hφ2) hK
  refine ⟨K', hK', fun s ↦ ?_⟩
  classical
  set cs : J → ℂ := fun j ↦ if j ∈ s then c j else 0 with hcs
  have h0 : ∀ j ∉ s, cs j = 0 := fun j hj ↦ ite_eq_right hj
  have hrep := isRepresentedBy_synthesis_of_support hF.memLp s h0
  have hsame : (fun t ↦ ∑ j ∈ s, cs j * F j t) = fun t ↦ ∑ j ∈ s, c j * F j t :=
    funext fun t ↦ Finset.sum_congr rfl fun j hj ↦ by simp only [cs, ite_eq_left hj]
  rw [hsame] at hrep
  have hm : MemLp (fun t ↦ ∑ j ∈ s, c j * F j t) 2 :=
    memLp_finsetSum s fun j _ ↦ (hF.memLp j).const_mul (c j)
  have hcs2 : lpNorm 2 cs = (∑ j ∈ s, ‖c j‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    have : ∑' j, ‖cs j‖ₑ ^ 2 = ∑ j ∈ s, ‖c j‖ₑ ^ 2 := by
      rw [tsum_eq_sum (s := s) fun j hj ↦ by simp [h0 j hj]]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [cs, ite_eq_left hj]
    rw [lpNorm_two, this]
  have hcsinf : lpNorm ∞ cs < ∞ := by
    refine lt_of_le_of_lt ?_ hcinf
    simp only [lpNorm, ite_true]
    refine iSup_mono fun j ↦ ?_
    rw [hcs]
    dsimp only
    split_ifs <;> simp
  have h := hF.modNorm_synthesis_le_schur hφ (hA Φ) one_le_two hcsinf
  rw [hrep.modNorm_two hm, hcs2, ← hKdef] at h
  simp only [K', mul_assoc]
  rwa [← ENNReal.mul_le_iff_le_inv hφ2 hφtop]

/-- For `c ∈ ℓ²` the synthesis is the limit in `L²` of the finite sums. -/
theorem IsLocalizedFamily.exists_synthesis_eq_lp (hφ : φ ≠ 0) (hF : IsLocalizedFamily φ Φ N y F)
    {c : J → ℂ} (hc : lpNorm 2 c < ∞) :
    ∃ h : Rd d → ℂ, MemLp h 2 ∧ IsRepresentedBy (synthesis F c) h ∧
      Tendsto (fun s : Finset J ↦ eLpNorm (fun t ↦ h t - ∑ j ∈ s, c j * F j t) 2) atTop
        (𝓝 0) := by
  have hcinf : lpNorm ∞ c < ∞ := Loc.lpE_lt_top_of_le one_le_two le_top hc
  have hsyn := hF.isSynthesis hφ hcinf
  have hsq : ∑' j, ‖c j‖ₑ ^ 2 ≠ ∞ := by
    rw [← lpNorm_two_sq]
    exact ENNReal.pow_ne_top hc.ne
  obtain ⟨K', hK', hfinite⟩ := hF.exists_eLpNorm_finsetSum_le hφ hcinf
  set u : J → Lp ℂ 2 (volume : Measure (Rd d)) := fun j ↦ c j • (hF.memLp j).toLp (F j)
  have hu (s : Finset J) : ⇑(∑ j ∈ s, u j) =ᵐ[volume] fun t ↦ ∑ j ∈ s, c j * F j t := by
    have h1 : ∀ᵐ t, ∀ j ∈ s, u j t = c j * F j t := by
      rw [eventually_all_finset]
      intro j _
      filter_upwards [Lp.coeFn_smul (c j) ((hF.memLp j).toLp (F j)), (hF.memLp j).coeFn_toLp]
        with t h₁ h₂
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
    filter_upwards [Lp.coeFn_finsetSum s u, h1] with t h₁ h₂
    rw [h₁, Finset.sum_apply]
    exact Finset.sum_congr rfl h₂
  have hsummable : Summable u := by
    rw [summable_iff_vanishing_norm]
    intro ε hε
    have htend : Tendsto (fun x : ℝ≥0∞ ↦ K' * x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := K')
        ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0) (Or.inr hK')
      simpa using h
    obtain ⟨δ, hδ, hsmall⟩ := ENNReal.nhds_zero_basis_Iic.eventually_iff.1
      (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε)))
    obtain ⟨s, hs⟩ := ((ENNReal.tendsto_tsum_compl_atTop_zero hsq).eventually
      (gt_mem_nhds hδ)).exists
    refine ⟨s, fun t ht ↦ ?_⟩
    have htail : ∑ j ∈ t, ‖c j‖ₑ ^ 2 ≤ δ := by
      refine le_trans ?_ hs.le
      rw [← Finset.tsum_subtype t fun j ↦ ‖c j‖ₑ ^ 2]
      exact tsum_mono_subtype (fun j ↦ ‖c j‖ₑ ^ 2) (s := (t : Set J)) (t := {j | j ∉ s})
        fun j hj ↦ Finset.disjoint_left.1 ht hj
    have h1 : ‖∑ j ∈ t, u j‖ₑ < ENNReal.ofReal ε := by
      rw [Lp.eNorm_def, eLpNorm_congr_ae (hu t)]
      exact (hfinite t).trans_lt (hsmall (mem_Iic.2 htail))
    rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff hε] at h1
  set H := ∑' j, u j
  have hH : HasSum u H := hsummable.hasSum
  refine ⟨H, Lp.memLp H, fun ψ ↦ ?_, ?_⟩
  · have hψ : MemLp (fun t ↦ conj (ψ t)) 2 := (ψ.memLp 2 two_ne_zero volume).star
    have hinner (G : Lp ℂ 2 (volume : Measure (Rd d))) :
        innerSL ℂ (hψ.toLp _) G = ∫ t, G t * ψ t := by
      rw [innerSL_apply_apply, L2.inner_def]
      refine integral_congr_ae (hψ.coeFn_toLp.mono fun t ht ↦ ?_)
      dsimp only
      rw [ht, RCLike.inner_apply, RCLike.conj_conj]
    have h1 := hH.mapL (innerSL ℂ (hψ.toLp _))
    rw [hinner] at h1
    refine (hsyn ψ).unique (h1.congr_fun fun j ↦ ?_)
    rw [show u j = c j • (hF.memLp j).toLp (F j) from rfl, map_smul, smul_eq_mul, hinner]
    congr 1
    refine integral_congr_ae ((hF.memLp j).coeFn_toLp.mono fun t ht ↦ ?_)
    dsimp only
    rw [ht]
  · have h1 : Tendsto (fun s : Finset J ↦ ‖H - ∑ j ∈ s, u j‖ₑ) atTop (𝓝 0) := by
      have h2 : Tendsto (fun s : Finset J ↦ ∑ j ∈ s, u j) atTop (𝓝 H) := hH
      simpa using (h2.const_sub H).eNorm
    refine h1.congr fun s ↦ ?_
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub H (∑ j ∈ s, u j), hu s] with t h₁ h₂
    rw [h₁, Pi.sub_apply, h₂]

end Localized

/-! ## Gabor systems -/

/-- For `g ∈ M¹` the transform `V_φ g` belongs to the amalgam space. -/
private lemma amalgamNorm_stft_lt_top (φ : 𝓢(Rd d, ℂ)) {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    Loc.amalgamNorm (fun z ↦ ‖stft φ g z‖ₑ) < ∞ := by
  have hA := (lemma2_1a (isFeichtinger_schwartz φ) hg).2
  have hcont := continuous_stft (φ.memLp 2 two_ne_zero volume) hg.1
  refine (lintegral_mono fun x ↦ iSup₂_le fun w hw ↦ ?_).trans_lt hA
  by_contra h
  set a := eLpNorm (stft φ g) ∞ (volume.restrict (ball x 1))
  have hopen : IsOpen (ball x 1 ∩ {v | a < ‖stft φ g v‖ₑ}) :=
    isOpen_ball.inter (isOpen_lt continuous_const hcont.eNorm)
  have hpos := hopen.measure_pos volume ⟨w, hw, not_le.1 h⟩
  have h0 : volume.restrict (ball x 1) {v | a < ‖stft φ g v‖ₑ} = 0 := by
    have := ae_le_eLpNormEssSup (f := stft φ g) (μ := volume.restrict (ball x 1))
    rw [← eLpNorm_exponent_top hcont.aestronglyMeasurable] at this
    simpa only [ae_iff, not_le] using this
  rw [Measure.restrict_apply' measurableSet_ball, inter_comm] at h0
  exact hpos.ne' h0

/-- The amalgam norm of `V_φ g` is bounded by the norm of `g` in `M¹`. -/
private lemma exists_amalgamNorm_stft_le (hφ : φ ≠ 0) :
    ∃ D : ℝ≥0∞, D ≠ ∞ ∧ ∀ g : Rd d → ℂ, IsFeichtinger g →
      Loc.amalgamNorm (fun z ↦ ‖stft φ g z‖ₑ) ≤ D * eLpNorm (stft φ g) 1 := by
  set κ : ℝ≥0∞ := ‖∫ t, φ t * conj (φ t)‖ₑ
  have hκ0 : κ ≠ 0 := eNorm_ne_zero.2 (integral_mul_conj_self_ne_zero hφ)
  have hG := amalgamNorm_stft_lt_top φ (isFeichtinger_schwartz φ)
  refine ⟨κ⁻¹ * Loc.amalgamNorm (fun z ↦ ‖stft φ φ z‖ₑ),
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hκ0) hG.ne, fun g hg ↦ ?_⟩
  have hcont := continuous_stft (φ.memLp 2 two_ne_zero volume) hg.1
  have h1 : Loc.amalgamNorm (fun z ↦ ‖stft φ g z‖ₑ) * κ ≤
      eLpNorm (stft φ g) 1 * Loc.amalgamNorm (fun z ↦ ‖stft φ φ z‖ₑ) := by
    have h2 := lintegral_iSup_lconvolution_le (F := fun w ↦ ‖stft φ g w‖ₑ)
      (G := fun w ↦ ‖stft φ φ w‖ₑ) hcont.eNorm.measurable
    rw [← eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable] at h2
    refine le_trans ?_ h2
    unfold Loc.amalgamNorm
    rw [← lintegral_mul_const' _ _ (show κ ≠ ∞ from eNorm_ne_top)]
    refine lintegral_mono fun x ↦ ?_
    simp only [ENNReal.iSup_mul]
    have hφ2 := φ.memLp 2 two_ne_zero volume
    exact iSup₂_mono fun z _ ↦ enorm_stft_mul_le hφ2 hg.1 hφ2 hφ2 z
  rw [mul_assoc, mul_comm (Loc.amalgamNorm _), ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hκ0) (Or.inl eNorm_ne_top)]
  exact h1

/-- A relatively separated set, seen as a family of points, is relatively separated with the
constant `rel Λ`. -/
theorem IsRelativelySeparated.exists_isRelSep {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) : ∃ N : ℕ, (N : ℕ∞) = rel Λ ∧
      Loc.IsRelSep N ((↑) : Λ → Phase d) := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
  exact ⟨N, hN, Loc.isRelSep_coe fun x ↦
    (le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) x).trans_eq hN.symm⟩

/-- A Gabor system with a window in `M¹` is a localized family with envelope `|V_φ g|`. -/
private lemma isLocalizedFamily_gabor (φ : 𝓢(Rd d, ℂ)) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {J : Type} {y : J → Phase d} {N : ℕ} (hy : Loc.IsRelSep N y) :
    IsLocalizedFamily φ (fun z ↦ ‖stft φ g z‖ₑ) N (fun _ : Unit ↦ y) fun j ↦ tfShift (y j) g :=
  ⟨fun _ ↦ memLp_tfShift hg.1 _, fun _ ↦ hy, amalgamNorm_stft_lt_top φ hg,
    fun j z ↦ by simp [enorm_stft_tfShift]⟩

/-- In a nonempty set the constant `N` of relative separation is at least `1`, so it absorbs the
additive constant of the bounds: `A N + 1 ≤ (A + 1) N`. -/
private lemma mul_add_one_le_of_isRelSep {Λ : Set (Phase d)} {N : ℕ}
    (h : Loc.IsRelSep N ((↑) : Λ → Phase d)) (a : Λ) (A : ℝ≥0) :
    (A : ℝ≥0∞) * N + 1 ≤ (A + 1) * N := by
  have h1 : (((↑) : Λ → Phase d) ⁻¹' ball (a : Phase d) 1).Nonempty :=
    ⟨a, mem_ball_self one_pos⟩
  have h2 := (one_le_encard_iff_nonempty.2 h1).trans (h a)
  have hN : (1 : ℝ≥0∞) ≤ N := by exact_mod_cast h2
  rw [add_mul, one_mul]
  exact add_le_add le_rfl hN

/-- **Remark 3.1.** A Gabor system with a window in `M¹` and a relatively separated family of
points, possibly with repetitions, is a localized family, with an envelope that depends only on the
window. -/
theorem exists_isLocalizedFamily_gabor (φ : 𝓢(Rd d, ℂ)) {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    ∃ Φ : Phase d → ℝ≥0∞, Loc.amalgamNorm Φ < ∞ ∧ ∀ {J : Type} (y : J → Phase d) (N : ℕ),
      Loc.IsRelSep N y →
        IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) fun j ↦ tfShift (y j) g := by
  exact ⟨fun z ↦ ‖stft φ g z‖ₑ, amalgamNorm_stft_lt_top φ hg,
    fun _ _ hy ↦ isLocalizedFamily_gabor φ hg hy⟩

/-- The bound of the analysis operator, uniform in `p`, with the norm of the window in `M¹`. -/
theorem exists_lpNorm_analysisOp_le (hφ : φ ≠ 0) :
    ∃ C : ℝ≥0, ∀ (g : Rd d → ℂ) (p : ℝ≥0∞) (Λ : Set (Phase d)) (f : 𝓢'(Rd d, ℂ)),
      IsFeichtinger g → 1 ≤ p → IsRelativelySeparated Λ →
        lpNorm p (analysisOp φ g Λ f) ≤ C * rel Λ * eLpNorm (stft φ g) 1 * modNorm φ p f := by
  obtain ⟨A, hA⟩ := exists_sup1_le_norm d
  obtain ⟨D, hD, hDle⟩ := exists_amalgamNorm_stft_le hφ
  set κ : ℝ≥0∞ := ‖((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹‖ₑ
  have hC : κ * (A + 1) * D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩)) hD
  refine ⟨(κ * (A + 1) * D).toNNReal, fun g p Λ f hg hp hΛ ↦ ?_⟩
  obtain ⟨N, hN, hrel⟩ := hΛ.exists_isRelSep
  have hF := isLocalizedFamily_gabor φ hg hrel
  rcases isEmpty_or_nonempty Λ with hE | ⟨⟨a⟩⟩
  · have h0 : lpNorm p (analysisOp φ g Λ f) = 0 := by
      rw [Loc.lpNorm_eq_lpE, show (fun i ↦ ‖analysisOp φ g Λ f i‖ₑ) = fun _ ↦ (0 : ℝ≥0∞) from
        funext fun a ↦ hE.elim a, lpE_zero hp]
    rw [h0]
    exact zero_le
  refine (hF.lpNorm_modPairing_le (hA _) hp f).trans ?_
  rw [ENNReal.coe_toNNReal hC, ← hN, ENat.toENNReal_coe, Fintype.card_unit, Nat.cast_one, one_mul]
  refine mul_le_mul' ?_ le_rfl
  have h1 := mul_add_one_le_of_isRelSep hrel a A
  refine le_trans (mul_le_mul' le_rfl (mul_le_mul' h1 (hDle g hg))) (le_of_eq ?_)
  ring

/-- The bound of the synthesis operator, uniform in `p`, with the norm of the window in `M¹`. -/
theorem exists_modNorm_synthesisOp_le (hφ : φ ≠ 0) :
    ∃ C : ℝ≥0, ∀ (g : Rd d → ℂ) (p : ℝ≥0∞) (Λ : Set (Phase d)) (c : Λ → ℂ),
      IsFeichtinger g → 1 ≤ p → IsRelativelySeparated Λ → lpNorm p c < ∞ →
        modNorm φ p (synthesisOp g Λ c) ≤ C * rel Λ * eLpNorm (stft φ g) 1 * lpNorm p c := by
  obtain ⟨A, hA⟩ := exists_sup1_le_norm d
  obtain ⟨D, hD, hDle⟩ := exists_amalgamNorm_stft_le hφ
  have hC : (A + 1) * D ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩) hD
  refine ⟨((A + 1) * D).toNNReal, fun g p Λ c hg hp hΛ hc ↦ ?_⟩
  obtain ⟨N, hN, hrel⟩ := hΛ.exists_isRelSep
  have hF := isLocalizedFamily_gabor φ hg hrel
  have hcinf : lpNorm ∞ c < ∞ := Loc.lpE_lt_top_of_le hp le_top hc
  refine (hF.modNorm_synthesis_le_schur hφ (hA _) hp hcinf).trans ?_
  rcases isEmpty_or_nonempty Λ with hE | ⟨⟨a⟩⟩
  · have h0 : lpNorm p c = 0 := by
      rw [Loc.lpNorm_eq_lpE, show (fun i ↦ ‖c i‖ₑ) = fun _ ↦ (0 : ℝ≥0∞) from
        funext fun a ↦ hE.elim a, lpE_zero hp]
    simp [h0]
  rw [ENNReal.coe_toNNReal hC, ← hN, ENat.toENNReal_coe, Fintype.card_unit, Nat.cast_one, one_mul]
  refine mul_le_mul' ?_ le_rfl
  have h1 := mul_add_one_le_of_isRelSep hrel a A
  refine le_trans (mul_le_mul' h1 (hDle g hg)) (le_of_eq ?_)
  ring

/-- The transform of a synthesis can be computed term by term:
`V_h (∑ c_λ π(λ) g)(z) = ∑ c_λ V_h (π(λ) g)(z)`. -/
theorem hasSum_modStft_synthesisOp (hφ : φ ≠ 0) {g h : Rd d → ℂ} (hg : IsFeichtinger g)
    (hh : IsFeichtinger h) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ}
    (hc : lpNorm ∞ c < ∞) (z : Phase d) :
    HasSum (fun a : Λ ↦ c a * stft h (tfShift (a : Phase d) g) z)
      (modStft φ h (synthesisOp g Λ c) z) := by
  obtain ⟨Φ, -, hΦ⟩ := exists_isLocalizedFamily_gabor φ hg
  obtain ⟨N, -, hrel⟩ := hΛ.exists_isRelSep
  exact (hΦ _ N hrel).hasSum_modPairing hφ hc (hh.tfShift z)

/-- The twisted shift `κ(z) : ℓ^∞(Λ) → ℓ^∞(Λ + z)`,
`(κ(z) c)_{λ + z} = e^{-2πi x·λ_2} c_λ`. -/
def twist (z : Phase d) {Λ : Set (Phase d)} (c : Λ → ℂ) : ((fun a ↦ a + z) '' Λ) → ℂ := fun b ↦
  Complex.exp (-(2 * Real.pi * Complex.I * (⟪((b : Phase d) - z).freq, z.pos⟫ : ℝ))) *
    c ⟨b - z, by obtain ⟨-, a, ha, rfl⟩ := b; simpa using ha⟩

/-- The twisted shift preserves the norms of `ℓ^p`. -/
theorem lpNorm_twist (p : ℝ≥0∞) (z : Phase d) {Λ : Set (Phase d)} (c : Λ → ℂ) :
    lpNorm p (twist z c) = lpNorm p c := by
  set e := Equiv.Set.image (fun a ↦ a + z) Λ (add_left_injective z)
  have h (a : Λ) : ‖twist z c (e a)‖ₑ = ‖c a‖ₑ := by
    have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I *
        (⟪(((e a : _) : Phase d) - z).freq, z.pos⟫ : ℝ)))‖ₑ = 1 := by
      rw [← ofReal_norm]
      simp [Complex.norm_exp]
    unfold twist
    rw [eNorm_mul, h1, one_mul]
    exact congrArg (‖c ·‖ₑ) (Subtype.ext (add_sub_cancel_right (a : Phase d) z))
  unfold lpNorm
  rw [← e.iSup_comp, ← e.tsum_eq (fun b ↦ ‖twist z c b‖ₑ ^ p.toReal)]
  simp only [h]

/-- **The covariance property (12)** of the synthesis operator. -/
theorem distShift_synthesisOp {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞)
    (z : Phase d) :
    distShift z (synthesisOp g Λ c) = synthesisOp g ((fun a ↦ a + z) '' Λ) (twist z c) := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  obtain ⟨Φ, -, hΦ⟩ := exists_isLocalizedFamily_gabor φ hg
  obtain ⟨N, -, hrel⟩ := hΛ.exists_isRelSep
  have hΛ' : IsRelativelySeparated ((fun a ↦ a + z) '' Λ) := by
    unfold IsRelativelySeparated
    rw [rel_image_add_right]
    exact hΛ
  obtain ⟨N', -, hrel'⟩ := hΛ'.exists_isRelSep
  have hc' : lpNorm ∞ (twist z c) < ∞ := by rwa [lpNorm_twist]
  refine eq_of_distStft_eq hφ fun w ↦ ?_
  have h1 : distStft φ (distShift z (synthesisOp g Λ c)) w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        distStft φ (synthesisOp g Λ c) (w - z) :=
    (exists_distShift z (synthesisOp g Λ c)).choose_spec.1 φ w
  rw [h1]
  unfold synthesisOp
  rw [← ((hΦ _ N hrel).hasSum_distStft hφ hc (w - z)).tsum_eq,
    ← ((hΦ _ N' hrel').hasSum_distStft hφ hc' w).tsum_eq, ← tsum_mul_left,
    ← (Equiv.Set.image (fun a ↦ a + z) Λ (add_left_injective z)).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  have hb : ((Equiv.Set.image (fun a ↦ a + z) Λ (add_left_injective z) a : _) : Phase d) =
      (a : Phase d) + z := rfl
  have htw : twist z c (Equiv.Set.image (fun a ↦ a + z) Λ (add_left_injective z) a) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(a : Phase d).freq, z.pos⟫ : ℝ))) * c a := by
    unfold twist
    congr 1
    · rw [hb, add_sub_cancel_right]
    · exact congrArg c (Subtype.ext (by simp))
  have hsh : tfShift ((a : Phase d) + z) g =
      Complex.exp (2 * Real.pi * Complex.I * (⟪(a : Phase d).freq, z.pos⟫ : ℝ)) •
        tfShift z (tfShift (a : Phase d) g) := by
    rw [tfShift_tfShift, smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
      one_smul, add_comm]
  have hone : Complex.exp (-(2 * Real.pi * Complex.I * (⟪(a : Phase d).freq, z.pos⟫ : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I * (⟪(a : Phase d).freq, z.pos⟫ : ℝ)) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  rw [htw, hb, hsh, stft_smul_right, stft_tfShift (⇑φ) (tfShift (a : Phase d) g) z w]
  linear_combination (-(Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
    c a * stft φ (tfShift (a : Phase d) g) (w - z))) * hone

/-- **The covariance property (12)** of the analysis operator, corrected:
`C_{g,Λ} π(-z) = κ(-z) C_{g,Λ+z}`. -/
theorem modStft_distShift_neg (f : 𝓢'(Rd d, ℂ)) (g : Rd d → ℂ) (z a : Phase d) :
    modStft φ g (distShift (-z) f) a =
      Complex.exp (2 * Real.pi * Complex.I * (⟪(a + z).freq, z.pos⟫ : ℝ)) *
        modStft φ g f (a + z) := by
  rw [modStft_distShift, sub_neg_eq_add, Phase.pos_neg, inner_neg_right]
  congr 2
  push_cast
  ring

end GaborDeformation
