/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Sjostrand
public import GaborDeformation.Wilson.Isomorphism

/-!
# Stability of time–frequency molecules (Section 3 and Appendix A.3)

Theorem 3.2 with the uniform bounds of Remark A.4, and Corollary 3.3.

## Implementation notes

* The proofs follow `blueprint/E_sjostrand_molecules.md`: the matrix of the family in a Wilson basis
  is localized, and Proposition A.1 applies to it.
* NOTEBOOK: in part (b) the paper writes the entries of the matrix in the other order.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- The reflection `x ↦ σ x` is a linear isometry. -/
private def reflectIso {ι : Type*} [Fintype ι] (σ : ι → ℤˣ) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
    if σ i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

private theorem reflectIso_apply {ι : Type*} [Fintype ι] (σ : ι → ℤˣ) (x : EuclideanSpace ℝ ι) :
    reflectIso σ x = reflect σ x := by
  ext i
  simp only [reflectIso, reflect, LinearIsometryEquiv.piLpCongrRight_apply]
  rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]

private theorem amalgamNorm_comp_reflect (σ : Fin d ⊕ Fin d → ℤˣ) (Θ : Phase d → ℝ≥0∞) :
    Loc.amalgamNorm (fun x ↦ Θ (reflect σ x)) = Loc.amalgamNorm Θ := by
  have h : ∀ x : Phase d, Loc.sup1 (fun x ↦ Θ (reflect σ x)) x = Loc.sup1 Θ (reflect σ x) := by
    intro x
    simp only [Loc.sup1, ← reflectIso_apply]
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
    · refine le_iSup₂ (f := fun z (_ : z ∈ ball (reflectIso σ x) 1) ↦ Θ z) (reflectIso σ y) ?_
      rwa [mem_ball, (reflectIso σ).dist_map]
    · have hy' : (reflectIso σ).symm y ∈ ball x 1 := by
        rwa [mem_ball, ← (reflectIso σ).dist_map, (reflectIso σ).apply_symm_apply]
      refine le_of_eq_of_le ?_ (le_iSup₂ (f := fun z (_ : z ∈ ball x 1) ↦ Θ (reflectIso σ z))
        ((reflectIso σ).symm y) hy')
      rw [(reflectIso σ).apply_symm_apply]
  simp only [Loc.amalgamNorm_eq]
  refine (lintegral_congr h).trans ?_
  simp only [← reflectIso_apply]
  exact (reflectIso σ).measurePreserving.lintegral_comp (Loc.measurable_sup1 Θ)

private theorem amalgamNorm_sum_lt_top {S : Type*} (s : Finset S) {Θ : S → Phase d → ℝ≥0∞}
    (h : ∀ i ∈ s, Loc.amalgamNorm (Θ i) < ∞) :
    Loc.amalgamNorm (fun x ↦ ∑ i ∈ s, Θ i x) < ∞ := by
  classical
  induction s using Finset.induction with
  | empty => simp [Loc.amalgamNorm]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    refine (Loc.amalgamNorm_add_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · exact h a (Finset.mem_insert_self _ _)
    · exact ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)

/-- A sum over the reflections of the frequency is at most the sum over all reflections. -/
private theorem sum_reflectFreq_le (f : Phase d → ℝ≥0∞) (z : Phase d) :
    ∑ σ : Fin d → ℤˣ, f (reflectFreq σ z) ≤ ∑ τ : Fin d ⊕ Fin d → ℤˣ, f (reflect τ z) := by
  classical
  have h : ∀ σ : Fin d → ℤˣ, reflectFreq σ z = reflect (Sum.elim 1 σ) z := by
    intro σ
    ext (i | i) <;> simp [reflectFreq, reflect, Phase.mk, Phase.pos, Phase.freq]
  have hinj : Function.Injective fun σ : Fin d → ℤˣ ↦ (Sum.elim 1 σ : Fin d ⊕ Fin d → ℤˣ) :=
    fun a b hab ↦ funext fun i ↦ congrFun hab (Sum.inr i)
  simp only [h]
  rw [← Finset.sum_image (f := fun τ ↦ f (reflect τ z)) hinj.injOn]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem integral_norm_sq_pos (hφ : φ ≠ 0) : 0 < ∫ t, ‖φ t‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by
    by_contra h
    exact hφ (SchwartzMap.ext fun t ↦ by simpa using not_not.1 (not_exists.1 h t))
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
    ((isFeichtinger_schwartz φ).1.integrable_norm_pow two_ne_zero)]
  exact (φ.continuous.norm.pow 2).isOpen_support.measure_pos volume ⟨t, by simpa using ht⟩

/-- The entries `⟨w_γ, F_j⟩` of the matrix of a localized family in a Wilson basis are localized. -/
private theorem exists_matrix_envelope (hφ : φ ≠ 0) {Φ ΦW : Phase d → ℝ≥0∞}
    (hΦ : Loc.amalgamNorm Φ < ∞) (hΦW : Loc.amalgamNorm ΦW < ∞) :
    ∃ Θ : Phase d → ℝ≥0∞, Loc.amalgamNorm Θ < ∞ ∧ ∀ (y u : Phase d) (σu : (Fin d → ℤˣ) → Phase d)
      (F w : Rd d → ℂ), σu = (fun σ ↦ reflectFreq σ u) → MemLp F 2 → MemLp w 2 →
      (∀ z, ‖stft φ F z‖ₑ ≤ Φ (z - y)) → (∀ z, ‖stft φ w z‖ₑ ≤ ∑ σ, ΦW (z - σu σ)) →
      ‖∫ t, w t * conj (F t)‖ₑ ≤ ∑ σ : Fin d → ℤˣ, Θ (y - reflectFreq σ u) := by
  set I : ℝ := ∫ t, ‖φ t‖ ^ 2 with hI
  have hIpos : 0 < I := integral_norm_sq_pos hφ
  have hI0 : ENNReal.ofReal I ≠ 0 := by simpa using hIpos
  have hΦneg : Loc.amalgamNorm (fun x ↦ Φ (-x)) < ∞ := Loc.amalgamNorm_neg_lt_top hΦ
  obtain ⟨W, hW, hle⟩ := Loc.exists_lintegral_mul_le hΦneg hΦW
  refine ⟨fun x ↦ (ENNReal.ofReal I)⁻¹ * W x, ?_, ?_⟩
  · rw [Loc.amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hI0)) hW
  intro y u σu F w hσu hF hw hFz hwz
  subst hσu
  have hφ2 : MemLp φ 2 := (isFeichtinger_schwartz φ).1
  have horth := integral_stft_mul_conj_stft hφ2 hw hφ2 hF
  have hφφ : ∫ t, φ t * conj (φ t) = (I : ℂ) := by
    rw [hI, ← integral_complex_ofReal]
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  rw [hφφ] at horth
  have key : ‖∫ t, w t * conj (F t)‖ₑ * ENNReal.ofReal I ≤
      ∑ σ : Fin d → ℤˣ, W (y - reflectFreq σ u) := by
    have hIe : ‖(I : ℂ)‖ₑ = ENNReal.ofReal I := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hIpos.le]
    rw [← hIe, ← eNorm_mul, ← horth]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hmeas : ∀ σ : Fin d → ℤˣ, Measurable fun z ↦
        Loc.sup1 (fun x ↦ Φ (-x)) (y - z) * Loc.sup1 ΦW (z - reflectFreq σ u) := fun σ ↦
      ((Loc.measurable_sup1 _).comp (measurable_const_sub y)).mul
        ((Loc.measurable_sup1 _).comp (measurable_sub_const _))
    calc ∫⁻ z, ‖stft φ w z * conj (stft φ F z)‖ₑ
        ≤ ∫⁻ z, ∑ σ : Fin d → ℤˣ,
            Loc.sup1 (fun x ↦ Φ (-x)) (y - z) * Loc.sup1 ΦW (z - reflectFreq σ u) := by
          refine lintegral_mono fun z ↦ ?_
          rw [eNorm_mul, RCLike.eNorm_conj, mul_comm, ← Finset.mul_sum]
          refine mul_le_mul' ?_ ((hwz z).trans (Finset.sum_le_sum fun σ _ ↦ Loc.le_sup1 _ _))
          refine (hFz z).trans (le_of_eq_of_le ?_ (Loc.le_sup1 _ _))
          rw [neg_sub]
      _ = ∑ σ : Fin d → ℤˣ, ∫⁻ z,
            Loc.sup1 (fun x ↦ Φ (-x)) (y - z) * Loc.sup1 ΦW (z - reflectFreq σ u) :=
          lintegral_finsetSum _ fun σ _ ↦ hmeas σ
      _ ≤ _ := Finset.sum_le_sum fun σ _ ↦ hle _ _
  rw [← Finset.mul_sum, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl hI0) (Or.inl ENNReal.ofReal_ne_top)]
  exact key

/-- A Wilson basis, the norm equivalence and the matrix of a localized family: the common setting
of the two parts of Theorem 3.2. -/
private structure WilsonData (φ : 𝓢(Rd d, ℂ)) (Φ : Phase d → ℝ≥0∞) where
  Γ : Set (Phase d)
  w : Γ → Rd d → ℂ
  ΦW : Phase d → ℝ≥0∞
  NW : ℕ
  CW : ℝ≥0
  Θ : Phase d → ℝ≥0∞
  loc : IsLocalizedFamily φ ΦW NW
    (fun (σ : Fin d → ℤˣ) (γ : Γ) ↦ reflectFreq σ (γ : Phase d)) w
  relSep : Loc.IsRelSep NW fun γ : Γ ↦ (γ : Phase d)
  CW_pos : 0 < CW
  synth : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : Γ → ℂ, lpNorm p c < ∞ →
    MemMod φ ∞ (synthesis w c) ∧ MemMod φ p (synthesis w c) ∧
      (∀ γ, modPairing φ (synthesis w c) (w γ) = c γ) ∧
      lpNorm p c ≤ CW * modNorm φ p (synthesis w c)
  anal : ∀ q : ℝ≥0∞, 1 ≤ q → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ q f →
    MemMod φ ∞ f ∧ synthesis w (fun γ ↦ modPairing φ f (w γ)) = f ∧
      lpNorm q (fun γ ↦ modPairing φ f (w γ)) < ∞ ∧
      modNorm φ q f ≤ CW * lpNorm q fun γ ↦ modPairing φ f (w γ)
  norm_le : ∀ q : ℝ≥0∞, 1 ≤ q → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
    modNorm φ q f ≤ CW * lpNorm q fun γ ↦ modPairing φ f (w γ)
  coeff_le : ∀ q : ℝ≥0∞, 1 ≤ q → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
    lpNorm q (fun γ ↦ modPairing φ f (w γ)) ≤ CW * modNorm φ q f
  Θ_lt_top : Loc.amalgamNorm Θ < ∞
  matrix : ∀ (N : ℕ) {J : Type} {y : J → Phase d} {F : J → Rd d → ℂ},
    IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) F → ∀ j γ,
      ‖∫ t, w γ t * conj (F j t)‖ₑ ≤ ∑ σ : Fin d → ℤˣ, Θ (y j - reflectFreq σ (γ : Phase d))

private theorem nonempty_wilsonData (hφ : φ ≠ 0) {Φ : Phase d → ℝ≥0∞}
    (hΦ : Loc.amalgamNorm Φ < ∞) : Nonempty (WilsonData φ Φ) := by
  obtain ⟨g, Γ, w, hw⟩ := exists_isWilsonBasis d
  obtain ⟨ΦW, NW, hloc⟩ := hw.exists_isLocalizedFamily φ
  obtain ⟨C₁, hC₁, heq⟩ := hw.exists_norm_equiv hφ
  obtain ⟨C₂, hsyn⟩ := exists_modNorm_synthesis_le hφ hloc.norm_lt_top NW (Fin d → ℤˣ)
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  obtain ⟨Θ, hΘ, hmat⟩ := exists_matrix_envelope hφ hΦ hloc.norm_lt_top
  have hfin : ∀ {p q : ℝ≥0∞} {f : 𝓢'(Rd d, ℂ)}, 1 ≤ p → p ≤ q → MemMod φ p f → MemMod φ q f :=
    fun hp hpq hf ↦ (hC₃ _ _ hp hpq _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  have hrel : Loc.IsRelSep NW fun γ : Γ ↦ (γ : Phase d) := by
    have h1 : (fun γ : Γ ↦ reflectFreq 1 (γ : Phase d)) = fun γ : Γ ↦ (γ : Phase d) := by
      funext γ
      ext (i | i) <;> simp [reflectFreq, reflect, Phase.mk, Phase.pos, Phase.freq]
    exact h1 ▸ hloc.relSep 1
  have hsynth : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : Γ → ℂ, lpNorm p c < ∞ →
      MemMod φ ∞ (synthesis w c) ∧ MemMod φ p (synthesis w c) ∧
        (∀ γ, modPairing φ (synthesis w c) (w γ) = c γ) ∧
        lpNorm p c ≤ C₁ * modNorm φ p (synthesis w c) := by
    intro p hp c hc
    have hc' : lpNorm ∞ c < ∞ := Loc.lpE_lt_top_of_le hp le_top hc
    have h1 : MemMod φ p (synthesis w c) :=
      (hsyn hloc p hp c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)
    have h2 := hfin hp le_top h1
    have h3 := hw.coeff_synthesis hφ hc'
    refine ⟨h2, h1, h3, ?_⟩
    have h4 := (heq p hp _ h2).1
    rwa [funext h3] at h4
  refine ⟨⟨Γ, w, ΦW, NW, C₁, Θ, hloc, hrel, hC₁, hsynth, fun q hq f hf ↦ ?_,
    fun q hq f hf ↦ (heq q hq f hf).2, fun q hq f hf ↦ (heq q hq f hf).1, hΘ, ?_⟩⟩
  · have h1 := hfin hq le_top hf
    exact ⟨h1, hw.synthesis_coeff hφ h1,
      (heq q hq f h1).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf), (heq q hq f h1).2⟩
  · intro N J y F hF j γ
    refine hmat (y j) γ _ (F j) (w γ) rfl (hF.memLp j) (hloc.memLp γ) (fun z ↦ ?_) (hloc.le γ)
    simpa using hF.le j z

/-- If `C₀ ‖c‖ ≤ X` and `X ≤ C ‖c‖'`, the constants combine into a quotient. -/
private theorem coe_div_mul_le {a b : ℝ≥0} (hb : 0 < b) {x y : ℝ≥0∞} (h : (a : ℝ≥0∞) * x ≤ b * y) :
    ((a / b : ℝ≥0) : ℝ≥0∞) * x ≤ y := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by simpa using hb.ne'
  rw [ENNReal.coe_div hb.ne', ← ENNReal.mul_div_right_comm,
    ENNReal.div_le_iff hb0 ENNReal.coe_ne_top, mul_comm y]
  exact h

/-- **Theorem 3.2 (a)**, uniform version (Remark A.4): the lower bound for `M^q` depends only on the
envelope, the relative separation and the lower bound for `M^p`. -/
theorem theorem3_2a_uniform (hφ : φ ≠ 0) {Φ : Phase d → ℝ≥0∞} (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ)
    {A₀ : ℝ≥0} (hA₀ : 0 < A₀) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ {J : Type} {y : J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) F → ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
        IsLowerFrameBound φ p F A₀ → IsLowerFrameBound φ q F A := by
  obtain ⟨D⟩ := nonempty_wilsonData hφ hΦ
  obtain ⟨C, hC, hA1⟩ := propositionA_1_uniform (ι := Fin d ⊕ Fin d) D.Θ_lt_top (max N D.NW)
    (C₀ := A₀ / D.CW) (div_pos hA₀ D.CW_pos)
  refine ⟨C / D.CW, div_pos hC D.CW_pos, fun {J y F} hF p q hp hq h f hf ↦ ?_⟩
  set M : J → D.Γ → ℂ := fun j γ ↦ ∫ t, D.w γ t * conj (F j t)
  have hM : ∀ (c : D.Γ → ℂ), lpNorm ∞ c < ∞ → ∀ j,
      modPairing φ (synthesis D.w c) (F j) = ∑' γ, M j γ * c γ := fun c hc j ↦ by
    rw [← (D.loc.hasSum_modPairing hφ hc (hF.isFeichtinger hφ j)).tsum_eq]
    exact tsum_congr fun γ ↦ mul_comm _ _
  have hy : Loc.IsRelSep (max N D.NW) y := fun z ↦
    (hF.relSep () z).trans (by exact_mod_cast le_max_left _ _)
  have hγ : Loc.IsRelSep (max N D.NW) fun γ : D.Γ ↦ (γ : Phase d) := fun z ↦
    (D.relSep z).trans (by exact_mod_cast le_max_right _ _)
  have hAp : ∀ c : D.Γ → ℂ, lpNorm p c < ∞ →
      ((A₀ / D.CW : ℝ≥0) : ℝ≥0∞) * lpNorm p c ≤ lpNorm p fun j ↦ ∑' γ, M j γ * c γ := by
    intro c hc
    have hc' : lpNorm ∞ c < ∞ := Loc.lpE_lt_top_of_le hp le_top hc
    obtain ⟨-, hmem, -, hle⟩ := D.synth p hp c hc
    refine coe_div_mul_le D.CW_pos ?_
    calc (A₀ : ℝ≥0∞) * lpNorm p c ≤ A₀ * (D.CW * modNorm φ p (synthesis D.w c)) :=
          mul_le_mul_right hle _
      _ = D.CW * (A₀ * modNorm φ p (synthesis D.w c)) := by ring
      _ ≤ _ := by
        rw [← funext (hM c hc')]
        exact mul_le_mul_right (h _ hmem) _
  obtain ⟨-, hsyn, hlt, hle⟩ := D.anal q hq f hf
  have hlt' := Loc.lpE_lt_top_of_le hq le_top hlt
  have hMle : ∀ (j : J) (γ : D.Γ), ‖M j γ‖ₑ ≤
      ∑ τ : Fin d ⊕ Fin d → ℤˣ, D.Θ (y j - reflect τ (γ : Phase d)) := fun j γ ↦
    le_trans (D.matrix N hF j γ) (sum_reflectFreq_le (fun z ↦ D.Θ (y j - z)) (γ : Phase d))
  have key := hA1 hy hγ M hMle p hp hAp q hq _ hlt
  rw [← funext (hM _ hlt'), hsyn] at key
  refine coe_div_mul_le D.CW_pos ?_
  calc (C : ℝ≥0∞) * modNorm φ q f
      ≤ C * (D.CW * lpNorm q fun γ ↦ modPairing φ f (D.w γ)) := mul_le_mul_right hle _
    _ = D.CW * (C * lpNorm q fun γ ↦ modPairing φ f (D.w γ)) := by ring
    _ ≤ _ := mul_le_mul_right key _

/-- **Theorem 3.2 (b)**, uniform version (Remark A.4). -/
theorem theorem3_2b_uniform (hφ : φ ≠ 0) {Φ : Phase d → ℝ≥0∞} (hΦ : Loc.amalgamNorm Φ < ∞) (N : ℕ)
    {A₀ : ℝ≥0} (hA₀ : 0 < A₀) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ {J : Type} {y : J → Phase d} {F : J → Rd d → ℂ},
      IsLocalizedFamily φ Φ N (fun _ : Unit ↦ y) F → ∀ p q : ℝ≥0∞, 1 ≤ p → 1 ≤ q →
        IsLowerRieszBound φ p F A₀ → IsLowerRieszBound φ q F A := by
  obtain ⟨D⟩ := nonempty_wilsonData hφ hΦ
  set Θs : Phase d → ℝ≥0∞ := fun x ↦ ∑ τ : Fin d ⊕ Fin d → ℤˣ, D.Θ (reflect τ x) with hΘs
  have hΘsfin : Loc.amalgamNorm Θs < ∞ := amalgamNorm_sum_lt_top _ fun τ _ ↦ by
    rw [amalgamNorm_comp_reflect]; exact D.Θ_lt_top
  obtain ⟨C, hC, hA1⟩ := propositionA_1_uniform (ι := Fin d ⊕ Fin d) hΘsfin (max N D.NW)
    (C₀ := A₀ / D.CW) (div_pos hA₀ D.CW_pos)
  obtain ⟨C₂, hsyn⟩ := exists_modNorm_synthesis_le hφ hΦ N Unit
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  refine ⟨C / D.CW, div_pos hC D.CW_pos, fun {J y F} hF p q hp hq h c hc ↦ ?_⟩
  set B : D.Γ → J → ℂ := fun γ j ↦ ∫ t, F j t * conj (D.w γ t)
  have hsynth : ∀ r : ℝ≥0∞, 1 ≤ r → ∀ c : J → ℂ, lpNorm r c < ∞ →
      MemMod φ ∞ (synthesis F c) ∧ MemMod φ r (synthesis F c) ∧
        ∀ γ, modPairing φ (synthesis F c) (D.w γ) = ∑' j, B γ j * c j := by
    intro r hr c hc
    have h1 : MemMod φ r (synthesis F c) :=
      (hsyn hF r hr c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)
    refine ⟨(hC₃ _ _ hr le_top _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h1), h1,
      fun γ ↦ ?_⟩
    rw [← (hF.hasSum_modPairing hφ (Loc.lpE_lt_top_of_le hr le_top hc)
      (D.loc.isFeichtinger hφ γ)).tsum_eq]
    exact tsum_congr fun j ↦ mul_comm _ _
  have hB : ∀ γ j, ‖B γ j‖ₑ ≤ ∑ τ : Fin d ⊕ Fin d → ℤˣ, Θs ((γ : Phase d) - reflect τ (y j)) := by
    intro γ j
    have hconj : B γ j = conj (∫ t, D.w γ t * conj (F j t)) := by
      rw [← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])
    rw [hconj, RCLike.eNorm_conj]
    refine (D.matrix N hF j γ).trans (le_trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      (sum_reflectFreq_le (fun z ↦ Θs ((γ : Phase d) - z)) (y j)))
    set τ : Fin d ⊕ Fin d → ℤˣ := Sum.elim 1 σ
    have hτ : ∀ z : Phase d, reflectFreq σ z = reflect τ z := fun z ↦ by
      ext (i | i) <;> simp [τ, reflectFreq, reflect, Phase.mk, Phase.pos, Phase.freq]
    have heq : reflect (-τ) ((γ : Phase d) - reflect τ (y j)) =
        y j - reflect τ (γ : Phase d) := by
      ext i
      rcases Int.units_eq_one_or (τ i) with h | h <;> simp [reflect, h, sub_eq_add_neg, add_comm]
    rw [hτ, hτ, ← heq, hΘs]
    exact Finset.single_le_sum (f := fun τ' ↦ D.Θ (reflect τ' ((γ : Phase d) - reflect τ (y j))))
      (fun _ _ ↦ zero_le) (Finset.mem_univ (-τ))
  have hy : Loc.IsRelSep (max N D.NW) y := fun z ↦
    (hF.relSep () z).trans (by exact_mod_cast le_max_left _ _)
  have hγ : Loc.IsRelSep (max N D.NW) fun γ : D.Γ ↦ (γ : Phase d) := fun z ↦
    (D.relSep z).trans (by exact_mod_cast le_max_right _ _)
  have hAp : ∀ c : J → ℂ, lpNorm p c < ∞ →
      ((A₀ / D.CW : ℝ≥0) : ℝ≥0∞) * lpNorm p c ≤ lpNorm p fun γ ↦ ∑' j, B γ j * c j := by
    intro c hc
    obtain ⟨hinf, -, hco⟩ := hsynth p hp c hc
    refine coe_div_mul_le D.CW_pos ((h c hc).trans ?_)
    rw [← funext hco]
    exact D.norm_le p hp _ hinf
  obtain ⟨-, -, hco⟩ := hsynth q hq c hc
  have key := hA1 hγ hy B hB p hp hAp q hq c hc
  rw [← funext hco] at key
  have h2 := D.anal q hq _ (hsynth q hq c hc).2.1
  refine coe_div_mul_le D.CW_pos (key.trans ?_)
  exact D.coeff_le q hq _ h2.1

/-- A function with finite amalgam norm is measurable. -/
private theorem aestronglyMeasurable_of_amalgamENorm_lt_top {Φ : Phase d → ℝ}
    (hΦ : amalgamENorm Φ < ∞) : AEStronglyMeasurable Φ volume := by
  have h : ∀ x : Phase d, AEStronglyMeasurable Φ (volume.restrict (ball x (1 / 2))) := by
    intro x
    by_contra h
    have h1 : ∀ u ∈ ball x (1 / 2), eLpNorm Φ ∞ (volume.restrict (ball u 1)) = ∞ := by
      intro u hu
      refine eLpNorm_of_not_aestronglyMeasurable fun h2 ↦ h ?_
      refine h2.mono_measure (Measure.restrict_mono (ball_subset_ball' ?_) le_rfl)
      rw [mem_ball, dist_comm] at hu
      linarith
    refine hΦ.not_ge ?_
    calc ∞ = ∫⁻ _ in ball x (1 / 2), (∞ : ℝ≥0∞) := by
          rw [setLIntegral_const, ENNReal.top_mul]
          exact (measure_ball_pos volume _ (by norm_num)).ne'
      _ = ∫⁻ u in ball x (1 / 2), eLpNorm Φ ∞ (volume.restrict (ball u 1)) :=
          setLIntegral_congr_fun measurableSet_ball fun u hu ↦ (h1 u hu).symm
      _ ≤ amalgamENorm Φ := setLIntegral_le_lintegral _ _
  obtain ⟨s, hs, hd⟩ := TopologicalSpace.exists_countable_dense (Phase d)
  have := hs.to_subtype
  have hU : (⋃ x : s, ball (x : Phase d) (1 / 2)) = univ := by
    refine eq_univ_of_forall fun z ↦ ?_
    obtain ⟨x, hx, hxz⟩ := Metric.dense_iff.1 hd z (1 / 2) (by norm_num)
    exact mem_iUnion.2 ⟨⟨x, hxz⟩, by rwa [mem_ball, dist_comm]⟩
  have := aestronglyMeasurable_iUnion_iff.2 fun x : s ↦ h x
  rwa [hU, Measure.restrict_univ] at this

private theorem lowerSemicontinuous_eLpNorm_ball {Φ : Phase d → ℝ}
    (hΦ : AEStronglyMeasurable Φ volume) :
    LowerSemicontinuous fun u : Phase d ↦ eLpNorm Φ ∞ (volume.restrict (ball u 1)) := by
  intro u a ha
  set r : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2)
  have hr : ∀ n, r n < 1 := fun n ↦ by
    have : (0 : ℝ) < 1 / (n + 2) := by positivity
    simp only [r]; linarith
  have hU : (⋃ n, ball u (r n)) = ball u 1 := by
    refine Subset.antisymm (iUnion_subset fun n ↦ ball_subset_ball (hr n).le) fun z hz ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (mem_ball.1 hz))
    refine mem_iUnion.2 ⟨n, ?_⟩
    have : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) := by gcongr; norm_num
    rw [mem_ball]
    simp only [r]
    linarith
  have h1 : ∃ n, a < eLpNorm Φ ∞ (volume.restrict (ball u (r n))) := by
    by_contra h
    push Not at h
    refine ha.not_ge ?_
    change eLpNorm Φ ∞ (volume.restrict (ball u 1)) ≤ a
    rw [eLpNorm_exponent_top hΦ.restrict]
    refine essSup_le_of_ae_le _ ?_
    rw [← hU]
    refine (ae_restrict_iUnion_iff _ _).2 fun n ↦ ?_
    have h2 := h n
    rw [eLpNorm_exponent_top hΦ.restrict] at h2
    exact (eNorm_ae_le_eLpNormEssSup _ _).mono fun z hz ↦ hz.trans h2
  obtain ⟨n, hn⟩ := h1
  filter_upwards [ball_mem_nhds u (sub_pos.2 (hr n))] with v hv
  refine hn.trans_le (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl))
  refine ball_subset_ball' ?_
  rw [mem_ball, dist_comm] at hv
  linarith

/-- If (13) holds for some nonzero window of `M¹`, it holds for all windows of `M¹`. -/
theorem IsMolecules.exists_envelope {Λ : Set (Phase d)} {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F)
    {g : Rd d → ℂ} (hg : IsFeichtinger g) :
    ∃ Φ : Phase d → ℝ, amalgamSupNorm Φ < ∞ ∧ ∀ a z, ‖stft g (F a) z‖ ≤ Φ (z - a) := by
  obtain ⟨g₀, Φ₀, hg₀, hg₀0, hΦ₀, hle⟩ := hF.envelope
  have hmeas := aestronglyMeasurable_of_amalgamENorm_lt_top hΦ₀
  set Φ₁ : Phase d → ℝ≥0∞ := fun u ↦ eLpNorm Φ₀ ∞ (volume.restrict (ball u 1)) with hΦ₁
  have hΦ₁m : Measurable Φ₁ := (lowerSemicontinuous_eLpNorm_ball hmeas).measurable
  have hV : ∀ (a : Λ) w, ‖stft g₀ (F a) w‖ₑ ≤ Φ₁ (w - a) := by
    intro a w
    have hc : Continuous fun z ↦ ‖stft g₀ (F a) z‖ₑ := (continuous_stft hg₀.1 (hF.memLp a)).eNorm
    have h1 : ∀ᵐ z ∂volume.restrict (ball w 1), ‖stft g₀ (F a) z‖ₑ ≤ Φ₁ (w - a) := by
      have h2 : ∀ᵐ u ∂volume.restrict (ball (w - a) 1), ‖Φ₀ u‖ₑ ≤ Φ₁ (w - a) := by
        rw [hΦ₁]
        dsimp only
        rw [eLpNorm_exponent_top hmeas.restrict]
        exact eNorm_ae_le_eLpNormEssSup _ _
      have h3 : MeasurePreserving (fun z : Phase d ↦ z - (a : Phase d))
          (volume.restrict (ball w 1)) (volume.restrict (ball (w - a) 1)) := by
        have h4 := (measurePreserving_sub_right volume (a : Phase d)).restrict_preimage
          (measurableSet_ball (x := w - a) (ε := 1))
        have h5 : (fun z : Phase d ↦ z - (a : Phase d)) ⁻¹' ball (w - a) 1 = ball w 1 := by
          ext z
          simp [dist_eq_norm]
        rwa [h5] at h4
      filter_upwards [h3.quasiMeasurePreserving.ae h2, ae_restrict_of_ae (hle a)] with z h4 h5
      refine le_trans ?_ h4
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (h5.trans (Real.le_norm_self _))
    have h6 := Measure.eqOn_open_of_ae_eq (μ := volume) (U := ball w 1)
      (f := fun z ↦ max ‖stft g₀ (F a) z‖ₑ (Φ₁ (w - a))) (g := fun _ ↦ Φ₁ (w - a))
      (h1.mono fun z hz ↦ max_eq_right hz) isOpen_ball (hc.max continuous_const).continuousOn
      continuousOn_const (mem_ball_self one_pos)
    exact (le_max_left _ _).trans_eq h6
  set I : ℝ≥0∞ := ‖∫ t, g₀ t * conj (g₀ t)‖ₑ with hI
  have hI0 : I ≠ 0 := by
    rw [hI, eNorm_ne_zero]
    intro h0
    have h1 : ∫ t, ‖g₀ t‖ ^ 2 = 0 := by
      have : ∫ t, g₀ t * conj (g₀ t) = ((∫ t, ‖g₀ t‖ ^ 2 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        simp only [Complex.mul_conj', Complex.ofReal_pow]
      rw [this] at h0
      exact_mod_cast h0
    rw [integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg _)
      (hg₀.1.integrable_norm_pow two_ne_zero)] at h1
    exact hg₀0 (h1.mono fun t ht ↦ by simpa using ht)
  set G : Phase d → ℝ≥0∞ := fun z ↦ ‖stft g g₀ z‖ₑ
  set Ψ : Phase d → ℝ≥0∞ := fun t ↦ I⁻¹ * ∫⁻ v, Φ₁ v * G (t - v)
  have hG : ∫⁻ x, ⨆ y ∈ ball x 1, G y < ∞ := by
    have h1 := lemma2_1a hg hg₀
    exact (amalgamENorm_eq_amalgamSupNorm h1.1).symm.trans_lt h1.2
  have hΨ : Loc.amalgamNorm Ψ < ∞ := by
    rw [Loc.amalgamNorm_const_mul]
    refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hI0)) ?_
    exact (lintegral_iSup_lconvolution_le hΦ₁m).trans_lt (ENNReal.mul_lt_top hΦ₀ hG)
  obtain ⟨M, hM⟩ := Loc.exists_forall_le_of_amalgamNorm_lt_top hΨ
  have hΨtop : ∀ t, Ψ t ≠ ∞ := fun t ↦ ((hM t).trans_lt ENNReal.coe_lt_top).ne
  refine ⟨fun t ↦ (Ψ t).toReal, ?_, fun a z ↦ ?_⟩
  · refine lt_of_le_of_lt (lintegral_mono fun x ↦ iSup₂_mono fun y _ ↦ ?_) hΨ
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  have key : ‖stft g (F a) z‖ₑ ≤ Ψ (z - a) := by
    have h1 := enorm_stft_mul_le hg₀.1 (hF.memLp a) hg₀.1 hg.1 z
    have h2 : ∫⁻ w, ‖stft g₀ (F a) w‖ₑ * ‖stft g g₀ (z - w)‖ₑ ≤
        ∫⁻ v, Φ₁ v * G (z - a - v) := by
      rw [← lintegral_sub_right_eq_self (fun v ↦ Φ₁ v * G (z - a - v)) (a : Phase d)]
      refine lintegral_mono fun w ↦ ?_
      rw [sub_sub_sub_cancel_right]
      exact mul_le_mul_left (hV a w) _
    change _ ≤ I⁻¹ * _
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hI0) (Or.inl eNorm_ne_top)]
    exact h1.trans h2
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono (hΨtop _) key

/-- **Remark 3.1.** -/
theorem isMolecules_gabor {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) : IsMolecules Λ fun a ↦ tfShift (a : Phase d) g := by
  have hmem : ∀ a : Λ, MemLp (tfShift (a : Phase d) g) 2 := fun a ↦ memLp_tfShift hg.1 _
  refine ⟨hΛ, hmem, ?_⟩
  by_cases hg0 : g =ᵐ[volume] 0
  · obtain ⟨ψ, hψ0, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
    refine ⟨ψ, fun _ ↦ 0, isFeichtinger_schwartz ψ, fun h ↦ hψ0 ?_, ?_, fun a ↦ ae_of_all _ ?_⟩
    · have h' := Measure.eq_of_ae_eq h ψ.continuous continuous_const
      exact SchwartzMap.ext fun t ↦ by simpa using congrFun h' t
    · simp [amalgamENorm]
    · intro z
      have h0 : tfShift (a : Phase d) g =ᵐ[volume] 0 := by
        refine (tfShift_congr hg0 _).trans (Eventually.of_forall fun t ↦ ?_)
        simp [tfShift]
      rw [stft_congr (g := ψ) EventuallyEq.rfl h0]
      simp [stft]
  · have h := lemma2_1a hg hg
    refine ⟨g, fun z ↦ ‖stft g g z‖, hg, hg0, ?_, fun a ↦ ae_of_all _ fun z ↦
      (norm_stft_tfShift _ _ _ _).le⟩
    have heq : amalgamENorm (fun z ↦ ‖stft g g z‖) = amalgamENorm (stft g g) :=
      lintegral_congr fun x ↦ eLpNorm_norm _ h.1.aestronglyMeasurable
    exact heq ▸ h.2

private theorem amalgamNorm_enorm_lt_top {Φ : Phase d → ℝ} (hΦ : amalgamSupNorm Φ < ∞) :
    Loc.amalgamNorm (fun z ↦ ‖Φ z‖ₑ) < ∞ :=
  hΦ

/-- Molecules with an envelope for the window `φ` are a localized family. -/
private theorem IsMolecules.isLocalizedFamily (φ : 𝓢(Rd d, ℂ)) {Λ : Set (Phase d)}
    {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F) {Φ : Phase d → ℝ} (hΦ : amalgamSupNorm Φ < ∞)
    (hle : ∀ a z, ‖stft φ (F a) z‖ ≤ Φ (z - a)) :
    ∃ N : ℕ, IsLocalizedFamily φ (fun z ↦ ‖Φ z‖ₑ) N
      (fun (_ : Unit) (a : Λ) ↦ (a : Phase d)) F := by
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hF.relativelySeparated.ne
  refine ⟨N, hF.memLp, fun _ ↦ Loc.isRelSep_coe fun x ↦ ?_, amalgamNorm_enorm_lt_top hΦ,
    fun a z ↦ ?_⟩
  · rw [hN]
    exact le_iSup (fun x : Phase d ↦ (Λ ∩ ball x 1).encard) x
  · simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [eNorm_le_iff_norm_le]
    exact (hle a z).trans (Real.le_norm_self _)

/-- **Theorem 3.2 (a).** -/
theorem theorem3_2a (hφ : φ ≠ 0) {Λ : Set (Phase d)} {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∃ A : ℝ≥0∞, 0 < A ∧ IsLowerFrameBound φ p F A) :
    ∃ A : ℝ≥0∞, 0 < A ∧ ∀ q : ℝ≥0∞, 1 ≤ q → IsLowerFrameBound φ q F A := by
  obtain ⟨Φ, hΦ, hle⟩ := hF.exists_envelope (isFeichtinger_schwartz φ)
  obtain ⟨A₀, hA₀, hA⟩ := h
  obtain ⟨N, hfam⟩ := hF.isLocalizedFamily φ hΦ hle
  have h0 : (0 : ℝ≥0∞) < min A₀ 1 := lt_min hA₀ one_pos
  have ht : min A₀ 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨A, hA1, hA2⟩ := theorem3_2a_uniform hφ (amalgamNorm_enorm_lt_top hΦ) N
    (A₀ := (min A₀ 1).toNNReal) (ENNReal.toNNReal_pos h0.ne' ht)
  refine ⟨A, by exact_mod_cast hA1, fun q hq ↦ hA2 hfam p q hp hq fun f hf ↦ ?_⟩
  rw [ENNReal.coe_toNNReal ht]
  exact (mul_le_mul_left (min_le_left _ _) _).trans (hA f hf)

/-- **Theorem 3.2 (b).** -/
theorem theorem3_2b (hφ : φ ≠ 0) {Λ : Set (Phase d)} {F : Λ → Rd d → ℂ} (hF : IsMolecules Λ F)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : ∃ A : ℝ≥0∞, 0 < A ∧ IsLowerRieszBound φ p F A) :
    ∃ A : ℝ≥0∞, 0 < A ∧ ∀ q : ℝ≥0∞, 1 ≤ q → IsLowerRieszBound φ q F A := by
  obtain ⟨Φ, hΦ, hle⟩ := hF.exists_envelope (isFeichtinger_schwartz φ)
  obtain ⟨A₀, hA₀, hA⟩ := h
  obtain ⟨N, hfam⟩ := hF.isLocalizedFamily φ hΦ hle
  have h0 : (0 : ℝ≥0∞) < min A₀ 1 := lt_min hA₀ one_pos
  have ht : min A₀ 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  obtain ⟨A, hA1, hA2⟩ := theorem3_2b_uniform hφ (amalgamNorm_enorm_lt_top hΦ) N
    (A₀ := (min A₀ 1).toNNReal) (ENNReal.toNNReal_pos h0.ne' ht)
  refine ⟨A, by exact_mod_cast hA1, fun q hq ↦ hA2 hfam p q hp hq fun c hc ↦ ?_⟩
  rw [ENNReal.coe_toNNReal ht]
  exact (mul_le_mul_left (min_le_left _ _) _).trans (hA c hc)

/-- **Corollary 3.3 (a).** -/
theorem corollary3_3a (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : IsGaborPFrame φ p g Λ) : IsGaborPFrame φ q g Λ := by
  exact (theorem3_2a hφ (isMolecules_gabor hg hΛ) hp h).imp fun A hA ↦ ⟨hA.1, hA.2 q hq⟩

/-- **Corollary 3.3 (b).** -/
theorem corollary3_3b (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (h : IsGaborPRiesz φ p g Λ) : IsGaborPRiesz φ q g Λ := by
  exact (theorem3_2b hφ (isMolecules_gabor hg hΛ) hp h).imp fun A hA ↦ ⟨hA.1, hA.2 q hq⟩

end GaborDeformation
