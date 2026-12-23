/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.WeakStar
public import GaborDeformation.Wilson.Isomorphism
public import GaborDeformation.Sets

/-!
# The matrix of a Gabor system in a Wilson basis (Section 5)

Common tools of the two characterizations of Section 5: the matrix `⟨π(a) g, w_γ⟩` of a Gabor
system in a Wilson basis `(w_γ)`, and some elementary facts on the norms of `M^p` and `ℓ^p`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-! ## Norms -/

/-- The norm of `ℓ^p` does not change under a change of phases. -/
theorem lpNorm_congr_norm {ι : Type*} (p : ℝ≥0∞) {c c' : ι → ℂ} (h : ∀ i, ‖c i‖ = ‖c' i‖) :
    lpNorm p c = lpNorm p c' := by
  have h' : ∀ i, ‖c i‖ₑ = ‖c' i‖ₑ := fun i ↦ by rw [← ofReal_norm, h, ofReal_norm]
  simp only [lpNorm, h']

/-- The supremum of a sequence is at most its norm in `ℓ^p`. -/
theorem lpNorm_top_le {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ι → ℂ) :
    lpNorm ∞ c ≤ lpNorm p c := by
  rw [lpNorm, ite_eq_left rfl]
  exact iSup_le fun i ↦ Loc.le_lpE hp (fun i ↦ ‖c i‖ₑ) i

/-- A term of a sequence is at most the supremum. -/
theorem enorm_le_lpNorm_top {ι : Type*} (c : ι → ℂ) (i : ι) : ‖c i‖ₑ ≤ lpNorm ∞ c := by
  rw [lpNorm, ite_eq_left rfl]
  exact le_iSup (fun i ↦ ‖c i‖ₑ) i

/-- The supremum of the moduli of a sequence. -/
theorem lpNorm_top_le_iff {ι : Type*} {c : ι → ℂ} {M : ℝ≥0∞} :
    lpNorm ∞ c ≤ M ↔ ∀ i, ‖c i‖ₑ ≤ M := by
  rw [lpNorm, ite_eq_left rfl, iSup_le_iff]

/-- A continuous function is bounded everywhere by its norm in `L^∞`. -/
theorem enorm_le_eLpNorm_top {F : Phase d → ℂ} (hF : Continuous F) (z : Phase d) :
    ‖F z‖ₑ ≤ eLpNorm F ∞ := by
  have h : ∀ᵐ w, ‖F w‖ₑ ≤ eLpNorm F ∞ := by
    rw [eLpNorm_exponent_top hF.aestronglyMeasurable]
    exact eNorm_ae_le_eLpNormEssSup _ _
  have h' : (fun w ↦ max ‖F w‖ₑ (eLpNorm F ∞)) = fun _ ↦ eLpNorm F ∞ :=
    Measure.eq_of_ae_eq (μ := volume) (h.mono fun w hw ↦ max_eq_right hw)
      (hF.eNorm.max continuous_const) continuous_const
  exact (le_max_left _ _).trans_eq (congrFun h' z)

/-- The norm in `L^∞` of a continuous function is at most a bound of its moduli. -/
theorem eLpNorm_top_le {F : Phase d → ℂ} (hF : Continuous F) {M : ℝ≥0∞} (h : ∀ z, ‖F z‖ₑ ≤ M) :
    eLpNorm F ∞ ≤ M := by
  rw [eLpNorm_exponent_top hF.aestronglyMeasurable]
  exact essSup_le_of_ae_le _ (ae_of_all _ h)

/-- A distribution with norm `0` is `0`. -/
theorem eq_zero_of_modNorm_eq_zero (hφ : φ ≠ 0) {p : ℝ≥0∞} (hp : p ≠ 0) {f : 𝓢'(Rd d, ℂ)}
    (hf : modNorm φ p f = 0) : f = 0 := by
  have h := (eLpNorm_eq_zero_iff hp).1 hf
  have h' : distStft φ f = 0 :=
    Measure.eq_of_ae_eq h (continuous_distStft φ f) continuous_const
  refine eq_of_distStft_eq hφ fun z ↦ ?_
  rw [h']
  simp [distStft]

/-- The norm of `M^p` is homogeneous. -/
theorem modNorm_smul (p : ℝ≥0∞) (c : ℂ) (f : 𝓢'(Rd d, ℂ)) :
    modNorm φ p (c • f) = ‖c‖ₑ * modNorm φ p f := by
  have h : distStft φ (c • f) = c • distStft φ f := funext fun z ↦ distStft_smul φ c f z
  rw [modNorm, h, eLpNorm_const_smul]
  rfl

/-- The pairing with `0`. -/
theorem modPairing_zero_left (h : Rd d → ℂ) : modPairing φ 0 h = 0 := by
  simp [modPairing, distStft]

/-- The pairing is subtractive in the distribution. -/
theorem modPairing_sub_left {f f' : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) (hf' : MemMod φ ∞ f')
    {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    MemMod φ ∞ (f - f') ∧ modPairing φ (f - f') h = modPairing φ f h - modPairing φ f' h := by
  have h1 : f - f' = f + (-1 : ℂ) • f' := by
    rw [sub_eq_add_neg]
    congr 1
    ext ψ
    simp
  have h2 : MemMod φ ∞ ((-1 : ℂ) • f') := by
    rw [MemMod, modNorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf'
  refine ⟨?_, ?_⟩
  · have h3 : distStft φ (f - f') = distStft φ f + distStft φ ((-1 : ℂ) • f') :=
      funext fun z ↦ by rw [h1, distStft_add]; rfl
    rw [MemMod, modNorm, h3]
    refine (eLpNorm_add_le le_top).trans_lt ?_
    exact ENNReal.add_lt_top.2 ⟨hf, h2⟩
  · rw [h1, modPairing_add_left hf h2 hh, modPairing_smul_left]
    ring

/-- There is a distribution of `M^∞` that is not `0`. -/
theorem exists_memMod_ne_zero (hφ : φ ≠ 0) : ∃ f : 𝓢'(Rd d, ℂ),
    MemMod φ 1 f ∧ MemMod φ ∞ f ∧ f ≠ 0 := by
  have hφ1 := isFeichtinger_schwartz φ
  obtain ⟨f, hf⟩ := exists_isRepresentedBy hφ1.1
  have h1 : MemMod φ 1 f := (memMod_one_iff hφ f).2 ⟨φ, hφ1, hf⟩
  obtain ⟨C, hC⟩ := exists_modNorm_le_of_le hφ
  refine ⟨f, h1, (hC 1 ∞ le_rfl le_top f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h1),
    fun h0 ↦ ?_⟩
  have h2 := hf.modNorm_two (φ := φ) hφ1.1
  have h3 : modNorm φ 2 f = 0 := by
    have : distStft φ f = 0 := funext fun z ↦ by rw [h0]; simp [distStft]
    rw [modNorm, this, eLpNorm_zero]
  have h4 : eLpNorm φ 2 ≠ 0 := fun h5 ↦ by
    have h6 := (eLpNorm_eq_zero_iff two_ne_zero).1 h5
    have h7 := Measure.eq_of_ae_eq h6 φ.continuous continuous_const
    exact hφ (SchwartzMap.ext fun t ↦ by simpa using congrFun h7 t)
  exact mul_ne_zero h4 h4 (h2.symm.trans h3)

/-! ## Gabor systems with relatively separated points -/

/-- A Gabor system on a relatively separated set is a localized family. -/
theorem exists_isLocalizedFamily_of_isRelativelySeparated (φ : 𝓢(Rd d, ℂ)) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    ∃ (Φ : Phase d → ℝ≥0∞) (N : ℕ), IsLocalizedFamily φ Φ N
      (fun (_ : Unit) (a : Λ) ↦ (a : Phase d)) fun a ↦ tfShift (a : Phase d) g := by
  obtain ⟨Φ, -, h⟩ := exists_isLocalizedFamily_gabor φ hg
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
  refine ⟨Φ, N, h _ N (Loc.isRelSep_coe fun x ↦ ?_)⟩
  rw [hN]
  exact le_iSup (fun x : Phase d ↦ (Λ ∩ ball x 1).encard) x

/-- The function `x ↦ ⟨π(x) g, π(y) g⟩` is a test function, Lemma 2.1 (a). -/
theorem isAmalgamTest_conj_stft {g : Rd d → ℂ} (hg : IsFeichtinger g) (y : Phase d) :
    IsAmalgamTest fun x ↦ conj (stft g (tfShift y g) x) := by
  have hF := lemma2_1a hg (hg.tfShift y)
  have hc : Continuous fun x ↦ conj (stft g (tfShift y g) x) :=
    Complex.continuous_conj.comp hF.1
  refine ⟨hc, lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hF.2⟩
  exact eLpNorm_congr_norm_ae hc.aestronglyMeasurable hF.1.aestronglyMeasurable
    (ae_of_all _ fun y ↦ RCLike.norm_conj _)

/-- The pairing of a synthesis of the Gabor system with a time–frequency shift of the window. -/
theorem modPairing_synthesisOp_tfShift (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞)
    (y : Phase d) : modPairing φ (synthesisOp g Λ c) (tfShift y g) =
      ∑' a : Λ, c a * conj (stft g (tfShift y g) a) := by
  obtain ⟨Φ, M, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  change modPairing φ (synthesis _ c) _ = _
  rw [← (hF.hasSum_modPairing hφ hc (hg.tfShift y)).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  congr 1
  rw [stft, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

/-- The `L²` norm of a nonzero Schwartz window is positive. -/
theorem integral_norm_sq_schwartz_pos (hφ : φ ≠ 0) : 0 < ∫ t, ‖φ t‖ ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by
    by_contra h
    exact hφ (SchwartzMap.ext fun t ↦ by simpa using not_not.1 (not_exists.1 h t))
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
    ((isFeichtinger_schwartz φ).1.integrable_norm_pow two_ne_zero)]
  exact (φ.continuous.norm.pow 2).isOpen_support.measure_pos volume ⟨t, by simpa using ht⟩

/-- If `C⁻¹`-type bounds combine: from `a x ≤ b y` follows `(a / b) x ≤ y`. -/
theorem coe_div_mul_le' {a b : ℝ≥0} (hb : 0 < b) {x y : ℝ≥0∞} (h : (a : ℝ≥0∞) * x ≤ b * y) :
    ((a / b : ℝ≥0) : ℝ≥0∞) * x ≤ y := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := by simpa using hb.ne'
  rw [ENNReal.coe_div hb.ne', ← ENNReal.mul_div_right_comm,
    ENNReal.div_le_iff hb0 ENNReal.coe_ne_top, mul_comm y]
  exact h

/-! ## The Wilson basis -/

/-- A Wilson basis together with the facts on its coefficients that are used in Section 5. -/
structure WilsonSystem (φ : 𝓢(Rd d, ℂ)) where
  /-- The index set. -/
  Γ : Set (Phase d)
  /-- The basis. -/
  w : Γ → Rd d → ℂ
  /-- The constant of the norm equivalence. -/
  C : ℝ≥0
  C_pos : 0 < C
  isFeichtinger : ∀ γ, IsFeichtinger (w γ)
  synthesis_coeff : ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
    synthesis w (fun γ ↦ modPairing φ f (w γ)) = f
  synth : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : Γ → ℂ, lpNorm p c < ∞ →
    MemMod φ p (synthesis w c) ∧ MemMod φ ∞ (synthesis w c) ∧
      ∀ γ, modPairing φ (synthesis w c) (w γ) = c γ
  equiv : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
    lpNorm p (fun γ ↦ modPairing φ f (w γ)) ≤ C * modNorm φ p f ∧
      modNorm φ p f ≤ C * lpNorm p fun γ ↦ modPairing φ f (w γ)
  hasSum : ∀ c : Γ → ℂ, lpNorm ∞ c < ∞ → ∀ h : Rd d → ℂ, IsFeichtinger h →
    HasSum (fun γ ↦ c γ * ∫ t, w γ t * conj (h t)) (modPairing φ (synthesis w c) h)

/-- Wilson systems exist. -/
theorem nonempty_wilsonSystem (hφ : φ ≠ 0) : Nonempty (WilsonSystem φ) := by
  obtain ⟨g, Γ, w, hw⟩ := exists_isWilsonBasis d
  obtain ⟨ΦW, NW, hloc⟩ := hw.exists_isLocalizedFamily φ
  obtain ⟨C₁, hC₁, heq⟩ := hw.exists_norm_equiv hφ
  obtain ⟨C₂, hsyn⟩ := exists_modNorm_synthesis_le hφ hloc.norm_lt_top NW (Fin d → ℤˣ)
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  refine ⟨⟨Γ, w, C₁, hC₁, hloc.isFeichtinger hφ, fun f hf ↦ hw.synthesis_coeff hφ hf,
    fun p hp c hc ↦ ?_, heq, fun c hc h hh ↦ hloc.hasSum_modPairing hφ hc hh⟩⟩
  have h1 : MemMod φ p (synthesis w c) :=
    (hsyn hloc p hp c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)
  exact ⟨h1, (hC₃ _ _ hp le_top _).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h1),
    hw.coeff_synthesis hφ (Loc.lpE_lt_top_of_le hp le_top hc)⟩

namespace WilsonSystem

/-- The matrix `⟨π(a) g, w_γ⟩`. -/
def matrix (W : WilsonSystem φ) (g : Rd d → ℂ) (Λ : Set (Phase d)) (γ : W.Γ) (a : Λ) : ℂ :=
  ∫ t, tfShift (a : Phase d) g t * conj (W.w γ t)

/-- The columns of the matrix are bounded in `ℓ¹`. -/
theorem exists_tsum_matrix_le (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) (Λ : Set (Phase d)) :
    ∃ M : ℝ≥0, ∀ a : Λ, ∑' γ, ‖W.matrix g Λ γ a‖ₑ ≤ M := by
  have hfin : eLpNorm (stft φ g) 1 < ∞ :=
    (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hg.1).1 hg)).eLpNorm_lt_top
  refine ⟨W.C * (eLpNorm (stft φ g) 1).toNNReal, fun a ↦ ?_⟩
  have ha := hg.tfShift (a : Phase d)
  obtain ⟨f, hf⟩ := exists_isRepresentedBy ha.1
  have hnorm : modNorm φ 1 f = eLpNorm (stft φ g) 1 := by
    have h1 : distStft φ f = stft φ (tfShift (a : Phase d) g) := funext hf.distStft_eq
    rw [modNorm, h1]
    have hc := continuous_stft (isFeichtinger_schwartz φ).1 hg.1
    have h2 : (fun z ↦ ‖stft φ (tfShift (a : Phase d) g) z‖) =
        (fun z ↦ ‖stft φ g z‖) ∘ fun z ↦ z - (a : Phase d) :=
      funext fun z ↦ norm_stft_tfShift _ _ _ _
    have h3 : AEStronglyMeasurable (stft φ (tfShift (a : Phase d) g)) :=
      (continuous_stft (isFeichtinger_schwartz φ).1 ha.1).aestronglyMeasurable
    rw [← eLpNorm_norm _ h3, h2, eLpNorm_comp_measurePreserving
      hc.norm.aestronglyMeasurable (measurePreserving_sub_right volume (a : Phase d)),
      eLpNorm_norm _ hc.aestronglyMeasurable]
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  have h1 : MemMod φ 1 f := by rw [MemMod, hnorm]; exact hfin
  have hinf : MemMod φ ∞ f :=
    (hC₃ 1 ∞ le_rfl le_top f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h1)
  have h2 := (W.equiv 1 le_rfl f hinf).1
  rw [hnorm, Loc.lpNorm_eq_lpE] at h2
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hfin.ne]
  have h3 : ∀ γ, ‖W.matrix g Λ γ a‖ₑ = ‖modPairing φ f (W.w γ)‖ₑ := fun γ ↦ by
    rw [hf.modPairing_eq hφ ha.1 (W.isFeichtinger γ).1]
    rfl
  refine le_of_eq_of_le ?_ h2
  simp only [h3, Loc.lpE, ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, ENNReal.rpow_one,
    div_one]

/-- The transpose of the matrix: `conj ⟨u, π(a) g⟩ = ∑ A_{γa} b_γ` for
`u = ∑ conj (b_γ) w_γ`. -/
theorem tsum_matrix_mul (W : WilsonSystem φ) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (Λ : Set (Phase d)) {b : W.Γ → ℂ} (hb : lpNorm ∞ b < ∞) (a : Λ) :
    ∑' γ, W.matrix g Λ γ a * b γ =
      conj (modPairing φ (synthesis W.w fun γ ↦ conj (b γ)) (tfShift (a : Phase d) g)) := by
  have hb' : lpNorm ∞ (fun γ ↦ conj (b γ)) < ∞ := by
    rwa [lpNorm_congr_norm ∞ fun γ ↦ RCLike.norm_conj (b γ)]
  have h := (W.hasSum _ hb' _ (hg.tfShift (a : Phase d))).map (starRingEnd ℂ)
    Complex.continuous_conj
  rw [← h.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  simp only [Function.comp_apply, map_mul, RCLike.conj_conj, ← integral_conj, matrix]
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

/-- The Wilson coefficients of a synthesis of the Gabor system are given by the matrix. -/
theorem coeff_synthesisOp (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ}
    (hc : lpNorm ∞ c < ∞) :
    MemMod φ ∞ (synthesisOp g Λ c) ∧
      ∀ γ, modPairing φ (synthesisOp g Λ c) (W.w γ) = ∑' a, W.matrix g Λ γ a * c a := by
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  obtain ⟨C, hC⟩ := exists_modNorm_synthesis_le hφ hF.norm_lt_top N Unit
  refine ⟨(hC hF ∞ le_top c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc), fun γ ↦ ?_⟩
  change modPairing φ (synthesis _ c) _ = _
  rw [← (hF.hasSum_modPairing hφ hc (W.isFeichtinger γ)).tsum_eq]
  exact tsum_congr fun a ↦ mul_comm _ _

/-- The matrix `⟨w_γ, π(a) g⟩`, with the rows indexed by `Λ`. -/
def transposeMatrix (W : WilsonSystem φ) (g : Rd d → ℂ) (Λ : Set (Phase d)) (a : Λ) (γ : W.Γ) :
    ℂ :=
  ∫ t, W.w γ t * conj (tfShift (a : Phase d) g t)

/-- `⟨∑ e_γ w_γ, h⟩ = ∑ ⟨w_γ, h⟩ e_γ`. -/
theorem modPairing_synthesis_eq_tsum (W : WilsonSystem φ) {e : W.Γ → ℂ} (he : lpNorm ∞ e < ∞)
    {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    modPairing φ (synthesis W.w e) h = ∑' γ, (∫ t, W.w γ t * conj (h t)) * e γ := by
  rw [← (W.hasSum e he h hh).tsum_eq]
  exact tsum_congr fun γ ↦ mul_comm _ _

/-- The columns of `⟨w_γ, π(a) g⟩`, as functions of `a`, are bounded in `ℓ¹`. -/
theorem exists_tsum_transpose_le (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    ∃ M : ℝ≥0, ∀ γ : W.Γ, ∑' a, ‖W.transposeMatrix g Λ a γ‖ₑ ≤ M := by
  classical
  obtain ⟨C, hC⟩ := exists_lpNorm_analysisOp_le (d := d) hφ
  have hfin : eLpNorm (stft φ g) 1 < ∞ :=
    (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hg.1).1 hg)).eLpNorm_lt_top
  have hrel : (rel Λ : ℝ≥0∞) < ∞ := by
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
    rw [← hN]
    exact ENNReal.natCast_lt_top N
  set B : ℝ≥0∞ := C * rel Λ * eLpNorm (stft φ g) 1 * W.C with hB
  have hBtop : B ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    ENNReal.coe_lt_top hrel) hfin) ENNReal.coe_lt_top).ne
  refine ⟨B.toNNReal, fun γ ↦ ?_⟩
  set e : W.Γ → ℂ := Pi.single γ 1 with he
  have he1 : lpNorm 1 e = 1 := by
    have h1 : ∀ b : W.Γ, b ≠ γ → ‖e b‖ₑ = 0 := fun b hb ↦ by simp [he, hb]
    simp only [lpNorm, ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, ENNReal.rpow_one,
      div_one]
    rw [tsum_eq_single _ h1]
    simp [he]
  obtain ⟨-, hfinf, hfc⟩ := W.synth 1 le_rfl e (he1.trans_lt ENNReal.one_lt_top)
  set f := synthesis W.w e with hf
  have hfnorm : modNorm φ 1 f ≤ W.C := by
    have h1 := (W.equiv 1 le_rfl f hfinf).2
    rwa [funext hfc, he1, mul_one] at h1
  have heinf : lpNorm ∞ e < ∞ :=
    (lpNorm_top_le le_rfl e).trans_lt (he1.trans_lt ENNReal.one_lt_top)
  have hval : ∀ a : Λ, analysisOp φ g Λ f a = W.transposeMatrix g Λ a γ := fun a ↦ by
    change modPairing φ f (tfShift (a : Phase d) g) = _
    rw [hf, W.modPairing_synthesis_eq_tsum heinf (hg.tfShift _), tsum_eq_single γ]
    · simp [he, transposeMatrix]
    · intro b hb
      simp [he, hb]
  have h2 := hC g 1 Λ f hg le_rfl hΛ
  rw [funext hval] at h2
  rw [ENNReal.coe_toNNReal hBtop, hB]
  refine le_of_eq_of_le ?_ (h2.trans (mul_le_mul_right hfnorm _))
  simp only [lpNorm, ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, ENNReal.rpow_one,
    div_one]

/-- The transpose of `⟨w_γ, π(a) g⟩` is the conjugate of the Wilson coefficients of the synthesis
of the conjugate sequence. -/
theorem tsum_transpose_mul (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {b : Λ → ℂ}
    (hb : lpNorm ∞ b < ∞) (γ : W.Γ) :
    ∑' a, W.transposeMatrix g Λ a γ * b a =
      conj (modPairing φ (synthesisOp g Λ fun a ↦ conj (b a)) (W.w γ)) := by
  have hb' : lpNorm ∞ (fun a ↦ conj (b a)) < ∞ := by
    rwa [lpNorm_congr_norm ∞ fun a ↦ RCLike.norm_conj (b a)]
  rw [(W.coeff_synthesisOp hφ hg hΛ hb').2, Complex.conj_tsum]
  refine tsum_congr fun a ↦ ?_
  simp only [map_mul, RCLike.conj_conj, ← integral_conj, matrix, transposeMatrix]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

end WilsonSystem

end GaborDeformation
