/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Wilson.Space
public import GaborDeformation.TimeFrequency.Operators

/-!
# Wilson bases and modulation spaces (Appendix A.2)

The coefficient operator of a Wilson basis is an isomorphism from `M^p(ℝ^d)` onto `ℓ^p(Γ)` for every
`p ∈ [1, ∞]`, with bounds that do not depend on `p`.

## Implementation notes

The envelope of a Wilson basis is obtained from the one of Gabor systems with window `g`. In
`synthesis_coeff` the expansion `V_φ h = ∑ a_γ V_φ w_γ` holds pointwise (Parseval) and is
integrated term by term against `V_φ f`; this is the absolute convergence of `∑ a_γ w_γ` in `M¹`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)} {g : 𝓢(Rd d, ℂ)} {Γ : Set (Phase d)} {w : Γ → Rd d → ℂ}

/-- The reflection `(x, ξ) ↦ (x, σ ξ)` of the phase space. -/
def reflectFreq (σ : Fin d → ℤˣ) (z : Phase d) : Phase d := Phase.mk z.pos (reflect σ z.freq)

/-- A ball of radius `1` contains at most `7^{2d}` indices of a Wilson basis. -/
private theorem IsWilsonBasis.encard_le (hw : IsWilsonBasis g Γ w) (x : Phase d) :
    (Γ ∩ ball x 1).encard ≤ (7 ^ (2 * d) : ℕ) := by
  have hint : ∀ z ∈ Γ, ∀ j : Fin d ⊕ Fin d, (⌊2 * z j⌋ : ℝ) = 2 * z j := by
    intro z hz j
    obtain ⟨m, hm⟩ : ∃ m : ℤ, 2 * z j = m := by
      rcases j with i | i
      · obtain ⟨n, hn⟩ := (hw.subset z hz i).1
        change z (Sum.inl i) = n / 2 at hn
        exact ⟨n, by rw [hn]; ring⟩
      · obtain ⟨l, hl⟩ := (hw.subset z hz i).2
        change z (Sum.inr i) = l at hl
        exact ⟨2 * l, by rw [hl]; push_cast; ring⟩
    rw [hm, Int.floor_intCast]
  set t : Finset (Fin d ⊕ Fin d → ℤ) :=
    Fintype.piFinset fun j ↦ Finset.Icc (⌊2 * x j⌋ - 3) (⌊2 * x j⌋ + 3)
  have ht : t.card = 7 ^ (2 * d) := by
    have h7 : ∀ a : ℤ, (Finset.Icc (a - 3) (a + 3)).card = 7 := fun a ↦ by
      rw [Int.card_Icc, show a + 3 + 1 - (a - 3) = 7 by ring]
      rfl
    simp only [t, Fintype.card_piFinset, h7, Finset.prod_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, two_mul]
  have h : (Γ ∩ ball x 1).encard ≤ (t : Set (Fin d ⊕ Fin d → ℤ)).encard := by
    refine encard_le_encard_of_injOn (f := fun z j ↦ ⌊2 * z j⌋) (fun z hz ↦ ?_)
      fun z hz z' hz' h ↦ ?_
    · rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      have h1 : |z j - x j| < 1 := by
        have h2 := PiLp.norm_apply_le (z - x) j
        rw [Real.norm_eq_abs] at h2
        exact h2.trans_lt (mem_ball_iff_norm.1 hz.2)
      obtain ⟨h3, h4⟩ := abs_lt.1 h1
      have h5 := hint z hz.1 j
      have h6 := Int.floor_le (2 * x j)
      have h7 := Int.lt_floor_add_one (2 * x j)
      rw [Finset.mem_Icc]
      constructor
      · have : ((⌊2 * x j⌋ - 3 : ℤ) : ℝ) ≤ (⌊2 * z j⌋ : ℝ) := by
          rw [h5]; push_cast; linarith
        exact_mod_cast this
      · have : (⌊2 * z j⌋ : ℝ) < ((⌊2 * x j⌋ + 3 + 1 : ℤ) : ℝ) := by
          rw [h5]; push_cast; linarith
        exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    · ext j
      have h1 := hint z hz.1 j
      have h2 := hint z' hz'.1 j
      have h3 : ⌊2 * z j⌋ = ⌊2 * z' j⌋ := congrFun h j
      rw [h3, h2] at h1
      linarith
  rwa [encard_coe_eq_coe_finsetCard, ht] at h

/-- The index set of a Wilson basis is relatively separated. -/
theorem IsWilsonBasis.isRelativelySeparated (hw : IsWilsonBasis g Γ w) :
    IsRelativelySeparated Γ :=
  (iSup_le hw.encard_le).trans_lt (ENat.natCast_lt_top _)

/-- The index set of a Wilson basis is relatively separated, with constant `7^{2d}`. -/
private theorem IsWilsonBasis.isRelSep (hw : IsWilsonBasis g Γ w) :
    Loc.IsRelSep (7 ^ (2 * d)) ((↑) : Γ → Phase d) := fun z ↦ by
  rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
  exact hw.encard_le z

/-- Reflections of the frequencies are isometries. -/
private theorem dist_reflectFreq (σ : Fin d → ℤˣ) (a b : Phase d) :
    dist (reflectFreq σ a) (reflectFreq σ b) = dist a b := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : ∀ c : Phase d, reflectFreq σ c (Sum.inr i) = ((σ i : ℤ) : ℝ) * c (Sum.inr i) :=
    fun c ↦ rfl
  have h1 : |((σ i : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
  rw [h, h, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, h1, one_mul]

/-- Reflections of the frequencies are involutions. -/
private theorem reflectFreq_reflectFreq (σ : Fin d → ℤˣ) (a : Phase d) :
    reflectFreq σ (reflectFreq σ a) = a := by
  ext j
  rcases j with i | i
  · rfl
  · change ((σ i : ℤ) : ℝ) * (((σ i : ℤ) : ℝ) * a (Sum.inr i)) = a (Sum.inr i)
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]

/-- Reflections of the frequencies preserve relative separation. -/
private theorem isRelSep_reflectFreq {J : Type*} {N : ℕ} {y : J → Phase d} (hy : Loc.IsRelSep N y)
    (σ : Fin d → ℤˣ) : Loc.IsRelSep N fun j ↦ reflectFreq σ (y j) := by
  intro z
  have h : (fun j ↦ reflectFreq σ (y j)) ⁻¹' ball z 1 = y ⁻¹' ball (reflectFreq σ z) 1 := by
    ext j
    simp only [mem_preimage, mem_ball]
    rw [← dist_reflectFreq σ (y j), reflectFreq_reflectFreq]
  rw [h]
  exact hy _

/-- The functions of a Wilson basis are in `L²`. -/
private theorem IsWilsonBasis.memLp (hw : IsWilsonBasis g Γ w) (γ : Γ) : MemLp (w γ) 2 := by
  obtain ⟨α, C, -, h⟩ := hw.exists_coeff
  rw [h γ]
  exact memLp_finsetSum' _ fun σ _ ↦ (memLp_tfShift (g.memLp 2 two_ne_zero) _).const_smul _

/-- A Wilson basis is a localized family. -/
theorem IsWilsonBasis.exists_isLocalizedFamily (φ : 𝓢(Rd d, ℂ)) (hw : IsWilsonBasis g Γ w) :
    ∃ (Φ : Phase d → ℝ≥0∞) (N : ℕ), IsLocalizedFamily φ Φ N
      (fun (σ : Fin d → ℤˣ) (γ : Γ) ↦ reflectFreq σ (γ : Phase d)) w := by
  obtain ⟨Φ, hΦ, h⟩ := exists_isLocalizedFamily_gabor φ (isFeichtinger_schwartz g)
  obtain ⟨α, C, hα, hwα⟩ := hw.exists_coeff
  have hshift : ∀ u z : Phase d, ‖stft φ (tfShift u g) z‖ₑ ≤ Φ (z - u) := fun u z ↦ by
    have hu : Loc.IsRelSep 1 fun _ : Unit ↦ u := fun _ ↦
      (encard_le_encard (subset_univ _)).trans (by simp)
    simpa using (h (fun _ : Unit ↦ u) 1 hu).le () z
  refine ⟨fun z ↦ ENNReal.ofReal C * Φ z, 7 ^ (2 * d),
    ⟨hw.memLp, fun σ ↦ isRelSep_reflectFreq hw.isRelSep σ, ?_, fun γ z ↦ ?_⟩⟩
  · rw [Loc.amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hΦ
  have hsum : stft φ (w γ) z = ∑ σ : Fin d → ℤˣ,
      α γ σ * stft φ (tfShift (reflectFreq σ (γ : Phase d)) g) z := by
    have hi : ∀ σ : Fin d → ℤˣ, Integrable fun t ↦
        α γ σ * (tfShift (reflectFreq σ (γ : Phase d)) g t * conj (tfShift z φ t)) := fun σ ↦
      ((memLp_tfShift (g.memLp 2 two_ne_zero) _).integrable_mul
        (memLp_tfShift (φ.memLp 2 two_ne_zero) z).star).const_mul _
    simp only [stft, ← integral_const_mul]
    rw [← integral_finsetSum _ fun σ _ ↦ hi σ]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [hwα γ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
    rfl
  rw [hsum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  rw [eNorm_mul]
  refine mul_le_mul' ?_ (hshift _ _)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hα γ σ)

/-- The expansion of the scalar product of `L²` in a Wilson basis. -/
private theorem IsWilsonBasis.hasSum_inner (hw : IsWilsonBasis g Γ w) {h k : Rd d → ℂ}
    (hh : MemLp h 2) (hk : MemLp k 2) :
    HasSum (fun γ ↦ (∫ t, h t * conj (w γ t)) * ∫ t, w γ t * conj (k t))
      (∫ t, h t * conj (k t)) := by
  set v : Γ → Lp ℂ 2 (volume : Measure (Rd d)) := fun γ ↦ (hw.memLp γ).toLp (w γ)
  have hv : Orthonormal ℂ v := by
    classical
    rw [orthonormal_iff_ite]
    intro γ γ'
    rw [inner_toLp_eq_integral_mul_conj]
    split_ifs with h'
    · subst h'
      exact hw.integral_sq γ
    · exact hw.integral_eq_zero γ' γ (Ne.symm h')
  have hbot : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
    rw [Submodule.mem_orthogonal] at hu
    have h0 : ∀ γ, ∫ t, u t * conj (w γ t) = 0 := fun γ ↦ by
      have h1 := hu _ (Submodule.subset_span ⟨γ, rfl⟩)
      rwa [← Lp.toLp_coeFn u (Lp.memLp u), inner_toLp_eq_integral_mul_conj] at h1
    have h2 := hw.parseval u (Lp.memLp u)
    simp only [h0, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      tsum_zero] at h2
    rw [← norm_eq_zero, Lp.norm_def, (pow_eq_zero_iff two_ne_zero).1 h2.symm,
      ENNReal.toReal_zero]
  have := (HilbertBasis.mkOfOrthogonalEqBot hv hbot).hasSum_inner_mul_inner
    (hk.toLp k) (hh.toLp h)
  simp only [HilbertBasis.coe_mkOfOrthogonalEqBot, v, inner_toLp_eq_integral_mul_conj] at this
  exact this.congr_fun fun γ ↦ mul_comm _ _

/-- The synthesis of the Wilson coefficients of `f ∈ M^∞` is `f`. -/
theorem IsWilsonBasis.synthesis_coeff (hφ : φ ≠ 0) (hw : IsWilsonBasis g Γ w) {f : 𝓢'(Rd d, ℂ)}
    (hf : MemMod φ ∞ f) : synthesis w (fun γ ↦ modPairing φ f (w γ)) = f := by
  obtain ⟨Φ, N, hF⟩ := hw.exists_isLocalizedFamily φ
  obtain ⟨C, hC⟩ := exists_lpNorm_modPairing_le hF.norm_lt_top N (Fin d → ℤˣ)
  refine IsSynthesis.eq_synthesis fun ψ ↦ ?_
  set h : Rd d → ℂ := fun t ↦ conj (ψ t)
  have hh : IsFeichtinger h :=
    isFeichtinger_schwartz (SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) ψ)
  obtain ⟨k, hk⟩ := exists_isRepresentedBy hh.1
  set a : Γ → ℂ := fun γ ↦ modPairing φ k (w γ)
  have ha : ∀ γ, a γ = ∫ t, h t * conj (w γ t) := fun γ ↦ hk.modPairing_eq hφ hh.1 (hw.memLp γ)
  have ha1 : Summable fun γ ↦ ‖a γ‖ := by
    have h1 : lpNorm 1 a < ∞ := (hC hF 1 le_rfl k).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top ((memMod_one_iff hφ k).2 ⟨h, hh, hk⟩))
    simp only [lpNorm, ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, ENNReal.rpow_one,
      div_one] at h1
    exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 h1.ne)
  have : Countable Γ := (hF.relSep 1).countable
  have hFM : ∀ γ, Integrable (stft φ (w γ)) := fun γ ↦
    (isFeichtinger_iff hφ (hF.memLp γ)).1 (hF.isFeichtinger hφ γ)
  set K : ℝ≥0∞ := ∑ _σ : Fin d → ℤˣ, Loc.amalgamNorm Φ
  have hK : K ≠ ∞ := ENNReal.sum_ne_top.2 fun _ _ ↦ hF.norm_lt_top.ne
  have hL1 : ∀ γ, ∫ z, ‖stft φ (w γ) z‖ ≤ K.toReal := fun γ ↦ by
    rw [integral_norm_eq_lintegral_eNorm (hFM γ).aestronglyMeasurable]
    refine ENNReal.toReal_mono hK ((lintegral_mono fun z ↦ (hF.le γ z).trans
      (Finset.sum_le_sum fun σ _ ↦ Loc.le_sup1 Φ _)).trans_eq ?_)
    have hm : Measurable (Loc.sup1 Φ) := Loc.measurable_sup1 Φ
    rw [lintegral_finsetSum _ fun σ _ ↦ by fun_prop]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [lintegral_sub_right_eq_self (Loc.sup1 Φ), Loc.amalgamNorm_eq]
  set M : ℝ := (modNorm φ ∞ f).toReal
  have hM : ∀ᵐ z, ‖distStft φ f z‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := distStft φ f) (μ := volume)] with z hz
    rw [← toReal_eNorm]
    refine ENNReal.toReal_mono (ne_of_lt hf) (hz.trans_eq ?_)
    rw [modNorm, eLpNorm_exponent_top (continuous_distStft φ f).aestronglyMeasurable]
  set G : Γ → Phase d → ℂ := fun γ z ↦ distStft φ f z * conj (a γ * stft φ (w γ) z)
  have hG : ∀ γ, Integrable (G γ) := fun γ ↦ by
    refine Integrable.bdd_mul (c := M) ?_ (continuous_distStft φ f).aestronglyMeasurable hM
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp ((hFM γ).const_mul (a γ))
  have hGsum : Summable fun γ ↦ ∫ z, ‖G γ z‖ := by
    refine Summable.of_nonneg_of_le (fun γ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun γ ↦ ?_) (ha1.mul_left (M * K.toReal))
    have : 0 ≤ M := ENNReal.toReal_nonneg
    calc ∫ z, ‖G γ z‖ ≤ ∫ z, M * ‖a γ‖ * ‖stft φ (w γ) z‖ := by
          refine integral_mono_ae (hG γ).norm ((hFM γ).norm.const_mul _) ?_
          filter_upwards [hM] with z hz
          simp only [G, norm_mul, RCLike.norm_conj, mul_assoc]
          exact mul_le_mul_of_nonneg_right hz (by positivity)
      _ ≤ M * ‖a γ‖ * K.toReal := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hL1 γ) (by positivity)
      _ = M * K.toReal * ‖a γ‖ := by ring
  have hpt : ∀ z, ∑' γ, G γ z = distStft φ f z * conj (stft φ h z) := fun z ↦ by
    have h1 : HasSum (fun γ ↦ a γ * stft φ (w γ) z) (stft φ h z) := by
      simp only [ha]
      exact hw.hasSum_inner hh.1 (memLp_tfShift (φ.memLp 2 two_ne_zero) z)
    exact ((Complex.hasSum_conj'.2 h1).mul_left _).tsum_eq
  have h2 := hasSum_integral_of_summable_integral_norm hG hGsum
  simp_rw [hpt] at h2
  rw [← modPairing_conj_schwartz hφ f ψ]
  refine (h2.mul_left ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹).congr_fun fun γ ↦ ?_
  have h3 : conj (a γ) = ∫ t, w γ t * ψ t := by
    rw [ha, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [h, map_mul, Complex.conj_conj, mul_comm]
  have h4 : ∫ z, G γ z = conj (a γ) * ∫ z, distStft φ f z * conj (stft φ (w γ) z) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [G, map_mul]
    ring
  rw [← h3, h4, modPairing]
  ring

/-- The Wilson coefficients of the synthesis of a bounded sequence are the sequence. -/
theorem IsWilsonBasis.coeff_synthesis (hφ : φ ≠ 0) (hw : IsWilsonBasis g Γ w) {c : Γ → ℂ}
    (hc : lpNorm ∞ c < ∞) (γ : Γ) : modPairing φ (synthesis w c) (w γ) = c γ := by
  obtain ⟨Φ, N, hF⟩ := hw.exists_isLocalizedFamily φ
  refine (hF.hasSum_modPairing hφ hc (hF.isFeichtinger hφ γ)).unique ?_
  have h := hasSum_single (f := fun j ↦ c j * ∫ t, w j t * conj (w γ t)) γ fun j hj ↦ by
    rw [hw.integral_eq_zero j γ hj, mul_zero]
  rwa [hw.integral_sq, mul_one] at h

/-- **The coefficient operator is an isomorphism** from `M^p` onto `ℓ^p`, uniformly in `p`. -/
theorem IsWilsonBasis.exists_norm_equiv (hφ : φ ≠ 0) (hw : IsWilsonBasis g Γ w) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
      lpNorm p (fun γ ↦ modPairing φ f (w γ)) ≤ C * modNorm φ p f ∧
        modNorm φ p f ≤ C * lpNorm p fun γ ↦ modPairing φ f (w γ) := by
  obtain ⟨Φ, N, hF⟩ := hw.exists_isLocalizedFamily φ
  obtain ⟨C₁, h1⟩ := exists_lpNorm_modPairing_le hF.norm_lt_top N (Fin d → ℤˣ)
  obtain ⟨C₂, h2⟩ := exists_modNorm_synthesis_le hφ hF.norm_lt_top N (Fin d → ℤˣ)
  have hC : 0 < C₁ + C₂ + 1 := by positivity
  refine ⟨C₁ + C₂ + 1, hC, fun p hp f hf ↦ ⟨?_, ?_⟩⟩
  · refine (h1 hF p hp f).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
    exact le_add_right (le_add_right le_rfl)
  set c : Γ → ℂ := fun γ ↦ modPairing φ f (w γ)
  rcases eq_top_or_lt_top (lpNorm p c) with h | h
  · rw [h, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC.ne')]
    exact le_top
  have h3 := h2 hF p hp c h
  rw [hw.synthesis_coeff hφ hf] at h3
  refine h3.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 ?_) _)
  exact le_add_right (le_add_left le_rfl)

end GaborDeformation
