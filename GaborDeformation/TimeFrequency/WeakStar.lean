/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Pairing
import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Weak-star convergence and duality of modulation spaces (Section 2.4)

Lemma 2.1 (b) and (c), the weak-star compactness of bounded sequences, and the dualities
`(M¹)* = M^∞` and `(M⁰)* = M¹`.

## Implementation notes

* The proofs are those of the paper: equicontinuity from the strong continuity of the shifts on
  `M¹`, formula (19) and dominated convergence, Arzelà–Ascoli for the compactness.
* In the dualities the functional is restricted to `𝓢` and extended by density; the integrability of
  `V_φ f` in `(M⁰)* = M¹` is obtained by testing against smooth functions bounded by `1`.
* The hypothesis `f ∈ M^∞` of `TendstoWeakStar.tendsto_modStft` is not needed logically (it follows
  the argument through Lemma 2.1 (b)).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-! ## Auxiliary facts -/

/-- A uniform bound for `V_g f`, for `f` in a bounded set of `M^∞`. -/
private theorem exists_forall_norm_modStft_le (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (M : ℝ≥0) : ∃ C : ℝ, ∀ f : 𝓢'(Rd d, ℂ), modNorm φ ∞ f ≤ M →
      ∀ z, ‖modStft φ g f z‖ ≤ C := by
  have hi : Integrable (stft g φ) := hg.integrable_stft (isFeichtinger_schwartz φ)
  set N := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (integral_norm_sq_pos_of_ne_zero hφ)).ne'
  set B := (M : ℝ≥0∞) * (∫⁻ w, ‖stft g φ w‖ₑ) / N with hB
  have hBt : B ≠ ∞ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hi.2.ne) hN0
  refine ⟨B.toReal, fun f hf z ↦ ?_⟩
  have key : ‖modStft φ g f z‖ₑ ≤ B := by
    rw [hB, ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl ENNReal.ofReal_ne_top)]
    refine (enorm_modStft_mul_le f g z).trans ?_
    calc ∫⁻ w, ‖distStft φ f w‖ₑ * ‖stft g φ (z - w)‖ₑ
        ≤ ∫⁻ w, (M : ℝ≥0∞) * ‖stft g φ (z - w)‖ₑ := lintegral_mono fun w ↦
          mul_le_mul_left ((enorm_distStft_le_modNorm_top f w).trans hf) _
      _ = (M : ℝ≥0∞) * ∫⁻ w, ‖stft g φ w‖ₑ := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
            lintegral_sub_left_eq_self (fun w ↦ ‖stft g φ w‖ₑ)]
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hBt key

/-- The transforms of a bounded set of `M^∞` are equicontinuous. -/
private theorem equicontinuous_modStft (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M) :
    Equicontinuous fun n ↦ modStft φ g (fs n) := by
  intro z
  refine Metric.equicontinuousAt_iff_right.2 fun ε hε ↦ ?_
  have h2 : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.2 (half_pos hε)
  filter_upwards [exists_forall_enorm_modStft_sub_le hφ hg M z h2] with w hw n
  have h3 := hw (fs n) (hfs n)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (half_pos hε).le] at h3
  rw [dist_comm, dist_eq_norm]
  exact h3.trans_lt (half_lt_self hε)

/-- Pointwise convergence of the transforms of a bounded sequence of `M^∞` is uniform on compact
sets. -/
private theorem tendstoUniformlyOn_modStft (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M) {F : Phase d → ℂ}
    (h : ∀ z, Tendsto (fun n ↦ modStft φ g (fs n) z) atTop (𝓝 (F z))) {K : Set (Phase d)}
    (hK : IsCompact K) : TendstoUniformlyOn (fun n ↦ modStft φ g (fs n)) F atTop K := by
  have he := equicontinuous_modStft hφ hg hfs
  have key := (EquicontinuousOn.tendsto_uniformOnFun_iff_pi' (𝔖 := {K})
    (F := fun n ↦ modStft φ g (fs n)) (by simpa using hK)
    (by simpa using he.equicontinuousOn K) atTop F).2 (by
      rw [tendsto_pi_nhds]
      exact fun z ↦ h z)
  exact UniformOnFun.tendsto_iff_tendstoUniformlyOn.1 key K rfl

/-- A function of `M¹` gives a distribution of `M¹` and of `M⁰`. -/
private theorem memMod_of_isRepresentedBy (hφ : φ ≠ 0) {h : Rd d → ℂ} (hh : IsFeichtinger h)
    {H : 𝓢'(Rd d, ℂ)} (hH : IsRepresentedBy H h) : MemMod φ 1 H ∧ MemModZero φ H := by
  have e : distStft φ H = stft φ h := funext fun z ↦ hH.distStft_eq z
  have h1 : MemMod φ 1 H := by
    rw [MemMod, modNorm, e]
    exact (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hh.1).1 hh)).eLpNorm_lt_top
  have htop : MemMod φ ∞ H := by
    obtain ⟨C, hC⟩ := exists_modNorm_le_of_le hφ
    exact (hC 1 ∞ le_rfl le_top H).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top h1)
  refine ⟨h1, htop, ?_⟩
  have hφ2 := φ.memLp 2 two_ne_zero
  set N := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (integral_norm_sq_pos_of_ne_zero hφ)).ne'
  have hint : ∫⁻ w, ‖distStft φ H w‖ₑ ≠ ∞ := by
    have h' : Integrable (distStft φ H) := by
      rw [e]
      exact (isFeichtinger_iff hφ hh.1).1 hh
    exact h'.2.ne
  have : (cocompact (Phase d)).IsCountablyGenerated := by
    rw [← Metric.cobounded_eq_cocompact]
    infer_instance
  have h0 : Tendsto (stft φ φ) (cocompact (Phase d)) (𝓝 0) := by
    obtain ⟨V, hV⟩ := exists_stftCLM φ
    rw [← hV]
    exact (V φ).toZeroAtInfty.zero_at_infty'
  set B := eLpNorm φ 2 * eLpNorm φ 2
  have hBt : B ≠ ∞ := ENNReal.mul_ne_top hφ2.eLpNorm_lt_top.ne hφ2.eLpNorm_lt_top.ne
  have hlim : Tendsto (fun z ↦ ∫⁻ w, ‖distStft φ H w‖ₑ * ‖stft φ φ (z - w)‖ₑ)
      (cocompact (Phase d)) (𝓝 (∫⁻ _ : Phase d, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun w ↦ ‖distStft φ H w‖ₑ * B)
      (.of_forall fun z ↦ ?_) (.of_forall fun z ↦ .of_forall fun w ↦ ?_) ?_
      (.of_forall fun w ↦ ?_)
    · exact (continuous_distStft φ H).measurable.eNorm.mul
        (((continuous_stft hφ2 hφ2).comp (continuous_const.sub continuous_id)).measurable.eNorm)
    · exact mul_le_mul_right (enorm_stft_le hφ2 hφ2 _) _
    · rw [lintegral_mul_const' _ _ hBt]
      exact ENNReal.mul_ne_top hint hBt
    · have ht : Tendsto (fun z : Phase d ↦ z - w) (cocompact _) (cocompact _) :=
        (Homeomorph.subRight w).isClosedEmbedding.tendsto_cocompact
      have := ENNReal.Tendsto.const_mul (a := ‖distStft φ H w‖ₑ) (h0.comp ht).eNorm
        (Or.inr eNorm_ne_top)
      simpa using this
  rw [lintegral_zero] at hlim
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h5 : Tendsto (fun z ↦ ‖distStft φ H z‖ₑ) (cocompact (Phase d)) (𝓝 0) := by
    have h6 := ENNReal.Tendsto.div_const (b := N) hlim (Or.inr hN0)
    rw [ENNReal.zero_div] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ ↦ zero_le)
      fun z ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl ENNReal.ofReal_ne_top)]
    exact enorm_distStft_mul_le φ φ H z
  have h7 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h5
  simpa [Function.comp_def] using h7

private theorem distPairing_eq_modPairing {f H : 𝓢'(Rd d, ℂ)} {h : Rd d → ℂ}
    (hH : IsRepresentedBy H h) : distPairing φ f H = modPairing φ f h := by
  simp only [distPairing, modPairing, hH.distStft_eq]

private theorem not_ae_eq_zero_of_ne_zero {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) :
    ¬ ⇑φ =ᵐ[volume] 0 := fun h ↦
  hφ (SchwartzMap.ext (congrFun ((φ.continuous.ae_eq_iff_eq volume continuous_zero).1 h)))

private theorem modStft_window (hφ : φ ≠ 0) (f : 𝓢'(Rd d, ℂ)) :
    modStft φ φ f = distStft φ f :=
  funext fun z ↦ modStft_schwartz hφ φ f z

private theorem integrable_distStft {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ 1 f) :
    Integrable (distStft φ f) :=
  memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hf)

/-- **Lemma 2.1 (b).** -/
theorem lemma2_1b (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) (hg0 : ¬ g =ᵐ[volume] 0)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M)
    (hf : MemMod φ ∞ f) :
    TendstoWeakStar φ fs f ↔ ∀ K : Set (Phase d), IsCompact K →
      TendstoUniformlyOn (fun n ↦ modStft φ g (fs n)) (modStft φ g f) atTop K := by
  constructor
  · intro h K hK
    exact tendstoUniformlyOn_modStft hφ hg hfs (fun z ↦ h _ (hg.tfShift z)) hK
  · intro h k hk
    have hG : ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 fun h0 ↦ hg0 ?_
      have h1 := (integral_eq_zero_iff_of_nonneg_ae (μ := volume)
        (.of_forall fun t ↦ sq_nonneg ‖g t‖) (hg.1.integrable_norm_pow two_ne_zero)).1 h0
      exact h1.mono fun t ht ↦ by simpa using ht
    have hfs' (n : ℕ) : MemMod φ ∞ (fs n) := (hfs n).trans_lt ENNReal.coe_lt_top
    obtain ⟨C, hC⟩ := exists_forall_norm_modStft_le hφ hg M
    have hi : Integrable (stft g k) := hg.integrable_stft hk
    have hlim : Tendsto (fun n ↦ ∫ z, modStft φ g (fs n) z * conj (stft g k z)) atTop
        (𝓝 (∫ z, modStft φ g f z * conj (stft g k z))) := by
      refine tendsto_integral_of_dominated_convergence (fun z ↦ C * ‖stft g k z‖)
        (fun n ↦ ?_) (hi.norm.const_mul C) (fun n ↦ .of_forall fun z ↦ ?_)
        (.of_forall fun z ↦ ?_)
      · exact ((continuous_modStft (hfs' n) hg).mul (Complex.continuous_conj.comp
          (continuous_stft hg.1 hk.1))).aestronglyMeasurable
      · rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_right (hC _ (hfs n) z) (norm_nonneg _)
      · exact ((h {z} isCompact_singleton).tendsto_at rfl).mul_const _
    simp only [← modPairing_mul_eq_integral hφ (hfs' _) hg hk,
      ← modPairing_mul_eq_integral hφ hf hg hk] at hlim
    have := hlim.div_const ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ)
    simpa only [mul_div_cancel_right₀ _ hG] using this

/-- **Lemma 2.1 (c).** -/
theorem lemma2_1c (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) (hg0 : ¬ g =ᵐ[volume] 0)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ 1 (fs n) ≤ M)
    (hf : MemMod φ 1 f) :
    TendstoWeakStarOne φ fs f ↔ ∀ K : Set (Phase d), IsCompact K →
      TendstoUniformlyOn (fun n ↦ modStft φ g (fs n)) (modStft φ g f) atTop K := by
  obtain ⟨C, hC⟩ := exists_modNorm_le_of_le hφ
  have hfs' (n : ℕ) : modNorm φ ∞ (fs n) ≤ (C * M : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (hC 1 ∞ le_rfl le_top _).trans (mul_le_mul_right (hfs n) _)
  have hf' : MemMod φ ∞ f :=
    (hC 1 ∞ le_rfl le_top f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  constructor
  · intro h K hK
    refine tendstoUniformlyOn_modStft hφ hg hfs' (fun z ↦ ?_) hK
    obtain ⟨H, hH⟩ := exists_isRepresentedBy (hg.tfShift z).1
    have := h H (memMod_of_isRepresentedBy hφ (hg.tfShift z) hH).2
    simp only [distPairing_eq_modPairing hH] at this
    exact this
  · intro h k hk
    have hweak := (lemma2_1b hφ hg hg0 hfs' hf').2 h
    have hunif (K : Set (Phase d)) (hK : IsCompact K) :
        TendstoUniformlyOn (fun n ↦ distStft φ (fs n)) (distStft φ f) atTop K := by
      have := (lemma2_1b hφ (isFeichtinger_schwartz φ) (not_ae_eq_zero_of_ne_zero hφ) hfs'
        hf').1 hweak K hK
      simpa only [modStft_window hφ] using this
    refine Tendsto.const_mul _ ?_
    have hbc := continuous_distStft φ k
    have hbd (z : Phase d) : ‖distStft φ k z‖ ≤ (modNorm φ ∞ k).toReal := by
      rw [← toReal_eNorm]
      exact ENNReal.toReal_mono hk.1.ne (enorm_distStft_le_modNorm_top k z)
    have hint (u : 𝓢'(Rd d, ℂ)) (hu : MemMod φ 1 u) :
        Integrable (fun z ↦ distStft φ u z * conj (distStft φ k z)) :=
      (integrable_distStft hu).mul_bdd (c := (modNorm φ ∞ k).toReal)
        (Complex.continuous_conj.comp hbc).aestronglyMeasurable
        (.of_forall fun z ↦ by simpa only [RCLike.norm_conj] using hbd z)
    have hfsm (n : ℕ) : MemMod φ 1 (fs n) := (hfs n).trans_lt ENNReal.coe_lt_top
    have hA (n : ℕ) : ∫ z, ‖distStft φ (fs n) z - distStft φ f z‖ ≤
        M + ∫ z, ‖distStft φ f z‖ := by
      have hn := integrable_distStft (hfsm n)
      have h1 := integrable_distStft hf
      refine (integral_mono (hn.sub h1).norm (hn.norm.add h1.norm)
        fun z ↦ norm_sub_le _ _).trans ?_
      simp only [Pi.add_apply]
      rw [integral_add hn.norm h1.norm]
      refine add_le_add_left ?_ _
      rw [integral_norm_eq_lintegral_eNorm hn.1,
        ← eLpNorm_one_eq_lintegral_eNorm hn.1]
      exact ENNReal.toReal_le_coe_of_le_coe (hfs n)
    rw [Metric.tendsto_nhds]
    intro η hη
    set L := (M : ℝ) + ∫ z, ‖distStft φ f z‖
    have : 0 ≤ L := add_nonneg M.coe_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    set ε := η / (2 * (L + 1)) with hε
    have hε0 : 0 < ε := by positivity
    obtain ⟨K, hK, hKb⟩ : ∃ K : Set (Phase d), IsCompact K ∧ ∀ z ∉ K, ‖distStft φ k z‖ ≤ ε := by
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hk.2).eventually_le_const hε0
      obtain ⟨K, hK, hsub⟩ := mem_cocompact.1 h1
      exact ⟨K, hK, fun z hz ↦ hsub hz⟩
    have hbK : IntegrableOn (fun z ↦ ‖distStft φ k z‖) K :=
      hbc.norm.continuousOn.integrableOn_compact hK
    set J := ∫ z in K, ‖distStft φ k z‖
    have : 0 ≤ J := integral_nonneg fun _ ↦ norm_nonneg _
    set δ := η / (2 * (J + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif K hK) δ hδ0] with n hn
    have hAn := (integrable_distStft (hfsm n)).sub (integrable_distStft hf)
    have hbound : ∫ z, ‖distStft φ (fs n) z * conj (distStft φ k z) -
        distStft φ f z * conj (distStft φ k z)‖ ≤ δ * J + ε * L := by
      have h1 : Integrable (K.indicator fun z ↦ ‖distStft φ k z‖) :=
        hbK.integrable_indicator hK.measurableSet
      refine (integral_mono ((hint _ (hfsm n)).sub (hint _ hf)).norm
        ((h1.const_mul δ).add (hAn.norm.const_mul ε)) fun z ↦ ?_).trans ?_
      · simp only [← sub_mul, norm_mul, RCLike.norm_conj, Pi.add_apply, Pi.sub_apply]
        by_cases hz : z ∈ K
        · rw [indicator_of_mem hz]
          have h2 : ‖distStft φ (fs n) z - distStft φ f z‖ ≤ δ := by
            rw [← dist_eq_norm, dist_comm]
            exact (hn z hz).le
          exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
            (by positivity)
        · rw [indicator_of_notMem hz, mul_zero, zero_add, mul_comm ε]
          exact mul_le_mul_of_nonneg_left (hKb z hz) (norm_nonneg _)
      · simp only [Pi.add_apply]
        rw [integral_add (h1.const_mul δ) (hAn.norm.const_mul ε), integral_const_mul,
          integral_const_mul, integral_indicator hK.measurableSet]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hA n) hε0.le) _
    rw [dist_eq_norm, ← integral_sub (hint _ (hfsm n)) (hint _ hf)]
    refine ((norm_integral_le_integral_norm _).trans hbound).trans_lt ?_
    have h3 : δ * J < η / 2 := by
      rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    have h4 : ε * L < η / 2 := by
      rw [hε, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) two_pos]
      nlinarith
    linarith

/-- The last statement of Lemma 2.1: if `f_n → f` in `σ(M^∞, M¹)` and `z_n → z`, then
`V_g f_n(z_n) → V_g f(z)`. -/
theorem TendstoWeakStar.tendsto_modStft (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {f : 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M)
    (hf : MemMod φ ∞ f) (h : TendstoWeakStar φ fs f) {zs : ℕ → Phase d} {z : Phase d}
    (hz : Tendsto zs atTop (𝓝 z)) :
    Tendsto (fun n ↦ modStft φ g (fs n) (zs n)) atTop (𝓝 (modStft φ g f z)) := by
  by_cases hg0 : g =ᵐ[volume] 0
  · have h0 (u : 𝓢'(Rd d, ℂ)) (w : Phase d) : modStft φ g u w = 0 := by
      have e : tfShift w g =ᵐ[volume] (0 : ℂ) • g := by
        refine (tfShift_congr hg0 w).trans (.of_forall fun t ↦ ?_)
        simp [tfShift]
      rw [modStft, modPairing_congr u e, modPairing_smul_right, map_zero, zero_mul]
    simp only [h0]
    exact tendsto_const_nhds
  have hu := (lemma2_1b hφ hg hg0 hfs hf).1 h (closedBall z 1) (isCompact_closedBall z 1)
  have hz' : Tendsto zs atTop (𝓝[closedBall z 1] z) :=
    tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually (closedBall_mem_nhds z one_pos)⟩
  exact hu.tendsto_comp (continuous_modStft hf hg).continuousWithinAt hz'

/-- Weak-star compactness: a sequence that is bounded in `M^p` has a subsequence whose transforms
converge uniformly on compact sets to the transform of a distribution with the same bound. -/
theorem exists_subseq_tendstoUniformlyOn (hφ : φ ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0} (hfs : ∀ n, modNorm φ p (fs n) ≤ M) :
    ∃ (k : ℕ → ℕ) (f : 𝓢'(Rd d, ℂ)), StrictMono k ∧ modNorm φ p f ≤ M ∧
      ∀ K : Set (Phase d), IsCompact K →
        TendstoUniformlyOn (fun n ↦ distStft φ (fs (k n))) (distStft φ f) atTop K := by
  obtain ⟨C, hC⟩ := exists_modNorm_le_of_le hφ
  have hfs' (n : ℕ) : modNorm φ ∞ (fs n) ≤ (C * M : ℝ≥0) := by
    rw [ENNReal.coe_mul]
    exact (hC p ∞ hp le_top _).trans (mul_le_mul_right (hfs n) _)
  set R : ℝ := ((C * M : ℝ≥0) : ℝ)
  have hb (n : ℕ) (z : Phase d) : ‖distStft φ (fs n) z‖ ≤ R := by
    rw [← toReal_eNorm]
    exact ENNReal.toReal_le_coe_of_le_coe ((enorm_distStft_le_modNorm_top _ z).trans (hfs' n))
  set Fs : ℕ → C(Phase d, ℂ) := fun n ↦ ⟨distStft φ (fs n), continuous_distStft _ _⟩
  have heq : Equicontinuous fun n ↦ ⇑(Fs n) := by
    have e : (fun n ↦ ⇑(Fs n)) = fun n ↦ modStft φ φ (fs n) :=
      funext fun n ↦ (modStft_window hφ _).symm
    rw [e]
    exact equicontinuous_modStft hφ (isFeichtinger_schwartz φ) hfs' 
  obtain ⟨G, k, hk, hlim⟩ := ArzelaAscoli.exists_strictMono_tendsto heq fun z ↦
    ⟨closedBall 0 R, isCompact_closedBall _ _, fun n ↦ mem_closedBall_zero_iff.2 (hb n z)⟩
  have hu : ∀ K : Set (Phase d), IsCompact K →
      TendstoUniformlyOn (fun n ↦ distStft φ (fs (k n))) G atTop K :=
    ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim
  have hpt (z : Phase d) : Tendsto (fun n ↦ distStft φ (fs (k n)) z) atTop (𝓝 (G z)) :=
    (hu {z} isCompact_singleton).tendsto_at rfl
  have hGp : eLpNorm G p ≤ M := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun n ↦ (continuous_distStft φ (fs (k n))).aestronglyMeasurable) G
      G.continuous.aestronglyMeasurable (.of_forall hpt)).trans ?_
    exact liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ hfs (k n))
  set N : ℂ := ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.2 (integral_norm_sq_pos_of_ne_zero hφ).ne'
  have hF : MemLp (N⁻¹ • ⇑G) p :=
    MemLp.const_smul ((memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne').2
      (hGp.trans_lt ENNReal.coe_lt_top)) _
  obtain ⟨f, -, -, hf⟩ := exists_dist_of_eLpNorm_lt_top (φ := φ) hp hF
  have hfG : distStft φ f = G := by
    funext z
    have hφ2 := φ.memLp 2 two_ne_zero
    have hi : Integrable (fun w ↦ ‖stft φ (tfShift w φ) z‖) := by
      have h1 : Integrable (fun w ↦ ‖stft φ φ (z - w)‖) :=
        ((isFeichtinger_schwartz φ).2.comp_sub_left z).norm
      simpa only [norm_stft_tfShift] using h1
    have hc : Continuous (fun w : Phase d ↦ stft φ (tfShift w φ) z) := by
      simp only [stft_tfShift]
      have hp' : Continuous (Phase.pos (d := d)) :=
        continuous_fst.comp (Phase.toProd d).continuous
      have hq : Continuous (Phase.freq (d := d)) :=
        continuous_snd.comp (Phase.toProd d).continuous
      have hs := continuous_stft hφ2 hφ2
      fun_prop
    have hlimI : Tendsto (fun n ↦ ∫ w, distStft φ (fs (k n)) w * stft φ (tfShift w φ) z) atTop
        (𝓝 (∫ w, G w * stft φ (tfShift w φ) z)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun w ↦ R * ‖stft φ (tfShift w φ) z‖)
        (fun n ↦ ((continuous_distStft _ _).mul hc).aestronglyMeasurable) (hi.const_mul R)
        (fun n ↦ .of_forall fun w ↦ ?_) (.of_forall fun w ↦ (hpt w).mul_const _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hb _ w) (norm_nonneg _)
    simp only [← distStft_mul_eq_integral] at hlimI
    have h2 := tendsto_nhds_unique ((hpt z).mul_const N) hlimI
    rw [hf z]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ← h2, mul_comm (G z), inv_mul_cancel_left₀ hN]
  refine ⟨k, f, hk, ?_, ?_⟩
  · rwa [modNorm, hfG]
  · rwa [hfG]

/-- A bounded sequence of `M^∞` has a subsequence that converges in `σ(M^∞, M¹)`. -/
theorem exists_subseq_tendstoWeakStar (hφ : φ ≠ 0) {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0}
    (hfs : ∀ n, modNorm φ ∞ (fs n) ≤ M) :
    ∃ (k : ℕ → ℕ) (f : 𝓢'(Rd d, ℂ)), StrictMono k ∧ modNorm φ ∞ f ≤ M ∧
      TendstoWeakStar φ (fun n ↦ fs (k n)) f := by
  obtain ⟨k, f, hk, hf, hu⟩ := exists_subseq_tendstoUniformlyOn hφ (p := ∞) le_top hfs
  refine ⟨k, f, hk, hf, ?_⟩
  refine (lemma2_1b hφ (isFeichtinger_schwartz φ) (not_ae_eq_zero_of_ne_zero hφ)
    (fun n ↦ hfs (k n)) (hf.trans_lt ENNReal.coe_lt_top)).2 fun K hK ↦ ?_
  simpa only [modStft_window hφ] using hu K hK

/-- A bounded sequence of `M¹` has a subsequence that converges in `σ(M¹, M⁰)`. -/
theorem exists_subseq_tendstoWeakStarOne (hφ : φ ≠ 0) {fs : ℕ → 𝓢'(Rd d, ℂ)} {M : ℝ≥0}
    (hfs : ∀ n, modNorm φ 1 (fs n) ≤ M) :
    ∃ (k : ℕ → ℕ) (f : 𝓢'(Rd d, ℂ)), StrictMono k ∧ modNorm φ 1 f ≤ M ∧
      TendstoWeakStarOne φ (fun n ↦ fs (k n)) f := by
  obtain ⟨k, f, hk, hf, hu⟩ := exists_subseq_tendstoUniformlyOn hφ (p := 1) le_rfl hfs
  refine ⟨k, f, hk, hf, ?_⟩
  refine (lemma2_1c hφ (isFeichtinger_schwartz φ) (not_ae_eq_zero_of_ne_zero hφ)
    (fun n ↦ hfs (k n)) (hf.trans_lt ENNReal.coe_lt_top)).2 fun K hK ↦ ?_
  simpa only [modStft_window hφ] using hu K hK

/-! ## The dualities -/

/-- The integral of the shifts of `φ` against a Schwartz function, and its transform. -/
private theorem exists_synthesis_tfShift (φ : 𝓢(Rd d, ℂ)) (Ψ : 𝓢(Phase d, ℂ)) :
    ∃ k : 𝓢(Rd d, ℂ), (∀ t, k t = ∫ z, Ψ z * tfShift z φ t) ∧
      ∀ w, stft φ k w = ∫ z, Ψ z * stft φ (tfShift z φ) w := by
  obtain ⟨S, hS⟩ := exists_synthesisCLM φ
  set Ψ' : 𝓢(Phase d, ℂ) :=
    SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) Ψ
  set k : 𝓢(Rd d, ℂ) :=
    SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) (S Ψ')
  have hkt (t : Rd d) : k t = ∫ z, Ψ z * tfShift z φ t := by
    have h1 : k t = conj (S Ψ' t) := rfl
    have h2 (z : Phase d) : Ψ' z = conj (Ψ z) := rfl
    rw [h1, hS, ← integral_conj]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [h2, conjShift_apply, map_mul, Complex.conj_conj]
  refine ⟨k, hkt, fun w ↦ ?_⟩
  have := φ.memLp 2 two_ne_zero
  obtain ⟨B, -, hB⟩ := φ.decay 0 0
  have hB' (t : Rd d) : ‖φ t‖ ≤ B := by simpa using hB t
  have hp : Continuous (Phase.pos (d := d)) := continuous_fst.comp (Phase.toProd d).continuous
  have hq : Continuous (Phase.freq (d := d)) := continuous_snd.comp (Phase.toProd d).continuous
  have hF : Integrable (Function.uncurry fun (t : Rd d) (z : Phase d) ↦
      Ψ z * tfShift z φ t * conj (tfShift w φ t)) (volume.prod volume) := by
    have hi : Integrable (fun t ↦ B * ‖tfShift w φ t‖) :=
      ((memLp_one_iff_integrable.1 (memLp_tfShift (φ.memLp 1 one_ne_zero) w)).norm).const_mul B
    refine (hi.mul_prod (Ψ.integrable (μ := volume)).norm).mono'
      (Continuous.aestronglyMeasurable ?_) (.of_forall fun x ↦ ?_)
    · have hc := φ.continuous
      have hΨc := Ψ.continuous
      simp only [Function.uncurry_def, tfShift]
      fun_prop
    · obtain ⟨t, z⟩ := x
      simp only [Function.uncurry_apply_pair, norm_mul, RCLike.norm_conj]
      rw [norm_tfShift_apply z]
      calc ‖Ψ z‖ * ‖φ (t - z.pos)‖ * ‖tfShift w φ t‖
          ≤ ‖Ψ z‖ * B * ‖tfShift w φ t‖ := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hB' _) (norm_nonneg _)) (norm_nonneg _)
        _ = B * ‖tfShift w φ t‖ * ‖Ψ z‖ := by ring
  have h1 : stft φ k w = ∫ t, ∫ z, Ψ z * tfShift z φ t * conj (tfShift w φ t) := by
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [hkt]
    rw [integral_mul_const]
  rw [h1, integral_integral_swap hF]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [mul_assoc, integral_const_mul, stft]

/-- Tonelli for a convolution. -/
private theorem lintegral_lintegral_mul_sub {F G : Phase d → ℝ≥0∞} (hF : Measurable F)
    (hG : Measurable G) :
    ∫⁻ w, ∫⁻ z, F z * G (w - z) = (∫⁻ z, F z) * ∫⁻ w, G w := by
  rw [lintegral_lintegral_swap (by fun_prop), ← lintegral_mul_const _ hF]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_right_eq_self G z]

/-- The Schwartz class is dense in `M¹`. -/
private theorem exists_schwartz_eLpNorm_stft_sub_le (hφ : φ ≠ 0) {h : Rd d → ℂ}
    (hh : IsFeichtinger h) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k : 𝓢(Rd d, ℂ), eLpNorm (stft φ (h - k)) 1 ≤ ε := by
  have hφ2 := φ.memLp 2 two_ne_zero
  set N : ℂ := ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ) with hNdef
  have hN : N ≠ 0 := Complex.ofReal_ne_zero.2 (integral_norm_sq_pos_of_ne_zero hφ).ne'
  have hφφ : ∫ t, φ t * conj (φ t) = N := by
    rw [hNdef, ← integral_complex_ofReal]
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have hi : Integrable (stft φ h) := (isFeichtinger_iff hφ hh.1).1 hh
  set Φ := ∫⁻ w, ‖stft φ φ w‖ₑ
  have hΦt : Φ ≠ ∞ := (isFeichtinger_schwartz φ).2.2.ne
  have hct : ‖N⁻¹‖ₑ * Φ ≠ ∞ := ENNReal.mul_ne_top eNorm_ne_top hΦt
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt hct hε.ne'
  have h1 : MemLp (stft φ h) 1 := memLp_one_iff_integrable.2 hi
  obtain ⟨_, ⟨Ψ, rfl⟩, hΨ⟩ := Metric.mem_closure_iff.1
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) (p := 1) ENNReal.one_ne_top
      (h1.toLp (stft φ h))) δ (by exact_mod_cast hδ0)
  have hΨi : Integrable Ψ := Ψ.integrable
  have hdiff : ∫⁻ z, ‖stft φ h z - Ψ z‖ₑ ≤ δ := by
    have e : ‖h1.toLp (stft φ h) - SchwartzMap.toLpCLM ℝ ℂ 1 volume Ψ‖ₑ =
        ∫⁻ z, ‖stft φ h z - Ψ z‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (h1.toLp (stft φ h)) (SchwartzMap.toLpCLM ℝ ℂ 1 volume Ψ),
        h1.coeFn_toLp, Ψ.coeFn_toLp one_ne_zero volume] with z a b c
      rw [a, Pi.sub_apply, b, SchwartzMap.toLpCLM_apply, c]
    rw [← e, ← ofReal_norm, ← dist_eq_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hΨ.le
  obtain ⟨k₀, -, hk₀⟩ := exists_synthesis_tfShift φ Ψ
  refine ⟨N⁻¹ • k₀, le_trans ?_ hδ.le⟩
  have hk₀2 : MemLp k₀ 2 := k₀.memLp 2 two_ne_zero
  have hpt (w : Phase d) : stft φ (h - ⇑(N⁻¹ • k₀)) w =
      N⁻¹ * ∫ z, (stft φ h z - Ψ z) * stft φ (tfShift z φ) w := by
    have e : h - ⇑(N⁻¹ • k₀) = h + (-N⁻¹) • ⇑k₀ := by
      funext t
      simp [sub_eq_add_neg]
    have hc : Continuous (fun z : Phase d ↦ stft φ (tfShift z φ) w) := by
      simp only [stft_tfShift]
      have hp : Continuous (Phase.pos (d := d)) :=
        continuous_fst.comp (Phase.toProd d).continuous
      have hq : Continuous (Phase.freq (d := d)) :=
        continuous_snd.comp (Phase.toProd d).continuous
      have hs := continuous_stft hφ2 hφ2
      fun_prop
    have hbd (z : Phase d) : ‖stft φ (tfShift z φ) w‖ ≤
        (eLpNorm φ 2 * eLpNorm φ 2).toReal := by
      rw [norm_stft_tfShift, ← toReal_eNorm]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hφ2.eLpNorm_lt_top.ne
        hφ2.eLpNorm_lt_top.ne) (enorm_stft_le hφ2 hφ2 _)
    have i1 : Integrable (fun z ↦ stft φ h z * stft φ (tfShift z φ) w) :=
      hi.mul_bdd hc.aestronglyMeasurable (.of_forall hbd)
    have i2 : Integrable (fun z ↦ Ψ z * stft φ (tfShift z φ) w) :=
      hΨi.mul_bdd hc.aestronglyMeasurable (.of_forall hbd)
    have key := integral_stft_mul_stft hφ2 hh.1 hφ2 hφ2 w
    rw [hφφ] at key
    rw [e, stft_add_right hφ2 hh.1 (hk₀2.const_smul _), stft_smul_right, hk₀]
    simp only [sub_mul]
    rw [integral_sub i1 i2, key, mul_sub, mul_comm _ N, inv_mul_cancel_left₀ hN, neg_mul,
      ← sub_eq_add_neg]
  have hmeas : Measurable (fun z ↦ ‖stft φ h z - Ψ z‖ₑ) :=
    ((continuous_stft hφ2 hh.1).sub Ψ.continuous).measurable.eNorm
  have hsm : AEStronglyMeasurable (stft φ (h - ⇑(N⁻¹ • k₀))) volume :=
    (continuous_stft hφ2 (hh.1.sub ((N⁻¹ • k₀).memLp 2 two_ne_zero))).aestronglyMeasurable
  have hle (w : Phase d) : ‖stft φ (h - ⇑(N⁻¹ • k₀)) w‖ₑ ≤
      ‖N⁻¹‖ₑ * ∫⁻ z, ‖stft φ h z - Ψ z‖ₑ * ‖stft φ φ (w - z)‖ₑ := by
    rw [hpt, eNorm_mul]
    refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans_eq
      (lintegral_congr fun z ↦ ?_)) _
    rw [eNorm_mul, ← ofReal_norm (stft φ (tfShift z φ) w), norm_stft_tfShift, ofReal_norm]
  rw [eLpNorm_one_eq_lintegral_eNorm hsm]
  refine (lintegral_mono hle).trans ?_
  rw [lintegral_const_mul' _ _ eNorm_ne_top,
    lintegral_lintegral_mul_sub hmeas (continuous_stft hφ2 hφ2).measurable.eNorm]
  calc ‖N⁻¹‖ₑ * ((∫⁻ z, ‖stft φ h z - Ψ z‖ₑ) * Φ) ≤ ‖N⁻¹‖ₑ * (δ * Φ) :=
        mul_le_mul_right (mul_le_mul_left hdiff _) _
    _ = δ * (‖N⁻¹‖ₑ * Φ) := by ring

/-- A linear functional on `𝓢` that is bounded by a continuous linear map is a tempered
distribution. -/
private theorem exists_dist_of_norm_le {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (T : 𝓢(Rd d, ℂ) →L[ℝ] B) (L : 𝓢(Rd d, ℂ) →ₗ[ℂ] ℂ) (C : ℝ)
    (h : ∀ ψ, ‖L ψ‖ ≤ C * ‖T ψ‖) : ∃ f : 𝓢'(Rd d, ℂ), ∀ ψ, f ψ = L ψ := by
  have hc : Continuous L := by
    refine continuous_of_continuousAt_zero L ?_
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm h ?_
    simpa using (T.continuous.tendsto 0).norm.const_mul C
  exact ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(Rd d, ℂ) ℂ
    ⟨L, hc⟩, fun _ ↦ rfl⟩

/-- A continuous function on the phase space whose integrals against the Schwartz functions bounded
by `1` are bounded is integrable. -/
private theorem integrable_of_forall_schwartz {F : Phase d → ℂ} (hF : Continuous F) {C : ℝ}
    (h : ∀ Ψ : 𝓢(Phase d, ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ‖∫ z, Ψ z * F z‖ ≤ C) : Integrable F := by
  have hloc (R : ℝ) : IntegrableOn F (closedBall 0 R) :=
    hF.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine (aecover_closedBall (x := (0 : Phase d)) (r := fun n : ℕ ↦ (n : ℝ))
    tendsto_natCast_atTop_atTop).integrable_of_integral_norm_bounded (C + 1)
    (fun n ↦ hloc _) (.of_forall fun n ↦ ?_)
  let χ : ContDiffBump (0 : Phase d) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = ∫ z, χ z := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ integral_nonneg fun z ↦ χ.nonneg
  set η : ℝ := 1 / (3 * (V + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨G, hG, hGF, -⟩ := (Complex.continuous_conj.comp hF).exists_contDiff_approx
    (ε := fun _ ↦ η) ((⊤ : ℕ∞)) continuous_const fun _ ↦ hη0
  set s : Phase d → ℝ := fun z ↦ Real.sqrt (‖G z‖ ^ 2 + η ^ 2) with hs
  have hs0 (z : Phase d) : 0 < s z := Real.sqrt_pos.2 (by positivity)
  have hss (z : Phase d) : s z ^ 2 = ‖G z‖ ^ 2 + η ^ 2 := Real.sq_sqrt (by positivity)
  have hGs (z : Phase d) : ‖G z‖ ≤ s z := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  set P : Phase d → ℂ := fun z ↦ (χ z / s z) • G z with hP
  have hPc : HasCompactSupport P := by
    refine χ.hasCompactSupport.mono fun z hz h0 ↦ hz ?_
    simp [hP, h0]
  have hPs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) P := by
    have hsd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s :=
      ((hG.norm_sq ℝ).add contDiff_const).sqrt fun z ↦ by positivity
    exact (χ.contDiff.div hsd fun z ↦ (hs0 z).ne').smul hG
  set Ψ : 𝓢(Phase d, ℂ) := hPc.toSchwartzMap hPs
  have hΨP (z : Phase d) : Ψ z = P z := rfl
  have hPn (z : Phase d) : ‖Ψ z‖ ≤ 1 := by
    rw [hΨP, hP]
    simp only
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg χ.nonneg (hs0 z).le), div_mul_eq_mul_div,
      div_le_one (hs0 z)]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hGs z)
  have hpt (z : Phase d) : χ z * ‖F z‖ - 3 * η * χ z ≤ (Ψ z * F z).re := by
    have he : ‖G z - conj (F z)‖ ≤ η := by
      rw [← dist_eq_norm]
      exact (hGF z).le
    have h1 : ‖F z‖ ≤ ‖G z‖ + η := by
      have := norm_le_norm_add_norm_sub (G z) (conj (F z))
      rw [RCLike.norm_conj] at this
      linarith
    have h2 : ‖G z‖ ^ 2 - ‖G z‖ * η ≤ (G z * F z).re := by
      have e : G z * F z = G z * conj (G z) - G z * conj (G z - conj (F z)) := by
        rw [map_sub, Complex.conj_conj]
        ring
      have h3 : (G z * conj (G z - conj (F z))).re ≤ ‖G z‖ * η := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
      rw [e, Complex.sub_re, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      linarith
    have h4 : ‖F z‖ - 3 * η ≤ (G z * F z).re / s z := by
      rw [le_div_iff₀ (hs0 z)]
      have h5 : s z ≤ ‖G z‖ + η := by
        rw [hs]
        exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (G z)]⟩
      have h6 : (‖F z‖ - 3 * η) * s z ≤ (‖G z‖ - 2 * η) * s z :=
        mul_le_mul_of_nonneg_right (by linarith) (hs0 z).le
      nlinarith [hss z, hGs z, norm_nonneg (G z), mul_le_mul_of_nonneg_left h5 hη0.le]
    have e : (Ψ z * F z).re = χ z * ((G z * F z).re / s z) := by
      rw [hΨP, hP]
      simp only
      rw [smul_mul_assoc, Complex.smul_re, smul_eq_mul]
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left h4 (χ.nonneg (x := z))
    linarith
  have hiχ : Integrable χ := χ.integrable
  have hiχF : Integrable (fun z ↦ χ z * ‖F z‖) :=
    (χ.continuous.mul hF.norm).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_right
  have hiΨ : Integrable (fun z ↦ Ψ z * F z) :=
    (Ψ.continuous.mul hF).integrable_of_hasCompactSupport hPc.mul_right
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ z, χ z * ‖F z‖ := ⟨_, rfl⟩
  have h1 : ∫ z in closedBall (0 : Phase d) n, ‖F z‖ ≤ I := by
    rw [hI]
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_closedBall fun z hz ↦ ?_))
      (setIntegral_le_integral hiχF (.of_forall fun z ↦ mul_nonneg χ.nonneg (norm_nonneg _)))
    have h1z : χ z = 1 := χ.one_of_mem_closedBall
      (closedBall_subset_closedBall (by simp [χ]) hz)
    simp only [h1z, one_mul]
  have h2 : I - 3 * η * V ≤ C := by
    have h4 : ∫ z, (χ z * ‖F z‖ - 3 * η * χ z) ≤ C := by
      refine (integral_mono (hiχF.sub (hiχ.const_mul _)) hiΨ.re hpt).trans ?_
      have h5 : ∫ z, (Ψ z * F z).re = (∫ z, Ψ z * F z).re := integral_re hiΨ
      exact h5.trans_le ((Complex.re_le_norm _).trans (h Ψ hPn))
    rw [integral_sub hiχF (hiχ.const_mul (3 * η)), integral_const_mul, ← hI, ← hV] at h4
    exact h4
  have h3 : 3 * η * V ≤ 1 := by
    rw [hη, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  linarith

/-- Complex conjugation of Schwartz functions. -/
private def conjS : 𝓢(Rd d, ℂ) →L[ℝ] 𝓢(Rd d, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ)

private theorem coe_conjS (ψ : 𝓢(Rd d, ℂ)) : ⇑(conjS ψ) = fun t ↦ conj (ψ t) := rfl

private theorem conjS_conjS (ψ : 𝓢(Rd d, ℂ)) : conjS (conjS ψ) = ψ :=
  SchwartzMap.ext fun _ ↦ Complex.conj_conj _

/-- The distribution given by a Schwartz function. -/
private def distS : 𝓢(Rd d, ℂ) →L[ℂ] 𝓢'(Rd d, ℂ) :=
  SchwartzMap.toTemperedDistributionCLM (Rd d) ℂ volume

private theorem isRepresentedBy_distS (k : 𝓢(Rd d, ℂ)) : IsRepresentedBy (distS k) k := fun ψ ↦ by
  rw [distS]
  refine (SchwartzMap.toTemperedDistributionCLM_apply_apply volume k ψ).trans ?_
  simp only [smul_eq_mul, mul_comm]

private theorem memModZero_distS (hφ : φ ≠ 0) (k : 𝓢(Rd d, ℂ)) : MemModZero φ (distS k) :=
  (memMod_of_isRepresentedBy hφ (isFeichtinger_schwartz k) (isRepresentedBy_distS k)).2

/-- The distribution `ψ ↦ l (conj ψ)` of a bounded conjugate-linear functional on `M¹`. -/
private theorem exists_dist_of_bound_one (φ : 𝓢(Rd d, ℂ)) (l : (Rd d → ℂ) → ℂ)
    (hadd : ∀ h k, IsFeichtinger h → IsFeichtinger k → l (h + k) = l h + l k)
    (hsmul : ∀ (c : ℂ) (h), IsFeichtinger h → l (c • h) = conj c * l h)
    {C : ℝ≥0} (hC : ∀ h, IsFeichtinger h → ‖l h‖ₑ ≤ C * eLpNorm (stft φ h) 1) :
    ∃ f : 𝓢'(Rd d, ℂ), ∀ ψ : 𝓢(Rd d, ℂ), f (conjS ψ) = l ψ := by
  have hF (ψ : 𝓢(Rd d, ℂ)) : IsFeichtinger ψ := isFeichtinger_schwartz ψ
  let L : 𝓢(Rd d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ l (conjS ψ)
      map_add' := fun ψ χ ↦ by
        have e : ⇑(conjS (ψ + χ)) = ⇑(conjS ψ) + ⇑(conjS χ) := by
          rw [map_add]
          rfl
        rw [e, hadd _ _ (hF _) (hF _)]
      map_smul' := fun c ψ ↦ by
        have e : ⇑(conjS (c • ψ)) = conj c • ⇑(conjS ψ) := by
          funext t
          simp [coe_conjS]
        rw [e, hsmul _ _ (hF _), Complex.conj_conj, RingHom.id_apply, smul_eq_mul] }
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  set T : 𝓢(Rd d, ℂ) →L[ℝ] Lp ℂ 1 (volume : Measure (Phase d)) :=
    (SchwartzMap.toLpCLM ℝ ℂ 1 volume).comp ((V.restrictScalars ℝ).comp conjS) with hT
  have hbound (ψ : 𝓢(Rd d, ℂ)) : ‖L ψ‖ ≤ C * ‖T ψ‖ := by
    have e : ‖T ψ‖ = (eLpNorm (stft φ (conjS ψ)) 1).toReal := by
      rw [hT, ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp,
        ← hV]
      rfl
    have hfin : eLpNorm (stft φ (conjS ψ)) 1 ≠ ∞ := by
      rw [← hV]
      exact ((V (conjS ψ)).eLpNorm_lt_top 1 volume).ne
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
      (hC _ (hF (conjS ψ)))
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal, ← e] at h1
    exact h1
  obtain ⟨f, hf⟩ := exists_dist_of_norm_le T L C hbound
  refine ⟨f, fun ψ ↦ ?_⟩
  rw [hf]
  change l (conjS (conjS ψ)) = l ψ
  rw [conjS_conjS]

/-- A bounded conjugate-linear functional on `M¹` that is the pairing with `f` on `𝓢` is the
pairing with `f` on `M¹`. -/
private theorem eq_modPairing_of_forall_schwartz (hφ : φ ≠ 0) (l : (Rd d → ℂ) → ℂ)
    (hadd : ∀ h k, IsFeichtinger h → IsFeichtinger k → l (h + k) = l h + l k)
    {C : ℝ≥0} (hC : ∀ h, IsFeichtinger h → ‖l h‖ₑ ≤ C * eLpNorm (stft φ h) 1)
    {f : 𝓢'(Rd d, ℂ)} (hfmem : MemMod φ ∞ f) (hS : ∀ k : 𝓢(Rd d, ℂ), modPairing φ f k = l k)
    {h : Rd d → ℂ} (hh : IsFeichtinger h) : l h = modPairing φ f h := by
  have hF (ψ : 𝓢(Rd d, ℂ)) : IsFeichtinger ψ := isFeichtinger_schwartz ψ
  set N := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)
  have hN0 : N ≠ 0 := (ENNReal.ofReal_pos.2 (integral_norm_sq_pos_of_ne_zero hφ)).ne'
  set A := (C : ℝ≥0∞) + modNorm φ ∞ f / N with hA
  have hAt : A ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.coe_ne_top, ENNReal.div_ne_top hfmem.ne hN0⟩
  have key (ε : ℝ≥0∞) (hε : 0 < ε) : ‖l h - modPairing φ f h‖ₑ ≤ ε * A := by
    obtain ⟨k, hk⟩ := exists_schwartz_eLpNorm_stft_sub_le hφ hh hε
    have hsub : IsFeichtinger (h - ⇑k) := by
      have e : h - ⇑k = h + (-1 : ℂ) • ⇑k := by rw [neg_one_smul, sub_eq_add_neg]
      rw [e]
      exact hh.add ((hF k).const_smul _)
    have h1 : l h = l (h - ⇑k) + l k := by
      rw [← hadd _ _ hsub (hF k), sub_add_cancel]
    have h2 : l h - modPairing φ f h = l (h - ⇑k) - modPairing φ f (h - ⇑k) := by
      rw [modPairing_sub_right hfmem hh (hF k), hS, h1]
      ring
    have h3 : ‖modPairing φ f (h - ⇑k)‖ₑ ≤ modNorm φ ∞ f / N * ε := by
      rw [← ENNReal.mul_div_right_comm,
        ENNReal.le_div_iff_mul_le (Or.inl hN0) (Or.inl ENNReal.ofReal_ne_top)]
      exact (enorm_modPairing_mul_le f hsub.1).trans (mul_le_mul_right hk _)
    rw [h2, hA, mul_add, mul_comm ε, mul_comm ε]
    exact eNorm_sub_le.trans (add_le_add ((hC _ hsub).trans (mul_le_mul_right hk _)) h3)
  have h0 : ‖l h - modPairing φ f h‖ₑ ≤ 0 := by
    have ht : Tendsto (fun ε : ℝ≥0∞ ↦ ε * A) (𝓝[>] 0) (𝓝 (0 * A)) :=
      ENNReal.Tendsto.mul_const (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr hAt)
    rw [zero_mul] at ht
    exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun ε hε ↦ key ε hε)
  rwa [nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at h0

/-- **The duality `(M¹)* = M^∞`**: the bounded conjugate-linear functionals on `M¹` are the maps
`h ↦ ⟨f, h⟩` for a unique `f ∈ M^∞`. -/
theorem existsUnique_modPairing_eq (hφ : φ ≠ 0) (l : (Rd d → ℂ) → ℂ)
    (hadd : ∀ h k, IsFeichtinger h → IsFeichtinger k → l (h + k) = l h + l k)
    (hsmul : ∀ (c : ℂ) (h), IsFeichtinger h → l (c • h) = conj c * l h)
    {C : ℝ≥0} (hC : ∀ h, IsFeichtinger h → ‖l h‖ₑ ≤ C * eLpNorm (stft φ h) 1) :
    ∃! f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f ∧ ∀ h, IsFeichtinger h → l h = modPairing φ f h := by
  obtain ⟨f, hfJ⟩ := exists_dist_of_bound_one φ l hadd hsmul hC
  have hφ2 := φ.memLp 2 two_ne_zero
  have hdist (z : Phase d) : distStft φ f z = l (tfShift z φ) := by
    obtain ⟨ψ, hψ⟩ := exists_schwartz_eq_tfShift z φ
    have e : conjShift z φ = conjS ψ := by
      ext t
      rw [conjShift_apply, coe_conjS, hψ]
    rw [distStft, e, hfJ, hψ]
  have hfmem : MemMod φ ∞ f := by
    set Φ := eLpNorm (stft φ φ) 1 with hΦ
    have hΦt : Φ ≠ ∞ := (memLp_one_iff_integrable.2 (isFeichtinger_schwartz φ).2).eLpNorm_lt_top.ne
    have hle (z : Phase d) : ‖distStft φ f z‖ₑ ≤ C * Φ := by
      rw [hdist]
      refine (hC _ ((isFeichtinger_schwartz φ).tfShift z)).trans (le_of_eq ?_)
      have hm : AEStronglyMeasurable (fun w ↦ stft φ φ (w - z)) volume :=
        ((continuous_stft hφ2 hφ2).comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      have hm' := (continuous_stft hφ2 (memLp_tfShift hφ2 z)).aestronglyMeasurable
        (μ := volume)
      rw [hΦ, eLpNorm_congr_norm_ae hm' hm
        (.of_forall fun w ↦ norm_stft_tfShift φ φ z w)]
      congr 1
      exact eLpNorm_comp_measurePreserving (continuous_stft hφ2 hφ2).aestronglyMeasurable
        (measurePreserving_sub_right volume z)
    rw [MemMod, modNorm, eLpNorm_exponent_top (continuous_distStft φ f).aestronglyMeasurable]
    exact (essSup_le_of_ae_le _ (.of_forall hle)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hΦt.lt_top)
  have hS (k : 𝓢(Rd d, ℂ)) : modPairing φ f k = l k := by
    have e : (fun t ↦ conj ((conjS k) t)) = ⇑k := by
      funext t
      rw [coe_conjS, Complex.conj_conj]
    rw [← e, modPairing_conj_schwartz hφ, hfJ, e]
  have hrep (h : Rd d → ℂ) (hh : IsFeichtinger h) : l h = modPairing φ f h :=
    eq_modPairing_of_forall_schwartz hφ l hadd hC hfmem hS hh
  refine ⟨f, ⟨hfmem, hrep⟩, fun f' ⟨_, hf'⟩ ↦ eq_of_distStft_eq hφ fun z ↦ ?_⟩
  have hz := (isFeichtinger_schwartz φ).tfShift z
  rw [← modStft_schwartz hφ, ← modStft_schwartz hφ, modStft, modStft, ← hf' _ hz, ← hrep _ hz]

/-- The distribution `ψ ↦ l (conj ψ)` of a bounded conjugate-linear functional on `M⁰`. -/
private theorem exists_dist_of_bound_zero (hφ : φ ≠ 0) (l : 𝓢'(Rd d, ℂ) → ℂ)
    (hadd : ∀ h k, MemModZero φ h → MemModZero φ k → l (h + k) = l h + l k)
    (hsmul : ∀ (c : ℂ) (h), MemModZero φ h → l (c • h) = conj c * l h)
    {C : ℝ≥0} (hC : ∀ h, MemModZero φ h → ‖l h‖ₑ ≤ C * modNorm φ ∞ h) :
    ∃ f : 𝓢'(Rd d, ℂ), ∀ ψ : 𝓢(Rd d, ℂ), f (conjS ψ) = l (distS ψ) := by
  have hφ2 := φ.memLp 2 two_ne_zero
  let L : 𝓢(Rd d, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun ψ ↦ l (distS (conjS ψ))
      map_add' := fun ψ χ ↦ by
        rw [map_add, map_add, hadd _ _ (memModZero_distS hφ _) (memModZero_distS hφ _)]
      map_smul' := fun c ψ ↦ by
        have e : conjS (c • ψ) = conj c • conjS ψ := by
          ext t
          simp [coe_conjS]
        rw [e, map_smul, hsmul _ _ (memModZero_distS hφ _), Complex.conj_conj,
          RingHom.id_apply, smul_eq_mul] }
  set T : 𝓢(Rd d, ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure (Rd d)) :=
    SchwartzMap.toLpCLM ℝ ℂ 2 volume with hT
  have hbound (ψ : 𝓢(Rd d, ℂ)) : ‖L ψ‖ ≤ (C * (eLpNorm φ 2).toReal) * ‖T ψ‖ := by
    have hJψ := (conjS ψ).memLp 2 two_ne_zero (volume : Measure (Rd d))
    have e : eLpNorm (conjS ψ) 2 = eLpNorm ψ 2 :=
      eLpNorm_congr_norm_ae (conjS ψ).continuous.aestronglyMeasurable
        ψ.continuous.aestronglyMeasurable (.of_forall fun t ↦ by rw [coe_conjS, RCLike.norm_conj])
    have h1 : modNorm φ ∞ (distS (conjS ψ)) ≤ eLpNorm φ 2 * eLpNorm ψ 2 := by
      rw [modNorm, eLpNorm_exponent_top (continuous_distStft _ _).aestronglyMeasurable]
      refine essSup_le_of_ae_le _ (.of_forall fun z ↦ ?_)
      change ‖distStft φ (distS (conjS ψ)) z‖ₑ ≤ _
      rw [(isRepresentedBy_distS _).distStft_eq, ← e]
      exact enorm_stft_le hφ2 hJψ z
    have h2 : ‖l (distS (conjS ψ))‖ₑ ≤ C * (eLpNorm φ 2 * eLpNorm ψ 2) :=
      (hC _ (memModZero_distS hφ _)).trans (mul_le_mul_right h1 _)
    have ha : eLpNorm φ 2 ≠ ∞ := (φ.eLpNorm_lt_top 2 volume).ne
    have hb : eLpNorm ψ 2 ≠ ∞ := (ψ.eLpNorm_lt_top 2 volume).ne
    have h3 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ha hb)) h2
    rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← mul_assoc] at h3
    have e2 : ‖T ψ‖ = (eLpNorm ψ 2).toReal := by
      rw [hT, SchwartzMap.toLpCLM_apply, SchwartzMap.norm_toLp]
    have eL : L ψ = l (distS (conjS ψ)) := rfl
    rw [e2, eL]
    exact h3
  obtain ⟨f, hf⟩ := exists_dist_of_norm_le T L _ hbound
  refine ⟨f, fun ψ ↦ ?_⟩
  rw [hf]
  change l (distS (conjS (conjS ψ))) = l (distS ψ)
  rw [conjS_conjS]

/-- The distribution of a bounded functional on `M⁰` is in `M¹`. -/
private theorem memMod_one_of_bound_zero (hφ : φ ≠ 0) (l : 𝓢'(Rd d, ℂ) → ℂ)
    {C : ℝ≥0} (hC : ∀ h, MemModZero φ h → ‖l h‖ₑ ≤ C * modNorm φ ∞ h)
    {f : 𝓢'(Rd d, ℂ)} (hfJ : ∀ ψ : 𝓢(Rd d, ℂ), f (conjS ψ) = l (distS ψ)) : MemMod φ 1 f := by
  set Φ := ∫⁻ w, ‖stft φ φ w‖ₑ with hΦ
  have hΦt : Φ ≠ ∞ := (isFeichtinger_schwartz φ).2.2.ne
  refine (memLp_one_iff_integrable.2 (?_ : Integrable (distStft φ f))).eLpNorm_lt_top
  refine integrable_of_forall_schwartz (C := (C * Φ).toReal) (continuous_distStft φ f)
    fun Ψ hΨ ↦ ?_
  obtain ⟨S, hS⟩ := exists_synthesisCLM φ
  rw [← apply_integral_conjShift φ f Ψ (S Ψ) (hS Ψ), ← conjS_conjS (S Ψ), hfJ, ← toReal_eNorm]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hΦt)
    ((hC _ (memModZero_distS hφ _)).trans (mul_le_mul_right ?_ _))
  set Ψ' : 𝓢(Phase d, ℂ) :=
    SchwartzMap.postcompCLM (𝕜 := ℝ) (Complex.conjCLE : ℂ →L[ℝ] ℂ) Ψ
  have h2 (z : Phase d) : Ψ' z = conj (Ψ z) := rfl
  obtain ⟨k, hk, hk'⟩ := exists_synthesis_tfShift φ Ψ'
  have e : conjS (S Ψ) = k := by
    ext t
    rw [coe_conjS, hk]
    simp only [hS, ← integral_conj]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [h2, conjShift_apply, map_mul, Complex.conj_conj]
  rw [e, modNorm, eLpNorm_exponent_top (continuous_distStft _ _).aestronglyMeasurable]
  refine essSup_le_of_ae_le _ (.of_forall fun w ↦ ?_)
  change ‖distStft φ (distS k) w‖ₑ ≤ Φ
  rw [(isRepresentedBy_distS k).distStft_eq, hk']
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [hΦ, ← lintegral_sub_left_eq_self (fun z ↦ ‖stft φ φ z‖ₑ) w]
  refine lintegral_mono fun z ↦ ?_
  rw [eNorm_mul, ← ofReal_norm (Ψ' z), ← ofReal_norm (stft φ (tfShift z φ) w),
    norm_stft_tfShift, ofReal_norm (stft φ φ (w - z))]
  refine mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 ?_)
  rw [h2, RCLike.norm_conj]
  exact hΨ z

/-- A bounded conjugate-linear functional on `M⁰` that is the pairing with `f ∈ M¹` on `𝓢` is the
pairing with `f` on `M⁰`. -/
private theorem eq_distPairing_of_forall_schwartz (hφ : φ ≠ 0) (l : 𝓢'(Rd d, ℂ) → ℂ)
    (hadd : ∀ h k, MemModZero φ h → MemModZero φ k → l (h + k) = l h + l k)
    {C : ℝ≥0} (hC : ∀ h, MemModZero φ h → ‖l h‖ₑ ≤ C * modNorm φ ∞ h)
    {f : 𝓢'(Rd d, ℂ)} (hf1 : MemMod φ 1 f)
    (hS : ∀ k : 𝓢(Rd d, ℂ), distPairing φ f (distS k) = l (distS k))
    {h : 𝓢'(Rd d, ℂ)} (hh : MemModZero φ h) : l h = distPairing φ f h := by
  set c : ℂ := ((∫ t, ‖φ t‖ ^ 2 : ℝ) : ℂ)⁻¹ with hc
  set A := (C : ℝ≥0∞) + ‖c‖ₑ * ∫⁻ z, ‖distStft φ f z‖ₑ with hA
  have hi := integrable_distStft hf1
  have hAt : A ≠ ∞ := ENNReal.add_ne_top.2
    ⟨ENNReal.coe_ne_top, ENNReal.mul_ne_top eNorm_ne_top hi.2.ne⟩
  have hint (u : 𝓢'(Rd d, ℂ)) (hu : MemMod φ ∞ u) :
      Integrable (fun z ↦ distStft φ f z * conj (distStft φ u z)) := by
    refine hi.mul_bdd (c := (modNorm φ ∞ u).toReal)
      (Complex.continuous_conj.comp (continuous_distStft φ u)).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [RCLike.norm_conj, ← toReal_eNorm]
    exact ENNReal.toReal_mono hu.ne (enorm_distStft_le_modNorm_top u z)
  have key (ε : ℝ≥0∞) (hε : 0 < ε) (hεt : ε ≠ ∞) : ‖l h - distPairing φ f h‖ₑ ≤ ε * A := by
    obtain ⟨ψ, H', hH', hle⟩ := ((memModZero_iff hφ h).1 hh).2 ε hε
    have e : H' = distS ψ := by
      ext χ
      rw [hH' χ, isRepresentedBy_distS ψ χ]
    rw [e] at hle
    set u := h - distS ψ with hu
    have hdu (z : Phase d) : distStft φ u z = distStft φ h z - distStft φ (distS ψ) z := by
      have e' : u = h + (-1 : ℂ) • distS ψ := by
        ext χ
        simp [hu, sub_eq_add_neg]
      rw [e', distStft_add, distStft_smul, neg_one_mul, sub_eq_add_neg]
    have hu0 : MemModZero φ u := by
      refine ⟨hle.trans_lt hεt.lt_top, ?_⟩
      have := hh.2.sub (memModZero_distS hφ ψ).2
      rw [sub_zero] at this
      exact this.congr fun z ↦ (hdu z).symm
    have h1 : l h = l u + l (distS ψ) := by
      rw [← hadd _ _ hu0 (memModZero_distS hφ ψ), hu, sub_add_cancel]
    have h2 : distPairing φ f h = distPairing φ f u + distPairing φ f (distS ψ) := by
      simp only [distPairing, ← mul_add]
      rw [← integral_add (hint u hu0.1) (hint _ (memModZero_distS hφ ψ).1)]
      congr 1
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp only [hdu, map_sub]
      ring
    have h3 : ‖distPairing φ f u‖ₑ ≤ ‖c‖ₑ * (∫⁻ z, ‖distStft φ f z‖ₑ) * ε := by
      rw [distPairing, ← hc, eNorm_mul, mul_assoc]
      refine mul_le_mul_right ((eNorm_integral_le_lintegral_eNorm _).trans ?_) _
      rw [← lintegral_mul_const' _ _ hεt]
      refine lintegral_mono fun z ↦ ?_
      rw [eNorm_mul, RCLike.eNorm_conj]
      exact mul_le_mul_right ((enorm_distStft_le_modNorm_top u z).trans hle) _
    have h4 : l h - distPairing φ f h = l u - distPairing φ f u := by
      rw [h1, h2, hS]
      ring
    rw [h4, hA, mul_add, mul_comm ε, mul_comm ε]
    exact eNorm_sub_le.trans (add_le_add ((hC _ hu0).trans (mul_le_mul_right hle _)) h3)
  have h0 : ‖l h - distPairing φ f h‖ₑ ≤ 0 := by
    have ht : Tendsto (fun ε : ℝ≥0∞ ↦ ε * A) (𝓝[>] 0) (𝓝 (0 * A)) :=
      ENNReal.Tendsto.mul_const (tendsto_id.mono_left nhdsWithin_le_nhds) (Or.inr hAt)
    rw [zero_mul] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (eventually_ne_nhds ENNReal.zero_ne_top)] with ε hε hεt
    exact key ε hε hεt
  rwa [nonpos_iff_eq_zero, eNorm_eq_zero, sub_eq_zero] at h0

/-- **The duality `(M⁰)* = M¹`**: the bounded conjugate-linear functionals on `M⁰` are the maps
`h ↦ ⟨f, h⟩` for a unique `f ∈ M¹`. -/
theorem existsUnique_distPairing_eq (hφ : φ ≠ 0) (l : 𝓢'(Rd d, ℂ) → ℂ)
    (hadd : ∀ h k, MemModZero φ h → MemModZero φ k → l (h + k) = l h + l k)
    (hsmul : ∀ (c : ℂ) (h), MemModZero φ h → l (c • h) = conj c * l h)
    {C : ℝ≥0} (hC : ∀ h, MemModZero φ h → ‖l h‖ₑ ≤ C * modNorm φ ∞ h) :
    ∃! f : 𝓢'(Rd d, ℂ), MemMod φ 1 f ∧ ∀ h, MemModZero φ h → l h = distPairing φ f h := by
  obtain ⟨f, hfJ⟩ := exists_dist_of_bound_zero hφ l hadd hsmul hC
  have hf1 := memMod_one_of_bound_zero hφ l hC hfJ
  have hS (k : 𝓢(Rd d, ℂ)) : distPairing φ f (distS k) = l (distS k) := by
    have e : (fun t ↦ conj ((conjS k) t)) = ⇑k := by
      funext t
      rw [coe_conjS, Complex.conj_conj]
    rw [distPairing_eq_modPairing (isRepresentedBy_distS k), ← e, modPairing_conj_schwartz hφ, hfJ]
  have hrep (h : 𝓢'(Rd d, ℂ)) (hh : MemModZero φ h) : l h = distPairing φ f h :=
    eq_distPairing_of_forall_schwartz hφ l hadd hC hf1 hS hh
  refine ⟨f, ⟨hf1, hrep⟩, fun f' ⟨_, hf'⟩ ↦ eq_of_distStft_eq hφ fun z ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_schwartz_eq_tfShift z φ
  have e (g : 𝓢'(Rd d, ℂ)) : distStft φ g z = distPairing φ g (distS ψ) := by
    rw [distPairing_eq_modPairing (isRepresentedBy_distS ψ), hψ, ← modStft, modStft_schwartz hφ]
  rw [e, e, ← hf' _ (memModZero_distS hφ ψ), ← hrep _ (memModZero_distS hφ ψ)]

end GaborDeformation
