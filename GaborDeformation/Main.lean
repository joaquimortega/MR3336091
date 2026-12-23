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

## Implementation notes

* Theorem 7.1 is deduced from `exists_uniform_lowerFrameBound` (the argument of (vi) ⇒ (iii) of
  Theorem 5.1 along the deformed sets); the compactness of the sets is the general
  `Loc.exists_subseq_weakConv`.
* The bounds in `L²` of Remark 7.3 are obtained from the bounds in `M²` with a window `φ`,
  `‖φ‖₂ = 1`, and the distribution given by `f ∈ L²`.
* NOTEBOOK: Corollary 1.2 needs `d ≥ 1`. In part (b) the paper dilates by factors `α_n > 1` and
  writes `D⁺(α_n Λ) = α_n^{2d}`; here `α_n < 1` and `D⁺(α_n Λ) = α_n^{-2d} D⁺(Λ)`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- A distribution of norm `1` in `M^∞` has a point where `|V_φ f| > 1/2`. -/
private lemma exists_half_lt_enorm_distStft (hφ : φ ≠ 0) {f : 𝓢'(Rd d, ℂ)}
    (hf : modNorm φ ∞ f = 1) : ∃ z, (2 : ℝ≥0∞)⁻¹ < ‖distStft φ f z‖ₑ := by
  by_contra hcon
  push Not at hcon
  have hmem : MemMod φ ∞ f := by rw [MemMod, hf]; exact ENNReal.one_lt_top
  have hc : Continuous (distStft φ f) :=
    (continuous_modStft hmem (isFeichtinger_schwartz φ)).congr fun z ↦ modStft_schwartz hφ φ f z
  have h1 : modNorm φ ∞ f ≤ 2⁻¹ := by
    rw [modNorm, eLpNorm_exponent_top hc.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall hcon)
  rw [hf] at h1
  exact absurd h1 (not_le.2 ENNReal.one_half_lt_one)

/-- The end of the proof of Theorem 7.1: there is no sequence of normalized distributions of `M^∞`
whose coefficients along a subsequence of the deformed systems tend to `0`. -/
private lemma false_of_coefficients_tendsto_zero (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsGaborFrame g Λ)
    {τ : ℕ → Phase d → Phase d} (hτ : IsLipschitzDeformation τ Λ) {ns : ℕ → ℕ}
    (hns : StrictMono ns) {f : ℕ → 𝓢'(Rd d, ℂ)} (hf : ∀ m, modNorm φ ∞ (f m) = 1)
    (hsmall : ∀ m, ∀ a ∈ Λ, ‖modStft φ g (f m) (τ (ns m) a)‖ₑ ≤ (m : ℝ≥0∞)⁻¹) : False := by
  obtain ⟨hrs, hrd⟩ := lemma2_2a hg.1 hΛ
  choose z hz using fun m ↦ exists_half_lt_enorm_distStft hφ (hf m)
  set h : ℕ → 𝓢'(Rd d, ℂ) := fun m ↦ distShift (-z m) (f m) with hh
  have hh1 : ∀ m, modNorm φ ∞ (h m) ≤ ((1 : ℝ≥0) : ℝ≥0∞) := fun m ↦ by
    rw [hh, modNorm_distShift, hf m, ENNReal.coe_one]
  obtain ⟨k, h₀, hk, hh₀, hw⟩ := exists_subseq_tendstoWeakStar hφ hh1
  have hmem : MemMod φ ∞ h₀ := hh₀.trans_lt ENNReal.coe_lt_top
  obtain ⟨k', Γ, hk', -, hΓ⟩ := Loc.exists_subseq_weakConv
    fun j ↦ (fun b ↦ b - z (k j)) '' (τ (ns (k j)) '' Λ)
  rw [← weakConv_iff] at hΓ
  have hkk : StrictMono fun j ↦ k (k' j) := hk.comp hk'
  have hw' : TendstoWeakStar φ (fun j ↦ h (k (k' j))) h₀ :=
    fun u hu ↦ (hw u hu).comp hk'.tendsto_atTop
  have hlim := fun (g' : Rd d → ℂ) (hg' : IsFeichtinger g') (x : ℕ → Phase d) (a : Phase d)
      (hx : Tendsto x atTop (𝓝 a)) ↦
    TendstoWeakStar.tendsto_modStft hφ hg' (fun j ↦ hh1 (k (k' j))) hmem hw' hx
  have hne : h₀ ≠ 0 := by
    intro h0
    have h1 := (hlim φ (isFeichtinger_schwartz φ) (fun _ ↦ 0) 0 tendsto_const_nhds).eNorm
    have h2 : (2 : ℝ≥0∞)⁻¹ ≤ ‖modStft φ φ h₀ 0‖ₑ := by
      refine ge_of_tendsto' h1 fun j ↦ ?_
      rw [modStft_schwartz hφ, hh]
      have e := (exists_distShift (-z (k (k' j))) (f (k (k' j)))).choose_spec.1 φ 0
      change distStft φ (distShift _ _) 0 = _ at e
      rw [e, eNorm_mul, zero_sub, neg_neg]
      have : ∀ r : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ₑ = 1 := fun r ↦ by
        rw [← ofReal_norm, Complex.norm_exp]
        simp
      rw [this, one_mul]
      exact (hz _).le
    rw [h0] at h2
    simp [modStft, modPairing, distStft] at h2
  have hzero : ∀ a ∈ Γ, modStft φ g h₀ a = 0 := by
    intro a ha
    obtain ⟨x, hxm, hx⟩ := hΓ.exists_tendsto ha
    have h1 := (hlim g hg x a hx).eNorm
    have h2 : Tendsto (fun j ↦ ((k (k' j) : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
      ENNReal.tendsto_inv_nat_nhds_zero.comp hkk.tendsto_atTop
    have h3 : ‖modStft φ g h₀ a‖ₑ ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [hxm] with j hj
      obtain ⟨-, ⟨b, hb, rfl⟩, e⟩ := hj
      rw [← e, hh, modStft_distShift_neg, eNorm_mul]
      have : ∀ r : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ₑ = 1 := fun r ↦ by
        rw [← ofReal_norm, Complex.norm_exp]
        simp
      rw [this, one_mul, sub_add_cancel]
      exact hsmall _ b hb
    simpa using h3
  have hΓW : Γ ∈ weakLimits Λ :=
    lemma6_8b (hτ.subseq (hns.comp hkk)) hrd (z := fun j ↦ z (k (k' j))) hΓ
  have hinj : ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f} :=
    ((theorem5_1 hφ hg hrs).out 1 7).1 hΛ
  have h00 : MemMod φ ∞ (0 : 𝓢'(Rd d, ℂ)) := by
    have : distStft φ (0 : 𝓢'(Rd d, ℂ)) = 0 := rfl
    simp [MemMod, modNorm, this]
  refine hne (hinj Γ hΓW hmem h00 (funext fun a ↦ ?_))
  refine (hzero a a.property).trans ?_
  have : distStft φ (0 : 𝓢'(Rd d, ℂ)) = 0 := rfl
  simp [analysisOp, modStft, modPairing, this]

/-- The uniform lower bound on `M^∞` of Remark 7.3. -/
theorem exists_uniform_lowerFrameBound (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsGaborFrame g Λ) {τ : ℕ → Phase d → Phase d}
    (hτ : IsLipschitzDeformation τ Λ) :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ᶠ n in atTop, ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
      A * modNorm φ ∞ f ≤ ⨆ a : Λ, ‖modStft φ g f (τ n a)‖ₑ := by
  by_contra hcon
  have key : ∀ m : ℕ, ∃ᶠ n in atTop, ∃ f : 𝓢'(Rd d, ℂ), modNorm φ ∞ f = 1 ∧
      ∀ a ∈ Λ, ‖modStft φ g f (τ n a)‖ₑ ≤ (m : ℝ≥0∞)⁻¹ := by
    intro m
    set A : ℝ≥0 := ((m : ℝ≥0) + 1)⁻¹ with hA
    have hA0 : 0 < A := by positivity
    have h1 : ∃ᶠ n in atTop, ¬ ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
        A * modNorm φ ∞ f ≤ ⨆ a : Λ, ‖modStft φ g f (τ n a)‖ₑ :=
      fun h ↦ hcon ⟨A, hA0, h.mono fun n hn ↦ not_not.1 hn⟩
    refine h1.mono fun n hn ↦ ?_
    push Not at hn
    obtain ⟨f, hf, hlt⟩ := hn
    have h0 : modNorm φ ∞ f ≠ 0 := fun h ↦ by simp [h] at hlt
    set t : ℝ := (modNorm φ ∞ f).toReal⁻¹ with ht
    have hte : ‖(t : ℂ)‖ₑ = (modNorm φ ∞ f)⁻¹ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), ht,
        ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hf.ne), ENNReal.ofReal_toReal hf.ne]
    refine ⟨(t : ℂ) • f, ?_, fun a ha ↦ ?_⟩
    · have : distStft φ ((t : ℂ) • f) = (t : ℂ) • distStft φ f := rfl
      rw [modNorm, this, eLpNorm_const_smul, hte]
      exact ENNReal.inv_mul_cancel h0 hf.ne
    · rw [modStft, modPairing_smul_left, eNorm_mul, hte]
      have h2 : ‖modStft φ g f (τ n a)‖ₑ ≤ A * modNorm φ ∞ f :=
        (le_iSup (fun a : Λ ↦ ‖modStft φ g f (τ n a)‖ₑ) ⟨a, ha⟩).trans hlt.le
      refine (mul_le_mul_right h2 _).trans ?_
      rw [mul_left_comm, ENNReal.inv_mul_cancel h0 hf.ne, mul_one, hA,
        ENNReal.coe_inv (by positivity)]
      exact ENNReal.inv_le_inv.2 (by simp)
  obtain ⟨ns, hns, h⟩ := extraction_forall_of_frequently key
  choose f hf hsmall using h
  exact false_of_coefficients_tendsto_zero hφ hg hΛ hτ hns hf hsmall

/-- The square of the norm of `ℓ²`. -/
private lemma lpNorm_two_sq {ι : Type*} (c : ι → ℂ) : lpNorm 2 c ^ 2 = ∑' i, ‖c i‖ₑ ^ 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [lpNorm, ite_eq_right (by norm_num : (2 : ℝ≥0∞) ≠ ∞), h2, one_div,
    ENNReal.rpow_inv_natCast_pow two_ne_zero]
  simp only [ENNReal.rpow_natCast]

/-- A function of `L²` as a tempered distribution, with its norm in `M²` and its pairings. -/
private lemma exists_distribution_of_memLp (hφ : φ ≠ 0) (hφ2 : eLpNorm φ 2 = 1) {f : Rd d → ℂ}
    (hf : MemLp f 2) : ∃ T : 𝓢'(Rd d, ℂ), MemMod φ 2 T ∧ modNorm φ 2 T = eLpNorm f 2 ∧
      ∀ h : Rd d → ℂ, MemLp h 2 → modPairing φ T h = ∫ t, f t * conj (h t) := by
  set T : 𝓢'(Rd d, ℂ) := Lp.toTemperedDistribution (hf.toLp f) with hT
  have hrep : IsRepresentedBy T f := fun ψ ↦ by
    rw [hT, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [ht, smul_eq_mul, mul_comm]
  have hstft : distStft φ T = stft φ f := by
    funext z
    rw [distStft, hrep, stft]
    simp only [conjShift_apply]
  have hn : modNorm φ 2 T = eLpNorm f 2 := by
    rw [modNorm, hstft, eLpNorm_stft (φ.memLp 2 two_ne_zero volume) hf, hφ2, one_mul]
  exact ⟨T, by rw [MemMod, hn]; exact hf.eLpNorm_lt_top, hn,
    fun h hh ↦ hrep.modPairing_eq hφ hf hh⟩

/-- **Remark 7.3**: the frame bounds of the deformed systems are uniform for large `n`. -/
theorem remark7_3 {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborFrame g Λ) {τ : ℕ → Phase d → Phase d} (hτ : IsLipschitzDeformation τ Λ) :
    ∃ A B : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ f : Rd d → ℂ, MemLp f 2 →
      ENNReal.ofReal A * eLpNorm f 2 ^ 2 ≤ ∑' a : Λ, ‖stft g f (τ n a)‖ₑ ^ 2 ∧
        ∑' a : Λ, ‖stft g f (τ n a)‖ₑ ^ 2 ≤ ENNReal.ofReal B * eLpNorm f 2 ^ 2 := by
  obtain ⟨φ, hφ, hφ2⟩ := exists_schwartz_eLpNorm_two_eq_one d
  obtain ⟨A₀, hA₀, htop⟩ := exists_uniform_lowerFrameBound hφ hg hΛ hτ
  obtain ⟨Φ, hΦ, hfam⟩ := exists_isLocalizedFamily_gabor φ hg
  obtain ⟨N, hN⟩ := hτ.exists_isRelSep (lemma2_2a hg.1 hΛ).1
  obtain ⟨A, hA, h32⟩ := theorem3_2a_uniform hφ hΦ N hA₀
  obtain ⟨C, hC⟩ := exists_lpNorm_modPairing_le hφ hΦ N Unit
  refine ⟨(A : ℝ) ^ 2, (C : ℝ) ^ 2, by positivity, ?_⟩
  filter_upwards [htop, hN] with n hn hNn f hf
  have hF := hfam (fun a : Λ ↦ τ n a) N hNn
  have hlow : IsLowerFrameBound φ 2 (fun a : Λ ↦ tfShift (τ n a) g) A := by
    refine h32 hF ∞ 2 le_top one_le_two fun u hu ↦ ?_
    rw [lpNorm, ite_eq_left rfl]
    exact hn u hu
  obtain ⟨T, hTm, hTn, hTp⟩ := exists_distribution_of_memLp hφ hφ2 hf
  have hc : (fun a : Λ ↦ modPairing φ T (tfShift (τ n a) g)) = fun a : Λ ↦ stft g f (τ n a) :=
    funext fun a ↦ hTp _ (memLp_tfShift hg.1 _)
  have h1 := hlow T hTm
  have h2 := hC hF 2 one_le_two T
  rw [hc, hTn] at h1 h2
  have e : ∀ r : ℝ≥0, ENNReal.ofReal ((r : ℝ) ^ 2) = (r : ℝ≥0∞) ^ 2 := fun r ↦ by
    rw [ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [e, e, ← mul_pow, ← mul_pow, ← lpNorm_two_sq]
  exact ⟨pow_le_pow_left h1 2, pow_le_pow_left h2 2⟩

/-- **Theorem 7.1.** -/
theorem theorem7_1 {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborFrame g Λ) {τ : ℕ → Phase d → Phase d} (hτ : IsLipschitzDeformation τ Λ) :
    ∀ᶠ n in atTop, IsGaborFrame g (τ n '' Λ) := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  obtain ⟨A, hA, h⟩ := exists_uniform_lowerFrameBound hφ hg hΛ hτ
  have h2 := lemma6_7b hτ (lemma2_2a hg.1 hΛ).1
  filter_upwards [h, eventually_lt_of_limsup_lt h2] with n hn hr
  have e : IsGaborFrame g (τ n '' Λ) ↔ IsGaborPFrame φ ∞ g (τ n '' Λ) :=
    (theorem5_1 hφ hg hr).out 1 4
  refine e.2 ⟨(A : ℝ≥0∞), by exact_mod_cast hA, fun f hf ↦ ?_⟩
  refine (hn f hf).trans (iSup_le fun a ↦ ?_)
  rw [lpNorm, ite_eq_left rfl]
  exact le_iSup (fun b : τ n '' Λ ↦ ‖modPairing φ f (tfShift (b : Phase d) g)‖ₑ)
    ⟨τ n a, mem_image_of_mem _ a.property⟩

/-- If `G(g, Λ)` is not an `∞`-Riesz sequence, there are normalized sequences whose synthesis is
arbitrarily small. -/
private lemma exists_normalized_of_not_isGaborPRiesz (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ¬ IsGaborPRiesz φ ∞ g Λ) {A : ℝ≥0∞} (hA : 0 < A) :
    ∃ c : Λ → ℂ, lpNorm ∞ c = 1 ∧ modNorm φ ∞ (synthesisOp g Λ c) ≤ A := by
  have h1 : ¬ IsLowerRieszBound φ ∞ (fun a : Λ ↦ tfShift (a : Phase d) g) A :=
    fun hb ↦ h ⟨A, hA, hb⟩
  rw [IsLowerRieszBound] at h1
  push Not at h1
  obtain ⟨c, hc, hlt⟩ := h1
  change modNorm φ ∞ (synthesisOp g Λ c) < _ at hlt
  have h0 : lpNorm ∞ c ≠ 0 := fun h ↦ by simp [h] at hlt
  set t : ℝ := (lpNorm ∞ c).toReal⁻¹ with ht
  have hte : ‖(t : ℂ)‖ₑ = (lpNorm ∞ c)⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), ht,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 hc.ne), ENNReal.ofReal_toReal hc.ne]
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
  have hNn : Loc.IsRelSep N fun a : Λ ↦ (a : Phase d) := fun z ↦ by
    have := le_iSup (fun x : Phase d ↦ (Λ ∩ ball x 1).encard) z
    change _ ≤ rel Λ at this
    rw [← hN] at this
    refine le_trans ?_ this
    rw [← Subtype.val_injective.encard_image]
    exact encard_le_encard (by rintro _ ⟨a, ha, rfl⟩; exact ⟨a.property, ha⟩)
  obtain ⟨Φ, -, hfam⟩ := exists_isLocalizedFamily_gabor φ hg
  have hsm : synthesisOp g Λ ((t : ℂ) • c) = (t : ℂ) • synthesisOp g Λ c :=
    (hfam _ N hNn).synthesis_smul hφ _ hc
  refine ⟨(t : ℂ) • c, ?_, ?_⟩
  · have : lpNorm ∞ ((t : ℂ) • c) = ‖(t : ℂ)‖ₑ * lpNorm ∞ c := by
      simp only [lpNorm, ite_eq_left, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]
    rw [this, hte, ENNReal.inv_mul_cancel h0 hc.ne]
  · have : distStft φ ((t : ℂ) • synthesisOp g Λ c) =
        (t : ℂ) • distStft φ (synthesisOp g Λ c) := rfl
    rw [hsm, modNorm, this, eLpNorm_const_smul, hte]
    refine (mul_le_mul_right hlt.le _).trans ?_
    rw [mul_left_comm, ENNReal.inv_mul_cancel h0 hc.ne, mul_one]

/-- **Theorem 7.2.** -/
theorem theorem7_2 {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborRieszSequence g Λ) {τ : ℕ → Phase d → Phase d}
    (hτ : IsLipschitzDeformation τ Λ) :
    ∀ᶠ n in atTop, IsGaborRieszSequence g (τ n '' Λ) := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hsep : IsSeparated Λ := lemma2_2b hg.1 hΛ
  obtain ⟨δ, hδ0, hδ⟩ := exists_between (lemma6_7a hτ hsep)
  have hev := eventually_lt_of_lt_liminf hδ
  by_contra hcon
  obtain ⟨ns, hns, h⟩ := extraction_of_frequently_atTop
    ((not_eventually.1 hcon).and_eventually hev)
  have hsn : ∀ m, IsSeparated (τ (ns m) '' Λ) := fun m ↦ hδ0.trans (h m).2
  have hc : ∀ m : ℕ, ∃ c : (τ (ns m) '' Λ : Set (Phase d)) → ℂ, lpNorm ∞ c = 1 ∧
      modNorm φ ∞ (synthesisOp g (τ (ns m) '' Λ) c) ≤ (m : ℝ≥0∞)⁻¹ := by
    intro m
    have e : IsGaborRieszSequence g (τ (ns m) '' Λ) ↔ IsGaborPRiesz φ ∞ g (τ (ns m) '' Λ) :=
      (theorem5_4 hφ hg (hsn m)).out 1 4
    exact exists_normalized_of_not_isGaborPRiesz hφ hg (hsn m).isRelativelySeparated
      (fun h' ↦ (h m).1 (e.2 h')) (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top m))
  choose c hc1 hc2 using hc
  have hinf : 0 < ⨅ m, sep (τ (ns m) '' Λ) := hδ0.trans_le (le_iInf fun m ↦ (h m).2.le)
  have htend : Tendsto (fun m ↦ modNorm φ ∞ (synthesisOp g (τ (ns m) '' Λ) (c m))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) hc2
  obtain ⟨k, a, Γ, c₀, hk, -, hΓ, hc0, hcb, hs⟩ := lemma5_6 hφ hg hinf hc1 htend
  choose b hb hba using fun j ↦ (a j).property
  have hΓW : Γ ∈ weakLimits Λ := by
    refine lemma6_8a (hτ.subseq (hns.comp hk)) (a := b) hb ?_
    simp only [Function.comp_apply, hba]
    exact hΓ
  have hinj : ∀ Γ ∈ weakLimits Λ, InjOn (synthesisOp g Γ) {c | lpNorm ∞ c < ∞} :=
    ((theorem5_4 hφ hg hsep).out 1 7).1 hΛ
  have h00 : lpNorm ∞ (0 : Γ → ℂ) < ∞ := by simp [lpNorm]
  have hs0 : synthesisOp g Γ 0 = 0 :=
    IsSynthesis.eq_synthesis fun ψ ↦ by simp [hasSum_zero]
  exact hc0 (hinj Γ hΓW hcb h00 (hs.trans hs0.symm))

/-- A differentiable deformation of Theorem 1.1 is a translate of a Lipschitz deformation. -/
private lemma isLipschitzDeformation_sub_apply_zero {T : ℕ → Phase d → Phase d}
    (hT : ∀ n, Differentiable ℝ (T n))
    (hDT : Tendsto (fun n ↦ ⨆ z : Phase d,
      ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop (𝓝 0))
    (Λ : Set (Phase d)) :
    IsLipschitzDeformation (fun n z ↦ T n z - T n 0) Λ ∧
      ∀ n, T n '' Λ = (fun a ↦ a + T n 0) '' ((fun z ↦ T n z - T n 0) '' Λ) := by
  refine ⟨remark6_5 (fun n ↦ (hT n).sub_const _) (fun n ↦ sub_self _) ?_ Λ, fun n ↦ ?_⟩
  · simpa only [fderiv_sub_const] using hDT
  · simp only [image_image, sub_add_cancel]

/-- **Theorem 1.1 (a).** -/
theorem theorem1_1a {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    {T : ℕ → Phase d → Phase d} (hT : ∀ n, Differentiable ℝ (T n))
    (hDT : Tendsto (fun n ↦ ⨆ z : Phase d,
      ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop (𝓝 0))
    (hΛ : IsGaborFrame g Λ) : ∀ᶠ n in atTop, IsGaborFrame g (T n '' Λ) := by
  obtain ⟨hS, himg⟩ := isLipschitzDeformation_sub_apply_zero hT hDT Λ
  filter_upwards [theorem7_1 hg hΛ hS] with n hn
  rw [himg n, isGaborFrame_translate_iff]
  exact hn

/-- **Theorem 1.1 (b).** -/
theorem theorem1_1b {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    {T : ℕ → Phase d → Phase d} (hT : ∀ n, Differentiable ℝ (T n))
    (hDT : Tendsto (fun n ↦ ⨆ z : Phase d,
      ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop (𝓝 0))
    (hΛ : IsGaborRieszSequence g Λ) : ∀ᶠ n in atTop, IsGaborRieszSequence g (T n '' Λ) := by
  obtain ⟨hS, himg⟩ := isLipschitzDeformation_sub_apply_zero hT hDT Λ
  filter_upwards [theorem7_2 hg hΛ hS] with n hn
  rw [himg n, isGaborRieszSequence_translate_iff hg.1]
  exact hn

/-- Dilations with factors that tend to `1` are differentiable deformations. -/
private lemma tendsto_iSup_fderiv_smul {α : ℕ → ℝ} (hα : Tendsto α atTop (𝓝 1)) :
    Tendsto (fun n ↦ ⨆ z : Phase d,
      ‖fderiv ℝ (fun x : Phase d ↦ α n • x) z - ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop
      (𝓝 0) := by
  have h : ∀ n (z : Phase d), fderiv ℝ (fun x : Phase d ↦ α n • x) z =
      α n • ContinuousLinearMap.id ℝ (Phase d) := fun n z ↦
    (α n • ContinuousLinearMap.id ℝ (Phase d)).fderiv
  have h0 : Tendsto (fun n ↦ ‖α n • ContinuousLinearMap.id ℝ (Phase d) -
      ContinuousLinearMap.id ℝ (Phase d)‖ₑ) atTop (𝓝 0) := by
    have := ((hα.smul_const (ContinuousLinearMap.id ℝ (Phase d))).sub_const
      (ContinuousLinearMap.id ℝ (Phase d))).eNorm
    rw [one_smul, sub_self] at this
    rwa [← ofReal_norm, norm_zero, ENNReal.ofReal_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le)
    fun n ↦ iSup_le fun z ↦ ?_
  rw [h]

/-- **Corollary 1.2 (a)**, the Balian–Low theorem for non-uniform Gabor frames. -/
theorem corollary1_2a (hd : 1 ≤ d) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborFrame g Λ) : 1 < lowerDensity Λ := by
  refine lt_of_not_ge fun hle ↦ ?_
  set α : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1) with hαdef
  have hα : Tendsto α atTop (𝓝 1) := by
    rw [hαdef]
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  obtain ⟨n, hn⟩ := (theorem1_1a hg (T := fun n x ↦ α n • x)
    (fun n ↦ (α n • ContinuousLinearMap.id ℝ (Phase d)).differentiable)
    (tendsto_iSup_fderiv_smul hα) hΛ).exists
  have h1 : 1 < α n := by
    rw [hαdef]
    exact lt_add_of_pos_right _ (by positivity)
  have hfr : Module.finrank ℝ (Phase d) ≠ 0 := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    omega
  have h2 := one_le_lowerDensity hg.1 hn
  rw [lowerDensity_smul Λ (one_pos.trans h1)] at h2
  refine absurd (h2.trans (mul_le_of_le_one_right' hle)) (not_le.2 ?_)
  rw [ENNReal.ofReal_lt_one]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 hfr)

/-- **Corollary 1.2 (b)**, the Balian–Low theorem for non-uniform Gabor Riesz sequences. -/
theorem corollary1_2b (hd : 1 ≤ d) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsGaborRieszSequence g Λ) : upperDensity Λ < 1 := by
  refine lt_of_not_ge fun hle ↦ ?_
  set α : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2) with hαdef
  have hα : Tendsto α atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      refine h.congr fun n ↦ ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring
    rw [hαdef]
    simpa using h'.const_sub (1 : ℝ)
  obtain ⟨n, hn⟩ := (theorem1_1b hg (T := fun n x ↦ α n • x)
    (fun n ↦ (α n • ContinuousLinearMap.id ℝ (Phase d)).differentiable)
    (tendsto_iSup_fderiv_smul hα) hΛ).exists
  have h0 : 0 < α n := by
    have : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact sub_pos.2 this
  have h1 : α n < 1 := by
    rw [hαdef]
    exact sub_lt_self _ (by positivity)
  have hfr : Module.finrank ℝ (Phase d) ≠ 0 := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
    omega
  have h2 := upperDensity_le_one hg.1 hn
  rw [upperDensity_smul Λ h0] at h2
  refine absurd ((mul_le_mul_right hle _).trans h2) (not_le.2 ?_)
  rw [mul_one, ENNReal.one_lt_ofReal]
  exact one_lt_inv_iff₀.2 ⟨pow_pos h0 _, pow_lt_one₀ h0.le h1 hfr⟩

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

/-- The image of the deformation of Example 7.4 does not meet the odd annuli. -/
private lemma not_mem_annulus_annularMap (n l : ℕ) (z : Phase d) :
    ¬ ((1 + 1 / ((n : ℝ) + 1)) ^ (2 * l + 1) ≤ ‖annularMap n z‖ ∧
      ‖annularMap n z‖ < (1 + 1 / ((n : ℝ) + 1)) ^ (2 * l + 2)) := by
  set q : ℝ := 1 + 1 / ((n : ℝ) + 1) with hq
  have hq1 : 1 < q := lt_add_of_pos_right _ (by positivity)
  have hq0 : 0 < q := one_pos.trans hq1
  rintro ⟨h1, h2⟩
  by_cases h : ∃ l : ℕ, q ^ (2 * l + 1) ≤ ‖z‖ ∧ ‖z‖ < q ^ (2 * l + 2)
  · have e : annularMap n z = q • z := by rw [annularMap, ← hq, ite_eq_left h]
    rw [e, norm_smul, Real.norm_of_nonneg hq0.le] at h1 h2
    obtain ⟨m, h3, h4⟩ := h
    have h5 : q ^ (2 * m + 2) ≤ q * ‖z‖ := by
      rw [pow_succ' q (2 * m + 1)]
      exact mul_le_mul_of_nonneg_left h3 hq0.le
    have h6 : q * ‖z‖ < q ^ (2 * m + 3) := by
      rw [pow_succ' q (2 * m + 2)]
      exact mul_lt_mul_of_pos_left h4 hq0
    have h7 := (pow_lt_pow_iff_right₀ hq1).1 (h5.trans_lt h2)
    have h8 := (pow_lt_pow_iff_right₀ hq1).1 (h1.trans_lt h6)
    omega
  · have e : annularMap n z = z := by rw [annularMap, ← hq, ite_eq_right h]
    rw [e] at h1 h2
    exact h ⟨l, h1, h2⟩

/-- The deformed set of Example 7.4 has arbitrarily large holes. -/
private lemma hole_image_annularMap (hd : 1 ≤ d) (n : ℕ) (Λ : Set (Phase d)) :
    hole (annularMap n '' Λ) = ∞ := by
  set q : ℝ := 1 + 1 / ((n : ℝ) + 1) with hq
  have hq1 : 1 < q := lt_add_of_pos_right _ (by positivity)
  have : Nonempty (Fin d ⊕ Fin d) := ⟨.inl ⟨0, hd⟩⟩
  set r : ℕ → ℝ := fun l ↦ q ^ (2 * l + 1) * (q - 1) / 2 with hr
  have hrt : Tendsto r atTop atTop := by
    have h1 : Tendsto (fun l : ℕ ↦ 2 * l + 1) atTop atTop :=
      tendsto_atTop_mono (fun l ↦ show l ≤ 2 * l + 1 by omega) tendsto_id
    exact (((tendsto_pow_atTop_atTop_of_one_lt hq1).comp h1).atTop_mul_const
      (sub_pos.2 hq1)).atTop_div_const two_pos
  have hle : ∀ l, ENNReal.ofReal (r l) ≤ hole (annularMap n '' Λ) := by
    intro l
    obtain ⟨x, hx⟩ := exists_norm_eq (Phase d)
      (show 0 ≤ q ^ (2 * l + 1) * (q + 1) / 2 by positivity)
    refine le_iSup_of_le x (le_iInf₂ fun a ha ↦ ?_)
    obtain ⟨z, -, rfl⟩ := ha
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦ ?_)
    rw [dist_comm, dist_eq_norm] at hlt
    have h3 := abs_lt.1 ((abs_norm_sub_norm_le (annularMap n z) x).trans_lt hlt)
    rw [hx, hr] at h3
    refine not_mem_annulus_annularMap n l z ⟨?_, ?_⟩
    · rw [← hq]
      linarith [h3.1]
    · rw [← hq, pow_succ q (2 * l + 1)]
      linarith [h3.2]
  exact top_unique (le_of_tendsto' (ENNReal.tendsto_ofReal_atTop.comp hrt) hle)

/-- **Example 7.4.** Each point moves less than under the dilation by `1 + 1/n`, but the deformed
set has arbitrarily large holes, its lower density is `0`, and it does not give a frame. -/
theorem example7_4 (hd : 1 ≤ d) (n : ℕ) (Λ : Set (Phase d)) :
    (∀ z : Phase d, ‖annularMap n z - z‖ ≤ ‖(1 + 1 / ((n : ℝ) + 1)) • z - z‖) ∧
      hole (annularMap n '' Λ) = ∞ ∧ lowerDensity (annularMap n '' Λ) = 0 ∧
      ∀ g : Rd d → ℂ, MemLp g 2 → ¬ IsGaborFrame g (annularMap n '' Λ) := by
  have hhole := hole_image_annularMap hd n Λ
  have hnd : ¬ IsRelativelyDense (annularMap n '' Λ) := by simp [IsRelativelyDense, hhole]
  refine ⟨fun z ↦ ?_, hhole, ?_, fun g hg h ↦ hnd (lemma2_2a hg h).2⟩
  · unfold annularMap
    split_ifs
    · exact le_rfl
    · simp
  · exact nonpos_iff_eq_zero.1 (not_lt.1 fun h ↦ hnd (isRelativelyDense_iff_lowerDensity.2 h))

end GaborDeformation
