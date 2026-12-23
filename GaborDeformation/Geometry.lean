/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Operators

/-!
# Lemma 2.2 and the analysis operator on `L²`

Lemma 2.2, the invariance of frames and Riesz sequences under translations, and the equivalence with
the `2`-frames and `2`-Riesz sequences of `M²`.

## Implementation notes

* NOTEBOOK: in the proof of Lemma 2.2 (b) the paper asserts that `‖π(λ_n) g - π(γ_n) g‖ → 0` if
  `|λ_n - γ_n| → 0`. This is false in general, because of the phase in the commutation rule (7).
  A unimodular factor is needed, and then the argument works.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- An upper frame bound implies relative separation. -/
private lemma isRelativelySeparated_of_upper {g : Rd d → ℂ} (hg : MemLp g 2)
    (hg0 : ¬ g =ᵐ[volume] 0) {Λ : Set (Phase d)} {B : ℝ}
    (hB : ∀ f : Rd d → ℂ, MemLp f 2 →
      ∑' a : Λ, ‖stft g f a‖ₑ ^ 2 ≤ ENNReal.ofReal B * eLpNorm f 2 ^ 2) :
    IsRelativelySeparated Λ := by
  have h00 : stft g g 0 ≠ 0 := fun h0 ↦ by
    have h1 : stft g g 0 = ((∫ t, ‖g t‖ ^ 2 : ℝ) : ℂ) := by
      rw [stft, tfShift_zero, ← integral_complex_ofReal]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp [RCLike.mul_conj]
    rw [h1, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg)] at h0
    exact hg0 (h0.mono fun t ht ↦ by simpa using ht)
  set c : ℝ≥0∞ := ‖stft g g 0‖ₑ / 2
  have hc0 : c ≠ 0 := ENNReal.div_ne_zero.2 ⟨by simpa using h00, ENNReal.ofNat_ne_top⟩
  have hopen : IsOpen {u | c < ‖stft g g u‖ₑ} :=
    isOpen_lt continuous_const (continuous_stft hg hg).eNorm
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hopen 0
    (ENNReal.half_lt_self (by simpa using h00) eNorm_ne_top)
  set T : ℝ≥0∞ := ENNReal.ofReal B * eLpNorm g 2 ^ 2
  have hT : T ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hg.eLpNorm_ne_top)
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt
    (ENNReal.div_ne_top hT (pow_ne_zero 2 hc0))
  have hball (z : Phase d) : (Λ ∩ ball z r).encard ≤ M := by
    have h1 : ((Λ ∩ ball z r).encard : ℝ≥0∞) * c ^ 2 ≤ T := by
      have h2 := hB (tfShift z g) (memLp_tfShift hg z)
      rw [eLpNorm_tfShift 2 hg.aestronglyMeasurable] at h2
      refine le_trans ?_ h2
      set I : Set Λ := ((↑) : Λ → Phase d) ⁻¹' ball z r
      have hI : (Λ ∩ ball z r).encard = I.encard := by
        rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
      rw [hI, ← ENNReal.tsum_set_const]
      refine le_trans (tsum_le_tsum fun a ↦ ?_) (tsum_comp_le_tsum_of_injective
        Subtype.val_injective fun a : Λ ↦ ‖stft g (tfShift z g) a‖ₑ ^ 2)
      have ha : ((a : Λ) : Phase d) - z ∈ ball (0 : Phase d) r := by
        rw [mem_ball_zero_iff, ← dist_eq_norm]
        exact a.property
      refine pow_le_pow_left₀ zero_le ?_ 2
      rw [← ofReal_norm (stft g (tfShift z g) _), norm_stft_tfShift, ofReal_norm]
      exact (hsub ha).le
    have h3 := (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero 2 hc0))
      (Or.inr hT)).2 h1
    exact_mod_cast h3.trans hM.le
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Phase d) 1) hr
  refine isRelativelySeparated_iff.2 ⟨∑ _e ∈ ht.toFinset, M, fun x ↦ ?_⟩
  have h1 : Λ ∩ ball x 1 ⊆ ⋃ e ∈ ht.toFinset, Λ ∩ ball (x + e) r := by
    rintro a ⟨ha, hax⟩
    have h0 : a - x ∈ closedBall (0 : Phase d) 1 := by
      rw [mem_closedBall_zero_iff, ← dist_eq_norm]
      exact (mem_ball.1 hax).le
    obtain ⟨e, he, hae⟩ := mem_iUnion₂.1 (hcov h0)
    refine mem_iUnion₂.2 ⟨e, ht.mem_toFinset.2 he, ha, ?_⟩
    rw [mem_ball, dist_eq_norm, ← sub_sub]
    rwa [mem_ball, dist_eq_norm] at hae
  have hunion (s : Finset (Phase d)) :
      (⋃ e ∈ s, Λ ∩ ball (x + e) r).encard ≤ (∑ _e ∈ s, M : ℕ) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha, Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hball _) ih)
  exact (encard_le_encard h1).trans (hunion _)

/-- A lower frame bound implies relative density. -/
private lemma isRelativelyDense_of_lower {g : Rd d → ℂ} (hg : MemLp g 2)
    {Λ : Set (Phase d)} {A : ℝ} (hA : 0 < A)
    (hlow : ∀ f : Rd d → ℂ, MemLp f 2 →
      ENNReal.ofReal A * eLpNorm f 2 ^ 2 ≤ ∑' a : Λ, ‖stft g f a‖ₑ ^ 2)
    (hrs : IsRelativelySeparated Λ) : IsRelativelyDense Λ := by
  obtain ⟨φ, -, hφ1⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hφ2 := φ.memLp 2 two_ne_zero volume
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hrs
  obtain ⟨C, hC⟩ := Loc.exists_tsum_indicator_le (Phase d)
  set Θ : Phase d → ℝ≥0∞ := fun u ↦ ‖stft g φ u‖ₑ ^ 2 with hΘ
  have hfin : ∫⁻ u, Loc.sup1 Θ u ≠ ∞ := by
    have h1 : Θ = fun u ↦ (fun v ↦ ‖stft φ g v‖ₑ ^ 2) (-u) := by
      funext u
      simp only [hΘ, ← ofReal_norm, norm_stft_swap g φ u]
    rw [← Loc.amalgamNorm_eq, h1,
      Loc.amalgamNorm_comp_neg (fun v ↦ ‖stft φ g v‖ₑ ^ 2)]
    exact (lintegral_iSup_stft_sq_lt_top (isFeichtinger_schwartz φ) hg).ne
  have htend := (Loc.tendsto_setLIntegral_norm_gt (Loc.measurable_sup1 Θ) hfin).comp
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop)
  have htend' := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞) * N) htend
    (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top N)))
  rw [mul_zero] at htend'
  obtain ⟨n, hn⟩ := (htend'.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hA))).exists
  rw [isRelativelyDense_iff]
  refine ⟨n + 1, by positivity, fun z ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := hlow (tfShift z φ) (memLp_tfShift hφ2 z)
  rw [eLpNorm_tfShift 2 hφ2.aestronglyMeasurable, hφ1, one_pow, mul_one] at h1
  set S : Set (Phase d) := {u | (n : ℝ) ≤ ‖u‖}
  have h2 (a : Λ) : ‖stft g (tfShift z φ) a‖ₑ ^ 2 = S.indicator Θ ((a : Phase d) - z) := by
    have ha : (a : Phase d) - z ∈ S := by
      have := hcon a a.property
      rw [dist_comm, dist_eq_norm] at this
      exact le_trans (by linarith) this
    rw [indicator_of_mem ha]
    simp only [hΘ, ← ofReal_norm, norm_stft_tfShift]
  have h3 : thickening 1 S ⊆ {u : Phase d | (n : ℝ) + -1 < ‖u‖} := fun u hu ↦ by
    obtain ⟨v, hv, huv⟩ := mem_thickening_iff.1 hu
    have h4 := norm_sub_norm_le v u
    rw [← dist_eq_norm, dist_comm] at h4
    have h5 : (n : ℝ) ≤ ‖v‖ := hv
    exact show (n : ℝ) + -1 < ‖u‖ by linarith
  refine hn.not_ge (h1.trans ?_)
  simp only [h2]
  refine (hC Θ N ((↑) : Λ → Phase d) (Loc.isRelSep_coe hN) S z).trans ?_
  exact mul_le_mul' le_rfl (lintegral_mono_set h3)

/-- **Lemma 2.2 (a).** -/
theorem lemma2_2a {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)} (h : IsGaborFrame g Λ) :
    IsRelativelySeparated Λ ∧ IsRelativelyDense Λ := by
  obtain ⟨A, B, hA, hframe⟩ := h
  obtain ⟨φ, -, hφ1⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hg0 : ¬ g =ᵐ[volume] 0 := fun h0 ↦ by
    have h1 := (hframe φ (φ.memLp 2 two_ne_zero volume)).1
    have h2 (z : Phase d) : stft g φ z = 0 := by
      rw [stft_congr h0 (EventuallyEq.refl _ φ)]
      simp [stft, tfShift]
    simp [h2, hφ1, hA.not_ge] at h1
  exact ⟨isRelativelySeparated_of_upper hg hg0 fun f hf ↦ (hframe f hf).2,
    isRelativelyDense_of_lower hg hA (fun f hf ↦ (hframe f hf).1)
      (isRelativelySeparated_of_upper hg hg0 fun f hf ↦ (hframe f hf).2)⟩

/-- **Lemma 2.2 (b).** -/
theorem lemma2_2b {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborRieszSequence g Λ) : IsSeparated Λ := by
  obtain ⟨A, B, hA, hR⟩ := h
  have h0 : Tendsto (fun w : Phase d ↦ eLpNorm (tfShift w g - g) 2 ^ 2) (𝓝 0) (𝓝 0) := by
    have := ENNReal.Tendsto.pow (n := 2) (tendsto_eLpNorm_tfShift_sub hg (0 : Phase d))
    simpa using this
  have h2A : 0 < ENNReal.ofReal A * 2 :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hA).ne' two_ne_zero
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 (h0.eventually (gt_mem_nhds h2A))
  rw [isSeparated_iff]
  refine ⟨δ, hδ, fun a ha b hb hab ↦ not_lt.1 fun hlt ↦ ?_⟩
  set u : Phase d := b - a with hu
  have hus : eLpNorm (tfShift u g - g) 2 ^ 2 < ENNReal.ofReal A * 2 := by
    refine hsmall ?_
    rwa [dist_zero_right, ← dist_eq_norm, dist_comm]
  set θ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (⟪u.freq, a.pos⟫ : ℝ))) with hθ
  have hθ1 : ‖θ‖ₑ = 1 := by
    rw [← ofReal_norm]
    simp [hθ, Complex.norm_exp]
  have hθ0 : θ ≠ 0 := Complex.exp_ne_zero _
  set x : Λ := ⟨a, ha⟩
  set y : Λ := ⟨b, hb⟩
  have hxy : x ≠ y := fun h ↦ hab (congrArg Subtype.val h)
  classical
  set c : Λ →₀ ℂ := Finsupp.single y θ - Finsupp.single x 1 with hc
  have hcx : c x = -1 := by
    simp [hc, Finsupp.single_eq_of_ne hxy]
  have hcy : c y = θ := by
    simp [hc, Finsupp.single_eq_of_ne hxy.symm]
  have hsupp : c.support = {x, y} := by
    ext w
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton]
    by_cases hwx : w = x
    · simp [hwx, hcx]
    by_cases hwy : w = y
    · simp [hwy, hcy, hθ0]
    simp [hc, Finsupp.single_eq_of_ne hwx, Finsupp.single_eq_of_ne hwy, hwx, hwy]
  have h1 := (hR c).1
  have hsum : ∑ w ∈ c.support, ‖c w‖ₑ ^ 2 = 2 := by
    rw [hsupp, Finset.sum_pair hxy, hcx, hcy, hθ1, eNorm_neg, eNorm_one, one_pow,
      one_add_one_eq_two]
  have hfun : (fun t ↦ ∑ w ∈ c.support, c w * tfShift (w : Phase d) g t) =
      tfShift a (tfShift u g - g) := by
    have h3 : tfShift a (tfShift u g) = θ • tfShift b g := by
      rw [tfShift_tfShift, hu, add_sub_cancel]
    have h4 : tfShift a (tfShift u g - g) = tfShift a (tfShift u g) - tfShift a g := by
      funext t
      simp only [tfShift, Pi.sub_apply, mul_sub]
    funext t
    rw [h4, h3, hsupp, Finset.sum_pair hxy, hcx, hcy]
    simp only [x, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsum, hfun, eLpNorm_tfShift 2
    ((memLp_tfShift hg u).sub hg).aestronglyMeasurable] at h1
  exact hus.not_ge h1

private lemma isGaborFrame_translate {g : Rd d → ℂ} {Λ : Set (Phase d)} (z : Phase d)
    (h : IsGaborFrame g Λ) : IsGaborFrame g ((fun a ↦ a + z) '' Λ) := by
  obtain ⟨A, B, hA, hframe⟩ := h
  refine ⟨A, B, hA, fun f hf ↦ ?_⟩
  have h1 := hframe (tfShift (-z) f) (memLp_tfShift hf _)
  rw [eLpNorm_tfShift 2 hf.aestronglyMeasurable] at h1
  have h2 (a : Λ) : ‖stft g (tfShift (-z) f) a‖ₑ = ‖stft g f ((a : Phase d) + z)‖ₑ := by
    rw [← ofReal_norm, norm_stft_tfShift, sub_neg_eq_add, ofReal_norm]
  simp only [h2] at h1
  rwa [tsum_image (fun b ↦ ‖stft g f b‖ₑ ^ 2) (add_left_injective z).injOn]

private lemma image_add_neg (Λ : Set (Phase d)) (z : Phase d) :
    (fun a ↦ a + -z) '' ((fun a ↦ a + z) '' Λ) = Λ := by
  rw [image_image]
  simp

/-- The frame property does not change if the set is translated. -/
theorem isGaborFrame_translate_iff (g : Rd d → ℂ) (Λ : Set (Phase d)) (z : Phase d) :
    IsGaborFrame g ((fun a ↦ a + z) '' Λ) ↔ IsGaborFrame g Λ := by
  refine ⟨fun h ↦ ?_, isGaborFrame_translate z⟩
  simpa only [image_add_neg] using isGaborFrame_translate (-z) h

private lemma isGaborRieszSequence_translate {g : Rd d → ℂ} (hg : MemLp g 2)
    {Λ : Set (Phase d)} (z : Phase d) (h : IsGaborRieszSequence g Λ) :
    IsGaborRieszSequence g ((fun a ↦ a + z) '' Λ) := by
  obtain ⟨A, B, hA, hR⟩ := h
  refine ⟨A, B, hA, fun c ↦ ?_⟩
  set e := Equiv.Set.image (fun a ↦ a + z) Λ (add_left_injective z)
  set θ : Λ → ℂ := fun a ↦
    Complex.exp (2 * Real.pi * Complex.I * (⟪(a : Phase d).freq, z.pos⟫ : ℝ)) with hθ
  have hθ1 (a : Λ) : ‖θ a‖ₑ = 1 := by
    rw [← ofReal_norm]
    simp [hθ, Complex.norm_exp]
  have hsh (a : Λ) : tfShift (e a : Phase d) g = θ a • tfShift z (tfShift (a : Phase d) g) := by
    have : (e a : Phase d) = z + a := add_comm _ _
    rw [this, tfShift_tfShift, smul_smul, hθ, ← Complex.exp_add, add_neg_cancel,
      Complex.exp_zero, one_smul]
  set c' : Λ →₀ ℂ := Finsupp.onFinset (c.support.map e.symm.toEmbedding)
    (fun a ↦ θ a * c (e a)) fun a ha ↦ by
      refine Finset.mem_map.2 ⟨e a, ?_, e.symm_apply_apply a⟩
      exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul ha)
  have hsupp : c'.support = c.support.map e.symm.toEmbedding := by
    ext a
    rw [Finsupp.mem_support_iff, Finset.mem_map_equiv, Equiv.symm_symm, Finsupp.mem_support_iff]
    simp [c', hθ, Complex.exp_ne_zero]
  have hnorm : ∑ a ∈ c'.support, ‖c' a‖ₑ ^ 2 = ∑ b ∈ c.support, ‖c b‖ₑ ^ 2 := by
    rw [hsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [c', eNorm_mul, hθ1]
  have hfun : (fun t ↦ ∑ b ∈ c.support, c b * tfShift (b : Phase d) g t) =
      tfShift z (fun t ↦ ∑ a ∈ c'.support, c' a * tfShift (a : Phase d) g t) := by
    have hlin : tfShift z (fun t ↦ ∑ a ∈ c'.support, c' a * tfShift (a : Phase d) g t) =
        fun t ↦ ∑ a ∈ c'.support, c' a * tfShift z (tfShift (a : Phase d) g) t := by
      funext t
      simp only [tfShift, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ mul_left_comm _ _ _
    rw [hlin, hsupp]
    funext t
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 := congrFun (hsh (e.symm b)) t
    rw [e.apply_symm_apply] at h1
    simp only [Equiv.coe_toEmbedding, c', Finsupp.onFinset_apply, e.apply_symm_apply]
    rw [h1, Pi.smul_apply, smul_eq_mul]
    ring
  have hm : MemLp (fun t ↦ ∑ a ∈ c'.support, c' a * tfShift (a : Phase d) g t) 2 :=
    memLp_finsetSum _ fun a _ ↦ (memLp_tfShift hg _).const_mul _
  rw [hfun, eLpNorm_tfShift 2 hm.aestronglyMeasurable, ← hnorm]
  exact hR c'

/-- The Riesz property does not change if the set is translated. -/
theorem isGaborRieszSequence_translate_iff {g : Rd d → ℂ} (hg : MemLp g 2) (Λ : Set (Phase d))
    (z : Phase d) :
    IsGaborRieszSequence g ((fun a ↦ a + z) '' Λ) ↔ IsGaborRieszSequence g Λ := by
  refine ⟨fun h ↦ ?_, isGaborRieszSequence_translate hg z⟩
  simpa only [image_add_neg] using isGaborRieszSequence_translate hg (-z) h

private lemma sq_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma lpNorm_two {ι : Type*} (c : ι → ℂ) :
    lpNorm 2 c = (∑' i, ‖c i‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  simp [lpNorm]

private lemma lpNorm_two_sq {ι : Type*} (c : ι → ℂ) : lpNorm 2 c ^ 2 = ∑' i, ‖c i‖ₑ ^ 2 := by
  rw [lpNorm_two, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private lemma eLpNorm_schwartz_two_ne (hφ : φ ≠ 0) : eLpNorm φ 2 ≠ 0 ∧ eLpNorm φ 2 ≠ ∞ := by
  refine ⟨fun h ↦ hφ ?_, (φ.memLp 2 two_ne_zero volume).eLpNorm_ne_top⟩
  have h0 := (eLpNorm_eq_zero_iff two_ne_zero).1 h
  exact DFunLike.coe_injective ((Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).1 h0)

/-- For `g ∈ M¹` and a relatively separated set, `G(g, Λ)` is a frame for `L²` if and only if it is
a `2`-frame for `M²`. -/
theorem isGaborFrame_iff_two (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    IsGaborFrame g Λ ↔ IsGaborPFrame φ 2 g Λ := by
  obtain ⟨hP0, hPtop⟩ := eLpNorm_schwartz_two_ne hφ
  set P := eLpNorm φ 2
  have hcoef {f : 𝓢'(Rd d, ℂ)} {h : Rd d → ℂ} (hh : MemLp h 2) (hf : IsRepresentedBy f h) :
      (fun a : Λ ↦ modPairing φ f (tfShift (a : Phase d) g)) = fun a : Λ ↦ stft g h a :=
    funext fun a ↦ hf.modPairing_eq hφ hh (memLp_tfShift hg.1 _)
  constructor
  · rintro ⟨A, B, hA, hframe⟩
    refine ⟨ENNReal.ofReal A ^ (1 / 2 : ℝ) / P, ?_, fun f hf ↦ ?_⟩
    · exact ENNReal.div_pos (by simp [hA]) hPtop
    obtain ⟨h, hh, hrep⟩ := (memMod_two_iff hφ f).1 hf
    rw [hrep.modNorm_two hh, hcoef hh hrep, lpNorm_two, ← mul_assoc,
      ENNReal.div_mul_cancel hP0 hPtop]
    have h1 := ENNReal.rpow_le_rpow (hframe h hh).1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), sq_rpow_half] at h1
  · rintro ⟨A, hA, hlow⟩
    obtain ⟨C, hC⟩ := exists_lpNorm_analysisOp_le (d := d) hφ
    set K : ℝ≥0∞ := C * rel Λ * eLpNorm (stft φ g) 1
    have hK : K ≠ ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) ?_
      · exact (ENat.toENNReal_lt_top.2 hΛ).ne
      · exact (memLp_one_iff_integrable.2
          ((isFeichtinger_iff hφ hg.1).1 hg)).eLpNorm_ne_top
    set a : ℝ≥0∞ := (min A 1 * P) ^ 2
    have ha : a ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)) hPtop)
    have ha0 : a ≠ 0 := pow_ne_zero 2 (mul_ne_zero (lt_min hA one_pos).ne' hP0)
    have hb : (K * P) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.mul_ne_top hK hPtop)
    refine ⟨a.toReal, ((K * P) ^ 2).toReal, ENNReal.toReal_pos ha0 ha, fun h hh ↦ ?_⟩
    obtain ⟨f, hrep⟩ := exists_isRepresentedBy hh
    have hmem : MemMod φ 2 f := (memMod_two_iff hφ f).2 ⟨h, hh, hrep⟩
    rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb,
      ← lpNorm_two_sq (fun a : Λ ↦ stft g h a), ← hcoef hh hrep]
    simp only [a, ← mul_pow]
    constructor
    · refine pow_le_pow_left₀ zero_le ?_ 2
      rw [mul_assoc, ← hrep.modNorm_two (φ := φ) hh]
      exact (mul_le_mul' (min_le_left _ _) le_rfl).trans (hlow f hmem)
    · refine pow_le_pow_left₀ zero_le ?_ 2
      rw [mul_assoc, ← hrep.modNorm_two (φ := φ) hh]
      exact hC g 2 Λ f hg one_le_two hΛ

/-- For `g ∈ M¹` and a relatively separated set, `G(g, Λ)` is a Riesz sequence in `L²` if and only
if it is a `2`-Riesz sequence in `M²`. -/
theorem isGaborRieszSequence_iff_two (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    IsGaborRieszSequence g Λ ↔ IsGaborPRiesz φ 2 g Λ := by
  obtain ⟨hP0, hPtop⟩ := eLpNorm_schwartz_two_ne hφ
  set P := eLpNorm φ 2
  obtain ⟨Φ, -, hΦ⟩ := exists_isLocalizedFamily_gabor φ hg
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 hΛ
  have hF := hΦ ((↑) : Λ → Phase d) N (Loc.isRelSep_coe hN)
  constructor
  · rintro ⟨A, B, hA, hR⟩
    refine ⟨ENNReal.ofReal A ^ (1 / 2 : ℝ) * P,
      ENNReal.mul_pos (by simp [hA]) hP0, fun c hc ↦ ?_⟩
    obtain ⟨h, hh, hrep, hlim⟩ := hF.exists_synthesis_eq_lp hφ hc
    set S : Finset Λ → Rd d → ℂ := fun s t ↦ ∑ j ∈ s, c j * tfShift (j : Phase d) g t
    have hle (s : Finset Λ) :
        ENNReal.ofReal A * ∑ j ∈ s, ‖c j‖ₑ ^ 2 ≤ (eLpNorm h 2 + eLpNorm (h - S s) 2) ^ 2 := by
      classical
      set c' : Λ →₀ ℂ := Finsupp.onFinset s (fun j ↦ if j ∈ s then c j else 0)
        fun j hj ↦ by
          by_contra h'
          exact hj (ite_eq_right h')
      have hsub : c'.support ⊆ s := Finsupp.support_onFinset_subset
      have hc' {j : Λ} (hj : j ∈ s) : c' j = c j := ite_eq_left hj
      have h0 {j : Λ} (hj : j ∈ s) (hj' : j ∉ c'.support) : c j = 0 := by
        rw [← hc' hj]
        exact Finsupp.notMem_support_iff.1 hj'
      have h1 : ∑ j ∈ c'.support, ‖c' j‖ₑ ^ 2 = ∑ j ∈ s, ‖c j‖ₑ ^ 2 := by
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hc' (hsub hj)]]
        exact Finset.sum_subset hsub fun j hj hj' ↦ by simp [h0 hj hj']
      have h2 : (fun t ↦ ∑ j ∈ c'.support, c' j * tfShift (j : Phase d) g t) = S s := by
        funext t
        rw [Finset.sum_congr rfl fun j hj ↦ by rw [hc' (hsub hj)]]
        exact Finset.sum_subset hsub fun j hj hj' ↦ by simp [h0 hj hj']
      have h3 := (hR c').1
      rw [h1, h2] at h3
      refine h3.trans (pow_le_pow_left₀ zero_le ?_ 2)
      have h4 : S s = h - (h - S s) := (sub_sub_cancel _ _).symm
      conv_lhs => rw [h4]
      exact eLpNorm_sub_le one_le_two
    have h1 : Tendsto (fun s : Finset Λ ↦ (eLpNorm h 2 + eLpNorm (h - S s) 2) ^ 2) atTop
        (𝓝 (eLpNorm h 2 ^ 2)) := by
      have := ENNReal.Tendsto.pow (n := 2) (hlim.const_add (eLpNorm h 2))
      rwa [add_zero] at this
    have h2 : Tendsto (fun s : Finset Λ ↦ ENNReal.ofReal A * ∑ j ∈ s, ‖c j‖ₑ ^ 2) atTop
        (𝓝 (ENNReal.ofReal A * ∑' j, ‖c j‖ₑ ^ 2)) :=
      ENNReal.Tendsto.const_mul CompleteLattice.summable.hasSum (Or.inr ENNReal.ofReal_ne_top)
    have h3 := ENNReal.rpow_le_rpow (le_of_tendsto_of_tendsto' h2 h1 hle)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← lpNorm_two,
      sq_rpow_half] at h3
    rw [hrep.modNorm_two hh, mul_comm _ P, mul_assoc]
    exact mul_le_mul' le_rfl h3
  · rintro ⟨A, hA, hlow⟩
    obtain ⟨C, hC⟩ := exists_modNorm_synthesisOp_le (d := d) hφ
    set K : ℝ≥0∞ := C * rel Λ * eLpNorm (stft φ g) 1
    have hK : K ≠ ∞ := by
      refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ?_) ?_
      · exact (ENat.toENNReal_lt_top.2 hΛ).ne
      · exact (memLp_one_iff_integrable.2
          ((isFeichtinger_iff hφ hg.1).1 hg)).eLpNorm_ne_top
    have hm1 : min A 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set a : ℝ≥0∞ := (min A 1 / P) ^ 2
    have ha : a ≠ ∞ := ENNReal.pow_ne_top (ENNReal.div_ne_top hm1 hP0)
    have ha0 : a ≠ 0 := pow_ne_zero 2 (ENNReal.div_pos (lt_min hA one_pos).ne' hPtop).ne'
    have hb : (K / P) ^ 2 ≠ ∞ := ENNReal.pow_ne_top (ENNReal.div_ne_top hK hP0)
    refine ⟨a.toReal, ((K / P) ^ 2).toReal, ENNReal.toReal_pos ha0 ha, fun c ↦ ?_⟩
    set k : Rd d → ℂ := fun t ↦ ∑ j ∈ c.support, c j * tfShift (j : Phase d) g t
    have hk : MemLp k 2 := memLp_finsetSum _ fun a _ ↦ (memLp_tfShift hg.1 _).const_mul _
    have hrep : IsRepresentedBy (synthesisOp g Λ c) k :=
      isRepresentedBy_synthesis_of_support (fun a : Λ ↦ memLp_tfShift hg.1 _) c.support
        fun j hj ↦ Finsupp.notMem_support_iff.1 hj
    have hsq : lpNorm 2 (c : Λ → ℂ) ^ 2 = ∑ j ∈ c.support, ‖c j‖ₑ ^ 2 := by
      rw [lpNorm_two_sq]
      exact tsum_eq_sum fun j hj ↦ by simp [Finsupp.notMem_support_iff.1 hj]
    have hfin : lpNorm 2 (c : Λ → ℂ) < ∞ := by
      refine lt_top_iff_ne_top.2 fun htop ↦ ?_
      rw [htop, ENNReal.top_pow two_ne_zero] at hsq
      exact (ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top) hsq.symm
    rw [ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, ← hsq]
    simp only [a, ← mul_pow]
    constructor
    · refine pow_le_pow_left₀ zero_le ?_ 2
      rw [ENNReal.div_eq_inv_mul, mul_assoc, ENNReal.inv_mul_le_iff hP0 hPtop,
        ← hrep.modNorm_two (φ := φ) hk]
      exact (mul_le_mul' (min_le_left _ _) le_rfl).trans (hlow c hfin)
    · refine pow_le_pow_left₀ zero_le ?_ 2
      rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.mul_le_iff_le_inv hP0 hPtop,
        ← hrep.modNorm_two (φ := φ) hk]
      exact hC g 2 Λ c hg one_le_two hΛ hfin

end GaborDeformation
