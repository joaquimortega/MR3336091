/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Series

/-!
# Hölder's inequality and its sharpness for sequences

The two halves of the duality between `ℓ^p` and `ℓ^q` in the form used for interpolating sets, and
the space `ℓ^p` as the space `L^p` of the counting measure.

Copied from MR4019089, `StrictDensity/Abstract/Frame/Duality.lean` (see `VENDORED.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace GaborDeformation.Loc

variable {ι : Type*}

/-- Hölder's inequality for sequences. -/
theorem enorm_tsum_mul_le_lpE [Countable ι] {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hp : 1 ≤ p) (hq : 1 ≤ q) (b d : ι → ℂ) :
    ‖∑' i, b i * d i‖ₑ ≤ (lpE p fun i ↦ ‖b i‖ₑ) * lpE q fun i ↦ ‖d i‖ₑ := by
  let : MeasurableSpace ι := ⊤
  have hb : AEStronglyMeasurable b Measure.count :=
    (measurable_of_countable b).aestronglyMeasurable
  have hd : AEStronglyMeasurable d Measure.count :=
    (measurable_of_countable d).aestronglyMeasurable
  have h := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := 1) hb hd
  rw [lpE_eq_eLpNorm_count hp, lpE_eq_eLpNorm_count hq, eLpNorm_eNorm b hb, eLpNorm_eNorm d hd]
  refine eNorm_tsum_le_tsum_eNorm.trans (le_trans (le_of_eq ?_) h)
  rw [eLpNorm_one_eq_lintegral_eNorm (hb.smul hd), lintegral_count]
  rfl

/-- Every sequence has a sequence of phases: `conj c_i u_i = |c_i|`. -/
private theorem exists_phase (c : ι → ℂ) :
    ∃ u : ι → ℂ, (∀ i, ‖u i‖ₑ ≤ 1) ∧ ∀ i, conj (c i) * u i = (‖c i‖ : ℂ) := by
  choose u hu h using fun i ↦ Complex.exists_norm_eq_mul_self (conj (c i))
  refine ⟨u, fun i ↦ by rw [← ofReal_norm, hu, ENNReal.ofReal_one], fun i ↦ ?_⟩
  rw [mul_comm, ← h, Complex.norm_conj]

/-- The case `p = 1`, `q = ∞` of `exists_lpNorm_le_enorm_sum`: a point mass at a maximum. -/
private theorem exists_lpNorm_top_le_enorm_sum (c : ι → ℂ) (s : Finset ι) (hc : ∀ i ∉ s, c i = 0) :
    ∃ a : ι → ℂ, (∀ i ∉ s, a i = 0) ∧ (lpE 1 fun i ↦ ‖a i‖ₑ) ≤ 1 ∧
      lpNorm ∞ c ≤ ‖∑ i ∈ s, conj (c i) * a i‖ₑ := by
  classical
  obtain ⟨u, hu, hcu⟩ := exists_phase c
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨0, fun _ _ ↦ rfl, ?_, ?_⟩
    · simp [lpE]
    · have h0 : c = 0 := funext fun i ↦ hc i (by simp [hs])
      simp [h0, lpNorm]
  obtain ⟨i₀, hi₀, hmax⟩ := s.exists_max_image (fun i ↦ ‖c i‖) hs
  refine ⟨Pi.single i₀ (u i₀), fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ hi (by rwa [h])) _, ?_, ?_⟩
  · rw [lpE, ite_eq_right ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div_one]
    rw [tsum_eq_single i₀ fun i hi ↦ by rw [Pi.single_eq_of_ne hi, eNorm_zero],
      Pi.single_eq_same]
    exact hu i₀
  · rw [Finset.sum_eq_single_of_mem i₀ hi₀ fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero],
      Pi.single_eq_same, hcu, lpNorm, ite_eq_left rfl]
    refine iSup_le fun i ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real, norm_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hi : i ∈ s
    · exact hmax i hi
    · simp [hc i hi]

/-- Hölder's inequality is sharp: a finitely supported sequence is normed by a sequence of the
unit ball of the dual exponent with the same support. -/
theorem exists_lpNorm_le_enorm_sum {p q : ℝ≥0∞} [hpq : ENNReal.HolderConjugate p q]
    (c : ι → ℂ) (s : Finset ι) (hc : ∀ i ∉ s, c i = 0) :
    ∃ a : ι → ℂ, (∀ i ∉ s, a i = 0) ∧ (lpE p fun i ↦ ‖a i‖ₑ) ≤ 1 ∧
      lpNorm q c ≤ ‖∑ i ∈ s, conj (c i) * a i‖ₑ := by
  classical
  obtain ⟨u, hu, hcu⟩ := exists_phase c
  have hsum : ∀ g : ι → ℝ≥0, (∀ i ∈ s, conj (c i) * ((g i : ℂ) * u i) = (‖c i‖₊ * g i : ℝ≥0)) →
      ‖∑ i ∈ s, conj (c i) * ((g i : ℂ) * u i)‖ₑ = ((∑ i ∈ s, ‖c i‖₊ * g i : ℝ≥0) : ℝ≥0∞) := by
    intro g hg
    rw [Finset.sum_congr rfl hg, ← ofReal_norm]
    have h : (∑ i ∈ s, ((‖c i‖₊ * g i : ℝ≥0) : ℂ)) = ((∑ i ∈ s, ‖c i‖₊ * g i : ℝ≥0) : ℝ) := by
      push_cast
      rfl
    rw [h, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  have hg : ∀ (g : ι → ℝ≥0) (i : ι), conj (c i) * ((g i : ℂ) * u i) = (‖c i‖₊ * g i : ℝ≥0) := by
    intro g i
    rw [mul_left_comm, hcu, mul_comm]
    push_cast
    rfl
  have hpq' := ENNReal.holderConjugate_iff.1 hpq
  by_cases hq : q = ∞
  · have hp : p = 1 := by
      rw [hq, ENNReal.inv_top, add_zero] at hpq'
      exact ENNReal.inv_eq_one.1 hpq'
    rw [hp, hq]
    exact exists_lpNorm_top_le_enorm_sum c s hc
  by_cases hq1 : q = 1
  · have hp : p = ∞ := by
      rw [hq1, inv_one] at hpq'
      have h0 : p⁻¹ = 0 := by
        have := ENNReal.sub_eq_of_eq_add ENNReal.one_ne_top hpq'.symm
        rwa [tsub_self, eq_comm] at this
      exact ENNReal.inv_eq_zero.1 h0
    refine ⟨fun i ↦ if i ∈ s then ((1 : ℝ≥0) : ℂ) * u i else 0, fun i hi ↦ ite_eq_right hi, ?_, ?_⟩
    · rw [lpE, ite_eq_left hp]
      refine iSup_le fun i ↦ ?_
      dsimp only
      split_ifs
      · simpa using hu i
      · simp
    · have e : (∑ i ∈ s, conj (c i) * if i ∈ s then ((1 : ℝ≥0) : ℂ) * u i else 0) =
          ∑ i ∈ s, conj (c i) * (((1 : ℝ≥0) : ℂ) * u i) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
      rw [e, hsum (fun _ ↦ 1) fun i _ ↦ hg (fun _ ↦ 1) i, lpNorm, ite_eq_right hq, hq1]
      simp only [ENNReal.toReal_one, ENNReal.rpow_one, one_div_one, mul_one]
      rw [tsum_eq_sum (s := s) fun i hi ↦ by rw [hc i hi, eNorm_zero], ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_le_sum fun i _ ↦ le_rfl
  have hp : p ≠ ∞ := fun hp ↦ by
    rw [hp, ENNReal.inv_top, zero_add] at hpq'
    exact hq1 (ENNReal.inv_eq_one.1 hpq')
  have hr : q.toReal.HolderConjugate p.toReal :=
    ENNReal.HolderConjugate.toReal_of_ne_top (p := q) (q := p) hq hp
  obtain ⟨g, hg1, hgv⟩ := (NNReal.isGreatest_Lp s (fun i ↦ ‖c i‖₊) hr).1
  refine ⟨fun i ↦ if i ∈ s then (g i : ℂ) * u i else 0, fun i hi ↦ ite_eq_right hi, ?_, ?_⟩
  · have hp0 : 0 < p.toReal := hr.symm.pos
    rw [lpE, ite_eq_right hp]
    refine ENNReal.rpow_le_one ?_ (by positivity)
    rw [tsum_eq_sum (s := s) fun i hi ↦ by
      dsimp only
      rw [ite_eq_right hi, eNorm_zero, ENNReal.zero_rpow_of_pos hp0]]
    have h1 : ∀ i ∈ s, ‖(if i ∈ s then (g i : ℂ) * u i else 0)‖ₑ ^ p.toReal ≤
        ((g i ^ p.toReal : ℝ≥0) : ℝ≥0∞) := fun i hi ↦ by
      rw [ite_eq_left hi, ENNReal.coe_rpow_of_nonneg _ hp0.le]
      refine ENNReal.rpow_le_rpow ?_ hp0.le
      rw [eNorm_mul]
      refine (mul_le_mul' le_rfl (hu i)).trans (le_of_eq ?_)
      rw [mul_one, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← ENNReal.ofNNReal_finsetSum, ← ENNReal.coe_one, ENNReal.coe_le_coe]
    exact hg1
  · have hq0 : 0 < q.toReal := hr.pos
    have e : (∑ i ∈ s, conj (c i) * if i ∈ s then (g i : ℂ) * u i else 0) =
        ∑ i ∈ s, conj (c i) * ((g i : ℂ) * u i) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [ite_eq_left hi]
    rw [e, hsum g fun i _ ↦ hg g i, lpNorm, ite_eq_right hq]
    have h1 : ∑' i, ‖c i‖ₑ ^ q.toReal = ((∑ i ∈ s, ‖c i‖₊ ^ q.toReal : ℝ≥0) : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := s) fun i hi ↦ by rw [hc i hi, eNorm_zero,
        ENNReal.zero_rpow_of_pos hq0], ENNReal.ofNNReal_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ENNReal.coe_rpow_of_nonneg _ hq0.le]
        rfl
    rw [h1, ← ENNReal.coe_rpow_of_nonneg _ (by positivity), ENNReal.coe_le_coe]
    exact le_of_eq hgv.symm

/-- The norm of `L^p` of the counting measure is the norm `lpE`. -/
theorem enorm_Lp_count [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (b : Lp ℂ p (Measure.count : Measure ι)) :
    ‖b‖ₑ = lpE p fun i ↦ ‖b i‖ₑ := by
  rw [Lp.eNorm_def, lpE_eq_eLpNorm_count Fact.out, eLpNorm_eNorm _ (Lp.aestronglyMeasurable b)]

/-- A sequence with finite `lpE` norm belongs to `L^p` of the counting measure. -/
theorem memLp_count [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {c : ι → ℂ} (hc : (lpE p fun i ↦ ‖c i‖ₑ) < ∞) :
    MemLp c p Measure.count := by
  have h : AEStronglyMeasurable c Measure.count :=
    (measurable_of_countable c).aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le hp).ne', ← eLpNorm_eNorm c h,
    ← lpE_eq_eLpNorm_count hp]
  exact hc

end GaborDeformation.Loc
