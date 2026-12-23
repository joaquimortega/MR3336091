/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Measures

import TauCeti.Analysis.Sobolev.Morrey.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic

/-!
# Lipschitz deformations of sets (Section 6)

Examples 6.2 and 6.3, Lemma 6.4 with Remarks 6.5 and 6.6, Lemmas 6.7 and 6.8.

Examples 6.3 and Lemma 6.4 with its remarks all follow from one criterion
(`isLipschitzDeformation_of_enorm_sub_le`): `T_n(0) = 0` and `T_n - id` has increments that tend
to `0` uniformly on pairs of points at distance at most `1`. Lemma 6.4 obtains this from Morrey's
inequality: the inequality of Tau Ceti for `C¹` maps is applied to the mollifications of the map.
Lemmas 6.7 and 6.8 are deduced from the statements on weak convergence in `Localization`.

## Implementation notes

* Lemmas 6.7 (c), 6.8 (a) and 6.8 (b) do not need that `Λ` is relatively separated.
* `lemma6_4` and `remark6_6` assume that each `T_n` is continuous and has a weak derivative.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace Convolution

@[expose] public noncomputable section

namespace GaborDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Elementary facts and examples -/

omit [FiniteDimensional ℝ E] in
/-- Lipschitz convergence implies weak convergence. -/
theorem IsLipschitzDeformation.weakConv {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) : WeakConv (fun n ↦ τ n '' Λ) Λ := by
  rw [weakConv_iff]
  have h' := isLipschitzDeformation_iff.1 h
  intro R ε hR hε
  rcases Λ.eq_empty_or_nonempty with rfl | ⟨b, hb⟩
  · exact Eventually.of_forall fun n ↦ by simp
  obtain ⟨R', hR', hp⟩ := h'.proper (R + ‖b‖ + 1) (by positivity)
  have hb' := Metric.tendsto_nhds.1 (h'.tendsto b hb) (min (ε / 4) 1)
    (lt_min (by positivity) one_pos)
  filter_upwards [h'.local_isometry (R + ‖b‖) (ε / 4) (by positivity) (by positivity),
    h'.local_isometry R' (ε / 4) hR' (by positivity), hp, hb'] with n h1 h2 h3 h4
  have h5 : ‖τ n b - b‖ < ε / 4 := by
    rw [← dist_eq_norm]; exact h4.trans_le (min_le_left _ _)
  have h6 : ‖τ n b - b‖ < 1 := by
    rw [← dist_eq_norm]; exact h4.trans_le (min_le_right _ _)
  have key : ∀ a : E, ‖(τ n a - τ n b) - (a - b)‖ ≤ ε / 4 → dist a (τ n a) < ε := by
    intro a ha
    have : τ n a - a = ((τ n a - τ n b) - (a - b)) + (τ n b - b) := by abel
    rw [dist_comm, dist_eq_norm, this]
    exact (norm_add_le _ _).trans_lt (by linarith)
  constructor
  · rintro a ⟨ha, haR⟩
    rw [mem_ball_zero_iff] at haR
    have hab : ‖a - b‖ ≤ R + ‖b‖ := (norm_sub_le _ _).trans (by linarith)
    exact mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ha, key a (h1 a ha b hb hab)⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, haR⟩
    rw [mem_ball_zero_iff] at haR
    have hτb : ‖τ n b‖ ≤ ‖b‖ + 1 := by
      have := norm_le_norm_add_norm_sub' (τ n b) b
      linarith
    have hab : ‖τ n a - τ n b‖ ≤ R + ‖b‖ + 1 := (norm_sub_le _ _).trans (by linarith)
    refine mem_thickening_iff.2 ⟨a, ha, ?_⟩
    rw [dist_comm]
    exact key a (h2 a ha b hb (h3 a ha b hb hab))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A subsequence of a Lipschitz deformation is a Lipschitz deformation. -/
theorem IsLipschitzDeformation.subseq {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) {k : ℕ → ℕ} (hk : StrictMono k) :
    IsLipschitzDeformation (fun n ↦ τ (k n)) Λ := by
  refine ⟨fun a ha ↦ (h.tendsto a ha).comp hk.tendsto_atTop,
    fun R hR ↦ (h.locally_isometric R hR).comp hk.tendsto_atTop, fun R hR ↦ ?_⟩
  obtain ⟨R', hR', n₀, hn⟩ := h.uniformly_proper R hR
  exact ⟨R', hR', n₀, fun n hn' ↦ hn (k n) (hn'.trans (hk.id_le n))⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Example 6.2** (jitter error). -/
theorem example6_2 {τ : ℕ → E → E} {Λ : Set E}
    (h : Tendsto (fun n ↦ ⨆ a ∈ Λ, ‖τ n a - a‖ₑ) atTop (𝓝 0)) : IsLipschitzDeformation τ Λ := by
  have hle : ∀ n, ∀ a ∈ Λ, ‖τ n a - a‖ₑ ≤ ⨆ a ∈ Λ, ‖τ n a - a‖ₑ := fun n a ha ↦
    le_iSup₂ (f := fun a (_ : a ∈ Λ) ↦ ‖τ n a - a‖ₑ) a ha
  refine ⟨fun a ha ↦ ?_, fun R _ ↦ ?_, fun R hR ↦ ?_⟩
  · rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [eDist_eq_eNorm_sub]
    exact hle n a ha
  · have h2 := h.add h
    rw [add_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le)
      fun n ↦ iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ iSup_le fun _ ↦ ?_
    have : (τ n a - τ n b) - (a - b) = (τ n a - a) - (τ n b - b) := by abel
    rw [this]
    exact eNorm_sub_le.trans (add_le_add (hle n a ha) (hle n b hb))
  · have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.2 one_half_pos
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 (h.eventually_lt_const hhalf)
    refine ⟨R + 1, by positivity, n₀, fun n hn' a ha b hb hab ↦ ?_⟩
    have key : ∀ c ∈ Λ, ‖τ n c - c‖ ≤ 1 / 2 := fun c hc ↦ by
      have := (hle n c hc).trans (hn n hn').le
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff one_half_pos.le] at this
    have : a - b = (τ n a - τ n b) - (τ n a - a) + (τ n b - b) := by abel
    rw [this]
    refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
    linarith [key a ha, key b hb]

omit [FiniteDimensional ℝ E] in
/-- A bound for the increments of a map on points at distance at most `1` gives a bound that grows
linearly with the distance. -/
private theorem enorm_sub_le_of_forall_norm_le_one {F : Type*} [SeminormedAddCommGroup F]
    {S : E → F} {ε : ℝ≥0∞} (h : ∀ x y, ‖x - y‖ ≤ 1 → ‖S x - S y‖ₑ ≤ ε) (x y : E) :
    ‖S x - S y‖ₑ ≤ (‖x - y‖ₑ + 1) * ε := by
  set m := ⌈‖x - y‖⌉₊ with hm
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · have : x = y := by
      rw [hm, Nat.ceil_eq_zero] at h0
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
    simp [this]
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h0
  set z : ℕ → E := fun i ↦ y + ((i : ℝ) / m) • (x - y) with hz
  have hstep : ∀ i, ‖S (z (i + 1)) - S (z i)‖ₑ ≤ ε := by
    intro i
    refine h _ _ ?_
    have : z (i + 1) - z i = (m : ℝ)⁻¹ • (x - y) := by
      simp only [hz, add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [this, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hm0, mul_one]
    exact Nat.le_ceil _
  have hsum : S x - S y = ∑ i ∈ Finset.range m, (S (z (i + 1)) - S (z i)) := by
    rw [Finset.sum_range_sub fun i ↦ S (z i)]
    simp [hz, div_self hm0.ne']
  have hmle : (m : ℝ≥0∞) ≤ ‖x - y‖ₑ + 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (norm_nonneg _) zero_le_one,
      ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (norm_nonneg _)).le
  rw [hsum]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hstep i).trans ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact mul_le_mul' hmle le_rfl

omit [FiniteDimensional ℝ E] in
/-- A sequence of maps with `T_n(0) = 0` that satisfies (23) for `|x - y| ≤ 1` is a Lipschitz
deformation of every set. -/
theorem isLipschitzDeformation_of_enorm_sub_le {T : ℕ → E → E} (h0 : ∀ n, T n 0 = 0)
    {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ n x y, ‖x - y‖ ≤ 1 → ‖(T n x - T n y) - (x - y)‖ₑ ≤ ε n) (Λ : Set E) :
    IsLipschitzDeformation T Λ := by
  have hS : ∀ n x y, ‖(T n x - T n y) - (x - y)‖ₑ ≤ (‖x - y‖ₑ + 1) * ε n := by
    intro n x y
    have := enorm_sub_le_of_forall_norm_le_one (S := fun x ↦ T n x - x) (ε := ε n)
      (fun x y hxy ↦ by rw [sub_sub_sub_comm]; exact h n x y hxy) x y
    rwa [sub_sub_sub_comm] at this
  have hlim : ∀ c : ℝ≥0∞, c ≠ ∞ → Tendsto (fun n ↦ (c + 1) * ε n) atTop (𝓝 0) := by
    intro c hc
    have := ENNReal.Tendsto.const_mul (a := c + 1) hε (Or.inr (by finiteness))
    rwa [mul_zero] at this
  refine ⟨fun a _ ↦ ?_, fun R _ ↦ ?_, fun R hR ↦ ?_⟩
  · rw [tendsto_iff_edist_tendsto_0]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim ‖a‖ₑ eNorm_ne_top) (fun _ ↦ zero_le) fun n ↦ ?_
    simpa [eDist_eq_eNorm_sub, h0] using hS n a 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlim (ENNReal.ofReal R) ENNReal.ofReal_ne_top) (fun _ ↦ zero_le)
      fun n ↦ iSup₂_le fun a _ ↦ iSup₂_le fun b _ ↦ iSup_le fun hab ↦ (hS n a b).trans ?_
    rw [← ofReal_norm]
    gcongr
  · have hhalf : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.2 one_half_pos
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 (hε.eventually_lt_const hhalf)
    refine ⟨2 * R + 1, by positivity, n₀, fun n hn' a _ b _ hab ↦ ?_⟩
    have h1 : ‖(T n a - T n b) - (a - b)‖ ≤ (‖a - b‖ + 1) * (1 / 2) := by
      have := (hS n a b).trans (mul_le_mul' le_rfl (hn n hn').le)
      rwa [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (norm_nonneg _) zero_le_one,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    have h2 := norm_le_norm_add_norm_sub (T n a - T n b) (a - b)
    linarith

omit [FiniteDimensional ℝ E] in
/-- **Example 6.3** (linear deformations): if `A_n → A` are invertible, then the maps `A_n A⁻¹`
define a Lipschitz deformation of every set. -/
theorem example6_3 {A : ℕ → E ≃L[ℝ] E} {A₀ : E ≃L[ℝ] E}
    (h : Tendsto (fun n ↦ (A n : E →L[ℝ] E)) atTop (𝓝 (A₀ : E →L[ℝ] E))) (Λ : Set E) :
    IsLipschitzDeformation (fun n x ↦ A n (A₀.symm x)) Λ := by
  set I := ContinuousLinearMap.id ℝ E
  set B : ℕ → E →L[ℝ] E := fun n ↦ (A n : E →L[ℝ] E).comp (A₀.symm : E →L[ℝ] E) with hB
  have hBI : Tendsto B atTop (𝓝 I) := by
    have hc : Continuous fun T : E →L[ℝ] E ↦ T.comp (A₀.symm : E →L[ℝ] E) :=
      continuous_id.clm_comp continuous_const
    have := (hc.tendsto _).comp h
    rwa [ContinuousLinearEquiv.coe_comp_coe_symm] at this
  have hε : Tendsto (fun n ↦ ‖B n - I‖ₑ) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (tendsto_iff_norm_sub_tendsto_zero.1 hBI)
    simpa only [ofReal_norm, ENNReal.ofReal_zero] using this
  refine isLipschitzDeformation_of_enorm_sub_le (fun n ↦ by simp) hε (fun n x y hxy ↦ ?_) Λ
  have : (A n (A₀.symm x) - A n (A₀.symm y)) - (x - y) = (B n - I) (x - y) := by
    simp only [hB, I, map_sub, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    abel
  rw [this]
  refine ((B n - I).le_opENorm _).trans (mul_le_of_le_one_right' ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hxy

/-! ## Differentiable deformations -/

/-- The mollification of a map with a weak derivative `D` has as derivative the mollification
of `D`. -/
private theorem fderiv_normed_convolution_of_hasWeakDeriv {n : ℕ} {T : Rd n → Rd n}
    {D : Rd n → Rd n →L[ℝ] Rd n} (h : HasWeakDeriv T D) (φ : ContDiffBump (0 : Rd n)) :
    fderiv ℝ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T) =
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] D := by
  funext x
  set f := φ.normed (volume : Measure (Rd n))
  have hfc : HasCompactSupport f := φ.hasCompactSupport_normed
  have hf1 : ContDiff ℝ 1 f := φ.contDiff_normed
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := Rd n)
  rw [(hfc.hasFDerivAt_convolution_left L hf1 h.locallyIntegrable x).fderiv]
  ext1 v
  have hex1 := (hfc.fderiv ℝ).convolutionExists_left (L.precompL (Rd n))
    (hf1.continuous_fderiv one_ne_zero) h.locallyIntegrable x
  have hex2 := hfc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hf1.continuous
    h.locallyIntegrable_deriv x
  rw [convolution_def, convolution_def, ContinuousLinearMap.integral_apply hex1.integrable,
    ContinuousLinearMap.integral_apply hex2.integrable]
  change ∫ t, fderiv ℝ f t v • T (x - t) = ∫ t, f t • D (x - t) v
  set ψ : Rd n → ℝ := fun s ↦ f (x - s)
  have hψd : ∀ s, fderiv ℝ ψ s v = -fderiv ℝ f (x - s) v := by
    intro s
    have h1 : HasFDerivAt f (fderiv ℝ f (x - s)) (x - s) :=
      (hf1.differentiable one_ne_zero _).hasFDerivAt
    have h2 : HasFDerivAt ψ ((fderiv ℝ f (x - s)).comp (-ContinuousLinearMap.id ℝ (Rd n))) s :=
      h1.comp s ((hasFDerivAt_id s).const_sub x)
    rw [h2.fderiv]
    simp
  have key := h.integral_eq ψ (φ.contDiff_normed.comp (contDiff_const.sub contDiff_id))
    (hfc.comp_homeomorph (Homeomorph.subLeft x)) v
  simp only [hψd, neg_smul, integral_neg, neg_inj] at key
  rw [← integral_sub_left_eq_self (fun t ↦ fderiv ℝ f t v • T (x - t)) volume x,
    ← integral_sub_left_eq_self (fun t ↦ f t • D (x - t) v) volume x]
  simpa only [sub_sub_cancel] using key

/-- Morrey's inequality for weak derivatives with a finite exponent `q > n`, on the ball of
radius `2`. -/
private theorem exists_enorm_sub_le_of_hasWeakDeriv_of_finrank_lt {n : ℕ} {q : ℝ≥0}
    (hq : (n : ℝ≥0) < q) (hq1 : 1 ≤ q) :
    ∃ C : ℝ≥0, ∀ (T : Rd n → Rd n) (D : Rd n → Rd n →L[ℝ] Rd n), Continuous T →
      HasWeakDeriv T D → ∀ x y : Rd n, ‖x - y‖ ≤ 1 →
        ‖T x - T y‖ₑ ≤ C * eLpNorm D q (volume.restrict (ball x 2)) := by
  set ω := (volume : Measure (Rd n)).real (ball 0 1)
  set M : ℝ := 2 ^ (n + 1) / (n * ω) * (n * ω * (q - 1) / (q - n)) ^ (1 - 1 / (q : ℝ)) *
    (2 * (3 / 2)) ^ (1 - n / (q : ℝ))
  refine ⟨M.toNNReal, fun T D hT h x y hxy ↦ ?_⟩
  have : Fact (1 ≤ (q : ℝ≥0∞)) := ⟨by exact_mod_cast hq1⟩
  set φ : ℕ → ContDiffBump (0 : Rd n) := fun k ↦
    ⟨1 / (k + 1) / 4, 1 / (k + 1) / 2, by positivity, by
      have : (0 : ℝ) < 1 / (k + 1) := by positivity
      linarith⟩ with hφ
  have hφ1 : ∀ k, (φ k).rOut ≤ 1 / 2 := fun k ↦ by
    have : (1 : ℝ) / (k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    simp only [hφ]
    linarith
  have hφ0 : Tendsto (fun k ↦ (φ k).rOut) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
    rwa [zero_div] at this
  set u : ℕ → Rd n → Rd n := fun k ↦
    (φ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] T
  have hbound : ∀ k, ‖u k x - u k y‖ₑ ≤
      ENNReal.ofReal M * eLpNorm D q (volume.restrict (ball x 2)) := by
    intro k
    have hu : ContDiff ℝ 1 (u k) :=
      (φ k).hasCompactSupport_normed.contDiff_convolution_left _ (φ k).contDiff_normed
        h.locallyIntegrable
    have hx : x ∈ ball x (3 / 2) := mem_ball_self (by norm_num)
    have hy : y ∈ ball x (3 / 2) := by
      rw [mem_ball', dist_eq_norm]
      linarith
    have hmor := TauCeti.enorm_sub_le_of_mem_ball_of_finrank_lt (μ := volume) (p := q)
      (hu.contDiffOn (s := ball x (3 / 2))) hx hy (by rwa [finrank_euclideanSpace_fin])
    rw [finrank_euclideanSpace_fin] at hmor
    refine hmor.trans (mul_le_mul' le_rfl ?_)
    rw [fderiv_normed_convolution_of_hasWeakDeriv h]
    refine (TauCeti.eLpNorm_normed_convolution_restrict_le ENNReal.coe_ne_top (φ k)
      (hφ1 k) D).trans (eLpNorm_mono_measure _ (Measure.restrict_mono ?_ le_rfl))
    refine (Metric.thickening_ball _ _ _).trans (ball_subset_ball ?_)
    norm_num
  have hlim : ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (T z)) := fun z ↦
    ContDiffBump.convolution_tendsto_right_of_continuous hφ0 hT z
  exact le_of_tendsto' ((hlim x).sub (hlim y)).eNorm hbound

/-- **Morrey's inequality** for weak derivatives, on balls of radius `1`. -/
theorem exists_enorm_sub_le_of_hasWeakDeriv {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, ∀ (T : Rd n → Rd n) (D : Rd n → Rd n →L[ℝ] Rd n), Continuous T →
      HasWeakDeriv T D → ∀ x y : Rd n, ‖x - y‖ ≤ 1 →
        ‖T x - T y‖ₑ ≤ C * eLpNorm D p (volume.restrict (ball x 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun T D _ _ x y _ ↦ by simp [Subsingleton.elim x y]⟩
  obtain ⟨q, hq, hqp⟩ : ∃ q : ℝ≥0, (n : ℝ≥0) < q ∧ (q : ℝ≥0∞) ≤ p := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · exact ⟨n + 1, lt_add_one _, le_top⟩
    · refine ⟨p.toNNReal, ?_, (ENNReal.coe_toNNReal hp').le⟩
      rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hp']
      simpa using hp
  have hq1 : 1 ≤ q := (Nat.one_le_cast.2 hn).trans hq.le
  obtain ⟨C, hC⟩ := exists_enorm_sub_le_of_hasWeakDeriv_of_finrank_lt hq hq1
  set e : ℝ := 1 / (q : ℝ≥0∞).toReal - 1 / p.toReal
  set V : ℝ≥0∞ := volume (ball (0 : Rd n) 2) ^ e
  have he : 0 ≤ e := by
    rcases eq_or_ne p ∞ with rfl | hp'
    · simp [e]
    have hq0 : (0 : ℝ) < q := by exact_mod_cast zero_lt_one.trans_le hq1
    refine sub_nonneg.2 (one_div_le_one_div_of_le (by simpa using hq0) ?_)
    exact ENNReal.toReal_mono hp' hqp
  have hV : V ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg he measure_ball_lt_top.ne
  refine ⟨C * V.toNNReal + 1, fun T D hT h x y hxy ↦ ?_⟩
  have hholder : eLpNorm D q (volume.restrict (ball x 2)) ≤
      eLpNorm D p (volume.restrict (ball x 2)) * V := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict (ball x 2)) hqp
      h.locallyIntegrable_deriv.aestronglyMeasurable.restrict
    rwa [Measure.restrict_apply_univ, Measure.addHaar_ball_center] at this
  refine (hC T D hT h x y hxy).trans ((mul_le_mul' le_rfl hholder).trans ?_)
  rw [mul_comm (eLpNorm _ _ _), ← mul_assoc, ENNReal.coe_add, ENNReal.coe_mul,
    ENNReal.coe_toNNReal hV]
  exact mul_le_mul' le_self_add le_rfl

/-- If `D` is the weak derivative of `T`, then `D - I` is the weak derivative of `T - id`. -/
private theorem hasWeakDeriv_sub_id {n : ℕ} {T : Rd n → Rd n} {D : Rd n → Rd n →L[ℝ] Rd n}
    (h : HasWeakDeriv T D) :
    HasWeakDeriv (fun x ↦ T x - x) (fun x ↦ D x - ContinuousLinearMap.id ℝ (Rd n)) := by
  refine ⟨h.locallyIntegrable.sub continuous_id.locallyIntegrable,
    h.locallyIntegrable_deriv.sub (locallyIntegrable_const _), fun ψ hψ hψc v ↦ ?_⟩
  have h1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hd : Continuous fun x ↦ fderiv ℝ ψ x v :=
    (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun x ↦ fderiv ℝ ψ x v := hψc.fderiv_apply ℝ v
  have i1 : Integrable fun x ↦ fderiv ℝ ψ x v • T x :=
    h.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hd hdc
  have i2 : Integrable fun x ↦ fderiv ℝ ψ x v • x :=
    (hd.smul continuous_id).integrable_of_hasCompactSupport hdc.smul_right
  have i3 : Integrable fun x ↦ ψ x • D x v :=
    (h.locallyIntegrable_deriv.integrable_smul_left_of_hasCompactSupport hψ.continuous
      hψc).apply_continuousLinearMap v |>.congr (Eventually.of_forall fun x ↦ by simp)
  have i4 : Integrable fun x ↦ ψ x • v :=
    (hψ.continuous.integrable_of_hasCompactSupport hψc).smul_const v
  have hid : ∫ x, ψ x • v = -∫ x, fderiv ℝ ψ x v • x := by
    have := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (𝕜 := ℝ) (μ := volume)
      (f := ψ) (g := fun x : Rd n ↦ x) (v := v) i2
      (by simpa only [fderiv_fun_id, ContinuousLinearMap.id_apply] using i4)
      ((hψ.continuous.smul continuous_id).integrable_of_hasCompactSupport hψc.smul_right)
      (fun x _ ↦ h1.differentiable one_ne_zero x) (fun _ _ ↦ differentiableAt_id)
    simpa only [fderiv_fun_id, ContinuousLinearMap.id_apply] using this
  simp only [sub_apply, ContinuousLinearMap.id_apply, smul_sub]
  rw [integral_sub i1 i2, integral_sub i3 i4, h.integral_eq ψ hψ hψc v, hid]
  abel

/-- **Lemma 6.4** under the weaker hypothesis of **Remark 6.6**: the derivatives converge to the
identity in `L^p`, uniformly on the balls of radius `R`, for every `R`. -/
theorem remark6_6 {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) {T : ℕ → Rd n → Rd n}
    {D : ℕ → Rd n → Rd n →L[ℝ] Rd n} (hT : ∀ k, Continuous (T k))
    (hD : ∀ k, HasWeakDeriv (T k) (D k)) (h0 : ∀ k, T k 0 = 0)
    (h : ∀ R : ℝ, 0 < R → Tendsto (fun k ↦ ⨆ y : Rd n,
      eLpNorm (fun x ↦ D k x - ContinuousLinearMap.id ℝ (Rd n)) p (volume.restrict (ball y R)))
        atTop (𝓝 0)) (Λ : Set (Rd n)) :
    IsLipschitzDeformation T Λ := by
  obtain ⟨C, hC⟩ := exists_enorm_sub_le_of_hasWeakDeriv hp
  have hε := ENNReal.Tendsto.const_mul (a := (C : ℝ≥0∞)) (h 2 two_pos)
    (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at hε
  refine isLipschitzDeformation_of_enorm_sub_le h0 hε (fun k x y hxy ↦ ?_) Λ
  have := hC (fun x ↦ T k x - x) _ ((hT k).sub continuous_id) (hasWeakDeriv_sub_id (hD k)) x y hxy
  rw [sub_sub_sub_comm] at this
  exact this.trans (mul_le_mul' le_rfl (le_iSup (fun y : Rd n ↦
    eLpNorm (fun x ↦ D k x - ContinuousLinearMap.id ℝ (Rd n)) p (volume.restrict (ball y 2))) x))

/-- **Lemma 6.4.** -/
theorem lemma6_4 {n : ℕ} {p : ℝ≥0∞} (hp : (n : ℝ≥0∞) < p) {T : ℕ → Rd n → Rd n}
    {D : ℕ → Rd n → Rd n →L[ℝ] Rd n} (hT : ∀ k, Continuous (T k))
    (hD : ∀ k, HasWeakDeriv (T k) (D k)) (h0 : ∀ k, T k 0 = 0)
    (h : Tendsto (fun k ↦ eLpNorm (fun x ↦ D k x - ContinuousLinearMap.id ℝ (Rd n)) p) atTop
      (𝓝 0)) (Λ : Set (Rd n)) :
    IsLipschitzDeformation T Λ := by
  refine remark6_6 hp hT hD h0 (fun R _ ↦ ?_) Λ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun k ↦ iSup_le fun y ↦ eLpNorm_mono_measure _ Measure.restrict_le_self

omit [FiniteDimensional ℝ E] in
/-- **Remark 6.5.** -/
theorem remark6_5 {T : ℕ → E → E} (hT : ∀ n, Differentiable ℝ (T n)) (h0 : ∀ n, T n 0 = 0)
    (h : Tendsto (fun n ↦ ⨆ z : E, ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ E‖ₑ) atTop
      (𝓝 0)) (Λ : Set E) :
    IsLipschitzDeformation T Λ := by
  refine isLipschitzDeformation_of_enorm_sub_le h0 h (fun n x y hxy ↦ ?_) Λ
  set ε := ⨆ z : E, ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ E‖ₑ
  rcases eq_or_ne ε ∞ with htop | htop
  · exact htop ▸ le_top
  have hd : ∀ z, HasFDerivAt (fun z ↦ T n z - z)
      (fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ E) z := fun z ↦
    (hT n z).hasFDerivAt.sub (hasFDerivAt_id z)
  have hlip : LipschitzWith ε.toNNReal fun z ↦ T n z - z := by
    refine lipschitzWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun z ↦ (hd z).differentiableAt)
      fun z ↦ ?_
    rw [(hd z).fderiv, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal htop]
    exact le_iSup (fun z ↦ ‖fderiv ℝ (T n) z - ContinuousLinearMap.id ℝ E‖ₑ) z
  have := hlip x y
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ENNReal.coe_toNNReal htop, sub_sub_sub_comm] at this
  refine this.trans (mul_le_of_le_one_right' ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 hxy

/-! ## Properties of Lipschitz deformations -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Lemma 6.7 (a).** -/
theorem lemma6_7a {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hΛ : IsSeparated Λ) : 0 < liminf (fun n ↦ sep (τ n '' Λ)) atTop := by
  obtain ⟨δ, hδ, hsep⟩ := (isLipschitzDeformation_iff.1 h).exists_le_dist (isSeparated_iff.1 hΛ)
  refine (ENNReal.ofReal_pos.2 hδ).trans_le (le_liminf_of_le (h := hsep.mono fun n hn ↦ ?_))
  refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ le_iInf fun hxy ↦ ?_
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (hn a ha b hb fun hab ↦ hxy (hab ▸ rfl))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- For a separated set the maps `τ_n` are one-to-one on `Λ` for large `n`. -/
theorem IsLipschitzDeformation.eventually_injOn {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) (hΛ : IsSeparated Λ) : ∀ᶠ n in atTop, InjOn (τ n) Λ := by
  obtain ⟨δ, hδ, hsep⟩ := (isLipschitzDeformation_iff.1 h).exists_le_dist (isSeparated_iff.1 hΛ)
  refine hsep.mono fun n hn a ha b hb hab ↦ ?_
  by_contra hne
  have := hn a ha b hb hne
  rw [hab, dist_self] at this
  exact this.not_gt hδ

/-- **Lemma 6.7 (b).** -/
theorem lemma6_7b {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hΛ : IsRelativelySeparated Λ) : limsup (fun n ↦ rel (τ n '' Λ)) atTop < ⊤ := by
  obtain ⟨N, hN⟩ := (isLipschitzDeformation_iff.1 h).exists_encard_le
    (isRelativelySeparated_iff.1 hΛ)
  refine (limsup_le_of_le (a := (N : ℕ∞)) (h := hN.mono fun n hn ↦ ?_)).trans_lt
    (ENat.natCast_lt_top N)
  exact iSup_le hn

/-- Lemma 6.7 (b) with multiplicities: the families `(τ_n(a))_{a ∈ Λ}` are uniformly relatively
separated. -/
theorem IsLipschitzDeformation.exists_isRelSep {τ : ℕ → E → E} {Λ : Set E}
    (h : IsLipschitzDeformation τ Λ) (hΛ : IsRelativelySeparated Λ) :
    ∃ N : ℕ, ∀ᶠ n in atTop, Loc.IsRelSep N fun a : Λ ↦ τ n a := by
  obtain ⟨R', -, hp⟩ := (isLipschitzDeformation_iff.1 h).proper 2 two_pos
  obtain ⟨N, hN⟩ := (isRelativelySeparated_iff.1 hΛ).exists_encard_inter_closedBall_le R'
  refine ⟨N, hp.mono fun n hn z ↦ ?_⟩
  set S : Set Λ := (fun a : Λ ↦ τ n a) ⁻¹' ball z 1
  rcases S.eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · simp [he]
  rw [← Subtype.val_injective.encard_image S]
  refine (encard_le_encard ?_).trans (hN a₀)
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a.property, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  refine hn a a.property a₀ a₀.property ?_
  rw [← dist_eq_norm]
  have h1 : dist (τ n a) z < 1 := ha
  have h2 : dist (τ n a₀) z < 1 := ha₀
  linarith [dist_triangle_right (τ n a) (τ n a₀) z]

omit [FiniteDimensional ℝ E] in
/-- **Lemma 6.7 (c).** The paper assumes that `Λ` is relatively separated; this is not needed. -/
theorem lemma6_7c {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hρ : IsRelativelyDense Λ) :
    limsup (fun n ↦ hole (τ n '' Λ)) atTop < ∞ := by
  obtain ⟨R, -, hR⟩ := (isLipschitzDeformation_iff.1 h).exists_dist_lt
    (isRelativelyDense_iff.1 hρ)
  refine (limsup_le_of_le (a := ENNReal.ofReal R) (h := hR.mono fun n hn ↦ ?_)).trans_lt
    ENNReal.ofReal_lt_top
  refine iSup_le fun x ↦ ?_
  obtain ⟨a, ha, hax⟩ := hn x
  refine (iInf₂_le (τ n a) (mem_image_of_mem _ ha)).trans ?_
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal hax.le

omit [FiniteDimensional ℝ E] in
/-- **Lemma 6.8 (a).** The paper assumes that `Λ` is relatively separated; this is not needed. -/
theorem lemma6_8a {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    {Γ : Set E} {a : ℕ → E} (ha : ∀ n, a n ∈ Λ)
    (hΓ : WeakConv (fun n ↦ (fun b ↦ b - τ n (a n)) '' (τ n '' Λ)) Γ) : Γ ∈ weakLimits Λ := by
  simp only [image_image] at hΓ
  exact mem_weakLimits_iff.2
    ((isLipschitzDeformation_iff.1 h).isWeakLimitSet ha (weakConv_iff.1 hΓ))

/-- **Lemma 6.8 (b).** The paper assumes that `Λ` is relatively separated; this is not needed. -/
theorem lemma6_8b {τ : ℕ → E → E} {Λ : Set E} (h : IsLipschitzDeformation τ Λ)
    (hρ : IsRelativelyDense Λ) {Γ : Set E} {z : ℕ → E}
    (hΓ : WeakConv (fun n ↦ (fun b ↦ b - z n) '' (τ n '' Λ)) Γ) : Γ ∈ weakLimits Λ := by
  simp only [image_image] at hΓ
  exact mem_weakLimits_iff.2 ((isLipschitzDeformation_iff.1 h).isWeakLimitSet_of_isRelativelyDense
    (isRelativelyDense_iff.1 hρ) (weakConv_iff.1 hΓ))

end GaborDeformation
