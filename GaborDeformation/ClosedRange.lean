/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Tools

import GaborDeformation.Sets

/-!
# The closed range theorem for operators on `ℓ¹`

A matrix `A` with bounded columns defines an operator from `ℓ¹(J)` to `ℓ¹(I)`. It is onto if and
only if its transpose is bounded below from `ℓ^∞(I)` to `ℓ^∞(J)`. This is the closed range theorem
that is used in the proofs of Theorems 5.1 and 5.4.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {I J : Type*}

/-- The space `ℓ¹`. -/
private abbrev L1 (I : Type*) := lp (fun _ : I ↦ ℂ) 1

/-- A sequence is in `ℓ¹` if and only if the sum of its moduli is finite. -/
private lemma memℓp_one_iff {c : I → ℂ} : Memℓp c 1 ↔ ∑' i, ‖c i‖ₑ ≠ ∞ := by
  rw [memℓp_gen_iff (by simp)]
  simp only [ENNReal.toReal_one, Real.rpow_one, eNorm_eq_nnNorm,
    ENNReal.tsum_coe_ne_top_iff_summable, ← coe_nnNorm, NNReal.summable_coe]

/-- The norm in `ℓ¹` is the sum of the moduli. -/
private lemma enorm_L1 (c : L1 I) : ‖c‖ₑ = ∑' i, ‖c i‖ₑ := by
  have h : ‖c‖ = ∑' i, ‖c i‖ := by
    simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) c
  have hs : Summable fun i ↦ ‖c i‖ := by
    simpa using (lp.memℓp c).summable (p := 1) (by simp)
  rw [← ofReal_norm, h, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hs]
  simp only [ofReal_norm]

/-- A matrix with bounded columns defines an operator from `ℓ¹(J)` to `ℓ¹(I)`. -/
private lemma exists_clm {A : I → J → ℂ} {M : ℝ≥0} (hA : ∀ j, ∑' i, ‖A i j‖ₑ ≤ M) :
    ∃ T : L1 J →L[ℂ] L1 I, ∀ c i, T c i = ∑' j, A i j * c j := by
  have hm : ∀ j, Memℓp (fun i ↦ A i j) 1 := fun j ↦
    memℓp_one_iff.2 ((hA j).trans_lt ENNReal.coe_lt_top).ne
  let col : J → L1 I := fun j ↦ ⟨fun i ↦ A i j, hm j⟩
  have hcol : ∀ j, ‖col j‖ ≤ M := fun j ↦ by
    have h : ‖col j‖ₑ ≤ M := (enorm_L1 (col j)).trans_le (hA j)
    rwa [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_le_ofReal_iff M.coe_nonneg] at h
  have hsc : ∀ c : L1 J, Summable fun j ↦ ‖c j‖ := fun c ↦ by
    simpa using (lp.memℓp c).summable (p := 1) (by simp)
  have hbd : ∀ (c : L1 J) j, ‖c j • col j‖ ≤ ‖c j‖ * M := fun c j ↦ by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hcol j) (norm_nonneg _)
  have hs : ∀ c : L1 J, Summable fun j ↦ c j • col j := fun c ↦
    Summable.of_norm_bounded ((hsc c).mul_right _) (hbd c)
  let T₀ : L1 J →ₗ[ℂ] L1 I :=
    { toFun := fun c ↦ ∑' j, c j • col j
      map_add' := fun c d ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hs c).tsum_add (hs d)
      map_smul' := fun z c ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply]
        exact (hs c).tsum_const_smul z }
  have hT : ∀ c, ‖T₀ c‖ ≤ M * ‖c‖ := fun c ↦ by
    have h : ‖c‖ = ∑' j, ‖c j‖ := by
      simpa using lp.norm_eq_tsum_rpow (p := 1) (by simp) c
    rw [h, mul_comm, ← tsum_mul_right]
    exact tsum_of_norm_bounded ((hsc c).mul_right _).hasSum (hbd c)
  refine ⟨T₀.mkContinuous M hT, fun c i ↦ ?_⟩
  have := (lp.evalCLM ℂ (fun _ : I ↦ ℂ) 1 i).map_tsum (hs c)
  refine this.trans (tsum_congr fun j ↦ ?_)
  exact mul_comm _ _

/-- A functional on `ℓ¹` is given by its values on the basis. -/
private lemma hasSum_clm_single [DecidableEq I] (l : L1 I →L[ℂ] ℂ) (b : L1 I) :
    HasSum (fun i ↦ b i * l (lp.single 1 i 1)) (l b) := by
  have h := (lp.hasSum_single (p := 1) ENNReal.one_ne_top b).mapL l
  refine h.congr_fun fun i ↦ ?_
  rw [← smul_eq_mul, ← map_smul, ← lp.single_smul, smul_eq_mul, mul_one]

/-- The unit ball has a dense image in the ball of radius `δ`. -/
private lemma mem_closure_image_closedBall {A : I → J → ℂ} (T : L1 J →L[ℂ] L1 I)
    (hT : ∀ c i, T c i = ∑' j, A i j * c j) {δ : ℝ≥0}
    (h : ∀ a : I → ℂ, lpNorm ∞ a < ∞ → δ * lpNorm ∞ a ≤ lpNorm ∞ fun j ↦ ∑' i, A i j * a i)
    (hδ : 0 < δ) {b : L1 I} (hb : ‖b‖ < δ) : b ∈ closure (T '' closedBall 0 1) := by
  classical
  by_contra hbK
  have hconv : Convex ℝ (closure (T '' closedBall 0 1)) :=
    ((convex_closedBall (0 : L1 J) 1).linear_image (T.restrictScalars ℝ).toLinearMap).closure
  obtain ⟨l, u, hlt, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hconv
    isClosed_closure hbK
  have hmem : ∀ c : L1 J, ‖c‖ ≤ 1 → ‖l (T c)‖ ≤ u := fun c hc ↦ by
    obtain ⟨w, hw, hwl⟩ := RCLike.exists_norm_eq_mul_self (l (T c))
    have : T (w • c) ∈ closure (T '' closedBall 0 1) := by
      refine subset_closure ⟨_, ?_, rfl⟩
      rwa [mem_closedBall_zero_iff, norm_smul, hw, one_mul]
    have h1 := hlt _ this
    rw [map_smul, map_smul, smul_eq_mul, ← hwl] at h1
    simpa using h1.le
  have hu0 : 0 ≤ u := (norm_nonneg _).trans (hmem 0 (by simp))
  set a : I → ℂ := fun i ↦ l (lp.single 1 i 1) with ha
  have hafin : lpNorm ∞ a < ∞ := by
    rw [lpNorm_top_eq_iSup]
    refine lt_of_le_of_lt (iSup_le fun i ↦ ?_) (ENNReal.ofReal_lt_top (r := ‖l‖))
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((l.le_opNorm _).trans_eq ?_)
    rw [lp.norm_single (p := 1) zero_lt_one, norm_one, mul_one]
  have hAa : (lpNorm ∞ fun j ↦ ∑' i, A i j * a i) ≤ ENNReal.ofReal u := by
    rw [lpNorm_top_eq_iSup]
    refine iSup_le fun j ↦ ?_
    have h1 : l (T (lp.single 1 j 1)) = ∑' i, A i j * a i := by
      rw [← (hasSum_clm_single l _).tsum_eq]
      refine tsum_congr fun i ↦ ?_
      rw [hT, tsum_eq_single j fun k hk ↦ by simp [hk]]
      simp [ha]
    rw [← h1, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal (hmem _ ?_)
    rw [lp.norm_single (p := 1) zero_lt_one, norm_one]
  have haδ : ∀ i, ‖a i‖ ≤ u / δ := fun i ↦ by
    have h1 : (δ : ℝ≥0∞) * ‖a i‖ₑ ≤ ENNReal.ofReal u := by
      refine le_trans ?_ ((h a hafin).trans hAa)
      rw [lpNorm_top_eq_iSup]
      gcongr
      exact le_iSup (fun i ↦ ‖a i‖ₑ) i
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul δ.coe_nonneg, ENNReal.ofReal_le_ofReal_iff hu0] at h1
    rwa [le_div_iff₀' (NNReal.coe_pos.2 hδ)]
  have hlb : ‖l b‖ ≤ u := by
    have hsb : HasSum (fun i ↦ ‖b i‖) ‖b‖ := by
      simpa using lp.hasSum_norm (p := 1) (by simp) b
    rw [← (hasSum_clm_single l b).tsum_eq]
    refine (tsum_of_norm_bounded (hsb.mul_right (u / δ)) fun i ↦ ?_).trans ?_
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (haδ i) (norm_nonneg _)
    · refine (mul_le_mul_of_nonneg_right hb.le (div_nonneg hu0 δ.coe_nonneg)).trans_eq ?_
      exact mul_div_cancel₀ _ (NNReal.coe_pos.2 hδ).ne'
  exact absurd (hu.trans_le ((RCLike.re_le_norm _).trans hlb)) (lt_irrefl _)

/-- One step of the successive approximation. -/
private lemma exists_approx (T : L1 J →L[ℂ] L1 I) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ b : L1 I, ‖b‖ < δ → b ∈ closure (T '' closedBall 0 1)) (b : L1 I) :
    ∃ c : L1 J, ‖c‖ ≤ 5 / 4 * δ⁻¹ * ‖b‖ ∧ ‖b - T c‖ ≤ ‖b‖ / 4 := by
  rcases eq_or_ne b 0 with rfl | hb0
  · exact ⟨0, by simp, by simp⟩
  have hb : 0 < ‖b‖ := norm_pos_iff.2 hb0
  set t : ℝ := 4 / 5 * δ / ‖b‖ with ht
  have ht0 : 0 < t := by positivity
  have hnt : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have htb : ‖(t : ℂ) • b‖ = 4 / 5 * δ := by
    rw [norm_smul, hnt, ht, div_mul_cancel₀ _ hb.ne']
  obtain ⟨_, ⟨c, hc, rfl⟩, hd⟩ := Metric.mem_closure_iff.1
    (h ((t : ℂ) • b) (by rw [htb]; linarith)) (δ / 5) (by positivity)
  have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have hni : ‖(t : ℂ)⁻¹‖ = 5 / 4 * δ⁻¹ * ‖b‖ := by
    rw [norm_inv, hnt, ht]
    field_simp
  refine ⟨(t : ℂ)⁻¹ • c, ?_, ?_⟩
  · rw [norm_smul, hni]
    exact mul_le_of_le_one_right (by positivity) (mem_closedBall_zero_iff.1 hc)
  · have he : b - T ((t : ℂ)⁻¹ • c) = (t : ℂ)⁻¹ • ((t : ℂ) • b - T c) := by
      rw [smul_sub, inv_smul_smul₀ htC, map_smul]
    rw [he, norm_smul, hni]
    rw [dist_eq_norm] at hd
    refine (mul_le_mul_of_nonneg_left hd.le (by positivity)).trans_eq ?_
    field_simp

/-- Successive approximation: a dense image of the ball gives preimages with a norm bound. -/
private lemma exists_preimage (T : L1 J →L[ℂ] L1 I) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ b : L1 I, ‖b‖ < δ → b ∈ closure (T '' closedBall 0 1)) (b : L1 I) :
    ∃ c : L1 J, ‖c‖ ≤ 2 * δ⁻¹ * ‖b‖ ∧ T c = b := by
  choose g hg hg' using exists_approx T hδ h
  let r : ℕ → L1 I := fun n ↦ (fun y ↦ y - T (g y))^[n] b
  have hr : ∀ n, r (n + 1) = r n - T (g (r n)) := fun n ↦
    Function.iterate_succ_apply' (fun y ↦ y - T (g y)) n b
  have hrn : ∀ n, ‖r n‖ ≤ ‖b‖ * (1 / 4) ^ n := fun n ↦ by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [hr, pow_succ]
      exact (hg' (r n)).trans (by linarith)
  have hgn : ∀ n, ‖g (r n)‖ ≤ 5 / 4 * δ⁻¹ * ‖b‖ * (1 / 4) ^ n := fun n ↦ by
    refine (hg (r n)).trans ?_
    rw [mul_assoc _ ‖b‖]
    exact mul_le_mul_of_nonneg_left (hrn n) (by positivity)
  have hgeo : HasSum (fun n : ℕ ↦ 5 / 4 * δ⁻¹ * ‖b‖ * (1 / 4) ^ n)
      (5 / 4 * δ⁻¹ * ‖b‖ * (1 - 1 / 4)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hs : Summable fun n ↦ g (r n) := Summable.of_norm_bounded hgeo.summable hgn
  refine ⟨∑' n, g (r n), (tsum_of_norm_bounded hgeo hgn).trans ?_, ?_⟩
  · have : 0 ≤ δ⁻¹ * ‖b‖ := by positivity
    linarith
  have hr0 : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero_norm hrn ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).const_mul ‖b‖
  have hsum : ∀ n, ∑ m ∈ Finset.range n, T (g (r m)) = b - r n := fun n ↦ by
    have : ∀ m, T (g (r m)) = r m - r (m + 1) := fun m ↦ by rw [hr, sub_sub_cancel]
    simp only [this, Finset.sum_range_sub']
    rfl
  have h1 := (hs.hasSum.mapL T).tendsto_sum_nat
  simp only [hsum] at h1
  have h2 := hr0.const_sub b
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h1 h2

/-- If the transpose is bounded below by `δ`, every `b ∈ ℓ¹(I)` has a preimage of norm at most
`2 δ⁻¹ ‖b‖₁`. -/
theorem exists_preimage_of_lower_bound {A : I → J → ℂ} {M : ℝ≥0} (hA : ∀ j, ∑' i, ‖A i j‖ₑ ≤ M)
    {δ : ℝ≥0} (hδ : 0 < δ)
    (h : ∀ a : I → ℂ, lpNorm ∞ a < ∞ → δ * lpNorm ∞ a ≤ lpNorm ∞ fun j ↦ ∑' i, A i j * a i)
    {b : I → ℂ} (hb : lpNorm 1 b < ∞) :
    ∃ c : J → ℂ, lpNorm 1 c ≤ 2 * (δ : ℝ≥0∞)⁻¹ * lpNorm 1 b ∧ ∀ i, ∑' j, A i j * c j = b i := by
  obtain ⟨T, hT⟩ := exists_clm hA
  rw [lpNorm_one_eq_tsum] at hb
  set b' : L1 I := ⟨b, memℓp_one_iff.2 hb.ne⟩
  have hδ' : (0 : ℝ) < δ := NNReal.coe_pos.2 hδ
  obtain ⟨c, hc, hTc⟩ := exists_preimage T hδ'
    (fun y hy ↦ mem_closure_image_closedBall T hT h hδ hy) b'
  refine ⟨c, ?_, fun i ↦ by rw [← hT, hTc]⟩
  have h1 := ENNReal.ofReal_le_ofReal hc
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_inv_of_pos hδ', ofReal_norm, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_ofNat, enorm_L1, enorm_L1] at h1
  rwa [lpNorm_one_eq_tsum, lpNorm_one_eq_tsum]

/-- If the operator is onto `ℓ¹(I)`, the transpose is bounded below. -/
theorem exists_lower_bound_of_surjective {A : I → J → ℂ} {M : ℝ≥0}
    (hA : ∀ j, ∑' i, ‖A i j‖ₑ ≤ M)
    (h : ∀ b : I → ℂ, lpNorm 1 b < ∞ →
      ∃ c : J → ℂ, lpNorm 1 c < ∞ ∧ ∀ i, ∑' j, A i j * c j = b i) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ a : I → ℂ, lpNorm ∞ a < ∞ → δ * lpNorm ∞ a ≤ lpNorm ∞ fun j ↦ ∑' i, A i j * a i := by
  classical
  obtain ⟨T, hT⟩ := exists_clm hA
  have hsurj : Function.Surjective T := fun b ↦ by
    have hb : lpNorm 1 b < ∞ := by
      rw [lpNorm_one_eq_tsum, ← enorm_L1]
      exact eNorm_lt_top
    obtain ⟨c, hc, hcb⟩ := h b hb
    rw [lpNorm_one_eq_tsum] at hc
    refine ⟨⟨c, memℓp_one_iff.2 hc.ne⟩, lp.ext (funext fun i ↦ ?_)⟩
    rw [hT]
    exact hcb i
  obtain ⟨C, hC, hpre⟩ := T.exists_preimage_norm_le hsurj
  lift C to ℝ≥0 using hC.le
  have hC0 : C ≠ 0 := (NNReal.coe_pos.1 hC).ne'
  refine ⟨C⁻¹, inv_pos.2 (NNReal.coe_pos.1 hC), fun a ha ↦ ?_⟩
  set S := lpNorm ∞ fun j ↦ ∑' i, A i j * a i with hS
  rw [lpNorm_top_eq_iSup] at ha hS ⊢
  set K := ⨆ i, ‖a i‖ₑ
  rw [ENNReal.coe_inv hC0, mul_comm, ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul' (iSup_le fun i ↦ ?_)
  obtain ⟨c, hTc, hc⟩ := hpre (lp.single 1 i 1)
  rw [lp.norm_single (p := 1) zero_lt_one, norm_one, mul_one] at hc
  have hce : ∑' j, ‖c j‖ₑ ≤ C := by
    rw [← enorm_L1, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hc
  have hfin : ∑' p : I × J, ‖a p.1 * (A p.1 p.2 * c p.2)‖ₑ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := K * ((M : ℝ≥0∞) * C))
      (ENNReal.mul_ne_top ha.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)) ?_
    rw [tsum_prod', tsum_comm]
    have h1 : ∀ j, ∑' k, ‖a k * (A k j * c j)‖ₑ ≤ K * (M * ‖c j‖ₑ) := fun j ↦ by
      refine le_trans (tsum_le_tsum (g := fun k ↦ K * (‖A k j‖ₑ * ‖c j‖ₑ)) fun k ↦ ?_) ?_
      · rw [eNorm_mul, eNorm_mul]
        exact mul_le_mul' (le_iSup (fun i ↦ ‖a i‖ₑ) k) le_rfl
      · rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
        exact mul_le_mul' le_rfl (mul_le_mul' (hA j) le_rfl)
    refine (tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hce)
  have hsum : Summable (Function.uncurry fun k j ↦ a k * (A k j * c j)) := by
    have : Summable fun p : I × J ↦ ‖a p.1 * (A p.1 p.2 * c p.2)‖₊ :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 hfin
    exact Summable.of_norm (NNReal.summable_coe.2 this)
  have hai : a i = ∑' j, (∑' k, A k j * a k) * c j := by
    calc a i = ∑' k, a k * (lp.single 1 i (1 : ℂ) : L1 I) k := by
          rw [tsum_eq_single i fun k hk ↦ by simp [hk]]
          simp
      _ = ∑' k, ∑' j, a k * (A k j * c j) := by
          refine tsum_congr fun k ↦ ?_
          rw [← hTc, hT, tsum_mul_left]
      _ = ∑' j, ∑' k, a k * (A k j * c j) := hsum.tsum_comm.symm
      _ = ∑' j, (∑' k, A k j * a k) * c j := by
          refine tsum_congr fun j ↦ ?_
          rw [← tsum_mul_right]
          exact tsum_congr fun k ↦ by ring
  have h2 : ‖a i‖ₑ ≤ ∑' j, S * ‖c j‖ₑ := by
    have h3 : ∀ j, ‖(∑' k, A k j * a k) * c j‖ₑ ≤ S * ‖c j‖ₑ := fun j ↦ by
      rw [eNorm_mul, hS]
      exact mul_le_mul' (le_iSup (fun j ↦ ‖∑' k, A k j * a k‖ₑ) j) le_rfl
    rw [hai]
    exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum h3)
  rw [ENNReal.tsum_mul_left] at h2
  exact h2.trans ((mul_le_mul' le_rfl hce).trans_eq (mul_comm _ _))

end GaborDeformation
