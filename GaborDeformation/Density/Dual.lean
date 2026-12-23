/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The canonical dual frame and the biorthogonal system

For a frame `(g_i)` of a Hilbert space `H` the canonical dual frame `e_i = S⁻¹ g_i`
(`exists_dual_of_frame`), and for a Riesz sequence the biorthogonal system in the closed span
(`exists_biorthogonal_of_riesz`), with the properties that are used in the density theorem.
-/

open ContinuousLinearMap Filter Topology
open scoped ENNReal InnerProductSpace ComplexConjugate

public section

namespace GaborDeformation

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The norm of a member of a Bessel family. -/
theorem norm_sq_le_of_bessel {e : ι → H} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ u : H, Summable (fun i ↦ ‖⟪e i, u⟫_ℂ‖ ^ 2) ∧ ∑' i, ‖⟪e i, u⟫_ℂ‖ ^ 2 ≤ K * ‖u‖ ^ 2)
    (i : ι) : ‖e i‖ ^ 2 ≤ K := by
  have h1 := ((h (e i)).1.le_tsum i fun _ _ ↦ sq_nonneg _).trans (h (e i)).2
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases (sq_nonneg ‖e i‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact hK
  · exact le_of_mul_le_mul_right (by rw [← sq]; exact h1) h0

/-- A coercive operator is invertible. -/
private lemma exists_equiv_of_coercive (S : H →L[ℂ] H) {A : ℝ} (hA : 0 < A)
    (h : ∀ u, A * ‖u‖ ^ 2 ≤ RCLike.re ⟪S u, u⟫_ℂ) : ∃ E : H ≃L[ℂ] H, ∀ u, E u = S u := by
  have hb : ∀ u, A * ‖u‖ ≤ ‖S u‖ := by
    intro u
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact norm_nonneg _
    refine le_of_mul_le_mul_right ?_ h0
    rw [mul_assoc, ← sq]
    exact (h u).trans ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _))
  have hanti : AntilipschitzWith (Real.toNNReal A⁻¹) S := by
    refine S.antilipschitz_of_bound fun u ↦ ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hA.le), ← div_eq_inv_mul, le_div_iff₀ hA, mul_comm]
    exact hb u
  have hker : S.ker = ⊥ := LinearMap.ker_eq_bot.2 hanti.injective
  have hran : S.range = ⊤ := by
    have hc : IsClosed (S.range : Set H) := by
      rw [LinearMap.coe_range]
      exact hanti.isClosed_range S.uniformContinuous
    have : CompleteSpace S.range := hc.completeSpace_coe
    rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
    intro v hv
    have h0 : ⟪S v, v⟫_ℂ = 0 := hv (S v) ⟨v, rfl⟩
    have h1 := h v
    rw [h0, map_zero] at h1
    have h2 : ‖v‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hA) (sq_nonneg _)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  exact ⟨ContinuousLinearEquiv.ofBijective S hker hran, fun u ↦ rfl⟩

/-- The square of the norm of `ℓ²` is the sum of the squares. -/
private lemma lp_two_norm_sq (c : lp (fun _ : ι ↦ ℂ) 2) : ‖c‖ ^ 2 = ∑' i, ‖c i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) c
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- The squares of a sequence of `ℓ²` are summable. -/
private lemma lp_two_summable (c : lp (fun _ : ι ↦ ℂ) 2) : Summable fun i ↦ ‖c i‖ ^ 2 := by
  have h := (lp.memℓp c).summable (p := 2) (by norm_num)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

omit [CompleteSpace H] in
/-- The analysis operator of a Bessel family. -/
private lemma exists_analysis {g : ι → H} {B : ℝ}
    (h : ∀ u : H, Summable (fun i ↦ ‖⟪g i, u⟫_ℂ‖ ^ 2) ∧ ∑' i, ‖⟪g i, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2) :
    ∃ C : H →L[ℂ] lp (fun _ : ι ↦ ℂ) 2, ∀ u i, C u i = ⟪g i, u⟫_ℂ := by
  have hm : ∀ u : H, Memℓp (fun i ↦ ⟪g i, u⟫_ℂ) 2 := fun u ↦
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (h u).1)
  let L : H →ₗ[ℂ] lp (fun _ : ι ↦ ℂ) 2 :=
    { toFun := fun u ↦ ⟨fun i ↦ ⟪g i, u⟫_ℂ, hm u⟩
      map_add' := fun u v ↦ lp.ext (funext fun i ↦ inner_add_right _ _ _)
      map_smul' := fun a u ↦ lp.ext (funext fun i ↦ inner_smul_right _ _ _) }
  refine ⟨L.mkContinuous (Real.sqrt (max B 0)) fun u ↦ ?_, fun u i ↦ rfl⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [lp_two_norm_sq, mul_pow, Real.sq_sqrt (le_max_right _ _)]
  exact (h u).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))

/-- **The canonical dual frame.** -/
theorem exists_dual_of_frame {g : ι → H} {A B : ℝ} (hA : 0 < A)
    (hB : ∀ u : H, Summable (fun i ↦ ‖⟪g i, u⟫_ℂ‖ ^ 2) ∧ ∑' i, ‖⟪g i, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2)
    (hlow : ∀ u : H, A * ‖u‖ ^ 2 ≤ ∑' i, ‖⟪g i, u⟫_ℂ‖ ^ 2) :
    ∃ e : ι → H, (∀ u : H, Summable (fun i ↦ ‖⟪e i, u⟫_ℂ‖ ^ 2) ∧
        ∑' i, ‖⟪e i, u⟫_ℂ‖ ^ 2 ≤ A⁻¹ * ‖u‖ ^ 2) ∧
      (∀ i, ‖⟪g i, e i⟫_ℂ‖ ≤ 1) ∧
      ∀ u : H, HasSum (fun i ↦ ⟪g i, u⟫_ℂ * ⟪u, e i⟫_ℂ) ⟪u, u⟫_ℂ := by
  obtain ⟨C, hC⟩ := exists_analysis hB
  set S := adjoint C ∘L C
  have hS : ∀ u v, ⟪S u, v⟫_ℂ = ⟪C u, C v⟫_ℂ := fun u v ↦ adjoint_inner_left C _ _
  have hS' : ∀ u v, ⟪u, S v⟫_ℂ = ⟪C u, C v⟫_ℂ := fun u v ↦ adjoint_inner_right C _ _
  have hSre : ∀ u, RCLike.re ⟪S u, u⟫_ℂ = ‖C u‖ ^ 2 := fun u ↦ by
    rw [hS, inner_self_eq_norm_sq]
  have hClow : ∀ u, A * ‖u‖ ^ 2 ≤ ‖C u‖ ^ 2 := fun u ↦ by
    rw [lp_two_norm_sq]
    simpa only [hC] using hlow u
  obtain ⟨E, hE⟩ := exists_equiv_of_coercive S hA fun u ↦ (hClow u).trans_eq (hSre u).symm
  set e : ι → H := fun i ↦ E.symm (g i)
  have hSE : ∀ u, S (E.symm u) = u := fun u ↦ by rw [← hE, E.apply_symm_apply]
  have heC : ∀ i u, ⟪e i, u⟫_ℂ = C (E.symm u) i := by
    intro i u
    conv_lhs => rw [← hSE u]
    rw [hC, hS', ← hS, hSE]
  have hbes : ∀ u : H, Summable (fun i ↦ ‖⟪e i, u⟫_ℂ‖ ^ 2) ∧
      ∑' i, ‖⟪e i, u⟫_ℂ‖ ^ 2 ≤ A⁻¹ * ‖u‖ ^ 2 := by
    intro u
    simp only [heC]
    refine ⟨lp_two_summable _, ?_⟩
    rw [← lp_two_norm_sq]
    set v := E.symm u with hv
    have h1 : ‖C v‖ ^ 2 ≤ ‖u‖ * ‖v‖ := by
      rw [← hSre, hv, hSE]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 : A * ‖v‖ ≤ ‖u‖ := by
      rcases (norm_nonneg v).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact norm_nonneg _
      refine le_of_mul_le_mul_right ?_ h0
      rw [mul_assoc, ← sq]
      exact (hClow v).trans h1
    rw [← div_eq_inv_mul, le_div_iff₀ hA, mul_comm]
    refine (mul_le_mul_of_nonneg_left h1 hA.le).trans ?_
    rw [mul_left_comm, sq]
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  refine ⟨e, hbes, fun i ↦ ?_, fun u ↦ ?_⟩
  · have hge : g i = S (e i) := (hSE _).symm
    have h1 : ⟪g i, e i⟫_ℂ = ((‖C (e i)‖ : ℂ)) ^ 2 := by
      conv_lhs => rw [hge]
      rw [hS, inner_self_eq_norm_sq_to_K]
      rfl
    have h2 : ‖⟪g i, e i⟫_ℂ‖ = ‖C (e i)‖ ^ 2 := by
      rw [h1, norm_pow, Complex.norm_real, norm_norm]
    have h3 : ‖⟪g i, e i⟫_ℂ‖ ^ 2 ≤ ‖⟪g i, e i⟫_ℂ‖ := by
      conv_rhs => rw [h2, lp_two_norm_sq]
      rw [← hC]
      exact (lp_two_summable (C (e i))).le_tsum i fun _ _ ↦ sq_nonneg _
    nlinarith [norm_nonneg ⟪g i, e i⟫_ℂ]
  · have h1 := lp.hasSum_inner (𝕜 := ℂ) (C (E.symm u)) (C u)
    rw [← hS, hSE] at h1
    refine h1.congr_fun fun i ↦ ?_
    rw [← inner_conj_symm u (e i), heC, RCLike.inner_apply, hC, hC]

omit [CompleteSpace H] in
/-- The upper Riesz bound implies the Bessel inequality. -/
private lemma bessel_of_riesz_upper {g : ι → H} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ (s : Finset ι) (c : ι → ℂ), ‖∑ i ∈ s, c i • g i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2)
    (u : H) : Summable (fun i ↦ ‖⟪g i, u⟫_ℂ‖ ^ 2) ∧
      ∑' i, ‖⟪g i, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
  have hfin : ∀ s : Finset ι, ∑ i ∈ s, ‖⟪g i, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2 := by
    intro s
    set c : ι → ℂ := fun i ↦ ⟪g i, u⟫_ℂ
    set M := ∑ i ∈ s, ‖c i‖ ^ 2 with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 : ⟪∑ i ∈ s, c i • g i, u⟫_ℂ = (M : ℂ) := by
      rw [sum_inner, hM]
      push_cast
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_left, RCLike.conj_mul]; rfl
    have h2 : M ≤ ‖∑ i ∈ s, c i • g i‖ * ‖u‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (∑ i ∈ s, c i • g i) u
      rwa [h1, Complex.norm_real, Real.norm_of_nonneg hM0] at this
    have h3 : M ^ 2 ≤ B * M * ‖u‖ ^ 2 := by
      refine (pow_le_pow_left₀ hM0 h2 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (h s c) (sq_nonneg _)
    rcases hM0.eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right (by rw [← sq]; exact h3.trans_eq (by ring)) h0
  have hsum : Summable fun i ↦ ‖⟪g i, u⟫_ℂ‖ ^ 2 :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- The lower Riesz bound extends to the synthesis operator on `ℓ²`. -/
private lemma lower_bound_adjoint {g : ι → H} {A : ℝ} {C : H →L[ℂ] lp (fun _ : ι ↦ ℂ) 2}
    (hC : ∀ u i, C u i = ⟪g i, u⟫_ℂ)
    (h : ∀ (s : Finset ι) (c : ι → ℂ), A * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • g i‖ ^ 2)
    (c : lp (fun _ : ι ↦ ℂ) 2) : A * ‖c‖ ^ 2 ≤ ‖adjoint C c‖ ^ 2 := by
  classical
  have hsingle : ∀ (i : ι) (x : ℂ), adjoint C (lp.single 2 i x) = x • g i := by
    intro i x
    refine ext_inner_right ℂ fun u ↦ ?_
    rw [adjoint_inner_left, lp.inner_single_left, hC, inner_smul_left, RCLike.inner_apply,
      mul_comm]
  have hclosed : IsClosed {c : lp (fun _ : ι ↦ ℂ) 2 | A * ‖c‖ ^ 2 ≤ ‖adjoint C c‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  refine hclosed.mem_of_tendsto (lp.hasSum_single (by norm_num) c) (.of_forall fun s ↦ ?_)
  have h1 : ‖∑ i ∈ s, lp.single 2 i (c i)‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    have := lp.norm_sum_single (p := 2) (E := fun _ : ι ↦ ℂ) (by norm_num) (fun i ↦ c i) s
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this
  rw [Set.mem_ofPred_eq, h1, map_sum, Finset.sum_congr rfl fun i _ ↦ hsingle i (c i)]
  exact h s _

/-- **The biorthogonal system** of a Riesz sequence. -/
theorem exists_biorthogonal_of_riesz {g : ι → H} {A B : ℝ} (hA : 0 < A)
    (h : ∀ (s : Finset ι) (c : ι → ℂ), A * ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ‖∑ i ∈ s, c i • g i‖ ^ 2 ∧
      ‖∑ i ∈ s, c i • g i‖ ^ 2 ≤ B * ∑ i ∈ s, ‖c i‖ ^ 2) :
    ∃ e : ι → H, (∀ u : H, Summable (fun i ↦ ‖⟪e i, u⟫_ℂ‖ ^ 2) ∧
        ∑' i, ‖⟪e i, u⟫_ℂ‖ ^ 2 ≤ A⁻¹ * ‖u‖ ^ 2) ∧
      (∀ i, ⟪g i, e i⟫_ℂ = 1) ∧
      ∀ u : H, ∃ a : ℂ, HasSum (fun i ↦ ⟪g i, u⟫_ℂ * ⟪u, e i⟫_ℂ) a ∧ ‖a‖ ≤ ‖u‖ ^ 2 := by
  classical
  have hbesg := bessel_of_riesz_upper (g := g) (B := max B 0) (le_max_right _ _) fun s c ↦
    (h s c).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  obtain ⟨C, hC⟩ := exists_analysis hbesg
  set T := adjoint C
  set G := C ∘L T
  have hTC : ∀ c u, ⟪T c, u⟫_ℂ = ⟪c, C u⟫_ℂ := fun c u ↦ adjoint_inner_left C _ _
  have hCT : ∀ u c, ⟪u, T c⟫_ℂ = ⟪C u, c⟫_ℂ := fun u c ↦ adjoint_inner_right C _ _
  have hG : ∀ c d, ⟪G c, d⟫_ℂ = ⟪T c, T d⟫_ℂ := fun c d ↦ (hCT _ _).symm
  have hG' : ∀ c d, ⟪c, G d⟫_ℂ = ⟪T c, T d⟫_ℂ := fun c d ↦ (hTC _ _).symm
  have hGre : ∀ c, RCLike.re ⟪G c, c⟫_ℂ = ‖T c‖ ^ 2 := fun c ↦ by
    rw [hG, inner_self_eq_norm_sq]
  have hTlow := lower_bound_adjoint hC fun s c ↦ (h s c).1
  obtain ⟨E, hE⟩ := exists_equiv_of_coercive G hA fun c ↦ (hTlow c).trans_eq (hGre c).symm
  have hGE : ∀ c, G (E.symm c) = c := fun c ↦ by rw [← hE, E.apply_symm_apply]
  set e : ι → H := fun i ↦ T (E.symm (lp.single 2 i 1))
  have heC : ∀ i u, ⟪e i, u⟫_ℂ = E.symm (C u) i := by
    intro i u
    have h1 : ⟪lp.single 2 i (1 : ℂ), E.symm (C u)⟫_ℂ = E.symm (C u) i := by
      rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    calc ⟪e i, u⟫_ℂ = ⟪E.symm (lp.single 2 i 1), C u⟫_ℂ := hTC _ _
      _ = ⟪E.symm (lp.single 2 i 1), G (E.symm (C u))⟫_ℂ := by rw [hGE]
      _ = ⟪G (E.symm (lp.single 2 i 1)), E.symm (C u)⟫_ℂ := by rw [hG', hG]
      _ = E.symm (C u) i := by rw [hGE, h1]
  have hTd : ∀ u, ‖T (E.symm (C u))‖ ≤ ‖u‖ := by
    intro u
    rcases (norm_nonneg (T (E.symm (C u)))).eq_or_lt with h0 | h0
    · rw [← h0]
      exact norm_nonneg _
    refine le_of_mul_le_mul_right ?_ h0
    have h1 : ‖T (E.symm (C u))‖ ^ 2 = RCLike.re ⟪u, T (E.symm (C u))⟫_ℂ := by
      rw [← hGre, hGE, hCT]
    rw [← sq, h1]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  refine ⟨e, fun u ↦ ?_, fun i ↦ ?_, fun u ↦ ?_⟩
  · simp only [heC]
    refine ⟨lp_two_summable _, ?_⟩
    rw [← lp_two_norm_sq, ← div_eq_inv_mul, le_div_iff₀ hA, mul_comm]
    exact (hTlow _).trans (pow_le_pow_left₀ (norm_nonneg _) (hTd u) 2)
  · have h1 : C (e i) i = lp.single (E := fun _ : ι ↦ ℂ) 2 i 1 i :=
      congrArg (fun c : lp (fun _ : ι ↦ ℂ) 2 ↦ c i) (hGE (lp.single 2 i 1))
    rw [← hC, h1, lp.single_apply_self]
  · refine ⟨⟪T (E.symm (C u)), u⟫_ℂ, ?_, ?_⟩
    · rw [hTC]
      refine (lp.hasSum_inner (𝕜 := ℂ) (E.symm (C u)) (C u)).congr_fun fun i ↦ ?_
      rw [← inner_conj_symm u (e i), heC, RCLike.inner_apply, hC]
    · rw [sq]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hTd u) (norm_nonneg _))

end GaborDeformation
