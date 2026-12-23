/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Molecules
public import GaborDeformation.Geometry
public import GaborDeformation.ClosedRange
public import GaborDeformation.TimeFrequency.WeakStar
import GaborDeformation.WilsonMatrix

/-!
# Characterization of Gabor frames without inequalities (Section 5.1)

Theorem 5.1, Remark 5.2, Corollary 5.3 with the corrected modulus of continuity, and Theorem 1.3.

## Implementation notes

* The proofs follow `blueprint/F_characterizations.md`. The Wilson matrix `⟨π(a) g, w_γ⟩` and the
  facts on it that are used here and in `Riesz` are in `GaborDeformation.WilsonMatrix`.
* In (iii) ⇒ (iv) and (iv) ⇒ (iii) the matrix is `∫ π(a) g conj w_γ`, with columns bounded by the
  norm equivalence of the Wilson basis for `p = 1`.
* NOTEBOOK: Theorem 1.3 needs that `Λ` is relatively separated (`theorem1_3_counterexample`).
* NOTEBOOK: the modulus of continuity of Corollary 5.3 is corrected (`modulusM1`).
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- A window of a `∞`-frame is not `0`. -/
private theorem not_ae_eq_zero_of_isGaborPFrame (hφ : φ ≠ 0) {g : Rd d → ℂ} {Λ : Set (Phase d)}
    (h : IsGaborPFrame φ ∞ g Λ) : ¬ g =ᵐ[volume] 0 := by
  intro h0
  obtain ⟨A, hA, hlow⟩ := h
  obtain ⟨f, -, hf, hf0⟩ := exists_memMod_ne_zero (d := d) hφ
  have h1 : (lpNorm ∞ fun a : Λ ↦ modPairing φ f (tfShift (a : Phase d) g)) ≤ 0 := by
    refine lpNorm_top_le_iff.2 fun a ↦ ?_
    have h2 : tfShift (a : Phase d) g =ᵐ[volume] (0 : ℂ) • (0 : Rd d → ℂ) := by
      refine (tfShift_congr h0 _).trans (Eventually.of_forall fun t ↦ ?_)
      simp [tfShift]
    rw [modPairing_congr f h2, modPairing_smul_right]
    simp
  have h3 := (hlow f hf).trans h1
  rw [nonpos_iff_eq_zero, mul_eq_zero] at h3
  exact hf0 (eq_zero_of_modNorm_eq_zero hφ ENNReal.top_ne_zero (h3.resolve_left hA.ne'))

/-- A frame condition implies that the analysis operator is one-to-one. -/
private theorem injOn_analysisOp_of_isGaborPFrame (hφ : φ ≠ 0) {g : Rd d → ℂ}
    {Λ : Set (Phase d)} (hg : IsFeichtinger g)
    (h : IsGaborPFrame φ ∞ g Λ) : InjOn (analysisOp φ g Λ) {f | MemMod φ ∞ f} := by
  obtain ⟨A, hA, hlow⟩ := h
  intro f₁ hf₁ f₂ hf₂ heq
  have hsub := (modPairing_sub_left hf₁ hf₂ (hg.tfShift 0)).1
  have h1 : (lpNorm ∞ fun a : Λ ↦ modPairing φ (f₁ - f₂) (tfShift (a : Phase d) g)) ≤ 0 := by
    refine lpNorm_top_le_iff.2 fun a ↦ ?_
    have h2 : modPairing φ f₁ (tfShift (a : Phase d) g) =
        modPairing φ f₂ (tfShift (a : Phase d) g) := congrFun heq a
    rw [(modPairing_sub_left hf₁ hf₂ (hg.tfShift _)).2, h2, sub_self, eNorm_zero]
  have h3 := (hlow _ hsub).trans h1
  rw [nonpos_iff_eq_zero, mul_eq_zero] at h3
  exact sub_eq_zero.1
    (eq_zero_of_modNorm_eq_zero hφ ENNReal.top_ne_zero (h3.resolve_left hA.ne'))

/-- (iv) for `Λ`, moved to the translates of `Λ`. -/
private theorem exists_synthesisOp_translate (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {z : Phase d}
    (hΛz : IsRelativelySeparated ((fun a ↦ a + z) '' Λ)) {C : ℝ≥0}
    (hC : ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f →
      ∃ c : Λ → ℂ, lpNorm 1 c ≤ C * modNorm φ 1 f ∧ synthesisOp g Λ c = f)
    {f : 𝓢'(Rd d, ℂ)} (hf : MemMod φ 1 f) :
    ∃ c : ((fun a ↦ a + z) '' Λ) → ℂ,
      lpNorm 1 c ≤ C * modNorm φ 1 f ∧ synthesisOp g _ c = f := by
  have h1 : MemMod φ 1 (distShift (-z) f) := by rwa [MemMod, modNorm_distShift]
  obtain ⟨c, hc, hcf⟩ := hC _ h1
  rw [modNorm_distShift] at hc
  have hcinf : lpNorm ∞ c < ∞ := (lpNorm_top_le le_rfl c).trans_lt
    (hc.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf))
  set θ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (⟪z.freq, z.pos⟫ : ℝ)) with hθ
  have hθ0 : θ ≠ 0 := Complex.exp_ne_zero _
  have hθ1 : ‖θ‖ = 1 := by
    rw [hθ, Complex.norm_exp]
    simp
  have htw : lpNorm ∞ (twist z c) < ∞ := by rwa [lpNorm_twist]
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛz
  refine ⟨θ⁻¹ • twist z c, ?_, ?_⟩
  · rw [lpNorm_congr_norm 1 (c' := twist z c) fun b ↦ by simp [hθ1], lpNorm_twist]
    exact hc
  have h2 : synthesisOp g _ (θ⁻¹ • twist z c) = θ⁻¹ • synthesisOp g _ (twist z c) :=
    hF.synthesis_smul hφ θ⁻¹ htw
  rw [h2, ← distShift_synthesisOp hg hΛ hcinf, hcf, distShift_distShift_neg, ← hθ, smul_smul,
    inv_mul_cancel₀ hθ0, one_smul]

/-- A closed set with a hole of size at most `δ` has a point within `δ` of every point. -/
private theorem exists_mem_norm_sub_le_of_hole_le {δ : ℝ} (hδ : 0 < δ) {Γ : Set (Phase d)}
    (hρ : hole Γ ≤ ENNReal.ofReal δ) (hΓ : IsClosed Γ) (z : Phase d) :
    ∃ γ ∈ Γ, ‖γ - z‖ ≤ δ := by
  have h1 : infEDist z Γ ≤ ENNReal.ofReal δ :=
    (le_iSup (fun x : Phase d ↦ ⨅ a ∈ Γ, edist x a) z).trans hρ
  have hΓne : Γ.Nonempty := by
    refine ne_empty_iff_nonempty.1 fun h0 ↦ ?_
    rw [h0, infEDist_empty, top_le_iff] at h1
    exact ENNReal.ofReal_ne_top h1
  obtain ⟨γ, hγ, h2⟩ := hΓ.exists_infDist_eq_dist hΓne z
  refine ⟨γ, hγ, ?_⟩
  rw [← dist_eq_norm, dist_comm, ← h2]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le h1

/-- The norm in `M¹` of `π(z) (g - π(u) g)` is at most the modulus of continuity. -/
private theorem eLpNorm_stft_shift_sub_le {g : Rd d → ℂ} (hg : IsFeichtinger g) (z u : Phase d)
    {δ : ℝ} (hu : ‖u‖ ≤ δ) (hh : MemLp (tfShift z g - tfShift z (tfShift u g)) 2) :
    eLpNorm (stft g (tfShift z g - tfShift z (tfShift u g))) 1 ≤ modulusM1 g δ := by
  set h : Rd d → ℂ := tfShift z g - tfShift z (tfShift u g) with hdef
  have h4 : h = tfShift z (g - tfShift u g) := by
    funext t
    simp only [hdef, tfShift, Pi.sub_apply]
    ring
  have hsub' : MemLp (tfShift u g - g) 2 := (memLp_tfShift hg.1 u).sub hg.1
  have hc : AEStronglyMeasurable (stft g (tfShift u g - g)) :=
    (continuous_stft hg.1 hsub').aestronglyMeasurable
  have h5 : (fun w ↦ ‖stft g h w‖) =
      (fun w ↦ ‖stft g (tfShift u g - g) w‖) ∘ fun w ↦ w - z := by
    funext w
    have h6 : g - tfShift u g = (-1 : ℂ) • (tfShift u g - g) := by
      rw [neg_one_smul, neg_sub]
    rw [h4, norm_stft_tfShift, h6, stft_smul_right]
    simp
  have h7 : AEStronglyMeasurable (stft g h) := (continuous_stft hg.1 hh).aestronglyMeasurable
  rw [← eLpNorm_norm _ h7, h5, eLpNorm_comp_measurePreserving hc.norm
    (measurePreserving_sub_right volume z), eLpNorm_norm _ hc]
  exact le_iSup₂ (f := fun (u : Phase d) (_ : ‖u‖ ≤ δ) ↦
    eLpNorm (stft g (tfShift u g - g)) 1) u hu

/-- A function of norm `1` in `L²`. -/
private theorem integral_norm_sq_eq_one {g : Rd d → ℂ} (hg : MemLp g 2)
    (hg2 : eLpNorm g 2 = 1) : ∫ t, ‖g t‖ ^ 2 = 1 := by
  have h1 := hg.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  rw [hg2, eq_comm, ENNReal.ofReal_eq_one] at h1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
  have h2 := congrArg (· ^ (2 : ℕ)) h1
  rwa [one_pow, ← Real.rpow_natCast, ← Real.rpow_mul
    (integral_nonneg fun _ ↦ sq_nonneg _), Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
    Real.rpow_one] at h2

/-- (iii) ⇒ (iv) of Theorem 5.1. -/
theorem surjective_synthesisOp_of_isGaborPFrame (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPFrame φ ∞ g Λ) :
    ∃ C : ℝ≥0, ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f →
      ∃ c : Λ → ℂ, lpNorm 1 c ≤ C * modNorm φ 1 f ∧ synthesisOp g Λ c = f := by
  obtain ⟨W⟩ := nonempty_wilsonSystem (d := d) hφ
  obtain ⟨A, hA, hlow⟩ := h
  set A' : ℝ≥0 := (min A 1).toNNReal with hA'
  have htop : min A 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hA'0 : 0 < A' := ENNReal.toNNReal_pos (lt_min hA one_pos).ne' htop
  have hA'A : (A' : ℝ≥0∞) ≤ A := by
    rw [hA', ENNReal.coe_toNNReal htop]
    exact min_le_left _ _
  set δ : ℝ≥0 := A' / W.C with hδ
  have hδ0 : 0 < δ := div_pos hA'0 W.C_pos
  obtain ⟨M, hM⟩ := W.exists_tsum_matrix_le hφ hg Λ
  refine ⟨2 * δ⁻¹ * W.C, fun f hf ↦ ?_⟩
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  have hfinf : MemMod φ ∞ f :=
    (hC₃ 1 ∞ le_rfl le_top f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  set b : W.Γ → ℂ := fun γ ↦ modPairing φ f (W.w γ) with hb
  have hble : lpNorm 1 b ≤ W.C * modNorm φ 1 f := (W.equiv 1 le_rfl f hfinf).1
  have hbfin : lpNorm 1 b < ∞ := hble.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  have hlower : ∀ a : W.Γ → ℂ, lpNorm ∞ a < ∞ →
      (δ : ℝ≥0∞) * lpNorm ∞ a ≤ lpNorm ∞ fun j ↦ ∑' i, W.matrix g Λ i j * a i := by
    intro a ha
    have ha' : lpNorm ∞ (fun γ ↦ conj (a γ)) < ∞ := by
      rwa [lpNorm_congr_norm ∞ fun γ ↦ RCLike.norm_conj (a γ)]
    obtain ⟨-, hu, huc⟩ := W.synth ∞ le_top _ ha'
    set u := synthesis W.w fun γ ↦ conj (a γ)
    have h1 : lpNorm ∞ a ≤ W.C * modNorm φ ∞ u := by
      refine le_of_eq_of_le (lpNorm_congr_norm ∞ fun γ ↦ ?_) (W.equiv ∞ le_top u hu).1
      rw [huc, RCLike.norm_conj]
    have h2 : (A' : ℝ≥0∞) * modNorm φ ∞ u ≤
        lpNorm ∞ fun j ↦ ∑' i, W.matrix g Λ i j * a i := by
      refine (mul_le_mul_left hA'A _).trans ((hlow u hu).trans_eq
        (lpNorm_congr_norm ∞ fun j ↦ ?_))
      rw [W.tsum_matrix_mul hg Λ ha, RCLike.norm_conj]
    refine le_trans ?_ h2
    refine (mul_le_mul_right h1 _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.coe_mul, hδ, div_mul_cancel₀ _ W.C_pos.ne']
  obtain ⟨c, hc, hcb⟩ := exists_preimage_of_lower_bound hM hδ0 hlower hbfin
  have hcfin : lpNorm 1 c < ∞ := hc.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.2 (by exact_mod_cast hδ0))) hbfin)
  have hcinf : lpNorm ∞ c < ∞ := (lpNorm_top_le le_rfl c).trans_lt hcfin
  refine ⟨c, ?_, ?_⟩
  · refine hc.trans ((mul_le_mul_right hble _).trans_eq ?_)
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv hδ0.ne', ENNReal.coe_ofNat]
    ring
  · obtain ⟨hu, huc⟩ := W.coeff_synthesisOp hφ hg hΛ hcinf
    have h1 : (fun γ ↦ modPairing φ (synthesisOp g Λ c) (W.w γ)) = b :=
      funext fun γ ↦ (huc γ).trans (hcb γ)
    rw [← W.synthesis_coeff _ hu, h1, hb, W.synthesis_coeff f hfinf]

/-- (iv) ⇒ (iii) of Theorem 5.1. -/
theorem isGaborPFrame_of_surjective_synthesisOp (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f → ∃ c : Λ → ℂ, lpNorm 1 c < ∞ ∧ synthesisOp g Λ c = f) :
    IsGaborPFrame φ ∞ g Λ := by
  obtain ⟨W⟩ := nonempty_wilsonSystem (d := d) hφ
  obtain ⟨M, hM⟩ := W.exists_tsum_matrix_le hφ hg Λ
  have hsurj : ∀ b : W.Γ → ℂ, lpNorm 1 b < ∞ →
      ∃ c : Λ → ℂ, lpNorm 1 c < ∞ ∧ ∀ i, ∑' j, W.matrix g Λ i j * c j = b i := by
    intro b hb
    obtain ⟨hf, -, hfc⟩ := W.synth 1 le_rfl b hb
    obtain ⟨c, hc, hcf⟩ := h _ hf
    refine ⟨c, hc, fun γ ↦ ?_⟩
    obtain ⟨-, huc⟩ := W.coeff_synthesisOp hφ hg hΛ ((lpNorm_top_le le_rfl c).trans_lt hc)
    rw [← huc, hcf, hfc]
  obtain ⟨δ, hδ0, hlow⟩ := exists_lower_bound_of_surjective hM hsurj
  refine ⟨((δ / W.C : ℝ≥0) : ℝ≥0∞), by exact_mod_cast div_pos hδ0 W.C_pos, fun f hf ↦ ?_⟩
  set a : W.Γ → ℂ := fun γ ↦ conj (modPairing φ f (W.w γ))
  have hnorm : lpNorm ∞ a = lpNorm ∞ fun γ ↦ modPairing φ f (W.w γ) :=
    lpNorm_congr_norm ∞ fun γ ↦ RCLike.norm_conj _
  have hafin : lpNorm ∞ a < ∞ := by
    rw [hnorm]
    exact (W.equiv ∞ le_top f hf).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  have h1 : (lpNorm ∞ fun j : Λ ↦ ∑' i, W.matrix g Λ i j * a i) =
      lpNorm ∞ fun j : Λ ↦ modPairing φ f (tfShift (j : Phase d) g) := by
    refine lpNorm_congr_norm ∞ fun j ↦ ?_
    have h2 : (fun γ ↦ conj (a γ)) = fun γ ↦ modPairing φ f (W.w γ) :=
      funext fun γ ↦ RCLike.conj_conj _
    rw [W.tsum_matrix_mul hg Λ hafin, RCLike.norm_conj, h2, W.synthesis_coeff f hf]
  have h3 := hlow a hafin
  rw [h1, hnorm] at h3
  refine le_trans ?_ h3
  refine (mul_le_mul_right (W.equiv ∞ le_top f hf).2 _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.coe_mul, div_mul_cancel₀ _ W.C_pos.ne']

/-- (iv) ⇒ (v) of Theorem 5.1. -/
theorem isGaborPFrame_of_mem_weakLimits (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPFrame φ ∞ g Λ)
    {Γ : Set (Phase d)} (hΓ : Γ ∈ weakLimits Λ) : IsGaborPFrame φ ∞ g Γ := by
  have hg0 : ¬ g =ᵐ[volume] 0 := not_ae_eq_zero_of_isGaborPFrame hφ h
  obtain ⟨C, hC⟩ := surjective_synthesisOp_of_isGaborPFrame hφ hg hΛ h
  obtain ⟨z, hz⟩ := hΓ
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
  have hrel : ∀ n, rel ((fun a ↦ a + z n) '' Λ) ≤ N := fun n ↦
    ((rel_image_add_right Λ (z n)).trans hN.symm).le
  have hrelS : ∀ n, IsRelativelySeparated ((fun a ↦ a + z n) '' Λ) := fun n ↦
    (hrel n).trans_lt (ENat.natCast_lt_top N)
  have hΓsep : IsRelativelySeparated Γ :=
    (rel_le_of_mem_weakLimits (Λ := Λ) ⟨z, hz⟩).trans_lt hΛ
  refine isGaborPFrame_of_surjective_synthesisOp hφ hg hΓsep fun f hf ↦ ?_
  have hex : ∀ n, ∃ c : ((fun a ↦ a + z n) '' Λ) → ℂ,
      lpNorm 1 c ≤ C * modNorm φ 1 f ∧ synthesisOp g _ c = f := fun n ↦
    exists_synthesisOp_translate hφ hg hΛ (hrelS n) (fun f hf ↦ hC f hf) hf
  choose c hc hcf using hex
  have hS : (C : ℝ≥0∞) * modNorm φ 1 f ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top hf.ne
  set S : ℝ≥0 := (C * modNorm φ 1 f).toNNReal with hSdef
  have hcS : ∀ n, lpNorm 1 (c n) ≤ S := fun n ↦ by
    rw [hSdef, ENNReal.coe_toNNReal hS]
    exact hc n
  obtain ⟨k, c₀, -, -, hlim, hS1⟩ := exists_subseq_tendsto_discrete (M := S) hz hrel
    fun n ↦ (lpNorm_top_le le_rfl _).trans (hcS n)
  have hc₀ : lpNorm 1 c₀ < ∞ := (hS1 S hcS).trans_lt ENNReal.coe_lt_top
  have hc₀inf : lpNorm ∞ c₀ < ∞ := (lpNorm_top_le le_rfl c₀).trans_lt hc₀
  refine ⟨c₀, hc₀, ?_⟩
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  have hfinf : MemMod φ ∞ f :=
    (hC₃ 1 ∞ le_rfl le_top f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  obtain ⟨W⟩ := nonempty_wilsonSystem (d := d) hφ
  have huinf := (W.coeff_synthesisOp hφ hg hΓsep hc₀inf).1
  set u := synthesisOp g Γ c₀ with hu
  have key : ∀ y, modPairing φ f (tfShift y g) = modPairing φ u (tfShift y g) := by
    intro y
    have htest := isAmalgamTest_conj_stft hg y
    have hsum := fun (Λ' : Set (Phase d)) (hΛ' : IsRelativelySeparated Λ') (c' : Λ' → ℂ)
      (hc' : lpNorm ∞ c' < ∞) ↦ modPairing_synthesisOp_tfShift hφ hg hΛ' hc' y
    have h1 := hlim _ htest
    have h2 : ∀ n, ∑' a : ((fun a ↦ a + z (k n)) '' Λ), c (k n) a *
        conj (stft g (tfShift y g) a) = modPairing φ f (tfShift y g) := fun n ↦ by
      rw [← hsum _ (hrelS (k n)) _ ((lpNorm_top_le le_rfl _).trans_lt
        ((hcS (k n)).trans_lt ENNReal.coe_lt_top)), hcf]
    simp only [h2] at h1
    rw [hu, hsum Γ hΓsep c₀ hc₀inf]
    exact (tendsto_nhds_unique h1 tendsto_const_nhds).symm
  obtain ⟨hsub, -⟩ := modPairing_sub_left hfinf huinf (hg.tfShift 0)
  have h0 : f - u = 0 := eq_zero_of_modStft_eq_zero hφ hg hg0 hsub fun y ↦ by
    change modPairing φ (f - u) (tfShift y g) = 0
    rw [(modPairing_sub_left hfinf huinf (hg.tfShift y)).2, key, sub_self]
  exact (sub_eq_zero.1 h0).symm

/-- (vi) ⇒ (iii) of Theorem 5.1. -/
theorem isGaborPFrame_of_injOn (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f}) :
    IsGaborPFrame φ ∞ g Λ := by
  by_contra hfr
  have hex : ∀ n : ℕ, ∃ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f ∧ modNorm φ ∞ f = 1 ∧
      ∀ a : Λ, ‖modStft φ g f a‖ₑ ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    by_contra hn
    refine hfr ⟨(n : ℝ≥0∞)⁻¹, ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n), fun f hf ↦ ?_⟩
    by_cases h0 : modNorm φ ∞ f = 0
    · simp [h0]
    by_contra hlt
    rw [not_le] at hlt
    have htop : modNorm φ ∞ f ≠ ∞ := hf.ne
    set t : ℂ := (((modNorm φ ∞ f).toReal⁻¹ : ℝ) : ℂ) with ht
    have htn : ‖t‖ₑ = (modNorm φ ∞ f)⁻¹ := by
      rw [← ofReal_norm, ht, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
    have h1 : modNorm φ ∞ (t • f) = 1 := by
      rw [modNorm_smul, htn, ENNReal.inv_mul_cancel h0 htop]
    refine hn ⟨t • f, by rw [MemMod, h1]; exact ENNReal.one_lt_top, h1, fun a ↦ ?_⟩
    have h2 : ‖modStft φ g f a‖ₑ ≤ (n : ℝ≥0∞)⁻¹ * modNorm φ ∞ f :=
      (enorm_le_lpNorm_top (analysisOp φ g Λ f) a).trans hlt.le
    change ‖modPairing φ (t • f) _‖ₑ ≤ _
    rw [modPairing_smul_left, eNorm_mul, htn]
    refine (mul_le_mul_right h2 _).trans_eq ?_
    rw [mul_left_comm, ENNReal.inv_mul_cancel h0 htop, mul_one]
  choose f _ hf1 hfa using hex
  have hz : ∀ n, ∃ z, (2 : ℝ≥0∞)⁻¹ < ‖distStft φ (f n) z‖ₑ := by
    intro n
    by_contra hc
    push Not at hc
    have h1 := eLpNorm_top_le (continuous_distStft φ (f n)) hc
    have h2 : eLpNorm (distStft φ (f n)) ∞ volume = 1 := hf1 n
    rw [h2] at h1
    exact h1.not_gt (ENNReal.inv_lt_one.2 ENNReal.one_lt_two)
  choose z hz using hz
  set hs : ℕ → 𝓢'(Rd d, ℂ) := fun n ↦ distShift (-z n) (f n) with hhs
  have hs1 : ∀ n, modNorm φ ∞ (hs n) ≤ (1 : ℝ≥0) := fun n ↦ by
    rw [hhs, ENNReal.coe_one, modNorm_distShift, hf1]
  obtain ⟨k, h₀, hk, hh₀, hlim⟩ := exists_subseq_tendstoWeakStar hφ hs1
  obtain ⟨k', Γ, hk', -, hconv, hΓ⟩ := exists_subseq_weakConv_translate hΛ fun n ↦ z (k n)
  set m : ℕ → ℕ := fun n ↦ k (k' n)
  have hmono : StrictMono m := hk.comp hk'
  have hlim' : TendstoWeakStar φ (fun n ↦ hs (m n)) h₀ := fun v hv ↦
    (hlim v hv).comp hk'.tendsto_atTop
  have hh₀mem : MemMod φ ∞ h₀ := hh₀.trans_lt (by simp)
  have hnorm : ∀ (g' : Rd d → ℂ) (n : ℕ) (w : Phase d),
      ‖modStft φ g' (hs n) w‖ = ‖modStft φ g' (f n) (w + z n)‖ := fun g' n w ↦ by
    have := modStft_distShift (φ := φ) (f n) g' (-z n) w
    rw [sub_neg_eq_add] at this
    rw [hhs]
    dsimp only
    rw [this, norm_mul, Complex.norm_exp]
    simp
  have hne : h₀ ≠ 0 := by
    have hφf := isFeichtinger_schwartz φ
    have h1 := hlim'.tendsto_modStft hφ hφf (fun n ↦ hs1 (m n)) hh₀mem
      (tendsto_const_nhds (x := (0 : Phase d)))
    have h2 : ∀ n, (2 : ℝ)⁻¹ ≤ ‖modStft φ φ (hs (m n)) 0‖ := fun n ↦ by
      rw [hnorm, zero_add, modStft_schwartz hφ]
      have h3 := (hz (m n)).le
      rw [← ofReal_norm, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]] at h3
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h3
    have h4 := ge_of_tendsto' h1.norm h2
    intro h0
    have h5 : modStft φ φ h₀ 0 = 0 := by
      rw [h0]
      exact modPairing_zero_left _
    rw [h5, norm_zero] at h4
    norm_num at h4
  have hzero : ∀ γ : Γ, modStft φ g h₀ γ = 0 := by
    intro γ
    obtain ⟨x, hx, hxγ⟩ := hconv.exists_tendsto γ.property
    have h1 := (hlim'.tendsto_modStft hφ hg (fun n ↦ hs1 (m n)) hh₀mem hxγ).eNorm
    have h2 : ∀ᶠ n in atTop, ‖modStft φ g (hs (m n)) (x n)‖ₑ ≤ (n : ℝ≥0∞)⁻¹ := by
      filter_upwards [hx] with n hn
      obtain ⟨a, ha, hax⟩ := hn
      have h3 : x n + z (m n) = a := by
        rw [← hax]
        exact sub_add_cancel _ _
      rw [← ofReal_norm, hnorm, ofReal_norm, h3]
      refine (hfa (m n) ⟨a, ha⟩).trans (ENNReal.inv_le_inv.2 ?_)
      exact_mod_cast hmono.id_le n
    have h4 := le_of_tendsto_of_tendsto h1 ENNReal.tendsto_inv_nat_nhds_zero h2
    simpa using h4
  refine hne (h Γ hΓ hh₀mem (x₂ := 0) ?_ ?_)
  · simp [MemMod, modNorm, show distStft φ (0 : 𝓢'(Rd d, ℂ)) = 0 from
      funext fun _ ↦ by simp [distStft]]
  · funext γ
    change modStft φ g h₀ γ = modPairing φ 0 _
    rw [hzero, modPairing_zero_left]

/-- **Theorem 5.1.** Condition (ii) is stated twice, for some `p` and for all `p`. -/
theorem theorem5_1 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) :
    List.TFAE [
      IsGaborFrame g Λ,
      ∃ p : ℝ≥0∞, 1 ≤ p ∧ IsGaborPFrame φ p g Λ,
      ∀ p : ℝ≥0∞, 1 ≤ p → IsGaborPFrame φ p g Λ,
      IsGaborPFrame φ ∞ g Λ,
      ∀ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f → ∃ c : Λ → ℂ, lpNorm 1 c < ∞ ∧ synthesisOp g Λ c = f,
      ∀ Γ ∈ weakLimits Λ, IsGaborPFrame φ ∞ g Γ,
      ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f}] := by
  tfae_have 1 ↔ 2 := ⟨fun h ↦ ⟨2, by norm_num, (isGaborFrame_iff_two hφ hg hΛ).1 h⟩,
    fun ⟨p, hp, h⟩ ↦ (isGaborFrame_iff_two hφ hg hΛ).2
      (corollary3_3a hφ hg hΛ hp (by norm_num) h)⟩
  tfae_have 2 → 3 := fun ⟨p, hp, h⟩ q hq ↦ corollary3_3a hφ hg hΛ hp hq h
  tfae_have 3 → 4 := fun h ↦ h ∞ le_top
  tfae_have 4 → 2 := fun h ↦ ⟨∞, le_top, h⟩
  tfae_have 4 → 5 := fun h f hf ↦ by
    obtain ⟨C, hC⟩ := surjective_synthesisOp_of_isGaborPFrame hφ hg hΛ h
    obtain ⟨c, hc, h'⟩ := hC f hf
    exact ⟨c, hc.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf), h'⟩
  tfae_have 5 → 4 := isGaborPFrame_of_surjective_synthesisOp hφ hg hΛ
  tfae_have 4 → 6 := fun h Γ hΓ ↦ isGaborPFrame_of_mem_weakLimits hφ hg hΛ h hΓ
  tfae_have 6 → 7 := fun h Γ hΓ ↦ injOn_analysisOp_of_isGaborPFrame hφ hg (h Γ hΓ)
  tfae_have 7 → 4 := isGaborPFrame_of_injOn hφ hg hΛ
  tfae_finish

/-- **Theorem 1.3**, with the hypothesis that `Λ` is relatively separated. -/
theorem theorem1_3 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsRelativelySeparated Λ) :
    IsGaborFrame g Λ ↔ ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f} := by
  exact (theorem5_1 hφ hg hΛ).out 1 7

/-- The hypothesis that `Λ` is relatively separated is necessary in Theorem 1.3: for `Λ = ℝ^{2d}`
the analysis operators of all the weak limits are one-to-one, but `G(g, Λ)` is not a frame. -/
theorem theorem1_3_counterexample (hd : 1 ≤ d) (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) :
    (∀ Γ ∈ weakLimits (univ : Set (Phase d)), InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f}) ∧
      ¬ IsGaborFrame g univ := by
  constructor
  · rintro Γ ⟨z, hz⟩ f₁ hf₁ f₂ hf₂ heq
    have huniv : ∀ n, (fun a ↦ a + z n) '' (univ : Set (Phase d)) = univ := fun n ↦
      image_univ_of_surjective (Equiv.addRight (z n)).surjective
    have hdense : Dense Γ := by
      refine Metric.dense_iff.2 fun x ε hε ↦ ?_
      obtain ⟨n₀, hn₀⟩ := lemma4_1.1 hz (‖x‖ + 1) ε (by positivity) hε
      have h1 := (hn₀ n₀ le_rfl).2
      rw [huniv, univ_inter] at h1
      obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1
        (h1 (show x ∈ ball (0 : Phase d) (‖x‖ + 1) by simp))
      exact ⟨y, by rwa [mem_ball, dist_comm], hy⟩
    obtain ⟨hsub, -⟩ := modPairing_sub_left hf₁ hf₂ (hg.tfShift 0)
    have hsubz : ∀ y, modStft φ g (f₁ - f₂) y = modStft φ g f₁ y - modStft φ g f₂ y := fun y ↦
      (modPairing_sub_left hf₁ hf₂ (hg.tfShift y)).2
    have h2 : modStft φ g (f₁ - f₂) = fun _ ↦ 0 :=
      Continuous.ext_on hdense (continuous_modStft hsub hg) continuous_const fun y hy ↦ by
        rw [hsubz, sub_eq_zero]
        exact congrFun heq ⟨y, hy⟩
    exact sub_eq_zero.1 (eq_zero_of_modStft_eq_zero hφ hg hg0 hsub (congrFun h2))
  · intro h
    have h1 := (lemma2_2a hg.1 h).1
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hinf : (ball (0 : Phase d) 1).Infinite := fun hfin ↦
      (measure_ball_pos volume (0 : Phase d) one_pos).ne' (hfin.measure_zero volume)
    have h2 : (univ ∩ ball (0 : Phase d) 1).encard ≤ rel (univ : Set (Phase d)) :=
      le_iSup (fun x : Phase d ↦ (univ ∩ ball x 1).encard) 0
    rw [univ_inter, hinf.encard_eq] at h2
    exact absurd (h2.trans_lt h1) (lt_irrefl _)

/-- **Remark 5.2.** For a lattice the condition concerns only the lattice itself. -/
theorem remark5_2 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) (L : Submodule ℤ (Phase d))
    [DiscreteTopology L] [IsZLattice ℝ L] :
    IsGaborFrame g (L : Set (Phase d)) ↔
      InjOn (analysisOp φ g (L : Set (Phase d))) {f | MemMod φ ∞ f} := by
  have hΛ : IsRelativelySeparated (L : Set (Phase d)) :=
    (isSeparated_lattice L).isRelativelySeparated
  rw [theorem1_3 hφ hg hΛ]
  refine ⟨fun h ↦ h _ (self_mem_weakLimits _), fun h Γ hΓ ↦ ?_⟩
  rw [weakLimits_lattice] at hΓ
  obtain ⟨z, rfl⟩ := hΓ
  intro f₁ hf₁ f₂ hf₂ heq
  have hmem : ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f → MemMod φ ∞ (distShift (-z) f) := fun f hf ↦ by
    rwa [MemMod, modNorm_distShift]
  have h1 : distShift (-z) f₁ = distShift (-z) f₂ := by
    refine h (hmem f₁ hf₁) (hmem f₂ hf₂) (funext fun a ↦ ?_)
    have h2 : modStft φ g f₁ (a + z) = modStft φ g f₂ (a + z) :=
      congrFun heq ⟨a + z, a, a.property, rfl⟩
    change modStft φ g _ (a : Phase d) = modStft φ g _ (a : Phase d)
    rw [modStft_distShift_neg, modStft_distShift_neg, h2]
  have h3 := congrArg (distShift z) h1
  rw [distShift_distShift_neg, distShift_distShift_neg] at h3
  exact smul_right_injective _ (Complex.exp_ne_zero _) h3

/-- **Corollary 5.3**, with the corrected modulus of continuity. -/
theorem corollary5_3 {g : Rd d → ℂ} (hg : IsFeichtinger g) (hg2 : eLpNorm g 2 = 1) {δ : ℝ}
    (hδ : 0 < δ) (hω : modulusM1 g δ < 1) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (hρ : hole Λ ≤ ENNReal.ofReal δ) : IsGaborFrame g Λ := by
  obtain ⟨φ, hφ, -⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hg0 : ¬ g =ᵐ[volume] 0 := fun h0 ↦ by
    rw [eLpNorm_congr_ae h0, eLpNorm_zero] at hg2
    exact zero_ne_one hg2
  by_contra hfr
  have h7 : ¬ ∀ Γ ∈ weakLimits Λ, InjOn (analysisOp φ g Γ) {f | MemMod φ ∞ f} := fun h ↦
    hfr ((theorem1_3 hφ hg hΛ).2 h)
  push Not at h7
  obtain ⟨Γ, hΓ, h7⟩ := h7
  obtain ⟨f₁, hf₁, f₂, hf₂, heq, hne⟩ : ∃ f₁, MemMod φ ∞ f₁ ∧ ∃ f₂, MemMod φ ∞ f₂ ∧
      analysisOp φ g Γ f₁ = analysisOp φ g Γ f₂ ∧ f₁ ≠ f₂ := by
    simpa [InjOn] using h7
  set f := f₁ - f₂
  have hf : MemMod φ ∞ f := (modPairing_sub_left hf₁ hf₂ (hg.tfShift 0)).1
  have hvan : ∀ γ ∈ Γ, modStft φ g f γ = 0 := fun γ hγ ↦ by
    change modPairing φ (f₁ - f₂) (tfShift γ g) = 0
    rw [(modPairing_sub_left hf₁ hf₂ (hg.tfShift γ)).2, sub_eq_zero]
    exact congrFun heq ⟨γ, hγ⟩
  have hf0 : f ≠ 0 := sub_ne_zero.2 hne
  have hρΓ : hole Γ ≤ ENNReal.ofReal δ := (hole_le_of_mem_weakLimits hΓ).trans hρ
  have hΓrel : IsRelativelySeparated Γ := (rel_le_of_mem_weakLimits hΓ).trans_lt hΛ
  have hΓc : IsClosed Γ := hΓrel.isClosed
  have hnear := exists_mem_norm_sub_le_of_hole_le hδ hρΓ hΓc
  obtain ⟨C, -, hC⟩ := exists_eLpNorm_modStft_equiv hφ hg hg0
  have hcont := continuous_modStft hf hg
  set M := eLpNorm (modStft φ g f) ∞ with hM
  have hMtop : M ≠ ∞ :=
    ((hC ∞ le_top f hf).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)).ne
  have hM0 : M ≠ 0 := fun h0 ↦ by
    refine hf0 (eq_zero_of_modStft_eq_zero hφ hg hg0 hf fun z ↦ ?_)
    have h1 := enorm_le_eLpNorm_top hcont z
    rw [← hM, h0] at h1
    simpa using h1
  set ω := modulusM1 g δ
  obtain ⟨z, hz⟩ : ∃ z, ω * M < ‖modStft φ g f z‖ₑ := by
    by_contra hc
    push Not at hc
    have h1 : M ≤ ω * M := eLpNorm_top_le hcont hc
    have h2 := ENNReal.mul_lt_mul_left hM0 hMtop hω
    rw [one_mul] at h2
    exact h1.not_gt h2
  obtain ⟨γ, hγ, hγz⟩ := hnear z
  set u : Phase d := γ - z with hu
  set h : Rd d → ℂ := tfShift z g - tfShift z (tfShift u g) with hh
  have hF2 : IsFeichtinger (tfShift z (tfShift u g)) := (hg.tfShift u).tfShift z
  have hneg : -tfShift z (tfShift u g) = (-1 : ℂ) • tfShift z (tfShift u g) := by
    rw [neg_one_smul]
  have hhF : IsFeichtinger h := by
    rw [hh, sub_eq_add_neg, hneg]
    exact (hg.tfShift z).add (hF2.const_smul _)
  have h1 : modPairing φ f (tfShift z (tfShift u g)) = 0 := by
    have h2 : z + u = γ := by rw [hu]; abel
    rw [tfShift_tfShift, h2, modPairing_smul_right]
    exact mul_eq_zero_of_right _ (hvan γ hγ)
  have h3 : modStft φ g f z = modPairing φ f h := by
    have h4 : tfShift z g = h + tfShift z (tfShift u g) := (sub_add_cancel _ _).symm
    change modPairing φ f (tfShift z g) = _
    rw [h4, modPairing_add_right hf hhF hF2, h1, add_zero]
  have hVh : eLpNorm (stft g h) 1 ≤ ω := eLpNorm_stft_shift_sub_le hg z u hγz hhF.1
  have hone := integral_norm_sq_eq_one hg.1 hg2
  have h19 := modPairing_mul_eq_integral hφ hf hg hhF
  rw [hone, Complex.ofReal_one, mul_one] at h19
  have hfinal : ‖modStft φ g f z‖ₑ ≤ M * ω := by
    rw [h3, h19]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    have hm : AEMeasurable fun w ↦ ‖stft g h w‖ₑ :=
      (continuous_stft hg.1 hhF.1).eNorm.aemeasurable
    calc ∫⁻ w, ‖modStft φ g f w * conj (stft g h w)‖ₑ
        ≤ ∫⁻ w, M * ‖stft g h w‖ₑ := by
          refine lintegral_mono fun w ↦ ?_
          rw [eNorm_mul, RCLike.eNorm_conj]
          exact mul_le_mul_left (enorm_le_eLpNorm_top hcont w) _
      _ = M * eLpNorm (stft g h) 1 := by
          rw [lintegral_const_mul'' _ hm, eLpNorm_one_eq_lintegral_eNorm
            (continuous_stft hg.1 hhF.1).aestronglyMeasurable]
      _ ≤ M * ω := mul_le_mul_right hVh _
  rw [mul_comm] at hfinal
  exact hz.not_ge hfinal

end GaborDeformation
