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
# Characterization of Gabor Riesz sequences without inequalities (Section 5.2)

Lemma 5.6 and Theorem 5.4.

## Implementation notes

* The proofs follow `blueprint/F_characterizations.md`. The Wilson matrix `⟨w_γ, π(a) g⟩` is in
  `GaborDeformation.WilsonMatrix`.
* In (iv) ⇒ (v) the lower bound is obtained directly from the interpolating functions, which is
  shorter than the argument of the paper.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-- A uniform separation gives a uniform bound of the relative separation. -/
private theorem exists_forall_rel_le {Λ : ℕ → Set (Phase d)} (hΛ : 0 < ⨅ n, sep (Λ n)) :
    ∃ N : ℕ, ∀ n, rel (Λ n) ≤ N := by
  obtain ⟨C, hC⟩ := exists_rel_le_sep (Phase d)
  set B : ℝ≥0∞ := C * max 1 (⨅ n, sep (Λ n))⁻¹ ^ Module.finrank ℝ (Phase d)
  have hB : B < ∞ := ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top
    (max_lt ENNReal.one_lt_top (ENNReal.inv_lt_top.2 hΛ)))
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hB.ne
  refine ⟨N, fun n ↦ ?_⟩
  have h1 : (rel (Λ n) : ℝ≥0∞) ≤ N := by
    refine (hC (Λ n)).trans (le_trans ?_ hN.le)
    change _ ≤ (C : ℝ≥0∞) * max 1 (⨅ n, sep (Λ n))⁻¹ ^ Module.finrank ℝ (Phase d)
    gcongr
    exact iInf_le _ n
  exact_mod_cast h1

/-- Sequences with different limits are eventually different. -/
private theorem eventually_ne_of_tendsto {u v : ℕ → Phase d} {x y : Phase d}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) (h : x ≠ y) :
    ∀ᶠ n in atTop, u n ≠ v n :=
  (hu.prodMk_nhds hv).eventually (isClosed_diagonal.isOpen_compl.mem_nhds h)

/-- The separation does not decrease in a weak limit. -/
private theorem le_sep_of_weakConv {Λ : ℕ → Set (Phase d)} {Γ : Set (Phase d)}
    (h : WeakConv Λ Γ) {δ : ℝ≥0∞} (hδ : ∀ n, δ ≤ sep (Λ n)) : δ ≤ sep Γ := by
  refine le_iInf₂ fun x hx ↦ le_iInf₂ fun y hy ↦ le_iInf fun hxy ↦ ?_
  obtain ⟨u, hu, hux⟩ := (weakConv_iff.1 h).exists_tendsto hx
  obtain ⟨v, hv, hvy⟩ := (weakConv_iff.1 h).exists_tendsto hy
  refine ge_of_tendsto (hux.edist hvy) ?_
  filter_upwards [hu, hv, eventually_ne_of_tendsto hux hvy hxy] with n hun hvn hne
  exact (hδ n).trans (iInf₂_le_of_le (u n) hun (iInf₂_le_of_le (v n) hvn
    (iInf_le (fun _ : u n ≠ v n ↦ edist (u n) (v n)) hne)))

/-- A test function that evaluates a sequence on a uniformly separated set at `0`. -/
private theorem exists_amalgamTest_eval_zero {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ϕ : Phase d → ℂ, IsAmalgamTest ϕ ∧ ∀ Λ : Set (Phase d), δ ≤ sep Λ →
      ∀ (h0 : (0 : Phase d) ∈ Λ) (c : Λ → ℂ), ‖∑' b : Λ, c b * ϕ b‖ = ‖c ⟨0, h0⟩‖ := by
  set r : ℝ := (min δ 1).toReal
  have htop : min δ 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hr0 : 0 < r := ENNReal.toReal_pos (lt_min hδ one_pos).ne' htop
  have hc : Continuous fun t : Phase d ↦ (Loc.hat r t : ℂ) :=
    Complex.continuous_ofReal.comp (Loc.continuous_hat r)
  have hsupp : HasCompactSupport fun t : Phase d ↦ (Loc.hat r t : ℂ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Phase d) r) fun t ht ↦ ?_
    rw [Complex.ofReal_eq_zero]
    by_contra h
    exact ht (mem_closedBall_zero_iff.2 (Loc.norm_lt_of_hat_ne_zero hr0 h).le)
  refine ⟨_, isAmalgamTest_of_hasCompactSupport hc hsupp, fun Λ hΛ h0 c ↦ ?_⟩
  rw [tsum_eq_single (⟨0, h0⟩ : Λ)]
  · simp [Loc.hat_zero]
  intro b hb
  have hb0 : (b : Phase d) ≠ 0 := fun h ↦ hb (Subtype.ext h)
  have h1 : δ ≤ edist (b : Phase d) 0 := hΛ.trans
    (iInf₂_le_of_le (b : Phase d) b.property (iInf₂_le_of_le 0 h0 (iInf_le _ hb0)))
  have h2 : r ≤ ‖(b : Phase d)‖ := by
    have h3 := (min_le_left δ 1).trans h1
    rw [edist_zero_right, ← ofReal_norm] at h3
    exact ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) h3
  have h4 : Loc.hat r (b : Phase d) = 0 := by
    by_contra h
    exact (Loc.norm_lt_of_hat_ne_zero hr0 h).not_ge h2
  simp [h4]

/-- The synthesis of the zero sequence. -/
private theorem synthesisOp_zero (g : Rd d → ℂ) (Λ : Set (Phase d)) :
    synthesisOp g Λ 0 = 0 :=
  IsSynthesis.eq_synthesis fun ψ ↦ by simp [hasSum_zero]

/-- The synthesis with a window that is `0` is `0`. -/
private theorem synthesisOp_eq_zero_of_window {g : Rd d → ℂ} (hg : g =ᵐ[volume] 0)
    (Λ : Set (Phase d)) (c : Λ → ℂ) : synthesisOp g Λ c = 0 := by
  refine IsSynthesis.eq_synthesis fun ψ ↦ ?_
  have h : ∀ a : Λ, c a * ∫ t, tfShift (a : Phase d) g t * ψ t = 0 := fun a ↦ by
    have h0 : tfShift (a : Phase d) g =ᵐ[volume] 0 := by
      refine (tfShift_congr hg _).trans (Eventually.of_forall fun t ↦ ?_)
      simp [tfShift]
    rw [integral_eq_zero_of_ae (h0.mono fun t ht ↦ by simp [ht]), mul_zero]
  simp [h, hasSum_zero]

/-- The synthesis of bounded coefficients is in `M^∞`. -/
private theorem memMod_synthesisOp (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞) :
    MemMod φ ∞ (synthesisOp g Λ c) := by
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  obtain ⟨C, hC⟩ := exists_modNorm_synthesis_le hφ hF.norm_lt_top N Unit
  exact (hC hF ∞ le_top c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)

/-- If the norm of `M^∞` tends to `0`, then so do the pairings with a function of `M¹`. -/
private theorem tendsto_modPairing_zero (hφ : φ ≠ 0) {h : Rd d → ℂ} (hh : IsFeichtinger h)
    {f : ℕ → 𝓢'(Rd d, ℂ)} (hf : Tendsto (fun n ↦ modNorm φ ∞ (f n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ modPairing φ (f n) h) atTop (𝓝 0) := by
  have hI0 : ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2) ≠ 0 := by
    simpa using integral_norm_sq_schwartz_pos hφ
  have hfin : eLpNorm (stft φ h) 1 ≠ ∞ :=
    (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hh.1).1 hh)).eLpNorm_lt_top.ne
  have h1 : Tendsto (fun n ↦ modNorm φ ∞ (f n) * eLpNorm (stft φ h) 1 /
      ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.div_const (ENNReal.Tendsto.mul_const hf (Or.inr hfin))
      (b := ENNReal.ofReal (∫ t, ‖φ t‖ ^ 2)) (Or.inr hI0)
    simpa using h2
  have h3 : Tendsto (fun n ↦ ‖modPairing φ (f n) h‖ₑ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
      fun n ↦ ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hI0) (Or.inl ENNReal.ofReal_ne_top)]
    exact enorm_modPairing_mul_le (f n) hh.1
  exact tendsto_zero_iff_eNorm_tendsto_zero.2 h3

/-- A Riesz bound for a nonempty set excludes the window `0`. -/
private theorem not_ae_eq_zero_of_isGaborPRiesz {g : Rd d → ℂ} {Λ : Set (Phase d)}
    (h : IsGaborPRiesz φ ∞ g Λ) (a : Λ) : ¬ g =ᵐ[volume] 0 := by
  intro h0
  obtain ⟨A, hA, hlow⟩ := h
  have h1 : lpNorm ∞ (fun _ : Λ ↦ (1 : ℂ)) = 1 := by
    have : Nonempty Λ := ⟨a⟩
    simp [lpNorm]
  have h2 := hlow (fun _ ↦ 1) (h1.trans_lt ENNReal.one_lt_top)
  have h3 : synthesis (fun a : Λ ↦ tfShift (a : Phase d) g) (fun _ ↦ 1) = 0 :=
    synthesisOp_eq_zero_of_window h0 Λ _
  have h4 : distStft φ (0 : 𝓢'(Rd d, ℂ)) = 0 := funext fun _ ↦ by simp [distStft]
  rw [h1, h3, mul_one, modNorm, h4, eLpNorm_zero, nonpos_iff_eq_zero] at h2
  exact hA.ne' h2

/-- A Riesz bound implies that the synthesis operator is one-to-one. -/
private theorem injOn_synthesisOp_of_isGaborPRiesz (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : IsGaborPRiesz φ ∞ g Λ) : InjOn (synthesisOp g Λ) {c | lpNorm ∞ c < ∞} := by
  obtain ⟨A, hA, hlow⟩ := h
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  intro c₁ hc₁ c₂ hc₂ heq
  have hsub : lpNorm ∞ (c₁ - c₂) < ∞ := by
    refine (lpNorm_top_le_iff.2 fun i ↦ ?_).trans_lt (ENNReal.add_lt_top.2 ⟨hc₁, hc₂⟩)
    exact eNorm_sub_le.trans (add_le_add (enorm_le_lpNorm_top _ i) (enorm_le_lpNorm_top _ i))
  have h1 := hlow _ hsub
  have h2 : synthesis (fun a : Λ ↦ tfShift (a : Phase d) g) (c₁ - c₂) = 0 := by
    rw [hF.synthesis_sub hφ hc₁ hc₂]
    exact sub_eq_zero.2 heq
  have h3 : distStft φ (0 : 𝓢'(Rd d, ℂ)) = 0 := funext fun _ ↦ by simp [distStft]
  rw [h2, modNorm, h3, eLpNorm_zero, nonpos_iff_eq_zero, mul_eq_zero] at h1
  have h4 := h1.resolve_left hA.ne'
  funext i
  have h5 := (enorm_le_lpNorm_top (c₁ - c₂) i).trans h4.le
  rw [nonpos_iff_eq_zero, eNorm_eq_zero, Pi.sub_apply, sub_eq_zero] at h5
  exact h5

/-- (iv) of Theorem 5.4 moved to a translate of `Λ`, for the indicator of a point. -/
private theorem exists_dual_translate {g : Rd d → ℂ} {Λ : Set (Phase d)} {C : ℝ≥0}
    (hC : ∀ c : Λ → ℂ, lpNorm 1 c < ∞ →
      ∃ f : 𝓢'(Rd d, ℂ), modNorm φ 1 f ≤ C * lpNorm 1 c ∧ analysisOp φ g Λ f = c)
    {z x : Phase d} (hx : x ∈ (fun a ↦ a + z) '' Λ) :
    ∃ u : 𝓢'(Rd d, ℂ), modNorm φ 1 u ≤ C ∧ modStft φ g u x = 1 ∧
      ∀ y ∈ (fun a ↦ a + z) '' Λ, y ≠ x → modStft φ g u y = 0 := by
  classical
  obtain ⟨a, ha, rfl⟩ := hx
  set c : Λ → ℂ := Pi.single ⟨a, ha⟩ 1 with hc
  have hc1 : lpNorm 1 c = 1 := by
    have h1 : ∀ b : Λ, b ≠ ⟨a, ha⟩ → ‖c b‖ₑ = 0 := fun b hb ↦ by simp [hc, hb]
    simp only [lpNorm, ENNReal.one_ne_top, ite_false, ENNReal.toReal_one, ENNReal.rpow_one,
      div_one]
    rw [tsum_eq_single _ h1]
    simp [hc]
  obtain ⟨f, hf, hfc⟩ := hC c (hc1.trans_lt ENNReal.one_lt_top)
  rw [hc1, mul_one] at hf
  have hval : ∀ b : Λ, modStft φ g f b = c b := fun b ↦ congrFun hfc b
  set θ : ℂ := Complex.exp (-(2 * Real.pi * Complex.I * (⟪(a + z - z).freq, z.pos⟫ : ℝ))) with hθ
  have hθ0 : θ ≠ 0 := Complex.exp_ne_zero _
  have hθ1 : ‖θ‖ = 1 := by
    rw [hθ, Complex.norm_exp]
    simp
  have hsmul : ∀ y, modStft φ g (θ⁻¹ • distShift z f) y =
      θ⁻¹ * modStft φ g (distShift z f) y := fun y ↦ modPairing_smul_left _ _ _
  refine ⟨θ⁻¹ • distShift z f, ?_, ?_, ?_⟩
  · have h1 : ‖θ⁻¹‖ₑ = 1 := by rw [← ofReal_norm, norm_inv, hθ1, inv_one, ENNReal.ofReal_one]
    rwa [modNorm_smul, modNorm_distShift, h1, one_mul]
  · have h1 : modStft φ g f (a + z - z) = 1 := by
      rw [add_sub_cancel_right]
      exact (hval ⟨a, ha⟩).trans (by simp [hc])
    rw [hsmul, modStft_distShift, ← hθ, h1, mul_one, inv_mul_cancel₀ hθ0]
  · rintro y ⟨b, hb, rfl⟩ hne
    have hba : (⟨b, hb⟩ : Λ) ≠ ⟨a, ha⟩ := fun h ↦
      hne (congrArg (fun y : Λ ↦ (y : Phase d) + z) h)
    have h1 : modStft φ g f (b + z - z) = 0 := by
      rw [add_sub_cancel_right]
      exact (hval ⟨b, hb⟩).trans (by simp [hc, hba])
    rw [hsmul, modStft_distShift, h1, mul_zero, mul_zero]

/-- `V_g u` of a distribution represented by a function of `L²`. -/
private theorem modStft_eq_integral (hφ : φ ≠ 0) {u : 𝓢'(Rd d, ℂ)} {k g : Rd d → ℂ}
    (hu : IsRepresentedBy u k) (hk : MemLp k 2) (hg : IsFeichtinger g) (y : Phase d) :
    modStft φ g u y = ∫ t, k t * conj (tfShift y g t) :=
  hu.modPairing_eq hφ hk (hg.tfShift y).1

/-- The norm of `M¹` of a represented distribution. -/
private theorem modNorm_one_eq {u : 𝓢'(Rd d, ℂ)} {k : Rd d → ℂ} (hu : IsRepresentedBy u k) :
    modNorm φ 1 u = eLpNorm (stft φ k) 1 := by
  have h : distStft φ u = stft φ k := funext hu.distStft_eq
  rw [modNorm, h]

/-- The pairing of a synthesis with a function that interpolates a point of the set. -/
private theorem modPairing_synthesisOp_eq_apply (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Γ : Set (Phase d)} (hΓ : IsRelativelySeparated Γ) {c : Γ → ℂ}
    (hc : lpNorm ∞ c < ∞) {u : 𝓢'(Rd d, ℂ)} {k : Rd d → ℂ}
    (hk : IsFeichtinger k ∧ IsRepresentedBy u k) (lam : Γ)
    (h1 : ∫ t, k t * conj (tfShift (lam : Phase d) g t) = 1)
    (h0 : ∀ γ : Γ, γ ≠ lam → ∫ t, k t * conj (tfShift (γ : Phase d) g t) = 0) :
    modPairing φ (synthesisOp g Γ c) k = c lam := by
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΓ
  have hconj : ∀ γ : Γ, ∫ t, tfShift (γ : Phase d) g t * conj (k t) =
      conj (∫ t, k t * conj (tfShift (γ : Phase d) g t)) := fun γ ↦ by
    rw [← integral_conj]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])
  change modPairing φ (synthesis _ c) _ = _
  rw [← (hF.hasSum_modPairing hφ hc hk.1).tsum_eq, tsum_eq_single lam]
  · rw [hconj, h1, map_one, mul_one]
  · intro γ hγ
    rw [hconj, h0 γ hγ, map_zero, mul_zero]

/-- The interpolating distributions of a weak limit set: for `λ ∈ Γ` there is `u ∈ M¹` with a
uniform bound, `V_g u(λ) = 1` and `V_g u = 0` on the other points of `Γ`. -/
private theorem exists_dual_of_mem_weakLimit (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (hg0 : ¬ g =ᵐ[volume] 0) {Λ : Set (Phase d)} {C : ℝ≥0}
    (hC : ∀ c : Λ → ℂ, lpNorm 1 c < ∞ →
      ∃ f : 𝓢'(Rd d, ℂ), modNorm φ 1 f ≤ C * lpNorm 1 c ∧ analysisOp φ g Λ f = c)
    {Γ : Set (Phase d)} (hΓ : Γ ∈ weakLimits Λ) {lam : Phase d} (hlam : lam ∈ Γ) :
    ∃ (u : 𝓢'(Rd d, ℂ)) (k : Rd d → ℂ), (MemMod φ 1 u ∧ modNorm φ 1 u ≤ C) ∧
      (IsFeichtinger k ∧ IsRepresentedBy u k) ∧ modStft φ g u lam = 1 ∧
      ∀ γ ∈ Γ, γ ≠ lam → modStft φ g u γ = 0 := by
  obtain ⟨z, hz⟩ := hΓ
  obtain ⟨x, hx, hxlam⟩ := (weakConv_iff.1 hz).exists_tendsto hlam
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hx
  have hex : ∀ n, ∃ u : 𝓢'(Rd d, ℂ), modNorm φ 1 u ≤ C ∧ modStft φ g u (x (n + n₀)) = 1 ∧
      ∀ y ∈ (fun a ↦ a + z (n + n₀)) '' Λ, y ≠ x (n + n₀) → modStft φ g u y = 0 := by
    intro n
    exact exists_dual_translate hC (hn₀ _ (Nat.le_add_left _ _))
  choose u huC hu1 hu0 using hex
  obtain ⟨k, u₀, hk, hu₀C, hlim⟩ := exists_subseq_tendstoWeakStarOne hφ huC
  have hu₀1 : MemMod φ 1 u₀ := hu₀C.trans_lt ENNReal.coe_lt_top
  have hunif := (lemma2_1c hφ hg hg0 (fun n ↦ huC (k n)) hu₀1).1 hlim
  obtain ⟨v, hv, hvu⟩ := (memMod_one_iff hφ u₀).1 hu₀1
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  have hcont : Continuous (modStft φ g u₀) := continuous_modStft
    ((hC₃ 1 ∞ le_rfl le_top u₀).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hu₀1)) hg
  have hmono : Tendsto (fun n ↦ k n + n₀) atTop atTop :=
    (tendsto_add_atTop_nat n₀).comp hk.tendsto_atTop
  have hval : ∀ (y : ℕ → Phase d) (y₀ : Phase d), Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun n ↦ modStft φ g (u (k n)) (y n)) atTop (𝓝 (modStft φ g u₀ y₀)) := by
    intro y y₀ hy
    have hK := hunif _ hy.isCompact_insert_range
    refine hK.tendsto_comp hcont.continuousWithinAt
      (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall fun n ↦ ?_⟩)
    exact mem_insert_of_mem _ (mem_range_self n)
  refine ⟨u₀, v, ⟨hu₀1, hu₀C⟩, ⟨hv, hvu⟩, ?_, fun γ hγ hne ↦ ?_⟩
  · have h1 := hval _ _ (hxlam.comp hmono)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (hu1 (k n)).symm
  obtain ⟨y, hy, hyγ⟩ := (weakConv_iff.1 hz).exists_tendsto hγ
  have h1 := hval _ _ (hyγ.comp hmono)
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
  filter_upwards [hmono.eventually hy, hmono.eventually (eventually_ne_of_tendsto hyγ hxlam hne)]
    with n hn hne'
  exact (hu0 (k n) _ hn hne').symm

/-- **Lemma 5.6.** -/
theorem lemma5_6 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : ℕ → Set (Phase d)}
    (hΛ : 0 < ⨅ n, sep (Λ n)) {c : (n : ℕ) → Λ n → ℂ} (hc : ∀ n, lpNorm ∞ (c n) = 1)
    (h : Tendsto (fun n ↦ modNorm φ ∞ (synthesisOp g (Λ n) (c n))) atTop (𝓝 0)) :
    ∃ (k : ℕ → ℕ) (a : (j : ℕ) → Λ (k j)) (Γ : Set (Phase d)) (c₀ : Γ → ℂ), StrictMono k ∧
      IsSeparated Γ ∧ WeakConv (fun j ↦ (fun b ↦ b - (a j : Phase d)) '' Λ (k j)) Γ ∧
      c₀ ≠ 0 ∧ lpNorm ∞ c₀ < ∞ ∧ synthesisOp g Γ c₀ = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_rel_le hΛ
  have hrelS : ∀ n, IsRelativelySeparated (Λ n) := fun n ↦
    (hN n).trans_lt (ENat.natCast_lt_top N)
  have hex : ∀ n, ∃ a : Λ n, (2 : ℝ≥0∞)⁻¹ < ‖c n a‖ₑ := by
    intro n
    have h1 : (2 : ℝ≥0∞)⁻¹ < lpNorm ∞ (c n) := by
      rw [hc n]
      exact ENNReal.inv_lt_one.2 ENNReal.one_lt_two
    rw [lpNorm, ite_eq_left rfl] at h1
    exact lt_iSup_iff.1 h1
  choose a ha using hex
  set Λ' : ℕ → Set (Phase d) := fun n ↦ (fun b ↦ b + -(a n : Phase d)) '' Λ n with hΛ'
  have hN' : ∀ n, rel (Λ' n) ≤ N := fun n ↦ (rel_image_add_right _ _).trans_le (hN n)
  have hrelS' : ∀ n, IsRelativelySeparated (Λ' n) := fun n ↦
    (hN' n).trans_lt (ENat.natCast_lt_top N)
  set c' : (n : ℕ) → Λ' n → ℂ := fun n ↦ twist (-(a n : Phase d)) (c n) with hc'def
  have hc'1 : ∀ n, lpNorm ∞ (c' n) = 1 := fun n ↦ (lpNorm_twist _ _ _).trans (hc n)
  obtain ⟨k₁, Γ, hk₁, hΓrel, hconv⟩ := lemma4_5b (Λ := Λ')
    ((limsup_le_of_le (h := Eventually.of_forall hN')).trans_lt (ENat.natCast_lt_top N))
  obtain ⟨k₂, c₀, hk₂, hc₀, hlim, -⟩ := exists_subseq_tendsto_discrete (M := 1)
    (Λ := fun n ↦ Λ' (k₁ n)) hconv (fun n ↦ hN' (k₁ n)) (c := fun n ↦ c' (k₁ n))
    fun n ↦ (hc'1 _).le
  set k : ℕ → ℕ := fun n ↦ k₁ (k₂ n)
  have hkmono : StrictMono k := hk₁.comp hk₂
  have hconvk : WeakConv (fun j ↦ Λ' (k j)) Γ := hconv.subseq hk₂
  have himage : (fun j ↦ (fun b ↦ b - (a (k j) : Phase d)) '' Λ (k j)) = fun j ↦ Λ' (k j) := by
    simp only [hΛ', sub_eq_add_neg]
  have hΓsep : IsSeparated Γ := by
    refine hΛ.trans_le (le_sep_of_weakConv hconvk fun j ↦ ?_)
    rw [hΛ']
    exact (iInf_le _ (k j)).trans_eq (sep_image_add_right _ _).symm
  have hne : c₀ ≠ 0 := by
    have hc'half : ∀ n (h0 : (0 : Phase d) ∈ Λ' n), (2 : ℝ)⁻¹ ≤ ‖c' n ⟨0, h0⟩‖ := by
      intro n h0
      have h1 : ‖c' n ⟨0, h0⟩‖ = ‖c n (a n)‖ := by
        simp only [hc'def, twist, norm_mul, Complex.norm_exp]
        have : (⟨0 - -(a n : Phase d), by simp⟩ : Λ n) = a n := Subtype.ext (by simp)
        simp
      have h2 := (ha n).le
      rw [← ofReal_norm, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]] at h2
      rw [h1]
      exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).1 h2
    have h0mem : ∀ n, (0 : Phase d) ∈ Λ' n := fun n ↦ ⟨a n, (a n).property, add_neg_cancel _⟩
    have hsepΛ' : ∀ n, (⨅ m, sep (Λ m)) ≤ sep (Λ' n) := fun n ↦
      (iInf_le _ n).trans_eq (sep_image_add_right _ _).symm
    obtain ⟨ϕ, hϕ, hϕsum⟩ := exists_amalgamTest_eval_zero (d := d) hΛ
    have h1 := hlim ϕ hϕ
    have h2 : (2 : ℝ)⁻¹ ≤ ‖∑' b : Γ, c₀ b * ϕ b‖ := by
      refine ge_of_tendsto' h1.norm fun n ↦ ?_
      rw [hϕsum _ (hsepΛ' (k n)) (h0mem (k n)) (c' (k n))]
      exact hc'half (k n) (h0mem (k n))
    intro h0
    simp [h0] at h2
    linarith
  refine ⟨k, fun j ↦ a (k j), Γ, c₀, hkmono, hΓsep, himage ▸ hconvk, hne, hc₀, ?_⟩
  have hΓrel' : IsRelativelySeparated Γ := hΓrel
  by_cases hg0 : g =ᵐ[volume] 0
  · exact synthesisOp_eq_zero_of_window hg0 Γ c₀
  have huinf := (memMod_synthesisOp hφ hg hΓrel' hc₀)
  refine eq_zero_of_modStft_eq_zero hφ hg hg0 huinf fun y ↦ ?_
  change modPairing φ _ (tfShift y g) = 0
  rw [modPairing_synthesisOp_tfShift hφ hg hΓrel' hc₀]
  have h1 := hlim _ (isAmalgamTest_conj_stft hg y)
  refine tendsto_nhds_unique h1 ?_
  have h2 : ∀ n, ∑' b : Λ' (k n), c' (k n) b * conj (stft g (tfShift y g) b) =
      modPairing φ (synthesisOp g (Λ' (k n)) (c' (k n))) (tfShift y g) := fun n ↦
    (modPairing_synthesisOp_tfShift hφ hg (hrelS' _)
      ((hc'1 _).trans_lt ENNReal.one_lt_top) y).symm
  change Tendsto (fun n ↦ ∑' b : Λ' (k n), c' (k n) b * conj (stft g (tfShift y g) b))
    atTop (𝓝 0)
  simp only [h2]
  refine tendsto_modPairing_zero hφ (hg.tfShift y) ?_
  have h3 : ∀ n, modNorm φ ∞ (synthesisOp g (Λ' n) (c' n)) =
      modNorm φ ∞ (synthesisOp g (Λ n) (c n)) := fun n ↦ by
    have h4 : distShift (-(a n : Phase d)) (synthesisOp g (Λ n) (c n)) =
        synthesisOp g (Λ' n) (c' n) :=
      distShift_synthesisOp hg (hrelS n) ((hc n).trans_lt ENNReal.one_lt_top) _
    rw [← h4, modNorm_distShift]
  simp only [h3]
  exact h.comp hkmono.tendsto_atTop

/-- (iii) ⇒ (iv) of Theorem 5.4. -/
theorem surjective_analysisOp_of_isGaborPRiesz (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPRiesz φ ∞ g Λ) :
    ∃ C : ℝ≥0, ∀ c : Λ → ℂ, lpNorm 1 c < ∞ →
      ∃ f : 𝓢'(Rd d, ℂ), modNorm φ 1 f ≤ C * lpNorm 1 c ∧ analysisOp φ g Λ f = c := by
  obtain ⟨W⟩ := nonempty_wilsonSystem (d := d) hφ
  obtain ⟨A, hA, hlow⟩ := h
  set A' : ℝ≥0 := (min A 1).toNNReal with hA'
  have htop : min A 1 ≠ ∞ := ((min_le_right _ _).trans_lt ENNReal.one_lt_top).ne
  have hA'0 : 0 < A' := ENNReal.toNNReal_pos (lt_min hA one_pos).ne' htop
  have hA'A : (A' : ℝ≥0∞) ≤ A := by
    rw [hA', ENNReal.coe_toNNReal htop]
    exact min_le_left _ _
  set δ : ℝ≥0 := A' / W.C
  have hδ0 : 0 < δ := div_pos hA'0 W.C_pos
  obtain ⟨M, hM⟩ := W.exists_tsum_transpose_le hφ hg hΛ
  have hlower : ∀ b : Λ → ℂ, lpNorm ∞ b < ∞ → (δ : ℝ≥0∞) * lpNorm ∞ b ≤
      lpNorm ∞ fun γ ↦ ∑' a, W.transposeMatrix g Λ a γ * b a := by
    intro b hb
    have hb' : lpNorm ∞ (fun a ↦ conj (b a)) < ∞ := by
      rwa [lpNorm_congr_norm ∞ fun a ↦ RCLike.norm_conj (b a)]
    have h1 := hlow _ hb'
    rw [lpNorm_congr_norm ∞ fun a ↦ RCLike.norm_conj (b a)] at h1
    have huinf := memMod_synthesisOp hφ hg hΛ hb'
    have h2 := (W.equiv ∞ le_top _ huinf).2
    have h3 : (lpNorm ∞ fun γ ↦ modPairing φ (synthesisOp g Λ fun a ↦ conj (b a)) (W.w γ)) =
        lpNorm ∞ fun γ ↦ ∑' a, W.transposeMatrix g Λ a γ * b a := by
      refine lpNorm_congr_norm ∞ fun γ ↦ ?_
      rw [W.tsum_transpose_mul hφ hg hΛ hb, RCLike.norm_conj]
    rw [h3] at h2
    have h4 : (A' : ℝ≥0∞) * lpNorm ∞ b ≤
        W.C * lpNorm ∞ fun γ ↦ ∑' a, W.transposeMatrix g Λ a γ * b a :=
      (mul_le_mul_left hA'A _).trans (h1.trans h2)
    exact coe_div_mul_le' W.C_pos h4
  refine ⟨W.C * (2 * δ⁻¹), fun c hc ↦ ?_⟩
  obtain ⟨e, he, hec⟩ := exists_preimage_of_lower_bound hM hδ0 hlower hc
  have hefin : lpNorm 1 e < ∞ := he.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.inv_lt_top.2 (by exact_mod_cast hδ0))) hc)
  have heinf : lpNorm ∞ e < ∞ := (lpNorm_top_le le_rfl e).trans_lt hefin
  obtain ⟨-, hfinf, hfc⟩ := W.synth 1 le_rfl e hefin
  refine ⟨synthesis W.w e, ?_, funext fun a ↦ ?_⟩
  · have h1 := (W.equiv 1 le_rfl _ hfinf).2
    rw [funext hfc] at h1
    refine h1.trans ((mul_le_mul_right he _).trans_eq ?_)
    rw [ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_inv hδ0.ne', ENNReal.coe_ofNat]
    ring
  · change modPairing φ _ (tfShift (a : Phase d) g) = c a
    rw [← hec a]
    exact W.modPairing_synthesis_eq_tsum heinf (hg.tfShift _)

/-- (iv) ⇒ (iii) of Theorem 5.4. -/
theorem isGaborPRiesz_of_surjective_analysisOp (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (h : ∀ c : Λ → ℂ, lpNorm 1 c < ∞ →
      ∃ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f ∧ analysisOp φ g Λ f = c) : IsGaborPRiesz φ ∞ g Λ := by
  obtain ⟨W⟩ := nonempty_wilsonSystem (d := d) hφ
  obtain ⟨M, hM⟩ := W.exists_tsum_transpose_le hφ hg hΛ
  obtain ⟨C₃, hC₃⟩ := exists_modNorm_le_of_le hφ
  have hsurj : ∀ b : Λ → ℂ, lpNorm 1 b < ∞ → ∃ e : W.Γ → ℂ, lpNorm 1 e < ∞ ∧
      ∀ a, ∑' γ, W.transposeMatrix g Λ a γ * e γ = b a := by
    intro b hb
    obtain ⟨f, hf, hfb⟩ := h b hb
    have hfinf : MemMod φ ∞ f :=
      (hC₃ 1 ∞ le_rfl le_top f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
    have he : lpNorm 1 (fun γ ↦ modPairing φ f (W.w γ)) < ∞ :=
      (W.equiv 1 le_rfl f hfinf).1.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
    refine ⟨fun γ ↦ modPairing φ f (W.w γ), he, fun a ↦ ?_⟩
    rw [← congrFun hfb a]
    change _ = modPairing φ f (tfShift (a : Phase d) g)
    conv_rhs => rw [← W.synthesis_coeff f hfinf]
    exact (W.modPairing_synthesis_eq_tsum ((lpNorm_top_le le_rfl _).trans_lt he)
      (hg.tfShift _)).symm
  obtain ⟨δ, hδ0, hlow⟩ := exists_lower_bound_of_surjective hM hsurj
  refine ⟨((δ / W.C : ℝ≥0) : ℝ≥0∞), by exact_mod_cast div_pos hδ0 W.C_pos, fun c hc ↦ ?_⟩
  set b : Λ → ℂ := fun a ↦ conj (c a)
  have hnorm : lpNorm ∞ b = lpNorm ∞ c := lpNorm_congr_norm ∞ fun a ↦ RCLike.norm_conj _
  have hb : lpNorm ∞ b < ∞ := hnorm ▸ hc
  have h1 := hlow b hb
  have huinf := memMod_synthesisOp hφ hg hΛ hc
  have h2 : (lpNorm ∞ fun γ ↦ ∑' a, W.transposeMatrix g Λ a γ * b a) =
      lpNorm ∞ fun γ ↦ modPairing φ (synthesisOp g Λ c) (W.w γ) := by
    refine lpNorm_congr_norm ∞ fun γ ↦ ?_
    have h3 : (fun a ↦ conj (b a)) = c := funext fun a ↦ RCLike.conj_conj _
    rw [W.tsum_transpose_mul hφ hg hΛ hb, RCLike.norm_conj, h3]
  rw [h2, hnorm] at h1
  exact coe_div_mul_le' W.C_pos (h1.trans (W.equiv ∞ le_top _ huinf).1)

/-- (iv) ⇒ (v) of Theorem 5.4. -/
theorem isGaborPRiesz_of_mem_weakLimits (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) (h : IsGaborPRiesz φ ∞ g Λ)
    {Γ : Set (Phase d)} (hΓ : Γ ∈ weakLimits Λ) : IsGaborPRiesz φ ∞ g Γ := by
  have hΓrel : IsRelativelySeparated Γ := (rel_le_of_mem_weakLimits hΓ).trans_lt hΛ
  rcases Γ.eq_empty_or_nonempty with hΓ0 | ⟨lam₀, hlam₀⟩
  · have : IsEmpty Γ := by rw [hΓ0]; infer_instance
    refine ⟨1, one_pos, fun c _ ↦ ?_⟩
    have h0 : lpNorm ∞ c = 0 := by simp [lpNorm]
    simp [h0]
  have hg0 : ¬ g =ᵐ[volume] 0 := by
    obtain ⟨z, hz⟩ := hΓ
    obtain ⟨x, hx, -⟩ := (weakConv_iff.1 hz).exists_tendsto hlam₀
    obtain ⟨n, a, ha, -⟩ := hx.exists
    exact not_ae_eq_zero_of_isGaborPRiesz h ⟨a, ha⟩
  obtain ⟨C, hC⟩ := surjective_analysisOp_of_isGaborPRiesz hφ hg hΛ h
  set I : ℝ := ∫ t, ‖φ t‖ ^ 2
  have hI0 : ENNReal.ofReal I ≠ 0 := by
    simpa using integral_norm_sq_schwartz_pos hφ
  have hC1 : (C : ℝ≥0∞) + 1 ≠ 0 := by simp
  have hC2 : (C : ℝ≥0∞) + 1 ≠ ∞ := by simp
  refine ⟨ENNReal.ofReal I / (C + 1), ENNReal.div_pos hI0 hC2, fun c hc ↦ ?_⟩
  rw [← ENNReal.mul_div_right_comm, ENNReal.div_le_iff hC1 hC2]
  change _ ≤ modNorm φ ∞ (synthesisOp g Γ c) * _
  rw [lpNorm, ite_eq_left rfl, ENNReal.mul_iSup]
  refine iSup_le fun lam ↦ ?_
  obtain ⟨u, k, hu, hk, hulam, hu0⟩ := exists_dual_of_mem_weakLimit hφ hg hg0 hC hΓ lam.property
  have hpair : modPairing φ (synthesisOp g Γ c) k = c lam :=
    modPairing_synthesisOp_eq_apply hφ hg hΓrel hc hk lam
      (by rwa [← modStft_eq_integral hφ hk.2 hk.1.1 hg]) fun γ hγ ↦ by
        rw [← modStft_eq_integral hφ hk.2 hk.1.1 hg]
        exact hu0 γ γ.property (Subtype.coe_injective.ne hγ)
  have h1 := enorm_modPairing_mul_le (φ := φ) (synthesisOp g Γ c) hk.1.1
  rw [hpair, ← modNorm_one_eq hk.2, mul_comm] at h1
  exact h1.trans (mul_le_mul_right (hu.2.trans le_self_add) _)

/-- (vi) ⇒ (iii) of Theorem 5.4. -/
theorem isGaborPRiesz_of_injOn (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsSeparated Λ)
    (h : ∀ Γ ∈ weakLimits Λ, InjOn (synthesisOp g Γ) {c | lpNorm ∞ c < ∞}) :
    IsGaborPRiesz φ ∞ g Λ := by
  have hΛrel : IsRelativelySeparated Λ := hΛ.isRelativelySeparated
  by_contra hfr
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛrel
  have hex : ∀ n : ℕ, ∃ c : Λ → ℂ, lpNorm ∞ c = 1 ∧
      modNorm φ ∞ (synthesisOp g Λ c) ≤ (n : ℝ≥0∞)⁻¹ := by
    intro n
    by_contra hn
    refine hfr ⟨(n : ℝ≥0∞)⁻¹, ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n), fun c hc ↦ ?_⟩
    by_cases h0 : lpNorm ∞ c = 0
    · simp [h0]
    by_contra hlt
    rw [not_le] at hlt
    have htop : lpNorm ∞ c ≠ ∞ := hc.ne
    set t : ℂ := (((lpNorm ∞ c).toReal⁻¹ : ℝ) : ℂ) with ht
    have htn : ‖t‖ₑ = (lpNorm ∞ c)⁻¹ := by
      rw [← ofReal_norm, ht, Complex.norm_real, Real.norm_of_nonneg
        (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos
        (ENNReal.toReal_pos h0 htop), ENNReal.ofReal_toReal htop]
    have h1 : lpNorm ∞ (t • c) = 1 := by
      simp only [lpNorm, ite_eq_left, Pi.smul_apply, smul_eq_mul, eNorm_mul]
      rw [← ENNReal.mul_iSup, htn]
      have h2 : (⨆ i, ‖c i‖ₑ) = lpNorm ∞ c := by rw [lpNorm, ite_eq_left rfl]
      rw [h2, ENNReal.inv_mul_cancel h0 htop]
    refine hn ⟨t • c, h1, ?_⟩
    have h2 : synthesisOp g Λ (t • c) = t • synthesisOp g Λ c := hF.synthesis_smul hφ t hc
    rw [h2, modNorm_smul, htn]
    refine (mul_le_mul_right hlt.le _).trans_eq ?_
    rw [mul_left_comm, ENNReal.inv_mul_cancel h0 htop, mul_one]
  choose c hc1 hcn using hex
  have hsep : 0 < ⨅ _ : ℕ, sep Λ := by rwa [iInf_const]
  obtain ⟨k, a, Γ, c₀, -, -, hconv, hc₀0, hc₀, hsyn⟩ := lemma5_6 hφ hg (Λ := fun _ ↦ Λ) hsep hc1
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero (fun _ ↦ zero_le) hcn)
  have hΓ : Γ ∈ weakLimits Λ := ⟨fun j ↦ -(a j : Phase d), by
    simpa only [← sub_eq_add_neg] using hconv⟩
  have h0 : lpNorm ∞ (0 : Γ → ℂ) < ∞ := by simp [lpNorm]
  exact hc₀0 (h Γ hΓ hc₀ h0 (hsyn.trans (synthesisOp_zero g Γ).symm))

/-- **Theorem 5.4.** Condition (ii) is stated twice, for some `p` and for all `p`. -/
theorem theorem5_4 (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g) {Λ : Set (Phase d)}
    (hΛ : IsSeparated Λ) :
    List.TFAE [
      IsGaborRieszSequence g Λ,
      ∃ p : ℝ≥0∞, 1 ≤ p ∧ IsGaborPRiesz φ p g Λ,
      ∀ p : ℝ≥0∞, 1 ≤ p → IsGaborPRiesz φ p g Λ,
      IsGaborPRiesz φ ∞ g Λ,
      ∀ c : Λ → ℂ, lpNorm 1 c < ∞ → ∃ f : 𝓢'(Rd d, ℂ), MemMod φ 1 f ∧ analysisOp φ g Λ f = c,
      ∀ Γ ∈ weakLimits Λ, IsGaborPRiesz φ ∞ g Γ,
      ∀ Γ ∈ weakLimits Λ, InjOn (synthesisOp g Γ) {c | lpNorm ∞ c < ∞}] := by
  have hrel : IsRelativelySeparated Λ := hΛ.isRelativelySeparated
  tfae_have 1 ↔ 2 := ⟨fun h ↦ ⟨2, by norm_num, (isGaborRieszSequence_iff_two hφ hg hrel).1 h⟩,
    fun ⟨p, hp, h⟩ ↦ (isGaborRieszSequence_iff_two hφ hg hrel).2
      (corollary3_3b hφ hg hrel hp (by norm_num) h)⟩
  tfae_have 2 → 3 := fun ⟨p, hp, h⟩ q hq ↦ corollary3_3b hφ hg hrel hp hq h
  tfae_have 3 → 4 := fun h ↦ h ∞ le_top
  tfae_have 4 → 2 := fun h ↦ ⟨∞, le_top, h⟩
  tfae_have 4 → 5 := fun h c hc ↦ by
    obtain ⟨C, hC⟩ := surjective_analysisOp_of_isGaborPRiesz hφ hg hrel h
    obtain ⟨f, hf, h'⟩ := hC c hc
    exact ⟨f, hf.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc), h'⟩
  tfae_have 5 → 4 := isGaborPRiesz_of_surjective_analysisOp hφ hg hrel
  tfae_have 4 → 6 := fun h Γ hΓ ↦ isGaborPRiesz_of_mem_weakLimits hφ hg hrel h hΓ
  tfae_have 6 → 7 := fun h Γ hΓ ↦ injOn_synthesisOp_of_isGaborPRiesz hφ hg
    ((rel_le_of_mem_weakLimits hΓ).trans_lt hrel) (h Γ hΓ)
  tfae_have 7 → 4 := isGaborPRiesz_of_injOn hφ hg hΛ
  tfae_finish

end GaborDeformation
