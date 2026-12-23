/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Geometry
import GaborDeformation.Density.Core
import GaborDeformation.Density.Dual

/-!
# The density theorem for Gabor systems

The theorem of Ramanathan and Steger with its counterpart for Riesz sequences, quoted in Section 1:
if `G(g, Λ)` is a frame then `D⁻(Λ) ≥ 1`, and if it is a Riesz sequence then `D⁺(Λ) ≤ 1`. The window
is any function of `L²`.

The density theorems compare the integral of `z ↦ ∑_λ ⟨π(z) φ, π(λ) g⟩ ⟨e_λ, π(z) φ⟩` over a large
ball, where `(e_λ)` is the canonical dual frame or the biorthogonal system (`Density/Dual`), with
the number of points of `Λ` in the ball (`Density/Core`).

## Implementation notes

* The error term of the core lemma is stated as: for every `η ≠ 0` and every large `R`, uniformly in
  the centre, it is at most `η |B_R|`.
* The biorthogonal system of a Riesz sequence is `T (T*T)⁻¹ δ_λ`. The orthogonal projection on the
  closed span is not introduced: only `‖∑ ⟨g_λ, u⟩ ⟨u, e_λ⟩‖ ≤ ‖u‖²` is used.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace InnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-- The points of a dilated set in a ball, and the volume of the ball. -/
private lemma encard_div_volume_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (Λ : Set E) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (z : E) :
    ((((fun x ↦ r • x) '' Λ) ∩ ball (r • z) R).encard : ℝ≥0∞) / volume (ball (0 : E) R) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ *
        (((Λ ∩ ball z (R / r)).encard : ℝ≥0∞) / volume (ball (0 : E) (R / r))) := by
  have hinj : Function.Injective fun x : E ↦ r • x := smul_right_injective E hr.ne'
  have hset : ((fun x ↦ r • x) '' Λ) ∩ ball (r • z) R =
      (fun x ↦ r • x) '' (Λ ∩ ball z (R / r)) := by
    have h : (fun x : E ↦ r • x) ⁻¹' ball (r • z) R = ball z (R / r) := by
      ext x
      rw [mem_preimage, mem_ball, mem_ball, dist_smul₀, Real.norm_of_nonneg hr.le,
        lt_div_iff₀' hr]
    rw [← h, image_inter_preimage]
  have hvol : volume (ball (0 : E) R) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume (ball (0 : E) (R / r)) := by
    rw [Measure.addHaar_ball_of_pos volume (0 : E) hR,
      Measure.addHaar_ball_of_pos volume (0 : E) (div_pos hR hr), ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ R hr.ne']
  have hrn : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  rw [hset, hinj.encard_image, hvol, ENNReal.ofReal_inv_of_pos hrn, div_eq_mul_inv,
    div_eq_mul_inv, ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hrn).ne')
      (Or.inl ENNReal.ofReal_ne_top), mul_left_comm]
  rfl

/-- The density of a dilated set. -/
theorem lowerDensity_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (Λ : Set E) {r : ℝ} (hr : 0 < r) : lowerDensity ((fun x ↦ r • x) '' Λ) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ * lowerDensity Λ := by
  set c := ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹
  set f : ℝ → ℝ≥0∞ := fun R ↦
    ⨅ z : E, ((Λ ∩ ball z R).encard : ℝ≥0∞) / volume (ball (0 : E) R)
  have h : (fun R : ℝ ↦ ⨅ z : E, ((((fun x ↦ r • x) '' Λ) ∩ ball z R).encard : ℝ≥0∞) /
      volume (ball (0 : E) R)) =ᶠ[atTop] fun R ↦ c * f (R / r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← (MulAction.surjective₀ (α := E) hr.ne').iInf_comp]
    simp only [encard_div_volume_smul Λ hr hR]
    exact (ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (by positivity)).ne'
      ENNReal.ofReal_ne_top).symm
  have hmap : map (fun R : ℝ ↦ R / r) atTop = atTop := (OrderIso.divRight₀ r hr).map_atTop
  rw [lowerDensity, liminf_congr h,
    ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  change c * liminf (f ∘ fun R ↦ R / r) atTop = c * liminf f atTop
  rw [liminf_comp, hmap]

/-- The density of a dilated set. -/
theorem upperDensity_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (Λ : Set E) {r : ℝ} (hr : 0 < r) : upperDensity ((fun x ↦ r • x) '' Λ) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ * upperDensity Λ := by
  set c := ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹
  set f : ℝ → ℝ≥0∞ := fun R ↦
    ⨆ z : E, ((Λ ∩ ball z R).encard : ℝ≥0∞) / volume (ball (0 : E) R)
  have h : (fun R : ℝ ↦ ⨆ z : E, ((((fun x ↦ r • x) '' Λ) ∩ ball z R).encard : ℝ≥0∞) /
      volume (ball (0 : E) R)) =ᶠ[atTop] fun R ↦ c * f (R / r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [← (MulAction.surjective₀ (α := E) hr.ne').iSup_comp]
    simp only [encard_div_volume_smul Λ hr hR]
    exact (ENNReal.mul_iSup _ _).symm
  have hmap : map (fun R : ℝ ↦ R / r) atTop = atTop := (OrderIso.divRight₀ r hr).map_atTop
  rw [upperDensity, limsup_congr h,
    ENNReal.limsup_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  change c * limsup (f ∘ fun R ↦ R / r) atTop = c * limsup f atTop
  rw [limsup_comp, hmap]

/-- The inner product of two classes of functions of `L²`. -/
private lemma inner_toLp_eq {h k : Rd d → ℂ} (hh : MemLp h 2) (hk : MemLp k 2) :
    ⟪hh.toLp h, hk.toLp k⟫_ℂ = ∫ t, k t * conj (h t) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp, hk.coeFn_toLp] with t a b
  rw [a, b, RCLike.inner_apply]

/-- The transform of a class of `L²` as an inner product. -/
private lemma stft_coe_eq_inner {h : Rd d → ℂ} (hh : MemLp h 2)
    (u : Lp ℂ 2 (volume : Measure (Rd d))) (z : Phase d) :
    stft h u z = ⟪(memLp_tfShift hh z).toLp _, u⟫_ℂ := by
  conv_rhs => rw [← Lp.toLp_coeFn u (Lp.memLp u)]
  rw [inner_toLp_eq]
  rfl

/-- The core lemma for a system `(e_λ)` of `L²` with a Bessel bound. -/
private lemma eventually_enorm_integral_inner_sub_sum_le {g : Rd d → ℂ} (hg : MemLp g 2)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {φ : 𝓢(Rd d, ℂ)} (hφ : eLpNorm φ 2 = 1)
    (u : Phase d → Lp ℂ 2 (volume : Measure (Rd d)))
    (hu : ∀ z, u z = (memLp_tfShift (φ.memLp 2 two_ne_zero) z).toLp _)
    (e : Λ → Lp ℂ 2 (volume : Measure (Rd d))) {K : ℝ} (hK : 0 ≤ K)
    (hbes : ∀ v, Summable (fun a ↦ ‖⟪e a, v⟫_ℂ‖ ^ 2) ∧ ∑' a, ‖⟪e a, v⟫_ℂ‖ ^ 2 ≤ K * ‖v‖ ^ 2)
    {η : ℝ≥0∞} (hη : η ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ (w : Phase d) (T : Finset Λ),
      (∀ a : Λ, a ∈ T ↔ (a : Phase d) ∈ ball w R) →
        ‖(∫ z in ball w R, ∑' a : Λ,
              ⟪(memLp_tfShift hg (a : Phase d)).toLp _, u z⟫_ℂ * ⟪u z, e a⟫_ℂ) -
            ∑ a ∈ T, ⟪(memLp_tfShift hg (a : Phase d)).toLp _, e a⟫_ℂ‖ₑ ≤
          η * volume (ball (0 : Phase d) R) := by
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  have hunorm : ∀ z, ‖u z‖ = 1 := fun z ↦ by
    rw [hu, Lp.norm_toLp, eLpNorm_tfShift 2 hφ2.aestronglyMeasurable, hφ, ENNReal.toReal_one]
  set L : ℝ≥0 := (Real.sqrt K).toNNReal with hL
  have hL2 : (L : ℝ≥0∞) ^ 2 = ENNReal.ofReal K := by
    rw [hL, ← ENNReal.ofReal.eq_def, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hK]
  have heL : ∀ a, eLpNorm (e a) 2 ≤ L := by
    intro a
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le (norm_sq_le_of_bessel hK hbes a))
  have hstft : ∀ a z, stft φ (e a) z = ⟪u z, e a⟫_ℂ := fun a z ↦ by
    rw [hu, stft_coe_eq_inner hφ2]
  have hbes' : ∀ z, ∑' a, ‖stft φ (e a) z‖ₑ ^ 2 ≤ (L : ℝ≥0∞) ^ 2 := by
    intro z
    have h : ∀ a, ‖stft φ (e a) z‖ₑ ^ 2 = ENNReal.ofReal (‖⟪e a, u z⟫_ℂ‖ ^ 2) := fun a ↦ by
      rw [hstft, ENNReal.ofReal_pow (norm_nonneg _), norm_inner_symm, ofReal_norm]
    rw [tsum_congr h, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) (hbes _).1, hL2]
    refine ENNReal.ofReal_le_ofReal ((hbes _).2.trans_eq ?_)
    rw [hunorm, one_pow, mul_one]
  have hstftg : ∀ (a : Λ) z, conj (stft φ (tfShift (a : Phase d) g) z) =
      ⟪(memLp_tfShift hg (a : Phase d)).toLp _, u z⟫_ℂ := fun a z ↦ by
    rw [hu, inner_toLp_eq, stft, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hs : ∀ a : Λ, ∫ t, e a t * conj (tfShift (a : Phase d) g t) =
      ⟪(memLp_tfShift hg (a : Phase d)).toLp _, e a⟫_ℂ := fun a ↦
    stft_coe_eq_inner hg (e a) a
  filter_upwards [exists_eventually_enorm_integral_sub_sum_le hg hΛ hφ (fun a ↦ e a)
    (fun a ↦ Lp.memLp (e a)) L heL hbes' hη] with R hR w T hT
  have h := hR w T hT
  simp only [hstftg, hs] at h
  simpa only [hstft, mul_comm] using h

/-- The points of a relatively separated set in a ball, as a finite set. -/
private lemma exists_finset_mem_ball {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ)
    (w : Phase d) (R : ℝ) : ∃ T : Finset Λ, (∀ a : Λ, a ∈ T ↔ (a : Phase d) ∈ ball w R) ∧
      ((Λ ∩ ball w R).encard : ℝ≥0∞) = T.card := by
  obtain ⟨N, hN⟩ := Loc.isRelativelySeparated_iff.1 (isRelativelySeparated_iff.1 hΛ)
  obtain ⟨N', hN'⟩ := Loc.IsRelSep.exists_encard_le (E := Phase d) N R
  have hfin : (((↑) : Λ → Phase d) ⁻¹' ball w R).Finite := finite_of_encard_le_coe (hN' hN w)
  refine ⟨hfin.toFinset, fun a ↦ hfin.mem_toFinset, ?_⟩
  rw [← Subtype.image_preimage_coe, Subtype.val_injective.encard_image,
    hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]

/-- The frame inequalities in `L²`. -/
private lemma frame_bounds {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborFrame g Λ) : ∃ A B : ℝ, 0 < A ∧ ∀ u : Lp ℂ 2 (volume : Measure (Rd d)),
      (Summable (fun a : Λ ↦ ‖⟪(memLp_tfShift hg (a : Phase d)).toLp _, u⟫_ℂ‖ ^ 2) ∧
        ∑' a : Λ, ‖⟪(memLp_tfShift hg (a : Phase d)).toLp _, u⟫_ℂ‖ ^ 2 ≤ B * ‖u‖ ^ 2) ∧
      A * ‖u‖ ^ 2 ≤ ∑' a : Λ, ‖⟪(memLp_tfShift hg (a : Phase d)).toLp _, u⟫_ℂ‖ ^ 2 := by
  obtain ⟨A, B, hA, hAB⟩ := h
  refine ⟨A, max B 0, hA, fun u ↦ ?_⟩
  set c : Λ → ℝ := fun a ↦ ‖⟪(memLp_tfShift hg (a : Phase d)).toLp _, u⟫_ℂ‖ ^ 2 with hc
  obtain ⟨h1, h2⟩ := hAB u (Lp.memLp u)
  have hu : eLpNorm u 2 ^ 2 = ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [← Lp.eNorm_def, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have hs : ∀ a : Λ, ‖stft g u a‖ₑ ^ 2 = ENNReal.ofReal (c a) := fun a ↦ by
    rw [hc, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, stft_coe_eq_inner hg]
  rw [hu, tsum_congr hs] at h1 h2
  have h3 : ∑' a, ENNReal.ofReal (c a) ≤ ENNReal.ofReal (max B 0 * ‖u‖ ^ 2) := by
    refine h2.trans ?_
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl
  have hc0 : ∀ a, 0 ≤ c a := fun a ↦ sq_nonneg _
  have hsum : Summable c := by
    have := ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3)
    simpa only [ENNReal.toReal_ofReal (hc0 _)] using this
  rw [← ENNReal.ofReal_tsum_of_nonneg hc0 hsum] at h1 h3
  refine ⟨⟨hsum, (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3⟩, ?_⟩
  rw [← ENNReal.ofReal_mul hA.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hc0)).1 h1

/-- **The density theorem for Gabor frames** (Ramanathan–Steger). -/
theorem one_le_lowerDensity {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborFrame g Λ) : 1 ≤ lowerDensity Λ := by
  have hΛ := (lemma2_2a hg h).1
  obtain ⟨A, B, hA, hAB⟩ := frame_bounds hg h
  obtain ⟨e, hbes, hs, hrec⟩ := exists_dual_of_frame hA (fun u ↦ (hAB u).1) fun u ↦ (hAB u).2
  obtain ⟨φ, -, hφ⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  set u : Phase d → Lp ℂ 2 (volume : Measure (Rd d)) := fun z ↦
    (memLp_tfShift hφ2 z).toLp _ with hu
  have hunorm : ∀ z, ‖u z‖ = 1 := fun z ↦ by
    rw [hu, Lp.norm_toLp, eLpNorm_tfShift 2 hφ2.aestronglyMeasurable, hφ, ENNReal.toReal_one]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ tsub_le_iff_right.1 ?_
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  refine le_liminf_of_le (h := ?_)
  filter_upwards [eventually_enorm_integral_inner_sub_sum_le hg hΛ hφ u (fun _ ↦ rfl) e
    (inv_nonneg.2 hA.le) hbes hε0, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  refine le_iInf fun w ↦ ?_
  obtain ⟨T, hT, hcard⟩ := exists_finset_mem_ball hΛ w R
  set V := volume (ball (0 : Phase d) R)
  have hV0 : V ≠ 0 := (measure_ball_pos volume _ hR0).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hball : volume (ball w R) = V := Measure.addHaar_ball_center volume w R
  have h1 := hR w T hT
  have h2 : ∀ z, ∑' a : Λ, ⟪(memLp_tfShift hg (a : Phase d)).toLp _, u z⟫_ℂ * ⟪u z, e a⟫_ℂ =
      1 := fun z ↦ by
    rw [(hrec (u z)).tsum_eq, inner_self_eq_norm_sq_to_K, hunorm]
    simp
  simp only [h2, setIntegral_const] at h1
  have h3 : ‖volume.real (ball w R) • (1 : ℂ)‖ₑ = V := by
    rw [← ofReal_norm, norm_smul, norm_one, mul_one, Real.norm_of_nonneg measureReal_nonneg,
      ofReal_measureReal (hball.trans_ne hVt), hball]
  have h4 : ‖∑ a ∈ T, ⟪(memLp_tfShift hg (a : Phase d)).toLp _, e a⟫_ℂ‖ₑ ≤ T.card := by
    refine (eNorm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun a _ ↦ ?_).trans_eq (nsmul_one _)
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (hs a)
  have h5 : V ≤ ε * V + T.card := by
    conv_lhs => rw [← h3]
    refine le_trans ?_ (add_le_add h1 h4)
    exact le_of_eq_of_le (by rw [sub_add_cancel]) (eNorm_add_le _ _)
  rw [hcard, ENNReal.le_div_iff_mul_le (Or.inl hV0) (Or.inl hVt),
    ENNReal.sub_mul fun _ _ ↦ hVt, one_mul]
  exact tsub_le_iff_left.2 h5

/-- The Riesz inequalities in `L²`. -/
private lemma riesz_bounds {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborRieszSequence g Λ) : ∃ A B : ℝ, 0 < A ∧ ∀ (s : Finset Λ) (c : Λ → ℂ),
      A * ∑ a ∈ s, ‖c a‖ ^ 2 ≤
          ‖∑ a ∈ s, c a • (memLp_tfShift hg (a : Phase d)).toLp _‖ ^ 2 ∧
        ‖∑ a ∈ s, c a • (memLp_tfShift hg (a : Phase d)).toLp _‖ ^ 2 ≤
          B * ∑ a ∈ s, ‖c a‖ ^ 2 := by
  classical
  obtain ⟨A, B, hA, hAB⟩ := h
  refine ⟨A, max B 0, hA, fun s c ↦ ?_⟩
  set c' : Λ →₀ ℂ := Finsupp.onFinset s (fun a ↦ if a ∈ s then c a else 0)
    fun a ha ↦ by_contra fun h' ↦ ha (ite_eq_right h')
  have hc' : ∀ a ∈ s, c' a = c a := fun a ha ↦ by
    simp only [c', Finsupp.onFinset_apply, ite_eq_left ha]
  have hsupp : c'.support ⊆ s := Finsupp.support_onFinset_subset
  have h1 : ∑ a ∈ c'.support, ‖c' a‖ₑ ^ 2 = ENNReal.ofReal (∑ a ∈ s, ‖c a‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      Finset.sum_subset hsupp fun a _ h' ↦ by
        rw [Finsupp.notMem_support_iff.1 h', eNorm_zero, zero_pow two_ne_zero]]
    exact Finset.sum_congr rfl fun a ha ↦ by
      rw [hc' a ha, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  set v := ∑ a ∈ s, c a • (memLp_tfShift hg (a : Phase d)).toLp _
  have h2 : eLpNorm (fun t ↦ ∑ a ∈ c'.support, c' a * tfShift (a : Phase d) g t) 2 ^ 2 =
      ENNReal.ofReal (‖v‖ ^ 2) := by
    have h3 : (fun t ↦ ∑ a ∈ c'.support, c' a * tfShift (a : Phase d) g t) =ᵐ[volume] v := by
      have h4 : ∀ᵐ t, ∀ a ∈ s, (c a • (memLp_tfShift hg (a : Phase d)).toLp _) t =
          c a * tfShift (a : Phase d) g t := by
        refine (ae_ball_iff s.countable_toSet).2 fun a _ ↦ ?_
        filter_upwards [Lp.coeFn_smul (c a) ((memLp_tfShift hg (a : Phase d)).toLp _),
          (memLp_tfShift hg (a : Phase d)).coeFn_toLp] with t h5 h6
        rw [h5, Pi.smul_apply, h6, smul_eq_mul]
      filter_upwards [h4, Lp.coeFn_fun_finsetSum s
        fun a ↦ c a • (memLp_tfShift hg (a : Phase d)).toLp _] with t h5 h6
      rw [h6, Finset.sum_subset hsupp fun a _ h' ↦ by
        rw [Finsupp.notMem_support_iff.1 h', zero_mul]]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [h5 a ha, hc' a ha]
    rw [eLpNorm_congr_ae h3, ← Lp.eNorm_def, ← ofReal_norm,
      ENNReal.ofReal_pow (norm_nonneg _)]
  obtain ⟨h3, h4⟩ := hAB c'
  rw [h1, h2] at h3 h4
  have hsum : 0 ≤ ∑ a ∈ s, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · rw [← ENNReal.ofReal_mul hA.le] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).1 h3
  · refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (le_max_right _ _) hsum)).1 (h4.trans ?_)
    rw [ENNReal.ofReal_mul (le_max_right _ _)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl

/-- **The density theorem for Gabor Riesz sequences.** -/
theorem upperDensity_le_one {g : Rd d → ℂ} (hg : MemLp g 2) {Λ : Set (Phase d)}
    (h : IsGaborRieszSequence g Λ) : upperDensity Λ ≤ 1 := by
  have hΛ : IsRelativelySeparated Λ := (lemma2_2b hg h).isRelativelySeparated
  obtain ⟨A, B, hA, hAB⟩ := riesz_bounds hg h
  obtain ⟨e, hbes, hs, hrec⟩ := exists_biorthogonal_of_riesz hA hAB
  obtain ⟨φ, -, hφ⟩ := exists_schwartz_eLpNorm_two_eq_one d
  have hφ2 : MemLp φ 2 := φ.memLp 2 two_ne_zero
  set u : Phase d → Lp ℂ 2 (volume : Measure (Rd d)) := fun z ↦
    (memLp_tfShift hφ2 z).toLp _ with hu
  have hunorm : ∀ z, ‖u z‖ = 1 := fun z ↦ by
    rw [hu, Lp.norm_toLp, eLpNorm_tfShift 2 hφ2.aestronglyMeasurable, hφ, ENNReal.toReal_one]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hε.ne'
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_enorm_integral_inner_sub_sum_le hg hΛ hφ u (fun _ ↦ rfl) e
    (inv_nonneg.2 hA.le) hbes hε0] with R hR
  refine iSup_le fun w ↦ ?_
  obtain ⟨T, hT, hcard⟩ := exists_finset_mem_ball hΛ w R
  set V := volume (ball (0 : Phase d) R)
  have hball : volume (ball w R) = V := Measure.addHaar_ball_center volume w R
  have h1 := hR w T hT
  simp only [hs, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  set I := ∫ z in ball w R, ∑' a : Λ,
    ⟪(memLp_tfShift hg (a : Phase d)).toLp _, u z⟫_ℂ * ⟪u z, e a⟫_ℂ
  have h2 : ‖I‖ₑ ≤ V := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    rw [← hball, ← setLIntegral_one]
    refine lintegral_mono fun z ↦ ?_
    obtain ⟨c, hc, hc1⟩ := hrec (u z)
    rw [hunorm, one_pow] at hc1
    rw [hc.tsum_eq, ← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 hc1
  have h3 : (T.card : ℝ≥0∞) ≤ (1 + ε) * V := by
    have h4 : ‖(T.card : ℂ)‖ₑ = T.card := by
      rw [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
    rw [← h4, add_mul, one_mul, add_comm V]
    refine le_trans ?_ (add_le_add h1 h2)
    rw [eNorm_sub_rev]
    exact le_of_eq_of_le (by rw [sub_add_cancel]) (eNorm_add_le _ _)
  rw [hcard]
  exact ENNReal.div_le_of_le_mul h3

end GaborDeformation
