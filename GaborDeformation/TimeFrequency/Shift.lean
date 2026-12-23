/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Defs
public import TauCeti.Analysis.Fourier.STFT.Moyal

/-!
# Time–frequency shifts and the short-time Fourier transform on `L²` (Section 2.4)

The commutation rule (7), the covariance of the short-time Fourier transform with (10), the isometry
property (9) and the orthogonality relations. The transform of functions agrees with
`TauCeti.TimeFrequencyAnalysis.stft`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-! ## The phase space -/

@[simp] theorem Phase.pos_mk (x ξ : Rd d) : (Phase.mk x ξ).pos = x := by
  rfl

@[simp] theorem Phase.freq_mk (x ξ : Rd d) : (Phase.mk x ξ).freq = ξ := by
  rfl

@[simp] theorem Phase.mk_pos_freq (z : Phase d) : Phase.mk z.pos z.freq = z := by
  ext i
  cases i <;> rfl

@[simp] theorem Phase.pos_add (z w : Phase d) : (z + w).pos = z.pos + w.pos := by
  rfl

@[simp] theorem Phase.freq_add (z w : Phase d) : (z + w).freq = z.freq + w.freq := by
  rfl

@[simp] theorem Phase.pos_neg (z : Phase d) : (-z).pos = -z.pos := by
  rfl

@[simp] theorem Phase.freq_neg (z : Phase d) : (-z).freq = -z.freq := by
  rfl

@[simp] theorem Phase.pos_sub (z w : Phase d) : (z - w).pos = z.pos - w.pos := by
  rfl

@[simp] theorem Phase.freq_sub (z w : Phase d) : (z - w).freq = z.freq - w.freq := by
  rfl

theorem Phase.norm_sq (z : Phase d) : ‖z‖ ^ 2 = ‖z.pos‖ ^ 2 + ‖z.freq‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Phase.pos, Phase.freq]

/-- The map `z ↦ (x, ξ)` from the phase space to `ℝ^d × ℝ^d`. -/
def Phase.toProd (d : ℕ) : Phase d ≃L[ℝ] Rd d × Rd d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (z.pos, z.freq)
      invFun := fun p ↦ Phase.mk p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := Phase.mk_pos_freq
      right_inv := fun p ↦ Prod.ext (Phase.pos_mk p.1 p.2) (Phase.freq_mk p.1 p.2) }

/-- The identification of the phase space with `ℝ^d × ℝ^d` preserves the volume. -/
theorem Phase.measurePreserving_toProd :
    MeasurePreserving (Phase.toProd d) volume (volume : Measure (Rd d × Rd d)) := by
  have h₁ : MeasurePreserving (WithLp.ofLp : Phase d → (Fin d ⊕ Fin d → ℝ)) :=
    PiLp.volume_preserving_ofLp _
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin d ⊕ Fin d ↦ ℝ)
  have h₃ : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Rd d) :=
    PiLp.volume_preserving_toLp _
  exact (h₃.prod h₃).comp (h₂.comp h₁)

/-! ## Time–frequency shifts -/

private theorem norm_exp_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  simp [Complex.norm_exp]

private theorem norm_exp_neg_two_pi_I_mul (r : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * (r : ℂ)))‖ = 1 := by
  simp [Complex.norm_exp]

theorem norm_tfShift_apply (z : Phase d) (f : Rd d → ℂ) (t : Rd d) :
    ‖tfShift z f t‖ = ‖f (t - z.pos)‖ := by
  rw [tfShift, norm_mul, norm_exp_two_pi_I_mul, one_mul]

theorem memLp_tfShift {p : ℝ≥0∞} {f : Rd d → ℂ} (hf : MemLp f p) (z : Phase d) :
    MemLp (tfShift z f) p := by
  have hm : MemLp (fun t ↦ f (t - z.pos)) p :=
    hf.comp_measurePreserving (measurePreserving_sub_right volume z.pos)
  refine hm.congr_norm ?_ (.of_forall fun t ↦ (norm_tfShift_apply z f t).symm)
  exact (Continuous.aestronglyMeasurable (by fun_prop)).mul hm.aestronglyMeasurable

theorem eLpNorm_tfShift (p : ℝ≥0∞) {f : Rd d → ℂ} (hf : AEStronglyMeasurable f) (z : Phase d) :
    eLpNorm (tfShift z f) p = eLpNorm f p := by
  have hm := hf.comp_measurePreserving (measurePreserving_sub_right volume z.pos)
  have hs : AEStronglyMeasurable (tfShift z f) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hm
  rw [eLpNorm_congr_norm_ae hs hm (.of_forall (norm_tfShift_apply z f))]
  exact eLpNorm_comp_measurePreserving hf (measurePreserving_sub_right volume z.pos)

@[simp] theorem tfShift_zero (f : Rd d → ℂ) : tfShift (0 : Phase d) f = f := by
  funext t
  have h₁ : (0 : Phase d).pos = 0 := rfl
  have h₂ : (0 : Phase d).freq = 0 := rfl
  simp [tfShift, h₁, h₂]

theorem tfShift_congr {f h : Rd d → ℂ} (hfh : f =ᵐ[volume] h) (z : Phase d) :
    tfShift z f =ᵐ[volume] tfShift z h := by
  filter_upwards [(measurePreserving_sub_right volume z.pos).quasiMeasurePreserving.ae_eq_comp hfh]
    with t ht
  simp only [Function.comp_apply] at ht
  simp only [tfShift, ht]

/-- **The commutation rule (7).** -/
theorem tfShift_tfShift (z w : Phase d) (f : Rd d → ℂ) :
    tfShift z (tfShift w f) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪w.freq, z.pos⟫ : ℝ))) • tfShift (z + w) f := by
  funext t
  simp only [tfShift, Pi.smul_apply, smul_eq_mul, Phase.pos_add, Phase.freq_add, sub_sub]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  rw [inner_add_left, inner_sub_right]
  push_cast
  ring

/-! ## The short-time Fourier transform -/

/-- The transform of functions is the one of Tau Ceti for their classes in `L²`. -/
theorem stft_eq_tauCeti {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (z : Phase d) :
    stft g f z = TauCeti.TimeFrequencyAnalysis.stft (hg.toLp g) (hf.toLp f) (z.pos, z.freq) := by
  rw [TauCeti.TimeFrequencyAnalysis.stft_apply, L2.inner_def]
  refine integral_congr_ae ?_
  have hg' := (measurePreserving_sub_right volume z.pos).quasiMeasurePreserving.ae_eq_comp
    hg.coeFn_toLp
  filter_upwards [TauCeti.TimeFrequencyAnalysis.coeFn_shift (z.pos, z.freq) (hg.toLp g), hg',
    hf.coeFn_toLp] with t h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [RCLike.inner_apply, h₁, h₂, h₃, Real.fourierChar_apply, real_inner_comm, tfShift]
  congr 3
  push_cast
  ring_nf

theorem stft_congr {g g' f f' : Rd d → ℂ} (hg : g =ᵐ[volume] g') (hf : f =ᵐ[volume] f') :
    stft g f = stft g' f' := by
  funext z
  refine integral_congr_ae ?_
  filter_upwards [hf, tfShift_congr hg z] with t h₁ h₂
  rw [h₁, h₂]

theorem continuous_stft {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) :
    Continuous (stft g f) := by
  have h : stft g f = TauCeti.TimeFrequencyAnalysis.stft (hg.toLp g) (hf.toLp f) ∘
      Phase.toProd d := funext (stft_eq_tauCeti hg hf)
  rw [h]
  exact (TauCeti.TimeFrequencyAnalysis.continuous_stft _ _).comp (Phase.toProd d).continuous

theorem enorm_stft_le {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (z : Phase d) :
    ‖stft g f z‖ₑ ≤ eLpNorm g 2 * eLpNorm f 2 := by
  rw [stft_eq_tauCeti hg hf, ← Lp.eNorm_toLp hg, ← Lp.eNorm_toLp hf, ← ofReal_norm,
    ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (TauCeti.TimeFrequencyAnalysis.norm_stft_le _ _ _)

theorem memLp_stft {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) :
    MemLp (stft g f) 2 := by
  have h : stft g f = TauCeti.TimeFrequencyAnalysis.stft (hg.toLp g) (hf.toLp f) ∘
      Phase.toProd d := funext (stft_eq_tauCeti hg hf)
  rw [h]
  exact (TauCeti.TimeFrequencyAnalysis.memLp_stft _ _).comp_measurePreserving
    Phase.measurePreserving_toProd

private theorem integrable_mul_conj_tfShift {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (z : Phase d) : Integrable (fun t ↦ f t * conj (tfShift z g t)) :=
  hf.integrable_mul (memLp_tfShift hg z).star

theorem stft_add_right {g f h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (hh : MemLp h 2)
    (z : Phase d) : stft g (f + h) z = stft g f z + stft g h z := by
  simp only [stft, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_conj_tfShift hg hf z) (integrable_mul_conj_tfShift hg hh z)

theorem stft_smul_right (g : Rd d → ℂ) (c : ℂ) (f : Rd d → ℂ) (z : Phase d) :
    stft g (c • f) z = c * stft g f z := by
  simp only [stft, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul _ _

theorem stft_add_left {g h f : Rd d → ℂ} (hg : MemLp g 2) (hh : MemLp h 2) (hf : MemLp f 2)
    (z : Phase d) : stft (g + h) f z = stft g f z + stft h f z := by
  have h₁ (t : Rd d) : tfShift z (g + h) t = tfShift z g t + tfShift z h t := by
    simp only [tfShift, Pi.add_apply, mul_add]
  simp only [stft, h₁, map_add, mul_add]
  exact integral_add (integrable_mul_conj_tfShift hg hf z) (integrable_mul_conj_tfShift hh hf z)

theorem stft_smul_left (c : ℂ) (g f : Rd d → ℂ) (z : Phase d) :
    stft (c • g) f z = conj c * stft g f z := by
  have h₁ (t : Rd d) : tfShift z (c • g) t = c * tfShift z g t := by
    simp only [tfShift, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  simp only [stft, h₁, map_mul, mul_left_comm _ (conj c)]
  exact integral_const_mul _ _

/-- **The covariance property of the short-time Fourier transform.** -/
theorem stft_tfShift (g f : Rd d → ℂ) (z w : Phase d) :
    stft g (tfShift z f) w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        stft g f (w - z) := by
  rw [stft, stft, ← integral_add_right_eq_self _ z.pos, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h₁ : t + z.pos - w.pos = t - (w - z).pos := by
    rw [Phase.pos_sub]
    abel
  simp only [tfShift, add_sub_cancel_right, h₁, map_mul, ← Complex.exp_conj]
  rw [show ∀ a b c e : ℂ, a * b * (c * e) = (a * c) * (b * e) from fun a b c e ↦ by ring,
    ← Complex.exp_add]
  conv_rhs => rw [show ∀ a b c e : ℂ, a * (b * (c * e)) = (a * c) * (b * e) from
    fun a b c e ↦ by ring, ← Complex.exp_add]
  congr 2
  simp only [map_ofNat, Complex.conj_ofReal, Complex.conj_I, Phase.freq_sub, inner_add_right,
    inner_sub_left]
  push_cast
  ring_nf

/-- **Formula (10).** -/
theorem norm_stft_tfShift (g f : Rd d → ℂ) (z w : Phase d) :
    ‖stft g (tfShift z f) w‖ = ‖stft g f (w - z)‖ := by
  rw [stft_tfShift, norm_mul, norm_exp_neg_two_pi_I_mul, one_mul]

/-- The transform with a shifted window: `⟨f, π(w) π(z) g⟩`. -/
theorem norm_stft_tfShift_left (g f : Rd d → ℂ) (z w : Phase d) :
    ‖stft (tfShift z g) f w‖ = ‖stft g f (w + z)‖ := by
  have h : stft (tfShift z g) f w =
      conj (Complex.exp (-(2 * Real.pi * Complex.I * (⟪z.freq, w.pos⟫ : ℝ)))) *
        stft g f (w + z) := by
    rw [stft, stft, tfShift_tfShift, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_left_comm]
  rw [h, norm_mul, RCLike.norm_conj, norm_exp_neg_two_pi_I_mul, one_mul]

/-- Exchange of the window and the function. -/
theorem norm_stft_swap (g f : Rd d → ℂ) (z : Phase d) :
    ‖stft g f z‖ = ‖stft f g (-z)‖ := by
  have h : conj (stft g f z) = stft f (tfShift z g) 0 := by
    rw [stft, stft, tfShift_zero, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  rw [← RCLike.norm_conj, h, norm_stft_tfShift, zero_sub]

/-- **The orthogonality relations** (Moyal's identity). -/
theorem integral_stft_mul_conj_stft {g f k h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hk : MemLp k 2) (hh : MemLp h 2) :
    ∫ z, stft g f z * conj (stft k h z) =
      (∫ t, f t * conj (h t)) * ∫ t, k t * conj (g t) := by
  have key := TauCeti.TimeFrequencyAnalysis.integral_inner_stft (hk.toLp k) (hh.toLp h)
    (hg.toLp g) (hf.toLp f)
  have h₁ : inner ℂ (hh.toLp h) (hf.toLp f) = ∫ t, f t * conj (h t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, hf.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply]
  have h₂ : inner ℂ (hg.toLp g) (hk.toLp k) = ∫ t, k t * conj (g t) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hk.coeFn_toLp] with t a b
    rw [a, b, RCLike.inner_apply]
  rw [h₁, h₂] at key
  rw [← key, ← Phase.measurePreserving_toProd.integral_comp
    (Phase.toProd d).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [RCLike.inner_apply, stft_eq_tauCeti hg hf, stft_eq_tauCeti hk hh]
  rfl

/-- **Formula (9)**, for windows that are not normalized. -/
theorem eLpNorm_stft {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) :
    eLpNorm (stft g f) 2 = eLpNorm g 2 * eLpNorm f 2 := by
  have h : stft g f = TauCeti.TimeFrequencyAnalysis.stft (hg.toLp g) (hf.toLp f) ∘
      Phase.toProd d := funext (stft_eq_tauCeti hg hf)
  rw [h, eLpNorm_comp_measurePreserving
      (TauCeti.TimeFrequencyAnalysis.memLp_stft _ _).aestronglyMeasurable
      Phase.measurePreserving_toProd,
    ← eLpNorm_congr_ae (TauCeti.TimeFrequencyAnalysis.coeFn_analysis _ _), ← Lp.eNorm_def,
    ← Lp.eNorm_toLp hg, ← Lp.eNorm_toLp hf, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    TauCeti.TimeFrequencyAnalysis.norm_analysis, ENNReal.ofReal_mul (norm_nonneg _)]

/-- Change of windows: `⟨k, g⟩ V_h f(z) = ∫ V_g f(w) ⟨π(w) k, π(z) h⟩ dw`. -/
theorem integral_stft_mul_stft {g f k h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hk : MemLp k 2) (hh : MemLp h 2) (z : Phase d) :
    ∫ w, stft g f w * stft h (tfShift w k) z = stft h f z * ∫ t, k t * conj (g t) := by
  have h₁ (w : Phase d) : stft h (tfShift w k) z = conj (stft k (tfShift z h) w) := by
    rw [stft, stft, ← integral_conj]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  simp only [h₁]
  exact integral_stft_mul_conj_stft hg hf hk (memLp_tfShift hh z)

/-- Time–frequency shifts are strongly continuous on `L²`. -/
theorem tendsto_eLpNorm_tfShift_sub {g : Rd d → ℂ} (hg : MemLp g 2) (z : Phase d) :
    Tendsto (fun w : Phase d ↦ eLpNorm (tfShift w g - tfShift z g) 2) (𝓝 z) (𝓝 0) := by
  set G := hg.toLp g
  let S : Phase d → Lp ℂ 2 (volume : Measure (Rd d)) := fun w ↦
    TauCeti.TimeFrequencyAnalysis.shift (w.pos, w.freq) G
  have hS : Continuous S :=
    (TauCeti.TimeFrequencyAnalysis.continuous_shift G).comp (Phase.toProd d).continuous
  have hae (w : Phase d) : S w =ᵐ[volume] tfShift w g := by
    have hg' := (measurePreserving_sub_right volume w.pos).quasiMeasurePreserving.ae_eq_comp
      hg.coeFn_toLp
    filter_upwards [TauCeti.TimeFrequencyAnalysis.coeFn_shift (w.pos, w.freq) G, hg']
      with t h₁ h₂
    simp only [Function.comp_apply] at h₂
    rw [h₁, h₂, Real.fourierChar_apply, real_inner_comm, tfShift]
    congr 2
    push_cast
    ring_nf
  have h (w : Phase d) : eLpNorm (tfShift w g - tfShift z g) 2 = ‖S w - S z‖ₑ := by
    rw [Lp.eNorm_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (S w) (S z), hae w, hae z] with t h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, Pi.sub_apply, h₂, h₃]
  simp only [h]
  simpa using ((hS.tendsto z).sub_const (S z)).eNorm

/-- A function of `L²` is `0` if its transform is `0`. -/
theorem ae_eq_zero_of_stft_eq_zero {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hg0 : ¬ g =ᵐ[volume] 0) (h : ∀ z, stft g f z = 0) : f =ᵐ[volume] 0 := by
  have h₁ := eLpNorm_stft hg hf
  have h₂ : stft g f = 0 := funext h
  rw [h₂, eLpNorm_zero, eq_comm, mul_eq_zero] at h₁
  rcases h₁ with h₁ | h₁
  · exact absurd ((eLpNorm_eq_zero_iff two_ne_zero).1 h₁) hg0
  · exact (eLpNorm_eq_zero_iff two_ne_zero).1 h₁

end GaborDeformation
