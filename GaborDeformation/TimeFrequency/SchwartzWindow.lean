/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.Shift
public import TauCeti.Analysis.Distribution.SchwartzSpace.PartialFourier
public import TauCeti.Analysis.Distribution.SchwartzSpace.Prod
import TauCeti.Analysis.Distribution.TemperateGrowth

/-!
# The short-time Fourier transform of Schwartz functions

For a Schwartz window the transform is a continuous linear map from `𝓢(ℝ^d)` to `𝓢(ℝ^{2d})`.

## Implementation notes

* In `exists_stftCLM` one linear equivalence `(x, t) ↦ (t - x, t)` from `WithLp 2 (ℝ^d × ℝ^d)` to
  `ℝ^d × ℝ^d` joins the tensor product to the partial Fourier transform.
* The Schwartz function of norm `1` is a normalized bump function.
* The elementary facts on nonzero Schwartz windows that the later files share are here too.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ}

/-- `conjShift z φ` is the conjugate of `π(z) φ`. -/
theorem conjShift_apply (z : Phase d) (φ : 𝓢(Rd d, ℂ)) (t : Rd d) :
    conjShift z φ t = conj (tfShift z φ t) := by
  have h : (fun t : Rd d ↦
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪Phase.freq z, t⟫ : ℝ)))).HasTemperateGrowth := by
    convert Function.hasTemperateGrowth_exp_inner_mul_I (-(2 * Real.pi) • Phase.freq z) using 3
    rw [real_inner_smul_right, real_inner_comm]
    push_cast
    ring
  rw [conjShift, SchwartzMap.smulLeftCLM_apply_apply h]
  simp [tfShift, SchwartzMap.compSubConstCLM_apply, SchwartzMap.postcompCLM_apply,
    ← Complex.exp_conj, Complex.conj_ofReal, map_ofNat]

/-- The shift `π(z) φ` of a Schwartz function is a Schwartz function. -/
theorem exists_schwartz_eq_tfShift (z : Phase d) (φ : 𝓢(Rd d, ℂ)) :
    ∃ ψ : 𝓢(Rd d, ℂ), ⇑ψ = tfShift z φ := by
  have h : (fun t : Rd d ↦
      Complex.exp (2 * Real.pi * Complex.I * (⟪Phase.freq z, t⟫ : ℝ))).HasTemperateGrowth := by
    convert Function.hasTemperateGrowth_exp_inner_mul_I ((2 * Real.pi) • Phase.freq z) using 3
    rw [real_inner_smul_right, real_inner_comm]
    push_cast
    ring
  refine ⟨SchwartzMap.smulLeftCLM ℂ
    (fun t : Rd d ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪Phase.freq z, t⟫ : ℝ)))
    (SchwartzMap.compSubConstCLM ℂ (Phase.pos z) φ), ?_⟩
  funext t
  rw [SchwartzMap.smulLeftCLM_apply_apply h]
  rfl

/-- The conjugate of `conjShift z φ` is the shift `π(z) φ`. -/
theorem conj_conjShift (z : Phase d) (φ : 𝓢(Rd d, ℂ)) (t : Rd d) :
    conj (conjShift z φ t) = tfShift z φ t := by
  rw [conjShift_apply, Complex.conj_conj]

/-- A nonzero Schwartz function is not `0` almost everywhere. -/
theorem not_ae_eq_zero_of_ne_zero {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) : ¬ ⇑φ =ᵐ[volume] 0 :=
  fun h ↦ hφ (DFunLike.coe_injective
    ((Continuous.ae_eq_iff_eq volume φ.continuous continuous_zero).1 h))

/-- The `L²` norm of a nonzero Schwartz window is positive. -/
theorem integral_norm_sq_pos_of_ne_zero {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) :
    0 < ∫ t, ‖φ t‖ ^ 2 := by
  have hi : Integrable (fun t ↦ ‖φ t‖ ^ 2) :=
    (φ.memLp 2 two_ne_zero).integrable_norm_pow two_ne_zero
  rw [integral_pos_iff_support_of_nonneg (fun t ↦ sq_nonneg _) hi]
  obtain ⟨t, ht⟩ : ∃ t, φ t ≠ 0 := by
    by_contra h
    exact hφ (SchwartzMap.ext fun t ↦ by simpa using not_not.1 (not_exists.1 h t))
  refine IsOpen.measure_pos volume ?_ ⟨t, by simpa using ht⟩
  exact ((φ.continuous.norm).pow 2).isOpen_support

/-- The integral of `φ conj φ` is not `0` for a nonzero Schwartz window `φ`. -/
theorem integral_mul_conj_self_ne_zero {φ : 𝓢(Rd d, ℂ)} (hφ : φ ≠ 0) :
    ∫ t, φ t * conj (φ t) ≠ 0 := by
  rw [integral_mul_conj_self]
  exact Complex.ofReal_ne_zero.2 (integral_norm_sq_pos_of_ne_zero hφ).ne'

/-- There is a Schwartz function of norm `1` in `L²`; in particular it is not `0`. -/
theorem exists_schwartz_eLpNorm_two_eq_one (d : ℕ) :
    ∃ φ : 𝓢(Rd d, ℂ), φ ≠ 0 ∧ eLpNorm φ 2 = 1 := by
  let b : ContDiffBump (0 : Rd d) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : HasCompactSupport fun t ↦ (b t : ℂ) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t ↦ (b t : ℂ) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  set φ : 𝓢(Rd d, ℂ) := hc.toSchwartzMap hs
  have hφ : φ ≠ 0 := by
    intro h
    have h0 : φ 0 = 0 := by rw [h]; rfl
    have h1 : φ 0 = 1 := by
      change (b 0 : ℂ) = 1
      rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le), Complex.ofReal_one]
    exact one_ne_zero (h1.symm.trans h0)
  have htop : eLpNorm φ 2 ≠ ∞ := (φ.eLpNorm_lt_top 2).ne
  have h0 : eLpNorm φ 2 ≠ 0 := by
    rw [Ne, eLpNorm_eq_zero_iff two_ne_zero]
    exact not_ae_eq_zero_of_ne_zero hφ
  have hr : 0 < (eLpNorm φ 2).toReal := ENNReal.toReal_pos h0 htop
  set c : ℂ := Complex.ofReal ((eLpNorm φ 2).toReal)⁻¹
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hr.ne')
  refine ⟨c • φ, smul_ne_zero hc0 hφ, ?_⟩
  have hce : ‖c‖ₑ = (eLpNorm φ 2)⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_toReal htop]
  change eLpNorm (c • ⇑φ) 2 = 1
  rw [eLpNorm_const_smul, hce, ENNReal.inv_mul_cancel h0 htop]

/-- The identification of the phase space with `WithLp 2 (ℝ^d × ℝ^d)`. -/
private def phaseWithLp (d : ℕ) : Phase d ≃L[ℝ] WithLp 2 (Rd d × Rd d) :=
  (Phase.toProd d).trans (WithLp.prodContinuousLinearEquiv 2 ℝ (Rd d) (Rd d)).symm

/-- The change of variables `(x, t) ↦ (t - x, t)`. -/
private def shearCLE (d : ℕ) : WithLp 2 (Rd d × Rd d) ≃L[ℝ] Rd d × Rd d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Rd d) (Rd d)).trans
    (ContinuousLinearEquiv.ofContinuousLinearMap
      ((ContinuousLinearMap.snd ℝ (Rd d) (Rd d) - ContinuousLinearMap.fst ℝ (Rd d) (Rd d)).prod
        (ContinuousLinearMap.snd ℝ (Rd d) (Rd d)))
      ((ContinuousLinearMap.snd ℝ (Rd d) (Rd d) - ContinuousLinearMap.fst ℝ (Rd d) (Rd d)).prod
        (ContinuousLinearMap.snd ℝ (Rd d) (Rd d)))
      (by ext p <;> simp) (by ext p <;> simp))

/-- For a Schwartz window `φ` the map `ψ ↦ V_φ ψ` is a continuous linear map from `𝓢(ℝ^d)` to
`𝓢(ℝ^{2d})`. -/
theorem exists_stftCLM (φ : 𝓢(Rd d, ℂ)) :
    ∃ V : 𝓢(Rd d, ℂ) →L[ℂ] 𝓢(Phase d, ℂ), ∀ ψ : 𝓢(Rd d, ℂ), ⇑(V ψ) = stft φ ψ := by
  set Φ : 𝓢(Rd d, ℂ) := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ with hΦ
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (phaseWithLp d) ∘L
    SchwartzMap.partialFourierSnd ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (shearCLE d) ∘L
    SchwartzMap.prodSMulCLM Φ, fun ψ ↦ funext fun z ↦ ?_⟩
  simp only [ContinuousLinearMap.comp_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.coe_partialFourierSnd, Real.partialFourierSnd_apply, Real.fourier_eq, stft]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [SchwartzMap.prodSMulCLM_apply, SchwartzMap.prodSMul_apply]
  change Real.fourierChar (-⟪t, z.freq⟫) • (Φ (t - z.pos) • ψ t) = ψ t * conj (tfShift z φ t)
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, smul_eq_mul, real_inner_comm,
    tfShift, map_mul,
    ← Complex.exp_conj, hΦ, SchwartzMap.postcompCLM_apply]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
  push_cast
  ring_nf

/-- The integral of a Schwartz function on the phase space against the conjugate shifts of `φ` is a
continuous linear map from `𝓢(ℝ^{2d})` to `𝓢(ℝ^d)`. -/
theorem exists_synthesisCLM (φ : 𝓢(Rd d, ℂ)) :
    ∃ S : 𝓢(Phase d, ℂ) →L[ℂ] 𝓢(Rd d, ℂ), ∀ (Ψ : 𝓢(Phase d, ℂ)) (t : Rd d),
      S Ψ t = ∫ z, Ψ z * conjShift z φ t := by
  set Φ : 𝓢(Rd d, ℂ) := SchwartzMap.postcompCLM (Complex.conjCLE : ℂ →L[ℝ] ℂ) φ with hΦ
  set g : WithLp 2 (Rd d × Rd d) → ℂ := fun p ↦ Φ (p.snd - p.fst)
  have hgt : g.HasTemperateGrowth := by
    have e : g = Φ ∘ ⇑(ContinuousLinearMap.fst ℝ (Rd d) (Rd d) ∘L
        (shearCLE d : WithLp 2 (Rd d × Rd d) →L[ℝ] Rd d × Rd d)) := rfl
    rw [e]
    exact Φ.hasTemperateGrowth.comp (ContinuousLinearMap.hasTemperateGrowth _)
  set ι : Rd d →L[ℝ] WithLp 2 (Rd d × Rd d) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Rd d) (Rd d)).symm :
      Rd d × Rd d →L[ℝ] WithLp 2 (Rd d × Rd d)) ∘L ContinuousLinearMap.inr ℝ (Rd d) (Rd d)
  have hanti : AntilipschitzWith 1 ι := by
    refine ι.antilipschitz_of_bound (K := 1) fun t ↦ ?_
    have : ‖ι t‖ = ‖t‖ := by
      change ‖WithLp.toLp 2 ((0 : Rd d), t)‖ = ‖t‖
      rw [WithLp.norm_toLp_snd]
    rw [this, NNReal.coe_one, one_mul]
  refine ⟨SchwartzMap.compCLMOfAntilipschitz ℂ ι.hasTemperateGrowth hanti ∘L
    SchwartzMap.partialFourierFst ∘L SchwartzMap.smulLeftCLM ℂ g ∘L
    SchwartzMap.partialFourierSnd ∘L
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (phaseWithLp d).symm, fun Ψ t ↦ ?_⟩
  set H : 𝓢(WithLp 2 (Rd d × Rd d), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (phaseWithLp d).symm Ψ with hH
  have hint : Integrable fun z : Phase d ↦ Ψ z * conjShift z φ t := by
    have hm : Continuous fun z : Phase d ↦ conjShift z φ t := by
      simp only [conjShift_apply, tfShift]
      fun_prop
    refine Ψ.integrable.mul_bdd (c := SchwartzMap.seminorm ℂ 0 0 φ) hm.aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [conjShift_apply, RCLike.norm_conj, norm_tfShift_apply]
    exact φ.norm_le_seminorm ℂ _
  have hmp := Phase.measurePreserving_toProd (d := d)
  have hemb := (Phase.toProd d).toHomeomorph.measurableEmbedding
  have hint' : Integrable fun p : Rd d × Rd d ↦
      Ψ ((Phase.toProd d).symm p) * conjShift ((Phase.toProd d).symm p) φ t := by
    refine (hmp.integrable_comp_emb hemb).1 (hint.congr (.of_forall fun z ↦ ?_))
    simp [Function.comp_apply]
  have hsplit : ∫ z, Ψ z * conjShift z φ t = ∫ x : Rd d, ∫ ξ : Rd d,
      Ψ ((Phase.toProd d).symm (x, ξ)) * conjShift ((Phase.toProd d).symm (x, ξ)) φ t := by
    rw [integral_integral hint', ← Measure.volume_eq_prod, ← hmp.integral_comp hemb]
    simp
  rw [hsplit]
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.compCLMOfAntilipschitz_apply,
    Function.comp_apply, SchwartzMap.coe_partialFourierFst, Real.partialFourierFst_apply,
    Real.fourier_eq, ← hH]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  change Real.fourierChar (-⟪x, (0 : Rd d)⟫) •
    (SchwartzMap.smulLeftCLM ℂ g (SchwartzMap.partialFourierSnd H)) (WithLp.toLp 2 (x, t)) = _
  rw [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    SchwartzMap.smulLeftCLM_apply_apply hgt, SchwartzMap.coe_partialFourierSnd,
    Real.partialFourierSnd_apply, Real.fourier_eq, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  change Φ (t - x) • Real.fourierChar (-⟪ξ, t⟫) • Ψ ((Phase.toProd d).symm (x, ξ)) =
    Ψ ((Phase.toProd d).symm (x, ξ)) * conjShift (Phase.mk x ξ) φ t
  rw [show (Phase.toProd d).symm (x, ξ) = Phase.mk x ξ from rfl, conjShift_apply, tfShift,
    Phase.pos_mk, Phase.freq_mk, map_mul, ← Complex.exp_conj, hΦ, SchwartzMap.postcompCLM_apply,
    Circle.smul_def, Real.fourierChar_apply, real_inner_comm]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
  push_cast
  ring_nf

/-- For Schwartz `φ` and `ψ` the transform `V_φ ψ` is in every `L^p`. -/
theorem memLp_stft_schwartz (φ ψ : 𝓢(Rd d, ℂ)) (p : ℝ≥0∞) (hp : p ≠ 0) :
    MemLp (stft φ ψ) p := by
  obtain ⟨V, hV⟩ := exists_stftCLM φ
  exact hV ψ ▸ (V ψ).memLp p hp

end GaborDeformation
