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
  sorry

@[simp] theorem Phase.freq_mk (x ξ : Rd d) : (Phase.mk x ξ).freq = ξ := by
  sorry

@[simp] theorem Phase.mk_pos_freq (z : Phase d) : Phase.mk z.pos z.freq = z := by
  sorry

@[simp] theorem Phase.pos_add (z w : Phase d) : (z + w).pos = z.pos + w.pos := by
  sorry

@[simp] theorem Phase.freq_add (z w : Phase d) : (z + w).freq = z.freq + w.freq := by
  sorry

@[simp] theorem Phase.pos_neg (z : Phase d) : (-z).pos = -z.pos := by
  sorry

@[simp] theorem Phase.freq_neg (z : Phase d) : (-z).freq = -z.freq := by
  sorry

@[simp] theorem Phase.pos_sub (z w : Phase d) : (z - w).pos = z.pos - w.pos := by
  sorry

@[simp] theorem Phase.freq_sub (z w : Phase d) : (z - w).freq = z.freq - w.freq := by
  sorry

theorem Phase.norm_sq (z : Phase d) : ‖z‖ ^ 2 = ‖z.pos‖ ^ 2 + ‖z.freq‖ ^ 2 := by
  sorry

/-- The map `z ↦ (x, ξ)` from the phase space to `ℝ^d × ℝ^d`. -/
def Phase.toProd (d : ℕ) : Phase d ≃L[ℝ] Rd d × Rd d :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦ (z.pos, z.freq)
      invFun := fun p ↦ Phase.mk p.1 p.2
      map_add' := by sorry
      map_smul' := by sorry
      left_inv := by sorry
      right_inv := by sorry }

/-- The identification of the phase space with `ℝ^d × ℝ^d` preserves the volume. -/
theorem Phase.measurePreserving_toProd :
    MeasurePreserving (Phase.toProd d) volume (volume : Measure (Rd d × Rd d)) := by
  sorry

/-! ## Time–frequency shifts -/

theorem norm_tfShift_apply (z : Phase d) (f : Rd d → ℂ) (t : Rd d) :
    ‖tfShift z f t‖ = ‖f (t - z.pos)‖ := by
  sorry

theorem memLp_tfShift {p : ℝ≥0∞} {f : Rd d → ℂ} (hf : MemLp f p) (z : Phase d) :
    MemLp (tfShift z f) p := by
  sorry

theorem eLpNorm_tfShift (p : ℝ≥0∞) {f : Rd d → ℂ} (hf : AEStronglyMeasurable f) (z : Phase d) :
    eLpNorm (tfShift z f) p = eLpNorm f p := by
  sorry

@[simp] theorem tfShift_zero (f : Rd d → ℂ) : tfShift (0 : Phase d) f = f := by
  sorry

theorem tfShift_congr {f h : Rd d → ℂ} (hfh : f =ᵐ[volume] h) (z : Phase d) :
    tfShift z f =ᵐ[volume] tfShift z h := by
  sorry

/-- **The commutation rule (7).** -/
theorem tfShift_tfShift (z w : Phase d) (f : Rd d → ℂ) :
    tfShift z (tfShift w f) =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪w.freq, z.pos⟫ : ℝ))) • tfShift (z + w) f := by
  sorry

/-! ## The short-time Fourier transform -/

/-- The transform of functions is the one of Tau Ceti for their classes in `L²`. -/
theorem stft_eq_tauCeti {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (z : Phase d) :
    stft g f z = TauCeti.TimeFrequencyAnalysis.stft (hg.toLp g) (hf.toLp f) (z.pos, z.freq) := by
  sorry

theorem stft_congr {g g' f f' : Rd d → ℂ} (hg : g =ᵐ[volume] g') (hf : f =ᵐ[volume] f') :
    stft g f = stft g' f' := by
  sorry

theorem continuous_stft {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) :
    Continuous (stft g f) := by
  sorry

theorem enorm_stft_le {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (z : Phase d) :
    ‖stft g f z‖ₑ ≤ eLpNorm g 2 * eLpNorm f 2 := by
  sorry

theorem memLp_stft {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) :
    MemLp (stft g f) 2 := by
  sorry

theorem stft_add_right {g f h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) (hh : MemLp h 2)
    (z : Phase d) : stft g (f + h) z = stft g f z + stft g h z := by
  sorry

theorem stft_smul_right (g : Rd d → ℂ) (c : ℂ) (f : Rd d → ℂ) (z : Phase d) :
    stft g (c • f) z = c * stft g f z := by
  sorry

theorem stft_add_left {g h f : Rd d → ℂ} (hg : MemLp g 2) (hh : MemLp h 2) (hf : MemLp f 2)
    (z : Phase d) : stft (g + h) f z = stft g f z + stft h f z := by
  sorry

theorem stft_smul_left (c : ℂ) (g f : Rd d → ℂ) (z : Phase d) :
    stft (c • g) f z = conj c * stft g f z := by
  sorry

/-- **The covariance property of the short-time Fourier transform.** -/
theorem stft_tfShift (g f : Rd d → ℂ) (z w : Phase d) :
    stft g (tfShift z f) w =
      Complex.exp (-(2 * Real.pi * Complex.I * (⟪(w - z).freq, z.pos⟫ : ℝ))) *
        stft g f (w - z) := by
  sorry

/-- **Formula (10).** -/
theorem norm_stft_tfShift (g f : Rd d → ℂ) (z w : Phase d) :
    ‖stft g (tfShift z f) w‖ = ‖stft g f (w - z)‖ := by
  sorry

/-- The transform with a shifted window: `⟨f, π(w) π(z) g⟩`. -/
theorem norm_stft_tfShift_left (g f : Rd d → ℂ) (z w : Phase d) :
    ‖stft (tfShift z g) f w‖ = ‖stft g f (w + z)‖ := by
  sorry

/-- Exchange of the window and the function. -/
theorem norm_stft_swap (g f : Rd d → ℂ) (z : Phase d) :
    ‖stft g f z‖ = ‖stft f g (-z)‖ := by
  sorry

/-- **The orthogonality relations** (Moyal's identity). -/
theorem integral_stft_mul_conj_stft {g f k h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hk : MemLp k 2) (hh : MemLp h 2) :
    ∫ z, stft g f z * conj (stft k h z) =
      (∫ t, f t * conj (h t)) * ∫ t, k t * conj (g t) := by
  sorry

/-- **Formula (9)**, for windows that are not normalized. -/
theorem eLpNorm_stft {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2) :
    eLpNorm (stft g f) 2 = eLpNorm g 2 * eLpNorm f 2 := by
  sorry

/-- Change of windows: `⟨k, g⟩ V_h f(z) = ∫ V_g f(w) ⟨π(w) k, π(z) h⟩ dw`. -/
theorem integral_stft_mul_stft {g f k h : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hk : MemLp k 2) (hh : MemLp h 2) (z : Phase d) :
    ∫ w, stft g f w * stft h (tfShift w k) z = stft h f z * ∫ t, k t * conj (g t) := by
  sorry

/-- Time–frequency shifts are strongly continuous on `L²`. -/
theorem tendsto_eLpNorm_tfShift_sub {g : Rd d → ℂ} (hg : MemLp g 2) (z : Phase d) :
    Tendsto (fun w : Phase d ↦ eLpNorm (tfShift w g - tfShift z g) 2) (𝓝 z) (𝓝 0) := by
  sorry

/-- A function of `L²` is `0` if its transform is `0`. -/
theorem ae_eq_zero_of_stft_eq_zero {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (hg0 : ¬ g =ᵐ[volume] 0) (h : ∀ z, stft g f z = 0) : f =ᵐ[volume] 0 := by
  sorry

end GaborDeformation
