/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Wilson.Line
public import GaborDeformation.TimeFrequency.SchwartzWindow
import TauCeti.Analysis.InnerProductSpace.L2.Pi

/-!
# Wilson bases of `L²(ℝ^d)` (Appendix A.2)

The tensor products of the functions of the line form an orthonormal basis of `L²(ℝ^d)` of the form
(51).

## Implementation notes

Parseval's identity uses the product Hilbert basis `TauCeti.piHilbertBasis` of the basis of the
line, instead of an induction on `d`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

/-- **A Wilson basis** of `L²(ℝ^d)`, formula (51): an orthonormal basis of functions
`w_γ = ∑_σ α_{γ,σ} π(γ₁, σ γ₂) g`, `γ ∈ Γ ⊆ ½ℤ^d × ℕ^d`, with bounded coefficients. -/
structure IsWilsonBasis {d : ℕ} (g : Rd d → ℂ) (Γ : Set (Phase d)) (w : Γ → Rd d → ℂ) : Prop where
  subset : ∀ γ ∈ Γ, ∀ i, (∃ n : ℤ, γ.pos i = n / 2) ∧ ∃ l : ℕ, γ.freq i = l
  exists_coeff : ∃ (α : Γ → (Fin d → ℤˣ) → ℂ) (C : ℝ), (∀ γ σ, ‖α γ σ‖ ≤ C) ∧
    ∀ γ, w γ = ∑ σ : Fin d → ℤˣ,
      α γ σ • tfShift (Phase.mk (γ : Phase d).pos (reflect σ (γ : Phase d).freq)) g
  integral_sq : ∀ γ, ∫ t, w γ t * conj (w γ t) = 1
  integral_eq_zero : ∀ γ γ', γ ≠ γ' → ∫ t, w γ t * conj (w γ' t) = 0
  parseval : ∀ f : Rd d → ℂ, MemLp f 2 →
    ∑' γ, ‖∫ t, f t * conj (w γ t)‖ₑ ^ 2 = eLpNorm f 2 ^ 2

namespace Wilson

/-- The classes in `L²` of the functions of the line. -/
private def lineLp (q : Index) : Lp ℂ 2 (volume : Measure ℝ) := (memLp_lineFun q).toLp _

/-- The scalar product with a function of the system is the integral against it. -/
private theorem inner_lineLp (q : Index) (h : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (lineLp q) h = ∫ x, h x * lineFun q x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_lineFun q).coeFn_toLp] with x hx
  rw [lineLp, hx, RCLike.inner_apply, Complex.conj_ofReal]

/-- The classes of the functions of the line are orthonormal. -/
private theorem orthonormal_lineLp : Orthonormal ℂ lineLp := by
  classical
  rw [orthonormal_iff_ite]
  intro q r
  have h : inner ℂ (lineLp q) (lineLp r) = ((∫ x, lineFun q x * lineFun r x : ℝ) : ℂ) := by
    rw [inner_lineLp, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_lineFun r).coeFn_toLp] with x hx
    rw [lineLp, hx, Complex.ofReal_mul, mul_comm]
  rw [h, integral_lineFun_mul_lineFun]
  split_ifs <;> simp

/-- Only `0` is orthogonal to all the functions of the line. -/
private theorem orthogonal_lineLp : (Submodule.span ℂ (range lineLp))ᗮ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun h hh ↦ ?_
  rw [Submodule.mem_orthogonal] at hh
  have h0 : ∀ q : Index, ∫ x, h x * lineFun q x = 0 := fun q ↦ by
    rw [← inner_lineLp]
    exact hh _ (Submodule.subset_span ⟨q, rfl⟩)
  have := tsum_integral_mul_lineFun_sq (Lp.memLp h)
  simp only [h0, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    tsum_zero] at this
  rw [← norm_eq_zero, Lp.norm_def, (pow_eq_zero_iff two_ne_zero).1 this.symm, ENNReal.toReal_zero]

/-- The Wilson basis of the line as a Hilbert basis of `L²(ℝ)`. -/
private def lineBasis : HilbertBasis Index ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_lineLp orthogonal_lineLp

/-- The point `(n/2, l)` of the phase space. -/
private def point {d : ℕ} (k : Fin d → Index) : Phase d :=
  Phase.mk (WithLp.toLp 2 fun i ↦ ((k i).val.1 : ℝ) / 2)
    (WithLp.toLp 2 fun i ↦ ((k i).val.2 : ℝ))

/-- Different multi-indices give different points of the phase space. -/
private theorem point_injective (d : ℕ) : Function.Injective (point (d := d)) := by
  intro k k' h
  have h1 := congrArg Phase.pos h
  have h2 := congrArg Phase.freq h
  simp only [point, Phase.pos_mk, Phase.freq_mk] at h1 h2
  funext i
  have h3 := congrArg (fun v : Rd d ↦ v i) h1
  have h4 := congrArg (fun v : Rd d ↦ v i) h2
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact_mod_cast (div_left_inj₀ (two_ne_zero' ℝ)).1 h3
  · exact Nat.cast_injective (R := ℝ) h4

/-- The tensor product of functions of the line. -/
private def tensorFun {d : ℕ} (k : Fin d → Index) (t : Rd d) : ℂ := ∏ i, (lineFun (k i) (t i) : ℂ)

/-- The integral over `ℝ^d` with the Euclidean structure is the integral in coordinates. -/
private theorem integral_comp_ofLp {d : ℕ} (F : (Fin d → ℝ) → ℂ) :
    ∫ t : Rd d, F t.ofLp = ∫ x, F x :=
  (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding F

/-- The scalar product of two tensor products is the product of the scalar products. -/
private theorem integral_tensorFun_mul {d : ℕ} (k k' : Fin d → Index) :
    ∫ t, tensorFun k t * conj (tensorFun k' t)
      = ∏ i, ((∫ x, lineFun (k i) x * lineFun (k' i) x : ℝ) : ℂ) := by
  have h : ∀ t : Rd d, tensorFun k t * conj (tensorFun k' t)
      = ∏ i, ((lineFun (k i) (t.ofLp i) * lineFun (k' i) (t.ofLp i) : ℝ) : ℂ) := fun t ↦ by
    simp only [tensorFun, map_prod, Complex.conj_ofReal, ← Finset.prod_mul_distrib,
      Complex.ofReal_mul]
  simp_rw [h]
  rw [integral_comp_ofLp fun x ↦ ∏ i, ((lineFun (k i) (x i) * lineFun (k' i) (x i) : ℝ) : ℂ),
    integral_fintype_prod_volume_eq_prod
      (fun i x ↦ ((lineFun (k i) x * lineFun (k' i) x : ℝ) : ℂ))]
  exact Finset.prod_congr rfl fun i _ ↦ integral_complex_ofReal

/-- Parseval's identity for the tensor products. -/
private theorem tsum_tensorFun {d : ℕ} {f : Rd d → ℂ} (hf : MemLp f 2) :
    ∑' k : Fin d → Index, ‖∫ t, f t * conj (tensorFun k t)‖ₑ ^ 2 = eLpNorm f 2 ^ 2 := by
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  set f' : (Fin d → ℝ) → ℂ := fun x ↦ f (WithLp.toLp 2 x)
  have hf'' : MemLp f' 2 (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) :=
    hf.comp_measurePreserving hmp
  have hnorm : eLpNorm f' 2 (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)) = eLpNorm f 2 :=
    eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
  set F := hf''.toLp f'
  set b := TauCeti.piHilbertBasis fun _ : Fin d ↦ lineBasis
  have hb : ∀ k : Fin d → Index, inner ℂ (b k) F = ∫ t, f t * conj (tensorFun k t) := by
    intro k
    have h1 : ⇑(b k) =ᵐ[Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)]
        fun x ↦ ∏ i, (lineFun (k i) (x i) : ℂ) := by
      refine TauCeti.coeFn_piHilbertBasis_of_ae_eq (fun _ : Fin d ↦ lineBasis)
        (k := k) (f := fun i x ↦ (lineFun (k i) x : ℂ)) fun i ↦ ?_
      rw [lineBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
      exact (memLp_lineFun (k i)).coeFn_toLp
    have h2 : ∫ t, f t * conj (tensorFun k t)
        = ∫ x, f' x * conj (∏ i, (lineFun (k i) (x i) : ℂ)) :=
      integral_comp_ofLp fun x ↦ f' x * conj (∏ i, (lineFun (k i) (x i) : ℂ))
    rw [h2, L2.inner_def, volume_pi]
    refine integral_congr_ae ?_
    filter_upwards [h1, hf''.coeFn_toLp] with x hx hx'
    rw [hx, hx', RCLike.inner_apply]
  have hsum := (b.hasSum_inner_mul_inner F F).tsum_eq
  have hterm : ∀ k, inner ℂ F (b k) * inner ℂ (b k) F = ((‖inner ℂ (b k) F‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rw [← inner_conj_symm F, RCLike.conj_mul]
    norm_cast
  have hs : Summable fun k ↦ ‖inner ℂ (b k) F‖ ^ 2 := by
    have := (b.hasSum_inner_mul_inner F F).summable
    simp_rw [hterm] at this
    exact Complex.summable_ofReal.1 this
  simp_rw [hterm] at hsum
  rw [← Complex.ofReal_tsum, inner_self_eq_norm_sq_to_K] at hsum
  have h3 : ∑' k, ‖inner ℂ (b k) F‖ ^ 2 = ‖F‖ ^ 2 := Complex.ofReal_injective (by
    rw [Complex.ofReal_pow]; exact hsum)
  have h4 : ‖F‖ₑ = eLpNorm f 2 := by rw [Lp.eNorm_def, eLpNorm_congr_ae hf''.coeFn_toLp, hnorm]
  simp_rw [← hb]
  rw [← h4, ← ofReal_norm F, ← ENNReal.ofReal_pow (norm_nonneg _), ← h3,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg _) hs]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The coefficient of `e^{2πiσlx} g(x - n/2)` in the function with index `(n, l)`. -/
private def coeff (q : Index) (σ : ℤˣ) : ℂ :=
  if q.val.2 = 0 then 1 / 2
  else if Even (q.val.1 + q.val.2) then √2 / 2
  else ((σ : ℤ) : ℂ) * (-(Complex.I * (√2 / 2)))

/-- The coefficients have modulus at most `1`. -/
private theorem norm_coeff_le (q : Index) (σ : ℤˣ) : ‖coeff q σ‖ ≤ 1 := by
  have h : √2 / 2 ≤ 1 := by
    rw [div_le_one two_pos, Real.sqrt_le_left zero_le_two]
    norm_num
  have h' : ‖((√2 : ℂ) / 2)‖ = √2 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), RCLike.norm_ofNat]
  have hσ : ‖(((σ : ℤ) : ℂ))‖ = 1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  unfold coeff
  split_ifs
  · norm_num
  · rwa [h']
  · rwa [norm_mul, hσ, one_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, h']

/-- Formula (51) on the line. -/
private theorem lineFun_eq_sum (q : Index) (x : ℝ) :
    (lineFun q x : ℂ) = ∑ σ : ℤˣ, coeff q σ *
      Complex.exp (2 * Real.pi * Complex.I * ((((σ : ℤ) : ℝ) * q.val.2 * x : ℝ) : ℂ)) *
      window (x - q.val.1 / 2) := by
  have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((q.val.2 : ℂ) * x))
      = Complex.cos (2 * Real.pi * q.val.2 * x) +
        Complex.sin (2 * Real.pi * q.val.2 * x) * Complex.I := by
    rw [← Complex.exp_mul_I]; congr 1; ring
  have h2 : Complex.exp (2 * Real.pi * Complex.I * -((q.val.2 : ℂ) * x))
      = Complex.cos (2 * Real.pi * q.val.2 * x) -
        Complex.sin (2 * Real.pi * q.val.2 * x) * Complex.I := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * -((q.val.2 : ℂ) * x)
      = -(2 * Real.pi * q.val.2 * x) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg]
    ring
  rw [hu, Finset.sum_pair (by decide)]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast, h1, h2, lineFun, coeff]
  split_ifs with h0 hp
  · simp only [h0, CharP.cast_eq_zero, mul_zero, Complex.cos_zero, Complex.sin_zero,
      zero_mul]
    push_cast
    ring
  · push_cast
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

/-- The character of a reflected frequency is the product of the characters of the coordinates. -/
private theorem exp_inner_reflect {d : ℕ} (σ : Fin d → ℤˣ) (k : Fin d → Index) (t : Rd d) :
    Complex.exp (2 * Real.pi * Complex.I *
        (⟪reflect σ (point k).freq, t⟫ : ℝ)) = ∏ i, Complex.exp (2 * Real.pi * Complex.I *
      (((((σ i : ℤ) : ℝ) * (k i).val.2 * t i : ℝ)) : ℂ)) := by
  rw [← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
  congr 3
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [reflect, point, Phase.freq_mk, RCLike.inner_apply, conj_trivial]
  ring

/-- Formula (51) for the tensor products. -/
private theorem tensorFun_eq_sum {d : ℕ} (g : Rd d → ℂ)
    (hg : ∀ t, g t = ∏ i, (window (t i) : ℂ)) (k : Fin d → Index) :
    tensorFun k = ∑ σ : Fin d → ℤˣ, (∏ i, coeff (k i) (σ i)) •
      tfShift (Phase.mk (point k).pos (reflect σ (point k).freq)) g := by
  funext t
  simp only [tensorFun, lineFun_eq_sum]
  rw [Fintype.prod_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, tfShift, Phase.pos_mk, Phase.freq_mk, exp_inner_reflect, hg,
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
  congr 3 with i

/-- The tensor product of the windows is a Schwartz function. -/
private theorem exists_window (d : ℕ) :
    ∃ g : 𝓢(Rd d, ℂ), ∀ t, g t = ∏ i, (window (t i) : ℂ) := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun t : Rd d ↦ ∏ i, (window (t i) : ℂ) := by
    refine contDiff_prod fun i _ ↦ Complex.ofRealCLM.contDiff.comp ?_
    exact contDiff_window.comp (contDiff_piLp_apply 2)
  have hc : HasCompactSupport fun t : Rd d ↦ ∏ i, (window (t i) : ℂ) := by
    refine HasCompactSupport.intro
      ((isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image
        (PiLp.continuous_toLp 2 fun _ : Fin d ↦ ℝ)) fun t ht ↦ ?_
    by_contra h
    refine ht ⟨t.ofLp, fun i _ ↦ ?_, rfl⟩
    have hi : window (t i) ≠ 0 := fun h0 ↦
      h (Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h0, Complex.ofReal_zero]))
    have : |t i| < 1 / 2 := lt_of_not_ge fun h' ↦ hi (window_eq_zero h')
    obtain ⟨h1, h2⟩ := abs_lt.1 this
    exact ⟨by linarith, by linarith⟩
  exact ⟨hc.toSchwartzMap hs, fun t ↦ rfl⟩

end Wilson

open Wilson in
/-- **Existence of Wilson bases** with a window in the Schwartz class. -/
theorem exists_isWilsonBasis (d : ℕ) : ∃ (g : 𝓢(Rd d, ℂ)) (Γ : Set (Phase d)) (w : Γ → Rd d → ℂ),
    IsWilsonBasis g Γ w := by
  obtain ⟨g, hg⟩ := exists_window d
  set e := Equiv.ofInjective _ (point_injective d)
  have he : ∀ γ, point (e.symm γ) = (γ : Phase d) := fun γ ↦
    congrArg Subtype.val (e.apply_symm_apply γ)
  refine ⟨g, range (point (d := d)), fun γ ↦ tensorFun (e.symm γ), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ i
    refine ⟨⟨(k i).val.1, ?_⟩, (k i).val.2, ?_⟩ <;> simp [point]
  · refine ⟨fun γ σ ↦ ∏ i, coeff (e.symm γ i) (σ i), 1, fun γ σ ↦ ?_, fun γ ↦ ?_⟩
    · rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_coeff_le _ _
    · rw [← he γ, tensorFun_eq_sum g hg]
  · intro γ
    rw [integral_tensorFun_mul]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp_rw [← sq]
    rw [integral_lineFun_sq, Complex.ofReal_one]
  · intro γ γ' h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (e.symm.injective.ne h)
    rw [integral_tensorFun_mul]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    classical
    rw [integral_lineFun_mul_lineFun, ite_eq_right hi, Complex.ofReal_zero]
  · intro f hf
    rw [← tsum_tensorFun hf]
    exact e.symm.tsum_eq fun k ↦ ‖∫ t, f t * conj (tensorFun k t)‖ₑ ^ 2

end GaborDeformation
