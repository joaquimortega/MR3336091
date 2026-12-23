/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# A Wilson basis of `L²(ℝ)` with a compactly supported smooth window (Appendix A.2)

The window is `g(x) = √2 cos(π/2 ν(2|x|))` with the smooth step `ν`. The functions are
`g(x - n/2)` times `1` (`l = 0`, `n` even), `√2 cos(2πlx)` (`l ≥ 1`, `l + n` even) or `√2 sin(2πlx)`
(`l ≥ 1`, `l + n` odd).

## Implementation notes

The reflection `F_n(x) ↦ F_n(n + 1/2 - x)` (upper half) and `F_n(n - 1/2 - x)` (lower half) is
defined on the period interval itself, without a periodic extension. Orthonormality follows from
Parseval's identity applied to the functions of the system.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

namespace Wilson

/-- The window `g(x) = √2 cos(π/2 ν(2|x|))`. -/
def window (x : ℝ) : ℝ := √2 * Real.cos (Real.pi / 2 * Real.smoothTransition (2 * |x|))

/-- The indices `(n, l)`: `l ≥ 1`, or `l = 0` and `n` even. -/
def Index : Type := {q : ℤ × ℕ // 1 ≤ q.2 ∨ Even q.1}

/-- The functions of the Wilson basis of the line. -/
def lineFun (q : Index) (x : ℝ) : ℝ :=
  window (x - q.val.1 / 2) *
    if q.val.2 = 0 then 1
    else if Even (q.val.1 + q.val.2) then √2 * Real.cos (2 * Real.pi * q.val.2 * x)
    else √2 * Real.sin (2 * Real.pi * q.val.2 * x)

/-- The window is smooth. -/
theorem contDiff_window : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) window := by
  have h : window = fun x ↦ √2 * Real.cos (Real.pi / 2 *
      (Real.smoothTransition (2 * x) + Real.smoothTransition (-(2 * x)))) := by
    funext x
    rcases le_total 0 x with hx | hx
    · rw [window, abs_of_nonneg hx,
        Real.smoothTransition.zero_of_nonpos (show -(2 * x) ≤ 0 by linarith), add_zero]
    · rw [window, abs_of_nonpos hx,
        Real.smoothTransition.zero_of_nonpos (show 2 * x ≤ 0 by linarith), zero_add, mul_neg]
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ ↦ Real.smoothTransition (2 * x) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : ℝ ↦ Real.smoothTransition (-(2 * x)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id).neg
  rw [h]
  exact contDiff_const.mul (contDiff_const.mul (h1.add h2)).cos

/-- The window vanishes outside `(-1/2, 1/2)`. -/
theorem window_eq_zero {x : ℝ} (hx : 1 / 2 ≤ |x|) : window x = 0 := by
  rw [window, Real.smoothTransition.one_of_one_le (by linarith), mul_one, Real.cos_pi_div_two,
    mul_zero]

/-- The window has compact support. -/
theorem hasCompactSupport_window : HasCompactSupport window := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-(1 / 2) : ℝ)) (b := 1 / 2)) fun x hx ↦ ?_
  refine window_eq_zero (not_lt.1 fun h ↦ hx ?_)
  exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

/-- The window is even. -/
theorem window_neg (x : ℝ) : window (-x) = window x := by
  rw [window, window, abs_neg]

/-- The smooth step satisfies `ν(x) + ν(1 - x) = 1`. -/
private theorem smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  rw [Real.smoothTransition, Real.smoothTransition, sub_sub_cancel,
    add_comm (expNegInvGlue (1 - x)), ← add_div, div_self h]

/-- On `[0, 1/2]` only two translates of the window are not zero and their squares add up to `2`. -/
theorem window_sq_add_window_sub_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    window x ^ 2 + window (x - 1 / 2) ^ 2 = 2 := by
  have h2 : 2 * |x - 1 / 2| = 1 - 2 * x := by
    rw [abs_of_nonpos (by linarith)]; ring
  have h3 : Real.smoothTransition (1 - 2 * x) = 1 - Real.smoothTransition (2 * x) := by
    linarith [smoothTransition_add_one_sub (2 * x)]
  rw [window, window, abs_of_nonneg h0, h2, h3, mul_sub, mul_one, Real.cos_pi_div_two_sub,
    mul_pow, mul_pow, Real.sq_sqrt zero_le_two, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]

/-- The window is continuous. -/
private theorem continuous_window : Continuous window := contDiff_window.continuous

/-- `g² ≤ 2`. -/
private theorem abs_window_le (x : ℝ) : window x ^ 2 ≤ 2 := by
  rw [window, mul_pow, Real.sq_sqrt zero_le_two]
  nlinarith [Real.cos_sq_le_one (Real.pi / 2 * Real.smoothTransition (2 * |x|))]

/-- The translate `g(x - n/2)` vanishes outside its period interval. -/
private theorem window_sub_eq_zero {n : ℤ} {x : ℝ} (hx : x ∉ Ioo ((n : ℝ) / 2 - 1 / 2)
    (n / 2 + 1 / 2)) : window (x - n / 2) = 0 := by
  refine window_eq_zero (not_lt.1 fun h ↦ hx ?_)
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

/-- The integral of `g²` against a continuous function of period `1/2`. -/
private theorem integral_window_sq_mul {h : ℝ → ℝ} (hh : Continuous h)
    (hper : ∀ y, h (y - 1 / 2) = h y) :
    ∫ y, window y ^ 2 * h y = 2 * ∫ y in (0 : ℝ)..1 / 2, h y := by
  have hc : Continuous fun y ↦ window y ^ 2 * h y := (continuous_window.pow 2).mul hh
  have hs : Function.support (fun y ↦ window y ^ 2 * h y) ⊆ Ioc (-(1 / 2)) (1 / 2) := by
    intro y hy
    by_contra h'
    refine hy ?_
    have : window y = 0 := by
      refine window_eq_zero (not_lt.1 fun h'' ↦ h' ?_)
      exact ⟨(abs_lt.1 h'').1, (abs_lt.1 h'').2.le⟩
    simp [this]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0)
      (hc.intervalIntegrable _ _)]
  have h1 : ∫ y in (-(1 / 2) : ℝ)..0, window y ^ 2 * h y
      = ∫ y in (0 : ℝ)..1 / 2, window (y - 1 / 2) ^ 2 * h (y - 1 / 2) := by
    rw [intervalIntegral.integral_comp_sub_right (fun y ↦ window y ^ 2 * h y)]
    norm_num
  have hc' : Continuous fun y ↦ window (y - 1 / 2) ^ 2 * h (y - 1 / 2) :=
    hc.comp (continuous_id.sub continuous_const)
  rw [h1, ← intervalIntegral.integral_add (hc'.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le (by norm_num)] at hy
  simp only [hper]
  rw [← add_mul, add_comm (window (y - 1 / 2) ^ 2),
    window_sq_add_window_sub_sq hy.1 hy.2]

/-- Every translate of the window has norm `1`. -/
private theorem integral_window_sq_shift (n : ℤ) : ∫ x, window (x - n / 2) ^ 2 = 1 := by
  rw [integral_sub_right_eq_self (fun x ↦ window x ^ 2)]
  have := integral_window_sq_mul (h := fun _ ↦ 1) continuous_const fun _ ↦ rfl
  simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
  rw [this]
  norm_num

/-- `g(x - n/2)²` is orthogonal to `cos(4πlx)` for `l ≥ 1`. -/
private theorem integral_window_sq_shift_cos (n : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    ∫ x, window (x - n / 2) ^ 2 * Real.cos (4 * Real.pi * l * x) = 0 := by
  have hk : (4 * Real.pi * l : ℝ) ≠ 0 := by
    have : (0 : ℝ) < l := by exact_mod_cast hl
    positivity
  have h1 : ∫ x, window (x - n / 2) ^ 2 * Real.cos (4 * Real.pi * l * x)
      = ∫ y, window y ^ 2 * Real.cos (4 * Real.pi * l * y) := by
    rw [← integral_sub_right_eq_self
      (fun y ↦ window y ^ 2 * Real.cos (4 * Real.pi * l * y)) ((n : ℝ) / 2)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have : 4 * Real.pi * l * x = 4 * Real.pi * l * (x - n / 2) + (n * l : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    simp only
    rw [this, Real.cos_add_int_mul_two_pi]
  rw [h1, integral_window_sq_mul (by fun_prop), intervalIntegral.integral_comp_mul_left _ hk,
    integral_cos]
  · have : 4 * Real.pi * l * (1 / 2) = (2 * l : ℕ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
    simp
  · intro y
    have : 4 * Real.pi * l * (y - 1 / 2) = 4 * Real.pi * l * y - (l : ℕ) * (2 * Real.pi) := by
      ring
    rw [this, Real.cos_sub_nat_mul_two_pi]

/-- The functions of the system are continuous. -/
private theorem continuous_lineFun (q : Index) : Continuous (lineFun q) := by
  have : Continuous window := continuous_window
  unfold lineFun
  split_ifs <;> fun_prop

/-- The functions have norm `1`. -/
theorem integral_lineFun_sq (q : Index) : ∫ x, lineFun q x ^ 2 = 1 := by
  obtain ⟨⟨n, l⟩, hq⟩ := q
  by_cases h0 : l = 0
  · simp only [lineFun, h0, ite_true, mul_one]
    exact integral_window_sq_shift _
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.2 h0
  obtain ⟨e, hsq⟩ : ∃ e : ℝ, ∀ x, lineFun ⟨(n, l), hq⟩ x ^ 2 =
      window (x - n / 2) ^ 2 + e * (window (x - n / 2) ^ 2 * Real.cos (4 * Real.pi * l * x)) := by
    have h4 : ∀ x : ℝ, 4 * Real.pi * l * x = 2 * (2 * Real.pi * l * x) := fun x ↦ by ring
    by_cases hp : Even (n + l)
    · refine ⟨1, fun x ↦ ?_⟩
      simp only [lineFun, ite_eq_right h0, ite_eq_left hp]
      rw [h4, Real.cos_two_mul, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      ring
    · refine ⟨-1, fun x ↦ ?_⟩
      simp only [lineFun, ite_eq_right h0, ite_eq_right hp]
      rw [h4, Real.cos_two_mul, mul_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sin_sq]
      ring
  have hcs : HasCompactSupport fun x ↦ window (x - n / 2) ^ 2 :=
    (hasCompactSupport_window.comp_homeomorph (Homeomorph.subRight ((n : ℝ) / 2))).comp_left
      (g := fun y : ℝ ↦ y ^ 2) (zero_pow two_ne_zero)
  have hc : Continuous fun x ↦ window (x - n / 2) ^ 2 :=
    (continuous_window.comp (continuous_id.sub continuous_const)).pow 2
  have hi1 : Integrable fun x ↦ window (x - n / 2) ^ 2 := hc.integrable_of_hasCompactSupport hcs
  have hi2 : Integrable fun x ↦ window (x - n / 2) ^ 2 * Real.cos (4 * Real.pi * l * x) :=
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  simp_rw [hsq]
  rw [integral_add hi1 (hi2.const_mul e), integral_const_mul, integral_window_sq_shift,
    integral_window_sq_shift_cos n hl, mul_zero, add_zero]

/-! ### Parseval's identity -/

/-- The function `F_n(x) = f(x) g(x - n/2)`. -/
private def loc (f : ℝ → ℂ) (n : ℤ) (x : ℝ) : ℂ := f x * window (x - n / 2)

/-- The reflection of `F_n` in its period interval. -/
private def refl (f : ℝ → ℂ) (n : ℤ) : ℝ → ℂ :=
  (Ioi ((n : ℝ) / 2)).piecewise (fun x ↦ loc f n (n + 1 / 2 - x))
    (fun x ↦ loc f n (n - 1 / 2 - x))

/-- The Fourier coefficient of `F_n` on the line. -/
private def coef (f : ℝ → ℂ) (n k : ℤ) : ℂ :=
  ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), Complex.exp (-(2 * Real.pi * Complex.I * k * x)) *
    loc f n x

/-- The integral of `f(x) conj f(n + 1/2 - x) g g` on the upper half of the period interval. -/
private def upper (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (n / 2 : ℝ)..(n / 2 + 1 / 2), loc f n x * conj (loc f n (n + 1 / 2 - x))

variable {f : ℝ → ℂ}

/-- `F_n ∈ L²` if `f ∈ L²`. -/
private theorem memLp_loc (hf : MemLp f 2) (n : ℤ) : MemLp (loc f n) 2 := by
  refine hf.of_le_mul (c := 2) (hf.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
    (continuous_window.comp (continuous_id.sub continuous_const))).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [loc, norm_mul, Complex.norm_real, mul_comm]
  gcongr
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq ((abs_window_le _).trans (by norm_num)) zero_le_two

/-- The reflected function `x ↦ F_n(c - x)` is in `L²`. -/
private theorem memLp_loc_sub (hf : MemLp f 2) (n : ℤ) (c : ℝ) :
    MemLp (fun x ↦ loc f n (c - x)) 2 :=
  (memLp_loc hf n).comp_measurePreserving (volume.measurePreserving_sub_left c)

/-- The reflection of `F_n` in its period interval is in `L²`. -/
private theorem memLp_refl (hf : MemLp f 2) (n : ℤ) : MemLp (refl f n) 2 :=
  MemLp.piecewise measurableSet_Ioi.nullMeasurableSet ((memLp_loc_sub hf n _).restrict _)
    ((memLp_loc_sub hf n _).restrict _)

/-- The integral over the period interval of a function composed with the reflection. -/
private theorem integral_reflect (n : ℤ) (F : ℝ → ℂ) (G : ℝ → ℂ → ℂ)
    (h1 : IntervalIntegrable (fun x ↦ G x (F (n - 1 / 2 - x))) volume (n / 2 - 1 / 2) (n / 2))
    (h2 : IntervalIntegrable (fun x ↦ G x (F (n + 1 / 2 - x))) volume (n / 2) (n / 2 + 1 / 2)) :
    ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2),
        G x ((Ioi ((n : ℝ) / 2)).piecewise (fun x ↦ F (n + 1 / 2 - x))
          (fun x ↦ F (n - 1 / 2 - x)) x)
      = (∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2), G x (F (n - 1 / 2 - x))) +
        ∫ x in (n / 2 : ℝ)..(n / 2 + 1 / 2), G x (F (n + 1 / 2 - x)) := by
  have e1 : EqOn (fun x ↦ G x (F (n - 1 / 2 - x)))
      (fun x ↦ G x ((Ioi ((n : ℝ) / 2)).piecewise (fun x ↦ F (n + 1 / 2 - x))
        (fun x ↦ F (n - 1 / 2 - x)) x)) (uIoc (n / 2 - 1 / 2) (n / 2)) := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    simp only
    rw [piecewise_eq_of_notMem _ _ _ (show x ∉ Ioi ((n : ℝ) / 2) from not_lt.2 hx.2)]
  have e2 : EqOn (fun x ↦ G x (F (n + 1 / 2 - x)))
      (fun x ↦ G x ((Ioi ((n : ℝ) / 2)).piecewise (fun x ↦ F (n + 1 / 2 - x))
        (fun x ↦ F (n - 1 / 2 - x)) x)) (uIoc (n / 2) (n / 2 + 1 / 2)) := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    simp only
    rw [piecewise_eq_of_mem _ _ _ (show x ∈ Ioi ((n : ℝ) / 2) from hx.1)]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.congr e1) (h2.congr e2),
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ (e1 hx).symm),
    intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx ↦ (e2 hx).symm)]

/-- A function of `L²` is integrable on every bounded interval. -/
private theorem intervalIntegrable_of_memLp {F : ℝ → ℂ} (hF : MemLp F 2) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  ((hF.locallyIntegrable one_le_two).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- The Fourier coefficient of index `k` of the reflection of `F_n` is `(-1)^k F̂_n(-k)`. -/
private theorem coeff_refl (hf : MemLp f 2) (n k : ℤ) :
    ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), Complex.exp (-(2 * Real.pi * Complex.I * k * x)) *
      refl f n x = (-1) ^ k * coef f n (-k) := by
  set e : ℝ → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I * k * x)) with he
  set e' : ℝ → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * x))
  have hec : Continuous e := by rw [he]; fun_prop
  have hi : ∀ c a b : ℝ, IntervalIntegrable (fun x ↦ e x * loc f n (c - x)) volume a b :=
    fun c a b ↦ (intervalIntegrable_of_memLp (memLp_loc_sub hf n c) a b).continuousOn_mul
      hec.continuousOn
  have hi' : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ e' x * loc f n x) volume a b :=
    fun a b ↦ (intervalIntegrable_of_memLp (memLp_loc hf n) a b).continuousOn_mul
      (by fun_prop)
  have key : ∀ (m : ℤ) (x : ℝ), e ((n : ℝ) / 2 * 0 + (m : ℝ) / 2 - x)
      = (-1) ^ (k * m) * e' x := by
    intro m x
    have : (-1 : ℂ) ^ (k * m) = Complex.exp ((k * m : ℤ) * (-(Real.pi * Complex.I))) := by
      rw [Complex.exp_intCast_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg_one]
    rw [this, he]
    simp only [e', ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have half : ∀ (m : ℤ) (c a b a' b' : ℝ), c = (m : ℝ) / 2 → Odd m → c - b = a' → c - a = b' →
      ∫ x in a..b, e x * loc f n (c - x) = (-1) ^ k * ∫ x in a'..b', e' x * loc f n x := by
    intro m c a b a' b' hc hm ha hb
    have := intervalIntegral.integral_comp_sub_left (a := a) (b := b)
      (fun y ↦ e (c - y) * loc f n y) c
    simp only [sub_sub_cancel] at this
    rw [this, ha, hb, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have h1 := key m x
    rw [mul_zero, zero_add, ← hc] at h1
    have h2 : (-1 : ℂ) ^ (k * m) = (-1) ^ k := by
      rw [zpow_mul]
      rcases Int.even_or_odd k with hk | hk
      · rw [hk.neg_one_zpow, one_zpow]
      · rw [hk.neg_one_zpow, hm.neg_one_zpow]
    rw [h1, h2, mul_assoc]
  have h := integral_reflect n (loc f n) (fun x z ↦ e x * z) (hi _ _ _) (hi _ _ _)
  unfold refl
  rw [h, half (2 * n - 1) _ _ _ (n / 2 - 1 / 2) (n / 2) (by push_cast; ring)
      ⟨n - 1, by ring⟩ (by ring) (by ring),
    half (2 * n + 1) _ _ _ (n / 2) (n / 2 + 1 / 2) (by push_cast; ring)
      ⟨n, by ring⟩ (by ring) (by ring), ← mul_add,
    intervalIntegral.integral_add_adjacent_intervals (hi' _ _) (hi' _ _)]
  rfl

/-- Parseval on the circle for a function on the period interval. -/
private theorem hasSum_sq_interval {H : ℝ → ℂ} (hH : MemLp H 2) (n : ℤ) :
    HasSum (fun k : ℤ ↦ ‖∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2),
        Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * H x‖ ^ 2)
      (∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), ‖H x‖ ^ 2) := by
  have hab : (n / 2 - 1 / 2 : ℝ) < n / 2 + 1 / 2 := by linarith
  have h1 : (n / 2 + 1 / 2 : ℝ) - (n / 2 - 1 / 2) = 1 := by ring
  have h := AddCircle.hasSum_sq_fourierCoeffOn hab (hH.restrict (Ioc _ _))
  rw [h1, inv_one, one_smul] at h
  refine h.congr_fun fun k ↦ ?_
  rw [AddCircle.fourierCoeffOn_eq_integral, h1, div_one, one_smul]
  congr 2
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [smul_eq_mul]
  rw [AddCircle.fourier_coe_apply]
  congr 2
  push_cast
  ring

/-- `‖F_n‖²`. -/
private def mass (f : ℝ → ℂ) (n : ℤ) : ℝ :=
  ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), ‖loc f n x‖ ^ 2

/-- The square of the modulus of a function of `L²` is integrable on every bounded interval. -/
private theorem intervalIntegrable_sq {F : ℝ → ℂ} (hF : MemLp F 2) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ ‖F x‖ ^ 2) volume a b :=
  (hF.integrable_norm_pow two_ne_zero).intervalIntegrable

/-- The reflection of `F_n` has the same norm as `F_n` on the period interval. -/
private theorem integral_sq_refl (hf : MemLp f 2) (n : ℤ) :
    ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), ‖refl f n x‖ ^ 2 = mass f n := by
  have h1 := intervalIntegrable_sq (memLp_loc hf n)
  have h2 := fun c ↦ intervalIntegrable_sq (memLp_loc_sub hf n c)
  have h3 : ∀ c a b : ℝ,
      IntervalIntegrable (fun x ↦ ((‖loc f n (c - x)‖ ^ 2 : ℝ) : ℂ)) volume a b :=
    fun c a b ↦ ⟨(h2 c a b).1.ofReal, (h2 c a b).2.ofReal⟩
  have h := integral_reflect n (loc f n) (fun _ z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) (h3 _ _ _) (h3 _ _ _)
  simp only [intervalIntegral.integral_ofReal] at h
  have h' := Complex.ofReal_injective (h.trans (Complex.ofReal_add _ _).symm)
  unfold refl mass
  rw [h', intervalIntegral.integral_comp_sub_left (fun y ↦ ‖loc f n y‖ ^ 2),
    intervalIntegral.integral_comp_sub_left (fun y ↦ ‖loc f n y‖ ^ 2),
    ← intervalIntegral.integral_add_adjacent_intervals (h1 (n / 2 - 1 / 2) (n / 2)) (h1 _ _)]
  congr 2 <;> ring

/-- The scalar product of `F_n` with its reflection splits into the two halves. -/
private theorem integral_loc_conj_refl (hf : MemLp f 2) (n : ℤ) :
    ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), loc f n x * conj (refl f n x)
      = upper f (n - 1) + upper f n := by
  have hi : ∀ c a b : ℝ,
      IntervalIntegrable (fun x ↦ loc f n x * conj (loc f n (c - x))) volume a b :=
    fun c a b ↦ by
      refine Integrable.intervalIntegrable ?_
      exact (memLp_loc hf n).integrable_mul (memLp_loc_sub hf n c).star
  have h := integral_reflect n (loc f n) (fun x z ↦ loc f n x * conj z) (hi _ _ _) (hi _ _ _)
  unfold refl
  rw [h, upper, upper]
  congr 1
  have e1 : ((n - 1 : ℤ) : ℝ) / 2 = n / 2 - 1 / 2 := by push_cast; ring
  have e2 : (n / 2 - 1 / 2 : ℝ) + 1 / 2 = n / 2 := by ring
  rw [e1, e2]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have h3 : ((n - 1 : ℤ) : ℝ) + 1 / 2 - x = n - 1 / 2 - x := by push_cast; ring
  have h4 : window (n - 1 / 2 - x - ((n - 1 : ℤ) : ℝ) / 2) = window (x - n / 2) := by
    rw [← window_neg]; congr 1; push_cast; ring
  have h5 : window (x - ((n - 1 : ℤ) : ℝ) / 2) = window (n - 1 / 2 - x - n / 2) := by
    rw [← window_neg]; congr 1; push_cast; ring
  simp only [h3]
  simp only [loc, h4, h5, map_mul, Complex.conj_ofReal]
  ring

/-- The integral over the upper half is at most `‖F_n‖²` in modulus. -/
private theorem norm_upper_le (hf : MemLp f 2) (n : ℤ) : ‖upper f n‖ ≤ mass f n := by
  have h1 := intervalIntegrable_sq (memLp_loc hf n)
  have h2 := intervalIntegrable_sq (memLp_loc_sub hf n (n + 1 / 2))
  have hab : (n / 2 : ℝ) ≤ n / 2 + 1 / 2 := by linarith
  have key : ‖upper f n‖ ≤ ∫ x in (n / 2 : ℝ)..(n / 2 + 1 / 2),
      (‖loc f n x‖ ^ 2 + ‖loc f n (n + 1 / 2 - x)‖ ^ 2) / 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab
      (Eventually.of_forall fun x _ ↦ ?_) (((h1 _ _).add (h2 _ _)).div_const 2)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖loc f n x‖ - ‖loc f n (n + 1 / 2 - x)‖)]
  refine key.trans ?_
  have h3 : ∫ x in (n / 2 : ℝ)..(n / 2 + 1 / 2), ‖loc f n (n + 1 / 2 - x)‖ ^ 2
      = ∫ x in (n / 2 : ℝ)..(n / 2 + 1 / 2), ‖loc f n x‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun y ↦ ‖loc f n y‖ ^ 2)]
    congr 1 <;> ring
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (h1 _ _) (h2 _ _), h3,
    add_self_div_two]
  refine intervalIntegral.integral_mono_interval (by linarith) hab le_rfl
    (Eventually.of_forall fun x ↦ sq_nonneg _) (h1 _ _)

/-- The modulus squared of the coefficient of `f` with index `(n, l)`, or `0`. -/
private def term (f : ℝ → ℂ) (n : ℤ) (l : ℕ) : ℝ :=
  if h : 1 ≤ l ∨ Even n then ‖∫ x, f x * lineFun ⟨(n, l), h⟩ x‖ ^ 2 else 0

/-- The terms are nonnegative. -/
private theorem term_nonneg (n : ℤ) (l : ℕ) : 0 ≤ term f n l := by
  unfold term; split_ifs <;> positivity

/-- `F̂_n(k) + (-1)^{k+n} F̂_n(-k)`. -/
private def sym (f : ℝ → ℂ) (n k : ℤ) : ℂ := coef f n k + (-1) ^ (k + n) * coef f n (-k)

/-- The integral of `h F_n` over the line is the integral over the period interval. -/
private theorem integral_mul_window (n : ℤ) (h : ℝ → ℂ) :
    ∫ x, h x * loc f n x = ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), h x * loc f n x := by
  refine (intervalIntegral.integral_eq_integral_of_support_subset fun x hx ↦ ?_).symm
  by_contra h'
  refine hx ?_
  simp [loc, window_sub_eq_zero (n := n) (x := x) fun hh ↦ h' (Ioo_subset_Ioc_self hh)]

/-- For even `n` the term with `l = 0` is `|F̂_n(0) + (-1)^n F̂_n(0)|² / 4`. -/
private theorem term_zero {n : ℤ} (hn : Even n) : term f n 0 = ‖sym f n 0‖ ^ 2 / 4 := by
  have h1 : ∫ x, f x * lineFun ⟨(n, 0), Or.inr hn⟩ x = coef f n 0 := by
    have : ∀ x, f x * lineFun ⟨(n, 0), Or.inr hn⟩ x = 1 * loc f n x := fun x ↦ by
      simp [lineFun, loc]
    rw [integral_congr_ae (Eventually.of_forall this), integral_mul_window]
    simp [coef]
  have h2 : sym f n 0 = 2 * coef f n 0 := by
    rw [sym, zero_add, hn.neg_one_zpow, neg_zero, one_mul, two_mul]
  rw [term, dite_eq_left (Or.inr hn), h1, h2, norm_mul, RCLike.norm_ofNat]
  ring

/-- For `l ≥ 1` the term is `|F̂_n(l) + (-1)^{l+n} F̂_n(-l)|² / 2`. -/
private theorem term_succ (hf : MemLp f 2) (n : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    term f n l = ‖sym f n l‖ ^ 2 / 2 := by
  have hl0 : l ≠ 0 := by lia
  set E : ℤ → ℝ → ℂ := fun k x ↦ Complex.exp (-(2 * Real.pi * Complex.I * k * x))
  have hi : ∀ k : ℤ, Integrable fun x ↦ E k x * loc f n x := fun k ↦ by
    refine Integrable.bdd_mul (c := 1) ?_ (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
    · have hs : Function.support (loc f n) ⊆ Icc ((n : ℝ) / 2 - 1 / 2) (n / 2 + 1 / 2) := by
        intro x hx
        by_contra h'
        refine hx ?_
        simp [loc, window_sub_eq_zero (n := n) (x := x) fun hh ↦ h' (Ioo_subset_Icc_self hh)]
      exact (integrableOn_iff_integrable_of_support_subset hs).1
        (((memLp_loc hf n).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc)
    · simp [E, Complex.norm_exp]
  have hE : ∀ k : ℤ, ∫ x, E k x * loc f n x = coef f n k := fun k ↦ integral_mul_window n _
  have hcos : ∀ x : ℝ, ((Real.cos (2 * Real.pi * l * x) : ℝ) : ℂ)
      = (E l x + E (-l) x) / 2 := fun x ↦ by
    rw [Complex.ofReal_cos, Complex.cos, add_comm]
    simp only [E]
    congr 3 <;> · push_cast; ring
  have hsin : ∀ x : ℝ, ((Real.sin (2 * Real.pi * l * x) : ℝ) : ℂ)
      = (E l x - E (-l) x) * Complex.I / 2 := fun x ↦ by
    rw [Complex.ofReal_sin, Complex.sin]
    simp only [E]
    congr 4 <;> · push_cast; ring
  have hsq : ∀ z : ℂ, ‖(√2 : ℂ) / 2 * z‖ ^ 2 = ‖z‖ ^ 2 / 2 := fun z ↦ by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      RCLike.norm_ofNat, mul_pow, div_pow, Real.sq_sqrt zero_le_two]
    ring
  have hpar : (-1 : ℂ) ^ ((l : ℤ) + n) = if Even (n + l) then 1 else -1 := by
    rw [add_comm]
    split_ifs with h
    · exact h.neg_one_zpow
    · exact (Int.not_even_iff_odd.1 h).neg_one_zpow
  rw [term, dite_eq_left (Or.inl hl)]
  by_cases hp : Even (n + l)
  · have h1 : ∫ x, f x * lineFun ⟨(n, l), Or.inl hl⟩ x = (√2 : ℂ) / 2 * sym f n l := by
      have : ∀ x, f x * lineFun ⟨(n, l), Or.inl hl⟩ x
          = (√2 : ℂ) / 2 * (E l x * loc f n x + E (-l) x * loc f n x) := fun x ↦ by
        simp only [lineFun, loc, ite_eq_right hl0, ite_eq_left hp, Complex.ofReal_mul, hcos]
        ring
      rw [integral_congr_ae (Eventually.of_forall this), integral_const_mul,
        integral_add (hi _) (hi _), hE, hE, sym, hpar, ite_eq_left hp, one_mul]
    rw [h1, hsq]
  · have h1 : ∫ x, f x * lineFun ⟨(n, l), Or.inl hl⟩ x
        = (√2 : ℂ) / 2 * (Complex.I * sym f n l) := by
      have : ∀ x, f x * lineFun ⟨(n, l), Or.inl hl⟩ x
          = (√2 : ℂ) / 2 * Complex.I * (E l x * loc f n x - E (-l) x * loc f n x) := fun x ↦ by
        simp only [lineFun, loc, ite_eq_right hl0, ite_eq_right hp, Complex.ofReal_mul, hsin]
        ring
      rw [integral_congr_ae (Eventually.of_forall this), integral_const_mul,
        integral_sub (hi _) (hi _), hE, hE, sym, hpar, ite_eq_right hp]
      ring
    rw [h1, hsq, norm_mul, Complex.norm_I, one_mul]

/-- The modulus of the symmetrized coefficient is even in `k`. -/
private theorem norm_sym_neg (n k : ℤ) : ‖sym f n (-k)‖ = ‖sym f n k‖ := by
  have h : sym f n (-k) = (-1) ^ (-k + n) * sym f n k := by
    have h1 : (-1 : ℂ) ^ (-k + n) * (-1) ^ (k + n) = 1 := by
      rw [← zpow_add₀ (by norm_num), show -k + n + (k + n) = n + n by ring]
      exact (Even.add_self n).neg_one_zpow
    rw [sym, sym, neg_neg, mul_add, ← mul_assoc, h1, one_mul, add_comm]
  rw [h, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]

/-- The sum over `l` of the coefficients with a fixed `n`. -/
private theorem hasSum_term (hf : MemLp f 2) (n : ℤ) :
    HasSum (term f n)
      (mass f n / 2 + (-1) ^ n * (upper f (n - 1) + upper f n).re / 2) := by
  set F := loc f n
  set R := refl f n
  have hR : MemLp R 2 := memLp_refl hf n
  have hF : MemLp F 2 := memLp_loc hf n
  set H : ℝ → ℂ := fun x ↦ F x + (-1) ^ n * R x with hH
  have hHm : MemLp H 2 := hF.add (hR.const_mul _)
  have hcoef : ∀ k : ℤ, ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2),
      Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * H x = sym f n k := by
    intro k
    have hi : ∀ G : ℝ → ℂ, MemLp G 2 → IntervalIntegrable
        (fun x ↦ Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * G x) volume
        (n / 2 - 1 / 2) (n / 2 + 1 / 2) := fun G hG ↦
      (intervalIntegrable_of_memLp hG _ _).continuousOn_mul (by fun_prop)
    have : ∀ x : ℝ, Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * H x
        = Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * F x +
          (-1) ^ n * (Complex.exp (-(2 * Real.pi * Complex.I * k * x)) * R x) := fun x ↦ by
      rw [hH]; ring
    simp_rw [this]
    rw [intervalIntegral.integral_add (hi F hF) ((hi R hR).const_mul _),
      intervalIntegral.integral_const_mul, coeff_refl hf, sym, zpow_add₀ (by norm_num)]
    simp only [coef, F]
    ring
  have hsign : ∀ z : ℂ, ((-1) ^ n * z).re = (-1) ^ n * z.re := fun z ↦ by
    rcases Int.even_or_odd n with h | h
    · simp [h.neg_one_zpow]
    · simp [h.neg_one_zpow]
  have hnorm : ∫ x in (n / 2 - 1 / 2 : ℝ)..(n / 2 + 1 / 2), ‖H x‖ ^ 2
      = 2 * mass f n + 2 * ((-1) ^ n * (upper f (n - 1) + upper f n).re) := by
    have hpt : ∀ x : ℝ,
        ‖H x‖ ^ 2 = ‖F x‖ ^ 2 + ‖R x‖ ^ 2 + 2 * (-1) ^ n * (F x * conj (R x)).re := by
      intro x
      have h1 : ‖(-1 : ℂ) ^ n * R x‖ = ‖R x‖ := by
        rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
      have h2 : F x * conj ((-1) ^ n * R x) = (-1) ^ n * (F x * conj (R x)) := by
        rw [map_mul, map_zpow₀, map_neg, map_one]; ring
      simp only [hH, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, h2, hsign]
      simp only [Complex.normSq_eq_norm_sq, h1]
      ring
    have hm : IntervalIntegrable (fun x ↦ F x * conj (R x)) volume (n / 2 - 1 / 2)
        (n / 2 + 1 / 2) := (hF.integrable_mul hR.star).intervalIntegrable
    have hre : IntervalIntegrable (fun x ↦ (F x * conj (R x)).re) volume (n / 2 - 1 / 2)
        (n / 2 + 1 / 2) := (hF.integrable_mul hR.star).re.intervalIntegrable
    simp_rw [hpt]
    rw [intervalIntegral.integral_add ((intervalIntegrable_sq hF _ _).add
        (intervalIntegrable_sq hR _ _)) (hre.const_mul _),
      intervalIntegral.integral_add (intervalIntegrable_sq hF _ _)
        (intervalIntegrable_sq hR _ _), intervalIntegral.integral_const_mul,
      integral_sq_refl hf]
    have := Complex.reCLM.intervalIntegral_comp_comm hm
    simp only [Complex.reCLM_apply] at this
    rw [this, integral_loc_conj_refl hf]
    unfold mass
    ring
  have hZ := hasSum_sq_interval hHm n
  simp_rw [hcoef] at hZ
  rw [hnorm] at hZ
  have hsum : Summable fun l : ℕ ↦ ‖sym f n l‖ ^ 2 :=
    hZ.summable.comp_injective Nat.cast_injective
  have hZ' := hZ.tsum_eq
  rw [tsum_of_add_one_of_neg_add_one (f := fun k : ℤ ↦ ‖sym f n k‖ ^ 2)] at hZ'
  rotate_left
  · exact hZ.summable.comp_injective (i := fun k : ℕ ↦ (k : ℤ) + 1) fun a b h ↦ by
      simpa using h
  · exact hZ.summable.comp_injective (i := fun k : ℕ ↦ -((k : ℤ) + 1)) fun a b h ↦ by
      simpa using h
  simp only [norm_sym_neg] at hZ'
  have h0 : term f n 0 = ‖sym f n 0‖ ^ 2 / 4 := by
    rcases Int.even_or_odd n with h | h
    · exact term_zero h
    · have : sym f n 0 = 0 := by
        rw [sym, zero_add, h.neg_one_zpow, neg_zero]; ring
      rw [term, dite_eq_right (by simpa using h), this]
      simp
  have hs : HasSum (fun l : ℕ ↦ term f n (l + 1))
      ((∑' l : ℕ, ‖sym f n ((l : ℤ) + 1)‖ ^ 2) / 2) := by
    have h1 : Summable fun l : ℕ ↦ ‖sym f n ((l : ℤ) + 1)‖ ^ 2 := by
      exact_mod_cast (summable_nat_add_iff 1).2 hsum
    refine (h1.hasSum.div_const 2).congr_fun fun l ↦ ?_
    rw [term_succ hf n (by lia)]
    norm_cast
  have := (hasSum_nat_add_iff (f := term f n) 1).1 hs
  rw [Finset.sum_range_one, h0] at this
  convert this using 1
  linarith

/-- The squares of the translates of the window add up to `2`. -/
private theorem tsum_window_sq (x : ℝ) :
    HasSum (fun n : ℤ ↦ window (x - n / 2) ^ 2) 2 := by
  set m := ⌊2 * x⌋
  have h1 : (m : ℝ) ≤ 2 * x := Int.floor_le _
  have h2 : 2 * x < m + 1 := Int.lt_floor_add_one _
  have h : HasSum (fun n : ℤ ↦ window (x - n / 2) ^ 2)
      (∑ n ∈ {m, m + 1}, window (x - n / 2) ^ 2) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [window_sub_eq_zero, zero_pow two_ne_zero]
    rintro ⟨h3, h4⟩
    have h5 : n < m + 2 := by
      have : (n : ℝ) < (m + 2 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have h6 : m - 1 < n := by
      have : ((m - 1 : ℤ) : ℝ) < n := by push_cast; linarith
      exact_mod_cast this
    lia
  rw [Finset.sum_pair (by lia)] at h
  have e : x - ((m + 1 : ℤ) : ℝ) / 2 = x - m / 2 - 1 / 2 := by push_cast; ring
  rwa [e, window_sq_add_window_sub_sq (by linarith) (by linarith)] at h

/-- `‖F_n‖² = ∫ |f|² g(x - n/2)²`. -/
private theorem mass_eq (n : ℤ) : mass f n = ∫ x, ‖f x‖ ^ 2 * window (x - n / 2) ^ 2 := by
  have h : ∀ x, ‖loc f n x‖ ^ 2 = ‖f x‖ ^ 2 * window (x - n / 2) ^ 2 := fun x ↦ by
    rw [loc, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold mass
  simp_rw [h]
  refine intervalIntegral.integral_eq_integral_of_support_subset fun x hx ↦ ?_
  by_contra h'
  refine hx ?_
  simp [window_sub_eq_zero (n := n) (x := x) fun hh ↦ h' (Ioo_subset_Ioc_self hh)]

/-- The sum of the `‖F_n‖²` is `2 ‖f‖²`. -/
private theorem hasSum_mass (hf : MemLp f 2) : HasSum (mass f) (2 * ∫ x, ‖f x‖ ^ 2) := by
  have hf2 : Integrable fun x ↦ ‖f x‖ ^ 2 := hf.integrable_norm_pow two_ne_zero
  set F : ℤ → ℝ → ℝ := fun n x ↦ ‖f x‖ ^ 2 * window (x - n / 2) ^ 2
  have hF : ∀ n, Integrable (F n) := fun n ↦ by
    refine hf2.mul_bdd (c := 2) (((continuous_window.comp
      (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact abs_window_le _
  have hpt : ∀ x, HasSum (fun n ↦ F n x) (2 * ‖f x‖ ^ 2) := fun x ↦ by
    rw [mul_comm]; exact (tsum_window_sq x).mul_left _
  have hsum : Summable fun n ↦ ∫ x, ‖F n x‖ := by
    have hn : ∀ n x, ‖F n x‖ = F n x := fun n x ↦ Real.norm_of_nonneg (by positivity)
    simp_rw [hn]
    refine summable_of_sum_le (c := ∫ x, 2 * ‖f x‖ ^ 2)
      (fun n ↦ integral_nonneg fun x ↦ by positivity) fun s ↦ ?_
    rw [← integral_finsetSum _ fun n _ ↦ hF n]
    exact integral_mono (integrable_finsetSum _ fun n _ ↦ hF n) (hf2.const_mul 2)
      fun x ↦ sum_le_hasSum s (fun n _ ↦ by positivity) (hpt x)
  have h := hasSum_integral_of_summable_integral_norm hF hsum
  simp_rw [fun x ↦ (hpt x).tsum_eq] at h
  rw [integral_const_mul] at h
  exact h.congr_fun fun n ↦ mass_eq n

/-- **Parseval's identity** for the Wilson system of the line. -/
theorem tsum_integral_mul_lineFun_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∑' q : Index, ‖∫ x, f x * lineFun q x‖ₑ ^ 2 = eLpNorm f 2 ^ 2 := by
  set S : ℤ → ℝ := fun n ↦ mass f n / 2 + (-1) ^ n * (upper f (n - 1) + upper f n).re / 2
  have hup : Summable fun n : ℤ ↦ (-1) ^ n * (upper f n).re := by
    refine Summable.of_norm_bounded (hasSum_mass hf).summable fun n ↦ ?_
    rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    exact (Complex.abs_re_le_norm _).trans (norm_upper_le hf n)
  have halt : HasSum (fun n : ℤ ↦ (-1) ^ n * (upper f (n - 1) + upper f n).re) 0 := by
    obtain ⟨T, hT⟩ := hup
    have h1 : HasSum (fun n : ℤ ↦ (-1) ^ n * (upper f (n - 1)).re) (-T) := by
      have := ((Equiv.subRight (1 : ℤ)).hasSum_iff.2 hT).neg
      refine this.congr_fun fun n ↦ ?_
      simp only [Function.comp_apply, Equiv.subRight_apply]
      rw [zpow_sub_one₀ (by norm_num), inv_neg_one]
      ring
    have := h1.add hT
    rw [neg_add_cancel] at this
    refine this.congr_fun fun n ↦ ?_
    rw [Complex.add_re, mul_add]
  have hS : HasSum S (∫ x, ‖f x‖ ^ 2) := by
    have := ((hasSum_mass hf).div_const 2).add (halt.div_const 2)
    rwa [zero_div, add_zero, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at this
  have hS0 : ∀ n, 0 ≤ S n := fun n ↦ (hasSum_term hf n).nonneg (term_nonneg n)
  have hterm : ∀ p : ℤ × ℕ, {q : ℤ × ℕ | 1 ≤ q.2 ∨ Even q.1}.indicator
      (fun q ↦ ENNReal.ofReal (term f q.1 q.2)) p = ENNReal.ofReal (term f p.1 p.2) := by
    intro p
    refine indicator_apply_eq_self.2 fun h ↦ ?_
    rw [term, dite_eq_right (show ¬(1 ≤ p.2 ∨ Even p.1) from h), ENNReal.ofReal_zero]
  have h1 : ∑' q : Index, ‖∫ x, f x * lineFun q x‖ₑ ^ 2
      = ∑' p : ℤ × ℕ, ENNReal.ofReal (term f p.1 p.2) := by
    have h2 : ∀ q : Index, ‖∫ x, f x * lineFun q x‖ₑ ^ 2
        = ENNReal.ofReal (term f q.val.1 q.val.2) := fun q ↦ by
      obtain ⟨⟨n, l⟩, h⟩ := q
      rw [term, dite_eq_left h, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [tsum_congr h2, ← tsum_congr hterm]
    exact tsum_subtype {q : ℤ × ℕ | 1 ≤ q.2 ∨ Even q.1}
      fun q ↦ ENNReal.ofReal (term f q.1 q.2)
  have h3 : ∀ n, ∑' l, ENNReal.ofReal (term f n l) = ENNReal.ofReal (S n) := fun n ↦ by
    rw [← ENNReal.ofReal_tsum_of_nonneg (term_nonneg n) (hasSum_term hf n).summable,
      (hasSum_term hf n).tsum_eq]
  rw [h1, tsum_prod', tsum_congr h3,
    ← ENNReal.ofReal_tsum_of_nonneg hS0 hS.summable, hS.tsum_eq,
    hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x ↦ sq_nonneg _)]
  norm_num

/-- The functions of the Wilson system of the line are in `L²`. -/
theorem memLp_lineFun (q : Index) : MemLp (fun x ↦ (lineFun q x : ℂ)) 2 := by
  refine (Complex.continuous_ofReal.comp (continuous_lineFun q)).memLp_of_hasCompactSupport ?_
  refine HasCompactSupport.comp_left (g := fun y : ℝ ↦ (y : ℂ)) ?_ Complex.ofReal_zero
  exact (hasCompactSupport_window.comp_homeomorph
    (Homeomorph.subRight ((q.val.1 : ℝ) / 2))).mul_right

/-- The functions of the Wilson system of the line are orthonormal. -/
theorem integral_lineFun_mul_lineFun (q r : Index) [Decidable (q = r)] :
    ∫ x, lineFun q x * lineFun r x = if q = r then 1 else 0 := by
  split_ifs with h
  · subst h
    simp_rw [← sq]
    exact integral_lineFun_sq q
  have hc : ∀ s : Index, ∫ x, (lineFun q x : ℂ) * lineFun s x
      = ((∫ x, lineFun q x * lineFun s x : ℝ) : ℂ) := fun s ↦ by
    rw [← integral_complex_ofReal]
    simp_rw [Complex.ofReal_mul]
  set a : Index → ℝ≥0∞ := fun s ↦ ‖∫ x, (lineFun q x : ℂ) * lineFun s x‖ₑ ^ 2
  have hnorm : eLpNorm (fun x ↦ (lineFun q x : ℂ)) 2 ^ 2 = 1 := by
    have h2 : ∫ x, ‖(lineFun q x : ℂ)‖ ^ 2 = 1 := by
      simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact integral_lineFun_sq q
    rw [(memLp_lineFun q).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [h2, Real.one_rpow, ENNReal.ofReal_one, one_pow]
  have htot : ∑' s, a s = 1 := (tsum_integral_mul_lineFun_sq (memLp_lineFun q)).trans hnorm
  have hq : a q = 1 := by
    simp only [a, hc]
    simp_rw [← sq]
    rw [integral_lineFun_sq]
    simp
  have hr : a r = 0 := by
    classical
    by_contra hr
    have h2 : ∑ s ∈ {q, r}, a s ≤ 1 := htot ▸ sum_le_tsum _
    rw [Finset.sum_pair h, hq] at h2
    exact (ENNReal.lt_add_right ENNReal.one_ne_top hr).not_ge h2
  simp only [a, hc, pow_eq_zero_iff two_ne_zero, eNorm_eq_zero, Complex.ofReal_eq_zero] at hr
  exact hr

end Wilson

end GaborDeformation
