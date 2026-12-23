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

theorem contDiff_window : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) window := by
  sorry

theorem window_eq_zero {x : ℝ} (hx : 1 / 2 ≤ |x|) : window x = 0 := by
  sorry

theorem hasCompactSupport_window : HasCompactSupport window := by
  sorry

theorem window_neg (x : ℝ) : window (-x) = window x := by
  sorry

/-- On `[0, 1/2]` only two translates of the window are not zero and their squares add up to `2`. -/
theorem window_sq_add_window_sub_sq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    window x ^ 2 + window (x - 1 / 2) ^ 2 = 2 := by
  sorry

/-- The functions have norm `1`. -/
theorem integral_lineFun_sq (q : Index) : ∫ x, lineFun q x ^ 2 = 1 := by
  sorry

/-- **Parseval's identity** for the Wilson system of the line. -/
theorem tsum_integral_mul_lineFun_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    ∑' q : Index, ‖∫ x, f x * lineFun q x‖ₑ ^ 2 = eLpNorm f 2 ^ 2 := by
  sorry

/-- The functions of the Wilson system of the line are orthonormal. -/
theorem integral_lineFun_mul_lineFun (q r : Index) [Decidable (q = r)] :
    ∫ x, lineFun q x * lineFun r x = if q = r then 1 else 0 := by
  sorry

end Wilson

end GaborDeformation
