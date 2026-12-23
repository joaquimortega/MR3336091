/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Count
public import TauCeti.MeasureTheory.Integral.Exp.Decay
public import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Envelopes in the amalgam space `W(L^∞, L¹)`

Local suprema, sums over relatively separated families of points, convolutions of envelopes and
Schur's test (Section 3.2 of the paper).

## Implementation notes

* Sums over relatively separated families are compared with integrals by
  `IsRelSep.tsum_le_lintegral`; both sum estimates and the composition of matrices use it.
* The composition envelopes are the convolution of the local suprema
  (`amalgamNorm_lconv_sup1_lt_top`).
* The three forms of Schur's test are `TauCeti.eLpNorm_lintegral_mul_le` with counting measures.
* Section instances that a statement does not use are removed with `omit`.

Copied from MR4019089, `StrictDensity/Abstract/Amalgam.lean` (see `VENDORED.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace GaborDeformation.Loc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

universe u v

/-- The local supremum `sup_{B₁(x)} Θ`. -/
def sup1 (Θ : E → ℝ≥0∞) (x : E) : ℝ≥0∞ := ⨆ y ∈ ball x 1, Θ y

/-- The points `y j` are relatively separated: at most `N` indices have their point in a given
ball of radius `1`. -/
def IsRelSep {J : Type*} (N : ℕ) (y : J → E) : Prop :=
  ∀ z : E, (y ⁻¹' ball z 1).encard ≤ N

/-- The norm of `ℓ^p` for sequences with values in `[0, ∞]`. -/
def lpE {ι : Type*} (p : ℝ≥0∞) (g : ι → ℝ≥0∞) : ℝ≥0∞ :=
  if p = ∞ then ⨆ i, g i else (∑' i, g i ^ p.toReal) ^ (1 / p.toReal)

/-- The norm `lpNorm` of a complex sequence is the norm `lpE` of its moduli. -/
theorem lpNorm_eq_lpE {ι : Type*} (p : ℝ≥0∞) (c : ι → ℂ) :
    lpNorm p c = lpE p fun i ↦ ‖c i‖ₑ := by
  rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A value of `Θ` at a point of the unit ball around `x` is bounded by the local supremum. -/
theorem le_sup1_of_mem_ball (Θ : E → ℝ≥0∞) {x y : E} (h : y ∈ ball x 1) : Θ y ≤ sup1 Θ x :=
  le_iSup₂ (f := fun y (_ : y ∈ ball x 1) ↦ Θ y) y h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The local supremum is Borel measurable, for any function `Θ`. -/
theorem measurable_sup1 (Θ : E → ℝ≥0∞) : Measurable (sup1 Θ) := by
  refine measurable_of_Ioi fun a ↦ IsOpen.measurableSet ?_
  have h : sup1 Θ ⁻¹' Ioi a = ⋃ y ∈ {y | a < Θ y}, ball y 1 := by
    ext x
    simp only [mem_preimage, mem_Ioi, sup1, lt_iSup_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    exact exists_congr fun y ↦ by rw [mem_ball_comm, and_comm]
  rw [h]
  exact isOpen_biUnion fun _ _ ↦ isOpen_ball

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A function is bounded by its local supremum. -/
theorem le_sup1 (Θ : E → ℝ≥0∞) (x : E) : Θ x ≤ sup1 Θ x :=
  le_iSup₂ (f := fun y (_ : y ∈ ball x 1) ↦ Θ y) x (mem_ball_self one_pos)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The amalgam norm is the integral of the local supremum. -/
theorem amalgamNorm_eq (Θ : E → ℝ≥0∞) : amalgamNorm Θ = ∫⁻ x, sup1 Θ x := by
  rfl

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- The amalgam norm is monotone. -/
theorem amalgamNorm_mono {Θ Θ' : E → ℝ≥0∞} (h : ∀ x, Θ x ≤ Θ' x) :
    amalgamNorm Θ ≤ amalgamNorm Θ' :=
  lintegral_mono fun _ ↦ iSup₂_mono fun y _ ↦ h y

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The triangle inequality for the amalgam norm. -/
theorem amalgamNorm_add_le (Θ Θ' : E → ℝ≥0∞) :
    amalgamNorm (fun x ↦ Θ x + Θ' x) ≤ amalgamNorm Θ + amalgamNorm Θ' := by
  simp only [amalgamNorm_eq]
  rw [← lintegral_add_left (measurable_sup1 Θ)]
  exact lintegral_mono fun x ↦ iSup₂_le fun y hy ↦
    add_le_add (le_sup1_of_mem_ball Θ hy) (le_sup1_of_mem_ball Θ' hy)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The amalgam norm is homogeneous. -/
theorem amalgamNorm_const_mul (a : ℝ≥0∞) (Θ : E → ℝ≥0∞) :
    amalgamNorm (fun x ↦ a * Θ x) = a * amalgamNorm Θ := by
  have h : sup1 (fun x ↦ a * Θ x) = fun x ↦ a * sup1 Θ x := by
    funext x
    simp only [sup1, ENNReal.mul_iSup]
  rw [amalgamNorm_eq, amalgamNorm_eq, h, lintegral_const_mul a (measurable_sup1 Θ)]

/-- The amalgam norm is invariant under the reflection `x ↦ -x`. -/
theorem amalgamNorm_comp_neg (Θ : E → ℝ≥0∞) : amalgamNorm (fun x ↦ Θ (-x)) = amalgamNorm Θ := by
  have h : sup1 (fun x ↦ Θ (-x)) = fun x ↦ sup1 Θ (-x) := by
    funext x
    refine le_antisymm (iSup₂_le fun y hy ↦ le_sup1_of_mem_ball Θ ?_)
      (iSup₂_le fun y hy ↦ ?_)
    · rwa [mem_ball, dist_neg_neg, ← mem_ball]
    · have : -y ∈ ball x 1 := by rwa [mem_ball, ← dist_neg_neg, neg_neg, ← mem_ball]
      simpa only [neg_neg] using le_sup1_of_mem_ball (fun x ↦ Θ (-x)) this
  rw [amalgamNorm_eq, amalgamNorm_eq, h, lintegral_neg_eq_self (μ := volume) (sup1 Θ)]

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A ball of any radius around the origin is covered by finitely many unit balls. -/
theorem exists_finset_ball_subset_biUnion (R : ℝ) :
    ∃ t : Finset E, ball (0 : E) R ⊆ ⋃ e ∈ t, ball e 1 := by
  have := FiniteDimensional.proper ℝ E
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : E) R) one_pos
  refine ⟨ht.toFinset, ball_subset_closedBall.trans ?_⟩
  simpa only [Finite.mem_toFinset] using hcov

variable (E) in
/-- Taking local suprema again changes the amalgam norm by a constant factor. -/
theorem exists_amalgamNorm_sup1_le :
    ∃ C : ℝ≥0, ∀ Θ : E → ℝ≥0∞, amalgamNorm (sup1 Θ) ≤ C * amalgamNorm Θ := by
  obtain ⟨t, ht⟩ := exists_finset_ball_subset_biUnion (E := E) 2
  refine ⟨t.card, fun Θ ↦ ?_⟩
  have h : ∀ x, sup1 (sup1 Θ) x ≤ ∑ e ∈ t, sup1 Θ (x + e) := by
    refine fun x ↦ iSup₂_le fun w hw ↦ iSup₂_le fun y hy ↦ ?_
    have h2 : y - x ∈ ball (0 : E) 2 := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      calc dist y x ≤ dist y w + dist w x := dist_triangle _ _ _
        _ < 1 + 1 := add_lt_add (mem_ball.1 hy) (mem_ball.1 hw)
        _ = 2 := by norm_num
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 (ht h2)
    have h3 : y ∈ ball (x + e) 1 := by
      rw [mem_ball, dist_eq_norm] at hye ⊢
      rwa [← sub_sub]
    exact (le_sup1_of_mem_ball Θ h3).trans
      (Finset.single_le_sum (f := fun e ↦ sup1 Θ (x + e)) (fun _ _ ↦ zero_le) he)
  calc amalgamNorm (sup1 Θ) ≤ ∫⁻ x, ∑ e ∈ t, sup1 Θ (x + e) := lintegral_mono h
    _ = ∑ e ∈ t, ∫⁻ x, sup1 Θ (x + e) :=
      lintegral_finsetSum _ fun e _ ↦ (measurable_sup1 Θ).comp (measurable_add_const e)
    _ = (t.card : ℝ≥0) * amalgamNorm Θ := by
      simp [lintegral_add_right_eq_self, amalgamNorm_eq]

/-- Exponentials are envelopes. -/
theorem amalgamNorm_exp_lt_top (C : ℝ) {c : ℝ} (hc : 0 < c) :
    amalgamNorm (fun x : E ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖))) < ∞ := by
  have h : ∀ x : E, sup1 (fun x : E ↦ ENNReal.ofReal (C * Real.exp (-c * ‖x‖))) x ≤
      ENNReal.ofReal (|C| * Real.exp c) * ENNReal.ofReal (Real.exp (-(c * ‖x‖))) := by
    refine fun x ↦ iSup₂_le fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (abs_nonneg C))
    have h1 : ‖x‖ - ‖y‖ ≤ 1 := by
      refine (norm_sub_norm_le x y).trans ?_
      rw [← dist_eq_norm, dist_comm]
      exact (mem_ball.1 hy).le
    nlinarith
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (TauCeti.integrable_exp_neg_mul_norm (volume : Measure E) hc).lintegral_lt_top

/-- An envelope is a bounded function. -/
theorem exists_forall_le_of_amalgamNorm_lt_top {Θ : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    ∃ C : ℝ≥0, ∀ x, Θ x ≤ C := by
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have htop : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨(amalgamNorm Θ / volume (ball (0 : E) 1)).toNNReal, fun x ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.div_ne_top hΘ.ne h0),
    ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop),
    ← Measure.addHaar_ball_center volume x 1, ← setLIntegral_const]
  refine (setLIntegral_mono (measurable_sup1 Θ) fun u hu ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  exact le_sup1_of_mem_ball Θ (mem_ball_comm.1 hu)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- An envelope has finite integral. -/
theorem lintegral_le_amalgamNorm (Θ : E → ℝ≥0∞) : ∫⁻ x, Θ x ≤ amalgamNorm Θ :=
  lintegral_mono (le_sup1 Θ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The integral of a function of finite integral outside a large ball tends to zero. -/
theorem tendsto_setLIntegral_norm_gt {g : E → ℝ≥0∞} (hg : Measurable g) (hfin : ∫⁻ u, g u ≠ ∞) :
    Tendsto (fun ρ : ℝ ↦ ∫⁻ u in {u : E | ρ < ‖u‖}, g u) atTop (𝓝 0) := by
  have hm : ∀ ρ : ℝ, MeasurableSet {u : E | ρ < ‖u‖} := fun ρ ↦
    measurableSet_lt measurable_const measurable_norm
  simp_rw [← lintegral_indicator (hm _)]
  rw [← lintegral_zero (α := E) (μ := volume)]
  refine tendsto_lintegral_filter_of_dominated_convergence g
    (Eventually.of_forall fun ρ ↦ hg.indicator (hm ρ))
    (Eventually.of_forall fun ρ ↦ ae_of_all _ (indicator_le_self _ _)) hfin
    (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop ‖u‖] with ρ hρ
  exact (indicator_of_notMem (s := {u : E | ρ < ‖u‖}) (not_lt.2 hρ) g).symm

/-- The indicator of a ball around the origin is an envelope. -/
theorem amalgamNorm_indicator_one_ball_lt_top (r : ℝ) :
    amalgamNorm ((ball (0 : E) r).indicator 1) < ∞ := by
  have h : ∀ x : E, sup1 ((ball (0 : E) r).indicator 1) x ≤
      (ball (0 : E) (r + 1)).indicator 1 x := by
    refine fun x ↦ iSup₂_le fun y hy ↦ ?_
    by_cases h : y ∈ ball (0 : E) r
    swap
    · simp [h]
    have hx : x ∈ ball (0 : E) (r + 1) := by
      rw [mem_ball] at hy h ⊢
      linarith [dist_triangle x y 0, dist_comm x y]
    simp [h, hx]
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_indicator_one measurableSet_ball]
  exact measure_ball_lt_top

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The balls of radius `R` contain a bounded number of points. -/
theorem IsRelSep.exists_encard_le (N : ℕ) (R : ℝ) :
    ∃ N' : ℕ, ∀ {J : Type u} {y : J → E}, IsRelSep N y → ∀ z, (y ⁻¹' ball z R).encard ≤ N' := by
  obtain ⟨t, ht⟩ := exists_finset_ball_subset_biUnion (E := E) R
  refine ⟨t.card * N, fun {J y} hy z ↦ ?_⟩
  have hsub : y ⁻¹' ball z R ⊆ ⋃ e ∈ t, y ⁻¹' ball (z + e) 1 := by
    intro j hj
    have h0 : y j - z ∈ ball (0 : E) R := by
      rw [mem_ball_zero_iff, ← dist_eq_norm]
      exact mem_ball.1 hj
    obtain ⟨e, he, hje⟩ := mem_iUnion₂.1 (ht h0)
    refine mem_iUnion₂.2 ⟨e, he, ?_⟩
    rw [mem_preimage, mem_ball, dist_eq_norm, ← sub_sub]
    rwa [mem_ball, dist_eq_norm] at hje
  have hunion : ∀ s : Finset E, (⋃ e ∈ s, y ⁻¹' ball (z + e) 1).encard ≤ (s.card * N : ℕ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha, add_one_mul, add_comm,
        Nat.cast_add, add_comm ((s.card * N : ℕ) : ℕ∞)]
      exact (encard_union_le _ _).trans (add_le_add (hy _) ih)
  exact (encard_le_encard hsub).trans (hunion t)

omit [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
/-- A relatively separated family has a countable index type. -/
theorem IsRelSep.countable {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y) : Countable J := by
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℕ, ∀ m : ℕ, (y ⁻¹' ball (0 : E) m).encard ≤ t m := by
    choose t ht using fun m : ℕ ↦ IsRelSep.exists_encard_le (E := E) N m
    exact ⟨t, fun m ↦ ht m hy 0⟩
  have hcov : (⋃ m : ℕ, y ⁻¹' ball (0 : E) m) = univ := by
    refine eq_univ_of_forall fun j ↦ mem_iUnion.2 ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ‖y j‖
    exact ⟨m, mem_ball_zero_iff.2 hm⟩
  rw [← countable_univ_iff, ← hcov]
  exact countable_iUnion fun m ↦ (finite_of_encard_le_coe (ht m)).countable

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A set is relatively separated iff its inclusion is a relatively separated family. -/
theorem isRelativelySeparated_iff {Λ : Set E} :
    IsRelativelySeparated Λ ↔ ∃ N : ℕ, IsRelSep N ((↑) : Λ → E) := by
  have h : ∀ z : E, (Λ ∩ ball z 1).encard = (((↑) : Λ → E) ⁻¹' ball z 1).encard := fun z ↦ by
    rw [← Subtype.val_injective.encard_image, Subtype.image_preimage_coe]
  exact exists_congr fun N ↦ forall_congr' fun z ↦ by rw [h z]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] in
/-- A translate of a relatively separated family is relatively separated. -/
theorem IsRelSep.sub_right {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y) (z : E) :
    IsRelSep N fun j ↦ y j - z := by
  intro w
  have h : (fun j ↦ y j - z) ⁻¹' ball w 1 = y ⁻¹' ball (w + z) 1 := by
    ext j
    simp only [mem_preimage, mem_ball, dist_eq_norm]
    rw [sub_sub, add_comm z]
  rw [h]
  exact hy _

/-- A sum over a relatively separated family is bounded by an integral: if `a j` is at most `F` on
the unit ball around `y j`, then `∑ a j ≤ N |B₁|⁻¹ ∫ F`. -/
theorem IsRelSep.tsum_le_lintegral {J : Type*} {N : ℕ} {y : J → E} (hy : IsRelSep N y)
    {a : J → ℝ≥0∞} {F : E → ℝ≥0∞} (hF : Measurable F) (h : ∀ j, ∀ u ∈ ball (y j) 1, a j ≤ F u) :
    ∑' j, a j ≤ N * (volume (ball (0 : E) 1))⁻¹ * ∫⁻ u, F u := by
  have := hy.countable
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  have htop : volume (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
  have hpt : ∀ u, ∑' j, (ball (y j) 1).indicator F u ≤ N * F u := by
    intro u
    have h1 : (fun j ↦ (ball (y j) 1).indicator F u) =
        (y ⁻¹' ball u 1).indicator fun _ ↦ F u := by
      funext j
      classical
      simp only [Set.indicator_apply, mem_preimage]
      exact if_congr mem_ball_comm rfl rfl
    rw [h1, ← tsum_subtype, ENNReal.tsum_set_const]
    gcongr
    exact_mod_cast hy u
  have key : (∑' j, a j) * volume (ball (0 : E) 1) ≤ N * ∫⁻ u, F u := by
    calc (∑' j, a j) * volume (ball (0 : E) 1)
        = ∑' j, a j * volume (ball (0 : E) 1) := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' j, ∫⁻ u, (ball (y j) 1).indicator F u := by
        refine tsum_le_tsum fun j ↦ ?_
        rw [lintegral_indicator measurableSet_ball, ← Measure.addHaar_ball_center volume (y j) 1,
          ← setLIntegral_const]
        exact setLIntegral_mono hF (h j)
      _ = ∫⁻ u, ∑' j, (ball (y j) 1).indicator F u :=
        (lintegral_tsum fun j ↦ (hF.indicator measurableSet_ball).aemeasurable).symm
      _ ≤ ∫⁻ u, N * F u := lintegral_mono hpt
      _ = N * ∫⁻ u, F u := lintegral_const_mul _ hF
  rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl htop)]
  exact key

variable (E) in
/-- Sums of an envelope over a relatively separated family. -/
theorem exists_tsum_le :
    ∃ C : ℝ≥0, ∀ (Θ : E → ℝ≥0∞) (N : ℕ) {J : Type u} (y : J → E), IsRelSep N y →
      ∀ z, ∑' j, Θ (y j - z) ≤ C * N * amalgamNorm Θ := by
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  refine ⟨(volume (ball (0 : E) 1))⁻¹.toNNReal, fun Θ N J y hy z ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h0), mul_comm _ (N : ℝ≥0∞), amalgamNorm_eq]
  exact (hy.sub_right z).tsum_le_lintegral (measurable_sup1 Θ) fun j u hu ↦
    le_sup1_of_mem_ball Θ (mem_ball_comm.1 hu)

variable (E) in
/-- Sums over the points in a set, with the integral of the local supremum on a neighbourhood. -/
theorem exists_tsum_indicator_le :
    ∃ C : ℝ≥0, ∀ (Θ : E → ℝ≥0∞) (N : ℕ) {J : Type u} (y : J → E), IsRelSep N y →
      ∀ (S : Set E) (z : E), ∑' j, S.indicator Θ (y j - z) ≤
        C * N * ∫⁻ u in thickening 1 S, sup1 Θ u := by
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  refine ⟨(volume (ball (0 : E) 1))⁻¹.toNNReal, fun Θ N J y hy S z ↦ ?_⟩
  have hS : MeasurableSet (thickening 1 S) := isOpen_thickening.measurableSet
  rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.2 h0), mul_comm _ (N : ℝ≥0∞),
    ← lintegral_indicator hS]
  refine (hy.sub_right z).tsum_le_lintegral ((measurable_sup1 Θ).indicator hS) fun j u hu ↦ ?_
  by_cases hj : y j - z ∈ S
  swap
  · simp [hj]
  rw [indicator_of_mem hj]
  rw [indicator_of_mem (mem_thickening_iff.2 ⟨_, hj, mem_ball.1 hu⟩)]
  exact le_sup1_of_mem_ball Θ (mem_ball_comm.1 hu)

/-- The convolution of the local suprema of two envelopes is an envelope. -/
theorem amalgamNorm_lconv_sup1_lt_top {Θ Θ' : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞)
    (hΘ' : amalgamNorm Θ' < ∞) :
    amalgamNorm (fun t ↦ ∫⁻ s, sup1 Θ (t - s) * sup1 Θ' s) < ∞ := by
  have hm : Measurable fun q : E × E ↦ sup1 (sup1 Θ) (q.1 - q.2) * sup1 Θ' q.2 :=
    ((measurable_sup1 _).comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_sup1 Θ').comp measurable_snd)
  have h : ∀ t, sup1 (fun t ↦ ∫⁻ s, sup1 Θ (t - s) * sup1 Θ' s) t ≤
      ∫⁻ s, sup1 (sup1 Θ) (t - s) * sup1 Θ' s := by
    refine fun t ↦ iSup₂_le fun w hw ↦ lintegral_mono fun s ↦ ?_
    refine mul_le_mul' (le_sup1_of_mem_ball (sup1 Θ) ?_) le_rfl
    rwa [mem_ball, dist_sub_right]
  have heq : ∫⁻ t, ∫⁻ s, sup1 (sup1 Θ) (t - s) * sup1 Θ' s =
      amalgamNorm (sup1 Θ) * amalgamNorm Θ' := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have h1 : ∀ s, ∫⁻ t, sup1 (sup1 Θ) (t - s) * sup1 Θ' s =
        amalgamNorm (sup1 Θ) * sup1 Θ' s := fun s ↦ by
      rw [lintegral_mul_const _ (show Measurable fun t ↦ sup1 (sup1 Θ) (t - s) from
        (measurable_sup1 _).comp (measurable_sub_const s)),
        lintegral_sub_right_eq_self (sup1 (sup1 Θ)) s, amalgamNorm_eq]
    simp only [h1]
    rw [lintegral_const_mul _ (measurable_sup1 Θ'), amalgamNorm_eq Θ']
  obtain ⟨C, hC⟩ := exists_amalgamNorm_sup1_le E
  refine (lintegral_mono h).trans_lt (heq.trans_lt (ENNReal.mul_lt_top ?_ hΘ'))
  exact (hC Θ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hΘ)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The composition integral of two local suprema depends only on the difference of the points. -/
theorem lintegral_sup1_mul_sup1 (Θ Θ' : E → ℝ≥0∞) (x z : E) :
    ∫⁻ u, sup1 Θ (x - u) * sup1 Θ' (u - z) = ∫⁻ s, sup1 Θ (x - z - s) * sup1 Θ' s := by
  rw [← lintegral_sub_right_eq_self (fun s ↦ sup1 Θ (x - z - s) * sup1 Θ' s) z]
  simp only [sub_sub_sub_cancel_right]

/-- Composition of two localized matrices. -/
theorem exists_tsum_mul_le {Θ Θ' : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) (hΘ' : amalgamNorm Θ' < ∞)
    (N : ℕ) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧ ∀ {J : Type u} (y : J → E), IsRelSep N y →
      ∀ x z, ∑' j, Θ (x - y j) * Θ' (y j - z) ≤ W (x - z) := by
  have h0 : volume (ball (0 : E) 1) ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  refine ⟨fun t ↦ N * (volume (ball (0 : E) 1))⁻¹ * ∫⁻ s, sup1 Θ (t - s) * sup1 Θ' s, ?_,
    fun {J} y hy x z ↦ ?_⟩
  · rw [amalgamNorm_const_mul]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top N)
      (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))) (amalgamNorm_lconv_sup1_lt_top hΘ hΘ')
  · dsimp only
    rw [← lintegral_sup1_mul_sup1]
    refine hy.tsum_le_lintegral (((measurable_sup1 Θ).comp (measurable_const_sub x)).mul
      ((measurable_sup1 Θ').comp (measurable_sub_const z))) fun j u hu ↦ ?_
    refine mul_le_mul' (le_sup1_of_mem_ball Θ ?_) (le_sup1_of_mem_ball Θ' ?_)
    · rwa [mem_ball, dist_sub_left, dist_comm]
    · rwa [mem_ball, dist_sub_right, dist_comm]

/-- Composition of two localized integral kernels. -/
theorem exists_lintegral_mul_le {Θ Θ' : E → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞)
    (hΘ' : amalgamNorm Θ' < ∞) :
    ∃ W : E → ℝ≥0∞, amalgamNorm W < ∞ ∧
      ∀ x z, ∫⁻ u, sup1 Θ (x - u) * sup1 Θ' (u - z) ≤ W (x - z) :=
  ⟨_, amalgamNorm_lconv_sup1_lt_top hΘ hΘ', fun x z ↦ (lintegral_sup1_mul_sup1 Θ Θ' x z).le⟩

/-- `lpE` is the `L^p` seminorm for the counting measure. -/
theorem lpE_eq_eLpNorm_count {ι : Type*} [Countable ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p : ℝ≥0∞} (hp : 1 ≤ p) (g : ι → ℝ≥0∞) :
    lpE p g = eLpNorm g p Measure.count := by
  unfold lpE
  split_ifs with h
  · subst h
    simp only [eLpNorm_count_top, eNorm_eq_self]
  · rw [eLpNorm_count_eq_tsum (zero_lt_one.trans_le hp).ne' h]
    simp only [eNorm_eq_self]

/-- The constant in Schur's test when the row and column bounds agree. -/
private theorem rpow_one_sub_mul_rpow_toReal_inv {p : ℝ≥0∞} (hp : 1 ≤ p) (C : ℝ≥0∞) :
    C ^ (1 - p.toReal⁻¹) * C ^ p.toReal⁻¹ = C := by
  have h1 : 0 ≤ 1 - p.toReal⁻¹ := by
    rcases eq_or_ne p ∞ with rfl | h
    · simp
    · have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono h hp
      exact sub_nonneg.2 (inv_le_one_of_one_le₀ this)
  rw [← ENNReal.rpow_add_of_nonneg _ _ h1 (by positivity), sub_add_cancel, ENNReal.rpow_one]

/-- Schur's test for matrices. -/
theorem lpE_tsum_mul_le {I J : Type*} [Countable I] [Countable J] {k : I → J → ℝ≥0∞} {C : ℝ≥0∞}
    (hrow : ∀ i, ∑' j, k i j ≤ C) (hcol : ∀ j, ∑' i, k i j ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (g : J → ℝ≥0∞) : lpE p (fun i ↦ ∑' j, k i j * g j) ≤ C * lpE p g := by
  let : MeasurableSpace I := ⊤
  let : MeasurableSpace J := ⊤
  have h := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := Measure.count) (k := k)
    (measurable_of_countable _).aemeasurable (g := g) (measurable_of_countable _).aemeasurable hp
    (A := C) (B := C) (ae_of_all _ fun i ↦ by rw [lintegral_count]; exact hrow i)
    (ae_of_all _ fun j ↦ by rw [lintegral_count]; exact hcol j)
  simp only [lintegral_count] at h
  rwa [rpow_one_sub_mul_rpow_toReal_inv hp, ← lpE_eq_eLpNorm_count hp,
    ← lpE_eq_eLpNorm_count hp] at h

omit [BorelSpace E] in
/-- Schur's test for the synthesis operator from sequences to functions. -/
theorem eLpNorm_tsum_mul_le {J : Type*} [Countable J] {k : E → J → ℝ≥0∞}
    (hk : ∀ j, Measurable fun x ↦ k x j) {C : ℝ≥0∞} (hrow : ∀ x, ∑' j, k x j ≤ C)
    (hcol : ∀ j, ∫⁻ x, k x j ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p) (g : J → ℝ≥0∞) :
    eLpNorm (fun x ↦ ∑' j, k x j * g j) p volume ≤ C * lpE p g := by
  let : MeasurableSpace J := ⊤
  have h := TauCeti.eLpNorm_lintegral_mul_le (μ := volume) (ν := Measure.count) (k := k)
    (measurable_from_prod_countable_left hk).aemeasurable (g := g)
    (measurable_of_countable _).aemeasurable hp (A := C) (B := C)
    (ae_of_all _ fun x ↦ by rw [lintegral_count]; exact hrow x) (ae_of_all _ hcol)
  simp only [lintegral_count] at h
  rwa [rpow_one_sub_mul_rpow_toReal_inv hp, ← lpE_eq_eLpNorm_count hp] at h

omit [BorelSpace E] in
/-- Schur's test for the analysis operator from functions to sequences. -/
theorem lpE_lintegral_mul_le {J : Type*} [Countable J] {k : E → J → ℝ≥0∞}
    (hk : ∀ j, Measurable fun x ↦ k x j) {C : ℝ≥0∞} (hrow : ∀ x, ∑' j, k x j ≤ C)
    (hcol : ∀ j, ∫⁻ x, k x j ≤ C) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ≥0∞}
    (hf : AEMeasurable f volume) :
    lpE p (fun j ↦ ∫⁻ x, k x j * f x) ≤ C * eLpNorm f p volume := by
  let : MeasurableSpace J := ⊤
  have h := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := volume)
    (k := fun j x ↦ k x j) (measurable_from_prod_countable_right hk).aemeasurable hf hp
    (A := C) (B := C) (ae_of_all _ hcol)
    (ae_of_all _ fun x ↦ by rw [lintegral_count]; exact hrow x)
  rwa [rpow_one_sub_mul_rpow_toReal_inv hp, ← lpE_eq_eLpNorm_count hp] at h

end GaborDeformation.Loc
