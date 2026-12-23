/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Sjostrand.Partition

/-!
# Sjöstrand's lemma: the commutators with the partition of unity

Steps 2–5 of the proof of Proposition A.1. The entries of the localized commutators
`[A, φ_k] φ_m` are bounded by a matrix whose Schur norms, in `(k, m)`, form a matrix with a Schur
norm that tends to `0` with the scale `ε`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GaborDeformation.Sjostrand

open GaborDeformation.Loc

variable {ι : Type} [Fintype ι]

/-! ## The smallness of the envelope (step 3) -/

/-- The envelope `Θ_ε(u) = Θ(u) min(1, n ε |u|)`. -/
def cut (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (ε : ℝ) (u : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  Θ u * ENNReal.ofReal (min 1 (Fintype.card ι * ε * ‖u‖))

/-- The norm of `Θ_ε` tends to `0`. -/
theorem tendsto_amalgamNorm_cut {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    Tendsto (fun ε ↦ amalgamNorm (cut Θ ε)) (𝓝[>] 0) (𝓝 0) := by
  set w : ℝ → EuclideanSpace ℝ ι → ℝ≥0∞ := fun ε x ↦
    sup1 Θ x * ENNReal.ofReal (min 1 (Fintype.card ι * ε * (‖x‖ + 1))) with hw
  have hfin : ∫⁻ x, sup1 Θ x ≠ ∞ := by
    rw [← amalgamNorm_eq]
    exact hΘ.ne
  have hle : ∀ ε, 0 < ε → amalgamNorm (cut Θ ε) ≤ ∫⁻ x, w ε x := by
    intro ε hε
    rw [amalgamNorm_eq]
    refine lintegral_mono fun x ↦ iSup₂_le fun u hu ↦ ?_
    refine mul_le_mul' (le_sup1_of_mem_ball Θ hu) (ENNReal.ofReal_le_ofReal ?_)
    refine min_le_min le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : ‖u - x‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hu
    linarith [norm_le_insert' u x]
  have hlim : Tendsto (fun ε ↦ ∫⁻ x, w ε x) (𝓝[>] 0) (𝓝 (∫⁻ _ : EuclideanSpace ℝ ι, 0)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (sup1 Θ) ?_ ?_ hfin ?_
    · exact Eventually.of_forall fun ε ↦ (measurable_sup1 Θ).mul (by fun_prop)
    · refine Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ ?_
      exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (min_le_left _ _))
    · filter_upwards [ae_lt_top (measurable_sup1 Θ) hfin] with x hx
      have h : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (min 1 (Fintype.card ι * ε * (‖x‖ + 1))))
          (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun ε : ℝ ↦
            ENNReal.ofReal (min 1 (Fintype.card ι * ε * (‖x‖ + 1))) :=
          ENNReal.continuous_ofReal.comp (by fun_prop)
        have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa using h0
      simpa [hw] using ENNReal.Tendsto.const_mul h (Or.inr hx.ne)
  rw [lintegral_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using hle ε hε

/-- The integral of `sup₁ Θ` far from the origin tends to `0` with `ε`. -/
theorem tendsto_farIntegral {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) :
    Tendsto (fun ε : ℝ ↦ ∫⁻ u in {u : EuclideanSpace ℝ ι | ε⁻¹ < ‖u‖}, sup1 Θ u)
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_setLIntegral_norm_gt (measurable_sup1 Θ) ?_).comp tendsto_inv_nhdsGT_zero
  rw [← amalgamNorm_eq]
  exact hΘ.ne

/-! ## The boxes (steps 4 and 5) -/

/-- The indices `m` and `k` are close. -/
def Near (m k : ι → ℕ) : Prop := ∀ l, m l ≤ k l + 3 ∧ k l ≤ m l + 3

/-- The set of the `u` with `|ε u - d|_∞ < r`. -/
def box (ε r : ℝ) (d : ι → ℝ) : Set (EuclideanSpace ℝ ι) := {u | ∀ l, |ε * u l - d l| < r}

/-- The centre `τ k - τ' m`. -/
def centre (τ τ' : ι → ℤˣ) (k m : ι → ℕ) (l : ι) : ℝ :=
  ((τ l : ℤ) : ℝ) * k l - ((τ' l : ℤ) : ℝ) * m l

/-- The box of radius `3` around `(τ k - τ' m) / ε`, taken empty if `m` and `k` are close. -/
def farBox (ε : ℝ) (τ τ' : ι → ℤˣ) (k m : ι → ℕ) : Set (EuclideanSpace ℝ ι) :=
  {u | ¬ Near m k ∧ u ∈ box ε 3 (centre τ τ' k m)}

omit [Fintype ι] in
/-- Boxes are measurable. -/
theorem measurableSet_box [Finite ι] (ε r : ℝ) (d : ι → ℝ) : MeasurableSet (box ε r d) := by
  unfold box
  rw [ofPred_forall]
  exact MeasurableSet.iInter fun l ↦ measurableSet_lt (by fun_prop) measurable_const

omit [Fintype ι] in
/-- The sets `farBox` are measurable. -/
theorem measurableSet_farBox [Finite ι] (ε : ℝ) (τ τ' : ι → ℤˣ) (k m : ι → ℕ) :
    MeasurableSet (farBox ε τ τ' k m) :=
  (MeasurableSet.const _).inter (measurableSet_box _ _ _)

/-- The unit neighbourhood of a box of radius `2` is in the box of radius `3`. -/
theorem thickening_box_subset {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (d : ι → ℝ) :
    thickening 1 (box ε 2 d) ⊆ box ε 3 d := by
  intro u hu l
  obtain ⟨v, hv, huv⟩ := mem_thickening_iff.1 hu
  have h1 : |u l - v l| ≤ 1 := by
    rw [dist_eq_norm] at huv
    exact (PiLp.norm_apply_le (u - v) l).trans huv.le
  have h2 : |ε * (u l - v l)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hε]
    exact (mul_le_mul hε1 h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have e : ε * u l - d l = ε * (u l - v l) + (ε * v l - d l) := by ring
  rw [e]
  exact (abs_add_le _ _).trans_lt (by linarith [hv l])

/-- The points of the far boxes are far from the origin. -/
theorem lt_norm_of_mem_farBox {ε : ℝ} (hε : 0 < ε) {τ τ' : ι → ℤˣ} {k m : ι → ℕ}
    {u : EuclideanSpace ℝ ι} (hu : u ∈ farBox ε τ τ' k m) : ε⁻¹ < ‖u‖ := by
  obtain ⟨hfar, hbox⟩ := hu
  obtain ⟨l, hl⟩ := not_forall.1 hfar
  have h4 : (4 : ℝ) ≤ |(k l : ℝ) - m l| := by
    rcases not_and_or.1 hl with h | h
    · have : (k l : ℝ) + 4 ≤ m l := by exact_mod_cast (by omega : k l + 4 ≤ m l)
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have : (m l : ℝ) + 4 ≤ k l := by exact_mod_cast (by omega : m l + 4 ≤ k l)
      exact le_trans (by linarith) (le_abs_self _)
  have h5 : |(k l : ℝ) - m l| ≤ |centre τ τ' k m l| := by
    have := abs_abs_sub_abs_le_abs_sub (((τ l : ℤ) : ℝ) * k l) (((τ' l : ℤ) : ℝ) * m l)
    simpa only [abs_mul, abs_sign, one_mul, Nat.abs_cast, centre] using this
  have h6 : 1 < |ε * u l| := by
    have h7 := abs_sub_abs_le_abs_sub (centre τ τ' k m l) (ε * u l)
    rw [abs_sub_comm (centre τ τ' k m l)] at h7
    linarith [hbox l]
  rw [abs_mul, abs_of_pos hε] at h6
  have h8 : |u l| ≤ ‖u‖ := PiLp.norm_apply_le u l
  rw [inv_lt_iff_one_lt_mul₀' hε]
  exact h6.trans_le (mul_le_mul_of_nonneg_left h8 hε.le)

/-- Far indices have disjoint supports. -/
theorem bump_mul_bump_eq_zero {ε : ℝ} {k m : ι → ℕ} (h : ¬ Near m k) (z : EuclideanSpace ℝ ι) :
    bump ε k z * bump ε m z = 0 := by
  by_contra h0
  obtain ⟨hk, hm⟩ := mul_ne_zero_iff.1 h0
  refine h fun l ↦ ?_
  have h1 := abs_lt.1 (abs_lt_one_of_bump_ne_zero hk l)
  have h2 := abs_lt.1 (abs_lt_one_of_bump_ne_zero hm l)
  have h3 : (m l : ℝ) < k l + 2 := by linarith [h1.2, h2.1]
  have h4 : (k l : ℝ) < m l + 2 := by linarith [h1.1, h2.2]
  have h5 : m l < k l + 2 := by exact_mod_cast h3
  have h6 : k l < m l + 2 := by exact_mod_cast h4
  omega

/-- If `x` and `y` are in the supports of `φ_k` and `φ_m`, then `x - σ y` is in one of the boxes of
radius `2`. -/
theorem exists_mem_box {ε : ℝ} {k m : ι → ℕ} {x y : EuclideanSpace ℝ ι} (hx : bump ε k x ≠ 0)
    (hy : bump ε m y ≠ 0) (σ : ι → ℤˣ) :
    ∃ τ τ' : ι → ℤˣ, x - reflect σ y ∈ box ε 2 (centre τ τ' k m) := by
  let s : ℝ → ℤˣ := fun t ↦ if 0 ≤ t then 1 else -1
  have hs : ∀ t : ℝ, t = ((s t : ℤ) : ℝ) * |t| := by
    intro t
    by_cases h : 0 ≤ t
    · simp [s, h, abs_of_nonneg h]
    · simp [s, h, abs_of_neg (not_le.1 h)]
  refine ⟨fun l ↦ s (x l), fun l ↦ σ l * s (y l), fun l ↦ ?_⟩
  have e : ε * (x - reflect σ y) l - centre (fun l ↦ s (x l)) (fun l ↦ σ l * s (y l)) k m l
      = ((s (x l) : ℤ) : ℝ) * (ε * |x l| - k l)
        - (((σ l * s (y l) : ℤˣ) : ℤ) : ℝ) * (ε * |y l| - m l) := by
    rw [PiLp.sub_apply, reflect_apply, centre, Units.val_mul, Int.cast_mul]
    linear_combination ε * hs (x l) - ε * ((σ l : ℤ) : ℝ) * hs (y l)
  rw [e]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_sign, abs_sign, one_mul, one_mul]
  linarith [abs_lt_one_of_bump_ne_zero hx l, abs_lt_one_of_bump_ne_zero hy l]

/-! ## Finite overlapping -/

/-- An open interval of length `6` contains at most `6` natural numbers. -/
theorem exists_finset_abs_sub_lt (t : ℝ) :
    ∃ F : Finset ℕ, F.card ≤ 6 ∧ ∀ m : ℕ, |t - m| < 3 → m ∈ F := by
  have h : {m : ℕ | |t - m| < 3}.encard ≤ (6 : ℕ) := by
    have h6 : (Finset.Icc (⌊t⌋ - 2) (⌊t⌋ + 3)).card = 6 := by
      rw [Int.card_Icc]
      omega
    rw [← h6, ← encard_coe_eq_coe_finsetCard]
    refine encard_le_encard_of_injOn (f := fun m : ℕ ↦ (m : ℤ)) (fun m hm ↦ ?_)
      Nat.cast_injective.injOn
    have h1 := abs_lt.1 (show |t - m| < 3 from hm)
    have h2 := Int.floor_le t
    have h3 := Int.lt_floor_add_one t
    have h4 : ⌊t⌋ - 3 < (m : ℤ) := by
      have : (⌊t⌋ : ℝ) - 3 < ((m : ℤ) : ℝ) := by
        rw [Int.cast_natCast]
        linarith [h1.2]
      exact_mod_cast this
    have h5 : (m : ℤ) < ⌊t⌋ + 4 := by
      have : ((m : ℤ) : ℝ) < (⌊t⌋ : ℝ) + 4 := by
        rw [Int.cast_natCast]
        linarith [h1.1]
      exact_mod_cast this
    rw [Finset.coe_Icc, mem_Icc]
    change _ ≤ (m : ℤ) ∧ (m : ℤ) ≤ _
    omega
  have hfin : {m : ℕ | |t - m| < 3}.Finite := finite_of_encard_le_coe h
  refine ⟨hfin.toFinset, ?_, fun m hm ↦ hfin.mem_toFinset.2 hm⟩
  rw [hfin.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

/-- At most `6 ^ n` integer points are in a cube of side `6`, also after a reflection. -/
theorem exists_finset_cube (r : ι → ℝ) (τ : ι → ℤˣ) :
    ∃ F : Finset (ι → ℕ), F.card ≤ 6 ^ Fintype.card ι ∧
      ∀ m : ι → ℕ, (∀ l, |r l - ((τ l : ℤ) : ℝ) * m l| < 3) → m ∈ F := by
  classical
  choose F hF hmem using fun l ↦ exists_finset_abs_sub_lt (((τ l : ℤ) : ℝ) * r l)
  refine ⟨Fintype.piFinset F, ?_, fun m hm ↦ Fintype.mem_piFinset.2 fun l ↦ hmem l _ ?_⟩
  · rw [Fintype.card_piFinset]
    exact Finset.prod_le_pow_card _ _ 6 fun l _ ↦ hF l
  · have e : ((τ l : ℤ) : ℝ) * r l - m l
        = ((τ l : ℤ) : ℝ) * (r l - ((τ l : ℤ) : ℝ) * m l) := by
      rw [mul_sub, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, Int.cast_one, one_mul]
    rw [e, abs_mul, abs_sign, one_mul]
    exact hm l

/-- Integrals over sets with finite overlapping. -/
theorem tsum_setLIntegral_le_mul {α β : Type*} [Countable α] [MeasurableSpace β] {ν : Measure β}
    {f : β → ℝ≥0∞} (hf : Measurable f) {T : α → Set β} (hT : ∀ a, MeasurableSet (T a))
    {R : Set β} (hR : MeasurableSet R) {M : ℕ}
    (h : ∀ u, ∃ F : Finset α, F.card ≤ M ∧ ∀ a, u ∈ T a → a ∈ F ∧ u ∈ R) :
    ∑' a, ∫⁻ u in T a, f u ∂ν ≤ M * ∫⁻ u in R, f u ∂ν := by
  simp_rw [← lintegral_indicator (hT _)]
  rw [← lintegral_tsum fun a ↦ (hf.indicator (hT a)).aemeasurable,
    ← lintegral_indicator hR, ← lintegral_const_mul _ (hf.indicator hR)]
  refine lintegral_mono fun u ↦ ?_
  obtain ⟨F, hF, hu⟩ := h u
  rw [tsum_eq_sum (s := F) fun a ha ↦ indicator_of_notMem (fun h ↦ ha (hu a h).1) _]
  refine (Finset.sum_le_card_nsmul _ _ (R.indicator f u) fun a _ ↦ ?_).trans ?_
  · by_cases ha : u ∈ T a
    · rw [indicator_of_mem ha, indicator_of_mem (hu a ha).2]
    · rw [indicator_of_notMem ha]
      exact zero_le
  · rw [nsmul_eq_mul]
    gcongr

/-- The integrals over the far boxes, summed over one of the two indices. -/
theorem tsum_farBox_le {ε : ℝ} (hε : 0 < ε) (τ τ' : ι → ℤˣ)
    {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f) :
    (∀ k, ∑' m, ∫⁻ u in farBox ε τ τ' k m, f u ≤
      (6 ^ Fintype.card ι : ℕ) * ∫⁻ u in {u | ε⁻¹ < ‖u‖}, f u) ∧
    ∀ m, ∑' k, ∫⁻ u in farBox ε τ τ' k m, f u ≤
      (6 ^ Fintype.card ι : ℕ) * ∫⁻ u in {u | ε⁻¹ < ‖u‖}, f u := by
  classical
  have hR : MeasurableSet {u : EuclideanSpace ℝ ι | ε⁻¹ < ‖u‖} :=
    measurableSet_lt measurable_const measurable_norm
  constructor
  · refine fun k ↦ tsum_setLIntegral_le_mul hf (fun m ↦ measurableSet_farBox _ _ _ _ _) hR
      fun u ↦ ?_
    obtain ⟨F, hF, h⟩ := exists_finset_cube (fun l ↦ ((τ l : ℤ) : ℝ) * k l - ε * u l) τ'
    refine ⟨F, hF, fun m hm ↦ ⟨h m fun l ↦ ?_, lt_norm_of_mem_farBox hε hm⟩⟩
    rw [abs_sub_comm]
    refine lt_of_eq_of_lt (congrArg _ ?_) (hm.2 l)
    rw [centre]
    ring
  · refine fun m ↦ tsum_setLIntegral_le_mul hf (fun k ↦ measurableSet_farBox _ _ _ _ _) hR
      fun u ↦ ?_
    obtain ⟨F, hF, h⟩ := exists_finset_cube (fun l ↦ ε * u l + ((τ' l : ℤ) : ℝ) * m l) τ
    refine ⟨F, hF, fun k hk ↦ ⟨h k fun l ↦ ?_, lt_norm_of_mem_farBox hε hk⟩⟩
    refine lt_of_eq_of_lt (congrArg _ ?_) (hk.2 l)
    rw [centre]
    ring

/-! ## Sums over the points -/

/-- A sum of `S.indicator Θ (x - y_j)` over `j`, for a box `S`. -/
theorem tsum_box_sub_right {C : ℝ≥0}
    (hC : ∀ (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (N : ℕ) {J : Type} (y : J → EuclideanSpace ℝ ι),
      IsRelSep N y → ∀ (S : Set (EuclideanSpace ℝ ι)) z,
        ∑' j, S.indicator Θ (y j - z) ≤ C * N * ∫⁻ u in thickening 1 S, sup1 Θ u)
    (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) {N : ℕ} {J : Type} {y : J → EuclideanSpace ℝ ι}
    (hy : IsRelSep N y) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (d : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    ∑' j, (box ε 2 d).indicator Θ (x - y j) ≤ C * N * ∫⁻ u in box ε 3 d, sup1 Θ u := by
  have h := hC (fun u ↦ Θ (-u)) N y hy (box ε 2 (-d)) x
  have hneg : ∀ (r : ℝ) (u : EuclideanSpace ℝ ι), u ∈ box ε r (-d) ↔ -u ∈ box ε r d := by
    intro r u
    refine forall_congr' fun l ↦ ?_
    have e : ε * (-u) l - d l = -(ε * u l - (-d) l) := by
      rw [PiLp.neg_apply, Pi.neg_apply]
      ring
    rw [e, abs_neg]
  have e : ∀ j, (box ε 2 (-d)).indicator (fun u ↦ Θ (-u)) (y j - x)
      = (box ε 2 d).indicator Θ (x - y j) := by
    intro j
    have hiff : y j - x ∈ box ε 2 (-d) ↔ x - y j ∈ box ε 2 d := by rw [hneg, neg_sub]
    by_cases h : x - y j ∈ box ε 2 d
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h), neg_sub]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
  have hs : ∀ u, sup1 (fun u ↦ Θ (-u)) u = sup1 Θ (-u) := by
    intro u
    refine le_antisymm (iSup₂_le fun v hv ↦ le_sup1_of_mem_ball Θ ?_)
      (iSup₂_le fun v hv ↦ ?_)
    · rwa [mem_ball, dist_neg_neg]
    · have h := le_sup1_of_mem_ball (fun u ↦ Θ (-u)) (x := u) (y := -v)
        (by rwa [mem_ball, ← dist_neg_neg, neg_neg])
      simpa only [neg_neg] using h
  simp_rw [e, hs] at h
  refine h.trans (mul_le_mul_right ?_ _)
  have hsub : thickening 1 (box ε 2 (-d)) ⊆ Neg.neg ⁻¹' box ε 3 d := fun u hu ↦
    (hneg 3 u).1 (thickening_box_subset hε hε1 _ hu)
  refine (lintegral_mono_set hsub).trans_eq ?_
  exact (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage
    (measurableSet_box _ _ _) (measurable_sup1 Θ)

/-! ## The bound of the commutators -/

/-- The entry `(i, j)` of the matrix that bounds the localized commutator `[A, φ_k] φ_m`. -/
def entry {I J : Type} (ε : ℝ) (a : I → J → ℝ≥0∞) (x : I → EuclideanSpace ℝ ι)
    (y : J → EuclideanSpace ℝ ι) (k m : ι → ℕ) (i : I) (j : J) : ℝ≥0∞ :=
  a i j * ENNReal.ofReal |bump ε k (x i) - bump ε k (y j)| * ENNReal.ofReal (bump ε m (y j))

/-- The differences of the values of a function of the partition are at most `1`. -/
theorem abs_bump_sub_le_one (ε : ℝ) (k : ι → ℕ) (x z : EuclideanSpace ℝ ι) :
    |bump ε k x - bump ε k z| ≤ 1 :=
  abs_sub_le_of_nonneg_of_le (bump_nonneg _ _ _) (bump_le_one _ _ _) (bump_nonneg _ _ _)
    (bump_le_one _ _ _)

/-- The entries are bounded by the envelope `Θ_ε`. -/
theorem entry_le_sum_cut [DecidableEq ι] {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} {I J : Type} {ε : ℝ}
    (hε : 0 ≤ ε) {a : I → J → ℝ≥0∞} {x : I → EuclideanSpace ℝ ι} {y : J → EuclideanSpace ℝ ι}
    (ha : ∀ i j, a i j ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) (k m : ι → ℕ) (i : I)
    (j : J) : entry ε a x y k m i j ≤ ∑ σ : ι → ℤˣ, cut Θ ε (x i - reflect σ (y j)) := by
  refine (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (bump_le_one _ _ _))).trans ?_
  refine (mul_le_mul_left (ha i j) _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  exact le_min (abs_bump_sub_le_one _ _ _ _) (abs_bump_sub_le hε k σ _ _)

/-- For far indices the entries are bounded by the envelope on the boxes. -/
theorem entry_le_sum_box [DecidableEq ι] {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} {I J : Type} {ε : ℝ}
    {a : I → J → ℝ≥0∞} {x : I → EuclideanSpace ℝ ι} {y : J → EuclideanSpace ℝ ι}
    (ha : ∀ i j, a i j ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) {k m : ι → ℕ}
    (hkm : ¬ Near m k) (i : I) (j : J) :
    entry ε a x y k m i j ≤ ∑ σ : ι → ℤˣ, ∑ τ : ι → ℤˣ, ∑ τ' : ι → ℤˣ,
      (box ε 2 (centre τ τ' k m)).indicator Θ (x i - reflect σ (y j)) := by
  unfold entry
  by_cases hm : bump ε m (y j) = 0
  · simp [hm]
  have hk : bump ε k (y j) = 0 :=
    (mul_eq_zero.1 (bump_mul_bump_eq_zero hkm (y j))).resolve_right hm
  by_cases hxk : bump ε k (x i) = 0
  · simp [hxk, hk]
  refine (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (bump_le_one _ _ _))).trans ?_
  refine (mul_le_of_le_one_right'
    (ENNReal.ofReal_le_one.2 (abs_bump_sub_le_one _ _ _ _))).trans ?_
  refine (ha i j).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
  obtain ⟨τ, τ', h⟩ := exists_mem_box hxk hm σ
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ τ))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ τ'))
  rw [indicator_of_mem h]

/-- The contribution of the close indices. -/
def nearTerm [DecidableEq ι] (C : ℝ≥0) (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (N : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  Fintype.card (ι → ℤˣ) * (C * N * amalgamNorm (cut Θ ε))

/-- The contribution of the far indices. -/
def farTerm [DecidableEq ι] (C : ℝ≥0) (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (N : ℕ) (ε : ℝ)
    (m k : ι → ℕ) : ℝ≥0∞ :=
  ∑ _σ : ι → ℤˣ, ∑ τ : ι → ℤˣ, ∑ τ' : ι → ℤˣ, C * N * ∫⁻ u in farBox ε τ τ' k m, sup1 Θ u

/-- The rows and the columns of the entries are bounded by `nearTerm`. -/
theorem tsum_entry_le_nearTerm [DecidableEq ι] {C : ℝ≥0}
    (hC : ∀ (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (N : ℕ) {J : Type} (y : J → EuclideanSpace ℝ ι),
      IsRelSep N y → ∀ z, ∑' j, Θ (y j - z) ≤ C * N * amalgamNorm Θ)
    {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} {N : ℕ} {I J : Type} {x : I → EuclideanSpace ℝ ι}
    {y : J → EuclideanSpace ℝ ι} (hx : IsRelSep N x) (hy : IsRelSep N y) {a : I → J → ℝ≥0∞}
    (ha : ∀ i j, a i j ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) {ε : ℝ} (hε : 0 ≤ ε)
    (k m : ι → ℕ) :
    (∀ i, ∑' j, entry ε a x y k m i j ≤ nearTerm C Θ N ε) ∧
      ∀ j, ∑' i, entry ε a x y k m i j ≤ nearTerm C Θ N ε := by
  unfold nearTerm
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  constructor
  · intro i
    refine (tsum_le_tsum fun j ↦ entry_le_sum_cut hε ha k m i j).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have h := hC (fun u ↦ cut Θ ε (-u)) N _ (isRelSep_reflect hy σ) (x i)
    simpa only [neg_sub, amalgamNorm_comp_neg] using h
  · intro j
    refine (tsum_le_tsum fun i ↦ entry_le_sum_cut hε ha k m i j).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    exact Finset.sum_le_sum fun σ _ ↦ hC (cut Θ ε) N x hx _

/-- For far indices the rows and the columns of the entries are bounded by `farTerm`. -/
theorem tsum_entry_le_farTerm [DecidableEq ι] {C : ℝ≥0}
    (hC : ∀ (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (N : ℕ) {J : Type} (y : J → EuclideanSpace ℝ ι),
      IsRelSep N y → ∀ (S : Set (EuclideanSpace ℝ ι)) z,
        ∑' j, S.indicator Θ (y j - z) ≤ C * N * ∫⁻ u in thickening 1 S, sup1 Θ u)
    {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} {N : ℕ} {I J : Type} {x : I → EuclideanSpace ℝ ι}
    {y : J → EuclideanSpace ℝ ι} (hx : IsRelSep N x) (hy : IsRelSep N y) {a : I → J → ℝ≥0∞}
    (ha : ∀ i j, a i j ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) {ε : ℝ} (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) {k m : ι → ℕ} (hkm : ¬ Near m k) :
    (∀ i, ∑' j, entry ε a x y k m i j ≤ farTerm C Θ N ε m k) ∧
      ∀ j, ∑' i, entry ε a x y k m i j ≤ farTerm C Θ N ε m k := by
  have hfarBox : ∀ τ τ' : ι → ℤˣ, farBox ε τ τ' k m = box ε 3 (centre τ τ' k m) := by
    intro τ τ'
    ext u
    exact and_iff_right hkm
  unfold farTerm
  constructor
  · intro i
    refine (tsum_le_tsum fun j ↦ entry_le_sum_box ha hkm i j).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun τ' _ ↦ ?_
    rw [hfarBox]
    exact tsum_box_sub_right hC Θ (isRelSep_reflect hy σ) hε hε1 _ _
  · intro j
    refine (tsum_le_tsum fun i ↦ entry_le_sum_box ha hkm i j).trans ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun τ' _ ↦ ?_
    rw [hfarBox]
    refine (hC Θ N x hx _ _).trans (mul_le_mul_right (lintegral_mono_set ?_) _)
    exact thickening_box_subset hε hε1 _

/-- There are at most `7 ^ n` indices close to a given one. -/
theorem tsum_near_le (T : ℝ≥0∞) (k : ι → ℕ)
    [DecidablePred fun m ↦ Near m k] [DecidablePred fun m ↦ Near k m] :
    (∑' m, if Near m k then T else 0) ≤ (7 ^ Fintype.card ι : ℕ) * T ∧
      (∑' m, if Near k m then T else 0) ≤ (7 ^ Fintype.card ι : ℕ) * T := by
  classical
  set s : Finset (ι → ℕ) := Fintype.piFinset fun l ↦ Finset.Icc (k l - 3) (k l + 3)
  have hs : s.card ≤ 7 ^ Fintype.card ι := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_le_pow_card _ _ 7 fun l _ ↦ ?_
    rw [Nat.card_Icc]
    omega
  have hmem : ∀ m, Near m k ∨ Near k m → m ∈ s := by
    refine fun m hm ↦ Fintype.mem_piFinset.2 fun l ↦ Finset.mem_Icc.2 ?_
    rcases hm with h | h <;> have := h l <;> omega
  have key : ∀ f : (ι → ℕ) → ℝ≥0∞, (∀ m, f m ≤ T) → (∀ m ∉ s, f m = 0) →
      ∑' m, f m ≤ (7 ^ Fintype.card ι : ℕ) * T := by
    intro f hf hf0
    rw [tsum_eq_sum hf0]
    refine (Finset.sum_le_card_nsmul _ _ _ fun m _ ↦ hf m).trans ?_
    rw [nsmul_eq_mul]
    gcongr
  constructor
  · refine key _ (fun m ↦ by split_ifs <;> simp) fun m hm ↦ ?_
    exact ite_eq_right fun h ↦ hm (hmem m (Or.inl h))
  · refine key _ (fun m ↦ by split_ifs <;> simp) fun m hm ↦ ?_
    exact ite_eq_right fun h ↦ hm (hmem m (Or.inr h))

/-- The sums of `farTerm` over one of the two indices. -/
theorem tsum_farTerm_le [DecidableEq ι] (C : ℝ≥0) (Θ : EuclideanSpace ℝ ι → ℝ≥0∞) (N : ℕ)
    {ε : ℝ} (hε : 0 < ε) (k : ι → ℕ) :
    let g : ℝ≥0∞ := Fintype.card (ι → ℤˣ)
    let B := g * g * g * (C * N) * (6 ^ Fintype.card ι : ℕ) *
      ∫⁻ u in {u : EuclideanSpace ℝ ι | ε⁻¹ < ‖u‖}, sup1 Θ u
    ∑' m, farTerm C Θ N ε m k ≤ B ∧ ∑' m, farTerm C Θ N ε k m ≤ B := by
  intro g B
  set R := ∫⁻ u in {u : EuclideanSpace ℝ ι | ε⁻¹ < ‖u‖}, sup1 Θ u
  have key : ∀ f : (ι → ℤˣ) → (ι → ℤˣ) → (ι → ℕ) → ℝ≥0∞,
      (∀ τ τ', ∑' m, f τ τ' m ≤ (6 ^ Fintype.card ι : ℕ) * R) →
      ∑' m, ∑ _σ : ι → ℤˣ, ∑ τ : ι → ℤˣ, ∑ τ' : ι → ℤˣ, C * N * f τ τ' m ≤ B := by
    intro f hf
    have e : B = ∑ _σ : ι → ℤˣ, ∑ _τ : ι → ℤˣ, ∑ _τ' : ι → ℤˣ,
        C * N * ((6 ^ Fintype.card ι : ℕ) * R) := by
      simp only [B, g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [e, Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun _ _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_le_sum fun τ' _ ↦ ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hf τ τ') _
  exact ⟨key _ fun τ τ' ↦ (tsum_farBox_le hε τ τ' (measurable_sup1 Θ)).1 k,
    key _ fun τ τ' ↦ (tsum_farBox_le hε τ τ' (measurable_sup1 Θ)).2 k⟩

/-- The bound of the sums of `V` tends to `0`. -/
theorem tendsto_commutatorBound {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞)
    {a b c d : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) (hd : d ≠ ∞) :
    Tendsto (fun ε : ℝ ↦ a * (b * (c * amalgamNorm (cut Θ ε))) +
      d * ∫⁻ u in {u : EuclideanSpace ℝ ι | ε⁻¹ < ‖u‖}, sup1 Θ u) (𝓝[>] 0) (𝓝 0) := by
  have h1 := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
    (tendsto_amalgamNorm_cut hΘ) (Or.inr hc)) (Or.inr hb)) (Or.inr ha)
  have h2 := ENNReal.Tendsto.const_mul (tendsto_farIntegral hΘ) (Or.inr hd)
  simpa only [mul_zero, add_zero] using h1.add h2

/-- **Steps 3–5.** A bound of the Schur norms of the localized commutators: the matrix `V` bounds
the rows and columns of the matrices `‖A_{ij}‖ |φ_k(x_i) - φ_k(y_j)| φ_m(y_j)`, and the rows and
columns of `V` are bounded by `δ ε`, which tends to `0`. -/
theorem exists_commutator_bound [DecidableEq ι] {Θ : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hΘ : amalgamNorm Θ < ∞) (N : ℕ) :
    ∃ δ : ℝ → ℝ≥0∞, Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ {I J : Type} {x : I → EuclideanSpace ℝ ι} {y : J → EuclideanSpace ℝ ι},
        IsRelSep N x → IsRelSep N y → ∀ a : I → J → ℝ≥0∞,
          (∀ i j, a i j ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ V : (ι → ℕ) → (ι → ℕ) → ℝ≥0∞,
            (∀ k, ∑' m, V m k ≤ δ ε) ∧ (∀ m, ∑' k, V m k ≤ δ ε) ∧
            (∀ k m i, ∑' j, entry ε a x y k m i j ≤ V m k) ∧
            ∀ k m j, ∑' i, entry ε a x y k m i j ≤ V m k := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_tsum_le (EuclideanSpace ℝ ι)
  obtain ⟨C₂, hC₂⟩ := exists_tsum_indicator_le (EuclideanSpace ℝ ι)
  set g : ℝ≥0∞ := (Fintype.card (ι → ℤˣ) : ℝ≥0∞)
  have hgt : g ≠ ∞ := ENNReal.natCast_ne_top _
  have hC : ∀ C : ℝ≥0, (C : ℝ≥0∞) * N ≠ ∞ := fun C ↦
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)
  refine ⟨_, tendsto_commutatorBound hΘ (a := (7 ^ Fintype.card ι : ℕ)) (b := g) (c := C₁ * N)
    (d := g * g * g * (C₂ * N) * (6 ^ Fintype.card ι : ℕ)) (ENNReal.natCast_ne_top _) hgt
    (hC C₁) (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hgt hgt) hgt) (hC C₂)) (ENNReal.natCast_ne_top _)),
    fun {I J x y} hx hy a ha ε hε hε1 ↦ ?_⟩
  refine ⟨fun m k ↦ (if Near m k then nearTerm C₁ Θ N ε else 0) + farTerm C₂ Θ N ε m k,
    fun k ↦ ?_, fun m ↦ ?_, fun k m i ↦ ?_, fun k m j ↦ ?_⟩
  · rw [tsum_add]
    exact add_le_add (tsum_near_le _ k).1 (tsum_farTerm_le C₂ Θ N hε k).1
  · rw [tsum_add]
    exact add_le_add (tsum_near_le _ m).2 (tsum_farTerm_le C₂ Θ N hε m).2
  · by_cases hkm : Near m k
    · exact le_add_right (((tsum_entry_le_nearTerm hC₁ hx hy ha hε.le k m).1 i).trans_eq
        (ite_eq_left hkm).symm)
    · exact le_add_left ((tsum_entry_le_farTerm hC₂ hx hy ha hε.le hε1 hkm).1 i)
  · by_cases hkm : Near m k
    · exact le_add_right (((tsum_entry_le_nearTerm hC₁ hx hy ha hε.le k m).2 j).trans_eq
        (ite_eq_left hkm).symm)
    · exact le_add_left ((tsum_entry_le_farTerm hC₂ hx hy ha hε.le hε1 hkm).2 j)

end GaborDeformation.Sjostrand
