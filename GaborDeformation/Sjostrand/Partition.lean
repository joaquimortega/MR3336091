/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Series

/-!
# Sjöstrand's lemma: the partition of unity and the `ℓ^p` tools

Step 1 and step 7 of the proof of Proposition A.1: the symmetric Lipschitz partition of unity
`bump ε k`, `k : ι → ℕ`, and the comparison of the `ℓ^p` norms of a sequence with the norms of its
localized parts.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace GaborDeformation.Sjostrand

open GaborDeformation.Loc

/-! ## The partition of unity -/

/-- The one-dimensional tent function `max 0 (1 - |s|)`. -/
def tent (s : ℝ) : ℝ := max 0 (1 - |s|)

/-- The tent function is nonnegative. -/
theorem tent_nonneg (s : ℝ) : 0 ≤ tent s := le_max_left _ _

/-- The tent function is at most `1`. -/
theorem tent_le_one (s : ℝ) : tent s ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

/-- The tent function is `1`-Lipschitz. -/
theorem abs_tent_sub_le (s t : ℝ) : |tent s - tent t| ≤ |s - t| := by
  unfold tent
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs (1 - |s|) (1 - |t|) (0 : ℝ)).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm s t]
  exact abs_abs_sub_abs_le_abs_sub t s

/-- The tent function vanishes outside `(-1, 1)`. -/
theorem abs_lt_one_of_tent_ne_zero {s : ℝ} (h : tent s ≠ 0) : |s| < 1 := by
  by_contra hs
  exact h (max_eq_left (by linarith [not_lt.1 hs]))

/-- The integer translates of the tent function add up to `1` on `[0, ∞)`. -/
theorem tent_add_tent {s : ℝ} (hs : 0 ≤ s) :
    tent (s - ⌊s⌋₊) + tent (s - (⌊s⌋₊ + 1 : ℕ)) = 1 := by
  have h1 := Nat.floor_le hs
  have h2 := Nat.lt_floor_add_one s
  have e1 : tent (s - ⌊s⌋₊) = 1 - (s - ⌊s⌋₊) := by
    rw [tent, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
  have e2 : tent (s - (⌊s⌋₊ + 1 : ℕ)) = s - ⌊s⌋₊ := by
    push_cast
    rw [tent, abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  rw [e1, e2]
  ring

/-- The difference of two products of numbers in `[0, 1]`. -/
theorem abs_prod_sub_prod_le {α : Type*} (s : Finset α) {a b : α → ℝ}
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : |∏ j ∈ s, a j| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ (ha j).1)]
      exact Finset.prod_le_one₀ (fun j _ ↦ (ha j).1) fun j _ ↦ (ha j).2
    have hbi : |b i| ≤ 1 := by
      rw [abs_of_nonneg (hb i).1]
      exact (hb i).2
    have e : a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j
        = (a i - b i) * ∏ j ∈ s, a j + b i * (∏ j ∈ s, a j - ∏ j ∈ s, b j) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hA
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hbi).trans ih

variable {ι : Type} [Fintype ι]

/-- The `k`-th function of the partition of unity at scale `ε`. -/
def bump (ε : ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : ℝ := ∏ l, tent (ε * |x l| - k l)

/-- The functions of the partition are nonnegative. -/
theorem bump_nonneg (ε : ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : 0 ≤ bump ε k x :=
  Finset.prod_nonneg fun _ _ ↦ tent_nonneg _

/-- The functions of the partition are at most `1`. -/
theorem bump_le_one (ε : ℝ) (k : ι → ℕ) (x : EuclideanSpace ℝ ι) : bump ε k x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ ↦ tent_nonneg _) fun _ _ ↦ tent_le_one _

/-- The support of `bump ε k`. -/
theorem abs_lt_one_of_bump_ne_zero {ε : ℝ} {k : ι → ℕ} {x : EuclideanSpace ℝ ι}
    (h : bump ε k x ≠ 0) (l : ι) : |ε * |x l| - k l| < 1 :=
  abs_lt_one_of_tent_ne_zero (Finset.prod_ne_zero_iff.1 h l (Finset.mem_univ l))

/-- The indices `k` for which `bump ε k x` can be nonzero. -/
def cell [DecidableEq ι] (ε : ℝ) (x : EuclideanSpace ℝ ι) : Finset (ι → ℕ) :=
  Fintype.piFinset fun l ↦ {⌊ε * |x l|⌋₊, ⌊ε * |x l|⌋₊ + 1}

/-- At most `2 ^ n` functions of the partition are nonzero at a point. -/
theorem card_cell_le [DecidableEq ι] (ε : ℝ) (x : EuclideanSpace ℝ ι) :
    (cell ε x).card ≤ 2 ^ Fintype.card ι := by
  rw [cell, Fintype.card_piFinset]
  exact Finset.prod_le_pow_card _ _ 2 fun l _ ↦ Finset.card_le_two

/-- Outside `cell ε x` the functions of the partition vanish at `x`. -/
theorem bump_eq_zero_of_notMem [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε) {k : ι → ℕ}
    {x : EuclideanSpace ℝ ι} (hk : k ∉ cell ε x) : bump ε k x = 0 := by
  by_contra h
  refine hk (Fintype.mem_piFinset.2 fun l ↦ ?_)
  have h1 := abs_lt.1 (abs_lt_one_of_bump_ne_zero h l)
  have hs : 0 ≤ ε * |x l| := mul_nonneg hε (abs_nonneg _)
  have h2 := Nat.floor_le hs
  have h3 := Nat.lt_floor_add_one (ε * |x l|)
  have h4 : ⌊ε * |x l|⌋₊ < k l + 1 := by
    have : (⌊ε * |x l|⌋₊ : ℝ) < k l + 1 := by linarith [h1.2]
    exact_mod_cast this
  have h5 : k l < ⌊ε * |x l|⌋₊ + 2 := by
    have : (k l : ℝ) < ⌊ε * |x l|⌋₊ + 2 := by linarith [h1.1]
    exact_mod_cast this
  rw [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- The functions of the partition add up to `1`. -/
theorem sum_cell [DecidableEq ι] {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ ι) :
    ∑ k ∈ cell ε x, bump ε k x = 1 := by
  unfold bump cell
  rw [← Finset.prod_univ_sum (fun l ↦ ({⌊ε * |x l|⌋₊, ⌊ε * |x l|⌋₊ + 1} : Finset ℕ))
    fun l (m : ℕ) ↦ tent (ε * |x l| - m)]
  refine Finset.prod_eq_one fun l _ ↦ ?_
  rw [Finset.sum_pair (Nat.ne_of_lt (Nat.lt_succ_self _))]
  exact tent_add_tent (mul_nonneg hε (abs_nonneg _))

/-- The functions of the partition add up to `1`, as a series in `[0, ∞]`. -/
theorem tsum_ofReal_bump {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ ι) :
    ∑' k, ENNReal.ofReal (bump ε k x) = 1 := by
  classical
  rw [tsum_eq_sum (s := cell ε x) fun k hk ↦ by simp [bump_eq_zero_of_notMem hε hk],
    ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ bump_nonneg _ _ _, sum_cell hε, ENNReal.ofReal_one]

/-- At every point some function of the partition is at least `2 ^ (-n)`. -/
theorem exists_one_le_mul_bump {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ ι) :
    ∃ k, 1 ≤ (2 : ℝ≥0∞) ^ Fintype.card ι * ENNReal.ofReal (bump ε k x) := by
  classical
  have hne : (cell ε x).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simpa [h] using sum_cell hε x
  have h2 : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  have h : ∑ _k ∈ cell ε x, ((2 : ℝ) ^ Fintype.card ι)⁻¹ ≤ ∑ k ∈ cell ε x, bump ε k x := by
    rw [sum_cell hε, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_le_one h2]
    exact_mod_cast card_cell_le ε x
  obtain ⟨k, -, hk⟩ := Finset.exists_le_of_sum_le hne h
  refine ⟨k, ?_⟩
  have e : (2 : ℝ≥0∞) ^ Fintype.card ι = ENNReal.ofReal (2 ^ Fintype.card ι) := by
    rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [e, ← ENNReal.ofReal_mul h2.le, ENNReal.one_le_ofReal]
  exact (inv_le_iff_one_le_mul₀' h2).1 hk

/-- The sum of the squares of the functions of the partition is bounded below. -/
theorem one_le_mul_tsum_sq {ε : ℝ} (hε : 0 ≤ ε) (x : EuclideanSpace ℝ ι) :
    1 ≤ (4 : ℝ≥0∞) ^ Fintype.card ι *
      ∑' k, ENNReal.ofReal (bump ε k x) * ENNReal.ofReal (bump ε k x) := by
  classical
  obtain ⟨k, hk⟩ := exists_one_le_mul_bump hε x
  have e : (4 : ℝ≥0∞) ^ Fintype.card ι = 2 ^ Fintype.card ι * 2 ^ Fintype.card ι := by
    rw [← mul_pow]
    norm_num
  calc (1 : ℝ≥0∞) = 1 * 1 := (one_mul _).symm
    _ ≤ (2 ^ Fintype.card ι * ENNReal.ofReal (bump ε k x)) *
        (2 ^ Fintype.card ι * ENNReal.ofReal (bump ε k x)) := mul_le_mul' hk hk
    _ = 4 ^ Fintype.card ι * (ENNReal.ofReal (bump ε k x) * ENNReal.ofReal (bump ε k x)) := by
        rw [e, mul_mul_mul_comm]
    _ ≤ _ := mul_le_mul_right
        (le_tsum (fun k ↦ ENNReal.ofReal (bump ε k x) * ENNReal.ofReal (bump ε k x)) k) _

/-! ## Reflections -/

/-- The coordinates of a reflected point. -/
theorem reflect_apply (σ : ι → ℤˣ) (x : EuclideanSpace ℝ ι) (l : ι) :
    reflect σ x l = ((σ l : ℤ) : ℝ) * x l := rfl

/-- A sign has modulus `1`. -/
theorem abs_sign (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- Reflections are involutions. -/
theorem reflect_reflect (σ : ι → ℤˣ) (x : EuclideanSpace ℝ ι) : reflect σ (reflect σ x) = x := by
  ext l
  rw [reflect_apply, reflect_apply]
  rcases Int.units_eq_one_or (σ l) with h | h <;> simp [h]

/-- Reflections are isometries. -/
theorem dist_reflect (σ : ι → ℤˣ) (x z : EuclideanSpace ℝ ι) :
    dist (reflect σ x) (reflect σ z) = dist x z := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [reflect_apply, reflect_apply, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_sign,
    one_mul]

/-- The reflection of a relatively separated family is relatively separated. -/
theorem isRelSep_reflect {J : Type*} {N : ℕ} {y : J → EuclideanSpace ℝ ι} (hy : IsRelSep N y)
    (σ : ι → ℤˣ) : IsRelSep N fun j ↦ reflect σ (y j) := by
  intro z
  have h : (fun j ↦ reflect σ (y j)) ⁻¹' ball z 1 = y ⁻¹' ball (reflect σ z) 1 := by
    ext j
    rw [mem_preimage, mem_preimage, mem_ball, mem_ball,
      ← dist_reflect σ (y j) (reflect σ z), reflect_reflect]
  rw [h]
  exact hy _

/-- Estimate (35): the functions of the partition are Lipschitz, uniformly with respect to the
reflections. -/
theorem abs_bump_sub_le {ε : ℝ} (hε : 0 ≤ ε) (k : ι → ℕ) (σ : ι → ℤˣ)
    (x z : EuclideanSpace ℝ ι) :
    |bump ε k x - bump ε k z| ≤ Fintype.card ι * ε * ‖x - reflect σ z‖ := by
  refine (abs_prod_sub_prod_le _ (fun _ ↦ ⟨tent_nonneg _, tent_le_one _⟩)
    fun _ ↦ ⟨tent_nonneg _, tent_le_one _⟩).trans ?_
  have h : ∀ l, |tent (ε * |x l| - k l) - tent (ε * |z l| - k l)| ≤ ε * ‖x - reflect σ z‖ := by
    intro l
    refine (abs_tent_sub_le _ _).trans ?_
    rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_nonneg hε]
    refine mul_le_mul_of_nonneg_left ?_ hε
    have e : |z l| = |reflect σ z l| := by rw [reflect_apply, abs_mul, abs_sign, one_mul]
    rw [e]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    exact PiLp.norm_apply_le (x - reflect σ z) l
  refine (Finset.sum_le_sum fun l _ ↦ h l).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-! ## Counting the points in the support -/

/-- A vector is bounded by the sum of the moduli of its coordinates. -/
theorem norm_le_sum_abs (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ l, |v l| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ abs_nonneg _

/-- The number of points of a relatively separated family in the support of `bump ε k` is bounded,
uniformly in `k`. -/
theorem exists_encard_support_le (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ {J : Type} {y : J → EuclideanSpace ℝ ι}, IsRelSep N y → ∀ k : ι → ℕ,
      {j | bump ε k (y j) ≠ 0}.encard ≤ M := by
  classical
  obtain ⟨N', hN'⟩ := IsRelSep.exists_encard_le (E := EuclideanSpace ℝ ι) N
    ((Fintype.card ι + 1) / ε)
  refine ⟨Fintype.card (ι → ℤˣ) * N', fun {J y} hy k ↦ ?_⟩
  set z : (ι → ℤˣ) → EuclideanSpace ℝ ι := fun τ ↦
    reflect τ (WithLp.toLp 2 fun l ↦ (k l : ℝ) / ε) with hz
  have hsub : {j | bump ε k (y j) ≠ 0} ⊆
      ⋃ τ ∈ (Finset.univ : Finset (ι → ℤˣ)), y ⁻¹' ball (z τ) ((Fintype.card ι + 1) / ε) := by
    intro j hj
    let τ : ι → ℤˣ := fun l ↦ if 0 ≤ y j l then 1 else -1
    refine mem_iUnion₂.2 ⟨τ, Finset.mem_univ _, ?_⟩
    have hτ : ∀ l, y j l = ((τ l : ℤ) : ℝ) * |y j l| := by
      intro l
      by_cases h : 0 ≤ y j l
      · simp [τ, h, abs_of_nonneg h]
      · simp [τ, h, abs_of_neg (not_le.1 h)]
    have hcoord : ∀ l, |(y j - z τ) l| ≤ 1 / ε := by
      intro l
      have e : (y j - z τ) l = ((τ l : ℤ) : ℝ) * ((ε * |y j l| - k l) / ε) := by
        rw [PiLp.sub_apply, hz, reflect_apply]
        conv_lhs => rw [hτ l]
        field_simp
      rw [e, abs_mul, abs_sign, one_mul, abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right (abs_lt_one_of_bump_ne_zero hj l).le hε.le
    rw [mem_preimage, mem_ball, dist_eq_norm]
    refine (norm_le_sum_abs _).trans_lt ?_
    refine (Finset.sum_le_sum fun l _ ↦ hcoord l).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
    exact div_lt_div_of_pos_right (lt_add_one _) hε
  have hunion : ∀ s : Finset (ι → ℤˣ),
      (⋃ τ ∈ s, y ⁻¹' ball (z τ) ((Fintype.card ι + 1) / ε)).encard ≤ (s.card * N' : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert τ s hτ ih =>
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hτ, add_one_mul,
        add_comm (s.card * N'), Nat.cast_add]
      exact (encard_union_le _ _).trans (add_le_add (hN' hy _) ih)
  exact (encard_le_encard hsub).trans (hunion _)

/-! ## The `ℓ^p` norms -/

variable {J K : Type*}

/-- A constant factor goes out of the `ℓ^p` norm. -/
theorem lpE_const_mul_le {p : ℝ≥0∞} (hp : 1 ≤ p) (a : ℝ≥0∞) (g : J → ℝ≥0∞) :
    lpE p (fun j ↦ a * g j) ≤ a * lpE p g := by
  by_cases h : p = ∞
  · simp only [lpE, ite_eq_left h, ENNReal.mul_iSup, le_refl]
  have hr : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' h
  simp only [lpE, ite_eq_right h, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- For sequences with a bounded number of nonzero terms all the `ℓ^p` norms are equivalent. -/
theorem lpE_le_card_mul {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) {M : ℕ} {s : Set J}
    (hs : s.encard ≤ M) {g : J → ℝ≥0∞} (hg : ∀ j ∉ s, g j = 0) :
    lpE p g ≤ M * lpE q g := by
  have hfin : s.Finite := finite_of_encard_le_coe hs
  refine (lpE_le_tsum hp g).trans ?_
  rw [tsum_eq_sum (s := hfin.toFinset) fun j hj ↦ hg j (by simpa using hj)]
  refine (Finset.sum_le_card_nsmul _ _ (lpE q g) fun j _ ↦ le_lpE hq g j).trans ?_
  rw [nsmul_eq_mul]
  gcongr
  rw [hfin.encard_eq_coe_toFinset_card] at hs
  exact_mod_cast hs

/-- The `ℓ^q` norm of the norms of the localized parts is at most the `ℓ^q` norm. -/
theorem lpE_parts_le {q : ℝ≥0∞} (hq : 1 ≤ q) {P : K → J → ℝ≥0∞} (hP : ∀ j, ∑' k, P k j ≤ 1)
    (g : J → ℝ≥0∞) : lpE q (fun k ↦ lpE q fun j ↦ P k j * g j) ≤ lpE q g := by
  have h1 : ∀ k j, P k j ≤ 1 := fun k j ↦ (le_tsum (fun k ↦ P k j) k).trans (hP j)
  by_cases h : q = ∞
  · simp only [lpE, ite_eq_left h]
    exact iSup_le fun k ↦ iSup_mono fun j ↦ mul_le_of_le_one_left' (h1 k j)
  have hr : 1 ≤ q.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono h hq
  have hr0 : 0 < q.toReal := zero_lt_one.trans_le hr
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / q.toReal)) ^ q.toReal = a := fun a ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  simp only [lpE, ite_eq_right h, e]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [tsum_comm]
  refine tsum_le_tsum fun j ↦ ?_
  simp only [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.tsum_mul_right]
  refine mul_le_of_le_one_left' (le_trans (tsum_le_tsum fun k ↦ ?_) (hP j))
  exact (ENNReal.rpow_le_rpow_of_exponent_ge (h1 k j) hr).trans_eq (ENNReal.rpow_one _)

/-- The `ℓ^q` norm is bounded by the `ℓ^q` norm of the norms of the localized parts. -/
theorem lpE_le_parts {q : ℝ≥0∞} (hq : 1 ≤ q) {P : K → J → ℝ≥0∞} {M : ℝ≥0∞}
    (hP : ∀ j, ∃ k, 1 ≤ M * P k j) (g : J → ℝ≥0∞) :
    lpE q g ≤ M * lpE q (fun k ↦ lpE q fun j ↦ P k j * g j) := by
  have hg : ∀ j, ∃ k, g j ≤ M * (P k j * g j) := fun j ↦ by
    obtain ⟨k, hk⟩ := hP j
    exact ⟨k, by rw [← mul_assoc]; exact le_mul_of_one_le_left' hk⟩
  by_cases h : q = ∞
  · simp only [lpE, ite_eq_left h, ENNReal.mul_iSup]
    refine iSup_le fun j ↦ ?_
    obtain ⟨k, hk⟩ := hg j
    exact le_iSup_of_le k (le_iSup_of_le j hk)
  have hr0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' h
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / q.toReal)) ^ q.toReal = a := fun a ↦ by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
  have e' : ∀ a : ℝ≥0∞, (a ^ q.toReal) ^ (1 / q.toReal) = a := fun a ↦ by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hr0.ne', ENNReal.rpow_one]
  simp only [lpE, ite_eq_right h, e]
  conv_rhs => rw [← e' M]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  obtain ⟨k, hk⟩ := hg j
  refine (ENNReal.rpow_le_rpow hk hr0.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
  exact mul_le_mul_right (le_tsum (fun k ↦ (P k j * g j) ^ q.toReal) k) _

end GaborDeformation.Sjostrand
