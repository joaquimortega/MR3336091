/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Series
import GaborDeformation.Sjostrand.Commutator

/-!
# A variation of Sjöstrand's Wiener-type lemma (Appendix A.1)

Proposition A.1 with the uniformity of Remark A.2: the constant depends only on the envelope, on the
lower bound for the given value of `p`, and on a bound of the relative separation of the index sets.

The proof is in steps 1–8. The partition of unity and the `ℓ^p` tools are in `Sjostrand.Partition`
(steps 1 and 7), the bound of the commutators in `Sjostrand.Commutator` (steps 2–5), and the
absorption (steps 6 and 8) is here.

## Implementation notes

* The partition of unity uses the tent function, so the functions `φ_k` are only Lipschitz. This is
  enough for estimate (35).
* The sums `ε(s)` of the paper are replaced by integrals of `sup₁ Θ` far from the origin.
* In step 2 the bound `1 ≤ 4 ^ n ∑_m φ_m²` is used, which follows from `max_m φ_m ≥ 2 ^ (-n)`.
  The paper and the blueprint have the sharper constant `2 ^ n`; only the final constant changes.
* NOTEBOOK: the norm of the envelope needs suprema (with essential suprema the proposition is
  false), and the inverse of a reflection `σ` is `σ`, not `-σ`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Sjostrand

open GaborDeformation.Loc

/-- Minkowski's inequality for series in `ℓ^p`. -/
private theorem lpE_tsum_le {I K : Type*} [Countable I] [Countable K] {p : ℝ≥0∞} (hp : 1 ≤ p)
    (F : K → I → ℝ≥0∞) : lpE p (fun i ↦ ∑' k, F k i) ≤ ∑' k, lpE p (F k) := by
  let : MeasurableSpace K := ⊤
  have h := lpE_lintegral_le (Measure.count : Measure K) hp (F := F)
    fun _ ↦ measurable_of_countable _
  simpa only [lintegral_count] using h

/-- A nonzero finite constant goes out of the `ℓ^p` norm. -/
private theorem mul_lpE_le {J : Type*} {p a : ℝ≥0∞} (hp : 1 ≤ p) (ha : a ≠ 0) (ha' : a ≠ ∞)
    (g : J → ℝ≥0∞) : a * lpE p g ≤ lpE p fun j ↦ a * g j := by
  have h := lpE_const_mul_le hp a⁻¹ fun j ↦ a * g j
  simp only [← mul_assoc, ENNReal.inv_mul_cancel ha ha', one_mul] at h
  refine (mul_le_mul_right h a).trans_eq ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel ha ha', one_mul]

/-- The rows of a matrix with an envelope are summable. -/
private theorem tsum_row_ne_top {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} (hΘ : amalgamNorm Θ < ∞) {N : ℕ}
    {J : Type} {y : J → EuclideanSpace ℝ ι} (hy : IsRelSep N y) (z : EuclideanSpace ℝ ι)
    {a : J → ℝ≥0∞} (ha : ∀ j, a j ≤ ∑ σ : ι → ℤˣ, Θ (z - reflect σ (y j))) :
    ∑' j, a j ≠ ∞ := by
  obtain ⟨C, hC⟩ := exists_tsum_le (EuclideanSpace ℝ ι)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum ha)
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine ENNReal.sum_ne_top.2 fun σ _ ↦ ?_
  have h := hC (fun u ↦ Θ (-u)) N _ (isRelSep_reflect hy σ) z
  simp only [neg_sub, amalgamNorm_comp_neg] at h
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.natCast_ne_top _)) hΘ.ne) h

omit [DecidableEq ι] in
/-- The pointwise commutator identity of step 2. -/
private theorem enorm_tsum_bump_le {J : Type*} {ε : ℝ} (hε : 0 ≤ ε) (k : ι → ℕ)
    (z : EuclideanSpace ℝ ι) (y : J → EuclideanSpace ℝ ι) (A c : J → ℂ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hc : ∀ j, ‖c j‖ₑ ≤ M) (hA : ∑' j, ‖A j‖ₑ ≠ ∞) :
    ‖∑' j, A j * ((bump ε k (y j) : ℂ) * c j)‖ₑ ≤
      ENNReal.ofReal (bump ε k z) * ‖∑' j, A j * c j‖ₑ +
        4 ^ Fintype.card ι * ∑' m : ι → ℕ, ∑' j,
          ‖A j‖ₑ * ENNReal.ofReal |bump ε k z - bump ε k (y j)| *
            ENNReal.ofReal (bump ε m (y j)) *
            (ENNReal.ofReal (bump ε m (y j)) * ‖c j‖ₑ) := by
  classical
  have he : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := fun r hr ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]
  have hs : ∀ d : J → ℂ, (∀ j, ‖d j‖ₑ ≤ M) → Summable fun j ↦ A j * d j := by
    intro d hd
    refine Summable.of_nnNorm (ENNReal.tsum_coe_ne_top_iff_summable.1 ?_)
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hA hM) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun j ↦ ?_
    rw [← eNorm_eq_nnNorm, eNorm_mul]
    exact mul_le_mul_right (hd j) _
  have h1 : Summable fun j ↦ A j * ((bump ε k (y j) : ℂ) * c j) := by
    refine hs _ fun j ↦ ?_
    rw [eNorm_mul, he _ (bump_nonneg _ _ _)]
    exact (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (bump_le_one _ _ _))).trans (hc j)
  have h2 : Summable fun j ↦ (bump ε k z : ℂ) * (A j * c j) := (hs c hc).mul_left _
  have e : ∑' j, A j * ((bump ε k (y j) : ℂ) * c j)
      = (bump ε k z : ℂ) * ∑' j, A j * c j
        + ∑' j, (A j * ((bump ε k (y j) : ℂ) * c j) - (bump ε k z : ℂ) * (A j * c j)) := by
    rw [h1.tsum_sub h2, tsum_mul_left]
    ring
  rw [e]
  refine (eNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [eNorm_mul, he _ (bump_nonneg _ _ _)]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  rw [tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  have e' : A j * ((bump ε k (y j) : ℂ) * c j) - (bump ε k z : ℂ) * (A j * c j)
      = A j * ((bump ε k (y j) - bump ε k z : ℝ) : ℂ) * c j := by
    push_cast
    ring
  have hn : ‖((bump ε k (y j) - bump ε k z : ℝ) : ℂ)‖ₑ
      = ENNReal.ofReal |bump ε k z - bump ε k (y j)| := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [e', eNorm_mul, eNorm_mul, hn]
  set t := ‖A j‖ₑ * ENNReal.ofReal |bump ε k z - bump ε k (y j)|
  have hsq := one_le_mul_tsum_sq hε (y j)
  refine (mul_le_mul_right (le_mul_of_one_le_left' hsq) t).trans_eq ?_
  rw [mul_assoc (4 ^ Fintype.card ι), mul_left_comm t, ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left (a := t)]
  congr 1
  exact tsum_congr fun m ↦ by ring

/-- Step 6: the absorption of the commutators. -/
private theorem absorb {C₀ δ κ Y Z : ℝ≥0∞} (hC₀ : C₀ ≠ ∞) (hZ : Z ≠ ∞) (hκ : κ * δ ≤ C₀ / 2)
    (h : C₀ * Z ≤ Y + κ * (δ * Z)) : C₀ / 2 * Z ≤ Y := by
  have h2 : C₀ / 2 * Z ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top hC₀ two_ne_zero) hZ
  refine (ENNReal.add_le_add_iff_right h2).1 ?_
  rw [← add_mul, ENNReal.add_halves]
  refine h.trans (add_le_add le_rfl ?_)
  rw [← mul_assoc]
  exact mul_le_mul_left hκ _

omit [DecidableEq ι] in
/-- Steps 2 and 6–8 for a fixed scale `ε`, given the bound `V` of the commutators. -/
private theorem lower_bound_of_commutator {I J : Type} [Countable I] [Countable J]
    {x : I → EuclideanSpace ℝ ι} {y : J → EuclideanSpace ℝ ι} {A : I → J → ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hrowA : ∀ i, ∑' j, ‖A i j‖ₑ ≠ ∞) {M : ℕ}
    (hMx : ∀ k : ι → ℕ, {i | bump ε k (x i) ≠ 0}.encard ≤ M)
    (hMy : ∀ k : ι → ℕ, {j | bump ε k (y j) ≠ 0}.encard ≤ M)
    {δ C₀ : ℝ≥0∞} (hC₀ : C₀ ≠ 0) (hC₀' : C₀ ≠ ∞) (hδ : 4 ^ Fintype.card ι * δ ≤ C₀ / 2)
    {V : (ι → ℕ) → (ι → ℕ) → ℝ≥0∞} (hV1 : ∀ k, ∑' m, V m k ≤ δ) (hV2 : ∀ m, ∑' k, V m k ≤ δ)
    (hrow : ∀ k m i, ∑' j, entry ε (fun i j ↦ ‖A i j‖ₑ) x y k m i j ≤ V m k)
    (hcol : ∀ k m j, ∑' i, entry ε (fun i j ↦ ‖A i j‖ₑ) x y k m i j ≤ V m k)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ c : J → ℂ, lpNorm p c < ∞ → C₀ * lpNorm p c ≤ lpNorm p fun i ↦ ∑' j, A i j * c j)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {c : J → ℂ} (hc : lpNorm q c < ∞) :
    C₀ / 2 * lpNorm q c ≤
      2 ^ Fintype.card ι * M * M * lpNorm q fun i ↦ ∑' j, A i j * c j := by
  classical
  simp only [lpNorm_eq_lpE] at hc ⊢
  set g : J → ℝ≥0∞ := fun j ↦ ‖c j‖ₑ
  set b : I → ℝ≥0∞ := fun i ↦ ‖∑' j, A i j * c j‖ₑ
  set P : (ι → ℕ) → J → ℝ≥0∞ := fun k j ↦ ENNReal.ofReal (bump ε k (y j)) with hP
  set Q : (ι → ℕ) → I → ℝ≥0∞ := fun k i ↦ ENNReal.ofReal (bump ε k (x i)) with hQ
  set X : (ι → ℕ) → ℝ≥0∞ := fun k ↦ lpE p fun j ↦ P k j * g j
  set Y : (ι → ℕ) → ℝ≥0∞ := fun k ↦ lpE p fun i ↦ Q k i * b i
  have hsuppP : ∀ k, ∀ j ∉ {j | bump ε k (y j) ≠ 0}, P k j * g j = 0 := fun k j hj ↦ by
    have h0 : bump ε k (y j) = 0 := not_not.1 hj
    simp [hP, h0]
  have hsuppQ : ∀ k, ∀ i ∉ {i | bump ε k (x i) ≠ 0}, Q k i * b i = 0 := fun k i hi ↦ by
    have h0 : bump ε k (x i) = 0 := not_not.1 hi
    simp [hQ, h0]
  -- step 2
  have hstep : ∀ k, C₀ * X k ≤ Y k + 4 ^ Fintype.card ι * ∑' m, V m k * X m := by
    intro k
    have he : (fun j ↦ ‖(bump ε k (y j) : ℂ) * c j‖ₑ) = fun j ↦ P k j * g j := by
      funext j
      rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (bump_nonneg _ _ _)]
    have hfin : lpE p (fun j ↦ P k j * g j) < ∞ := by
      refine lpE_lt_top_of_finite_support hp ((finite_of_encard_le_coe (hMy k)).subset
        fun j hj ↦ ?_) fun j ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top eNorm_ne_top
      by_contra h0
      exact hj (hsuppP k j h0)
    have h1 := h (fun j ↦ (bump ε k (y j) : ℂ) * c j) (by rwa [lpNorm_eq_lpE, he])
    rw [lpNorm_eq_lpE, lpNorm_eq_lpE, he] at h1
    refine h1.trans ((lpE_mono fun i ↦ enorm_tsum_bump_le hε k (x i) y (A i) c hc.ne
      (le_lpE hq g) (hrowA i)).trans ?_)
    refine (lpE_add_le hp _ _).trans (add_le_add le_rfl ?_)
    refine (lpE_const_mul_le hp _ _).trans (mul_le_mul_right ?_ _)
    refine (lpE_tsum_le hp _).trans (tsum_le_tsum fun m ↦ ?_)
    exact lpE_tsum_mul_le (hrow k m) (hcol k m) hp _
  -- step 7
  have hPsum : ∀ j, ∑' k, P k j ≤ 1 := fun j ↦ (tsum_ofReal_bump hε (y j)).le
  have hQsum : ∀ i, ∑' k, Q k i ≤ 1 := fun i ↦ (tsum_ofReal_bump hε (x i)).le
  have hXq : lpE q X ≤ M * lpE q g := by
    refine (lpE_mono fun k ↦ lpE_le_card_mul hp hq (hMy k) (hsuppP k)).trans ?_
    exact (lpE_const_mul_le hq _ _).trans (mul_le_mul_right (lpE_parts_le hq hPsum g) _)
  have hYq : lpE q Y ≤ M * lpE q b := by
    refine (lpE_mono fun k ↦ lpE_le_card_mul hp hq (hMx k) (hsuppQ k)).trans ?_
    exact (lpE_const_mul_le hq _ _).trans (mul_le_mul_right (lpE_parts_le hq hQsum b) _)
  have hgX : lpE q g ≤ 2 ^ Fintype.card ι * (M * lpE q X) := by
    refine (lpE_le_parts hq (fun j ↦ exists_one_le_mul_bump hε (y j)) g).trans
      (mul_le_mul_right ?_ _)
    refine (lpE_mono fun k ↦ ?_).trans (lpE_const_mul_le hq _ _)
    exact lpE_le_card_mul hq hp (hMy k) (hsuppP k)
  -- step 6
  have hZ : lpE q X ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc.ne) hXq
  have h6 : C₀ * lpE q X ≤ lpE q Y + 4 ^ Fintype.card ι * (δ * lpE q X) := by
    refine (mul_lpE_le hq hC₀ hC₀' _).trans ((lpE_mono hstep).trans ?_)
    refine (lpE_add_le hq _ _).trans (add_le_add le_rfl ?_)
    refine (lpE_const_mul_le hq _ _).trans (mul_le_mul_right ?_ _)
    exact lpE_tsum_mul_le (k := fun k m ↦ V m k) hV1 hV2 hq X
  -- step 8
  calc C₀ / 2 * lpE q g ≤ C₀ / 2 * (2 ^ Fintype.card ι * (M * lpE q X)) :=
        mul_le_mul_right hgX _
    _ = 2 ^ Fintype.card ι * M * (C₀ / 2 * lpE q X) := by ring
    _ ≤ 2 ^ Fintype.card ι * M * (M * lpE q b) :=
        mul_le_mul_right ((absorb hC₀' hZ hδ h6).trans hYq) _
    _ = _ := by ring

end Sjostrand

/-- **Proposition A.1** with Remark A.2. The index sets are given by relatively separated families
of points `x` and `y`. -/
theorem propositionA_1_uniform {Θ : EuclideanSpace ℝ ι → ℝ≥0∞} (hΘ : Loc.amalgamNorm Θ < ∞) (N : ℕ)
    {C₀ : ℝ≥0} (hC₀ : 0 < C₀) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {I J : Type} {x : I → EuclideanSpace ℝ ι} {y : J → EuclideanSpace ℝ ι},
      Loc.IsRelSep N x → Loc.IsRelSep N y → ∀ A : I → J → ℂ,
        (∀ i j, ‖A i j‖ₑ ≤ ∑ σ : ι → ℤˣ, Θ (x i - reflect σ (y j))) →
        ∀ p : ℝ≥0∞, 1 ≤ p →
          (∀ c : J → ℂ, lpNorm p c < ∞ → C₀ * lpNorm p c ≤ lpNorm p fun i ↦ ∑' j, A i j * c j) →
          ∀ q : ℝ≥0∞, 1 ≤ q → ∀ c : J → ℂ, lpNorm q c < ∞ →
            C * lpNorm q c ≤ lpNorm q fun i ↦ ∑' j, A i j * c j := by
  obtain ⟨δ, hδ, hcomm⟩ := Sjostrand.exists_commutator_bound hΘ N
  have h4 : (4 : ℝ≥0∞) ^ Fintype.card ι ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  have hpos : 0 < (C₀ : ℝ≥0∞) / 2 / 4 ^ Fintype.card ι :=
    ENNReal.div_pos (ENNReal.div_pos (by exact_mod_cast hC₀.ne') ENNReal.ofNat_ne_top).ne' h4
  obtain ⟨ε, hδε, hε⟩ := ((hδ.eventually (Iic_mem_nhds hpos)).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  obtain ⟨M₀, hM₀⟩ := Sjostrand.exists_encard_support_le (ι := ι) N hε.1
  set D : ℝ≥0 := 2 * 2 ^ Fintype.card ι * (M₀ + 1 : ℕ) * (M₀ + 1 : ℕ) with hD
  have hD0 : D ≠ 0 := by positivity
  refine ⟨C₀ / D, div_pos hC₀ (pos_iff_ne_zero.2 hD0), fun {I J x y} hx hy A hA p hp h q hq c hc ↦
    ?_⟩
  have := hx.countable
  have := hy.countable
  obtain ⟨V, hV1, hV2, hrow, hcol⟩ := hcomm hx hy (fun i j ↦ ‖A i j‖ₑ) hA ε hε.1 hε.2
  have hM : ∀ {K : Type} {z : K → EuclideanSpace ℝ ι}, Loc.IsRelSep N z → ∀ k : ι → ℕ,
      {j | Sjostrand.bump ε k (z j) ≠ 0}.encard ≤ (M₀ + 1 : ℕ) := fun hz k ↦
    (hM₀ hz k).trans (Nat.cast_le.2 (Nat.le_succ _))
  have key := Sjostrand.lower_bound_of_commutator hε.1.le
    (fun i ↦ Sjostrand.tsum_row_ne_top hΘ hy (x i) (hA i)) (hM hx) (hM hy)
    (C₀ := C₀) (by exact_mod_cast hC₀.ne') ENNReal.coe_ne_top
    (ENNReal.mul_le_of_le_div' hδε) hV1 hV2 hrow hcol hp h hq hc
  have hD' : (D : ℝ≥0∞) ≠ 0 := by exact_mod_cast hD0
  have e : ((C₀ / D : ℝ≥0) : ℝ≥0∞) * lpNorm q c
      = (D : ℝ≥0∞)⁻¹ * (2 * ((C₀ : ℝ≥0∞) / 2 * lpNorm q c)) := by
    rw [ENNReal.coe_div hD0, ← mul_assoc 2, ENNReal.mul_div_cancel two_ne_zero
      ENNReal.ofNat_ne_top, ENNReal.div_eq_inv_mul, mul_assoc]
  rw [e, ENNReal.inv_mul_le_iff hD' ENNReal.coe_ne_top]
  refine (mul_le_mul_right key 2).trans_eq ?_
  rw [hD]
  push_cast
  ring

/-- **Proposition A.1** as in the paper, for subsets of `ℝ^d` and a real envelope. The norm of the
envelope has suprema and not essential suprema. -/
theorem propositionA_1 {Λ Γ : Set (EuclideanSpace ℝ ι)} (hΛ : IsRelativelySeparated Λ)
    (hΓ : IsRelativelySeparated Γ) {Θ : EuclideanSpace ℝ ι → ℝ} (hΘ : amalgamSupNorm Θ < ∞)
    {A : Λ → Γ → ℂ} (hA : ∀ a b, ‖A a b‖ ≤ ∑ σ : ι → ℤˣ, Θ (a - reflect σ (b : EuclideanSpace ℝ ι)))
    {p : ℝ≥0∞} (hp : 1 ≤ p) {C₀ : ℝ≥0} (hC₀ : 0 < C₀)
    (h : ∀ c : Γ → ℂ, lpNorm p c < ∞ → C₀ * lpNorm p c ≤ lpNorm p fun a ↦ ∑' b, A a b * c b) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ q : ℝ≥0∞, 1 ≤ q → ∀ c : Γ → ℂ, lpNorm q c < ∞ →
      C * lpNorm q c ≤ lpNorm q fun a ↦ ∑' b, A a b * c b := by
  have hrel : ∀ S : Set (EuclideanSpace ℝ ι), IsRelativelySeparated S →
      ∀ N : ℕ, (rel S).toNat ≤ N → Loc.IsRelSep N ((↑) : S → EuclideanSpace ℝ ι) := by
    intro S hS N hN
    refine Loc.isRelSep_coe fun z ↦ ?_
    refine (le_iSup (fun z ↦ (S ∩ ball z 1).encard) z).trans ?_
    change rel S ≤ N
    rw [← ENat.natCast_toNat hS.ne]
    exact_mod_cast hN
  have hΘ' : Loc.amalgamNorm (fun u ↦ ‖Θ u‖ₑ) < ∞ := hΘ
  obtain ⟨C, hC, H⟩ := propositionA_1_uniform hΘ' (max (rel Λ).toNat (rel Γ).toNat) hC₀
  refine ⟨C, hC, H (hrel Λ hΛ _ (le_max_left _ _)) (hrel Γ hΓ _ (le_max_right _ _)) A
    (fun a b ↦ ?_) p hp h⟩
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal ((hA a b).trans (Finset.sum_le_sum fun σ _ ↦
    Real.le_norm_self _))).trans_eq ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  exact Finset.sum_congr rfl fun σ _ ↦ ofReal_norm _

end GaborDeformation
