/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.WeakSets
public import GaborDeformation.Localization.Amalgam

/-!
# Sets of points and weak convergence (Sections 2.2 and 4.1)

Lemmas 4.1 and 4.2, the elementary facts of Section 2.2, and the properties of the weak limits of
translates that are used in Section 5. Also the formulas for the norms of `ℓ^∞` and `ℓ^1`.

## Implementation notes

* `exists_rel_le_sep` has the constant `3 ^ n` and `max 1 (sep Λ)⁻¹` in place of the
  `sep(Λ)^{-n}` of formula (4).
  NOTEBOOK: formula (4) is false as printed for large `sep(Λ)` (`Λ = {0, R e₁}` has `rel Λ = 1`
  and `sep(Λ)^{-n} → 0`).
* The separated subsets used in `IsRelativelySeparated.exists_finite_union` are the maximal ones
  given by `Loc.exists_separated_net`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The norms of `ℓ^∞` and `ℓ^1` -/

/-- The norm of `ℓ^∞` is the supremum of the moduli. -/
theorem lpNorm_top_eq_iSup {ι : Type*} (c : ι → ℂ) : lpNorm ∞ c = ⨆ i, ‖c i‖ₑ := ite_eq_left rfl

/-- The norm of `ℓ^1` is the sum of the moduli. -/
theorem lpNorm_one_eq_tsum {ι : Type*} (c : ι → ℂ) : lpNorm 1 c = ∑' i, ‖c i‖ₑ := by
  simp [lpNorm]

/-! ## Quantified forms of the definitions -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Relative separation as a uniform bound for the number of points in the unit balls. -/
theorem isRelativelySeparated_iff {Λ : Set E} :
    IsRelativelySeparated Λ ↔ Loc.IsRelativelySeparated Λ := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 h.ne
    exact ⟨N, fun x ↦ (le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) x).trans_eq hN.symm⟩
  · rintro ⟨N, hN⟩
    exact (iSup_le hN).trans_lt (ENat.natCast_lt_top N)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Separation as a positive lower bound for the distances between different points. -/
theorem isSeparated_iff {Λ : Set E} : IsSeparated Λ ↔ Loc.IsSeparated Λ := by
  constructor
  · intro h
    set c := min (sep Λ) 1
    have hctop : c ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    refine ⟨c.toReal, ENNReal.toReal_pos (lt_min h one_pos).ne' hctop, fun a ha b hb hab ↦ ?_⟩
    have h1 : c ≤ edist a b := (min_le_left _ _).trans
      (iInf₂_le_of_le a ha (iInf₂_le_of_le b hb (iInf_le _ hab)))
    rw [dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top a b) h1
  · rintro ⟨δ, hδ, h⟩
    refine (ENNReal.ofReal_pos.2 hδ).trans_le
      (le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ le_iInf fun hab ↦ ?_)
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (h a ha b hb hab)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Relative density: the balls of some radius centred at `Λ` cover the space. -/
theorem isRelativelyDense_iff {Λ : Set E} : IsRelativelyDense Λ ↔ Loc.IsRelativelyDense Λ := by
  constructor
  · intro h
    refine ⟨(hole Λ).toReal + 1, by positivity, fun x ↦ ?_⟩
    have h1 : ⨅ a ∈ Λ, edist x a < ENNReal.ofReal ((hole Λ).toReal + 1) := by
      refine (le_iSup (fun x ↦ ⨅ a ∈ Λ, edist x a) x).trans_lt ?_
      refine (ENNReal.lt_ofReal_iff_toReal_lt h.ne).2 ?_
      exact lt_add_one _
    obtain ⟨a, ha⟩ := iInf_lt_iff.1 h1
    obtain ⟨haΛ, ha⟩ := iInf_lt_iff.1 ha
    rw [edist_dist] at ha
    exact ⟨a, haΛ, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 ha⟩
  · rintro ⟨R, -, h⟩
    refine lt_of_le_of_lt (iSup_le fun x ↦ ?_) (ENNReal.ofReal_lt_top (r := R))
    obtain ⟨a, ha, hax⟩ := h x
    refine iInf₂_le_of_le a ha ?_
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal hax.le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The two forms of the definition of a Lipschitz deformation agree. -/
theorem isLipschitzDeformation_iff {τ : ℕ → E → E} {Λ : Set E} :
    IsLipschitzDeformation τ Λ ↔ Loc.IsLipschitzDeformation τ Λ := by
  have key : ∀ R : ℝ, Tendsto (fun n ↦
      ⨆ (a ∈ Λ) (b ∈ Λ) (_ : ‖a - b‖ ≤ R), ‖(τ n a - τ n b) - (a - b)‖ₑ) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ,
        ‖a - b‖ ≤ R → ‖(τ n a - τ n b) - (a - b)‖ ≤ ε := by
    intro R
    rw [ENNReal.tendsto_nhds_zero]
    constructor
    · intro h ε hε
      filter_upwards [h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)] with n hn a ha b hb hab
      simp only [iSup_le_iff] at hn
      have := hn a ha b hb hab
      rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff hε.le] at this
    · intro h ε hε
      have hm : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
      filter_upwards [h _ (ENNReal.toReal_pos (lt_min hε one_pos).ne' hm)] with n hn
      refine iSup₂_le fun a ha ↦ iSup₂_le fun b hb ↦ iSup_le fun hab ↦ ?_
      refine le_trans ?_ (min_le_left ε 1)
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal hm]
      exact ENNReal.ofReal_le_ofReal (hn a ha b hb hab)
  constructor
  · intro h
    refine ⟨h.tendsto, fun R ε hR hε ↦ (key R).1 (h.locally_isometric R hR) ε hε, fun R hR ↦ ?_⟩
    obtain ⟨R', hR', n₀, hn⟩ := h.uniformly_proper R hR
    exact ⟨R', hR', eventually_atTop.2 ⟨n₀, hn⟩⟩
  · intro h
    refine ⟨h.tendsto, fun R hR ↦ (key R).2 fun ε hε ↦ h.local_isometry R ε hR hε,
      fun R hR ↦ ?_⟩
    obtain ⟨R', hR', hp⟩ := h.proper R hR
    exact ⟨R', hR', eventually_atTop.1 hp⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `rel` is invariant under translations. -/
theorem rel_image_add_right (Λ : Set E) (z : E) : rel ((fun a ↦ a + z) '' Λ) = rel Λ := by
  have h : ∀ x, ((fun a ↦ a + z) '' Λ ∩ ball x 1).encard = (Λ ∩ ball (x - z) 1).encard := by
    intro x
    have : (fun a ↦ a + z) '' Λ ∩ ball x 1 = (fun a ↦ a + z) '' (Λ ∩ ball (x - z) 1) := by
      rw [← image_inter_preimage, preimage_add_right_ball]
    rw [this, (add_left_injective z).encard_image]
  simp only [rel, h]
  exact (Equiv.subRight z).iSup_comp (g := fun x ↦ (Λ ∩ ball x 1).encard)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `sep` is invariant under translations. -/
theorem sep_image_add_right (Λ : Set E) (z : E) : sep ((fun a ↦ a + z) '' Λ) = sep Λ := by
  simp only [sep, iInf_image, edist_add_right, ne_eq, add_left_inj]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A relatively separated set is closed. -/
theorem IsRelativelySeparated.isClosed {Λ : Set E} (h : IsRelativelySeparated Λ) :
    IsClosed Λ := by
  exact (isRelativelySeparated_iff.1 h).isClosed

/-! ## Section 2.2 -/

/-- A set whose finite subsets have at most `K` elements has at most `K` elements. -/
private lemma encard_le_of_forall_finset {α : Type*} {s : Set α} {K : ℕ}
    (h : ∀ t : Finset α, ↑t ⊆ s → t.card ≤ K) : s.encard ≤ K := by
  rcases s.finite_or_infinite with hs | hs
  · rw [hs.encard_eq_coe_toFinset_card]
    exact_mod_cast h _ (by simp)
  · obtain ⟨t, ht, htc⟩ := hs.exists_subset_card_eq (K + 1)
    have := h t ht
    omega

/-- The volume estimate behind formula (4): a `δ`-separated set has at most `(3 max 1 δ⁻¹)ⁿ`
points in a unit ball. -/
private lemma card_le_of_le_dist {δ : ℝ} (hδ : 0 < δ) {x : E} {F : Finset E}
    (hF : ∀ a ∈ F, a ∈ ball x 1) (hsep : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → δ ≤ dist a b) :
    (F.card : ℝ) ≤ (3 * max 1 δ⁻¹) ^ Module.finrank ℝ E := by
  borelize E
  set n := Module.finrank ℝ E with hn
  set μ : Measure E := Measure.addHaar
  set V := μ (ball 0 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hdisj : (F : Set E).PairwiseDisjoint fun a ↦ ball a (δ / 2) := fun a ha b hb hab ↦
    ball_disjoint_ball (by linarith [hsep a ha b hb hab])
  have hsub : (⋃ a ∈ F, ball a (δ / 2)) ⊆ ball x (1 + δ / 2) :=
    iUnion₂_subset fun a ha ↦ ball_subset_ball' (by
      have := mem_ball.1 (hF a ha)
      linarith)
  have h1 := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball] at h1
  simp only [Measure.addHaar_ball_of_pos μ _ (half_pos hδ),
    Measure.addHaar_ball_of_pos μ x (show (0 : ℝ) < 1 + δ / 2 by positivity),
    Finset.sum_const, nsmul_eq_mul, ← hn, ← hV] at h1
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hV0 hVt, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have h2 : (F.card : ℝ) ≤ (1 + 2 * δ⁻¹) ^ n := by
    have he : 1 + δ / 2 = (1 + 2 * δ⁻¹) * (δ / 2) := by
      field_simp
      ring
    rw [he, mul_pow] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  refine h2.trans (pow_le_pow_left₀ (by positivity) ?_ _)
  linarith [le_max_left (1 : ℝ) δ⁻¹, le_max_right (1 : ℝ) δ⁻¹]

variable (E) in
/-- Formula (4), corrected: `rel(Λ) ≤ C max(1, sep(Λ)^{-n})`. -/
theorem exists_rel_le_sep : ∃ C : ℝ≥0, ∀ Λ : Set E,
    (rel Λ : ℝ≥0∞) ≤ C * max 1 (sep Λ)⁻¹ ^ Module.finrank ℝ E := by
  refine ⟨3 ^ Module.finrank ℝ E, fun Λ ↦ ?_⟩
  set n := Module.finrank ℝ E with hn
  have hC : ((3 ^ n : ℝ≥0) : ℝ≥0∞) = 3 ^ n := by simp
  rw [hC]
  have hsub : Λ.Subsingleton → (rel Λ : ℝ≥0∞) ≤ 3 ^ n * max 1 (sep Λ)⁻¹ ^ n := fun h ↦ by
    have h1 : rel Λ ≤ 1 := iSup_le fun x ↦
      encard_le_one_iff_subsingleton.2 (h.anti inter_subset_left)
    refine le_trans (b := 1) (by exact_mod_cast h1) (one_le_mul ?_ ?_)
    · exact one_le_pow₀ (by norm_num)
    · exact one_le_pow₀ (le_max_left _ _)
  by_cases h1 : sep Λ = ⊤
  · refine hsub fun a ha b hb ↦ by_contra fun hab ↦ ?_
    have h2 : sep Λ ≤ edist a b :=
      iInf₂_le_of_le a ha (iInf₂_le_of_le b hb (iInf_le _ hab))
    rw [h1, top_le_iff] at h2
    exact edist_ne_top a b h2
  by_cases h0 : sep Λ = 0
  · rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · have : Subsingleton E := Module.finrank_zero_iff.1 (hn ▸ hn0)
      exact hsub subsingleton_of_subsingleton
    · rw [h0, ENNReal.inv_zero, max_eq_right le_top, ENNReal.top_pow hnpos.ne',
        ENNReal.mul_top (pow_ne_zero _ (by norm_num))]
      exact le_top
  set δ := (sep Λ).toReal
  have hδ : 0 < δ := ENNReal.toReal_pos h0 h1
  have hsep : ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b := fun a ha b hb hab ↦ by
    rw [dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top a b)
      (iInf₂_le_of_le a ha (iInf₂_le_of_le b hb (iInf_le _ hab)))
  have hmax : max 1 (sep Λ)⁻¹ = ENNReal.ofReal (max 1 δ⁻¹) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hδ,
      ENNReal.ofReal_toReal h1]
  set B : ℝ := (3 * max 1 δ⁻¹) ^ n with hB
  have hB0 : 0 ≤ B := by positivity
  have hrel : rel Λ ≤ ⌊B⌋₊ := iSup_le fun x ↦ encard_le_of_forall_finset fun F hF ↦
    Nat.le_floor (card_le_of_le_dist hδ (fun a ha ↦ (hF ha).2)
      fun a ha b hb ↦ hsep a (hF ha).1 b (hF hb).1)
  calc (rel Λ : ℝ≥0∞) ≤ (⌊B⌋₊ : ℝ≥0∞) := by exact_mod_cast hrel
    _ ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le hB0)
    _ = 3 ^ n * max 1 (sep Λ)⁻¹ ^ n := by
      rw [hmax, hB, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul zero_le_three,
        mul_pow, ENNReal.ofReal_ofNat]

/-- A separated set is relatively separated. -/
theorem IsSeparated.isRelativelySeparated {Λ : Set E} (h : IsSeparated Λ) :
    IsRelativelySeparated Λ := by
  obtain ⟨C, hC⟩ := exists_rel_le_sep E
  have h1 : max 1 (sep Λ)⁻¹ < ∞ := max_lt ENNReal.one_lt_top (ENNReal.inv_lt_top.2 h)
  have h2 := (hC Λ).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.pow_lt_top h1))
  exact ENat.toENNReal_lt_top.1 h2

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A relatively separated set is a finite union of separated sets. -/
theorem IsRelativelySeparated.exists_finite_union {Λ : Set E} (h : IsRelativelySeparated Λ) :
    ∃ (n : ℕ) (Λ' : Fin n → Set E), (∀ i, IsSeparated (Λ' i)) ∧ Λ = ⋃ i, Λ' i := by
  obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 h
  choose M hsub hsep hnet using fun S : Set E ↦ Loc.exists_separated_net S one_pos
  let S : ℕ → Set E := fun i ↦ (fun T ↦ T \ M T)^[i] Λ
  have hS : ∀ i, S (i + 1) = S i \ M (S i) := fun i ↦
    Function.iterate_succ_apply' (fun T ↦ T \ M T) i Λ
  have hanti : Antitone S := antitone_nat_of_succ_le fun i ↦ hS i ▸ sdiff_subset
  have hSΛ : ∀ i, S i ⊆ Λ := fun i ↦ hanti (Nat.zero_le i)
  refine ⟨N, fun i ↦ M (S i), fun i ↦ isSeparated_iff.2 ⟨1, one_pos, hsep _⟩,
    Subset.antisymm (fun x hx ↦ ?_) (iUnion_subset fun i ↦ (hsub _).trans (hSΛ _))⟩
  by_contra hcon
  rw [mem_iUnion, not_exists] at hcon
  have hmem : ∀ i ≤ N, x ∈ S i := fun i ↦ by
    induction i with
    | zero => exact fun _ ↦ hx
    | succ i ih => exact fun hi ↦ hS i ▸ ⟨ih (by omega), hcon ⟨i, by omega⟩⟩
  choose y hy hxy using fun i : Fin N ↦ hnet (S i) x (hmem i i.isLt.le)
  have hlt : ∀ i j : Fin N, i < j → y i ≠ y j := fun i j hij he ↦ by
    have h1 : y j ∈ S (i + 1) := hanti (Nat.succ_le_of_lt hij) (hsub _ (hy j))
    rw [hS, ← he] at h1
    exact h1.2 (hy i)
  have hinj : Function.Injective y := fun i j he ↦ by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (hlt i j h)
    · exact h
    · exact absurd he.symm (hlt j i h)
  have hx' : x ∉ range y := by
    rintro ⟨i, hi⟩
    exact hcon i (hi ▸ hy i)
  have hsub' : insert x (range y) ⊆ Λ ∩ ball x 1 := by
    refine insert_subset ⟨hx, mem_ball_self one_pos⟩ (range_subset_iff.2 fun i ↦ ?_)
    exact ⟨hSΛ _ (hsub _ (hy i)), mem_ball'.2 (hxy i)⟩
  have h1 := (encard_le_encard hsub').trans (hN x)
  rw [encard_insert_of_notMem hx', ← image_univ, hinj.encard_image, encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h1
  have h2 : N + 1 ≤ N := by exact_mod_cast h1
  omega

section Densities

variable [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

/-- If `|t| c ≤ b` for every finite subset `t` of `s`, then `|s| c ≤ b`. -/
private lemma encard_mul_le_of_forall_finset {α : Type*} {s : Set α} {c b : ℝ≥0∞}
    (h : ∀ t : Finset α, ↑t ⊆ s → (t.card : ℝ≥0∞) * c ≤ b) : (s.encard : ℝ≥0∞) * c ≤ b := by
  rcases s.finite_or_infinite with hs | hs
  · rw [hs.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    exact h _ (by simp)
  · rw [hs.encard_eq, ENat.toENNReal_top, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    refine iSup_le fun n ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hs.exists_subset_card_eq n
    exact h t ht

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [(volume : Measure E).IsAddHaarMeasure] in
/-- The integral of the sum of the indicator functions of the balls centred at the points of `F`
is the sum of the measures of the balls. -/
private lemma lintegral_sum_indicator_one
    (ν : Measure E) (F : Finset E) (r : ℝ) :
    ∫⁻ x, ∑ a ∈ F, (ball a r).indicator 1 x ∂ν = ∑ a ∈ F, ν (ball a r) := by
  rw [lintegral_finsetSum _ fun _ _ ↦ measurable_one.indicator measurableSet_ball]
  exact Finset.sum_congr rfl fun a _ ↦ lintegral_indicator_one measurableSet_ball

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A set `Λ` with at most `N` points in each unit ball has at most `N |S + B₁| / |B₁|` points
in `S`. -/
theorem encard_mul_volume_ball_le {Λ : Set E} {N : ℕ} (hN : rel Λ ≤ N) (S : Set E) :
    ((Λ ∩ S).encard : ℝ≥0∞) * volume (ball (0 : E) 1) ≤ N * volume (thickening 1 S) := by
  refine encard_mul_le_of_forall_finset fun F hF ↦ ?_
  have h1 : ∫⁻ x in thickening 1 S, ∑ a ∈ F, (ball a 1).indicator 1 x =
      F.card * volume (ball (0 : E) 1) := by
    rw [lintegral_sum_indicator_one]
    have : ∀ a ∈ F, volume.restrict (thickening 1 S) (ball a 1) = volume (ball (0 : E) 1) := by
      intro a ha
      rw [Measure.restrict_apply measurableSet_ball,
        inter_eq_self_of_subset_left (ball_subset_thickening (hF ha).2 1),
        Measure.addHaar_ball_center]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  rw [← h1, ← setLIntegral_const]
  refine lintegral_mono fun x ↦ ?_
  classical
  have h2 : ∑ a ∈ F, (ball a 1).indicator (1 : E → ℝ≥0∞) x =
      ((F.filter fun a ↦ x ∈ ball a 1).card : ℝ≥0∞) := by
    simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
  have h3 : ((F.filter fun a ↦ x ∈ ball a 1) : Set E) ⊆ Λ ∩ ball x 1 := fun a ha ↦ by
    rw [Finset.coe_filter] at ha
    exact ⟨(hF ha.1).1, mem_ball_comm.1 ha.2⟩
  have h4 := (encard_le_encard h3).trans ((le_iSup (fun x ↦ (Λ ∩ ball x 1).encard) x).trans hN)
  rw [encard_coe_eq_coe_finsetCard] at h4
  dsimp only
  rw [h2]
  exact_mod_cast h4

/-- `Λ` is relatively separated if and only if `D⁺(Λ) < ∞`. -/
theorem isRelativelySeparated_iff_upperDensity {Λ : Set E} :
    IsRelativelySeparated Λ ↔ upperDensity Λ < ∞ := by
  set n := Module.finrank ℝ E
  set V := volume (ball (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hvol : ∀ (z : E) (R : ℝ), 0 < R → volume (ball z R) = ENNReal.ofReal (R ^ n) * V :=
    fun z R hR ↦ Measure.addHaar_ball_of_pos volume z hR
  constructor
  · intro h
    obtain ⟨N, hN⟩ := isRelativelySeparated_iff.1 h
    have hrel : rel Λ ≤ N := iSup_le hN
    have hbound : (N * 2 ^ n : ℝ≥0∞) / V < ∞ := ENNReal.div_lt_top
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)) hV0
    refine lt_of_le_of_lt (limsup_le_of_le (h := ?_)) hbound
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := one_pos.trans_le hR
    refine iSup_le fun z ↦ ENNReal.div_le_of_le_mul ?_
    have h1 := encard_mul_volume_ball_le hrel (ball z R)
    have h2 : volume (thickening 1 (ball z R)) ≤ ENNReal.ofReal ((2 * R) ^ n) * V := by
      rw [← hvol z (2 * R) (by positivity)]
      refine measure_mono fun y hy ↦ ?_
      obtain ⟨w, hw, hyw⟩ := mem_thickening_iff.1 hy
      exact mem_ball.2 (by linarith [dist_triangle y w z, mem_ball.1 hw])
    have h3 := h1.trans (mul_le_mul' le_rfl h2)
    rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat] at h3
    rw [hvol 0 R hR0, ← ENNReal.mul_le_mul_iff_left hV0 hVt]
    refine h3.trans_eq ?_
    rw [div_eq_mul_inv]
    calc (N : ℝ≥0∞) * (2 ^ n * ENNReal.ofReal (R ^ n) * V)
        = N * 2 ^ n * (V⁻¹ * V) * (ENNReal.ofReal (R ^ n) * V) := by
          rw [ENNReal.inv_mul_cancel hV0 hVt]; ring
      _ = N * 2 ^ n * V⁻¹ * (ENNReal.ofReal (R ^ n) * V) * V := by ring
  · intro h
    obtain ⟨c, hc, hctop⟩ := exists_between h
    obtain ⟨R, hRc, hR⟩ :=
      ((eventually_lt_of_limsup_lt hc).and (eventually_ge_atTop (1 : ℝ))).exists
    have hR0 : 0 < R := one_pos.trans_le hR
    obtain ⟨K, hK⟩ := ENNReal.exists_nat_gt (ENNReal.mul_ne_top hctop.ne
      (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := R)).ne)
    refine isRelativelySeparated_iff.2 ⟨K, fun x ↦ ?_⟩
    have h1 : ((Λ ∩ ball x R).encard : ℝ≥0∞) / volume (ball (0 : E) R) ≤ c :=
      (le_iSup (fun z ↦ ((Λ ∩ ball z R).encard : ℝ≥0∞) / volume (ball (0 : E) R)) x).trans hRc.le
    rw [ENNReal.div_le_iff (measure_ball_pos volume 0 hR0).ne' measure_ball_lt_top.ne] at h1
    have h2 : (Λ ∩ ball x 1).encard ≤ (Λ ∩ ball x R).encard :=
      encard_le_encard (inter_subset_inter_right _ (ball_subset_ball hR))
    exact h2.trans (ENat.toENNReal_le.1 (by simpa using h1.trans hK.le))

/-- `Λ` is relatively dense if and only if `D⁻(Λ) > 0`. -/
theorem isRelativelyDense_iff_lowerDensity {Λ : Set E} :
    IsRelativelyDense Λ ↔ 0 < lowerDensity Λ := by
  set n := Module.finrank ℝ E
  set V := volume (ball (0 : E) 1)
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hVt : V ≠ ∞ := measure_ball_lt_top.ne
  have hvol : ∀ (z : E) (R : ℝ), 0 < R → volume (ball z R) = ENNReal.ofReal (R ^ n) * V :=
    fun z R hR ↦ Measure.addHaar_ball_of_pos volume z hR
  constructor
  · intro h
    obtain ⟨r, hr, hdense⟩ := isRelativelyDense_iff.1 h
    set D := ENNReal.ofReal ((2 * r) ^ n) with hD
    have hD0 : D ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have hDt : D ≠ ∞ := ENNReal.ofReal_ne_top
    have hc : 0 < (D * V)⁻¹ := ENNReal.inv_pos.2 (ENNReal.mul_ne_top hDt hVt)
    refine hc.trans_le (le_liminf_of_le (h := ?_))
    filter_upwards [eventually_ge_atTop (2 * r)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
    refine le_iInf fun z ↦ ?_
    rcases (Λ ∩ ball z R).finite_or_infinite with hfin | hinf
    swap
    · rw [hinf.encard_eq, ENat.toENNReal_top,
        ENNReal.top_div_of_ne_top measure_ball_lt_top.ne]
      exact le_top
    set F := hfin.toFinset with hF
    have hcover : volume (ball z (R - r)) ≤ ∑ a ∈ F, volume (ball a r) := by
      rw [← lintegral_sum_indicator_one, ← setLIntegral_one]
      refine (setLIntegral_mono' measurableSet_ball fun x hx ↦ ?_).trans
        (setLIntegral_le_lintegral _ _)
      obtain ⟨a, ha, hxa⟩ := hdense x
      have haF : a ∈ F := by
        refine hfin.mem_toFinset.2 ⟨ha, mem_ball.2 ?_⟩
        have := dist_triangle_left a z x
        linarith [mem_ball.1 hx]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) haF)
      rw [indicator_of_mem (mem_ball.2 hxa), Pi.one_apply]
    simp only [hvol _ _ hr, hvol z (R - r) (by linarith), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc] at hcover
    rw [ENNReal.mul_le_mul_iff_left hV0 hVt] at hcover
    have h2 : ENNReal.ofReal (R ^ n) ≤ F.card * D := by
      have h3 : R ^ n ≤ 2 ^ n * (R - r) ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hR0.le (by linarith) _
      refine (ENNReal.ofReal_le_ofReal h3).trans ?_
      rw [ENNReal.ofReal_mul (by positivity), hD, mul_pow,
        ENNReal.ofReal_mul (by positivity), mul_left_comm]
      exact mul_le_mul' le_rfl hcover
    rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← hF, hvol 0 R hR0,
      ENNReal.le_div_iff_mul_le
        (Or.inl (mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' hV0))
        (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVt)),
      ENNReal.inv_mul_le_iff (mul_ne_zero hD0 hV0) (ENNReal.mul_ne_top hDt hVt)]
    refine (mul_le_mul' h2 le_rfl).trans_eq ?_
    ring
  · intro h
    obtain ⟨R, hR, hR0⟩ :=
      ((eventually_lt_of_lt_liminf h).and (eventually_gt_atTop (0 : ℝ))).exists
    refine isRelativelyDense_iff.2 ⟨R, hR0, fun x ↦ ?_⟩
    have h1 := hR.trans_le
      (iInf_le (fun z ↦ ((Λ ∩ ball z R).encard : ℝ≥0∞) / volume (ball (0 : E) R)) x)
    have h2 : (Λ ∩ ball x R).Nonempty := by
      refine ne_empty_iff_nonempty.1 fun he ↦ ?_
      simp [he] at h1
    obtain ⟨a, ha, hax⟩ := h2
    exact ⟨a, ha, mem_ball'.1 hax⟩

end Densities

/-! ## Weak convergence of sets (Section 4.1) -/

omit [FiniteDimensional ℝ E] in
/-- One inclusion of Lemma 4.1: from the ball form to the parts in a closed ball with the
sphere added. -/
private lemma exists_mem_closedBall_union_sphere {P Q : Set E} {z : E} {R e : ℝ}
    (he : 0 < e) (h : P ∩ ball 0 (‖z‖ + R + 1) ⊆ thickening e Q) :
    ∀ x ∈ P ∩ closedBall z R ∪ sphere z R,
      ∃ y ∈ Q ∩ closedBall z R ∪ sphere z R, dist x y ≤ e := by
  rintro x (⟨hx, hxR⟩ | hx)
  swap
  · exact ⟨x, Or.inr hx, by simpa using he.le⟩
  have hxn : x ∈ ball (0 : E) (‖z‖ + R + 1) := by
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' x z
    rw [← dist_eq_norm] at this
    linarith [mem_closedBall.1 hxR]
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.1 (h ⟨hx, hxn⟩)
  by_cases hyR : dist y z ≤ R
  · exact ⟨y, Or.inl ⟨hy, hyR⟩, hxy.le⟩
  have hf : Continuous fun t : ℝ ↦ dist (AffineMap.lineMap x y t) z :=
    AffineMap.lineMap_continuous.dist continuous_const
  have hmem : R ∈ Icc (dist (AffineMap.lineMap x y (0 : ℝ)) z)
      (dist (AffineMap.lineMap x y (1 : ℝ)) z) := by
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    exact ⟨hxR, (not_le.1 hyR).le⟩
  obtain ⟨t, ht, htR⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hmem
  refine ⟨_, Or.inr htR, ?_⟩
  rw [dist_left_lineMap, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left dist_nonneg ht.2).trans hxy.le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The other inclusion of Lemma 4.1. -/
private lemma inter_ball_subset_thickening {P Q : Set E} {R ε : ℝ}
    (h : hausdorffEDist (P ∩ closedBall 0 (R + 1) ∪ sphere 0 (R + 1))
      (Q ∩ closedBall 0 (R + 1) ∪ sphere 0 (R + 1)) < ENNReal.ofReal (min ε 1)) :
    P ∩ ball 0 R ⊆ thickening ε Q := by
  rintro x ⟨hx, hxR⟩
  rw [mem_ball_zero_iff] at hxR
  have hxm : x ∈ P ∩ closedBall 0 (R + 1) ∪ sphere 0 (R + 1) :=
    Or.inl ⟨hx, mem_closedBall_zero_iff.2 (by linarith)⟩
  obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hxm h
  rw [edist_dist] at hxy
  have hd := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 hxy
  rcases hy with hy | hy
  · exact mem_thickening_iff.2 ⟨y, hy.1, hd.trans_le (min_le_left _ _)⟩
  · rw [mem_sphere_zero_iff_norm] at hy
    have := norm_le_norm_add_norm_sub' y x
    rw [← dist_eq_norm, dist_comm] at this
    linarith [hd.trans_le (min_le_right _ _)]

omit [FiniteDimensional ℝ E] in
/-- **Lemma 4.1.** -/
theorem lemma4_1 {Λ : ℕ → Set E} {Γ : Set E} :
    WeakConv Λ Γ ↔ ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      Γ ∩ ball 0 R ⊆ thickening ε (Λ n) ∧ Λ n ∩ ball 0 R ⊆ thickening ε Γ := by
  constructor
  · intro h R ε hR hε
    have h1 := (h 0 (R + 1) (by positivity)).eventually_lt_const
      (ENNReal.ofReal_pos.2 (lt_min hε one_pos))
    obtain ⟨n₀, hn⟩ := eventually_atTop.1 h1
    refine ⟨n₀, fun n hn' ↦ ⟨?_, inter_ball_subset_thickening (hn n hn')⟩⟩
    exact inter_ball_subset_thickening (hausdorffEDist_comm.trans_lt (hn n hn'))
  · intro h z R hR
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    have hm : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    set e := (min ε 1).toReal with he
    have he0 : 0 < e := ENNReal.toReal_pos (lt_min hε one_pos).ne' hm
    obtain ⟨n₀, hn⟩ := h (‖z‖ + R + 1) (e / 2) (by positivity) (half_pos he0)
    filter_upwards [eventually_ge_atTop n₀] with n hn'
    refine le_trans ?_ (min_le_left ε 1)
    rw [← ENNReal.ofReal_toReal hm, ← he]
    have hle : ∀ x y : E, dist x y ≤ e / 2 → edist x y ≤ ENNReal.ofReal e := fun x y hxy ↦ by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    refine hausdorffEDist_le_of_mem_edist (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · obtain ⟨y, hy, hxy⟩ :=
        exists_mem_closedBall_union_sphere (half_pos he0) (hn n hn').2 x hx
      exact ⟨y, hy, hle _ _ hxy⟩
    · obtain ⟨y, hy, hxy⟩ :=
        exists_mem_closedBall_union_sphere (half_pos he0) (hn n hn').1 x hx
      exact ⟨y, hy, hle _ _ hxy⟩

omit [FiniteDimensional ℝ E] in
/-- Weak convergence in the two forms (Lemma 4.1). -/
theorem weakConv_iff {Λ : ℕ → Set E} {Γ : Set E} : WeakConv Λ Γ ↔ Loc.WeakConv Λ Γ := by
  simp only [lemma4_1, Loc.WeakConv, eventually_atTop]

omit [FiniteDimensional ℝ E] in
/-- The two forms of the set of weak limits of translates agree. -/
theorem mem_weakLimits_iff {Λ Γ : Set E} : Γ ∈ weakLimits Λ ↔ Loc.IsWeakLimitSet Λ Γ := by
  exact exists_congr fun _ ↦ weakConv_iff

omit [FiniteDimensional ℝ E] in
/-- **Lemma 4.2.** -/
theorem lemma4_2 {Λ Γ : ℕ → Set E} {Λ₀ Γ₀ : Set E} (hΛ : WeakConv Λ Λ₀) (hΓ : WeakConv Γ Γ₀)
    (h : ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Λ n ∩ ball 0 R ⊆ thickening ε (Γ n)) :
    closure Λ₀ ⊆ closure Γ₀ := by
  refine closure_minimal (fun x hx ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_) isClosed_closure
  set d := min (ε / 4) 1
  have hd0 : 0 < d := lt_min (by positivity) one_pos
  have hd1 : d ≤ 1 := min_le_right _ _
  have hdε : d ≤ ε / 4 := min_le_left _ _
  set R := ‖x‖ + 4
  have hR0 : 0 < R := by positivity
  obtain ⟨n₁, h₁⟩ := eventually_atTop.1 (weakConv_iff.1 hΛ R d hR0 hd0)
  obtain ⟨n₂, h₂⟩ := h R d hR0 hd0
  obtain ⟨n₃, h₃⟩ := eventually_atTop.1 (weakConv_iff.1 hΓ R d hR0 hd0)
  set n := max n₁ (max n₂ n₃)
  have hnorm : ∀ a b : E, dist a b < d → ‖b‖ < ‖a‖ + 1 := fun a b hab ↦ by
    have := norm_le_norm_add_norm_sub' b a
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  have hx1 : x ∈ ball (0 : E) R := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨y, hy, hxy⟩ :=
    mem_thickening_iff.1 ((h₁ n (le_max_left _ _)).1 ⟨hx, hx1⟩)
  have hy1 := hnorm x y hxy
  have hy2 : y ∈ ball (0 : E) R := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨u, hu, hyu⟩ := mem_thickening_iff.1
    (h₂ n ((le_max_left _ _).trans (le_max_right _ _)) ⟨hy, hy2⟩)
  have hu1 := hnorm y u hyu
  have hu2 : u ∈ ball (0 : E) R := mem_ball_zero_iff.2 (by linarith)
  obtain ⟨v, hv, huv⟩ := mem_thickening_iff.1
    ((h₃ n ((le_max_right _ _).trans (le_max_right _ _))).2 ⟨hu, hu2⟩)
  refine ⟨v, hv, ?_⟩
  linarith [dist_triangle4 x y u v]

omit [FiniteDimensional ℝ E] in
/-- A subsequence of a weakly convergent sequence has the same limit. -/
theorem WeakConv.subseq {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {k : ℕ → ℕ}
    (hk : StrictMono k) : WeakConv (fun n ↦ Λ (k n)) Γ := by
  exact weakConv_iff.2 ((weakConv_iff.1 h).subseq hk)

omit [FiniteDimensional ℝ E] in
/-- A point of the weak limit is a limit of points of the sets. -/
theorem WeakConv.exists_tendsto {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {a : E}
    (ha : a ∈ Γ) : ∃ x : ℕ → E, (∀ᶠ n in atTop, x n ∈ Λ n) ∧ Tendsto x atTop (𝓝 a) := by
  exact (weakConv_iff.1 h).exists_tendsto ha

/-! ## Weak limits of translates (Section 5) -/

omit [FiniteDimensional ℝ E] in
/-- The weak limits of translates of a relatively separated set are relatively separated. -/
theorem rel_le_of_mem_weakLimits {Λ Γ : Set E} (hΓ : Γ ∈ weakLimits Λ) : rel Γ ≤ rel Λ := by
  obtain ⟨z, hz⟩ := hΓ
  rcases eq_or_ne (rel Λ) ⊤ with htop | htop
  · exact htop ▸ le_top
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 htop
  rw [← hN]
  refine iSup_le fun x ↦ (weakConv_iff.1 hz).encard_le (fun n y ↦ ?_) x
  have h1 : rel ((fun a ↦ a + z n) '' Λ) = N := by rw [rel_image_add_right, hN]
  exact h1 ▸ le_iSup (fun x ↦ ((fun a ↦ a + z n) '' Λ ∩ ball x 1).encard) y

omit [FiniteDimensional ℝ E] in
/-- The separation does not decrease in weak limits of translates. -/
theorem sep_le_of_mem_weakLimits {Λ Γ : Set E} (hΓ : Γ ∈ weakLimits Λ) : sep Λ ≤ sep Γ := by
  obtain ⟨z, hz⟩ := hΓ
  refine le_iInf₂ fun a ha ↦ le_iInf₂ fun b hb ↦ le_iInf fun hab ↦ ?_
  obtain ⟨x, hx, hxa⟩ := hz.exists_tendsto ha
  obtain ⟨y, hy, hyb⟩ := hz.exists_tendsto hb
  refine ge_of_tendsto (hxa.edist hyb) ?_
  have hd := (hxa.dist hyb).eventually_const_lt (dist_pos.2 hab)
  filter_upwards [hx, hy, hd] with n h1 h2 h3
  rw [← sep_image_add_right Λ (z n)]
  exact iInf₂_le_of_le _ h1 (iInf₂_le_of_le _ h2 (iInf_le _ (dist_pos.1 h3)))

omit [FiniteDimensional ℝ E] in
/-- The hole does not increase in weak limits of translates. -/
theorem hole_le_of_mem_weakLimits {Λ Γ : Set E} (hΓ : Γ ∈ weakLimits Λ) : hole Γ ≤ hole Λ := by
  obtain ⟨z, hz⟩ := hΓ
  refine iSup_le fun x ↦ ?_
  rcases eq_or_ne (hole Λ) ⊤ with htop | htop
  · exact htop ▸ le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  set ρ := (hole Λ).toReal with hρ
  have hρ0 : 0 ≤ ρ := ENNReal.toReal_nonneg
  have hnet : ∀ n, ∃ a ∈ (fun a ↦ a + z n) '' Λ, dist x a < ρ + ε / 2 := fun n ↦ by
    have h1 : ⨅ a ∈ Λ, edist (x - z n) a < ENNReal.ofReal (ρ + ε / 2) := by
      refine (le_iSup (fun x ↦ ⨅ a ∈ Λ, edist x a) (x - z n)).trans_lt ?_
      exact (ENNReal.lt_ofReal_iff_toReal_lt htop).2 (lt_add_of_pos_right _ (half_pos hε'))
    obtain ⟨a, ha⟩ := iInf_lt_iff.1 h1
    obtain ⟨haΛ, ha⟩ := iInf_lt_iff.1 ha
    rw [edist_dist] at ha
    refine ⟨_, mem_image_of_mem _ haΛ, ?_⟩
    have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).1 ha
    rwa [dist_eq_norm, sub_sub, add_comm, ← dist_eq_norm] at this
  set R := ‖x‖ + ρ + ε / 2 with hR
  obtain ⟨n, hn⟩ := (weakConv_iff.1 hz R (ε / 2) (by positivity) (half_pos hε')).exists
  obtain ⟨a, ha, hxa⟩ := hnet n
  have haR : a ∈ ball (0 : E) R := by
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' a x
    rw [← dist_eq_norm, dist_comm] at this
    linarith
  obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hn.2 ⟨ha, haR⟩)
  refine iInf₂_le_of_le b hb ?_
  rw [edist_dist, ← ENNReal.ofReal_toReal htop, ← hρ, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add hρ0 hε'.le]
  exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle x a b])

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `Λ` is a weak limit of its translates. -/
theorem self_mem_weakLimits (Λ : Set E) : Λ ∈ weakLimits Λ := by
  refine ⟨fun _ ↦ 0, fun z R _ ↦ ?_⟩
  simp only [add_zero, image_id', hausdorffEDist_self]
  exact tendsto_const_nhds

/-- Every sequence of translates of a relatively separated set has a subsequence that converges
weakly to a relatively separated set. -/
theorem exists_subseq_weakConv_translate {Λ : Set E} (hΛ : IsRelativelySeparated Λ) (z : ℕ → E) :
    ∃ (k : ℕ → ℕ) (Γ : Set E), StrictMono k ∧ IsRelativelySeparated Γ ∧
      WeakConv (fun n ↦ (fun a ↦ a - z (k n)) '' Λ) Γ ∧ Γ ∈ weakLimits Λ := by
  obtain ⟨k, Γ, hk, -, h⟩ := Loc.exists_subseq_weakConv fun n ↦ (fun a ↦ a - z n) '' Λ
  have hW : WeakConv (fun n ↦ (fun a ↦ a - z (k n)) '' Λ) Γ := weakConv_iff.2 h
  have hΓ : Γ ∈ weakLimits Λ := ⟨fun n ↦ -z (k n), by simpa only [← sub_eq_add_neg] using hW⟩
  exact ⟨k, Γ, hk, (rel_le_of_mem_weakLimits hΓ).trans_lt hΛ, hW, hΓ⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A lattice is separated. -/
theorem isSeparated_lattice (L : Submodule ℤ E) [DiscreteTopology L] :
    IsSeparated (L : Set E) := by
  have h0 : IsOpen ({0} : Set L) := isOpen_discrete _
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_singleton_iff.1 h0
  refine isSeparated_iff.2 ⟨δ, hδ, fun a ha b hb hab ↦ le_of_not_gt fun hlt ↦ hab ?_⟩
  have h1 := h ⟨a - b, L.sub_mem ha hb⟩ (by
    rwa [Subtype.dist_eq, ZeroMemClass.coe_zero, dist_zero_right, ← dist_eq_norm])
  exact sub_eq_zero.1 (congrArg Subtype.val h1)

/-- The translates of a lattice can be chosen in a bounded set. -/
private lemma exists_bounded_translates (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (z : ℕ → E) :
    ∃ z' : ℕ → E, Bornology.IsBounded (range z') ∧
      ∀ n, (fun a ↦ a + z n) '' (L : Set E) = (fun a ↦ a + z' n) '' (L : Set E) := by
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  set b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have hspan : Submodule.span ℤ (range b) = L :=
    (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L
  refine ⟨fun n ↦ ZSpan.fract b (z n), ?_, fun n ↦ ?_⟩
  · exact (ZSpan.fundamentalDomain_isBounded b).subset
      (range_subset_iff.2 fun n ↦ ZSpan.fract_mem_fundamentalDomain b _)
  have hfl : (ZSpan.floor b (z n) : E) ∈ L := hspan.le (ZSpan.floor b (z n)).property
  have htr : (fun a ↦ a + (ZSpan.floor b (z n) : E)) '' (L : Set E) = L := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨x - ZSpan.floor b (z n), L.sub_mem hx hfl, sub_add_cancel _ _⟩⟩
    rintro ⟨a, ha, rfl⟩
    exact L.add_mem ha hfl
  have h : ∀ a : E, a + z n = a + (ZSpan.floor b (z n) : E) + ZSpan.fract b (z n) := fun a ↦ by
    rw [ZSpan.fract_apply]
    abel
  conv_rhs => rw [← htr, image_image]
  exact image_congr fun a _ ↦ h a

/-- The weak limits of the translates of a lattice are its translates. -/
theorem weakLimits_lattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    weakLimits (L : Set E) = {Γ | ∃ z : E, Γ = (fun a ↦ a + z) '' (L : Set E)} := by
  refine Subset.antisymm (fun Γ hΓ ↦ ?_) ?_
  swap
  · rintro Γ ⟨z, rfl⟩
    exact ⟨fun _ ↦ z, fun w R _ ↦ by
      simp only [hausdorffEDist_self]; exact tendsto_const_nhds⟩
  have hL : IsRelativelySeparated (L : Set E) := (isSeparated_lattice L).isRelativelySeparated
  have hΓrel : IsRelativelySeparated Γ := (rel_le_of_mem_weakLimits hΓ).trans_lt hL
  obtain ⟨z, hz⟩ := hΓ
  obtain ⟨z', hbdd, heq⟩ := exists_bounded_translates L z
  obtain ⟨w, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded hbdd fun n ↦ mem_range_self n
  simp only [heq] at hz
  have h1 := hz.subseq hφ
  have h2 : WeakConv (fun n ↦ (fun a ↦ a + z' (φ n)) '' (L : Set E))
      ((fun a ↦ a + w) '' (L : Set E)) := by
    have hc : Loc.WeakConv (fun _ : ℕ ↦ (L : Set E)) L := fun R ε _ hε ↦
      Eventually.of_forall fun _ ↦ ⟨inter_subset_left.trans (self_subset_thickening hε _),
        inter_subset_left.trans (self_subset_thickening hε _)⟩
    exact weakConv_iff.2 (hc.add_tendsto hlim)
  have hself : ∀ A : ℕ → Set E, ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      A n ∩ ball 0 R ⊆ thickening ε (A n) := fun A R ε _ hε ↦
    ⟨0, fun _ _ ↦ inter_subset_left.trans (self_subset_thickening hε _)⟩
  have h3 := (lemma4_2 h1 h2 (hself _)).antisymm (lemma4_2 h2 h1 (hself _))
  have hwrel : IsRelativelySeparated ((fun a ↦ a + w) '' (L : Set E)) := by
    rw [IsRelativelySeparated, rel_image_add_right]
    exact hL
  rw [hΓrel.isClosed.closure_eq, hwrel.isClosed.closure_eq] at h3
  exact ⟨w, h3⟩

end GaborDeformation
