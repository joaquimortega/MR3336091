/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.Localization.Basic
public import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Weak convergence of sets

Compactness of weak convergence, and the comparison of Lipschitz deformations with weak limits of
translates (Sections 3.4 and 3.5, Lemma 3.5).

## Implementation notes

* Compactness uses the distance functions truncated at `1`, with value `1` for an empty set.
* `IsLipschitzDeformation.weakConv_iff` does not use the convergence
  `τ_j a → a`: only the hypotheses `proper` and `local_isometry` are used.

Copied from MR4019089, `StrictDensity/Abstract/WeakSets.lean` (see `VENDORED.md`).
-/

open MeasureTheory Metric Set Complex Filter Topology
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace GaborDeformation.Loc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every sequence of sets has a weakly convergent subsequence, with a closed limit. -/
theorem exists_subseq_weakConv (Λ : ℕ → Set E) :
    ∃ (k : ℕ → ℕ) (Γ : Set E), StrictMono k ∧ IsClosed Γ ∧ WeakConv (fun j ↦ Λ (k j)) Γ := by
  classical
  -- truncated distance functions; the value on an empty set is `1`
  set d : ℕ → E → ℝ := fun j x ↦ if Λ j = ∅ then 1 else min (infDist x (Λ j)) 1 with hd
  have hlip : ∀ j, LipschitzWith 1 (d j) := by
    intro j
    by_cases h : Λ j = ∅
    · simpa only [hd, h, ite_true] using LipschitzWith.const' (1 : ℝ)
    · simpa only [hd, h, ite_false] using (lipschitz_infDist_pt (Λ j)).min_const 1
  have hQ : ∀ j x, d j x ∈ Icc (0 : ℝ) 1 := by
    intro j x
    simp only [hd]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_min infDist_nonneg zero_le_one, min_le_right _ _⟩
  obtain ⟨k, hk, v, hv⟩ := EquicontinuousOn.exists_strictMono_tendstoLocallyUniformlyOn (u := d)
    (U := univ) ((LipschitzWith.uniformEquicontinuous d 1 hlip).equicontinuous.equicontinuousOn _)
    isOpen_univ (fun x _ ↦ ⟨Icc 0 1, isCompact_Icc, fun j ↦ hQ j x⟩)
  have hvc : Continuous v := (tendstoLocallyUniformlyOn_univ.1 hv).continuous
    (Frequently.of_forall fun j ↦ (hlip (k j)).continuous)
  have hunif : ∀ R : ℝ, TendstoUniformlyOn (fun j ↦ d (k j)) v atTop (closedBall 0 R) := fun R ↦
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1 hv _ (subset_univ _)
      (isCompact_closedBall _ _)
  refine ⟨k, {x | v x = 0}, hk, isClosed_eq hvc continuous_const, fun R ε _ hε ↦
    Eventually.and ?_ ?_⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif R) (min ε 1) (lt_min hε one_pos)]
      with j hj x hx
    have h := hj x (ball_subset_closedBall hx.2)
    rw [show v x = 0 from hx.1, dist_zero_left, Real.norm_of_nonneg (hQ (k j) x).1] at h
    simp only [hd] at h
    split_ifs at h with he
    · exact absurd (h.trans_le (min_le_right _ _)) (lt_irrefl _)
    have h' : infDist x (Λ (k j)) < ε := by
      rcases min_lt_iff.1 h with h | h
      · exact h.trans_le (min_le_left _ _)
      · exact absurd (h.trans_le (min_le_right _ _)) (lt_irrefl _)
    exact mem_thickening_iff.2 ((infDist_lt_iff (ne_empty_iff_nonempty.1 he)).1 h')
  · by_contra hcon
    obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    choose y hy hyn using fun j ↦ not_subset.1 (hbad j)
    obtain ⟨a, -, χ, hχ, hlim⟩ := (isCompact_closedBall (0 : E) R).tendsto_subseq
      (fun j ↦ ball_subset_closedBall (hy j).2)
    have h0 : Tendsto (fun j ↦ d (k (ψ (χ j))) (y (χ j))) atTop (𝓝 (v a)) := by
      have hu : TendstoUniformlyOn (fun j ↦ d (k (ψ (χ j)))) v atTop (closedBall 0 R) :=
        fun U hU ↦ (hψ.comp hχ).tendsto_atTop.eventually (hunif R U hU)
      exact hu.tendsto_comp hvc.continuousWithinAt
        (tendsto_nhdsWithin_iff.2
          ⟨hlim, Eventually.of_forall fun j ↦ ball_subset_closedBall (hy (χ j)).2⟩)
    have hz : ∀ j, d (k (ψ (χ j))) (y (χ j)) = 0 := by
      intro j
      have hm := (hy (χ j)).1
      simp only [hd]
      rw [ite_eq_right (ne_empty_iff_nonempty.2 ⟨_, hm⟩), infDist_zero_of_mem hm,
        min_eq_left zero_le_one]
    have hva : v a = 0 :=
      tendsto_nhds_unique h0 (by simp only [hz]; exact tendsto_const_nhds)
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.1 hlim ε hε).exists
    exact hyn (χ j) (mem_thickening_iff.2 ⟨a, hva, hj⟩)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A subsequence of a weakly convergent sequence has the same limit. -/
theorem WeakConv.subseq {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {k : ℕ → ℕ}
    (hk : StrictMono k) : WeakConv (fun j ↦ Λ (k j)) Γ := by
  exact fun R ε hR hε ↦ hk.tendsto_atTop.eventually (h R ε hR hε)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A point of the limit is a limit of points of the sets. -/
theorem WeakConv.exists_tendsto {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {a : E}
    (ha : a ∈ Γ) : ∃ x : ℕ → E, (∀ᶠ j in atTop, x j ∈ Λ j) ∧ Tendsto x atTop (𝓝 a) := by
  classical
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∃ b ∈ Λ j, dist a b < ε := by
    intro ε hε
    filter_upwards [h (‖a‖ + 1) ε (by positivity) hε] with j hj
    exact mem_thickening_iff.1 (hj.1 ⟨ha, by simp⟩)
  have hch : ∀ j, ∃ b : E, (Λ j).Nonempty → b ∈ Λ j ∧ dist a b < infDist a (Λ j) + 1 / (j + 1) := by
    intro j
    by_cases hne : (Λ j).Nonempty
    · have hpos : (0 : ℝ) < 1 / (j + 1) := by positivity
      obtain ⟨b, hb, hab⟩ := (infDist_lt_iff hne).1 (lt_add_of_pos_right (infDist a (Λ j)) hpos)
      exact ⟨b, fun _ ↦ ⟨hb, hab⟩⟩
    · exact ⟨a, fun h ↦ absurd h hne⟩
  choose x hx using hch
  have hne : ∀ᶠ j in atTop, (Λ j).Nonempty := by
    filter_upwards [key 1 one_pos] with j ⟨b, hb, _⟩
    exact ⟨b, hb⟩
  have h0 : Tendsto (fun j ↦ infDist a (Λ j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [key ε hε] with j ⟨b, hb, hab⟩
    rw [dist_zero_right, Real.norm_of_nonneg infDist_nonneg]
    exact (infDist_le_dist_of_mem hb).trans_lt hab
  refine ⟨x, hne.mono fun j hj ↦ (hx j hj).1, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  have h1 := h0.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ h1
  filter_upwards [hne] with j hj
  rw [dist_comm]
  exact (hx j hj).2.le

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A limit of points of the sets is in the closure of the limit. -/
theorem WeakConv.mem_closure {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {x : ℕ → E}
    (hx : ∃ᶠ j in atTop, x j ∈ Λ j) {a : E} (ha : Tendsto x atTop (𝓝 a)) : a ∈ closure Γ := by
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have h1 := h (‖a‖ + 1) (ε / 2) (by positivity) (half_pos hε)
  have h2 := Metric.tendsto_nhds.1 ha (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
  obtain ⟨j, hj, hj1, hj2⟩ := (hx.and_eventually (h1.and h2)).exists
  have hxR : x j ∈ ball (0 : E) (‖a‖ + 1) := by
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' (x j) a
    rw [← dist_eq_norm] at this
    linarith [hj2.trans_le (min_le_right _ _)]
  obtain ⟨b, hb, hxb⟩ := mem_thickening_iff.1 (hj1.2 ⟨hj, hxR⟩)
  refine ⟨b, hb, ?_⟩
  linarith [dist_triangle_left a b (x j), hj2.trans_le (min_le_left _ _)]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Weak convergence is preserved by convergent translations. -/
theorem WeakConv.add_tendsto {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {v : ℕ → E} {v₀ : E}
    (hv : Tendsto v atTop (𝓝 v₀)) :
    WeakConv (fun j ↦ (fun a ↦ a + v j) '' Λ j) ((fun a ↦ a + v₀) '' Γ) := by
  intro R ε hR hε
  have h1 := h (R + ‖v₀‖ + 1) (ε / 2) (by positivity) (half_pos hε)
  have h2 := Metric.tendsto_nhds.1 hv (min (ε / 2) 1) (lt_min (half_pos hε) one_pos)
  filter_upwards [h1, h2] with j hj hvj
  have hv1 : dist (v j) v₀ < ε / 2 := hvj.trans_le (min_le_left _ _)
  have hv2 : ‖v j‖ < ‖v₀‖ + 1 := by
    have := norm_le_norm_add_norm_sub' (v j) v₀
    rw [← dist_eq_norm] at this
    linarith [hvj.trans_le (min_le_right _ _)]
  constructor
  · rintro _ ⟨⟨a, ha, rfl⟩, haR⟩
    rw [mem_ball_zero_iff] at haR
    have haR' : ‖a‖ < R + ‖v₀‖ + 1 := by
      have := norm_le_add_norm_add a v₀
      linarith
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hj.1 ⟨ha, mem_ball_zero_iff.2 haR'⟩)
    refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hb, ?_⟩
    rw [dist_comm] at hv1
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)
  · rintro _ ⟨⟨a, ha, rfl⟩, haR⟩
    rw [mem_ball_zero_iff] at haR
    have haR' : ‖a‖ < R + ‖v₀‖ + 1 := by
      have := norm_le_add_norm_add a (v j)
      linarith
    obtain ⟨b, hb, hab⟩ := mem_thickening_iff.1 (hj.2 ⟨ha, mem_ball_zero_iff.2 haR'⟩)
    refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hb, ?_⟩
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The bound of the relative separation passes to weak limits. -/
theorem WeakConv.encard_le {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {N : ℕ}
    (hN : ∀ j x, (Λ j ∩ ball x 1).encard ≤ N) (x : E) : (Γ ∩ ball x 1).encard ≤ N := by
  classical
  by_contra hcon
  have hlt : ((N + 1 : ℕ) : ℕ∞) ≤ (Γ ∩ ball x 1).encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.1 hcon)
  obtain ⟨t, ht, htc⟩ := exists_subset_encard_eq hlt
  have htf : t.Finite := finite_of_encard_eq_coe htc
  have hch : ∀ a : E, ∃ y : ℕ → E, a ∈ Γ → (∀ᶠ j in atTop, y j ∈ Λ j) ∧ Tendsto y atTop (𝓝 a) := by
    intro a
    by_cases ha : a ∈ Γ
    · obtain ⟨y, hy⟩ := h.exists_tendsto ha
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose y hy using hch
  have hmem : ∀ᶠ j in atTop, ∀ a ∈ t, y a j ∈ Λ j ∩ ball x 1 := by
    refine htf.eventually_all.2 fun a ha ↦ ?_
    exact (hy a (ht ha).1).1.and
      ((hy a (ht ha).1).2.eventually_mem (isOpen_ball.mem_nhds (ht ha).2))
  have hinj : ∀ᶠ j in atTop, ∀ a ∈ t, ∀ b ∈ t, y a j = y b j → a = b := by
    refine htf.eventually_all.2 fun a ha ↦ htf.eventually_all.2 fun b hb ↦ ?_
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ _ ↦ hab
    have hd := (hy a (ht ha).1).2.dist (hy b (ht hb).1).2
    filter_upwards [hd.eventually_const_lt (dist_pos.2 hab)] with j hj heq
    rw [heq, dist_self] at hj
    exact absurd hj (lt_irrefl _)
  obtain ⟨j, hj, hj'⟩ := (hmem.and hinj).exists
  have hle : t.encard ≤ (Λ j ∩ ball x 1).encard :=
    encard_le_encard_of_injOn (f := fun a ↦ y a j) hj (fun a ha b hb ↦ hj' a ha b hb)
  have := htc ▸ hle.trans (hN j x)
  exact absurd (ENat.natCast_le_natCast.1 this) (Nat.not_succ_le_self N)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The separation passes to weak limits. -/
theorem WeakConv.le_dist {Λ : ℕ → Set E} {Γ : Set E} (h : WeakConv Λ Γ) {δ : ℝ}
    (hδ : ∀ j, ∀ a ∈ Λ j, ∀ b ∈ Λ j, a ≠ b → δ ≤ dist a b) :
    ∀ a ∈ Γ, ∀ b ∈ Γ, a ≠ b → δ ≤ dist a b := by
  intro a ha b hb hab
  obtain ⟨x, hx, hxa⟩ := h.exists_tendsto ha
  obtain ⟨y, hy, hyb⟩ := h.exists_tendsto hb
  have hd := hxa.dist hyb
  refine ge_of_tendsto hd ?_
  filter_upwards [hx, hy, hd.eventually_const_lt (dist_pos.2 hab)] with j h1 h2 h3
  exact hδ j _ h1 _ h2 (dist_pos.1 h3)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A relatively separated set is closed. -/
theorem IsRelativelySeparated.isClosed {Λ : Set E} (h : IsRelativelySeparated Λ) : IsClosed Λ := by
  obtain ⟨N, hN⟩ := h
  refine isClosed_of_closure_subset fun x hx ↦ ?_
  have hfin : (Λ ∩ ball x 1).Finite := finite_of_encard_le_coe (hN x)
  have : x ∈ closure (Λ ∩ ball x 1) := by
    rw [inter_comm]
    exact isOpen_ball.inter_closure ⟨mem_ball_self one_pos, hx⟩
  rw [hfin.isClosed.closure_eq] at this
  exact this.1

/-- The number of points of a separated set in a unit ball is bounded in terms of the separation. -/
theorem exists_encard_le_of_le_dist {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, ∀ Λ : Set E,
    (∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist a b) → ∀ x, (Λ ∩ ball x 1).encard ≤ N := by
  classical
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : E) 1).finite_cover_balls (half_pos hδ)
  refine ⟨htf.toFinset.card, fun Λ hsep x ↦ ?_⟩
  have hch : ∀ a : E, ∃ c : E, a ∈ ball x 1 → c ∈ t ∧ dist (a - x) c < δ / 2 := by
    intro a
    by_cases ha : a ∈ ball x 1
    · have : a - x ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        exact (mem_ball.1 ha).le
      obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hcov this)
      exact ⟨c, fun _ ↦ ⟨hc, hac⟩⟩
    · exact ⟨0, fun h ↦ absurd h ha⟩
  choose f hf using hch
  rw [← htf.encard_eq_coe_toFinset_card]
  refine encard_le_encard_of_injOn (f := f) (fun a ha ↦ (hf a ha.2).1) fun a ha b hb hab ↦ ?_
  by_contra hne
  have h1 := (hf a ha.2).2
  have h2 := (hf b hb.2).2
  rw [← hab] at h2
  have h3 := dist_triangle_right (a - x) (b - x) (f a)
  rw [dist_sub_right] at h3
  linarith [hsep a ha.1 b hb.1 hne]

/-- A separated set is relatively separated. -/
theorem IsSeparated.isRelativelySeparated {Λ : Set E} (h : IsSeparated Λ) :
    IsRelativelySeparated Λ := by
  obtain ⟨δ, hδ, hsep⟩ := h
  obtain ⟨N, hN⟩ := exists_encard_le_of_le_dist (E := E) hδ
  exact ⟨N, hN Λ hsep⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every set contains a separated subset which is a net of it. -/
theorem exists_separated_net (Λ : Set E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ' ⊆ Λ, (∀ a ∈ Λ', ∀ b ∈ Λ', a ≠ b → δ ≤ dist a b) ∧ ∀ a ∈ Λ, ∃ b ∈ Λ', dist a b < δ := by
  obtain ⟨M, hM⟩ := zorn_subset {S : Set E | S ⊆ Λ ∧ S.Pairwise fun a b ↦ δ ≤ dist a b}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun S hS ↦ (hc hS).1,
      (pairwise_sUnion hchain.directedOn).2 fun S hS ↦ (hc hS).2⟩,
      fun S hS ↦ subset_sUnion_of_mem hS⟩
  refine ⟨M, hM.prop.1, fun a ha b hb hab ↦ hM.prop.2 ha hb hab, fun a ha ↦ ?_⟩
  by_contra! hcon
  by_cases haM : a ∈ M
  · exact absurd ((dist_self a) ▸ hcon a haM) (not_le.2 hδ)
  have hins : insert a M ∈ {S : Set E | S ⊆ Λ ∧ S.Pairwise fun a b ↦ δ ≤ dist a b} :=
    ⟨insert_subset ha hM.prop.1, hM.prop.2.insert fun b hb _ ↦
      ⟨hcon b hb, dist_comm a b ▸ hcon b hb⟩⟩
  exact haM (hM.le_of_ge hins (subset_insert _ _) (mem_insert _ _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Weak limits do not change if the sets are moved by errors that tend to `0` on every ball. -/
theorem WeakConv.of_close {A B : ℕ → Set E} {Γ : Set E} (h : WeakConv A Γ)
    (hAB : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop,
      (∀ y ∈ B j, ‖y‖ < R → ∃ z ∈ A j, dist y z ≤ ε) ∧
      (∀ z ∈ A j, ‖z‖ < R → ∃ y ∈ B j, dist z y ≤ ε)) : WeakConv B Γ := by
  intro R ε hR hε
  filter_upwards [h (R + ε) (ε / 2) (by positivity) (half_pos hε),
    hAB (R + ε) (ε / 2) (by positivity) (half_pos hε)] with j hj hj'
  constructor
  · rintro a ⟨ha, haR⟩
    rw [mem_ball_zero_iff] at haR
    obtain ⟨z, hz, haz⟩ := mem_thickening_iff.1
      (hj.1 ⟨ha, mem_ball_zero_iff.2 (haR.trans (lt_add_of_pos_right R hε))⟩)
    have hzR : ‖z‖ < R + ε := by
      have := norm_le_norm_add_norm_sub a z
      rw [← dist_eq_norm] at this
      linarith
    obtain ⟨y, hy, hzy⟩ := hj'.2 z hz hzR
    exact mem_thickening_iff.2 ⟨y, hy, by linarith [dist_triangle a z y]⟩
  · rintro y ⟨hy, hyR⟩
    rw [mem_ball_zero_iff] at hyR
    obtain ⟨z, hz, hyz⟩ := hj'.1 y hy (hyR.trans (lt_add_of_pos_right R hε))
    have hzR : ‖z‖ < R + ε := by
      have := norm_le_norm_add_norm_sub y z
      rw [← dist_eq_norm] at this
      linarith
    obtain ⟨c, hc, hzc⟩ := mem_thickening_iff.1 (hj.2 ⟨hz, mem_ball_zero_iff.2 hzR⟩)
    exact mem_thickening_iff.2 ⟨c, hc, by linarith [dist_triangle y z c]⟩

/-- A relatively separated set has a bounded number of points in the balls of any fixed radius. -/
theorem IsRelativelySeparated.exists_encard_inter_closedBall_le {Λ : Set E}
    (h : IsRelativelySeparated Λ) (R : ℝ) :
    ∃ N : ℕ, ∀ x : E, (Λ ∩ closedBall x R).encard ≤ N := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨t, -, htf, hcov⟩ := (isCompact_closedBall (0 : E) R).finite_cover_balls one_pos
  refine ⟨htf.toFinset.card * M, fun x ↦ ?_⟩
  have hsub : Λ ∩ closedBall x R ⊆ ⋃ c ∈ htf.toFinset, Λ ∩ ball (x + c) 1 := by
    rintro a ⟨ha, haR⟩
    have : a - x ∈ closedBall (0 : E) R := by
      rwa [mem_closedBall_zero_iff, ← dist_eq_norm]
    obtain ⟨c, hc, hac⟩ := mem_iUnion₂.1 (hcov this)
    refine mem_iUnion₂.2 ⟨c, htf.mem_toFinset.2 hc, ha, ?_⟩
    rw [mem_ball, dist_eq_norm] at hac ⊢
    rwa [sub_add_eq_sub_sub]
  refine (encard_le_encard hsub).trans ((htf.toFinset.set_encard_biUnion_le _).trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun c _ ↦ hM (x + c)).trans_eq ?_
  rw [nsmul_eq_mul, Nat.cast_mul]

namespace IsLipschitzDeformation

variable {τ : ℕ → E → E} {Λ : Set E}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A deformation of a separated set is uniformly separated. -/
theorem exists_le_dist (h : IsLipschitzDeformation τ Λ) (hΛ : IsSeparated Λ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → δ ≤ dist (τ j a) (τ j b) := by
  obtain ⟨δ, hδ, hsep⟩ := hΛ
  obtain ⟨R', hR', hp⟩ := h.proper 1 one_pos
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), ?_⟩
  filter_upwards [hp, h.local_isometry R' (δ / 2) hR' (half_pos hδ)] with j hpj hlj a ha b hb hab
  rw [dist_eq_norm]
  by_cases h1 : ‖τ j a - τ j b‖ ≤ 1
  · have h2 := hlj a ha b hb (hpj a ha b hb h1)
    have h3 := norm_le_norm_add_norm_sub (τ j a - τ j b) (a - b)
    have h4 := hsep a ha b hb hab
    rw [dist_eq_norm] at h4
    exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (not_le.1 h1).le

/-- A deformation of a relatively separated set is uniformly relatively separated. -/
theorem exists_encard_le (h : IsLipschitzDeformation τ Λ) (hΛ : IsRelativelySeparated Λ) :
    ∃ N : ℕ, ∀ᶠ j in atTop, ∀ x, ((fun a ↦ τ j a) '' Λ ∩ ball x 1).encard ≤ N := by
  obtain ⟨R', -, hp⟩ := h.proper 2 two_pos
  obtain ⟨N, hN⟩ := hΛ.exists_encard_inter_closedBall_le R'
  refine ⟨N, ?_⟩
  filter_upwards [hp] with j hpj x
  have himg : (fun a ↦ τ j a) '' Λ ∩ ball x 1 = (fun a ↦ τ j a) '' (Λ ∩ {a | τ j a ∈ ball x 1}) :=
    (image_inter_preimage (fun a ↦ τ j a) Λ (ball x 1)).symm
  rw [himg]
  refine (encard_image_le _ _).trans ?_
  rcases (Λ ∩ {a | τ j a ∈ ball x 1}).eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
  · rw [he, encard_empty]
    exact zero_le
  refine (encard_le_encard fun a ha ↦ ?_).trans (hN a₀)
  refine ⟨ha.1, ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  refine hpj a ha.1 a₀ ha₀.1 ?_
  rw [← dist_eq_norm]
  have h1 : dist (τ j a) x < 1 := ha.2
  have h2 : dist (τ j a₀) x < 1 := ha₀.2
  linarith [dist_triangle_right (τ j a) (τ j a₀) x]

omit [FiniteDimensional ℝ E] in
/-- A deformation of a relatively dense set is uniformly relatively dense. -/
theorem exists_dist_lt (h : IsLipschitzDeformation τ Λ) (hΛ : IsRelativelyDense Λ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ x, ∃ a ∈ Λ, dist x (τ j a) < R := by
  obtain ⟨ρ, hρ, hdense⟩ := hΛ
  refine ⟨4 * ρ, by positivity, ?_⟩
  filter_upwards [h.local_isometry (3 * ρ) (ρ / 4) (by positivity) (by positivity)] with j hj x
  by_contra! hcon
  set S : Set ℝ := (fun a ↦ dist x (τ j a)) '' Λ
  have hne : S.Nonempty := by
    obtain ⟨a, ha, -⟩ := hdense 0
    exact ⟨_, mem_image_of_mem _ ha⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨a, -, rfl⟩; exact dist_nonneg⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) (show 0 < ρ / 4 by positivity))
  set w := x - τ j a with hw
  have hwn : 4 * ρ ≤ ‖w‖ := by rw [hw, ← dist_eq_norm]; exact hcon a ha
  have hwpos : 0 < ‖w‖ := lt_of_lt_of_le (by positivity) hwn
  set u : E := (2 * ρ / ‖w‖) • w with hu
  have hun : ‖u‖ = 2 * ρ := by
    rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hwpos.ne']
  have hwu : ‖w - u‖ = ‖w‖ - 2 * ρ := by
    have h1 : 2 * ρ / ‖w‖ ≤ 1 := (div_le_one hwpos).2 (by linarith)
    have h2 : w - u = (1 - 2 * ρ / ‖w‖) • w := by rw [sub_smul, one_smul]
    rw [h2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), sub_mul, one_mul,
      div_mul_cancel₀ _ hwpos.ne']
  obtain ⟨b, hb, hab⟩ := hdense (a + u)
  rw [dist_eq_norm] at hab
  have hab3 : ‖b - a‖ ≤ 3 * ρ := by
    have : b - a = u - (a + u - b) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have h1 := hj b hb a ha hab3
  have h2 : sInf S ≤ dist x (τ j b) := csInf_le hbdd (mem_image_of_mem _ hb)
  have h3 : x - τ j b = (w - u) + (a + u - b) - ((τ j b - τ j a) - (b - a)) := by
    rw [hw]; abel
  rw [dist_eq_norm, h3] at h2
  have h5 := (norm_sub_le ((w - u) + (a + u - b)) ((τ j b - τ j a) - (b - a))).trans
    (add_le_add_left (norm_add_le (w - u) (a + u - b)) _)
  have h6 : ‖w‖ < sInf S + ρ / 4 := by rw [hw, ← dist_eq_norm]; exact hlt
  linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The main step of **Lemma 3.5**: the translates of `τ_j(Λ)` by `τ_j(a_j)` and of `Λ` by `a_j`
have the same weak limits. -/
theorem weakConv_iff (h : IsLipschitzDeformation τ Λ) {k : ℕ → ℕ} (hk : StrictMono k) {a : ℕ → E}
    (ha : ∀ j, a j ∈ Λ) {Γ : Set E} :
    WeakConv (fun j ↦ (fun b ↦ τ (k j) b - τ (k j) (a j)) '' Λ) Γ ↔
      WeakConv (fun j ↦ (fun b ↦ b - a j) '' Λ) Γ := by
  have key : ∀ R ε : ℝ, 0 < R → 0 < ε → ∀ᶠ j in atTop,
      (∀ y ∈ (fun b ↦ τ (k j) b - τ (k j) (a j)) '' Λ, ‖y‖ < R →
        ∃ z ∈ (fun b ↦ b - a j) '' Λ, dist y z ≤ ε) ∧
      (∀ z ∈ (fun b ↦ b - a j) '' Λ, ‖z‖ < R →
        ∃ y ∈ (fun b ↦ τ (k j) b - τ (k j) (a j)) '' Λ, dist z y ≤ ε) := by
    intro R ε hR hε
    obtain ⟨R', -, hp⟩ := h.proper R hR
    filter_upwards [hk.tendsto_atTop.eventually hp, hk.tendsto_atTop.eventually
      (h.local_isometry (max R R') ε (lt_max_of_lt_left hR) hε)] with j hpj hlj
    constructor
    · rintro _ ⟨b, hb, rfl⟩ hy
      refine ⟨_, mem_image_of_mem _ hb, ?_⟩
      rw [dist_eq_norm]
      exact hlj b hb (a j) (ha j) ((hpj b hb (a j) (ha j) hy.le).trans (le_max_right _ _))
    · rintro _ ⟨b, hb, rfl⟩ hz
      refine ⟨_, mem_image_of_mem _ hb, ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact hlj b hb (a j) (ha j) (hz.le.trans (le_max_left _ _))
  exact ⟨fun hw ↦ hw.of_close fun R ε hR hε ↦ (key R ε hR hε).mono fun _ ↦ And.symm,
    fun hw ↦ hw.of_close key⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Lemma 3.5 (i).** -/
theorem isWeakLimitSet (h : IsLipschitzDeformation τ Λ) {a : ℕ → E} (ha : ∀ j, a j ∈ Λ)
    {Γ : Set E} (hΓ : WeakConv (fun j ↦ (fun b ↦ τ j b - τ j (a j)) '' Λ) Γ) :
    IsWeakLimitSet Λ Γ := by
  refine ⟨fun j ↦ -a j, ?_⟩
  simp only [← sub_eq_add_neg]
  exact (h.weakConv_iff strictMono_id ha).1 hΓ

/-- **Lemma 3.5 (ii).** -/
theorem isWeakLimitSet_of_isRelativelyDense (h : IsLipschitzDeformation τ Λ)
    (hΛ : IsRelativelyDense Λ) {x : ℕ → E} {Γ : Set E}
    (hΓ : WeakConv (fun j ↦ (fun b ↦ τ j b - x j) '' Λ) Γ) : IsWeakLimitSet Λ Γ := by
  classical
  obtain ⟨R, -, hR⟩ := h.exists_dist_lt hΛ
  obtain ⟨ρ, -, hdense⟩ := hΛ
  obtain ⟨a₀, ha₀, -⟩ := hdense 0
  have hch : ∀ j, ∃ a ∈ Λ, (∃ b ∈ Λ, dist (x j) (τ j b) < R) → dist (x j) (τ j a) < R := by
    intro j
    by_cases hj : ∃ b ∈ Λ, dist (x j) (τ j b) < R
    · obtain ⟨b, hb, hbR⟩ := hj
      exact ⟨b, hb, fun _ ↦ hbR⟩
    · exact ⟨a₀, ha₀, fun h ↦ absurd h hj⟩
  choose a ha haR using hch
  have hv : ∀ᶠ j in atTop, x j - τ j (a j) ∈ closedBall (0 : E) R := by
    filter_upwards [hR] with j hj
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact (haR j (hj (x j))).le
  obtain ⟨v₀, -, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : E) R).tendsto_subseq' hv.frequently
  have h1 := (hΓ.subseq hφ).add_tendsto hlim
  have himg : ∀ j, (fun c ↦ c + (x (φ j) - τ (φ j) (a (φ j)))) ''
        ((fun b ↦ τ (φ j) b - x (φ j)) '' Λ) =
      (fun b ↦ τ (φ j) b - τ (φ j) (a (φ j))) '' Λ := by
    intro j
    simp only [image_image, sub_add_sub_cancel]
  simp only [Function.comp_apply, himg] at h1
  have h2 := ((h.weakConv_iff hφ fun j ↦ ha (φ j)).1 h1).add_tendsto
    (v := fun _ ↦ -v₀) tendsto_const_nhds
  refine ⟨fun j ↦ -a (φ j) + -v₀, ?_⟩
  simpa only [image_image, add_neg_cancel, add_zero, image_id', sub_eq_add_neg, add_assoc] using h2

end IsLipschitzDeformation

end GaborDeformation.Loc
