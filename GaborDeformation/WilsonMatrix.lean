/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import GaborDeformation.TimeFrequency.WeakStar
public import GaborDeformation.Wilson.Isomorphism
public import GaborDeformation.Sets
import GaborDeformation.ClosedRange

/-!
# The matrix of a Gabor system in a Wilson basis (Section 5)

Common tools of the proofs of Theorem 3.2 and of the two characterizations of Section 5.

## Main declarations

* `WilsonSystem φ`: a Wilson basis `(w_γ)` of the modulation spaces `M^p`, with the facts on its
  coefficients that are used later; `exists_wilsonSystem` says that there is one.
* `WilsonSystem.matrix` and `WilsonSystem.transposeMatrix`: the matrices `⟨π(a) g, w_γ⟩` and
  `⟨w_γ, π(a) g⟩`, `a ∈ Λ`, whose columns are bounded in `ℓ¹`.
* `exists_forall_preimage_of_lower_bound`: a lower bound of the transposed matrix on `ℓ^∞` gives
  solutions in `ℓ¹` with a uniform estimate.

The file starts with elementary facts on the norms of `ℓ^p` and `M^p`.
-/

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate SchwartzMap RealInnerProductSpace

@[expose] public noncomputable section

namespace GaborDeformation

variable {d : ℕ} {φ : 𝓢(Rd d, ℂ)}

/-! ## Norms of `ℓ^p` -/

/-- The norm of `ℓ^p` does not change under a change of phases. -/
theorem lpNorm_congr_norm {ι : Type*} (p : ℝ≥0∞) {c c' : ι → ℂ} (h : ∀ i, ‖c i‖ = ‖c' i‖) :
    lpNorm p c = lpNorm p c' := by
  have h' : ∀ i, ‖c i‖ₑ = ‖c' i‖ₑ := fun i ↦ by rw [← ofReal_norm, h, ofReal_norm]
  simp only [lpNorm, h']

/-- The norm of `ℓ^p` does not change under conjugation. -/
theorem lpNorm_conj {ι : Type*} (p : ℝ≥0∞) (c : ι → ℂ) :
    lpNorm p (fun i ↦ conj (c i)) = lpNorm p c :=
  lpNorm_congr_norm p fun i ↦ RCLike.norm_conj (c i)

/-- The norm of `ℓ^∞` is homogeneous. -/
theorem lpNorm_top_smul {ι : Type*} (t : ℂ) (c : ι → ℂ) :
    lpNorm ∞ (t • c) = ‖t‖ₑ * lpNorm ∞ c := by
  simp only [lpNorm_top_eq_iSup, Pi.smul_apply, smul_eq_mul, eNorm_mul, ENNReal.mul_iSup]

/-- The supremum of a sequence is at most its norm in `ℓ^p`. -/
theorem lpNorm_top_le {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (c : ι → ℂ) :
    lpNorm ∞ c ≤ lpNorm p c := by
  rw [lpNorm_top_eq_iSup]
  exact iSup_le fun i ↦ Loc.le_lpE hp (fun i ↦ ‖c i‖ₑ) i

/-- A term of a sequence is at most the supremum. -/
theorem enorm_le_lpNorm_top {ι : Type*} (c : ι → ℂ) (i : ι) : ‖c i‖ₑ ≤ lpNorm ∞ c := by
  rw [lpNorm_top_eq_iSup]
  exact le_iSup (fun i ↦ ‖c i‖ₑ) i

/-- The supremum of the moduli of a sequence is at most `M` if and only if every modulus is. -/
theorem lpNorm_top_le_iff {ι : Type*} {c : ι → ℂ} {M : ℝ≥0∞} :
    lpNorm ∞ c ≤ M ↔ ∀ i, ‖c i‖ₑ ≤ M := by
  rw [lpNorm_top_eq_iSup, iSup_le_iff]

/-- The indicator of a point has norm `1` in `ℓ¹`. -/
theorem lpNorm_one_single {ι : Type*} [DecidableEq ι] (i : ι) :
    lpNorm 1 (Pi.single i (1 : ℂ)) = 1 := by
  rw [lpNorm_one_eq_tsum, tsum_eq_single i fun j hj ↦ by simp [hj]]
  simp

/-! ## Constants -/

/-- From `a x ≤ b y` follows `(a / b) x ≤ y`. -/
theorem coe_div_mul_le {a b : ℝ≥0} (hb : 0 < b) {x y : ℝ≥0∞} (h : (a : ℝ≥0∞) * x ≤ b * y) :
    ((a / b : ℝ≥0) : ℝ≥0∞) * x ≤ y := by
  rw [ENNReal.coe_div hb.ne', ← ENNReal.mul_div_right_comm]
  exact ENNReal.div_le_of_le_mul' h

/-- If `ε x ≤ y` fails and `x` is finite, then after a normalization `x` becomes `1` and `y`
becomes at most `ε`. -/
theorem exists_enorm_mul_eq_one_and_le {x y ε : ℝ≥0∞} (hx : x ≠ ∞) (h : ¬ ε * x ≤ y) :
    ∃ t : ℂ, ‖t‖ₑ * x = 1 ∧ ‖t‖ₑ * y ≤ ε := by
  rw [not_le] at h
  have h0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  have ht : ‖((x.toReal⁻¹ : ℝ) : ℂ)‖ₑ = x⁻¹ := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
      (inv_nonneg.2 ENNReal.toReal_nonneg), ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos h0 hx), ENNReal.ofReal_toReal hx]
  refine ⟨(x.toReal⁻¹ : ℝ), by rw [ht, ENNReal.inv_mul_cancel h0 hx], ?_⟩
  rw [ht]
  refine (mul_le_mul_right h.le _).trans_eq ?_
  rw [mul_left_comm, ENNReal.inv_mul_cancel h0 hx, mul_one]

/-- If the transpose of a matrix with columns bounded in `ℓ¹` is bounded below on `ℓ^∞`, then the
matrix maps `ℓ¹` onto `ℓ¹`, with a bound for the norm of a preimage. -/
theorem exists_forall_preimage_of_lower_bound {I J : Type*} {T : I → J → ℂ} {M : ℝ≥0}
    (hM : ∀ j, ∑' i, ‖T i j‖ₑ ≤ M) {A : ℝ≥0∞} (hA : 0 < A) {C : ℝ≥0} (hC : 0 < C)
    (h : ∀ a : I → ℂ, lpNorm ∞ a < ∞ → A * lpNorm ∞ a ≤ C * lpNorm ∞ fun j ↦ ∑' i, T i j * a i) :
    ∃ K : ℝ≥0, ∀ b : I → ℂ, lpNorm 1 b < ∞ →
      ∃ c : J → ℂ, lpNorm 1 c ≤ K * lpNorm 1 b ∧ ∀ i, ∑' j, T i j * c j = b i := by
  obtain ⟨A', hA'0, hA'A⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hA
  have hδ : 0 < A' / C := div_pos (by exact_mod_cast hA'0) hC
  refine ⟨2 * (A' / C)⁻¹, fun b hb ↦ ?_⟩
  obtain ⟨c, hc, hcb⟩ := exists_preimage_of_lower_bound hM hδ
    (fun a ha ↦ coe_div_mul_le hC ((mul_le_mul_left hA'A.le _).trans (h a ha))) hb
  refine ⟨c, ?_, hcb⟩
  rwa [ENNReal.coe_mul, ENNReal.coe_inv hδ.ne', ENNReal.coe_ofNat]

/-! ## Time–frequency shifts and norms of `M^p` -/

/-- A time–frequency shift of a function that vanishes almost everywhere vanishes almost
everywhere. -/
theorem tfShift_ae_eq_zero {g : Rd d → ℂ} (hg : g =ᵐ[volume] 0) (z : Phase d) :
    tfShift z g =ᵐ[volume] 0 :=
  (tfShift_congr hg z).trans (Eventually.of_forall fun t ↦ by simp [tfShift])

/-- The norm of `V_g f` in `L^p` does not change under a time–frequency shift of `f`. -/
theorem eLpNorm_stft_tfShift (p : ℝ≥0∞) {g f : Rd d → ℂ} (hg : MemLp g 2) (hf : MemLp f 2)
    (z : Phase d) : eLpNorm (stft g (tfShift z f)) p = eLpNorm (stft g f) p := by
  have hc := continuous_stft hg hf
  have h : (fun w ↦ ‖stft g (tfShift z f) w‖) = (fun w ↦ ‖stft g f w‖) ∘ fun w ↦ w - z :=
    funext fun w ↦ norm_stft_tfShift _ _ _ _
  rw [← eLpNorm_norm _ (continuous_stft hg (memLp_tfShift hf z)).aestronglyMeasurable, h,
    eLpNorm_comp_measurePreserving hc.norm.aestronglyMeasurable
      (measurePreserving_sub_right volume z), eLpNorm_norm _ hc.aestronglyMeasurable]

/-- The norm in `M^p` of a distribution represented by `k` is the norm of `V_φ k` in `L^p`. -/
theorem IsRepresentedBy.modNorm_eq {f : 𝓢'(Rd d, ℂ)} {k : Rd d → ℂ} (hf : IsRepresentedBy f k)
    (p : ℝ≥0∞) : modNorm φ p f = eLpNorm (stft φ k) p := by
  have h : distStft φ f = stft φ k := funext hf.distStft_eq
  rw [modNorm, h]

/-- The spaces `M^p` increase with `p`. -/
theorem MemMod.of_le (hφ : φ ≠ 0) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {f : 𝓢'(Rd d, ℂ)}
    (hf : MemMod φ p f) : MemMod φ q f := by
  obtain ⟨C, hC⟩ := exists_modNorm_le_of_le hφ
  exact (hC p q hp hpq f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)

/-- The distribution `0` has norm `0`. -/
theorem modNorm_zero (p : ℝ≥0∞) : modNorm φ p (0 : 𝓢'(Rd d, ℂ)) = 0 := by
  have h : distStft φ (0 : 𝓢'(Rd d, ℂ)) = 0 := rfl
  rw [modNorm, h, eLpNorm_zero]

/-- A distribution with norm `0` is `0`. -/
theorem eq_zero_of_modNorm_eq_zero (hφ : φ ≠ 0) {p : ℝ≥0∞} (hp : p ≠ 0) {f : 𝓢'(Rd d, ℂ)}
    (hf : modNorm φ p f = 0) : f = 0 := by
  have h := (eLpNorm_eq_zero_iff hp).1 hf
  have h' : distStft φ f = 0 :=
    ((continuous_distStft φ f).ae_eq_iff_eq volume continuous_zero).1 h
  refine eq_of_distStft_eq hφ fun z ↦ ?_
  rw [h']
  simp [distStft]

/-- The norm of `M^p` is homogeneous. -/
theorem modNorm_smul (p : ℝ≥0∞) (c : ℂ) (f : 𝓢'(Rd d, ℂ)) :
    modNorm φ p (c • f) = ‖c‖ₑ * modNorm φ p f := by
  have h : distStft φ (c • f) = c • distStft φ f := funext fun z ↦ distStft_smul φ c f z
  rw [modNorm, h, eLpNorm_const_smul]
  rfl

/-- The pairing with `0`. -/
theorem modPairing_zero_left (h : Rd d → ℂ) : modPairing φ 0 h = 0 := by
  simp [modPairing, distStft]

/-- The pairing is subtractive in the distribution. -/
theorem modPairing_sub_left {f f' : 𝓢'(Rd d, ℂ)} (hf : MemMod φ ∞ f) (hf' : MemMod φ ∞ f')
    {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    MemMod φ ∞ (f - f') ∧ modPairing φ (f - f') h = modPairing φ f h - modPairing φ f' h := by
  have h1 : f - f' = f + (-1 : ℂ) • f' := by
    rw [sub_eq_add_neg]
    congr 1
    ext ψ
    simp
  have h2 : MemMod φ ∞ ((-1 : ℂ) • f') := by
    rw [MemMod, modNorm_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top hf'
  refine ⟨?_, ?_⟩
  · have h3 : distStft φ (f - f') = distStft φ f + distStft φ ((-1 : ℂ) • f') :=
      funext fun z ↦ by rw [h1, distStft_add]; rfl
    rw [MemMod, modNorm, h3]
    refine (eLpNorm_add_le le_top).trans_lt ?_
    exact ENNReal.add_lt_top.2 ⟨hf, h2⟩
  · rw [h1, modPairing_add_left hf h2 hh, modPairing_smul_left]
    ring

/-- There is a distribution of `M¹` and of `M^∞` that is not `0`. -/
theorem exists_memMod_ne_zero (hφ : φ ≠ 0) : ∃ f : 𝓢'(Rd d, ℂ),
    MemMod φ 1 f ∧ MemMod φ ∞ f ∧ f ≠ 0 := by
  have hφ1 := isFeichtinger_schwartz φ
  obtain ⟨f, hf⟩ := exists_isRepresentedBy hφ1.1
  have h1 : MemMod φ 1 f := (memMod_one_iff hφ f).2 ⟨φ, hφ1, hf⟩
  refine ⟨f, h1, h1.of_le hφ le_rfl le_top, fun h0 ↦ ?_⟩
  have h2 := hf.modNorm_two (φ := φ) hφ1.1
  rw [h0, modNorm_zero] at h2
  have h3 : eLpNorm φ 2 ≠ 0 := fun h ↦
    not_ae_eq_zero_of_ne_zero hφ ((eLpNorm_eq_zero_iff two_ne_zero).1 h)
  exact mul_ne_zero h3 h3 h2.symm

/-! ## Gabor systems with relatively separated points -/

/-- A Gabor system on a relatively separated set is a localized family. -/
theorem exists_isLocalizedFamily_of_isRelativelySeparated (φ : 𝓢(Rd d, ℂ)) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    ∃ (Φ : Phase d → ℝ≥0∞) (N : ℕ), IsLocalizedFamily φ Φ N
      (fun (_ : Unit) (a : Λ) ↦ (a : Phase d)) fun a ↦ tfShift (a : Phase d) g := by
  obtain ⟨Φ, -, h⟩ := exists_isLocalizedFamily_gabor φ hg
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
  refine ⟨Φ, N, h _ N (Loc.isRelSep_coe fun x ↦ ?_)⟩
  rw [hN]
  exact le_iSup (fun x : Phase d ↦ (Λ ∩ ball x 1).encard) x

/-- The function `x ↦ ⟨π(x) g, π(y) g⟩` is a test function, Lemma 2.1 (a). -/
theorem isAmalgamTest_conj_stft {g : Rd d → ℂ} (hg : IsFeichtinger g) (y : Phase d) :
    IsAmalgamTest fun x ↦ conj (stft g (tfShift y g) x) := by
  have hF := lemma2_1a hg (hg.tfShift y)
  have hc : Continuous fun x ↦ conj (stft g (tfShift y g) x) :=
    Complex.continuous_conj.comp hF.1
  refine ⟨hc, lt_of_le_of_lt (le_of_eq (lintegral_congr fun x ↦ ?_)) hF.2⟩
  exact eLpNorm_congr_norm_ae hc.aestronglyMeasurable hF.1.aestronglyMeasurable
    (ae_of_all _ fun y ↦ RCLike.norm_conj _)

/-- The synthesis of bounded coefficients is in `M^∞`. -/
theorem memMod_synthesisOp (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞) :
    MemMod φ ∞ (synthesisOp g Λ c) := by
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  obtain ⟨C, hC⟩ := exists_modNorm_synthesis_le hφ hF.norm_lt_top N Unit
  exact (hC hF ∞ le_top c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)

/-- The pairing of a synthesis of the Gabor system with a time–frequency shift of the window. -/
theorem modPairing_synthesisOp_tfShift (hφ : φ ≠ 0) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ} (hc : lpNorm ∞ c < ∞)
    (y : Phase d) : modPairing φ (synthesisOp g Λ c) (tfShift y g) =
      ∑' a : Λ, c a * conj (stft g (tfShift y g) a) := by
  obtain ⟨Φ, M, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  change modPairing φ (synthesis _ c) _ = _
  rw [← (hF.hasSum_modPairing hφ hc (hg.tfShift y)).tsum_eq]
  refine tsum_congr fun a ↦ ?_
  congr 1
  rw [stft, ← integral_conj]
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

/-! ## The Wilson basis -/

/-- A Wilson basis together with the facts on its coefficients that are used in Section 5. -/
structure WilsonSystem (φ : 𝓢(Rd d, ℂ)) where
  /-- The index set. -/
  Γ : Set (Phase d)
  /-- The basis. -/
  w : Γ → Rd d → ℂ
  /-- The constant of the norm equivalence. -/
  C : ℝ≥0
  C_pos : 0 < C
  isFeichtinger : ∀ γ, IsFeichtinger (w γ)
  synthesis_coeff : ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
    synthesis w (fun γ ↦ modPairing φ f (w γ)) = f
  synth : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ c : Γ → ℂ, lpNorm p c < ∞ →
    MemMod φ p (synthesis w c) ∧ MemMod φ ∞ (synthesis w c) ∧
      ∀ γ, modPairing φ (synthesis w c) (w γ) = c γ
  equiv : ∀ p : ℝ≥0∞, 1 ≤ p → ∀ f : 𝓢'(Rd d, ℂ), MemMod φ ∞ f →
    lpNorm p (fun γ ↦ modPairing φ f (w γ)) ≤ C * modNorm φ p f ∧
      modNorm φ p f ≤ C * lpNorm p fun γ ↦ modPairing φ f (w γ)
  hasSum : ∀ c : Γ → ℂ, lpNorm ∞ c < ∞ → ∀ h : Rd d → ℂ, IsFeichtinger h →
    HasSum (fun γ ↦ c γ * ∫ t, w γ t * conj (h t)) (modPairing φ (synthesis w c) h)

/-- There is a Wilson system. Its functions are a localized family, concentrated around the
reflections of the points of the index set. -/
theorem exists_wilsonSystem (hφ : φ ≠ 0) :
    ∃ (W : WilsonSystem φ) (ΦW : Phase d → ℝ≥0∞) (NW : ℕ), IsLocalizedFamily φ ΦW NW
      (fun (σ : Fin d → ℤˣ) (γ : W.Γ) ↦ reflectFreq σ (γ : Phase d)) W.w := by
  obtain ⟨g, Γ, w, hw⟩ := exists_isWilsonBasis d
  obtain ⟨ΦW, NW, hloc⟩ := hw.exists_isLocalizedFamily φ
  obtain ⟨C₁, hC₁, heq⟩ := hw.exists_norm_equiv hφ
  obtain ⟨C₂, hsyn⟩ := exists_modNorm_synthesis_le hφ hloc.norm_lt_top NW (Fin d → ℤˣ)
  refine ⟨⟨Γ, w, C₁, hC₁, hloc.isFeichtinger hφ, fun f hf ↦ hw.synthesis_coeff hφ hf,
    fun p hp c hc ↦ ?_, heq, fun c hc h hh ↦ hloc.hasSum_modPairing hφ hc hh⟩, ΦW, NW, hloc⟩
  have h1 : MemMod φ p (synthesis w c) :=
    (hsyn hloc p hp c hc).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hc)
  exact ⟨h1, h1.of_le hφ hp le_top, hw.coeff_synthesis hφ (Loc.lpE_lt_top_of_le hp le_top hc)⟩

/-- Wilson systems exist. -/
theorem nonempty_wilsonSystem (hφ : φ ≠ 0) : Nonempty (WilsonSystem φ) :=
  let ⟨W, _⟩ := exists_wilsonSystem hφ
  ⟨W⟩

namespace WilsonSystem

/-- The matrix `⟨π(a) g, w_γ⟩`. -/
def matrix (W : WilsonSystem φ) (g : Rd d → ℂ) (Λ : Set (Phase d)) (γ : W.Γ) (a : Λ) : ℂ :=
  ∫ t, tfShift (a : Phase d) g t * conj (W.w γ t)

/-- The columns of the matrix are bounded in `ℓ¹`. -/
theorem exists_tsum_matrix_le (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) (Λ : Set (Phase d)) :
    ∃ M : ℝ≥0, ∀ a : Λ, ∑' γ, ‖W.matrix g Λ γ a‖ₑ ≤ M := by
  have hfin : eLpNorm (stft φ g) 1 < ∞ :=
    (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hg.1).1 hg)).eLpNorm_lt_top
  refine ⟨W.C * (eLpNorm (stft φ g) 1).toNNReal, fun a ↦ ?_⟩
  have ha := hg.tfShift (a : Phase d)
  obtain ⟨f, hf⟩ := exists_isRepresentedBy ha.1
  have hnorm : modNorm φ 1 f = eLpNorm (stft φ g) 1 := by
    rw [hf.modNorm_eq, eLpNorm_stft_tfShift 1 (isFeichtinger_schwartz φ).1 hg.1]
  have h1 : MemMod φ 1 f := by rw [MemMod, hnorm]; exact hfin
  have hinf : MemMod φ ∞ f := h1.of_le hφ le_rfl le_top
  have h2 := (W.equiv 1 le_rfl f hinf).1
  rw [hnorm, lpNorm_one_eq_tsum] at h2
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hfin.ne]
  have h3 : ∀ γ, ‖W.matrix g Λ γ a‖ₑ = ‖modPairing φ f (W.w γ)‖ₑ := fun γ ↦ by
    rw [hf.modPairing_eq hφ ha.1 (W.isFeichtinger γ).1]
    rfl
  exact le_of_eq_of_le (tsum_congr h3) h2

/-- The transpose of the matrix: `conj ⟨u, π(a) g⟩ = ∑ A_{γa} b_γ` for
`u = ∑ conj (b_γ) w_γ`. -/
theorem tsum_matrix_mul (W : WilsonSystem φ) {g : Rd d → ℂ} (hg : IsFeichtinger g)
    (Λ : Set (Phase d)) {b : W.Γ → ℂ} (hb : lpNorm ∞ b < ∞) (a : Λ) :
    ∑' γ, W.matrix g Λ γ a * b γ =
      conj (modPairing φ (synthesis W.w fun γ ↦ conj (b γ)) (tfShift (a : Phase d) g)) := by
  have hb' : lpNorm ∞ (fun γ ↦ conj (b γ)) < ∞ := by rwa [lpNorm_conj]
  have h := (W.hasSum _ hb' _ (hg.tfShift (a : Phase d))).map (starRingEnd ℂ)
    Complex.continuous_conj
  rw [← h.tsum_eq]
  refine tsum_congr fun γ ↦ ?_
  simp only [Function.comp_apply, map_mul, RCLike.conj_conj, ← integral_conj, matrix]
  rw [mul_comm]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

/-- The Wilson coefficients of a synthesis of the Gabor system are given by the matrix. -/
theorem coeff_synthesisOp (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {c : Λ → ℂ}
    (hc : lpNorm ∞ c < ∞) :
    MemMod φ ∞ (synthesisOp g Λ c) ∧
      ∀ γ, modPairing φ (synthesisOp g Λ c) (W.w γ) = ∑' a, W.matrix g Λ γ a * c a := by
  obtain ⟨Φ, N, hF⟩ := exists_isLocalizedFamily_of_isRelativelySeparated φ hg hΛ
  refine ⟨memMod_synthesisOp hφ hg hΛ hc, fun γ ↦ ?_⟩
  change modPairing φ (synthesis _ c) _ = _
  rw [← (hF.hasSum_modPairing hφ hc (W.isFeichtinger γ)).tsum_eq]
  exact tsum_congr fun a ↦ mul_comm _ _

/-- The matrix `⟨w_γ, π(a) g⟩`, with the rows indexed by `Λ`. -/
def transposeMatrix (W : WilsonSystem φ) (g : Rd d → ℂ) (Λ : Set (Phase d)) (a : Λ) (γ : W.Γ) :
    ℂ :=
  ∫ t, W.w γ t * conj (tfShift (a : Phase d) g t)

/-- `⟨∑ e_γ w_γ, h⟩ = ∑ ⟨w_γ, h⟩ e_γ`. -/
theorem modPairing_synthesis_eq_tsum (W : WilsonSystem φ) {e : W.Γ → ℂ} (he : lpNorm ∞ e < ∞)
    {h : Rd d → ℂ} (hh : IsFeichtinger h) :
    modPairing φ (synthesis W.w e) h = ∑' γ, (∫ t, W.w γ t * conj (h t)) * e γ := by
  rw [← (W.hasSum e he h hh).tsum_eq]
  exact tsum_congr fun γ ↦ mul_comm _ _

/-- The columns of `⟨w_γ, π(a) g⟩`, as functions of `a`, are bounded in `ℓ¹`. -/
theorem exists_tsum_transpose_le (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) :
    ∃ M : ℝ≥0, ∀ γ : W.Γ, ∑' a, ‖W.transposeMatrix g Λ a γ‖ₑ ≤ M := by
  classical
  obtain ⟨C, hC⟩ := exists_lpNorm_analysisOp_le (d := d) hφ
  have hfin : eLpNorm (stft φ g) 1 < ∞ :=
    (memLp_one_iff_integrable.2 ((isFeichtinger_iff hφ hg.1).1 hg)).eLpNorm_lt_top
  have hrel : (rel Λ : ℝ≥0∞) < ∞ := by
    obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hΛ.ne
    rw [← hN]
    exact ENNReal.natCast_lt_top N
  set B : ℝ≥0∞ := C * rel Λ * eLpNorm (stft φ g) 1 * W.C with hB
  have hBtop : B ≠ ∞ := (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
    ENNReal.coe_lt_top hrel) hfin) ENNReal.coe_lt_top).ne
  refine ⟨B.toNNReal, fun γ ↦ ?_⟩
  set e : W.Γ → ℂ := Pi.single γ 1 with he
  have he1 : lpNorm 1 e = 1 := lpNorm_one_single γ
  obtain ⟨-, hfinf, hfc⟩ := W.synth 1 le_rfl e (he1.trans_lt ENNReal.one_lt_top)
  set f := synthesis W.w e with hf
  have hfnorm : modNorm φ 1 f ≤ W.C := by
    have h1 := (W.equiv 1 le_rfl f hfinf).2
    rwa [funext hfc, he1, mul_one] at h1
  have heinf : lpNorm ∞ e < ∞ :=
    (lpNorm_top_le le_rfl e).trans_lt (he1.trans_lt ENNReal.one_lt_top)
  have hval : ∀ a : Λ, analysisOp φ g Λ f a = W.transposeMatrix g Λ a γ := fun a ↦ by
    change modPairing φ f (tfShift (a : Phase d) g) = _
    rw [hf, W.modPairing_synthesis_eq_tsum heinf (hg.tfShift _), tsum_eq_single γ]
    · simp [he, transposeMatrix]
    · intro b hb
      simp [he, hb]
  have h2 := hC g 1 Λ f hg le_rfl hΛ
  rw [funext hval] at h2
  rw [ENNReal.coe_toNNReal hBtop, hB]
  rw [lpNorm_one_eq_tsum] at h2
  exact h2.trans (mul_le_mul_right hfnorm _)

/-- The transpose of `⟨w_γ, π(a) g⟩` is the conjugate of the Wilson coefficients of the synthesis
of the conjugate sequence. -/
theorem tsum_transpose_mul (W : WilsonSystem φ) (hφ : φ ≠ 0) {g : Rd d → ℂ}
    (hg : IsFeichtinger g) {Λ : Set (Phase d)} (hΛ : IsRelativelySeparated Λ) {b : Λ → ℂ}
    (hb : lpNorm ∞ b < ∞) (γ : W.Γ) :
    ∑' a, W.transposeMatrix g Λ a γ * b a =
      conj (modPairing φ (synthesisOp g Λ fun a ↦ conj (b a)) (W.w γ)) := by
  have hb' : lpNorm ∞ (fun a ↦ conj (b a)) < ∞ := by rwa [lpNorm_conj]
  rw [(W.coeff_synthesisOp hφ hg hΛ hb').2, Complex.conj_tsum]
  refine tsum_congr fun a ↦ ?_
  simp only [map_mul, RCLike.conj_conj, ← integral_conj, matrix, transposeMatrix]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [mul_comm])

end WilsonSystem

end GaborDeformation
