# Referee 4: final state

State read: commit `5755ace`, with the uncommitted `README.md`, `fixed/` and `scratch/formalization.tpl.yaml`. Lean experiments: `scratch/rv4_a.lean`, `scratch/rv4_b.lean`. The paper was read as page images, pp. 389–424.

## Verdict

**Lean: accept.** I found no false, vacuous or unfaithful statement among the 42, and no hypothesis that hides a quoted result.
**Texts: accept after major 1 and major 2.** One "correction" of the paper is wrong: the printed definition of the Beurling densities is right. It is repeated in five places, among them the corrected paper.

## Blockers

None.

## Majors

**1. NOTEBOOK, Corrections 5 (Beurling densities, p. 391) accuses the paper of an error that does not exist.**
* "The minimum need not be attained" is false. `#(Λ ∩ B_R(z))` is a natural number or `∞`, so the infimum over `z` is attained (Lean: `rv4_a.lean`).
* "For a general set the limit is a lower limit" is false. The limit exists for every set. For all `z`, `R`, `L > 0`, Tonelli gives
  `|B_L| · inf_w #(Λ ∩ B_R(w)) ≤ ∫_{B_L(z)} #(Λ ∩ B_R(w)) dw ≤ |B_R| · #(Λ ∩ B_{L+R}(z))`
  (the inequality between the ends is proved in `rv4_b.lean`). Take the infimum over `z`, divide by `|B_L||B_R|` and let `L → ∞`: with `m(R) = inf_z #(Λ ∩ B_R(z))/|B_R|` we get `m(R) ≤ liminf_L m(L)` for every `R`, so the limit exists and is `sup_R m(R)`. In the same way `|B_R| · #(Λ ∩ B_{L-R}(z)) ≤ |B_L| · sup_w #(Λ ∩ B_R(w))` gives the limit for `D⁺`, which is `inf_R`. (The passage to the limit is by hand.)

The Lean definitions with `liminf` and `limsup` are correct: they are equal to the printed ones. Only the texts are wrong. Fix:
* `NOTEBOOK.md`: delete Corrections 5 and add to Clarifications: "**Beurling densities (p. 391).** The Lean definitions are `liminf_{R→∞} inf_z` and `limsup_{R→∞} sup_z`. They agree with the printed ones: the counts are integers or `∞`, so the minimum is attained, and the limits exist for every set, because `|B_L| inf_w #(Λ ∩ B_R(w)) ≤ |B_R| #(Λ ∩ B_{L+R}(z))` for all `z`. The equality is not formalized; it is not needed." If the entries are renumbered, change also the references in README (1, 2, 5, 9), `make_fixed.py` and `CHANGES.md`.
* `README.md`, "Statements": replace "The densities are `liminf inf` and `limsup sup` (NOTEBOOK 5)." by "The densities are written with `liminf` and `limsup`, which is equivalent to the printed definition."
* `scratch/formalization.tpl.yaml`, `fidelity.divergences`: delete "The densities are lower and upper limits of infima and suprema."
* `fixed/`: restore the printed text of the two places with tag 5 (p. 3 of the PDF), delete the two rows of `CHANGES.md`, rebuild both PDFs.
* `Defs.lean`, docstring of `lowerDensity`: replace the second sentence by "The limit inferior is a limit, and the infimum is attained, so this is the printed definition."

**2. `fixed/`: the second half of NOTEBOOK 13 is not in the corrected paper.** Remark 6.5 (p. 17) still has `sup_{z ∈ ℝ^{2d}}` and Remark 6.6 (p. 18) still has `sup_{y ∈ ℝ^{2d}}`, for maps of `ℝ^d`. Fix: in `deformation_gabor_fixed.tex`, line 1383, `\Rtdst` → `\Rdst`; line 1452, `\rdd` → `\Rdst`; two rows in `CHANGES.md` with tag 13. The notebook is right here.

## Minors

**3. README, "Statements", last item is not true for `L²`.** `IsGaborFrame` and `IsGaborRieszSequence` have both bounds. Only the `p`-frames, the `p`-Riesz sequences and (14), (15) are lower bounds. Text: "Frames and Riesz sequences in `L²` are stated with both bounds. The `p`-frame and `p`-Riesz properties, and (14) and (15), are stated as lower bounds; the upper bounds hold for all localized families, in particular for molecules, and are proved (`exists_lpNorm_modPairing_le`, `exists_modNorm_synthesis_le`)." The same deviation for (14), (15) is not in the NOTEBOOK: add it to Clarifications.

**4. NOTEBOOK 1: the counterexample needs `g ≠ 0`, and a discrete one is fairer.** (a) For `g = 0` the maps are not one-to-one; write "For `Λ = ℝ^{2d}`, `d ≥ 1`, `g ≠ 0`". The Lean theorem has this hypothesis. (b) Page 389 says "The index set `Λ` is a discrete subset of the phase space", so an author can answer that `ℝ^{2d}` is excluded. The theorem is false for discrete sets too. Add: "The hypothesis is necessary also for discrete closed sets: take `Λ = ⋃_{k ≥ 1} {z ∈ (δ/k)ℤ^{2d} : k-1 ≤ |z| < k}` with `δ` small. The weak limits are translates of `Λ`, with small holes, or dense sets, so the maps are one-to-one (proof of Corollary 5.3); `Λ` is not relatively separated, so `G(g,Λ)` is not a frame (Lemma 2.2). This example is not formalized."

**5. NOTEBOOK, first paragraph, is incomplete.** Entry 9 says that Proposition A.1 is false with the printed norm. Text: "One statement needs an additional hypothesis (Theorem 1.3), one definition has to be changed (the modulus of continuity (20), for Corollary 5.3), and in Proposition A.1 the norm of the envelope has to be taken with suprema."

**6. NOTEBOOK has no list of what is not formalized.** Proposed section: "**Not formalized.** The equivalence of the norm of `W(L^∞,L¹)` with a sum over cubes and the duality `W(C₀,L¹)* = W(M,L^∞)` (Section 2.3); the left invertibility of `C_{g,Λ}` on `M^p` (Section 2.5); the claim that `M¹` is the largest space of windows for Corollary 3.3; Remark 5.5 (ii). None of them is used." Related differences to record:
* Lemma 4.6 is stated for bounded `c`; the paper takes any `c_λ ∈ ℂ` (for unbounded `c` the measure is not in `W(M,L^∞)` and both sides are `∞`).
* Morrey's inequality is proved on balls of radius `1`, without the Hölder exponent, for continuous maps (`exists_enorm_sub_le_of_hasWeakDeriv`). It is enough for Lemma 6.4 and Remark 6.6.

**7. NOTEBOOK, "Lemma 6.7 (c). The proof is for a finite-dimensional normed space"** is out of date: `lemma6_7c` now omits `FiniteDimensional`. Write "for a normed space".

**8. `Sjostrand.lean`, Implementation notes: "The paper and the blueprint have the sharper constant `2 ^ n`".** The paper has no constant: p. 417 says `Φ^ε ≍ 1`. Write "The blueprint has the sharper constant `2 ^ n`".

**9. `Defs.lean`, module docstring, and README: "All the definitions that appear in the statements of the main theorems are here".** `annularMap` (Example 7.4) is in `Main.lean`. Add "except `annularMap` of Example 7.4, in `Main.lean`".

**10. `fixed/`, consequences of the corrections.** (a) p. 18, proof of Lemma 6.7 (b): `≲ Lδ^{-d}` uses (4), now with a maximum; write `≲ L max{1,δ^{-d}}`. (b) p. 29, A.3 (a): Proposition A.1 now asks for suprema, but the text does not say why they are finite; after "`Θ ∈ W(L^∞,L¹)(ℝ^{2d})` by Lemma 2.1" add "and `Θ` is continuous, so that suprema and essential suprema agree".

**11. README, table.** Remark 3.1 (`isMolecules_gabor`) and Remarks A.2 and A.4 (`propositionA_1_uniform`, `theorem3_2a_uniform`, `theorem3_2b_uniform`) deserve a place; only `propositionA_1_uniform` is there.

**12. README, "Building".** AnalysisToolkit is private, so the two commands do not work for a reader without access. Say so in one sentence.

**13. yaml, `msc2020`.** The paper has 42C15, 47B38, 81R30, 94A12. 42C40 and 46E35 are additions; delete them or keep them on purpose.

**14. Small misprints of the paper not in the notebook** (optional): p. 410, "for some `n ≥ n_0`" in the proof of the Claim must be `n ≥ n_1`; p. 422, Remark A.3, "Theorem A.1" is Proposition A.1.

## What was checked

* **Challenge against the paper**: every definition and all 42 statements, with the page images.
  - Parsing of `lemma4_5a` (Lean): `((⨆ n, rel (Λ n)) < ⊤) ∧ …`.
  - Hypotheses that the paper has and Lean does not: `g ≠ 0` in Lemmas 2.1 (a) and 5.6, relative separation in 6.4, 6.7 (c), 6.8. All are generalizations.
  - Hypotheses that Lean has and the paper does not: `Λ` relatively separated in 1.3, `1 ≤ d` in 1.2 and 7.4, bounded `c` in 4.6, suprema in A.1. The first is necessary; see 6 for 4.6.
* **Challenge against the source** (script): the 42 statements and 56 definitions have the same text as in `GaborDeformation/`. The last run of the comparator (`comparator/last_run.log`) ends with "Your solution is okay!"; I read the log and did not run it.
* **Changes since `scaffold-reviewed`** (`check_statements.py`): two changed statements, `reflect` and `exists_lpNorm_modPairing_le`.
  - The `omit` lines (4.1, 4.2, 4.5 (b), (c), 6.7 (a), (c), 6.8 (a)) only remove instances, so the theorems are more general. The new empty namespaces and `open` lines add nothing.
  - `reflect` without `Fintype`: same formula; the instance was not used.
  - `exists_lpNorm_modPairing_le` without `φ ≠ 0`: for `φ = 0` the pairing is `0` (Lean), so the statement is true and trivial there.
* **Quoted results.** Proved, and not hypotheses of any main theorem: density theorem (frames, Riesz), Wilson bases and `M^p ≅ ℓ^p`, duality of `M¹`, `M^∞`, `M⁰`, independence of the window, Lemma 2.1, Lemma 2.2 (a), closed range theorem on `ℓ¹`, Morrey. Axioms printed for nine more theorems outside the list of 42: the three standard ones.
* **NOTEBOOK**: entries 1–4 and 6–13 against the images. They are right, with the changes in 4 and 5 above. (12) and the covariance on p. 395 were computed again. All the Lean names exist and say what is claimed. The NOTEBOOK tags of the module docstrings are all in the notebook.
* **README**: all the names of the table are in the files given there. Versions and commits agree with the manifest.
* **Corrected paper**: the whole diff of the TeX, and images of pp. 1, 3, 4, 5, 7, 8, 12, 13, 17, 18, 23, 24, 29, 30. The other changes are right. No undefined reference.

## What was not checked

* The proofs in Lean, apart from the axioms. I did not rebuild the library from the start.
* The claim "no linter warning" of the yaml, the placeholders, the time and cost fields.
* The proof documents in `blueprint/`, except for the lines quoted here.
* The red-marked PDF, and the pages of the corrected paper not listed above (only their TeX diff).
* The discrete counterexample in 4 is by hand.
* The files copied from MR4019089 were not compared with their source.
