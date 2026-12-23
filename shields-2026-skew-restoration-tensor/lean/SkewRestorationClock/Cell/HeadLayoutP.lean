/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/HeadLayoutP.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CoveredHeadP
import SkewRestorationClock.Cell.FirstHeadDirectSweep
import SkewRestorationClock.Cell.B20RotFree
import SkewRestorationClock.Cell.N20bUnique
import SkewRestorationClock.Grid.ThinInclInstances

/-!
# The layout of the internal heads at the cell pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and «Admitting a mark on a single copy» (`prop:admission`): every internal head
is covered by a large component or is free.

`HeadLayoutPAt n χ p PH` is the conclusion of `NonribbonHeadLayoutP` (`Grid/CoveredHeadRepair`) at
one chart `χ`, one pitch `p` and one mate profile `PH` (with `H = PH.cells`): a family `large` of
intervals `[a, a + l]`, every head of which is `CoveredHeadAtP`, and `FirstHeadBetween` at every
internal head outside all intervals.

Instances, `n` arbitrary, `E = pairMark.E`, `p = 3`, `w = 2`, outer span `6` (heads `1, …, 5`):

* the chart `b20ChartP` (the thin heads are `1` and `5`) with `b20Mate` (interval `[3, 4]`; free
  `1, 2, 5`), `b20Partner` (`[2, 3]`; free `1, 4, 5`), `b20Mate.rotate` (`[2, 3]`; free `1, 4, 5`),
  `b20Partner.rotate` (`[3, 4]`; free `1, 2, 5`);
* the chart `(srcOuter, pairMark)` with `pairMate` (intervals `[2, 3]`, `[4, 5]`; free `1`) and
  `pairSrc` (`[1, 2]`, `[3, 4]`; free `5`).

Every free head is decided by `FirstHeadDirectSweep` (and `fhb_*` for the half-turns here); every
covered head is `coveredHeadAtP_of_component_one` at a cell component.  No head is left over.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell SkewRestorationClock.Strip

theorem b20R_f_mate_schur : cellSchur (compProfile b20MateR_comp).cells = pairF := by
  rw [cellSchur_cells]; exact b20R_f_mate

theorem b20R_f_partner_schur : cellSchur (compProfile b20PartnerR_comp).cells = pairF := by
  rw [cellSchur_cells]; exact b20R_f_partner

theorem pairSrc_f1_schur : cellSchur (compProfile pairSrc_comp1).cells = pairF := by
  rw [cellSchur_cells]; exact pairSrc_f1

theorem pairSrc_f2_schur : cellSchur (compProfile pairSrc_comp2).cells = pairF := by
  rw [cellSchur_cells]; exact pairSrc_f2

/-- **`NonribbonHeadLayoutP` at one chart and one mate profile** (`H = PH.cells`). -/
def HeadLayoutPAt (n : ℕ) (χ : Chart) (p : ℕ) {r : ℕ} (PH : Profile (r + 1)) : Prop :=
  ∃ large : ℕ → ℕ → Prop,
    (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l →
      CoveredHeadAtP n χ.ω.E PH.cells p χ.ω.width j) ∧
    ∀ j, 1 ≤ j → j < span χ.D → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
        (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1)
        (hbm : span χ.D * p + χ.ω.width = Prof.span PH),
        FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH)) (j * p) (span χ.D * p) χ.ω.width hbm hw0 hws

theorem fhb_conv {m : ℕ} {C I : Finset (Fin (m + 1))} {a b w a' b' w' : ℕ} (ha : a = a')
    (hb : b = b') (hw : w = w') {hbm : b + w = m} {hw0 : 0 + (w + 1) ≤ m + 1}
    {hws : a + (w + 1) ≤ m + 1} {hbm' : b' + w' = m} {hw0' : 0 + (w' + 1) ≤ m + 1}
    {hws' : a' + (w' + 1) ≤ m + 1} (h : FirstHeadBetween C I a' b' w' hbm' hw0' hws') :
    FirstHeadBetween C I a b w hbm hw0 hws := by
  subst ha hb hw; exact h

theorem b20ChartP_width' : b20ChartP.ω.width = 2 := pairMark_width

theorem b20ChartP_span' : span b20ChartP.D = 6 := b20OuterP_span

/-- The chart of the source of the `N = 20` pair. -/
def pairChart : Chart := ⟨srcOuter, pairMark⟩

theorem pairChart_width : pairChart.ω.width = 2 := pairMark_width

theorem pairChart_span : span pairChart.D = 6 := srcOuter_span

/-- The end windows and the support inclusion of the component `[6, 11]` of `b20MateR`. -/
theorem b20MateR_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20MateR.cells (6 + k) = wordX b20MateR.cells k ∧
        wordY b20MateR.cells (6 + k) = wordY b20MateR.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20MateR.cells (11 - k) = wordX b20MateR.cells (20 - k) ∧
        wordY b20MateR.cells (11 - k) = wordY b20MateR.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX b20MateR.cells) (wordY b20MateR.cells) ℓ (6 + (3 + r)) = 1 →
        support (wordX b20MateR.cells) (wordY b20MateR.cells) ℓ (6 + r) = 1) := by
  have hs : Prof.span b20MateR = 20 := b20MateR_span
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, b20MateR_rows,
        b20MateR_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, b20MateR_rows,
        b20MateR_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, wordX_flag, wordY_flag, b20MateR_rows,
        b20MateR_cols] <;> decide

/-- The end windows and the support inclusion of the component `[9, 14]` of `b20PartnerR`. -/
theorem b20PartnerR_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20PartnerR.cells (9 + k) = wordX b20PartnerR.cells k ∧
        wordY b20PartnerR.cells (9 + k) = wordY b20PartnerR.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20PartnerR.cells (14 - k) = wordX b20PartnerR.cells (20 - k) ∧
        wordY b20PartnerR.cells (14 - k) = wordY b20PartnerR.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX b20PartnerR.cells) (wordY b20PartnerR.cells) ℓ (9 + (3 + r)) = 1 →
        support (wordX b20PartnerR.cells) (wordY b20PartnerR.cells) ℓ (9 + r) = 1) := by
  have hs : Prof.span b20PartnerR = 20 := b20PartnerR_span
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, b20PartnerR_rows,
        b20PartnerR_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, b20PartnerR_rows,
        b20PartnerR_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, wordX_flag, wordY_flag, b20PartnerR_rows,
        b20PartnerR_cols] <;> decide

/-- The end windows and the support inclusion of the component `[3, 8]` of `pairSrc`. -/
theorem pairSrc1_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairSrc.cells (3 + k) = wordX pairSrc.cells k ∧
        wordY pairSrc.cells (3 + k) = wordY pairSrc.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairSrc.cells (8 - k) = wordX pairSrc.cells (20 - k) ∧
        wordY pairSrc.cells (8 - k) = wordY pairSrc.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX pairSrc.cells) (wordY pairSrc.cells) ℓ (3 + (3 + r)) = 1 →
        support (wordX pairSrc.cells) (wordY pairSrc.cells) ℓ (3 + r) = 1) := by
  have hs : Prof.span pairSrc = 20 := pairSrc_span
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, pairSrc_rows,
        pairSrc_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, pairSrc_rows,
        pairSrc_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, wordX_flag, wordY_flag, pairSrc_rows,
        pairSrc_cols] <;> decide

/-- The end windows and the support inclusion of the component `[9, 14]` of `pairSrc`. -/
theorem pairSrc2_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairSrc.cells (9 + k) = wordX pairSrc.cells k ∧
        wordY pairSrc.cells (9 + k) = wordY pairSrc.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairSrc.cells (14 - k) = wordX pairSrc.cells (20 - k) ∧
        wordY pairSrc.cells (14 - k) = wordY pairSrc.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX pairSrc.cells) (wordY pairSrc.cells) ℓ (9 + (3 + r)) = 1 →
        support (wordX pairSrc.cells) (wordY pairSrc.cells) ℓ (9 + r) = 1) := by
  have hs : Prof.span pairSrc = 20 := pairSrc_span
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, pairSrc_rows,
        pairSrc_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag, pairSrc_rows,
        pairSrc_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, wordX_flag, wordY_flag, pairSrc_rows,
        pairSrc_cols] <;> decide

/-- `CoveredHeadAtP` at the heads 2, 3 of `b20MateR`: the component `[6, 11]`. -/
theorem b20MateR_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ 3) :
    CoveredHeadAtP n pairMark.E b20MateR.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := b20MateR_words_checks
  exact coveredHeadAtP_of_component_one b20MateR (a := 2) (p := 3) (w := 2) (b := 11) n
    b20MateR_comp (by norm_num) (by rw [b20MateR_span]; omega)
    (b20R_f_mate_schur.trans cellSchur_pairMark_E.symm) hF
    (by rw [b20MateR_span]; exact hL) hT h1 h2

/-- `CoveredHeadAtP` at the heads 3, 4 of `b20PartnerR`: the component `[9, 14]`. -/
theorem b20PartnerR_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 3 ≤ j) (h2 : j ≤ 4) :
    CoveredHeadAtP n pairMark.E b20PartnerR.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := b20PartnerR_words_checks
  exact coveredHeadAtP_of_component_one b20PartnerR (a := 3) (p := 3) (w := 2) (b := 14) n
    b20PartnerR_comp (by norm_num) (by rw [b20PartnerR_span]; omega)
    (b20R_f_partner_schur.trans cellSchur_pairMark_E.symm) hF
    (by rw [b20PartnerR_span]; exact hL) hT h1 h2

/-- `CoveredHeadAtP` at the heads 1, 2 of `pairSrc`: the component `[3, 8]`. -/
theorem pairSrc1_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 2) :
    CoveredHeadAtP n pairMark.E pairSrc.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := pairSrc1_words_checks
  exact coveredHeadAtP_of_component_one pairSrc (a := 1) (p := 3) (w := 2) (b := 8) n
    pairSrc_comp1 (by norm_num) (by rw [pairSrc_span]; omega)
    (pairSrc_f1_schur.trans cellSchur_pairMark_E.symm) hF
    (by rw [pairSrc_span]; exact hL) hT h1 h2

/-- `CoveredHeadAtP` at the heads 3, 4 of `pairSrc`: the component `[9, 14]`. -/
theorem pairSrc2_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 3 ≤ j) (h2 : j ≤ 4) :
    CoveredHeadAtP n pairMark.E pairSrc.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := pairSrc2_words_checks
  exact coveredHeadAtP_of_component_one pairSrc (a := 3) (p := 3) (w := 2) (b := 14) n
    pairSrc_comp2 (by norm_num) (by rw [pairSrc_span]; omega)
    (pairSrc_f2_schur.trans cellSchur_pairMark_E.symm) hF
    (by rw [pairSrc_span]; exact hL) hT h1 h2

theorem fhb_b20MateR_3 :
    FirstHeadBetween (selC b20MateR) (selI b20MateR) 3 18 2 (by rw [b20MateR_span])
      (by rw [b20MateR_span]; omega)
      (by rw [b20MateR_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_b20MateR_12 :
    FirstHeadBetween (selC b20MateR) (selI b20MateR) 12 18 2 (by rw [b20MateR_span])
      (by rw [b20MateR_span]; omega)
      (by rw [b20MateR_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_b20MateR_15 :
    FirstHeadBetween (selC b20MateR) (selI b20MateR) 15 18 2 (by rw [b20MateR_span])
      (by rw [b20MateR_span]; omega)
      (by rw [b20MateR_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_b20PartnerR_3 :
    FirstHeadBetween (selC b20PartnerR) (selI b20PartnerR) 3 18 2 (by rw [b20PartnerR_span])
      (by rw [b20PartnerR_span]; omega)
      (by rw [b20PartnerR_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_b20PartnerR_6 :
    FirstHeadBetween (selC b20PartnerR) (selI b20PartnerR) 6 18 2 (by rw [b20PartnerR_span])
      (by rw [b20PartnerR_span]; omega)
      (by rw [b20PartnerR_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem fhb_b20PartnerR_15 :
    FirstHeadBetween (selC b20PartnerR) (selI b20PartnerR) 15 18 2 (by rw [b20PartnerR_span])
      (by rw [b20PartnerR_span]; omega)
      (by rw [b20PartnerR_span]; omega) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem b20Mate_headLayoutP (n : ℕ) : HeadLayoutPAt n b20ChartP 3 b20Mate := by
  have hw : (b20ChartP).ω.width = 2 := b20ChartP_width'
  have hsD : span (b20ChartP).D = 6 := b20ChartP_span'
  refine ⟨fun a l => a = 3 ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ j h1 h2
    rw [hw]
    exact b20Mate_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 1 ∨ j = 2 ∨ j = 5 := by
      by_contra hcon
      exact hfree 3 1 ⟨rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl | rfl | rfl
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20Mate_3
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20Mate_6
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20Mate_15

theorem b20Partner_headLayoutP (n : ℕ) : HeadLayoutPAt n b20ChartP 3 b20Partner := by
  have hw : (b20ChartP).ω.width = 2 := b20ChartP_width'
  have hsD : span (b20ChartP).D = 6 := b20ChartP_span'
  refine ⟨fun a l => a = 2 ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ j h1 h2
    rw [hw]
    exact b20Partner_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 1 ∨ j = 4 ∨ j = 5 := by
      by_contra hcon
      exact hfree 2 1 ⟨rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl | rfl | rfl
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20Partner_3
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20Partner_12
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20Partner_15

theorem b20MateR_headLayoutP (n : ℕ) : HeadLayoutPAt n b20ChartP 3 b20MateR := by
  have hw : (b20ChartP).ω.width = 2 := b20ChartP_width'
  have hsD : span (b20ChartP).D = 6 := b20ChartP_span'
  refine ⟨fun a l => a = 2 ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ j h1 h2
    rw [hw]
    exact b20MateR_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 1 ∨ j = 4 ∨ j = 5 := by
      by_contra hcon
      exact hfree 2 1 ⟨rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl | rfl | rfl
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20MateR_3
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20MateR_12
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20MateR_15

theorem b20PartnerR_headLayoutP (n : ℕ) : HeadLayoutPAt n b20ChartP 3 b20PartnerR := by
  have hw : (b20ChartP).ω.width = 2 := b20ChartP_width'
  have hsD : span (b20ChartP).D = 6 := b20ChartP_span'
  refine ⟨fun a l => a = 3 ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ j h1 h2
    rw [hw]
    exact b20PartnerR_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 1 ∨ j = 2 ∨ j = 5 := by
      by_contra hcon
      exact hfree 3 1 ⟨rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl | rfl | rfl
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20PartnerR_3
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20PartnerR_6
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_b20PartnerR_15

theorem pairMate_headLayoutP (n : ℕ) : HeadLayoutPAt n pairChart 3 pairMate := by
  have hw : (pairChart).ω.width = 2 := pairChart_width
  have hsD : span (pairChart).D = 6 := pairChart_span
  refine ⟨fun a l => (a = 2 ∨ a = 4) ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha, rfl⟩ j h1 h2
    rw [hw]
    rcases ha with rfl | rfl
    · exact pairMate_coveredHeadAtP_two n h1 h2
    · exact pairMate_coveredHeadAtP_four n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 1 := by
      by_contra hcon
      by_cases h : 2 ≤ j ∧ j ≤ 3
      · exact hfree 2 1 ⟨Or.inl rfl, rfl⟩ h
      · exact hfree 4 1 ⟨Or.inr rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_pairMate_3

theorem pairSrc_headLayoutP (n : ℕ) : HeadLayoutPAt n pairChart 3 pairSrc := by
  have hw : (pairChart).ω.width = 2 := pairChart_width
  have hsD : span (pairChart).D = 6 := pairChart_span
  refine ⟨fun a l => (a = 1 ∨ a = 3) ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha, rfl⟩ j h1 h2
    rw [hw]
    rcases ha with rfl | rfl
    · exact pairSrc1_coveredHeadAtP n h1 h2
    · exact pairSrc2_coveredHeadAtP n h1 h2
  · intro j hj1 hj hfree hw0 hws hbm
    rw [hsD] at hj
    have hj' : j = 5 := by
      by_contra hcon
      by_cases h : 1 ≤ j ∧ j ≤ 2
      · exact hfree 1 1 ⟨Or.inl rfl, rfl⟩ h
      · exact hfree 3 1 ⟨Or.inr rfl, rfl⟩ ⟨by omega, by omega⟩
    rcases hj' with rfl
    · exact fhb_conv (by norm_num) (by rw [hsD]) hw fhb_pairSrc_15

end SkewRestorationClock.Ribbon
