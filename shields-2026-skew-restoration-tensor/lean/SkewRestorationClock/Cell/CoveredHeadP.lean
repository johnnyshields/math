/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CoveredHeadP.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredHeadRepair
import SkewRestorationClock.Compensation.Comp2PairCovered
import SkewRestorationClock.Cell.PairN20bOcc
import SkewRestorationClock.Cell.B20RotFlags
import SkewRestorationClock.Compensation.Comp2PairMark
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# `CoveredHeadAtP` at the one-cell components of the `N = 20` pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first paragraph: at `l = 1` the component is a realization of `s_E`).

`coveredHeadAtP_of_component_one`: for a positive component `[a p, b]` of the flags of a profile `P`
with `b - a p = p + w` whose function is that of `E`, with the end windows and the support
inclusion of the words of `P`, `CoveredHeadAtP n E P.cells p w j` holds for `a ≤ j ≤ a + 1`.

Instances (`E = pairMark.E`, `p = 3`, `w = 2`, every `n`): `pairMate_coveredHeadAtP_two`,
`pairMate_coveredHeadAtP_four` (components `[6, 11]`, `[12, 17]` of the `N = 20` mate),
`b20Mate_coveredHeadAtP` (`[9, 14]`, heads `3`, `4`), `b20Partner_coveredHeadAtP` (`[6, 11]`, heads
`2`, `3`).  The function of each component is that of the inner `(3, 2, 2)/(1)` of `pairMark`
(`cellSchur_pairMark_E`: a translate of the profile `pairCell`, whose function is `pairF`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell SkewRestorationClock.Strip

theorem coveredHeadAtP_of_component_one {n' : ℕ} (P : Profile n') {a p w b : ℕ} (n : ℕ)
    {E : Diagram}
    (h : IsPosComp (profRows P, profCols P) (a * p) b) (hb : b - a * p = 1 * p + w)
    (hpP : p ≤ Prof.span P) (hS : cellSchur (compProfile h).cells = cellSchur E)
    (hF : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (a * p + k) = wordX P.cells k ∧ wordY P.cells (a * p + k) = wordY P.cells k)
    (hL : ∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k))
    (hT : ∀ (ℓ : Label) r, r ≤ w →
      support (wordX P.cells) (wordY P.cells) ℓ (a * p + (p + r)) = 1 →
        support (wordX P.cells) (wordY P.cells) ℓ (a * p + r) = 1)
    {j : ℕ} (haj : a ≤ j) (hjl : j ≤ a + 1) : CoveredHeadAtP n E P.cells p w j := by
  have hN : span (compProfile h).cells = 1 * p + w := by
    rw [Prof.span_cells]; exact (span_compProfile (h := h)).trans hb
  exact ⟨(compProfile h).cells, a, 1, haj, hjl, le_rfl, isConnectedSkew_compProfile h, hN,
    windowsAgree_of_mate_words P h (by omega) hpP hF hL, headSupp_covered_eq P h hb haj hjl,
    Or.inl ⟨rfl, ySandwich_of_admission (terminalInInitial_of_mate_words P h (by omega) hT), hS⟩⟩

/-- The function of the inner `(3, 2, 2)/(1)` of `pairMark` is `pairF`. -/
theorem cellSchur_pairMark_E : cellSchur pairMark.E = pairF := by
  obtain ⟨u, hu⟩ := pairMark_E_translate_pairCell
  rw [hu, cellSchur_translate, cellSchur_cells]
  exact pairCell_schur

theorem pairMate_f1_schur : cellSchur (compProfile pairMate_comp1).cells = pairF := by
  rw [cellSchur_cells]; rfl

theorem pairMate_f2_schur : cellSchur (compProfile pairMate_comp2).cells = pairF := by
  rw [cellSchur_cells]; exact pairMate_f2

theorem b20_f_mate_schur : cellSchur (compProfile b20Mate_comp).cells = pairF := by
  rw [cellSchur_cells]; exact b20_f_mate

theorem b20_f_partner_schur : cellSchur (compProfile b20Partner_comp).cells = pairF := by
  rw [cellSchur_cells]; exact b20_f_partner

/-- The words of a profile at the positions `1, …, m - 1` from its flags. -/
theorem wordX_flag {n' : ℕ} (P : Profile n') {m : ℕ} (h1 : 1 ≤ m) (h2 : m < Prof.span P) :
    wordX P.cells m = if m ∈ profRows P then 1 else 0 := by
  rw [wordX_cells_of_rowAt P h1 h2]
  have e : RowAt P m ↔ m ∈ profRows P := (mem_profRows_iff P m).symm
  by_cases hm : m ∈ profRows P
  · simp [hm, e.2 hm]
  · have hn : ¬ RowAt P m := fun x => hm (e.1 x)
    simp [hm, hn]

theorem wordY_flag {n' : ℕ} (P : Profile n') {m : ℕ} (h1 : 1 ≤ m) :
    wordY P.cells m = if m ∈ profCols P then 1 else 0 := by
  rw [wordY_cells_of_colAt P h1]
  have e : ColAt P m ↔ m ∈ profCols P := (mem_profCols_iff P m).symm
  by_cases hm : m ∈ profCols P
  · simp [hm, e.2 hm]
  · have hn : ¬ ColAt P m := fun x => hm (e.1 x)
    simp [hm, hn]

/-- The end windows and the support inclusion of the component `[9, 14]` of `b20Mate`. -/
theorem b20Mate_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20Mate.cells (9 + k) = wordX b20Mate.cells k ∧
        wordY b20Mate.cells (9 + k) = wordY b20Mate.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20Mate.cells (14 - k) = wordX b20Mate.cells (20 - k) ∧
        wordY b20Mate.cells (14 - k) = wordY b20Mate.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX b20Mate.cells) (wordY b20Mate.cells) ℓ (9 + (3 + r)) = 1 →
        support (wordX b20Mate.cells) (wordY b20Mate.cells) ℓ (9 + r) = 1) := by
  have hs : Prof.span b20Mate = 20 := b20Mate_span
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag,
        b20Mate_rows, b20Mate_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag,
        b20Mate_rows, b20Mate_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, wordX_flag, wordY_flag,
        b20Mate_rows, b20Mate_cols] <;> decide

/-- The end windows and the support inclusion of the component `[6, 11]` of `b20Partner`. -/
theorem b20Partner_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20Partner.cells (6 + k) = wordX b20Partner.cells k ∧
        wordY b20Partner.cells (6 + k) = wordY b20Partner.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX b20Partner.cells (11 - k) = wordX b20Partner.cells (20 - k) ∧
        wordY b20Partner.cells (11 - k) = wordY b20Partner.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX b20Partner.cells) (wordY b20Partner.cells) ℓ (6 + (3 + r)) = 1 →
        support (wordX b20Partner.cells) (wordY b20Partner.cells) ℓ (6 + r) = 1) := by
  have hs : Prof.span b20Partner = 20 := b20Partner_span
  refine ⟨?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag,
        b20Partner_rows, b20Partner_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [wordX_flag, wordY_flag,
        b20Partner_rows, b20Partner_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, wordX_flag, wordY_flag,
        b20Partner_rows, b20Partner_cols] <;> decide

/-- **`CoveredHeadAtP` at the heads `2`, `3` of the `N = 20` mate**: the component `[6, 11]`. -/
theorem pairMate_coveredHeadAtP_two (n : ℕ) {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ 3) :
    CoveredHeadAtP n pairMark.E pairMate.cells 3 2 j := by
  obtain ⟨hF, hL, hT, -⟩ := pairMate_words_checks
  exact coveredHeadAtP_of_component_one pairMate (a := 2) (p := 3) (w := 2) (b := 11) n
    pairMate_comp1 (by norm_num) (by rw [pairMate_span]; omega)
    (pairMate_f1_schur.trans cellSchur_pairMark_E.symm) hF (by rw [pairMate_span]; exact hL) hT
    h1 h2

/-- **`CoveredHeadAtP` at the heads `4`, `5` of the `N = 20` mate**: the component `[12, 17]`. -/
theorem pairMate_coveredHeadAtP_four (n : ℕ) {j : ℕ} (h1 : 4 ≤ j) (h2 : j ≤ 5) :
    CoveredHeadAtP n pairMark.E pairMate.cells 3 2 j := by
  obtain ⟨-, -, -, hF, hL, hT⟩ := pairMate_words_checks
  exact coveredHeadAtP_of_component_one pairMate (a := 4) (p := 3) (w := 2) (b := 17) n
    pairMate_comp2 (by norm_num) (by rw [pairMate_span]; omega)
    (pairMate_f2_schur.trans cellSchur_pairMark_E.symm) hF (by rw [pairMate_span]; exact hL) hT
    h1 h2

/-- **`CoveredHeadAtP` at the heads `3`, `4` of the `N = 20`b mate**: the component `[9, 14]`. -/
theorem b20Mate_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 3 ≤ j) (h2 : j ≤ 4) :
    CoveredHeadAtP n pairMark.E b20Mate.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := b20Mate_words_checks
  exact coveredHeadAtP_of_component_one b20Mate (a := 3) (p := 3) (w := 2) (b := 14) n
    b20Mate_comp (by norm_num) (by rw [b20Mate_span]; omega)
    (b20_f_mate_schur.trans cellSchur_pairMark_E.symm) hF (by rw [b20Mate_span]; exact hL) hT
    h1 h2

/-- **`CoveredHeadAtP` at the heads `2`, `3` of the `N = 20`b source**: the component `[6, 11]`. -/
theorem b20Partner_coveredHeadAtP (n : ℕ) {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ 3) :
    CoveredHeadAtP n pairMark.E b20Partner.cells 3 2 j := by
  obtain ⟨hF, hL, hT⟩ := b20Partner_words_checks
  exact coveredHeadAtP_of_component_one b20Partner (a := 2) (p := 3) (w := 2) (b := 11) n
    b20Partner_comp (by norm_num) (by rw [b20Partner_span]; omega)
    (b20_f_partner_schur.trans cellSchur_pairMark_E.symm) hF
    (by rw [b20Partner_span]; exact hL) hT h1 h2

end SkewRestorationClock.Ribbon
