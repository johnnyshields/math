/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/TrialWitness4.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Strip.WordsGridWitness
import SkewRestorationClock.Probes.TrialWitness

/-!
# A two-cell witness with private phases

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid».

The chart-figure witness of `Strip/WordsGridWitness` has `(p, w) = (3, 2)`, so `w + 2 ≤ p` fails and
the windows of `lem:private-return` have no private phase.  The mark `rowInnerFour` (`p = 3`, `w = 1`)
composed with the same outer `A = (3,3,2)/(1)` has the closed-word heights
`1,1,1,2,2,2,2,1,1,2,2,2,2,1,1,1,0` (span `16 = 5 · 3 + 1`) and the two positive components `[3, 7]`,
`[9, 13]` of span `p + w = 4`, at the coarse positions `1`, `3` with one-cell children.  The layout
`witnessLayout` of `Probes/TrialWitness` applies unchanged.

* `w4_facts`, `w4_comps`: spans, heights, and the starts of the components;
* `w4_occFlags`: `OccFlags` of the proper flags with `r = 2`, starts `3`, `9`, ends `7`, `13`;
* `w4_hmate`: the words of the mate on each large block are those of `rowInnerFour.compose cellD`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid

/-- The composite of the second witness. -/
def witnessB4 : Diagram := rowInnerFour.compose witnessOuter

/-- The ends `e 0 = 7`, `e 1 = 13`, `e 2 = 16 = span` of the occurrences. -/
def witnessE4 (i : ℕ) : ℕ := if i = 0 then 7 else if i = 1 then 13 else 16

theorem w4_legal : rowInnerFour.IsLegal := by decide
theorem w4_period : rowInnerFour.period = ((3 : ℕ) : ℤ) := by decide +kernel
theorem w4_width : rowInnerFour.width = 1 := by decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_facts :
    span witnessB4 = 16 ∧
    (∀ a < 12, 1 ≤ a → heightB witnessB4 (a - 1) = 1 → heightB witnessB4 (a + 4) = 1 →
      (∃ j < a + 4, a ≤ j ∧ heightB witnessB4 j < 2) ∨ a = 3 ∨ a = 9) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_comps :
    heightB witnessB4 2 = 1 ∧ (∀ j, 3 ≤ j → j < 7 → 2 ≤ heightB witnessB4 j) ∧
      heightB witnessB4 7 = 1 ∧ (∀ j, 9 ≤ j → j < 13 → 2 ≤ heightB witnessB4 j) ∧
      heightB witnessB4 13 = 1 := by
  decide +kernel

theorem w4_connected : IsConnectedSkew witnessB4 := w4_legal.isConnectedSkew_compose witness_connected

theorem w4_cells : ∃ v, witnessB4 = translate v (cellProfile witnessB4).2.cells :=
  w4_connected.exists_translate_cells

theorem w4_span : Prof.span (cellProfile witnessB4).2 = 16 := by
  rw [← span_cells_of_translate w4_cells]; exact w4_facts.1

/-- **`OccFlags` of the second witness.** -/
theorem w4_occFlags :
    OccFlags (profRows (cellProfile witnessB4).2) (profCols (cellProfile witnessB4).2)
      (Prof.span (cellProfile witnessB4).2) 2 witnessA witnessE4 := by
  have hs := w4_span
  obtain ⟨c1, c2, c3, c4, c5⟩ := w4_comps
  refine occFlags_of_profile _ (r := 2) (fun i hi => ?_) (fun i hi => ?_) rfl
    (by simp [hs, witnessE4])
  · interval_cases i
    · show IsPosComp _ 3 7
      exact isPosComp_of_heights _ w4_cells (by omega) (by omega) (by omega) c1 c2 c3
    · show IsPosComp _ 9 13
      exact isPosComp_of_heights _ w4_cells (by omega) (by omega) (by omega) c3 c4 c5
  · have : i = 0 := by omega
    subst this
    show 3 < 9
    omega

/-- Every occurrence of a prime of span `4` on the profile of the second witness starts at `3` or
`9`. -/
theorem w4_starts {n : ℕ} {PF : Profile n} (hv : ∃ v, witnessB4 = translate v PF.cells)
    {f : Lambda} (O : ProfileOcc PF f 4) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ O.r) :
    O.a j = 3 ∨ O.a j = 9 := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < O.r := by omega
  have hc := O.flags.comp i hi
  have ei : O.e i = O.a (i + 1) + 4 := O.e_eq i hi
  have hlt : O.e i < O.e O.r := O.flags.e_lt hi le_rfl
  have hel : O.e O.r = Prof.span PF := O.flags.e_last
  have hapos := O.flags.cols_pos _ (O.flags.a_mem hi).1
  have hspan : Prof.span PF = 16 := by rw [← span_cells_of_translate hv]; exact w4_facts.1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp PF hv hapos (by omega) hc
  rw [ei] at hpos hend
  have := w4_facts.2 (O.a (i + 1)) (by omega) hapos h0 hend
  rcases this with ⟨jj, hjj1, hjj2, hjj3⟩ | h
  · have := hpos jj hjj2 (by omega)
    omega
  · exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w4_words_agree :
    ∀ i < 2, ∀ j ≤ 4,
      wordX witnessB4 (witnessCoarseA i * 3 + j) = wordX (rowInnerFour.compose cellD) j ∧
        wordY witnessB4 (witnessCoarseA i * 3 + j) = wordY (rowInnerFour.compose cellD) j := by
  decide +kernel

/-- **`hmate` on the second witness.** -/
theorem w4_hmate :
    ∀ i, i < 2 → ∀ j, j ≤ span cellD * 3 + rowInnerFour.width →
      wordX (cellProfile witnessB4).2.cells (witnessCoarseA i * 3 + j) =
          wordX (rowInnerFour.compose cellD) j ∧
        wordY (cellProfile witnessB4).2.cells (witnessCoarseA i * 3 + j) =
          wordY (rowInnerFour.compose cellD) j := by
  intro i hi j hj
  rw [cellD_span, w4_width] at hj
  rw [← Domino.wordX_cellProfile w4_connected, ← Domino.wordY_cellProfile w4_connected]
  exact w4_words_agree i hi j (by omega)

end SkewRestorationClock.Probes
