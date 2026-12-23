/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinPairPeriod.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinCompositePeriod
import SkewRestorationClock.Cell.Pair20Grid

/-!
# The word `p`-periodicity of the `N = 20` pair at its large components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) on the `N = 20` pair (`p = 3`, `w = 2`).

The large components of the mate are `[6, 11]` and `[12, 17]`, i.e. `(a, l) = (2, 1)`, `(4, 1)`;
those of the source are `[3, 8]` and `[9, 14]`, i.e. `(1, 1)`, `(3, 1)`.  At each opening the outer
bits `(x_a, y_a)` are those of the block `0`, `(0, 1)`, and at each closing block `a + l` those of the
last block, `(1, 0)` (`decide`); hence `hF_of_composite` and `hL_of_composite` apply
(`pairMate_hF`, `pairMate_hL`, `pairSrc_hF`, `pairSrc_hL`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Cell

theorem translate_zero_diagram (X : Diagram) : SkewGluing.translate (0, 0) X = X := by
  ext x
  simp [SkewGluing.mem_translate, Prod.mk_zero_zero]

theorem pairMate_hF {a : ℕ} (ha : a = 2 ∨ a = 4) :
    ∀ k, 1 ≤ k → k < 3 → wordX pairMate.cells (a * 3 + k) = wordX pairMate.cells k ∧
      wordY pairMate.cells (a * 3 + k) = wordY pairMate.cells k := by
  have hcells : pairMate.cells = SkewGluing.translate (0, 0) (pairMark'.compose matOuter) := by
    rw [translate_zero_diagram]; exact pairMate_cells
  refine hF_of_composite pairMark'_legal pairMark'_period (by norm_num) matOuter_connected hcells
    pairMark'_width (a := a) (by rw [matOuter_span]; omega) ?_
  rcases ha with rfl | rfl <;> decide +kernel

theorem pairMate_hL {a l : ℕ} (hal : (a = 2 ∨ a = 4) ∧ l = 1) :
    ∀ k, 1 ≤ k → k < 3 →
      wordX pairMate.cells ((a + l) * 3 + 2 - k) = wordX pairMate.cells (6 * 3 + 2 - k) ∧
        wordY pairMate.cells ((a + l) * 3 + 2 - k) = wordY pairMate.cells (6 * 3 + 2 - k) := by
  have hcells : pairMate.cells = SkewGluing.translate (0, 0) (pairMark'.compose matOuter) := by
    rw [translate_zero_diagram]; exact pairMate_cells
  have := hL_of_composite pairMark'_legal pairMark'_period (by norm_num) matOuter_connected hcells
    pairMark'_width (a := a) (l := l) (by rw [matOuter_span]; omega) (by omega) ?_
  · rw [matOuter_span] at this; exact this
  · rw [matOuter_span]
    obtain ⟨h1, rfl⟩ := hal
    rcases h1 with rfl | rfl <;> decide +kernel

theorem pairSrc_hF {a : ℕ} (ha : a = 1 ∨ a = 3) :
    ∀ k, 1 ≤ k → k < 3 → wordX pairSrc.cells (a * 3 + k) = wordX pairSrc.cells k ∧
      wordY pairSrc.cells (a * 3 + k) = wordY pairSrc.cells k := by
  have hcells : pairSrc.cells = SkewGluing.translate (0, 0) (pairMark'.compose srcOuter) := by
    rw [translate_zero_diagram]; exact pairSrc_cells
  refine hF_of_composite pairMark'_legal pairMark'_period (by norm_num) srcOuter_connected hcells
    pairMark'_width (a := a) (by rw [srcOuter_span]; omega) ?_
  rcases ha with rfl | rfl <;> decide +kernel

theorem pairSrc_hL {a l : ℕ} (hal : (a = 1 ∨ a = 3) ∧ l = 1) :
    ∀ k, 1 ≤ k → k < 3 →
      wordX pairSrc.cells ((a + l) * 3 + 2 - k) = wordX pairSrc.cells (6 * 3 + 2 - k) ∧
        wordY pairSrc.cells ((a + l) * 3 + 2 - k) = wordY pairSrc.cells (6 * 3 + 2 - k) := by
  have hcells : pairSrc.cells = SkewGluing.translate (0, 0) (pairMark'.compose srcOuter) := by
    rw [translate_zero_diagram]; exact pairSrc_cells
  have := hL_of_composite pairMark'_legal pairMark'_period (by norm_num) srcOuter_connected hcells
    pairMark'_width (a := a) (l := l) (by rw [srcOuter_span]; omega) (by omega) ?_
  · rw [srcOuter_span] at this; exact this
  · rw [srcOuter_span]
    obtain ⟨h1, rfl⟩ := hal
    rcases h1 with rfl | rfl <;> decide +kernel

end SkewRestorationClock.Windows
