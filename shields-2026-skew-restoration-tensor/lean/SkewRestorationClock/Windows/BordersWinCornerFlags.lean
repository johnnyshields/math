/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCornerFlags.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Windows.BordersWinThinCorner

/-!
# The corner of a cut window from the flags

Formalizes `shields-2026-skew-restoration-clock.tex`, «An internal component spanning the head»
(`lem:span-head`): a cut head whose window has the selected column `0` and the selected row `w`
spans, and its upper corner is nonzero.

`corner_ne_zero_of_flags`: for a profile `P` and a window `[a, a + w]` between two cuts of the
proper board, if `a` is a proper column, `a + w` is a proper row, and no other position of the
window is a column (after `a`) or a row (before `a + w`), then the corner `blk L a a (w + 1) 0 w`
is nonzero.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Matrix PowerSeries

/-- **A cut window with one column at its start and one row at its end has a nonzero corner.** -/
theorem corner_ne_zero_of_flags {n : ℕ} (P : Profile n) {a w : ℕ}
    (hw : a + (w + 1) ≤ Prof.span P + 1)
    (c1 : IsCut (Prof.properPaddedInverse P) a)
    (c2 : IsCut (Prof.properPaddedInverse P) (a + (w + 1)))
    (hc : a ∈ profCols P) (hcn : ∀ k, 1 ≤ k → k ≤ w → a + k ∉ profCols P)
    (hr : a + w ∈ profRows P) (hrn : ∀ k, k < w → a + k ∉ profRows P) :
    blk (Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) ≠ 0 := by
  have memC : ∀ k : Fin (Prof.span P + 1),
      k ∈ Finset.univ.image (Prof.properCol P) ↔ (k : ℕ) ∈ profCols P := fun k =>
    (mem_image_col P k).trans (mem_profCols_iff P k).symm
  have memR : ∀ k : Fin (Prof.span P + 1),
      k ∈ Finset.univ.image (Prof.properRow P) ↔ (k : ℕ) ∈ profRows P := fun k =>
    (mem_image_row P k).trans (mem_profRows_iff P k).symm
  refine window_corner_ne_zero (Prof.isPaddedInverse_properPaddedInverse P) hw c1 c2 ?_ ?_
  · ext x
    simp only [winSel, winEmb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      memC]
    by_cases h0 : x = 0
    · subst h0; simpa using hc
    · have hx : 1 ≤ (x : ℕ) := by
        have : (x : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
        omega
      simp only [h0, iff_false]
      exact hcn _ hx (by have := x.2; omega)
  · ext x
    simp only [winSel, winEmb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      memR]
    by_cases hl : x = Fin.last w
    · subst hl; simpa using hr
    · have hx : (x : ℕ) < w := by
        have : (x : ℕ) ≠ w := fun h => hl (Fin.ext (by simpa using h))
        have := x.2; omega
      simp only [hl, iff_false]
      exact hrn _ hx

end SkewRestorationClock.Windows
