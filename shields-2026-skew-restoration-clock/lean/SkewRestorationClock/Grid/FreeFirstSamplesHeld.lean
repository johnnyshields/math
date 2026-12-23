/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeFirstCutsChart
import SkewRestorationClock.Grid.FreeHeadsBetweenP4
import SkewRestorationClock.Grid.FreeHeadsBetweenN20
import SkewRestorationClock.Grid.CellAdmissionPairs

/-!
# The sample heights of the outer at the held free heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) against the cut hypotheses of `Cell.hfree_of_windows` (`freeFirst_cuts_chart_source`: the
source's last internal head is cut iff `heightB D (M - 2) = 1`).

For the free head `1` of the mate in the plus read the sample is `heightB D (M - 2)`; for the free head `M - 1` (the
free head `1` of the turned read) it is `heightB D 1`.  At the held pairs:

| pair | source outer, `M` | free head | sample | value |
|---|---|---|---|---|
| `p4` flipped | `p4OuterM`, 4 | `1` | `H_D(2)` | `1` |
| `N = 20` (`w + 1 = p`, outside `freeFirst_cuts_chart_source`) | `srcOuter`, 6 | `1` | `H_D(4)` | `1` |
| `p3` | `srcP3`, 7 | `1` (and `6 = M - 1`) | `H_D(5)` | `1` |
| `p4` | `p4OuterS`, 4 | `3 = M - 1` | `H_D(1)` (plus read: `H_D(2) = 2`) | `1` (plus: not one) |
| `m6`, `n6` | `m6SrcOuter`, 6 | `5 = M - 1` | `H_D(1)` (plus read: `H_D(4)`) | `1` (plus: not one) |
| `q4` | `srcP4`, 4 | `3 = M - 1` | `H_D(1)` (plus read: `H_D(2) = 2`) | `1` (plus: not one) |

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

theorem p4OuterM_sample : heightB p4OuterM 2 = 1 := by decide +kernel
theorem srcOuter_sample : heightB srcOuter 4 = 1 := by decide +kernel
theorem srcP3_sample : heightB srcP3 5 = 1 := by decide +kernel
theorem p4OuterS_sample_turned : heightB p4OuterS 1 = 1 := by decide +kernel
theorem m6SrcOuter_sample_turned : heightB m6SrcOuter 1 = 1 := by decide +kernel
theorem srcP4_sample_turned : heightB srcP4 1 = 1 := by decide +kernel
theorem p4OuterS_sample_plus : heightB p4OuterS 2 ≠ 1 := by decide +kernel
theorem m6SrcOuter_sample_plus : heightB m6SrcOuter 4 ≠ 1 := by decide +kernel
theorem srcP4_sample_plus : heightB srcP4 2 ≠ 1 := by decide +kernel

/-- **The cut hypotheses of `hfree_of_windows` at the free first head of the flipped `p = 4` pair**, from the
general lemma. -/
theorem p4Flip_freeFirst_cuts :
    (IsCut (Prof.properPaddedInverse p4Src) (1 + 1) ∧
      IsCut (antiT (Prof.properPaddedInverse p4Src)) (1 + 1)) ∧
    (IsCut (Prof.properPaddedInverse p4Mate) (3 * 4) ∧
      IsCut (Prof.properPaddedInverse p4Mate) (3 * 4 + (1 + 1)) ∧
      IsCut (antiT (Prof.properPaddedInverse p4Mate)) 4 ∧
      IsCut (antiT (Prof.properPaddedInverse p4Mate)) (4 + (1 + 1))) ∧
    3 * 4 + (1 + 1) + 4 = Prof.span p4Mate + 1 := by
  obtain ⟨-, hspD, -⟩ := p4FlipChart_data
  exact freeFirst_cuts_chart_source (r := 10) (P₁ := p4Mate) (P₂ := p4Src) (M' := 3) p4Schur.symm
    p4FlipChart_properLegal.1 p4FlipChart_isChartOf p4Mark'_period p4Mark'_width hspD (by norm_num)
    (by norm_num) p4OuterM_sample

end SkewRestorationClock.Grid
