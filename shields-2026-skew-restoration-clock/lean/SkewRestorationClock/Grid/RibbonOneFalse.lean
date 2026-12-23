/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.SelInclFree
import SkewRestorationClock.Operators.Tied2TwoSelIncl

/-!
# `RibbonOne` is false

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`), the largest-signature hypothesis of the nonspanning heads.

`RibbonOne` (`Domino/SelInclFree`) asserts that at the head `1` of a ribbon chart with no
spanning mate, the largest signature `d` is not carried by both source reads.  The chart
`twoChart` (pitch `6`, width `5`, outer of span `2`, source `twoProfile`) refutes it:
the largest signature of the head `1` is `2` and it is carried by both reads
(`two_readSig_plain`, `two_readSig_turned`), and there is no larger one.  Consequently
`ribbonSelIncl_of_alternatives_free` and `ribbonSelIncl_of_swap_free` have an unsatisfiable
hypothesis; the inputs `hone` of the per-head theorems are unaffected
(`hone_of_width_le_four` covers width at most `4`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon

set_option maxRecDepth 100000 in
/-- **`RibbonOne` fails at `twoChart`.** -/
theorem not_ribbonOne : ¬ RibbonOne := by
  intro h
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoChart_numbers
  refine h twoChart.parent twoChart 6 twoChart_isProperLegalOfPitch twoChart_chartOf
    twoChart_isRibbon twoProfile (0, 0) twoChart_parent0 twoProfile rfl (by rw [hw5]; omega) rfl
    ?_ 2 (by omega) (by rw [hw5]; omega) ?_ ⟨two_readSig_plain, two_readSig_turned⟩
  · intro t h1 h2
    have : t = 1 := by rw [hnum1] at h2; omega
    subst this
    rw [hw5]
    exact ⟨blk_corner_zero_of_cut _ two_cuts9 (by omega) (by omega),
      blk_corner_zero_of_cut _ two_cuts9T (by omega) (by omega)⟩
  · intro d' h1 h2
    exact ⟨fun h => by have := readSig_unique two_readSig_plain h; omega,
      fun h => by have := readSig_unique two_readSig_turned h; omega⟩

end SkewRestorationClock.Domino
