-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/Exit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/Exit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/Exit.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.Reader

/-!
# The one-coincident exit

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `prop:one-coincident`).

The original nondividing comparison with exactly one positive coincident mark is excluded: the
entry lemma supplies the coincident source in the frame of the reader with all the supplied data
and the clock equation of the original counterpart, and the reader lemma excludes every clock.

The inputs consumed from other parts of the paper are the named binders `CoincidentEntryStatement`
(`lem:one-coincident-entry`, itself resting on `lem:empty-seams`, `prop:line-entry`,
`cor:nonline-outer-exit`, `lem:coincident-width` and `prop:clocks`) and
`CoincidentReaderStatement` / `ClockSynchronization` (`lem:coincident-reader`, resting on
`thm:contact-rigidity`).

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **`prop:one-coincident`.** -/
theorem one_coincident_exit (hEntry : CoincidentEntryStatement)
    (hReader : CoincidentReaderStatement) : OneCoincidentExit := by
  intro n F H χ χ' c hnd hpos hpos' hcoin hnot
  obtain ⟨S, χS, A, B, g, u, m, j, k, L, r, hD, hclk⟩ := hEntry c hnd hpos hpos' hcoin hnot
  exact hReader S χS A B g u m j k L r hD hclk

/-- **`prop:one-coincident`**, with the reader reduced to the synchronization of the words. -/
theorem one_coincident_exit_of_sync (hEntry : CoincidentEntryStatement)
    (hSync : ClockSynchronization) : OneCoincidentExit :=
  one_coincident_exit hEntry (coincidentReader_of_sync hSync)

end SkewRibbonPeriod
