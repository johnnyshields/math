/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Link.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.Pair20Schur
import SkewRestorationClock.Strip.WordsPairN20

/-!
# The `N = 20` pair as composites of one mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

The cell diagrams of `pairSrc` and `pairMate` are, up to translation, the composites
`pairMark ∘ srcOuter` and `pairMark ∘ matOuter` of the case-(b) mark of `Strip.WordsPairN20` with the
outers `(3,3,3,2)/(2,1)` and `(3,3,2,1)/(1)`, which are half-turns of each other: the equality
of their Schur functions is `cellSchur_rotate`, with no computation.  This gives a second proof of
`PairSchur`, by the composition theorem on the untransposed diagrams.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Strip

theorem pairSrc_eq_composite :
    normalize pairSrc.cells = normalize (pairMark.compose srcOuter) := by decide +kernel

theorem pairMate_eq_composite :
    normalize pairMate.cells = normalize (pairMark.compose matOuter) := by decide +kernel

/-- The outers are half-turns of each other, up to translation. -/
theorem matOuter_eq_rotate : normalize (rotate srcOuter) = normalize matOuter := by
  decide +kernel

theorem cellSchur_outers : cellSchur srcOuter = cellSchur matOuter := by
  rw [← cellSchur_normalize matOuter, ← matOuter_eq_rotate, cellSchur_normalize, cellSchur_rotate]

/-- **`PairSchur` from the composition theorem on the untransposed diagrams.** -/
theorem pairSchur_of_composites : PairSchur := by
  have h1 : cellSchur pairSrc.cells = cellSchur (pairMark.compose srcOuter) := by
    rw [← cellSchur_normalize pairSrc.cells, pairSrc_eq_composite, cellSchur_normalize]
  have h2 : cellSchur pairMate.cells = cellSchur (pairMark.compose matOuter) := by
    rw [← cellSchur_normalize pairMate.cells, pairMate_eq_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq pairMark_legal srcOuter_connected matOuter_connected
    cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

end SkewRestorationClock.Cell
