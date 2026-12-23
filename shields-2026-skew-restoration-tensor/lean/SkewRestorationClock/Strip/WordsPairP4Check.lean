/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP4Check.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPairsNew
import SkewRestorationClock.Cell.PairP4W1

/-!
# Grid checks for the composites of `p4Mark`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

For the `p = 4`, `w = 1` pair of `Cell.PairP4W1` (the composites `p4Mark' ∘ p4OuterS` and
`p4Mark' ∘ p4OuterM`, the cell diagrams of the source and mate profiles): `GridBase`, `HeadClear`
and `PrivateClear` all fail, and the inner of the mark has height `1` at every phase, so the private
phases carry no height `2` from the inner.  The positive components of length at least `4` are
on the grid (`LargeHeights`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Cell

/-- The inner of the mark has height `1` at the phases `0, …, 4`. -/
theorem p4Mark_inner_heights : ∀ r ≤ 4, heightB p4Mark'.E r = 1 := by decide +kernel

theorem p4Src_not_gridBase : ¬ GridBase (p4Mark'.compose p4OuterS) 4 1 4 := by
  intro h
  have h1 := h 4 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p4Mate_not_gridBase : ¬ GridBase (p4Mark'.compose p4OuterM) 4 1 4 := by
  intro h
  have h1 := h 10 (by norm_num) (by norm_num) (by decide +kernel)
  omega

theorem p4Src_not_headClear : ¬ HeadClear (p4Mark'.compose p4OuterS) 4 1 4 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (p4Mark'.compose p4OuterS) (1 * 4 + 0) = 1 := by decide +kernel
  omega

theorem p4Mate_not_headClear : ¬ HeadClear (p4Mark'.compose p4OuterM) 4 1 4 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) 0 (by norm_num)
  have h2 : heightB (p4Mark'.compose p4OuterM) (3 * 4 + 0) = 1 := by decide +kernel
  omega

theorem p4Src_not_privateClear : ¬ PrivateClear (p4Mark'.compose p4OuterS) 4 1 4 := by
  intro h
  have h1 := h 1 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  have h2 : heightB (p4Mark'.compose p4OuterS) (1 * 4 + 2) = 1 := by decide +kernel
  omega

theorem p4Mate_not_privateClear : ¬ PrivateClear (p4Mark'.compose p4OuterM) 4 1 4 := by
  intro h
  have h1 := h 3 (by norm_num) (by norm_num) 2 (by norm_num) (by norm_num)
  have h2 : heightB (p4Mark'.compose p4OuterM) (3 * 4 + 2) = 1 := by decide +kernel
  omega

theorem p4Src_largeHeights : LargeHeights (p4Mark'.compose p4OuterS) 4 1 17 :=
  largeHeights_of_key (by decide +kernel)

theorem p4Mate_largeHeights : LargeHeights (p4Mark'.compose p4OuterM) 4 1 17 :=
  largeHeights_of_key (by decide +kernel)

end SkewRestorationClock.Strip
