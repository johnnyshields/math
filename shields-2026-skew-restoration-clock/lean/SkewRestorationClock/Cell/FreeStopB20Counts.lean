/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopUnique
import SkewRestorationClock.Cell.FreeStopAdmitInst
import SkewRestorationClock.Compensation.Comp2B20Inputs

/-!
# `UniqueEndDiag` at the `N = 20`b pair through the counts of starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`) at the cell
`[9, 14]` of the mate of the `N = 20`b pair (`p = 3`, `w = 2`, `d = 1`).

`b20_uniqueEndDiag_of_counts`: for the `EnterBoardData` of the pair at the window `3`, the
`d`-diagonal of every deviation of `lem:enter` is zero.  The route is `uniqueEndDiag_of_counts`:
the bare first rows of the mate heads vanish above `d = 1` (`b20_hrP`, `b20_hrM`: the corners of
the heads vanish), and the start indicators of every irreducible color agree between the head at `3`
and the initial head (`b20_start_eq`), which gives `hcount` and `hzero0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

/-- **The `d`-diagonal of `lem:enter` at the `N = 20`b mate, from the counts of starts.** -/
theorem b20_uniqueEndDiag_of_counts (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLH : D.LH = b20LH b20Mate_span_eq) : UniqueEndDiag D 1 := by
  have hm := b20Mate_span_eq
  have hw0 : 0 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [b20Partner_span]; norm_num
  revert hLH
  rcases D with ⟨LF, LH, CF, IF, CH, IH, hF, hH, h0F, h0H, hlastF, hlastH, hχ, hws, cF1, cF2, cF0,
    cG1, cG2, cG0, cH1, cH2, cH0, cK1, cK2, cK0, hIp, hCp, hIm, hCm, hs1⟩
  intro hLH
  change LH = b20LH hm at hLH
  subst hLH
  obtain ⟨e, he⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwe := padded_col_le_row hH e he
  refine uniqueEndDiag_of_counts _ hw0 (by norm_num) (by norm_num) he hwe (turnPair_mono e he)
    (turnPair_weak e hwe) (b20_hrP hm hH he hwe) (b20_hrM hm hH he hwe) ?_ ?_
  · intro E hE
    refine Finset.sum_congr rfl fun l _ => ?_
    exact b20_start_eq hm hH he hwe hws hw0 cH1 cH2 _ _ E.hirr l
  · intro E hE
    exact b20_start_eq hm hH he hwe hws hw0 cH1 cH2 _ _ E.hirr 0

end SkewRestorationClock.Cell
