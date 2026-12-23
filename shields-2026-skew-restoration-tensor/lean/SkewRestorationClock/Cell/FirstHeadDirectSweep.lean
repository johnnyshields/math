/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadDirectSweep.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bFirstDirect
import SkewRestorationClock.Cell.PairN17
import SkewRestorationClock.Cell.Pair20
import SkewRestorationClock.Cell.PairP4W1
import SkewRestorationClock.Operators.UniqueEndMateAll
import SkewRestorationClock.Strip.WordsPairP4W2M6
import SkewRestorationClock.Strip.WordsPairP4M6Setting
import SkewRestorationClock.Strip.WordsPairP3Setting
import SkewRestorationClock.Strip.WordsPairP4W2Setting
import SkewRestorationClock.Windows.BordersWinL2Pair
import SkewRestorationClock.Windows.BordersWinThinComposite
import SkewRestorationClock.Windows.BordersWinThinSrcIncl

/-!
# The first-head inclusions at every internal window of the held pairs, by computation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads).

For each held mate and source (`b20`, `pair`, `n17`, `l2`, `p4`, `m6`, `n6`, `p3`, `q4`) and the
two thin profiles of span `21` (`thinComp`, `thinParent`, `p = 4`, `w = 1`), with the pitch `p` and
width `w` of the pair, and every internal window `a = j p` before the terminal window `b = m - w`:
`FirstHeadBetween` of the proper selections (`fhb_*`: the initial inclusions of the plain reading
and the two terminal inclusions) and `InclAt` (`incl_*`: the initial inclusions of both readings),
each decided by `decide +kernel`.  Every instance holds; the statements are those a proof of the
first-head argument must reach at these pairs.  For `b20Mate` the case `a = 3` is
`b20Mate_firstHeadBetween_direct`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip SkewRestorationClock.Grid

/-- The proper columns of a profile, as a selection of the board. -/
abbrev selC {n : ℕ} (P : Profile n) : Finset (Fin (Prof.span P + 1)) :=
  Finset.univ.image (Prof.properCol P)

/-- The proper rows of a profile, as a selection of the board. -/
abbrev selI {n : ℕ} (P : Profile n) : Finset (Fin (Prof.span P + 1)) :=
  Finset.univ.image (Prof.properRow P)

theorem fhb_b20Mate_3 :
    FirstHeadBetween (selC b20Mate) (selI b20Mate) 3 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Mate_3 : InclAt (selC b20Mate) (selI b20Mate) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Mate_6 :
    FirstHeadBetween (selC b20Mate) (selI b20Mate) 6 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Mate_6 : InclAt (selC b20Mate) (selI b20Mate) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Mate_9 :
    FirstHeadBetween (selC b20Mate) (selI b20Mate) 9 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Mate_9 : InclAt (selC b20Mate) (selI b20Mate) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Mate_12 :
    FirstHeadBetween (selC b20Mate) (selI b20Mate) 12 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Mate_12 : InclAt (selC b20Mate) (selI b20Mate) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Mate_15 :
    FirstHeadBetween (selC b20Mate) (selI b20Mate) 15 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Mate_15 : InclAt (selC b20Mate) (selI b20Mate) 15 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Partner_3 :
    FirstHeadBetween (selC b20Partner) (selI b20Partner) 3 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Partner_3 : InclAt (selC b20Partner) (selI b20Partner) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Partner_6 :
    FirstHeadBetween (selC b20Partner) (selI b20Partner) 6 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Partner_6 : InclAt (selC b20Partner) (selI b20Partner) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Partner_9 :
    FirstHeadBetween (selC b20Partner) (selI b20Partner) 9 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Partner_9 : InclAt (selC b20Partner) (selI b20Partner) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Partner_12 :
    FirstHeadBetween (selC b20Partner) (selI b20Partner) 12 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Partner_12 : InclAt (selC b20Partner) (selI b20Partner) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_b20Partner_15 :
    FirstHeadBetween (selC b20Partner) (selI b20Partner) 15 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_b20Partner_15 : InclAt (selC b20Partner) (selI b20Partner) 15 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairMate_3 :
    FirstHeadBetween (selC pairMate) (selI pairMate) 3 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairMate_3 : InclAt (selC pairMate) (selI pairMate) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairMate_6 :
    FirstHeadBetween (selC pairMate) (selI pairMate) 6 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairMate_6 : InclAt (selC pairMate) (selI pairMate) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairMate_9 :
    FirstHeadBetween (selC pairMate) (selI pairMate) 9 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairMate_9 : InclAt (selC pairMate) (selI pairMate) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairMate_12 :
    FirstHeadBetween (selC pairMate) (selI pairMate) 12 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairMate_12 : InclAt (selC pairMate) (selI pairMate) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairMate_15 :
    FirstHeadBetween (selC pairMate) (selI pairMate) 15 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairMate_15 : InclAt (selC pairMate) (selI pairMate) 15 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairSrc_3 :
    FirstHeadBetween (selC pairSrc) (selI pairSrc) 3 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairSrc_3 : InclAt (selC pairSrc) (selI pairSrc) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairSrc_6 :
    FirstHeadBetween (selC pairSrc) (selI pairSrc) 6 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairSrc_6 : InclAt (selC pairSrc) (selI pairSrc) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairSrc_9 :
    FirstHeadBetween (selC pairSrc) (selI pairSrc) 9 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairSrc_9 : InclAt (selC pairSrc) (selI pairSrc) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairSrc_12 :
    FirstHeadBetween (selC pairSrc) (selI pairSrc) 12 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairSrc_12 : InclAt (selC pairSrc) (selI pairSrc) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_pairSrc_15 :
    FirstHeadBetween (selC pairSrc) (selI pairSrc) 15 18 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_pairSrc_15 : InclAt (selC pairSrc) (selI pairSrc) 15 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Mate_3 :
    FirstHeadBetween (selC n17Mate) (selI n17Mate) 3 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Mate_3 : InclAt (selC n17Mate) (selI n17Mate) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Mate_6 :
    FirstHeadBetween (selC n17Mate) (selI n17Mate) 6 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Mate_6 : InclAt (selC n17Mate) (selI n17Mate) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Mate_9 :
    FirstHeadBetween (selC n17Mate) (selI n17Mate) 9 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Mate_9 : InclAt (selC n17Mate) (selI n17Mate) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Mate_12 :
    FirstHeadBetween (selC n17Mate) (selI n17Mate) 12 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Mate_12 : InclAt (selC n17Mate) (selI n17Mate) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Partner_3 :
    FirstHeadBetween (selC n17Partner) (selI n17Partner) 3 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Partner_3 : InclAt (selC n17Partner) (selI n17Partner) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Partner_6 :
    FirstHeadBetween (selC n17Partner) (selI n17Partner) 6 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Partner_6 : InclAt (selC n17Partner) (selI n17Partner) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Partner_9 :
    FirstHeadBetween (selC n17Partner) (selI n17Partner) 9 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Partner_9 : InclAt (selC n17Partner) (selI n17Partner) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n17Partner_12 :
    FirstHeadBetween (selC n17Partner) (selI n17Partner) 12 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n17Partner_12 : InclAt (selC n17Partner) (selI n17Partner) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Mate_3 :
    FirstHeadBetween (selC l2Mate) (selI l2Mate) 3 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Mate_3 : InclAt (selC l2Mate) (selI l2Mate) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Mate_6 :
    FirstHeadBetween (selC l2Mate) (selI l2Mate) 6 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Mate_6 : InclAt (selC l2Mate) (selI l2Mate) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Mate_9 :
    FirstHeadBetween (selC l2Mate) (selI l2Mate) 9 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Mate_9 : InclAt (selC l2Mate) (selI l2Mate) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Mate_12 :
    FirstHeadBetween (selC l2Mate) (selI l2Mate) 12 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Mate_12 : InclAt (selC l2Mate) (selI l2Mate) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Src_3 :
    FirstHeadBetween (selC l2Src) (selI l2Src) 3 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Src_3 : InclAt (selC l2Src) (selI l2Src) 3 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Src_6 :
    FirstHeadBetween (selC l2Src) (selI l2Src) 6 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Src_6 : InclAt (selC l2Src) (selI l2Src) 6 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Src_9 :
    FirstHeadBetween (selC l2Src) (selI l2Src) 9 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Src_9 : InclAt (selC l2Src) (selI l2Src) 9 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_l2Src_12 :
    FirstHeadBetween (selC l2Src) (selI l2Src) 12 15 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_l2Src_12 : InclAt (selC l2Src) (selI l2Src) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p4Mate_4 :
    FirstHeadBetween (selC p4Mate) (selI p4Mate) 4 16 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p4Mate_4 : InclAt (selC p4Mate) (selI p4Mate) 4 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p4Mate_8 :
    FirstHeadBetween (selC p4Mate) (selI p4Mate) 8 16 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p4Mate_8 : InclAt (selC p4Mate) (selI p4Mate) 8 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p4Mate_12 :
    FirstHeadBetween (selC p4Mate) (selI p4Mate) 12 16 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p4Mate_12 : InclAt (selC p4Mate) (selI p4Mate) 12 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p4Src_4 :
    FirstHeadBetween (selC p4Src) (selI p4Src) 4 16 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p4Src_4 : InclAt (selC p4Src) (selI p4Src) 4 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p4Src_8 :
    FirstHeadBetween (selC p4Src) (selI p4Src) 8 16 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p4Src_8 : InclAt (selC p4Src) (selI p4Src) 8 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p4Src_12 :
    FirstHeadBetween (selC p4Src) (selI p4Src) 12 16 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p4Src_12 : InclAt (selC p4Src) (selI p4Src) 12 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Mate_4 :
    FirstHeadBetween (selC m6Mate) (selI m6Mate) 4 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Mate_4 : InclAt (selC m6Mate) (selI m6Mate) 4 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Mate_8 :
    FirstHeadBetween (selC m6Mate) (selI m6Mate) 8 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Mate_8 : InclAt (selC m6Mate) (selI m6Mate) 8 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Mate_12 :
    FirstHeadBetween (selC m6Mate) (selI m6Mate) 12 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Mate_12 : InclAt (selC m6Mate) (selI m6Mate) 12 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Mate_16 :
    FirstHeadBetween (selC m6Mate) (selI m6Mate) 16 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Mate_16 : InclAt (selC m6Mate) (selI m6Mate) 16 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Mate_20 :
    FirstHeadBetween (selC m6Mate) (selI m6Mate) 20 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Mate_20 : InclAt (selC m6Mate) (selI m6Mate) 20 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Src_4 :
    FirstHeadBetween (selC m6Src) (selI m6Src) 4 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Src_4 : InclAt (selC m6Src) (selI m6Src) 4 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Src_8 :
    FirstHeadBetween (selC m6Src) (selI m6Src) 8 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Src_8 : InclAt (selC m6Src) (selI m6Src) 8 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Src_12 :
    FirstHeadBetween (selC m6Src) (selI m6Src) 12 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Src_12 : InclAt (selC m6Src) (selI m6Src) 12 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Src_16 :
    FirstHeadBetween (selC m6Src) (selI m6Src) 16 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Src_16 : InclAt (selC m6Src) (selI m6Src) 16 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_m6Src_20 :
    FirstHeadBetween (selC m6Src) (selI m6Src) 20 24 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_m6Src_20 : InclAt (selC m6Src) (selI m6Src) 20 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Mate_4 :
    FirstHeadBetween (selC n6Mate) (selI n6Mate) 4 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Mate_4 : InclAt (selC n6Mate) (selI n6Mate) 4 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Mate_8 :
    FirstHeadBetween (selC n6Mate) (selI n6Mate) 8 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Mate_8 : InclAt (selC n6Mate) (selI n6Mate) 8 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Mate_12 :
    FirstHeadBetween (selC n6Mate) (selI n6Mate) 12 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Mate_12 : InclAt (selC n6Mate) (selI n6Mate) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Mate_16 :
    FirstHeadBetween (selC n6Mate) (selI n6Mate) 16 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Mate_16 : InclAt (selC n6Mate) (selI n6Mate) 16 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Mate_20 :
    FirstHeadBetween (selC n6Mate) (selI n6Mate) 20 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Mate_20 : InclAt (selC n6Mate) (selI n6Mate) 20 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Src_4 :
    FirstHeadBetween (selC n6Src) (selI n6Src) 4 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Src_4 : InclAt (selC n6Src) (selI n6Src) 4 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Src_8 :
    FirstHeadBetween (selC n6Src) (selI n6Src) 8 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Src_8 : InclAt (selC n6Src) (selI n6Src) 8 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Src_12 :
    FirstHeadBetween (selC n6Src) (selI n6Src) 12 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Src_12 : InclAt (selC n6Src) (selI n6Src) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Src_16 :
    FirstHeadBetween (selC n6Src) (selI n6Src) 16 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Src_16 : InclAt (selC n6Src) (selI n6Src) 16 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_n6Src_20 :
    FirstHeadBetween (selC n6Src) (selI n6Src) 20 24 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_n6Src_20 : InclAt (selC n6Src) (selI n6Src) 20 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Mate_3 :
    FirstHeadBetween (selC p3Mate) (selI p3Mate) 3 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Mate_3 : InclAt (selC p3Mate) (selI p3Mate) 3 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Mate_6 :
    FirstHeadBetween (selC p3Mate) (selI p3Mate) 6 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Mate_6 : InclAt (selC p3Mate) (selI p3Mate) 6 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Mate_9 :
    FirstHeadBetween (selC p3Mate) (selI p3Mate) 9 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Mate_9 : InclAt (selC p3Mate) (selI p3Mate) 9 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Mate_12 :
    FirstHeadBetween (selC p3Mate) (selI p3Mate) 12 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Mate_12 : InclAt (selC p3Mate) (selI p3Mate) 12 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Mate_15 :
    FirstHeadBetween (selC p3Mate) (selI p3Mate) 15 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Mate_15 : InclAt (selC p3Mate) (selI p3Mate) 15 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Mate_18 :
    FirstHeadBetween (selC p3Mate) (selI p3Mate) 18 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Mate_18 : InclAt (selC p3Mate) (selI p3Mate) 18 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Src_3 :
    FirstHeadBetween (selC p3Src) (selI p3Src) 3 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Src_3 : InclAt (selC p3Src) (selI p3Src) 3 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Src_6 :
    FirstHeadBetween (selC p3Src) (selI p3Src) 6 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Src_6 : InclAt (selC p3Src) (selI p3Src) 6 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Src_9 :
    FirstHeadBetween (selC p3Src) (selI p3Src) 9 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Src_9 : InclAt (selC p3Src) (selI p3Src) 9 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Src_12 :
    FirstHeadBetween (selC p3Src) (selI p3Src) 12 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Src_12 : InclAt (selC p3Src) (selI p3Src) 12 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Src_15 :
    FirstHeadBetween (selC p3Src) (selI p3Src) 15 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Src_15 : InclAt (selC p3Src) (selI p3Src) 15 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_p3Src_18 :
    FirstHeadBetween (selC p3Src) (selI p3Src) 18 21 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_p3Src_18 : InclAt (selC p3Src) (selI p3Src) 18 1
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_q4Mate_4 :
    FirstHeadBetween (selC q4Mate) (selI q4Mate) 4 16 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_q4Mate_4 : InclAt (selC q4Mate) (selI q4Mate) 4 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_q4Mate_8 :
    FirstHeadBetween (selC q4Mate) (selI q4Mate) 8 16 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_q4Mate_8 : InclAt (selC q4Mate) (selI q4Mate) 8 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_q4Mate_12 :
    FirstHeadBetween (selC q4Mate) (selI q4Mate) 12 16 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_q4Mate_12 : InclAt (selC q4Mate) (selI q4Mate) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_q4Src_4 :
    FirstHeadBetween (selC q4Src) (selI q4Src) 4 16 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_q4Src_4 : InclAt (selC q4Src) (selI q4Src) 4 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_q4Src_8 :
    FirstHeadBetween (selC q4Src) (selI q4Src) 8 16 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_q4Src_8 : InclAt (selC q4Src) (selI q4Src) 8 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_q4Src_12 :
    FirstHeadBetween (selC q4Src) (selI q4Src) 12 16 2
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_q4Src_12 : InclAt (selC q4Src) (selI q4Src) 12 2
    (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinComp_4 :
    FirstHeadBetween (selC thinComp) (selI thinComp) 4 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinComp_4 :
    InclAt (selC thinComp) (selI thinComp) 4 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinComp_8 :
    FirstHeadBetween (selC thinComp) (selI thinComp) 8 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinComp_8 :
    InclAt (selC thinComp) (selI thinComp) 8 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinComp_12 :
    FirstHeadBetween (selC thinComp) (selI thinComp) 12 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinComp_12 :
    InclAt (selC thinComp) (selI thinComp) 12 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinComp_16 :
    FirstHeadBetween (selC thinComp) (selI thinComp) 16 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinComp_16 :
    InclAt (selC thinComp) (selI thinComp) 16 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinParent_4 :
    FirstHeadBetween (selC thinParentProfile) (selI thinParentProfile) 4 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinParent_4 :
    InclAt (selC thinParentProfile) (selI thinParentProfile) 4 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinParent_8 :
    FirstHeadBetween (selC thinParentProfile) (selI thinParentProfile) 8 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinParent_8 :
    InclAt (selC thinParentProfile) (selI thinParentProfile) 8 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinParent_12 :
    FirstHeadBetween (selC thinParentProfile) (selI thinParentProfile) 12 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinParent_12 :
    InclAt (selC thinParentProfile) (selI thinParentProfile) 12 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

theorem fhb_thinParent_16 :
    FirstHeadBetween (selC thinParentProfile) (selI thinParentProfile) 16 20 1
      (by decide +kernel) (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

theorem incl_thinParent_16 :
    InclAt (selC thinParentProfile) (selI thinParentProfile) 16 1 (by decide +kernel) := by
  unfold InclAt
  decide +kernel

/-- Negative control: the statement fails at the terminal window itself (`a = b`), so the checks
above are not vacuous. -/
theorem not_fhb_b20Mate_18 :
    ¬ FirstHeadBetween (selC b20Mate) (selI b20Mate) 18 18 2 (by decide +kernel)
      (by decide +kernel) (by decide +kernel) := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

end SkewRestorationClock.Cell
