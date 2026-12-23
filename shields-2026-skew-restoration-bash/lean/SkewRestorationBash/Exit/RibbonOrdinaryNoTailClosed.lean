/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailLinkMain

/-!
# The ordinary no-tail ribbon-outer exit

With the live-window link proved, the chart exit for a source-minimal chart whose outer is a
ribbon and whose mark is ordinary of positive width with no middle tail holds outright.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The live-window link holds. -/
theorem liveWindowCapLink_holds : LiveWindowCapLink := by
  intro ω D H N hω ha hp hph hD hI hD₂ hrow hH hWhole hNF hNH hN j hj hjM hlive r hr0 hrw
  obtain ⟨α, g, A, ⟨P⟩, hα⟩ := ribbon_hh_no_tail_live_pole hω ha hp hph hD hI hrow
  exact ribbon_hh_no_tail_live_window_link hω ha hp hph hD hI hD₂ hrow hH hWhole hNF hNH hN P hα
    hj hjM hlive r hr0 hrw

/-- The ordinary no-tail ribbon-outer chart exit holds: a proper legal chart of every specified
connected Schur mate. -/
theorem ribbonOrdinaryNoTailChartExit_holds : RibbonOrdinaryNoTailChartExit :=
  ribbonOrdinaryNoTailChartExit_of_link liveWindowCapLink_holds

end SkewRestorationBash
