/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RouteFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.LayoutTPrivateIff
import SkewRestorationClock.Grid.CoveredHeadRepair
import SkewRestorationClock.Grid.NativeThinIncl
import SkewRestorationClock.Domino.NativeOfIncl
import SkewRestorationClock.Domino.SwapFinal

/-!
# `thm:pitch` from the inputs of the route, stated without the stronger layout forms

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (l. 913-922).

`thmPitch_of_route_inputs`: `ThmPitch` from `RibbonSelIncl` (the window inclusions for ribbon
outers), `NonribbonPrivate` (an inner `K` whose words are those of the mate on every private
interval), `NonribbonThinIncl` (the window inclusions at the thin heads of a nonribbon outer) and
`NonribbonHeadLayoutP` (the covered and free heads, the matched component of area less than `n`).
`thmPitch_of_route_inputs_orientation` replaces `RibbonSelIncl` by `RibbonOrientation` and
`RibbonSplitRest`.  The proofs pass through `thmPitch_final'`, `nonribbonLayoutT'_of_private`,
`nonribbonThinLower_of_native` and `nonribbonHeadLayout_of_P`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

theorem thmPitch_of_route_inputs (hsel : RibbonSelIncl) (hP : NonribbonPrivate)
    (hI : NonribbonThinIncl) (hH : NonribbonHeadLayoutP) : ThmPitch :=
  thmPitch_final' hsel (nonribbonLayoutT'_of_private hP)
    (nonribbonThinLower_of_native (Domino.nativeThinHead_iff_thinIncl.mpr hI))
    (nonribbonHeadLayout_of_P hH)

theorem thmPitch_of_route_inputs_orientation (ho : Domino.RibbonOrientation)
    (hr : Domino.RibbonSplitRest) (hP : NonribbonPrivate) (hI : NonribbonThinIncl)
    (hH : NonribbonHeadLayoutP) : ThmPitch :=
  thmPitch_of_route_inputs (Domino.ribbonSelIncl_of_orientation_final ho hr) hP hI hH

end SkewRestorationClock.Ribbon
