/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Assembly.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Probes.Prime
import SkewRestorationClock.Probes.Line
import SkewRestorationClock.Probes.Corner
import SkewRestorationClock.Probes.Ribbon

/-!
# `lem:probes` and `thm:prime`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`) and «Two-copy comparisons and prime pitch» (`sec:domino`,
`thm:prime`): the four cases of `lem:probes` are proved, so `lem:probes` holds outright and
`thm:prime` follows from `thm:pitch`.
-/

namespace SkewRestorationClock

/-- **`lem:probes`.** -/
theorem lemProbes : LemProbes := lemProbes_of_cases lemProbesLine lemProbesCorner lemProbesRibbon

/-- **`thm:prime`, the inclusion, from `thm:pitch`.** -/
theorem thmPrimeContained_of_thmPitch (hThm : ThmPitch) : ThmPrimeContained :=
  thmPrimeContained_of_cases hThm lemProbesLine lemProbesCorner lemProbesRibbon

/-- **`thm:prime`, from `thm:pitch`.** -/
theorem thmPrime_of_thmPitch (hThm : ThmPitch) : ThmPrime :=
  thmPrime_of_cases hThm lemProbesLine lemProbesCorner lemProbesRibbon

end SkewRestorationClock
