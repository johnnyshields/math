/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Prime.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.Cases
import SkewRestorationClock.Domino.PrimeDomino
import SkewRestorationClock.Statements.Reductions

/-!
# Assembly of `thm:prime`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `thm:prime`): fix a connected mate, give it a chart at the prime pitch by
`thm:pitch`, reduce the charted pair by `lem:probes`, settle the domino bases by `lem:register`,
and apply `lem:fixed-mark`.

* `thmPrimeContained_of_cases`: the inclusion of `thm:prime` from `thm:pitch` and the cases of
  `lem:probes` (`LemProbesLine`, `LemProbesCorner`, `LemProbesRibbon`; the discrete case is
  `discreteProbes`).
* `thmPrime_of_cases`: `thm:prime` as stated, from the same inputs.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`thm:prime`, the inclusion, from `thm:pitch` and the cases of `lem:probes`.** -/
theorem thmPrimeContained_of_cases (hThm : ThmPitch) (hL : LemProbesLine)
    (hC : LemProbesCorner) (hR : LemProbesRibbon) : ThmPrimeContained :=
  Domino.thmPrimeContained_of_pitch hThm (lemProbes_of_cases hL hC hR)

/-- **`thm:prime`, from `thm:pitch` and the cases of `lem:probes`.** -/
theorem thmPrime_of_cases (hThm : ThmPitch) (hL : LemProbesLine) (hC : LemProbesCorner)
    (hR : LemProbesRibbon) : ThmPrime :=
  thmPrime_iff_contained.mpr (thmPrimeContained_of_cases hThm hL hC hR)

end SkewRestorationClock
