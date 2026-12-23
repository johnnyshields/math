/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.CompositeDataChart
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# Non-vacuity of `composite_data_of_chart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:strip`).

`p4w1_composite_data`: the source-side inputs of the composite `markP4W1 ∘ srcP4` (period `4`,
width `1`, outer span `4`) from the legal mark alone.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip

theorem p4w1_composite_data :
    StripHyp (projOp (Prof.span (cellProfile (markP4W1.compose srcP4)).2)
        (bdL (markP4W1.compose srcP4)) jtSeries) (compN (bdL (markP4W1.compose srcP4))) 4 1 4 :=
  (composite_data_of_chart (p := 4) (M := 4) (w := 1) markP4W1_legal markP4W1_period (by norm_num)
    markP4W1_width (by norm_num) outers_connected.1 outers_span.1 (by norm_num)).1

end SkewRestorationClock.Probes
