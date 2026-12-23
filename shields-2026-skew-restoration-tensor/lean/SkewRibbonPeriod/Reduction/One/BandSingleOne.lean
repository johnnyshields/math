-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/One/BandSingleOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/One/BandSingleOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/One/BandSingleOne.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.One.PairHeightsTwo
import SkewRibbonPeriod.Reduction.One.LinePrimeProof

/-!
# One component per internal band on the one-coincident counterpart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "Each marked band is one actual connected span-`u`
component on both sides."

`counterpartBandSingleOne` is `CounterpartBandSingleOne`, unconditional.

Sorry-free.
-/

namespace SkewRibbonPeriod

theorem counterpartBandSingleOne : CounterpartBandSingleOne :=
  counterpartBandSingleOne_of linePrimeHeights

end SkewRibbonPeriod
