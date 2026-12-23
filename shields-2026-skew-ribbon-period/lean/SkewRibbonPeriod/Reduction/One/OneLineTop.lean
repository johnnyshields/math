/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Empty.CoincidentLineIndicator
import SkewRibbonPeriod.Reduction.TopSeamProof

/-!
# The one-coincident line outer, with the seam form discharged

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`).

`oneCoincidentLine_of_geometry` and `oneCoincidentFrame_of_geometry` are
`oneCoincidentLine_of_indicator` and `oneCoincidentFrame_of_indicator` with the seam form of one
diagram supplied by `topSeamForm`, so the inputs are the cited ribbon classification and
`CoincidentBandGeometry` alone.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **`OneCoincidentLine`** from the ribbon classification and the band geometry. -/
theorem oneCoincidentLine_of_geometry (hRC : RibbonClassification)
    (hI : CoincidentBandGeometry) : OneCoincidentLine :=
  oneCoincidentLine_of_indicator hRC topSeamForm hI

/-- **`OneCoincidentFrame`** from the ribbon classification and the band geometry. -/
theorem oneCoincidentFrame_of_geometry (hRC : RibbonClassification)
    (hI : CoincidentBandGeometry) : OneCoincidentFrame :=
  oneCoincidentFrame_of_indicator hRC topSeamForm hI

end SkewRibbonPeriod
