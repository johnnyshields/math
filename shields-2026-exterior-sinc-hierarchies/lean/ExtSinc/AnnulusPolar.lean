/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.RieszDelta
import Shields.Analysis.Complex.RieszDelta

/-!
# The annulus in polar coordinates, and the Riesz delta as an area integral

The content of this module now lives in `Shields.Analysis.Complex.RieszDelta`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace ExtSinc

export Shields (polarCoord_symm_eq_circleMap add_polarCoord_symm_eq_circleMap
  continuous_polarCoord_symm_complex integral_annulus_polar riesz_delta)

end ExtSinc
