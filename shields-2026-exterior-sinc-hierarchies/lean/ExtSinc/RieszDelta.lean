/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.CircleFlux
import Shields.Analysis.Complex.RieszDelta

/-!
# The delta at the pole of the logarithmic kernel

The content of this module now lives in `Shields.Analysis.Complex.RieszDelta`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace ExtSinc

export Shields (fderiv_eq_zero_of_supp circleFlux_eq_zero_of_supp circleAverage_eq_zero_of_supp
  circleAverage_zero_radius tendsto_log_mul_circleFlux tendsto_circleAverage_nhdsGT
  riesz_delta_polar)

end ExtSinc
