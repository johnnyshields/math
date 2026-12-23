/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PolarLaplacian
import Shields.Analysis.Complex.GreenAnnulus

/-!
# Green's identity on an annulus, in flux form

The content of this module now lives in `Shields.Analysis.Complex.GreenAnnulus`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace ExtSinc

export Shields (circleMap_eq_circleDir circleDir_periodic contDiff_two_differentiable
  contDiff_two_differentiable_fderiv contDiff_two_continuous_fderiv
  contDiff_two_continuous_fderiv2 angularDeriv angularDeriv2 hasDerivAt_angularDeriv
  continuous_angularDeriv2 integral_angular_second integral_radial_eq_angular continuous_circleDir
  norm_circleMap_sub_center circleMap_mem_closedBall_of_mem_ball
  hasDerivAt_circleIntegral
  hasDerivAt_radialIntegral circleFlux hasDerivAt_circleFlux continuous_laplacian
  continuous_laplacianIntegral green_annulus hasDerivAt_circleAverage
  circleFlux_eq_deriv_circleAverage continuous_radialIntegral radialIntegral_eq green_annulus_log)

end ExtSinc
