/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Analysis.Complex.PolarLaplacian

/-!
# The Laplacian in polar coordinates

The content of this module now lives in `Shields.Analysis.Complex.PolarLaplacian`, shared across the
papers in this repository and written in the form a Mathlib pull request would take.  Nothing was
dropped in the move and no statement changed; what remains here is the re-export, so that every
reference in this development resolves exactly as before.
-/

namespace ExtSinc

export Shields (circleDir circleDir_ne_zero norm_circleDir coe_circleExp hasDerivAt_circleDir
  laplacian_apply_rotated hasDerivAt_ray hasDerivAt_radial hasDerivAt_radial_fderiv hasDerivAt_arc
  hasDerivAt_angular hasDerivAt_angular_fderiv polar_laplacian)

end ExtSinc
