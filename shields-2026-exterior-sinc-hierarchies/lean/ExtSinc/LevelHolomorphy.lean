/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.PacketRegularization
import Shields.Analysis.Complex.CircleIntegralLevel

/-!
# Holomorphy of a circle integral in the level

The content of this module now lives in `Shields.Analysis.Complex.CircleIntegralLevel`, shared
across the papers in this repository and written in the form a Mathlib pull request would take.
Nothing was dropped in the move and no statement changed; what remains here is the re-export, so
that every reference in this development resolves exactly as before.  The import of
`ExtSinc.PacketRegularization` is kept so that the module graph is unchanged for consumers.
-/

namespace ExtSinc

export Shields (hasDerivAt_circleIntegral_inv_sub differentiableAt_circleIntegral_inv_sub
  hasDerivAt_circleIntegral_powerSum)

end ExtSinc
