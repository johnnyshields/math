/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PitchOnly.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CopyComponent
import SkewRestorationClock.Domino.CopyCuts
import SkewRestorationClock.Domino.CeilSym
import SkewRestorationClock.Domino.OrderedScalar4
import SkewRestorationClock.Domino.LevelSkewHorizon
import SkewRestorationClock.Domino.HorizonChi
import SkewRestorationClock.Domino.MixedPitch

/-!
# The collective-generation statements from `thm:pitch` alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle» and
«Collective generation on the pitch cycle» (`lem:order-two`, `lem:ordered-step`, `lem:ceiling`,
`lem:component-copy`).

Each statement below takes `ThmPitch` and no other named hypothesis:

* `ceiling_of_pitch_only`: `Ceiling` (`lem:ceiling`), from `ceiling_of_pitch` with
  `orderedStep_of_pitch''` and `ceilCopy_of_pitch`.
* `ceiling_of_component_copy_pitch_only`: `Ceiling` through `lem:component-copy`, from
  `ceiling_of_component_copy` with `levelSkewHorizon_of` (`lastHeadGeometry`) and
  `orderedStep_of_pitch''`.
* `lemOrderTwo_pitch_only`: `LemOrderTwo`, from `lemOrderTwo_of_pitch`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

/-- **`lem:ceiling` from `thm:pitch`.** -/
theorem ceiling_of_pitch_only (hThm : ThmPitch) : Ceiling :=
  ceiling_of_pitch hThm (orderedStep_of_pitch'' hThm) (ceilCopy_of_pitch hThm)

/-- **`lem:ceiling` through `lem:component-copy`, from `thm:pitch`.** -/
theorem ceiling_of_component_copy_pitch_only (hThm : ThmPitch) : Ceiling :=
  ceiling_of_component_copy hThm (levelSkewHorizon_of hThm lastHeadGeometry)
    (orderedStep_of_pitch'' hThm)

/-- **`lem:order-two` from `thm:pitch`.** -/
theorem lemOrderTwo_pitch_only (hThm : ThmPitch) : LemOrderTwo :=
  lemOrderTwo_of_pitch hThm

end SkewRestorationClock.Domino
